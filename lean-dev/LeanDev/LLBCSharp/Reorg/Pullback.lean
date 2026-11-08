import LeanDev.LLBCSharp.Reorg.Base

namespace LeanDev.LLBCSharp

/-! ## Section 7: Reorganization Pullback and Base-Independent Helpers -/

/-! ### 1. `StateRelMEnv.toSymbolic_of_freshOutsideHole` -/

theorem HLLCEnv.lookup?_set_self (ρ : HLLCEnv) (x : Var) (v : HLLC.Val) :
    (ρ.set x v).lookup? x = some v := by simp

theorem HLLCEnv.lookup?_set_ne {ρ : HLLCEnv} {x y : Var} (hne : y ≠ x) {v : HLLC.Val} :
    (ρ.set x v).lookup? y = ρ.lookup? y := by simp [hne]

theorem StateRelMEnv.of_wf_left_eq {S₀ : EnvState} (hS₀ : S₀.WF) (ρ₁ : HLLCEnv)
    (hno₁ : ρ₁.NoTmpVars)
    (hsym : ∀ σ, ¬ S₀.Ω.FreshSym σ → ρ₁.lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ))
    (habs : ∀ A ∈ S₀.Ω.abs, ρ₁.lookup? (backVar A.absId) = S₀.ρ.lookup? (backVar A.absId))
    (hid : ∀ id, S₀.Ω id ≠ Option.none → ρ₁.lookup? (identToHLLC id) = S₀.ρ.lookup? (identToHLLC id)) :
    StateRelMEnv 0 S₀ (S₀.stepTo S₀.Ω ρ₁) := by
  rcases S₀ with ⟨Ω, ρ₀⟩
  refine .envEquiv (fun σ hnot => ?_) (fun A hA => ?_) (fun id w hlook hnb => ?_) (fun idx => ?_)
  · obtain ⟨hv, h₀⟩ := hS₀.sym_bound σ hnot
    exact ⟨hv, h₀, (hsym σ hnot).trans h₀⟩
  · obtain ⟨x, b, h₀⟩ := hS₀.abs_bound A hA
    exact ⟨x, b, x, b, h₀, (habs A hA).trans h₀, .refl _⟩
  · obtain ⟨hv, hl₀, hev₀⟩ := hS₀.val_coherent id w hlook hnb
    exact ⟨hv, hv, hl₀, (hid id (by simp [hlook])).trans hl₀,
      ValLiveAgree.of_evalValWithPrev₂ hev₀ hev₀ (fun _ hc hf => hf (.inl ⟨id, w, hlook, hc⟩)) (fun _ _ => rfl)⟩
  · exact (hS₀.no_tmp idx).trans (hno₁ idx).symm

theorem StateRelMEnv.toSymbolic_of_freshOutsideHole {S_l : EnvState} {Ω_r : State} {h : Hole}
    {w : Val} {σ : SymId} {τ : Ty} {hv : HLLC.Val}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some w)
    (hplain : w.isPlainVal = Bool.true)
    (heval : EvalVal S_l.Ω S_l.ρ w (some hv))
    (hupd : S_l.Ω.update h (.sym σ τ) = some Ω_r)
    (hsize : w.sizeof = τ.sizeof)
    (hty : w.ty = τ)
    (huniq : h.UniqueAbsIn S_l.Ω)
    (hfreshOut : ∀ w', w'.containsSym σ = Bool.false → ∀ Ω', S_l.Ω.update h w' = some Ω' → Ω'.FreshSym σ) :
    StateRelMEnv 0 S_l (S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv)) := by
  obtain ⟨σ_tmp, hgt, hfresh_tmp⟩ := S_l.Ω.exists_fresh_sym_gt σ
  have hne : σ ≠ σ_tmp := Nat.ne_of_lt hgt
  obtain ⟨Ω_tmp, hupd_tmp, hlook_tmp⟩ := State.update_lookup_self hlook (.sym σ_tmp τ)
  have hstep₁ : StateRelMEnv 0 S_l (S_l.stepTo Ω_tmp (S_l.ρ.set (symVar σ_tmp) hv)) :=
    .toSymbolic hlook hplain hfresh_tmp hupd_tmp heval hsize hty huniq
  have hfresh_σ : Ω_tmp.FreshSym σ := hfreshOut (.sym σ_tmp τ) (by simp [Val.containsSym, hne]) Ω_tmp hupd_tmp
  have hupd_r : Ω_tmp.update h (.sym σ τ) = some Ω_r :=
    (State.update_idem hupd_tmp (.sym σ τ)).trans hupd
  have heval_tmp : EvalVal Ω_tmp (S_l.ρ.set (symVar σ_tmp) hv) (.sym σ_tmp τ) (some hv) := by
    simpa [HLLCEnv.lookup?_set_self] using EvalVal.sym (Ω := Ω_tmp) (ρ := S_l.ρ.set (symVar σ_tmp) hv) σ_tmp τ
  have hstep₂ : StateRelMEnv 0 (S_l.stepTo Ω_tmp (S_l.ρ.set (symVar σ_tmp) hv))
      (S_l.stepTo Ω_r ((S_l.ρ.set (symVar σ_tmp) hv).set (symVar σ) hv)) :=
    .toSymbolic hlook_tmp rfl hfresh_σ hupd_r heval_tmp rfl rfl (huniq.of_update hupd_tmp)
  have hS_mid := hstep₂.preserves_wf (hstep₁.preserves_wf hS_l)
  have hfresh_tmp_r : Ω_r.FreshSym σ_tmp :=
    State.FreshSym.of_update hfresh_tmp hupd (by simp [Val.containsSym, hne.symm])
  have hstep₃ := StateRelMEnv.of_wf_left_eq hS_mid (S_l.ρ.set (symVar σ) hv)
    (HLLCEnv.noTmpVars_set hS_l.no_tmp (symVar_ne_tmpVar σ) hv)
    (fun σ' hnot => by
      have hne' : σ' ≠ σ_tmp := fun e => hnot (e ▸ hfresh_tmp_r)
      by_cases hσ : σ' = σ
      · subst hσ; simp
      · simp [mt symVar_inj.mp hσ, mt symVar_inj.mp hne'])
    (fun A _ => by simp [(symVar_ne_backVar σ A.absId).symm, (symVar_ne_backVar σ_tmp A.absId).symm])
    (fun id _ => by simp [(identToHLLC_ne_symVar id σ), (identToHLLC_ne_symVar id σ_tmp)])
  exact (hstep₁.trans_zero_right hstep₂).trans_zero_right hstep₃

theorem StateRelEnv.toSymbolic_of_freshOutsideHole {S_l : EnvState} {Ω_r : State} {h : Hole}
    {w : Val} {σ : SymId} {τ : Ty} {hv : HLLC.Val}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some w)
    (hplain : w.isPlainVal = Bool.true)
    (heval : EvalVal S_l.Ω S_l.ρ w (some hv))
    (hupd : S_l.Ω.update h (.sym σ τ) = some Ω_r)
    (hsize : w.sizeof = τ.sizeof)
    (hty : w.ty = τ)
    (huniq : h.UniqueAbsIn S_l.Ω)
    (hfreshOut : ∀ w', w'.containsSym σ = Bool.false → ∀ Ω', S_l.Ω.update h w' = some Ω' → Ω'.FreshSym σ) :
    StateRelEnv S_l (S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv)) :=
  (StateRelMEnv.toSymbolic_of_freshOutsideHole hS_l hlook hplain heval hupd hsize hty huniq hfreshOut).to_stateRelEnv

/-! ### 2. Field 1 (`endAbstraction_toSymbolic_in_abs`) -/

theorem Val.hasNoLoansOrBorrows_of_isPlainVal' {v : Val}
    (h : v.isPlainVal = Bool.true) :
    v.hasNoLoansOrBorrows = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.hasNoLoansOrBorrows, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    cases h

theorem Val.hasNoLoansOrBorrows_of_lookup_update {v u w v' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hu : u.hasNoLoansOrBorrows = Bool.true)
    (hupd : v.update vh w = some v')
    (hv' : v'.hasNoLoansOrBorrows = Bool.true) :
    v.hasNoLoansOrBorrows = Bool.true := by
  induction vh generalizing u w v' with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook
    exact hu
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₁ : v₁.hasNoLoansOrBorrows = Bool.true := by
        have hp := Val.hasNoLoansOrBorrows_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at hp
        exact hp.2
      exact ih hmatch (by simp [Val.hasNoLoansOrBorrows, hu, hv₁]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₀ : v₀.hasNoLoansOrBorrows = Bool.true := by
        have hp := Val.hasNoLoansOrBorrows_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at hp
        exact hp.1
      exact ih hmatch (by simp [Val.hasNoLoansOrBorrows, hv₀, hu]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact False.elim (by
        have hfalse : (Val.borrowMut ℓ w).hasNoLoansOrBorrows = Bool.false := rfl
        have hp := Val.hasNoLoansOrBorrows_of_lookup hv' (Val.lookup_of_update hupd)
        rw [hfalse] at hp; contradiction)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact False.elim (by
        have hfalse : (Val.loanShr ℓ w).hasNoLoansOrBorrows = Bool.false := rfl
        have hp := Val.hasNoLoansOrBorrows_of_lookup hv' (Val.lookup_of_update hupd)
        rw [hfalse] at hp; contradiction)

theorem Val.update_ty_eq {v v' u w : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh w = some v')
    (hty : w.ty = u.ty) :
    v'.ty = v.ty := by
  induction vh generalizing u w v' with
  | here =>
    simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
    subst hlook hupd
    exact hty
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])

theorem Val.not_update_eq_borrowShr {v : Val} {vh : ValHole}
    {σ : SymId} {τ τ' : Ty} {ℓ : Loan} :
    v.update vh (.sym σ τ) ≠ some (.borrowShr ℓ τ') := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp [Val.update]
  · rw [Val.update_prepend]
    cases δ <;> cases v <;> simp
    all_goals (split <;> simp_all)

theorem Val.not_update_sym_eq_ignored {v : Val} {vh : ValHole}
    {σ : SymId} {τ τ' : Ty} :
    v.update vh (.sym σ τ) ≠ some (.ignored τ') := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp [Val.update]
  · rw [Val.update_prepend]
    cases δ <;> cases v <;> simp
    all_goals (split <;> simp_all)

theorem Val.isPlainVal_of_lookup_update {v u w v' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hu : u.isPlainVal = Bool.true)
    (hupd : v.update vh w = some v')
    (hv' : v'.isPlainVal = Bool.true) :
    v.isPlainVal = Bool.true := by
  induction vh generalizing u w v' with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook; exact hu
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₁ : v₁.isPlainVal = Bool.true := by
        have hp := Val.isPlainVal_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.isPlainVal, Bool.and_eq_true] at hp
        exact hp.2
      exact ih hmatch (by simp [Val.isPlainVal, hu, hv₁]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₀ : v₀.isPlainVal = Bool.true := by
        have hp := Val.isPlainVal_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.isPlainVal, Bool.and_eq_true] at hp
        exact hp.1
      exact ih hmatch (by simp [Val.isPlainVal, hv₀, hu]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact False.elim (by
        have hfalse : (Val.borrowMut ℓ w).isPlainVal = Bool.false := rfl
        have hp := Val.isPlainVal_of_lookup hv' (Val.lookup_of_update hupd)
        rw [hfalse] at hp; contradiction)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact False.elim (by
        have hfalse : (Val.loanShr ℓ w).isPlainVal = Bool.false := rfl
        have hp := Val.isPlainVal_of_lookup hv' (Val.lookup_of_update hupd)
        rw [hfalse] at hp; contradiction)

theorem Val.borrowMut_of_update_eq_borrowMut {v v'_r : Val} {vh : ValHole}
    {σ : SymId} {τ : Ty} {ℓ : Loan} {u : Val}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.sym σ τ) = some (.borrowMut ℓ v'_r)) :
    ∃ v'_l vh', v = .borrowMut ℓ v'_l ∧ vh = Hole.ValHole.prepend .borrowMut vh' ∧
      v'_l.lookup vh' = some u ∧ v'_l.update vh' (.sym σ τ) = some v'_r := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp [Val.update] at hupd
  · rw [Val.update_prepend] at hupd
    cases δ <;> cases v <;> simp at hupd
    rename_i ℓ₀ v'_l
    rcases hupd with ⟨hw', rfl⟩
    have hlook' : v'_l.lookup vh' = some u := by
      rwa [Val.lookup_prepend] at hlook
    exact ⟨v'_l, vh', rfl, rfl, hlook', hw'⟩

theorem ReleaseAbsValsHLLC.of_set_update_sym {Ω₀ Ω' : State} {vals : List Val} {idx : Nat}
    {w_l w_r v : Val} {vh : ValHole} {σ : SymId} {τ : Ty}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hget : vals[idx]? = some w_l)
    (hlook : w_l.lookup vh = some v)
    (hplain : v.isPlainVal = Bool.true)
    (hupd : w_l.update vh (.sym σ τ) = some w_r)
    (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ)
    (hrel : ReleaseAbsValsHLLC Ω₀ (vals.set idx w_r) Ω' pairs shrPairs) :
    ReleaseAbsValsHLLC Ω₀ vals Ω' pairs shrPairs := by
  induction vals generalizing Ω₀ idx pairs shrPairs with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | succ i =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ] at hrel
      cases hrel with
      | plain hhd hrest =>
        exact .plain hhd (ih hget hrest)
      | sharedBorrow hfresh hrest =>
        exact .sharedBorrow hfresh (ih hget hrest)
      | mutBorrow hfreshAnon hfreshSym hrest hsize' hty' hv' =>
        exact .mutBorrow hfreshAnon hfreshSym (ih hget hrest) hsize' hty' hv'
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.set_cons_zero] at hrel
      cases hrel with
      | plain hw_r_plain hrest =>
        have hw_l_plain : hd.hasNoLoansOrBorrows = Bool.true :=
          Val.hasNoLoansOrBorrows_of_lookup_update hlook
            (Val.hasNoLoansOrBorrows_of_isPlainVal' hplain) hupd hw_r_plain
        exact .plain hw_l_plain hrest
      | sharedBorrow _ _ =>
        exact False.elim (Val.not_update_eq_borrowShr hupd)
      | @mutBorrow _ _ ℓ v'_r _ u_rel σ_rel τ_rel _ _ hfreshAnon hfreshSym hrest hsize' hty' hv'_r =>
        obtain ⟨v'_l, vh', rfl, _, hlook', hupd'⟩ :=
          Val.borrowMut_of_update_eq_borrowMut hlook hupd
        have hsize_l : v'_l.sizeof = τ_rel.sizeof := by
          have heq := Val.update_sizeof_eq hlook' hupd' (by simpa [Val.sizeof] using hsize.symm)
          omega
        have hty_l : v'_l.ty = τ_rel := by
          have heq := Val.update_ty_eq hlook' hupd' (by simpa [Val.ty] using hty.symm)
          exact heq.symm.trans hty'
        have hv'_r_plain : v'_r.isPlainVal = Bool.true := by
          cases v'_r with
          | ignored τ' => exact False.elim (Val.not_update_sym_eq_ignored hupd')
          | _ => exact hv'_r
        have hv'_l_plain : v'_l.isPlainVal = Bool.true :=
          Val.isPlainVal_of_lookup_update hlook' hplain hupd' hv'_r_plain
        have hv'_l : v'_l.isPlainOrIgnored = Bool.true := by
          cases v'_l <;> simp_all [Val.isPlainOrIgnored, Val.isPlainVal]
        exact .mutBorrow hfreshAnon hfreshSym hrest hsize_l hty_l hv'_l

theorem ReleaseAbsValsHLLC.freshSym_of_not_mem {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {σ₀ : SymId}
    (hnot : ∀ u τ, (u, σ₀, τ) ∉ pairs) (hfresh : Ω.FreshSym σ₀) :
    Ω'.FreshSym σ₀ := by
  induction h with
  | nil _ => exact hfresh
  | plain _ _ ih => exact ih hnot hfresh
  | sharedBorrow _ _ ih =>
    exact ih hnot (State.FreshSym.of_update (h := .id _) hfresh rfl rfl)
  | @mutBorrow _ _ _ _ _ u σ τ _ _ _ _ _ _ _ _ ih =>
    have hne : (σ₀ == σ) = Bool.false :=
      beq_false_of_ne (fun hEq => by subst hEq; exact hnot u τ (.head _))
    exact ih (fun u' τ' hm => hnot u' τ' (.tail _ hm))
      (State.FreshSym.of_update (h := .id _) hfresh rfl (by simp [Val.containsSym, hne]))

theorem findAbs?_updateAbsVals_eq {Ω : State} {absId : AbsId} {A_l : RegionAbs}
    (hfind : Ω.findAbs? absId = some A_l) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').findAbs? absId = some { A_l with vals := vals' } := by
  rcases Ω with ⟨env, abs⟩
  simp only [State.findAbs?, State.updateAbsVals] at hfind ⊢
  induction abs with
  | nil => simp at hfind
  | cons B Bs ih =>
    simp only [List.find?_cons] at hfind
    simp only [List.map_cons, List.find?_cons]
    cases hbeq : B.absId == absId
    · rw [hbeq] at hfind
      simp only [Bool.false_eq_true, ↓reduceIte, hbeq]
      exact ih hfind
    · rw [hbeq] at hfind
      simp only [Option.some.injEq] at hfind
      subst hfind
      simp [hbeq]

theorem ReorgEnv.endAbstraction_toSymbolic_in_abs_holds_m
    {S_l : EnvState} {Ω_r Ω'_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
    {hv_sym : HLLC.Val} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some v)
    (hplain : v.isPlainVal = Bool.true)
    (hfresh : S_l.FreshSym σ)
    (hupd : S_l.Ω.update h (.sym σ τ) = some Ω_r)
    (heval_sym : EvalVal S_l.Ω S_l.ρ v (some hv_sym))
    (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ)
    (huniq_sym : h.UniqueAbsIn S_l.Ω)
    (hroot : h.root.absId? = some A.absId)
    (hA : Ω_r.findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC (Ω_r.removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly_r : ApplyReleaseAbsValsEnv (Ω_r.removeAbs A.absId) A.absId (S_l.ρ.set (symVar σ) hv_sym) pairs shrPairs ρ'_r)
    (huniqA : Ω_r.UniqueAbsAt A.absId) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv_sym)).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv_sym)
  have hS_r : S_r.WF :=
    (StateRelMEnv.toSymbolic hlook hplain hfresh hupd heval_sym hsize hty huniq_sym).preserves_wf hS_l
  have huniqA_l : S_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i => rw [hr] at hroot; simp [HoleRoot.absId?] at hroot
  | abs absId₀ idx =>
    rw [hr] at hroot h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at hroot
    rw [hroot] at h_eq; simp only [Hole.ofRoot] at h_eq
    change S_l.Ω.lookup h = some v at hlook
    rw [h_eq] at hlook hupd
    cases hlook₀ : S_l.Ω.lookup (.abs A.absId idx) with
    | none => rw [State.lookup_append_none hlook₀] at hlook; contradiction
    | some w_l =>
      rw [State.lookup_append hlook₀] at hlook
      obtain ⟨w_r, hw_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
      simp only [State.lookup] at hlook₀; simp only [State.update] at hupd₀
      cases hA_l : S_l.Ω.findAbs? A.absId with
      | none => simp [hA_l] at hlook₀
      | some A_l =>
        simp only [hA_l] at hlook₀ hupd₀
        have hlt : idx < A_l.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
        simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀; subst hupd₀
        have hA_eq : A = { A_l with vals := A_l.vals.set idx w_r } := by
          rw [findAbs?_updateAbsVals_eq hA_l] at hA; exact (Option.some.inj hA).symm
        have hId_l : A_l.absId = A.absId := (State.mem_abs_of_findAbs? hA_l).2
        have hrel_vals' : ReleaseAbsValsHLLC (S_l.Ω.removeAbs A.absId) (A_l.vals.set idx w_r) Ω'_r pairs shrPairs := by
          rw [State.removeAbs_updateAbsVals_self, hA_eq] at hrel_vals; dsimp only at hrel_vals; simpa [hId_l] using hrel_vals
        have hrel_l : ReleaseAbsValsHLLC (S_l.Ω.removeAbs A_l.absId) A_l.vals Ω'_r pairs shrPairs :=
          hId_l.symm ▸ ReleaseAbsValsHLLC.of_set_update_sym hlook₀ hlook hplain hw_upd hsize hty hrel_vals'
        have hA_l' : S_l.findAbs? A_l.absId = some A_l := hId_l.symm ▸ hA_l
        obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l' hrel_l
        have hend_l : ReorgEnv .llbcPlus S_l (S_l.stepTo Ω'_r ρ'_l) :=
          .endAbstraction (Or.inl rfl) hA_l' hrel_l ha_l (hId_l.symm ▸ huniqA_l)
        have hend_r : ReorgEnv .llbcPlus S_r (S_r.stepTo Ω'_r ρ'_r) :=
          .endAbstraction (Or.inl rfl) hA hrel_vals happly_r huniqA
        obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A_l (State.mem_abs_of_findAbs? hA_l).1
        obtain ⟨hback_eq, hsym_eq⟩ := (hId_l ▸ ha_l).sym_back_eq_of_backVar_eq happly_r
          ⟨x₀, b₀, hId_l ▸ hA_ρ, by simp [(symVar_ne_backVar σ A.absId).symm, hId_l ▸ hA_ρ]⟩
        refine ⟨S_l.stepTo Ω'_r ρ'_l, hend_l, StateRelMEnv.of_wf_sym_abs rfl
          (hend_l.preserves_wf (m := .llbcPlus) hS_l) (hend_r.preserves_wf (m := .llbcPlus) hS_r)
          (fun σ₀ hnot_fr => ?_) (fun B _ f₀ f₁ hf₀ hf₁ => ?_)⟩
        · rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨hnot_mem, h₁, h₂⟩
          · exact h₁₂
          · have hne : σ₀ ≠ σ := by
              rintro rfl; exact hnot_fr (hrel_l.freshSym_of_not_mem hnot_mem (State.FreshSym.of_removeAbs hfresh _))
            dsimp [S_r, EnvState.stepTo]; rw [h₁, h₂]; simp [mt symVar_inj.mp hne]
        · dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
          have h := (hback_eq B.absId).1.trans (by
            simpa [(symVar_ne_backVar σ B.absId).symm] using (hback_eq B.absId).2.symm)
          rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _

theorem ReorgEnv.endAbstraction_toSymbolic_in_abs_holds
    {S_l : EnvState} {Ω_r Ω'_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
    {hv_sym : HLLC.Val} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF) (hlook : S_l.lookup h = some v) (hplain : v.isPlainVal = Bool.true)
    (hfresh : S_l.FreshSym σ) (hupd : S_l.Ω.update h (.sym σ τ) = some Ω_r)
    (heval_sym : EvalVal S_l.Ω S_l.ρ v (some hv_sym)) (hsize : v.sizeof = τ.sizeof) (hty : v.ty = τ)
    (huniq_sym : h.UniqueAbsIn S_l.Ω) (hroot : h.root.absId? = some A.absId)
    (hA : Ω_r.findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC (Ω_r.removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly_r : ApplyReleaseAbsValsEnv (Ω_r.removeAbs A.absId) A.absId (S_l.ρ.set (symVar σ) hv_sym) pairs shrPairs ρ'_r)
    (huniqA : Ω_r.UniqueAbsAt A.absId) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelEnv S'_l ((S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv_sym)).stepTo Ω'_r ρ'_r) := by
  obtain ⟨S'_l, hr, hst⟩ := ReorgEnv.endAbstraction_toSymbolic_in_abs_holds_m hS_l hlook hplain hfresh
    hupd heval_sym hsize hty huniq_sym hroot hA hrel_vals happly_r huniqA
  exact ⟨S'_l, hr, hst.to_stateRelEnv⟩

theorem ReleaseAbsValsHLLC.eq_of_all_hasNoLoansOrBorrows {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs)
    (hall : ∀ x ∈ vs, x.hasNoLoansOrBorrows = Bool.true) :
    Ω' = Ω ∧ pairs = [] ∧ shrPairs = [] := by
  induction hrel with
  | nil _ => exact ⟨rfl, rfl, rfl⟩
  | plain _ _ ih =>
    exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
  | sharedBorrow =>
    have hfalse := hall _ List.mem_cons_self
    simp [Val.hasNoLoansOrBorrows] at hfalse
  | mutBorrow =>
    have hfalse := hall _ List.mem_cons_self
    simp [Val.hasNoLoansOrBorrows] at hfalse

theorem ToAbs.noLoans_and_vals_plain_of_noBorBot {w : Val} {As_inner : List RegionAbs}
    (hto : ToAbs w As_inner)
    (hnoBorBot : w.hasNoBorrowsOrBot = Bool.true)
    (hnoShr : ∀ ℓ y, .loanShr ℓ y ∉ As_inner.flatMap RegionAbs.vals)
    (hnoMut : ∀ ℓ τ', .loanMut ℓ τ' ∉ As_inner.flatMap RegionAbs.vals) :
    w.hasNoLoansOrBorrows = Bool.true ∧
      (∀ x ∈ As_inner.flatMap RegionAbs.vals, x.hasNoLoansOrBorrows = Bool.true) := by
  induction hto with
  | empty hplain =>
    exact ⟨hplain, by simp⟩
  | plain _ _ hplain =>
    have hp := Val.hasNoLoansOrBorrows_of_isPlainVal' hplain
    exact ⟨hp, by simp [hp]⟩
  | sumLeft _ ih =>
    exact ih hnoBorBot hnoShr hnoMut
  | sumRight _ ih =>
    exact ih hnoBorBot hnoShr hnoMut
  | pair _ _ _ ih_l ih_r =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnoBorBot
    simp only [List.flatMap_append, List.mem_append, not_or] at hnoShr hnoMut
    obtain ⟨hl₁, hl₂⟩ := ih_l hnoBorBot.1 (fun ℓ y => (hnoShr ℓ y).1) (fun ℓ τ' => (hnoMut ℓ τ').1)
    obtain ⟨hr₁, hr₂⟩ := ih_r hnoBorBot.2 (fun ℓ y => (hnoShr ℓ y).2) (fun ℓ τ' => (hnoMut ℓ τ').2)
    refine ⟨by simp [Val.hasNoLoansOrBorrows, hl₁, hr₁], ?_⟩
    intro x hx
    rw [List.flatMap_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hl₂ x hx
    · exact hr₂ x hx
  | sharedBorrow =>
    simp [Val.hasNoBorrowsOrBot] at hnoBorBot
  | sharedLoan _ _ ℓ y =>
    exact False.elim (hnoShr ℓ y (by simp))
  | mutLoan _ _ ℓ τ' =>
    exact False.elim (hnoMut ℓ τ' (by simp))
  | mutBorrow =>
    simp [Val.hasNoBorrowsOrBot] at hnoBorBot

inductive ExtractedToAbs (A : RegionAbs) (v : Val) (As' : List RegionAbs) : Prop where
  | plainCase
      (hvals : ∀ x ∈ A.vals, x.hasNoLoansOrBorrows = Bool.true)
      (hto' : ToAbs v As')
  | sharedBorrowCase (vh : ValHole) (ℓ : Loan) (τ : Ty)
      (hvals : A.vals = [.borrowShr ℓ τ])
      (hlook : v.lookup vh = some (.borrowShr ℓ τ))
      (hnoBor : ∀ h₀ : Hole, h₀.insideBorrowedValue = Bool.false →
        (h₀.append vh).insideBorrowedValue = Bool.false)
      (hupd_to : ∀ v', v.update vh (.bot (.ref 0 τ)) = some v' → ToAbs v' As')
  | mutBorrowCase (vh : ValHole) (ℓ : Loan) (w : Val) (τ : Ty) (vs_rest : List Val)
      (hvals : A.vals = .borrowMut ℓ (.ignored τ) :: vs_rest)
      (hrest_plain : ∀ x ∈ vs_rest, x.hasNoLoansOrBorrows = Bool.true)
      (hlook : v.lookup vh = some (.borrowMut ℓ w))
      (hw_plain : w.isPlainVal = Bool.true)
      (hw_size : w.sizeof = τ.sizeof)
      (hw_ty : w.ty = τ)
      (hnoBor : ∀ h₀ : Hole, h₀.insideBorrowedValue = Bool.false →
        (h₀.append vh).insideBorrowedValue = Bool.false)
      (hupd_to : ∀ v', v.update vh (.bot (.refMut 0 τ)) = some v' → ToAbs v' As')

theorem Val.isPlainVal_of_hasNoBorrowsOrBot_of_hasNoLoansOrBorrows {w : Val}
    (h1 : w.hasNoBorrowsOrBot = Bool.true) (h2 : w.hasNoLoansOrBorrows = Bool.true) :
    w.isPlainVal = Bool.true := by
  induction w with
  | lit _ | sym _ _ => rfl
  | bot _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.hasNoBorrowsOrBot] at h1
  | loanMut _ _ | loanShr _ _ =>
    simp [Val.hasNoLoansOrBorrows] at h2
  | left _ _ ih =>
    simp only [Val.hasNoBorrowsOrBot, Val.hasNoLoansOrBorrows, Val.isPlainVal] at h1 h2 ⊢
    exact ih h1 h2
  | right _ _ ih =>
    simp only [Val.hasNoBorrowsOrBot, Val.hasNoLoansOrBorrows, Val.isPlainVal] at h1 h2 ⊢
    exact ih h1 h2
  | pair _ _ ih1 ih2 =>
    simp only [Val.hasNoBorrowsOrBot, Val.hasNoLoansOrBorrows, Val.isPlainVal, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨ih1 h1.1 h2.1, ih2 h1.2 h2.2⟩

theorem ToAbs.extract_mem {v : Val} {As : List RegionAbs} {A : RegionAbs}
    (hto : ToAbs v As)
    (hmem : A ∈ As)
    (hnoShr : ∀ ℓ y, .loanShr ℓ y ∉ A.vals)
    (hnoMut : ∀ ℓ τ', .loanMut ℓ τ' ∉ A.vals) :
    ExtractedToAbs A v (As.filter (fun B => B.absId != A.absId)) := by
  induction hto with
  | empty => cases hmem
  | plain absId regions hplain =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil]
    exact .plainCase
      (by intro x hx; simp only [List.mem_singleton] at hx; subst hx
          exact Val.hasNoLoansOrBorrows_of_isPlainVal' hplain)
      (.empty (Val.hasNoLoansOrBorrows_of_isPlainVal' hplain))
  | sharedBorrow absId regions ℓ τ =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil]
    refine .sharedBorrowCase .here ℓ τ rfl rfl (fun _ h => h) ?_
    intro v' hv'
    simp only [Val.update, Option.some.injEq] at hv'
    subst hv'
    exact .empty rfl
  | sharedLoan _ _ ℓ y =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact False.elim (hnoShr ℓ y (by simp))
  | mutLoan _ _ ℓ τ' =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact False.elim (hnoMut ℓ τ' (by simp))
  | @mutBorrow ℓ w As_inner absId regions τ hnoBorBot hinner _ hsize hty =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil]
    obtain ⟨hw_noLB, hrest_plain⟩ :=
      ToAbs.noLoans_and_vals_plain_of_noBorBot hinner hnoBorBot
        (fun ℓ' y h => hnoShr ℓ' y (List.mem_cons_of_mem _ h))
        (fun ℓ' τ' h => hnoMut ℓ' τ' (List.mem_cons_of_mem _ h))
    refine .mutBorrowCase .here ℓ w τ (As_inner.flatMap RegionAbs.vals)
      rfl hrest_plain rfl (Val.isPlainVal_of_hasNoBorrowsOrBot_of_hasNoLoansOrBorrows hnoBorBot hw_noLB) hsize hty (fun _ h => h) ?_
    intro v' hv'
    simp only [Val.update, Option.some.injEq] at hv'
    subst hv'
    exact .empty rfl
  | @sumLeft v₀ τ₁ As₀ _ ih =>
    rcases ih hmem with ⟨hvals, hto'⟩ | ⟨vh, ℓ, τ, hvals, hlook, hnoBor, hupd_to⟩ |
      ⟨vh, ℓ, w, τ, vs_rest, hvals, hrest_plain, hlook, hw_plain, hw_size, hw_ty, hnoBor, hupd_to⟩
    · exact .plainCase hvals (.sumLeft hto')
    · refine .sharedBorrowCase (Hole.ValHole.prepend .left vh) ℓ τ hvals
        (by rw [Val.lookup_prepend]; exact hlook)
        (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
        ?_
      intro v' hv'
      rw [Val.update_prepend] at hv'
      cases hupd₀ : v₀.update vh (.bot (.ref 0 τ)) with
      | none => simp [hupd₀] at hv'
      | some v₀' =>
        simp [hupd₀] at hv'
        subst hv'
        exact .sumLeft (hupd_to v₀' hupd₀)
    · refine .mutBorrowCase (Hole.ValHole.prepend .left vh) ℓ w τ vs_rest hvals hrest_plain
        (by rw [Val.lookup_prepend]; exact hlook) hw_plain hw_size hw_ty
        (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
        ?_
      intro v' hv'
      rw [Val.update_prepend] at hv'
      cases hupd₀ : v₀.update vh (.bot (.refMut 0 τ)) with
      | none => simp [hupd₀] at hv'
      | some v₀' =>
        simp [hupd₀] at hv'
        subst hv'
        exact .sumLeft (hupd_to v₀' hupd₀)
  | @sumRight v₀ τ₀ As₀ _ ih =>
    rcases ih hmem with ⟨hvals, hto'⟩ | ⟨vh, ℓ, τ, hvals, hlook, hnoBor, hupd_to⟩ |
      ⟨vh, ℓ, w, τ, vs_rest, hvals, hrest_plain, hlook, hw_plain, hw_size, hw_ty, hnoBor, hupd_to⟩
    · exact .plainCase hvals (.sumRight hto')
    · refine .sharedBorrowCase (Hole.ValHole.prepend .right vh) ℓ τ hvals
        (by rw [Val.lookup_prepend]; exact hlook)
        (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
        ?_
      intro v' hv'
      rw [Val.update_prepend] at hv'
      cases hupd₀ : v₀.update vh (.bot (.ref 0 τ)) with
      | none => simp [hupd₀] at hv'
      | some v₀' =>
        simp [hupd₀] at hv'
        subst hv'
        exact .sumRight (hupd_to v₀' hupd₀)
    · refine .mutBorrowCase (Hole.ValHole.prepend .right vh) ℓ w τ vs_rest hvals hrest_plain
        (by rw [Val.lookup_prepend]; exact hlook) hw_plain hw_size hw_ty
        (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
        ?_
      intro v' hv'
      rw [Val.update_prepend] at hv'
      cases hupd₀ : v₀.update vh (.bot (.refMut 0 τ)) with
      | none => simp [hupd₀] at hv'
      | some v₀' =>
        simp [hupd₀] at hv'
        subst hv'
        exact .sumRight (hupd_to v₀' hupd₀)
  | @pair v_l v_r As_l As_r hl hr hdisj ih_l ih_r =>
    rw [List.filter_append]
    rcases List.mem_append.mp hmem with hmem_l | hmem_r
    · have hfilt_r : As_r.filter (fun B => B.absId != A.absId) = As_r := by
        apply List.filter_eq_self.mpr
        intro B hB
        simp only [bne_iff_ne, ne_eq]
        intro hEq
        exact hdisj A.absId (List.mem_map_of_mem hmem_l) (hEq ▸ List.mem_map_of_mem hB)
      rw [hfilt_r]
      have hdisj' : ∀ id ∈ (As_l.filter (fun B => B.absId != A.absId)).map RegionAbs.absId,
          id ∉ As_r.map RegionAbs.absId := by
        intro id hid
        rw [List.mem_map] at hid
        obtain ⟨B, hB, rfl⟩ := hid
        exact hdisj B.absId (List.mem_map_of_mem (List.mem_filter.mp hB).1)
      rcases ih_l hmem_l with ⟨hvals, hto'⟩ | ⟨vh, ℓ, τ, hvals, hlook, hnoBor, hupd_to⟩ |
        ⟨vh, ℓ, w, τ, vs_rest, hvals, hrest_plain, hlook, hw_plain, hw_size, hw_ty, hnoBor, hupd_to⟩
      · exact .plainCase hvals (.pair hto' hr hdisj')
      · refine .sharedBorrowCase (Hole.ValHole.prepend .fst vh) ℓ τ hvals
          (by rw [Val.lookup_prepend]; exact hlook)
          (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
          ?_
        intro v' hv'
        rw [Val.update_prepend] at hv'
        cases hupd₀ : v_l.update vh (.bot (.ref 0 τ)) with
        | none => simp [hupd₀] at hv'
        | some v_l' =>
          simp [hupd₀] at hv'
          subst hv'
          exact .pair (hupd_to v_l' hupd₀) hr hdisj'
      · refine .mutBorrowCase (Hole.ValHole.prepend .fst vh) ℓ w τ vs_rest hvals hrest_plain
          (by rw [Val.lookup_prepend]; exact hlook) hw_plain hw_size hw_ty
          (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
          ?_
        intro v' hv'
        rw [Val.update_prepend] at hv'
        cases hupd₀ : v_l.update vh (.bot (.refMut 0 τ)) with
        | none => simp [hupd₀] at hv'
        | some v_l' =>
          simp [hupd₀] at hv'
          subst hv'
          exact .pair (hupd_to v_l' hupd₀) hr hdisj'
    · have hfilt_l : As_l.filter (fun B => B.absId != A.absId) = As_l := by
        apply List.filter_eq_self.mpr
        intro B hB
        simp only [bne_iff_ne, ne_eq]
        intro hEq
        exact hdisj B.absId (List.mem_map_of_mem hB) (hEq ▸ List.mem_map_of_mem hmem_r)
      rw [hfilt_l]
      have hdisj' : ∀ id ∈ As_l.map RegionAbs.absId,
          id ∉ (As_r.filter (fun B => B.absId != A.absId)).map RegionAbs.absId := by
        intro id hid hmem_map
        rw [List.mem_map] at hid hmem_map
        obtain ⟨B, hB, rfl⟩ := hmem_map
        exact hdisj B.absId (by obtain ⟨C, hC, hEq⟩ := hid; exact hEq ▸ List.mem_map_of_mem hC) (List.mem_map_of_mem (List.mem_filter.mp hB).1)
      rcases ih_r hmem_r with ⟨hvals, hto'⟩ | ⟨vh, ℓ, τ, hvals, hlook, hnoBor, hupd_to⟩ |
        ⟨vh, ℓ, w, τ, vs_rest, hvals, hrest_plain, hlook, hw_plain, hw_size, hw_ty, hnoBor, hupd_to⟩
      · exact .plainCase hvals (.pair hl hto' hdisj')
      · refine .sharedBorrowCase (Hole.ValHole.prepend .snd vh) ℓ τ hvals
          (by rw [Val.lookup_prepend]; exact hlook)
          (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
          ?_
        intro v' hv'
        rw [Val.update_prepend] at hv'
        cases hupd₀ : v_r.update vh (.bot (.ref 0 τ)) with
        | none => simp [hupd₀] at hv'
        | some v_r' =>
          simp [hupd₀] at hv'
          subst hv'
          exact .pair hl (hupd_to v_r' hupd₀) hdisj'
      · refine .mutBorrowCase (Hole.ValHole.prepend .snd vh) ℓ w τ vs_rest hvals hrest_plain
          (by rw [Val.lookup_prepend]; exact hlook) hw_plain hw_size hw_ty
          (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
          ?_
        intro v' hv'
        rw [Val.update_prepend] at hv'
        cases hupd₀ : v_r.update vh (.bot (.refMut 0 τ)) with
        | none => simp [hupd₀] at hv'
        | some v_r' =>
          simp [hupd₀] at hv'
          subst hv'
          exact .pair hl (hupd_to v_r' hupd₀) hdisj'

theorem insideSharedValue_eq_false_of_insideBorrowedValue_eq_false {h : Hole}
    (hnoBor : h.insideBorrowedValue = Bool.false) :
    h.insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hnoBor
    simp only [Hole.insideSharedValue, ih hnoBor.2, Bool.or_false]
    cases δ <;> simp [ValStep.isBorrowed, ValStep.isShared] at hnoBor ⊢

theorem pushAbsList_nil_eq (Ω : State) : Ω.pushAbsList [] = Ω := by
  apply State.ext
  · intro _; rfl
  · simp [State.pushAbsList]

theorem StateRelMEnv.move_unnamed_to_unnamed {S : EnvState} {u_src u_dst : Unnamed} {w : Val}
    (hS : S.WF)
    (hlook : S (.unnamed u_src) = some w)
    (hnoOuter : w.hasOuterLoan = Bool.false)
    (hne : u_src ≠ u_dst)
    (hfresh : S (.unnamed u_dst) = none) :
    ∃ ρ', StateRelMEnv 0 S (S.stepTo ((S.Ω.erase (.unnamed u_src)).set (.unnamed u_dst) w) ρ') ∧
      (∀ σ, ρ'.lookup? (symVar σ) = S.ρ.lookup? (symVar σ)) ∧
      (∀ a, ρ'.lookup? (backVar a) = S.ρ.lookup? (backVar a)) := by
  have hΩ : S.Ω = (S.Ω.erase (.unnamed u_src)).set (.unnamed u_src) w :=
    State.ext (fun id => by
      by_cases h : id = .unnamed u_src
      · subst h; simpa [State.set_self] using hlook
      · simp [State.set_ne _ _ h, State.erase_ne _ h]) rfl
  exact StateRelMEnv.rename_unnamed hS hΩ (State.erase_self _ _)
    (by rw [State.erase_ne _ (fun h => hne (Ident.unnamed.inj h).symm)]; exact hfresh) hnoOuter

theorem StateRelEnv.move_unnamed_to_unnamed {S : EnvState} {u_src u_dst : Unnamed} {w : Val}
    (hS : S.WF) (hlook : S (.unnamed u_src) = some w)
    (hnoOuter : w.hasOuterLoan = Bool.false) (hne : u_src ≠ u_dst) (hfresh : S (.unnamed u_dst) = none) :
    ∃ ρ', StateRelEnv S (S.stepTo ((S.Ω.erase (.unnamed u_src)).set (.unnamed u_dst) w) ρ') ∧
      (∀ σ, ρ'.lookup? (symVar σ) = S.ρ.lookup? (symVar σ)) ∧
      (∀ a, ρ'.lookup? (backVar a) = S.ρ.lookup? (backVar a)) := by
  obtain ⟨ρ', hst, hs, hb⟩ := StateRelMEnv.move_unnamed_to_unnamed hS hlook hnoOuter hne hfresh
  exact ⟨ρ', hst.to_stateRelEnv, hs, hb⟩

private theorem EvalVal.of_evalValWithPrev_plain {Ω : State} {ρ : HLLCEnv} {w : Val} {prev? out : Option HLLC.Val}
    (hp : w.isPlainVal = Bool.true) (hev : EvalValWithPrev Ω ρ w prev? out) :
    EvalVal Ω ρ w out := by
  induction w generalizing prev? out with
  | lit l => cases hev; exact .lit l
  | sym σ τ => cases hev; exact .sym σ τ
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    cases hev with | pair ha hb => exact .pair (iha hp.1 ha) (ihb hp.2 hb)
  | left a τ ih => cases hev with | left _ ha => exact .left τ (ih hp ha)
  | right a τ ih => cases hev with | right _ ha => exact .right τ (ih hp ha)
  | bot _ | ignored _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.isPlainVal] at hp

private theorem Val.activeLoansMut_eq_nil_of_hasNoLoansOrBorrows {w : Val}
    (h : w.hasNoLoansOrBorrows = Bool.true) : w.activeLoansMut = [] ∧ w.activeLoansMutTyped = [] := by
  induction w with
  | lit _ | bot _ | sym _ _ | ignored _ => exact ⟨rfl, rfl⟩
  | left a _ ih | right a _ ih => exact ih h
  | pair a b iha ihb =>
    simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    simp [Val.activeLoansMut, Val.activeLoansMutTyped, (iha h.1).1, (iha h.1).2, (ihb h.2).1, (ihb h.2).2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.hasNoLoansOrBorrows] at h

private theorem reconstructBorrowedVal_of_isPlainVal {w : Val} (hp : w.isPlainVal = Bool.true)
    (e_u : HLLC.Expr) (table : List ((Loan × HLLC.Ty) × Var)) :
    reconstructBorrowedVal w e_u table = e_u := by
  have hnb := Val.hasNoLoansOrBorrows_of_isPlainVal' hp
  cases w with
  | lit _ | sym _ _ => rfl
  | left a _ | right a _ =>
    have ha : a.activeLoansMut = [] := (Val.activeLoansMut_eq_nil_of_hasNoLoansOrBorrows hnb).1
    simp [reconstructBorrowedVal, ha]
  | pair a b =>
    simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at hnb
    simp [reconstructBorrowedVal, (Val.activeLoansMut_eq_nil_of_hasNoLoansOrBorrows hnb.1).1,
      (Val.activeLoansMut_eq_nil_of_hasNoLoansOrBorrows hnb.2).1]
  | bot _ | ignored _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.isPlainVal] at hp

private theorem ToAbs.not_isBot_of_mem {v : Val} {As : List RegionAbs} {A : RegionAbs}
    (hto : ToAbs v As) (hmem : A ∈ As) : v.isBot = Bool.false := by
  cases hto with
  | empty _ => nomatch hmem
  | plain _ _ hp => cases v <;> first | rfl | cases hp
  | _ => rfl

theorem State.removeAbs_pushAbsList_eq {Ω : State} {As : List RegionAbs} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) :
    (Ω.pushAbsList As).removeAbs absId =
      Ω.pushAbsList (As.filter (fun B => B.absId != absId)) := by
  apply State.ext
  · intro _; rfl
  · simp only [State.removeAbs, State.pushAbsList, List.filter_append]
    have hrem : Ω.abs.filter (fun B => B.absId != absId) = Ω.abs := by
      apply List.filter_eq_self.mpr
      intro B hB
      simp only [bne_iff_ne, ne_eq]
      intro hEq
      exact hfresh ⟨B, hB, hEq⟩
    rw [hrem]

private inductive ToAbsEnvExtractResult (Ω : State) (ρ_s : HLLCEnv) (hv : HLLC.Val)
    (v : Val) (As : List RegionAbs) (A : RegionAbs) (idx : Nat) (ρ_out : HLLCEnv) : Prop where
  | plainCase
      (hvals : ∀ x ∈ A.vals, x.hasNoLoansOrBorrows = Bool.true)
      (hto' : ∀ ρ_l, ∃ ρ_l_out,
        ToAbsEnv (.val hv) v (As.filter (fun B => B.absId != A.absId)) ρ_l idx ρ_l_out ∧
        ∀ B ∈ As.filter (fun B => B.absId != A.absId),
          ρ_l_out.lookup? (backVar B.absId) = ρ_out.lookup? (backVar B.absId))
  | sharedBorrowCase (vh : ValHole) (ℓ : Loan) (τ : Ty)
      (hvals : A.vals = [.borrowShr ℓ τ])
      (hlook : v.lookup vh = some (.borrowShr ℓ τ))
      (hnoBor : ∀ h₀ : Hole, h₀.insideBorrowedValue = Bool.false →
        (h₀.append vh).insideBorrowedValue = Bool.false)
      (hupd_to : ∀ v', v.update vh (.bot (.ref 0 τ)) = some v' → ∀ ρ_l, ∃ ρ_l_out,
        ToAbsEnv (.val hv) v' (As.filter (fun B => B.absId != A.absId)) ρ_l idx ρ_l_out ∧
        ∀ B ∈ As.filter (fun B => B.absId != A.absId),
          ρ_l_out.lookup? (backVar B.absId) = ρ_out.lookup? (backVar B.absId))
  | mutBorrowCase (vh : ValHole) (ℓ : Loan) (w : Val) (τ : Ty) (vs_rest : List Val)
      (hv_w : HLLC.Val) (idx_A : Nat)
      (hvals : A.vals = .borrowMut ℓ (.ignored τ) :: vs_rest)
      (hrest_plain : ∀ x ∈ vs_rest, x.hasNoLoansOrBorrows = Bool.true)
      (hlook : v.lookup vh = some (.borrowMut ℓ w))
      (hw_plain : w.isPlainVal = Bool.true)
      (hw_size : w.sizeof = τ.sizeof)
      (hw_ty : w.ty = τ)
      (hnoBor : ∀ h₀ : Hole, h₀.insideBorrowedValue = Bool.false →
        (h₀.append vh).insideBorrowedValue = Bool.false)
      (hev_w : EvalVal Ω ρ_s w (some hv_w))
      (hback_A : ρ_out.lookup? (backVar A.absId) =
        some (.lam (tmpVar idx_A) (.letIn (tmpVar (idx_A + 1)) (.var (tmpVar idx_A)) (.val hv_w))))
      (hupd_to : ∀ v', v.update vh (.bot (.refMut 0 τ)) = some v' → ∀ ρ_l, ∃ ρ_l_out,
        ToAbsEnv (.val hv) v' (As.filter (fun B => B.absId != A.absId)) ρ_l idx ρ_l_out ∧
        ∀ B ∈ As.filter (fun B => B.absId != A.absId),
          ρ_l_out.lookup? (backVar B.absId) = ρ_out.lookup? (backVar B.absId))

private theorem ToAbsEnv.extract_val_aux {Ω : State} {ρ_s : HLLCEnv}
    {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs} {ρ_r ρ_out : HLLCEnv} {idx : Nat}
    (hto : ToAbsEnv e_u v As ρ_r idx ρ_out)
    {hv : HLLC.Val} (he_u : e_u = .val hv)
    (hev : EvalValWithPrev Ω ρ_s v (some hv) (some hv))
    {A : RegionAbs} (hmem : A ∈ As)
    (hnoShr : ∀ ℓ y, .loanShr ℓ y ∉ A.vals)
    (hnoMut : ∀ ℓ τ', .loanMut ℓ τ' ∉ A.vals) :
    ToAbsEnvExtractResult Ω ρ_s hv v As A idx ρ_out := by
  induction hto generalizing hv with
  | empty => nomatch hmem
  | plain absId regions hplain =>
    simp only [List.mem_singleton] at hmem; subst hmem
    exact .plainCase
      (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact Val.hasNoLoansOrBorrows_of_isPlainVal' hplain)
      (fun ρ_l => ⟨ρ_l, by simpa using .empty (Val.hasNoLoansOrBorrows_of_isPlainVal' hplain),
        fun _ h => by simp at h⟩)
  | sharedBorrow absId regions ℓ τ =>
    simp only [List.mem_singleton] at hmem; subst hmem
    refine .sharedBorrowCase .here ℓ τ rfl rfl (fun _ h => h) (fun v' hv' ρ_l => ?_)
    simp only [Val.update, Option.some.injEq] at hv'; subst hv'
    exact ⟨ρ_l, by simpa using .empty rfl, fun _ h => by simp at h⟩
  | sharedLoan _ _ ℓ y => simp only [List.mem_singleton] at hmem; subst hmem; exact False.elim (hnoShr ℓ y (by simp))
  | mutLoan _ _ ℓ τ' => simp only [List.mem_singleton] at hmem; subst hmem; exact False.elim (hnoMut ℓ τ' (by simp))
  | @mutBorrow e_cur ℓ w As_inner absId regions τ ρ_cur idx₀ hnoBorBot hinner _ hsize hty =>
    subst he_u
    simp only [List.mem_singleton] at hmem; subst hmem
    obtain ⟨hw_noLB, hrest_plain⟩ := ToAbs.noLoans_and_vals_plain_of_noBorBot hinner hnoBorBot
      (fun ℓ' y h => hnoShr ℓ' y (List.mem_cons_of_mem _ h))
      (fun ℓ' τ' h => hnoMut ℓ' τ' (List.mem_cons_of_mem _ h))
    have hw_plain := Val.isPlainVal_of_hasNoBorrowsOrBot_of_hasNoLoansOrBorrows hnoBorBot hw_noLB
    cases hev with
    | borrowMut _ hev_w =>
      have hloans_nil : (As_inner.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped = [] :=
        List.flatMap_eq_nil_iff.mpr fun x hx => (Val.activeLoansMut_eq_nil_of_hasNoLoansOrBorrows (hrest_plain x hx)).2
      refine .mutBorrowCase .here ℓ w τ (As_inner.flatMap RegionAbs.vals) hv idx₀
        rfl hrest_plain rfl hw_plain hsize hty (fun _ h => h)
        (EvalVal.of_evalValWithPrev_plain hw_plain hev_w) ?_ (fun v' hv' ρ_l => ?_)
      · simp [applyToAbsMutBorrowEnv, hloans_nil, HLLC.Expr.substMany_val,
          reconstructBorrowedVal_of_isPlainVal hw_plain, letTuple]
      · simp only [Val.update, Option.some.injEq] at hv'; subst hv'
        exact ⟨ρ_l, by simpa using .empty rfl, fun _ h => by simp at h⟩
  | @sumLeft e_cur v₀ τ₁ As₀ ρ_cur ρ_out₀ idx₀ _ ih =>
    subst he_u
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with
    | @left _ _ _ a? hev₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      rename_i hv₀; subst hout
      have hproj : projectSumLeftExpr (.val (.inl hv₀)) idx₀ = .val hv₀ := rfl
      rcases ih hproj hev₀ hmem with ⟨hvals, hto'⟩ | ⟨vh, ℓ, τ, hvals, hlook, hnoBor, hupd_to⟩ |
        ⟨vh, ℓ, w, τ, vs_rest, hv_w, idx_A, hvals, hrest_plain, hlook, hw_plain, hw_size, hw_ty, hnoBor, hev_w, hback_A, hupd_to⟩
      · exact .plainCase hvals fun ρ_l => by
          obtain ⟨ρ_l_out, h, hb⟩ := hto' ρ_l; exact ⟨ρ_l_out, .sumLeft h, hb⟩
      · refine .sharedBorrowCase (Hole.ValHole.prepend .left vh) ℓ τ hvals (by rw [Val.lookup_prepend]; exact hlook)
          (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
          fun v' hv' ρ_l => ?_
        rw [Val.update_prepend] at hv'
        cases hupd₀ : v₀.update vh (.bot (.ref 0 τ)) with
        | none => simp [hupd₀] at hv'
        | some v₀' =>
          simp only [hupd₀, Option.map_some, Option.some.injEq] at hv'; subst hv'
          obtain ⟨ρ_l_out, h, hb⟩ := hupd_to v₀' hupd₀ ρ_l; exact ⟨ρ_l_out, .sumLeft h, hb⟩
      · refine .mutBorrowCase (Hole.ValHole.prepend .left vh) ℓ w τ vs_rest hv_w idx_A hvals hrest_plain
          (by rw [Val.lookup_prepend]; exact hlook) hw_plain hw_size hw_ty
          (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
          hev_w hback_A fun v' hv' ρ_l => ?_
        rw [Val.update_prepend] at hv'
        cases hupd₀ : v₀.update vh (.bot (.refMut 0 τ)) with
        | none => simp [hupd₀] at hv'
        | some v₀' =>
          simp only [hupd₀, Option.map_some, Option.some.injEq] at hv'; subst hv'
          obtain ⟨ρ_l_out, h, hb⟩ := hupd_to v₀' hupd₀ ρ_l; exact ⟨ρ_l_out, .sumLeft h, hb⟩
  | @sumRight e_cur v₀ τ₀ As₀ ρ_cur ρ_out₀ idx₀ _ ih =>
    subst he_u
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with
    | @right _ _ _ a? hev₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      rename_i hv₀; subst hout
      have hproj : projectSumRightExpr (.val (.inr hv₀)) idx₀ = .val hv₀ := rfl
      rcases ih hproj hev₀ hmem with ⟨hvals, hto'⟩ | ⟨vh, ℓ, τ, hvals, hlook, hnoBor, hupd_to⟩ |
        ⟨vh, ℓ, w, τ, vs_rest, hv_w, idx_A, hvals, hrest_plain, hlook, hw_plain, hw_size, hw_ty, hnoBor, hev_w, hback_A, hupd_to⟩
      · exact .plainCase hvals fun ρ_l => by
          obtain ⟨ρ_l_out, h, hb⟩ := hto' ρ_l; exact ⟨ρ_l_out, .sumRight h, hb⟩
      · refine .sharedBorrowCase (Hole.ValHole.prepend .right vh) ℓ τ hvals (by rw [Val.lookup_prepend]; exact hlook)
          (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
          fun v' hv' ρ_l => ?_
        rw [Val.update_prepend] at hv'
        cases hupd₀ : v₀.update vh (.bot (.ref 0 τ)) with
        | none => simp [hupd₀] at hv'
        | some v₀' =>
          simp only [hupd₀, Option.map_some, Option.some.injEq] at hv'; subst hv'
          obtain ⟨ρ_l_out, h, hb⟩ := hupd_to v₀' hupd₀ ρ_l; exact ⟨ρ_l_out, .sumRight h, hb⟩
      · refine .mutBorrowCase (Hole.ValHole.prepend .right vh) ℓ w τ vs_rest hv_w idx_A hvals hrest_plain
          (by rw [Val.lookup_prepend]; exact hlook) hw_plain hw_size hw_ty
          (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
          hev_w hback_A fun v' hv' ρ_l => ?_
        rw [Val.update_prepend] at hv'
        cases hupd₀ : v₀.update vh (.bot (.refMut 0 τ)) with
        | none => simp [hupd₀] at hv'
        | some v₀' =>
          simp only [hupd₀, Option.map_some, Option.some.injEq] at hv'; subst hv'
          obtain ⟨ρ_l_out, h, hb⟩ := hupd_to v₀' hupd₀ ρ_l; exact ⟨ρ_l_out, .sumRight h, hb⟩
  | @pair e_cur v_l v_r As_l As_r ρ_cur ρ₁_r ρ_out₀ idx₀ hl hr hdisj ih_l ih_r =>
    subst he_u
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with
    | @pair _ _ _ a? b? hev₀ hev₁ =>
      cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      rename_i hv₀ hv₁; subst hout
      have hp₀ : projectFstExpr (.val (.pair hv₀ hv₁)) = .val hv₀ := rfl
      have hp₁ : projectSndExpr (.val (.pair hv₀ hv₁)) = .val hv₁ := rfl
      rcases List.mem_append.mp hmem with hmem_l | hmem_r
      · have hfilt_r : As_r.filter (fun B => B.absId != A.absId) = As_r :=
          List.filter_eq_self.mpr fun B hB => bne_iff_ne.mpr fun hEq =>
            hdisj A.absId (List.mem_map_of_mem hmem_l) (hEq ▸ List.mem_map_of_mem hB)
        have hdisj' : ∀ id ∈ (As_l.filter (fun B => B.absId != A.absId)).map RegionAbs.absId, id ∉ As_r.map RegionAbs.absId :=
          fun id hid => by obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hid; exact hdisj B.absId (List.mem_map_of_mem (List.mem_filter.mp hB).1)
        have hr_val : ToAbsEnv (.val hv₁) v_r As_r ρ₁_r (idx₀ + 2) ρ_out₀ := hp₁ ▸ hr
        have lift_l : ∀ {v_l' : Val},
            (∀ ρ_l, ∃ ρ_l₁, ToAbsEnv (.val hv₀) v_l' (As_l.filter (fun B => B.absId != A.absId)) ρ_l (idx₀ + 2) ρ_l₁ ∧
              ∀ B ∈ As_l.filter (fun B => B.absId != A.absId), ρ_l₁.lookup? (backVar B.absId) = ρ₁_r.lookup? (backVar B.absId)) →
            ∀ ρ_l, ∃ ρ_l_out, ToAbsEnv (.val (.pair hv₀ hv₁)) (.pair v_l' v_r)
              ((As_l ++ As_r).filter (fun B => B.absId != A.absId)) ρ_l idx₀ ρ_l_out ∧
              ∀ B ∈ (As_l ++ As_r).filter (fun B => B.absId != A.absId),
                ρ_l_out.lookup? (backVar B.absId) = ρ_out₀.lookup? (backVar B.absId) := by
          intro v_l' hgen ρ_l
          rw [List.filter_append, hfilt_r]
          obtain ⟨ρ_l₁, hl', hb₁⟩ := hgen ρ_l
          obtain ⟨ρ_l_out, hr', _, hnotin, hin⟩ := hr_val.reexec_closed (HLLC.Expr.substMany_val hv₁) ρ_l₁
          refine ⟨ρ_l_out, .pair hl' hr' hdisj', fun B hB => ?_⟩
          rcases List.mem_append.mp hB with hBl | hBr
          · have hne_r : ∀ C ∈ As_r, C.absId ≠ B.absId := fun C hC hEq =>
              hdisj' B.absId (List.mem_map_of_mem hBl) (hEq ▸ List.mem_map_of_mem hC)
            exact (hnotin B.absId hne_r).1.trans ((hb₁ B hBl).trans (hnotin B.absId hne_r).2.symm)
          · exact hin B hBr
        rcases ih_l hp₀ hev₀ hmem_l with ⟨hvals, hto'⟩ | ⟨vh, ℓ, τ, hvals, hlook, hnoBor, hupd_to⟩ |
          ⟨vh, ℓ, w, τ, vs_rest, hv_w, idx_A, hvals, hrest_plain, hlook, hw_plain, hw_size, hw_ty, hnoBor, hev_w, hback_A, hupd_to⟩
        · exact .plainCase hvals (lift_l hto')
        · refine .sharedBorrowCase (Hole.ValHole.prepend .fst vh) ℓ τ hvals (by rw [Val.lookup_prepend]; exact hlook)
            (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
            fun v' hv' => ?_
          rw [Val.update_prepend] at hv'
          cases hupd₀ : v_l.update vh (.bot (.ref 0 τ)) with
          | none => simp [hupd₀] at hv'
          | some v_l' => simp only [hupd₀, Option.map_some, Option.some.injEq] at hv'; subst hv'; exact lift_l (hupd_to v_l' hupd₀)
        · have hne_A : ∀ C ∈ As_r, C.absId ≠ A.absId := fun C hC hEq =>
            hdisj A.absId (List.mem_map_of_mem hmem_l) (hEq ▸ List.mem_map_of_mem hC)
          have hback_A' : ρ_out₀.lookup? (backVar A.absId) = _ :=
            ((hr_val.reexec_closed (HLLC.Expr.substMany_val hv₁) ρ₁_r).choose_spec.2.2.1 A.absId hne_A).2.trans hback_A
          refine .mutBorrowCase (Hole.ValHole.prepend .fst vh) ℓ w τ vs_rest hv_w idx_A hvals hrest_plain
            (by rw [Val.lookup_prepend]; exact hlook) hw_plain hw_size hw_ty
            (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
            hev_w hback_A' fun v' hv' => ?_
          rw [Val.update_prepend] at hv'
          cases hupd₀ : v_l.update vh (.bot (.refMut 0 τ)) with
          | none => simp [hupd₀] at hv'
          | some v_l' => simp only [hupd₀, Option.map_some, Option.some.injEq] at hv'; subst hv'; exact lift_l (hupd_to v_l' hupd₀)
      · have hfilt_l : As_l.filter (fun B => B.absId != A.absId) = As_l :=
          List.filter_eq_self.mpr fun B hB => bne_iff_ne.mpr fun hEq =>
            hdisj B.absId (List.mem_map_of_mem hB) (hEq ▸ List.mem_map_of_mem hmem_r)
        have hdisj' : ∀ id ∈ As_l.map RegionAbs.absId, id ∉ (As_r.filter (fun B => B.absId != A.absId)).map RegionAbs.absId :=
          fun id hid hmem_map => by obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hmem_map; exact hdisj B.absId hid (List.mem_map_of_mem (List.mem_filter.mp hB).1)
        have hl_val : ToAbsEnv (.val hv₀) v_l As_l ρ_cur (idx₀ + 2) ρ₁_r := hp₀ ▸ hl
        have hr_val : ToAbsEnv (.val hv₁) v_r As_r ρ₁_r (idx₀ + 2) ρ_out₀ := hp₁ ▸ hr
        have lift_r : ∀ {v_r' : Val},
            (∀ ρ_l₁, ∃ ρ_l_out, ToAbsEnv (.val hv₁) v_r' (As_r.filter (fun B => B.absId != A.absId)) ρ_l₁ (idx₀ + 2) ρ_l_out ∧
              ∀ B ∈ As_r.filter (fun B => B.absId != A.absId), ρ_l_out.lookup? (backVar B.absId) = ρ_out₀.lookup? (backVar B.absId)) →
            ∀ ρ_l, ∃ ρ_l_out, ToAbsEnv (.val (.pair hv₀ hv₁)) (.pair v_l v_r')
              ((As_l ++ As_r).filter (fun B => B.absId != A.absId)) ρ_l idx₀ ρ_l_out ∧
              ∀ B ∈ (As_l ++ As_r).filter (fun B => B.absId != A.absId),
                ρ_l_out.lookup? (backVar B.absId) = ρ_out₀.lookup? (backVar B.absId) := by
          intro v_r' hgen ρ_l
          rw [List.filter_append, hfilt_l]
          obtain ⟨ρ_l₁, hl', _, _, hin_l⟩ := hl_val.reexec_closed (HLLC.Expr.substMany_val hv₀) ρ_l
          obtain ⟨ρ_l_out, hr', hb_r⟩ := hgen ρ_l₁
          refine ⟨ρ_l_out, .pair hl' hr' hdisj', fun B hB => ?_⟩
          rcases List.mem_append.mp hB with hBl | hBr
          · have hne_r' : ∀ C ∈ As_r.filter (fun D => D.absId != A.absId), C.absId ≠ B.absId := fun C hC hEq =>
              hdisj' B.absId (List.mem_map_of_mem hBl) (hEq ▸ List.mem_map_of_mem hC)
            have hne_r : ∀ C ∈ As_r, C.absId ≠ B.absId := fun C hC hEq =>
              hdisj B.absId (List.mem_map_of_mem hBl) (hEq ▸ List.mem_map_of_mem hC)
            have h₁ := ((hr'.reexec_closed (HLLC.Expr.substMany_val hv₁) ρ_l₁).choose_spec.2.2.1 B.absId hne_r').2
            have h₂ := ((hr_val.reexec_closed (HLLC.Expr.substMany_val hv₁) ρ₁_r).choose_spec.2.2.1 B.absId hne_r).2
            exact h₁.trans ((hin_l B hBl).trans h₂.symm)
          · exact hb_r B hBr
        rcases ih_r hp₁ hev₁ hmem_r with ⟨hvals, hto'⟩ | ⟨vh, ℓ, τ, hvals, hlook, hnoBor, hupd_to⟩ |
          ⟨vh, ℓ, w, τ, vs_rest, hv_w, idx_A, hvals, hrest_plain, hlook, hw_plain, hw_size, hw_ty, hnoBor, hev_w, hback_A, hupd_to⟩
        · exact .plainCase hvals (lift_r hto')
        · refine .sharedBorrowCase (Hole.ValHole.prepend .snd vh) ℓ τ hvals (by rw [Val.lookup_prepend]; exact hlook)
            (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
            fun v' hv' => ?_
          rw [Val.update_prepend] at hv'
          cases hupd₀ : v_r.update vh (.bot (.ref 0 τ)) with
          | none => simp [hupd₀] at hv'
          | some v_r' => simp only [hupd₀, Option.map_some, Option.some.injEq] at hv'; subst hv'; exact lift_r (hupd_to v_r' hupd₀)
        · refine .mutBorrowCase (Hole.ValHole.prepend .snd vh) ℓ w τ vs_rest hv_w idx_A hvals hrest_plain
            (by rw [Val.lookup_prepend]; exact hlook) hw_plain hw_size hw_ty
            (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
            hev_w hback_A fun v' hv' => ?_
          rw [Val.update_prepend] at hv'
          cases hupd₀ : v_r.update vh (.bot (.refMut 0 τ)) with
          | none => simp [hupd₀] at hv'
          | some v_r' => simp only [hupd₀, Option.map_some, Option.some.injEq] at hv'; subst hv'; exact lift_r (hupd_to v_r' hupd₀)

private theorem EvalValWithPrev.update_bot {Ω : State} {ρ : HLLCEnv} {v v' : Val}
    {vh : ValHole} {τ_b : Ty} {hv : HLLC.Val}
    (hev : EvalValWithPrev Ω ρ v (some hv) (some hv))
    (hupd : v.update vh (.bot τ_b) = some v') :
    EvalValWithPrev Ω ρ v' (some hv) (some hv) := by
  induction v generalizing v' vh hv with
  | lit _ | bot _ | sym _ _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact .bot τ_b (some hv)
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp at hupd
  | left v₀ τ₁ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact .bot τ_b (some hv)
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp only [reduceCtorEq] at hupd
      cases h₀ : v₀.update vh' (.bot τ_b) <;> simp only [h₀, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hupd; subst hupd
      generalize hout : (some hv : Option HLLC.Val) = out at hev
      cases hev with | @left _ _ _ a? hev₀ =>
        cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
        subst hout; exact .left τ₁ (ih hev₀ h₀)
  | right v₀ τ₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact .bot τ_b (some hv)
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp only [reduceCtorEq] at hupd
      cases h₀ : v₀.update vh' (.bot τ_b) <;> simp only [h₀, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hupd; subst hupd
      generalize hout : (some hv : Option HLLC.Val) = out at hev
      cases hev with | @right _ _ _ a? hev₀ =>
        cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
        subst hout; exact .right τ₀ (ih hev₀ h₀)
  | borrowMut ℓ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact .bot τ_b (some hv)
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp only [reduceCtorEq] at hupd
      cases h₀ : v₀.update vh' (.bot τ_b) <;> simp only [h₀, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hupd; subst hupd
      cases hev with | borrowMut _ hev₀ => exact .borrowMut ℓ (ih hev₀ h₀)
  | loanShr ℓ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact .bot τ_b (some hv)
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp only [reduceCtorEq] at hupd
      cases h₀ : v₀.update vh' (.bot τ_b) <;> simp only [h₀, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hupd; subst hupd
      cases hev with | loanShr _ hev₀ => exact .loanShr ℓ (ih hev₀ h₀)
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact .bot τ_b (some hv)
    · rw [Val.update_prepend] at hupd
      generalize hout : (some hv : Option HLLC.Val) = out at hev
      cases hev with | @pair _ _ _ a? b? hev₀ hev₁ =>
        cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
        subst hout
        cases δ₀ <;> simp only [reduceCtorEq] at hupd
        · cases h₀ : v₀.update vh' (.bot τ_b) <;> simp only [h₀, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hupd; subst hupd
          exact .pair (ih₀ hev₀ h₀) hev₁
        · cases h₁ : v₁.update vh' (.bot τ_b) <;> simp only [h₁, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hupd; subst hupd
          exact .pair hev₀ (ih₁ hev₁ h₁)

private theorem Hole.rootIdent?_append_id (id : Ident) (vh : ValHole) :
    ((Hole.id id).append vh).rootIdent? = some id := by
  induction vh with | here => rfl | step _ _ ih => exact ih

private theorem moveSub_and_toAbs {S_l : EnvState} {u u_tmp : Unnamed} {v sub : Val}
    {vh : ValHole} {τ_b : Ty} {As' : List RegionAbs} {hv_u : HLLC.Val} {ρ_out : HLLCEnv}
    (hS_l : S_l.WF) (hlook : S_l (.unnamed u) = some v)
    (hρ_u : S_l.ρ.lookup? (anonVar u) = some hv_u)
    (hev_u : EvalValWithPrev S_l.Ω S_l.ρ v (some hv_u) (some hv_u))
    (hne_u_tmp : u ≠ u_tmp) (hfresh_tmp_l : S_l (.unnamed u_tmp) = none)
    (hlook_vh : v.lookup vh = some sub)
    (hnoOuter : sub.hasOuterLoan = Bool.false)
    (hnotBot : sub.isBot = Bool.false)
    (hsize : sub.sizeof = τ_b.sizeof)
    (hty : EqUpToRegions (stateValTy S_l.Ω sub) τ_b)
    (hnoBor_vh : ∀ h₀ : Hole, h₀.insideBorrowedValue = Bool.false →
      (h₀.append vh).insideBorrowedValue = Bool.false)
    (hfresh' : ∀ B ∈ As', S_l.FreshAbsId B.absId)
    (hupd_to : ∀ v', v.update vh (.bot τ_b) = some v' → ∀ ρ_l, ∃ ρ_l_out,
      ToAbsEnv (.val hv_u) v' As' ρ_l 0 ρ_l_out ∧
      ∀ B ∈ As', ρ_l_out.lookup? (backVar B.absId) = ρ_out.lookup? (backVar B.absId)) :
    ∃ ρ₂, StateRelMEnv 0 S_l
        (S_l.stepTo (((S_l.Ω.erase (.unnamed u)).pushAbsList As').set (.unnamed u_tmp) sub) ρ₂) ∧
      (∀ σ, ρ₂.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ)) ∧
      (∀ b, (∀ B ∈ As', B.absId ≠ b) → ρ₂.lookup? (backVar b) = S_l.ρ.lookup? (backVar b)) ∧
      (∀ B ∈ As', ρ₂.lookup? (backVar B.absId) = ρ_out.lookup? (backVar B.absId)) := by
  obtain ⟨v', hv'_upd, _⟩ := Val.update_lookup_self v vh hlook_vh (.bot τ_b)
  let h := (Hole.id (.unnamed u)).append vh
  have hlook_root : S_l.Ω.lookup (.id (.unnamed u)) = some v := hlook
  have hlook_h : S_l.lookup h = some sub := (State.lookup_append hlook_root vh).trans hlook_vh
  have hupd_h : S_l.Ω.update h (.bot τ_b) = some (S_l.Ω.set (.unnamed u) v') :=
    State.update_append hlook_root vh hv'_upd
  have hnotInBor : h.insideBorrowedValue = Bool.false := hnoBor_vh _ rfl
  have hnotInAbs : h.insideAbs = Bool.false := by simp [h, Hole.insideAbs_append]; rfl
  have hfresh_tmp₁ : (S_l.Ω.set (.unnamed u) v') (.unnamed u_tmp) = none := by
    rw [State.set_ne _ _ (fun e => hne_u_tmp (Ident.unnamed.inj e).symm)]; exact hfresh_tmp_l
  obtain ⟨hv?, heval_h⟩ := EvalHoleOrVal.exists_of_wf hS_l h fun _ hc => containsBorrowShrRes_of_lookup hlook_h hc
  obtain ⟨e_v, he_v⟩ := heval_h.toHoleOrValToExprHLLC
  have hhllc := StateRelHLLC.moveValue (k_r := .val (.lit .unit)) hlook_h hnoOuter hnotInBor hnotInAbs
    hupd_h hfresh_tmp₁ he_v hsize hnotBot hty
  let Ω_mid := (S_l.Ω.set (.unnamed u) v').set (.unnamed u_tmp) sub
  let ρ_in := S_l.ρ.setOpt (anonVar u_tmp) hv?
  have hfind_mid : ∀ ℓ, Ω_mid.findSharedLoanVal? ℓ = S_l.Ω.findSharedLoanVal? ℓ := fun ℓ =>
    findSharedLoanVal?_hole_relocate hS_l.wf_Ω.allUniqueAbs hS_l.uniqueLoanShr
      (insideSharedValue_of_insideBorrowedValue_false hnotInBor)
      hlook_h hupd_h hfresh_tmp₁ rfl (Nat.le_refl _) rfl
  obtain ⟨ρ₁, href₁⟩ := RefreshHoleRootEnv.exists_of_wf_find hS_l
    (hhllc.preserves_wf hS_l.wf_Ω) (hhllc.preserves_uniqueLoanShr hS_l.wf_Ω.allUniqueAbs hS_l.uniqueLoanShr)
    h ρ_in (fun ℓ _ => hfind_mid ℓ)
  have hsym_in : ∀ σ, ρ_in.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ) := fun σ =>
    HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u_tmp σ).symm hv?
  have hback_in : ∀ a, ρ_in.lookup? (backVar a) = S_l.ρ.lookup? (backVar a) := fun a =>
    HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u_tmp a).symm hv?
  have hstep₁ : StateRelMEnv 0 S_l (S_l.stepTo Ω_mid ρ₁) :=
    .moveValue hlook_h hnoOuter hnotInBor hnotInAbs hupd_h hfresh_tmp₁ heval_h href₁ hsize hnotBot hty
  have hρ_in_u : ρ_in.lookup? (anonVar u) = some hv_u :=
    (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (mt anonVar_inj.mp hne_u_tmp) hv?).trans hρ_u
  have hev_mid : EvalValWithPrev Ω_mid ρ_in v' (some hv_u) (some hv_u) :=
    (hev_u.congr_find_and_sym hfind_mid (fun σ _ => hsym_in σ) (fun _ _ σ _ _ => hsym_in σ)).update_bot hv'_upd
  have hρ₁_u : ρ₁.lookup? (anonVar u) = some hv_u := by
    cases href₁ with
    | noneRoot hr => have := (Hole.rootIdent?_append_id (.unnamed u) vh).symm.trans hr; cases this
    | someRoot hr hid =>
      rw [Hole.rootIdent?_append_id] at hr; injection hr with hr; subst hr
      cases hid with
      | inactive _ => exact hρ_in_u
      | active hlm _ hevr =>
        have hlu : Ω_mid (.unnamed u) = some v' := by
          simp only [Ω_mid]; rw [State.set_ne _ _ (fun e => hne_u_tmp (Ident.unnamed.inj e)), State.set_self]
        rw [hlu] at hlm; injection hlm with hlm; subst hlm
        dsimp only [identToHLLC] at hevr ⊢
        rw [hρ_in_u] at hevr; obtain rfl := hevr.det hev_mid; simp [HLLCEnv.setOpt]
  have hlook_mid_u : (S_l.stepTo Ω_mid ρ₁) (.unnamed u) = some v' := by
    change Ω_mid (.unnamed u) = some v'
    simp only [Ω_mid]; rw [State.set_ne _ _ (fun e => hne_u_tmp (Ident.unnamed.inj e)), State.set_self]
  obtain ⟨ρ₂, hto₂, hb₂⟩ := hupd_to v' hv'_upd (ρ₁.erase (anonVar u))
  obtain ⟨_, _, hsym₂, hnotin₂, _⟩ := hto₂.reexec_closed (HLLC.Expr.substMany_val hv_u) (ρ₁.erase (anonVar u))
  have hstep₂ : StateRelMEnv 0 (S_l.stepTo Ω_mid ρ₁) (S_l.stepTo ((Ω_mid.erase (.unnamed u)).pushAbsList As') ρ₂) :=
    .toAbs hlook_mid_u (.bound hρ₁_u) hto₂ hto₂.nodup_absId (fun B hB => hfresh' B hB)
  have herase_mid : (Ω_mid.erase (.unnamed u)).pushAbsList As' =
      ((S_l.Ω.erase (.unnamed u)).pushAbsList As').set (.unnamed u_tmp) sub := by
    simp only [Ω_mid]
    rw [State.erase_set_ne _ _ (fun e => hne_u_tmp (Ident.unnamed.inj e).symm), State.erase_set_self]
    exact State.ext (fun _ => rfl) (by simp [State.pushAbsList])
  rw [herase_mid] at hstep₂
  refine ⟨ρ₂, hstep₁.trans_zero_right hstep₂, fun σ => ?_, fun b hb => ?_, hb₂⟩
  · exact (hsym₂ σ).2.trans (by simp [(anonVar_ne_symVar u σ).symm, href₁.lookup?_symVar σ, hsym_in σ])
  · exact (hnotin₂ b hb).2.trans (by simp [(anonVar_ne_backVar u b).symm, href₁.lookup?_backVar b, hback_in b])

theorem StateRelMEnv.endAbstraction_toAbs_mem
    {S_l : EnvState} {Ω'_r : State} {u : Unnamed} {v : Val} {As : List RegionAbs}
    {e_src : HLLC.Expr} {ρ_out ρ'_r : HLLCEnv} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hS_l : S_l.WF)
    (hlook : S_l (.unnamed u) = some v)
    (hsrc : ToAbsSourceExpr S_l.Ω S_l.ρ u v e_src)
    (htoAbs : ToAbsEnv e_src v As (S_l.ρ.erase (anonVar u)) 0 ρ_out)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ B ∈ As, S_l.FreshAbsId B.absId)
    (hnot_ne : ¬ ∀ B ∈ As, B.absId ≠ A.absId)
    (hA : ((S_l.Ω.erase (.unnamed u)).pushAbsList As).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC (((S_l.Ω.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly_r : ApplyReleaseAbsValsEnv (((S_l.Ω.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.absId ρ_out pairs shrPairs ρ'_r) :
    StateRelMEnv 0 S_l ((S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out
  have hS_r : S_r.WF := (StateRelMEnv.toAbs hlook hsrc htoAbs hnodup hfresh).preserves_wf hS_l
  have hA_Sr : S_r.findAbs? A.absId = some A := hA
  have hS'_r : (S_r.stepTo Ω'_r ρ'_r).WF :=
    (ReorgEnv.endAbstraction (m := .llbcPlus) (Or.inl rfl) hA_Sr hrel_vals happly_r (hS_r.wf_Ω.allUniqueAbs.uniqueAbsAt A.absId)).preserves_wf hS_r
  obtain ⟨B₀, hB₀_mem, hB₀_id⟩ : ∃ B ∈ As, B.absId = A.absId :=
    Classical.byContradiction fun hall => hnot_ne fun B hB hEq => hall ⟨B, hB, hEq⟩
  have hfreshA : S_l.FreshAbsId A.absId := hB₀_id ▸ hfresh B₀ hB₀_mem
  have hmemA : A ∈ As := by
    simp only [State.findAbs?, State.pushAbsList, State.erase_abs, List.find?_append] at hA
    have hnone : S_l.Ω.abs.find? (fun B => B.absId == A.absId) = Option.none :=
      List.find?_eq_none.mpr fun C hC hEq => hfreshA ⟨C, hC, eq_of_beq hEq⟩
    rw [hnone, Option.none_or] at hA; exact List.mem_of_find?_eq_some hA
  obtain ⟨hv_u, hρ_u, hev_u⟩ := hS_l.val_coherent (.unnamed u) v hlook (htoAbs.toToAbs.not_isBot_of_mem hmemA)
  have he_src : e_src = .val hv_u := hsrc.det (.bound hρ_u)
  obtain ⟨_, _, hsym_r, hnotin_r, _⟩ := (he_src ▸ htoAbs).reexec_closed (HLLC.Expr.substMany_val hv_u) (S_l.ρ.erase (anonVar u))
  have hsym_out : ∀ σ, ρ_out.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ) :=
    fun σ => (hsym_r σ).2.trans (by simp [(anonVar_ne_symVar u σ).symm])
  have hnotin_out : ∀ b, (∀ B ∈ As, B.absId ≠ b) → ρ_out.lookup? (backVar b) = S_l.ρ.lookup? (backVar b) :=
    fun b hb => (hnotin_r b hb).2.trans (by simp [(anonVar_ne_backVar u b).symm])
  let As' := As.filter (fun B => B.absId != A.absId)
  let Ω_base := (S_l.Ω.erase (.unnamed u)).pushAbsList As'
  have hrem_eq : ((S_l.Ω.erase (.unnamed u)).pushAbsList As).removeAbs A.absId = Ω_base :=
    State.removeAbs_pushAbsList_eq hfreshA
  rw [hrem_eq] at hrel_vals happly_r
  have hfresh' : ∀ B ∈ As', S_l.FreshAbsId B.absId := fun B hB => hfresh B (List.mem_filter.mp hB).1
  have hne_base_A : ∀ B ∈ Ω_base.abs, B.absId ≠ A.absId := fun B hB hEq => by
    rcases List.mem_append.mp hB with hBl | hBr
    · exact hfreshA ⟨B, hBl, hEq⟩
    · exact bne_iff_ne.mp (List.mem_filter.mp hBr).2 hEq
  have hback_r_base : ∀ B ∈ Ω_base.abs, ρ'_r.lookup? (backVar B.absId) = ρ_out.lookup? (backVar B.absId) := by
    intro B hB; cases happly_r with | mk _ hshr =>
      rw [hshr.lookup?_backVar, lookup?_backVar_bindReleaseTupleEnv]
      simp [mt backVar_inj.mp (hne_base_A B hB)]
  rcases htoAbs.extract_val_aux he_src hev_u hmemA
      (fun ℓ y h => ReleaseAbsValsHLLC.not_loanShr_mem hrel_vals h)
      (fun ℓ τ' h => ReleaseAbsValsHLLC.not_loanMut_mem hrel_vals h) with
    ⟨hvals, hto'⟩ | ⟨vh, ℓ, τ, hvals, hlook_vh, hnoBor_vh, hupd_to⟩ |
    ⟨vh, ℓ, w, τ, vs_rest, hv_w, idx_A, hvals, hrest_plain, hlook_vh, hw_plain, hw_size, hw_ty, hnoBor_vh, hev_w, hback_A, hupd_to⟩
  · rcases ReleaseAbsValsHLLC.eq_of_all_hasNoLoansOrBorrows hrel_vals hvals with ⟨rfl, rfl, rfl⟩
    obtain ⟨ρ_l_out, hto_l, hb_l⟩ := hto' (S_l.ρ.erase (anonVar u))
    obtain ⟨_, _, hsym_l, hnotin_l, _⟩ := hto_l.reexec_closed (HLLC.Expr.substMany_val hv_u) (S_l.ρ.erase (anonVar u))
    have hstep_l : StateRelMEnv 0 S_l (S_l.stepTo Ω_base ρ_l_out) :=
      .toAbs hlook (.bound hρ_u) hto_l hto_l.nodup_absId hfresh'
    refine hstep_l.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl (hstep_l.preserves_wf hS_l) hS'_r
      (fun σ _ => ?_) (fun B hB f₀ f₁ hf₀ hf₁ => ?_))
    · cases happly_r with | mk _ hshr =>
      cases hshr
      dsimp [S_r, EnvState.stepTo, bindReleaseTupleEnv]
      exact (hsym_l σ).2.trans (by simp [(anonVar_ne_symVar u σ).symm, symVar_ne_backVar σ A.absId, hsym_out σ])
    · have hEq_b : ρ_l_out.lookup? (backVar B.absId) = ρ'_r.lookup? (backVar B.absId) := by
        rw [hback_r_base B hB]
        rcases List.mem_append.mp hB with hBl | hBr
        · exact (hnotin_l B.absId fun C hC e => hfresh' C hC ⟨B, hBl, e.symm⟩).2.trans
            ((by simp [(anonVar_ne_backVar u B.absId).symm] : (S_l.ρ.erase (anonVar u)).lookup? (backVar B.absId) = _).trans
              (hnotin_out B.absId fun C hC e => hfresh C hC ⟨B, hBl, e.symm⟩).symm)
        · exact hb_l B hBr
      dsimp [S_r, EnvState.stepTo] at hf₀ hf₁; rw [hEq_b, hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
  · rw [hvals] at hrel_vals
    cases hrel_vals with
    | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
    | @sharedBorrow _ _ _ _ _ u' _ _ hfresh_u' hrest =>
      cases hrest with | nil _ =>
        obtain ⟨u_tmp, hgt_tmp, hfresh_tmp_l⟩ := S_l.Ω.exists_fresh_unnamed_gt (max u u')
        have hne_u_tmp : u ≠ u_tmp := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt_tmp)
        have hne_tmp_u' : u_tmp ≠ u' := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hgt_tmp)
        obtain ⟨ρ₂, hstep₁₂, hsym₂, hnotin₂, hb₂⟩ := moveSub_and_toAbs (τ_b := .ref 0 τ) (As' := As')
          hS_l hlook hρ_u hev_u hne_u_tmp hfresh_tmp_l hlook_vh rfl rfl rfl
          (eqUpToRegions_stateValTy_iff.mpr (.refl (.ref 0 τ))) hnoBor_vh hfresh' hupd_to
        have hfresh_base_u' : (Ω_base.set (.unnamed u_tmp) (.borrowShr ℓ τ)) (.unnamed u') = none := by
          rw [State.set_ne _ _ (fun e => hne_tmp_u' (Ident.unnamed.inj e).symm)]; exact hfresh_u'
        obtain ⟨ρ₃, hstep₃, hsym₃, hback₃⟩ := StateRelMEnv.move_unnamed_to_unnamed (hstep₁₂.preserves_wf hS_l)
          (State.set_self _ _ _) rfl hne_tmp_u' hfresh_base_u'
        have hfresh_base_tmp : Ω_base (.unnamed u_tmp) = none := by
          simp only [Ω_base, State.pushAbsList_apply]
          rw [State.erase_ne _ (fun e => hne_u_tmp (Ident.unnamed.inj e).symm)]; exact hfresh_tmp_l
        dsimp only [EnvState.stepTo] at hstep₃
        rw [State.erase_set_of_none hfresh_base_tmp] at hstep₃
        have hstep_l := hstep₁₂.trans_zero_right hstep₃
        refine hstep_l.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl (hstep_l.preserves_wf hS_l) hS'_r
          (fun σ _ => ?_) (fun B hB f₀ f₁ hf₀ hf₁ => ?_))
        · cases happly_r with | mk _ hshr =>
          dsimp [S_r, EnvState.stepTo]
          rw [hshr.lookup?_symVar]; dsimp [bindReleaseTupleEnv]
          simp [symVar_ne_backVar σ A.absId, hsym₃ σ, hsym₂ σ, hsym_out σ]
        · have hB_base : B ∈ Ω_base.abs := hB
          have hEq_b : ρ₃.lookup? (backVar B.absId) = ρ'_r.lookup? (backVar B.absId) := by
            rw [hback₃, hback_r_base B hB_base]
            rcases List.mem_append.mp hB_base with hBl | hBr
            · exact (hnotin₂ B.absId fun C hC e => hfresh' C hC ⟨B, hBl, e.symm⟩).trans
                (hnotin_out B.absId fun C hC e => hfresh C hC ⟨B, hBl, e.symm⟩).symm
            · exact hb₂ B hBr
          dsimp [S_r, EnvState.stepTo] at hf₀ hf₁; rw [hEq_b, hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
  · rw [hvals] at hrel_vals
    cases hrel_vals with
    | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
    | @mutBorrow _ _ _ _ _ u' σ τ' _ _ hfresh_u' hfresh_σ hrest _ hty_ign _ =>
      simp only [Val.ty] at hty_ign; subst hty_ign
      rcases ReleaseAbsValsHLLC.eq_of_all_hasNoLoansOrBorrows hrest hrest_plain with ⟨rfl, rfl, rfl⟩
      obtain ⟨u_tmp, hgt_tmp, hfresh_tmp_l⟩ := S_l.Ω.exists_fresh_unnamed_gt (max u u')
      have hne_u_tmp : u ≠ u_tmp := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt_tmp)
      have hne_tmp_u' : u_tmp ≠ u' := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hgt_tmp)
      obtain ⟨ρ₂, hstep₁₂, hsym₂, hnotin₂, hb₂⟩ := moveSub_and_toAbs (τ_b := .refMut 0 τ) (As' := As')
        hS_l hlook hρ_u hev_u hne_u_tmp hfresh_tmp_l hlook_vh rfl rfl rfl
        (.refMut 0 0 (hw_ty ▸ (eqUpToRegions_stateValTy_iff (Ω := S_l.Ω)).mpr (.refl w.ty))) hnoBor_vh hfresh' hupd_to
      let S₂ := S_l.stepTo (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ w)) ρ₂
      have hlook_sym : S₂.lookup (.step (.id (.unnamed u_tmp)) .borrowMut) = some w := by
        change (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ w)).lookup _ = _; simp [State.lookup]
      have hupd_sym : S₂.Ω.update (.step (.id (.unnamed u_tmp)) .borrowMut) (.sym σ τ) =
          some (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ (.sym σ τ))) := by
        simp [S₂, State.update, State.lookup, State.set_set_self]
      have hstep_sym : StateRelMEnv 0 S₂ (S₂.stepTo (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ (.sym σ τ))) (ρ₂.set (symVar σ) hv_w)) := by
        refine StateRelMEnv.toSymbolic_of_freshOutsideHole (hstep₁₂.preserves_wf hS_l) hlook_sym hw_plain
          (EvalVal.of_isPlainVal hw_plain hev_w (fun σ' _ => hsym₂ σ')) hupd_sym hw_size hw_ty trivial ?_
        intro w' hw' Ω' hupd'
        simp only [S₂, EnvState.stepTo, State.update, State.lookup, State.set_self, State.set_set_self, Option.some.injEq] at hupd'
        subst hupd'
        rintro (⟨id', z, hget, hcon⟩ | hA_con)
        · by_cases hid : id' = .unnamed u_tmp
          · subst hid; rw [State.set_self] at hget; injection hget with hz; subst hz; simp [Val.containsSym, hw'] at hcon
          · rw [State.set_ne _ _ hid] at hget; exact hfresh_σ (Or.inl ⟨id', z, hget, hcon⟩)
        · exact hfresh_σ (Or.inr hA_con)
      have hfresh_base_u' : (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ (.sym σ τ))) (.unnamed u') = none := by
        rw [State.set_ne _ _ (fun e => hne_tmp_u' (Ident.unnamed.inj e).symm)]; exact hfresh_u'
      obtain ⟨ρ₃, hstep₃, hsym₃, hback₃⟩ := StateRelMEnv.move_unnamed_to_unnamed
        (hstep_sym.preserves_wf (hstep₁₂.preserves_wf hS_l)) (State.set_self _ _ _) rfl hne_tmp_u' hfresh_base_u'
      have hfresh_base_tmp : Ω_base (.unnamed u_tmp) = none := by
        simp only [Ω_base, State.pushAbsList_apply]
        rw [State.erase_ne _ (fun e => hne_u_tmp (Ident.unnamed.inj e).symm)]; exact hfresh_tmp_l
      dsimp only [EnvState.stepTo] at hstep₃
      rw [State.erase_set_of_none hfresh_base_tmp] at hstep₃
      have hstep_l := (hstep₁₂.trans_zero_right hstep_sym).trans_zero_right hstep₃
      refine hstep_l.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl (hstep_l.preserves_wf hS_l) hS'_r
        (fun σ₀ _ => ?_) (fun B hB f₀ f₁ hf₀ hf₁ => ?_))
      · cases happly_r with | mk heval_cl hshr =>
        cases hshr
        have happ_eq : ((HLLC.Expr.app (.var (backVar A.absId)) (.val (.lit .unit))).substMany ρ_out) =
            .app (.val (.lam (tmpVar idx_A) (.letIn (tmpVar (idx_A + 1)) (.var (tmpVar idx_A)) (.val hv_w)))) (.val (.lit .unit)) := by
          simp [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, hback_A]
        rw [happ_eq] at heval_cl
        have hev_pure : EvalPureHLLC
            (.app (.val (.lam (tmpVar idx_A) (.letIn (tmpVar (idx_A + 1)) (.var (tmpVar idx_A)) (.val hv_w)))) (.val (.lit .unit)))
            (some hv_w) := by
          refine .val (.appVal (n := 1) (.val 1 _) (.val 1 _) ?_)
          have hne_t : tmpVar (idx_A + 1) ≠ tmpVar idx_A := mt tmpVar_inj.mp (by omega)
          simpa [HLLC.Expr.subst, hne_t] using HLLC.StepEval.letVal (n := 0) (.val 0 (.lit .unit))
            (by simpa [HLLC.Expr.subst] using HLLC.StepEval.val (prog := []) 0 hv_w)
        cases heval_cl.det hev_pure
        dsimp [S_r, EnvState.stepTo, bindReleaseTupleEnv]
        rw [hsym₃]
        by_cases hσ : σ₀ = σ
        · subst hσ; simp [(anonVar_ne_symVar u' σ₀).symm]
        · simp [mt symVar_inj.mp hσ, (anonVar_ne_symVar u' σ₀).symm, symVar_ne_backVar σ₀ A.absId, hsym₂ σ₀, hsym_out σ₀]
      · have hB_base : B ∈ Ω_base.abs := hB
        have hEq_b : ρ₃.lookup? (backVar B.absId) = ρ'_r.lookup? (backVar B.absId) := by
          rw [hback₃, hback_r_base B hB_base]
          dsimp only [S₂, EnvState.stepTo]
          simp only [HLLCEnv.lookup?_set, (symVar_ne_backVar σ B.absId).symm, ↓reduceIte]
          rcases List.mem_append.mp hB_base with hBl | hBr
          · exact (hnotin₂ B.absId fun C hC e => hfresh' C hC ⟨B, hBl, e.symm⟩).trans
              (hnotin_out B.absId fun C hC e => hfresh C hC ⟨B, hBl, e.symm⟩).symm
          · exact hb₂ B hBr
        dsimp [S_r, EnvState.stepTo] at hf₀ hf₁; rw [hEq_b, hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _

theorem ReorgEnv.endAbstraction_toAbs_mem_holds
    {S_l : EnvState} {Ω'_r : State} {u : Unnamed} {v : Val} {As : List RegionAbs}
    {e_src : HLLC.Expr} {ρ_out ρ'_r : HLLCEnv} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hS_l : S_l.WF) (hlook : S_l (.unnamed u) = some v)
    (hsrc : ToAbsSourceExpr S_l.Ω S_l.ρ u v e_src)
    (htoAbs : ToAbsEnv e_src v As (S_l.ρ.erase (anonVar u)) 0 ρ_out)
    (hnodup : (As.map RegionAbs.absId).Nodup) (hfresh : ∀ B ∈ As, S_l.FreshAbsId B.absId)
    (hnot_ne : ¬ ∀ B ∈ As, B.absId ≠ A.absId)
    (hA : ((S_l.Ω.erase (.unnamed u)).pushAbsList As).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC (((S_l.Ω.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly_r : ApplyReleaseAbsValsEnv (((S_l.Ω.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.absId ρ_out pairs shrPairs ρ'_r) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelEnv S'_l ((S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out).stepTo Ω'_r ρ'_r) :=
  ⟨S_l, .none, (StateRelMEnv.endAbstraction_toAbs_mem hS_l hlook hsrc htoAbs hnodup hfresh hnot_ne hA hrel_vals happly_r).to_stateRelEnv⟩



/-! ### 1. Uniqueness of `absId`s & Inverse Freshness Across `State.update` -/

theorem RegionAbs.eq_of_countP_le_one {abs : List RegionAbs} {absId : AbsId}
    (hcnt : abs.countP (fun B => B.absId == absId) ≤ 1)
    {A B : RegionAbs} (hA : A ∈ abs) (hB : B ∈ abs)
    (hA_id : A.absId = absId) (hB_id : B.absId = absId) :
    B = A := by
  induction abs with
  | nil => nomatch hA
  | cons hd tl ih =>
    simp only [List.countP_cons] at hcnt
    rcases List.mem_cons.mp hA with rfl | hA_tl <;>
    rcases List.mem_cons.mp hB with rfl | hB_tl
    · rfl
    · have hhd : (A.absId == absId) = Bool.true := beq_iff_eq.mpr hA_id
      simp only [hhd, ↓reduceIte] at hcnt
      have hpos : 0 < tl.countP (fun C => C.absId == absId) :=
        List.countP_pos_iff.mpr ⟨B, hB_tl, beq_iff_eq.mpr hB_id⟩
      omega
    · have hhd : (B.absId == absId) = Bool.true := beq_iff_eq.mpr hB_id
      simp only [hhd, ↓reduceIte] at hcnt
      have hpos : 0 < tl.countP (fun C => C.absId == absId) :=
        List.countP_pos_iff.mpr ⟨A, hA_tl, beq_iff_eq.mpr hA_id⟩
      omega
    · exact ih (Nat.le_trans (Nat.le_add_right _ _) hcnt) hA_tl hB_tl

theorem State.FreshSym.of_lookup_false_update {Ω Ω' : State} {h : Hole} {u w : Val} {σ : SymId}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (hu : u.containsSym σ = Bool.false)
    (huniq : ∀ absId, h.root.absId? = some absId → Ω.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hfresh' : Ω'.FreshSym σ) :
    Ω.FreshSym σ := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [h_eq] at hlook hupd
  cases hlook₀ : Ω.lookup (Hole.ofRoot h.root) with
  | none =>
    rw [State.lookup_append_none hlook₀] at hlook
    contradiction
  | some v₀ =>
    rw [State.lookup_append hlook₀] at hlook
    obtain ⟨v₀', hv₀_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
    rintro (⟨id, z, hget, hcon⟩ | ⟨B, hB, hcon⟩)
    · cases hr : h.root with
      | abs absId idx =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update] at hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hupd₀
        | some A =>
          simp only [hfind] at hupd₀
          split at hupd₀ <;> try contradiction
          simp only [Option.some.injEq] at hupd₀
          subst hupd₀
          exact hfresh' (Or.inl ⟨id, z, hget, hcon⟩)
      | id id₀ =>
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update, Option.some.injEq] at hlook₀ hupd₀
        subst hupd₀
        by_cases hid : id = id₀
        · subst hid
          rw [hlook₀] at hget
          injection hget with hz; subst hz
          have hcon' := Val.containsSym_of_lookup_false_update hlook hv₀_upd hu hcon
          exact hfresh' (Or.inl ⟨id, v₀', State.set_self _ _ _, hcon'⟩)
        · exact hfresh' (Or.inl ⟨id, z, by rw [State.set_ne _ _ hid, hget], hcon⟩)
    · cases hr : h.root with
      | id id₀ =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update, Option.some.injEq] at hupd₀
        subst hupd₀
        exact hfresh' (Or.inr ⟨B, hB, hcon⟩)
      | abs absId idx =>
        have hcnt := huniq absId (by simp [hr, HoleRoot.absId?])
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update] at hlook₀ hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hlook₀
        | some A =>
          simp only [hfind] at hlook₀ hupd₀
          have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
          subst hupd₀
          have ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hfind
          by_cases hBeq : B.absId == absId
          · have hBA : B = A :=
              RegionAbs.eq_of_countP_le_one hcnt hA_mem hB hA_id (eq_of_beq hBeq)
            subst hBA
            simp only [RegionAbs.containsSym, List.any_eq_true] at hcon
            obtain ⟨z, hz, hz_con⟩ := hcon
            obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hz
            have hB'_mem : { B with vals := B.vals.set idx v₀' } ∈
                (Ω.updateAbsVals absId (B.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            by_cases hj : j = idx
            · subst hj
              have hv₀_eq : B.vals[j] = v₀ := by
                rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hlook₀
                exact hlook₀
              rw [hv₀_eq] at hz_con
              have hcon' := Val.containsSym_of_lookup_false_update hlook hv₀_upd hu hz_con
              have hv₀'_mem : v₀' ∈ B.vals.set j v₀' := by
                have hget_set : (B.vals.set j v₀')[j]? = some v₀' := by
                  rw [List.getElem?_set_self hlt]
                exact List.mem_of_getElem? hget_set
              exact hfresh' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨v₀', hv₀'_mem, hcon'⟩⟩)
            · have hz_mem : B.vals[j] ∈ B.vals.set idx v₀' := by
                have hget_set : (B.vals.set idx v₀')[j]? = some B.vals[j] := by
                  rw [List.getElem?_set_ne (Ne.symm hj), List.getElem?_eq_getElem hj_lt]
                exact List.mem_of_getElem? hget_set
              exact hfresh' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨B.vals[j], hz_mem, hz_con⟩⟩)
          · have hB'_mem : B ∈ (Ω.updateAbsVals absId (A.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            exact hfresh' (Or.inr ⟨B, hB'_mem, hcon⟩)

theorem State.FreshLoan.of_lookup_false_update {Ω Ω' : State} {h : Hole} {u w : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (hu : u.containsLoan ℓ = Bool.false)
    (huniq : ∀ absId, h.root.absId? = some absId → Ω.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hfresh' : Ω'.FreshLoan ℓ) :
    Ω.FreshLoan ℓ := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [h_eq] at hlook hupd
  cases hlook₀ : Ω.lookup (Hole.ofRoot h.root) with
  | none =>
    rw [State.lookup_append_none hlook₀] at hlook
    contradiction
  | some v₀ =>
    rw [State.lookup_append hlook₀] at hlook
    obtain ⟨v₀', hv₀_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
    rintro (⟨id, z, hget, hcon⟩ | ⟨B, hB, hcon⟩)
    · cases hr : h.root with
      | abs absId idx =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update] at hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hupd₀
        | some A =>
          simp only [hfind] at hupd₀
          split at hupd₀ <;> try contradiction
          simp only [Option.some.injEq] at hupd₀
          subst hupd₀
          exact hfresh' (Or.inl ⟨id, z, hget, hcon⟩)
      | id id₀ =>
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update, Option.some.injEq] at hlook₀ hupd₀
        subst hupd₀
        by_cases hid : id = id₀
        · subst hid
          rw [hlook₀] at hget
          injection hget with hz; subst hz
          have hcon' := Val.containsLoan_of_lookup_false_update hlook hv₀_upd hu hcon
          exact hfresh' (Or.inl ⟨id, v₀', State.set_self _ _ _, hcon'⟩)
        · exact hfresh' (Or.inl ⟨id, z, by rw [State.set_ne _ _ hid, hget], hcon⟩)
    · cases hr : h.root with
      | id id₀ =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update, Option.some.injEq] at hupd₀
        subst hupd₀
        exact hfresh' (Or.inr ⟨B, hB, hcon⟩)
      | abs absId idx =>
        have hcnt := huniq absId (by simp [hr, HoleRoot.absId?])
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update] at hlook₀ hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hlook₀
        | some A =>
          simp only [hfind] at hlook₀ hupd₀
          have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
          subst hupd₀
          have ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hfind
          by_cases hBeq : B.absId == absId
          · have hBA : B = A :=
              RegionAbs.eq_of_countP_le_one hcnt hA_mem hB hA_id (eq_of_beq hBeq)
            subst hBA
            simp only [RegionAbs.containsLoan, List.any_eq_true] at hcon
            obtain ⟨z, hz, hz_con⟩ := hcon
            obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hz
            have hB'_mem : { B with vals := B.vals.set idx v₀' } ∈
                (Ω.updateAbsVals absId (B.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            by_cases hj : j = idx
            · subst hj
              have hv₀_eq : B.vals[j] = v₀ := by
                rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hlook₀
                exact hlook₀
              rw [hv₀_eq] at hz_con
              have hcon' := Val.containsLoan_of_lookup_false_update hlook hv₀_upd hu hz_con
              have hv₀'_mem : v₀' ∈ B.vals.set j v₀' := by
                have hget_set : (B.vals.set j v₀')[j]? = some v₀' := by
                  rw [List.getElem?_set_self hlt]
                exact List.mem_of_getElem? hget_set
              exact hfresh' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨v₀', hv₀'_mem, hcon'⟩⟩)
            · have hz_mem : B.vals[j] ∈ B.vals.set idx v₀' := by
                have hget_set : (B.vals.set idx v₀')[j]? = some B.vals[j] := by
                  rw [List.getElem?_set_ne (Ne.symm hj), List.getElem?_eq_getElem hj_lt]
                exact List.mem_of_getElem? hget_set
              exact hfresh' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨B.vals[j], hz_mem, hz_con⟩⟩)
          · have hB'_mem : B ∈ (Ω.updateAbsVals absId (A.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            exact hfresh' (Or.inr ⟨B, hB'_mem, hcon⟩)

theorem State.not_containsBorrowShrRes_of_lookup_false_update
    {Ω Ω' : State} {h : Hole} {u w : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (hu : u.containsBorrowShrRes ℓ = Bool.false)
    (huniq : ∀ absId, h.root.absId? = some absId → Ω.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hno' : ¬ Ω'.containsBorrowShrRes ℓ) :
    ¬ Ω.containsBorrowShrRes ℓ := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [h_eq] at hlook hupd
  cases hlook₀ : Ω.lookup (Hole.ofRoot h.root) with
  | none =>
    rw [State.lookup_append_none hlook₀] at hlook
    contradiction
  | some v₀ =>
    rw [State.lookup_append hlook₀] at hlook
    obtain ⟨v₀', hv₀_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
    rintro (⟨id, z, hget, hcon⟩ | ⟨B, hB, hcon⟩)
    · cases hr : h.root with
      | abs absId idx =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update] at hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hupd₀
        | some A =>
          simp only [hfind] at hupd₀
          split at hupd₀ <;> try contradiction
          simp only [Option.some.injEq] at hupd₀
          subst hupd₀
          exact hno' (Or.inl ⟨id, z, hget, hcon⟩)
      | id id₀ =>
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update, Option.some.injEq] at hlook₀ hupd₀
        subst hupd₀
        by_cases hid : id = id₀
        · subst hid
          rw [hlook₀] at hget
          injection hget with hz; subst hz
          have hcon' := Val.containsBorrowShrRes_of_lookup_false_update hlook hv₀_upd hu hcon
          exact hno' (Or.inl ⟨id, v₀', State.set_self _ _ _, hcon'⟩)
        · exact hno' (Or.inl ⟨id, z, by rw [State.set_ne _ _ hid, hget], hcon⟩)
    · cases hr : h.root with
      | id id₀ =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update, Option.some.injEq] at hupd₀
        subst hupd₀
        exact hno' (Or.inr ⟨B, hB, hcon⟩)
      | abs absId idx =>
        have hcnt := huniq absId (by simp [hr, HoleRoot.absId?])
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update] at hlook₀ hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hlook₀
        | some A =>
          simp only [hfind] at hlook₀ hupd₀
          have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
          subst hupd₀
          have ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hfind
          by_cases hBeq : B.absId == absId
          · have hBA : B = A :=
              RegionAbs.eq_of_countP_le_one hcnt hA_mem hB hA_id (eq_of_beq hBeq)
            subst hBA
            simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcon
            obtain ⟨z, hz, hz_con⟩ := hcon
            obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hz
            have hB'_mem : { B with vals := B.vals.set idx v₀' } ∈
                (Ω.updateAbsVals absId (B.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            by_cases hj : j = idx
            · subst hj
              have hv₀_eq : B.vals[j] = v₀ := by
                rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hlook₀
                exact hlook₀
              rw [hv₀_eq] at hz_con
              have hcon' := Val.containsBorrowShrRes_of_lookup_false_update hlook hv₀_upd hu hz_con
              have hv₀'_mem : v₀' ∈ B.vals.set j v₀' := by
                have hget_set : (B.vals.set j v₀')[j]? = some v₀' := by
                  rw [List.getElem?_set_self hlt]
                exact List.mem_of_getElem? hget_set
              exact hno' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨v₀', hv₀'_mem, hcon'⟩⟩)
            · have hz_mem : B.vals[j] ∈ B.vals.set idx v₀' := by
                have hget_set : (B.vals.set idx v₀')[j]? = some B.vals[j] := by
                  rw [List.getElem?_set_ne (Ne.symm hj), List.getElem?_eq_getElem hj_lt]
                exact List.mem_of_getElem? hget_set
              exact hno' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨B.vals[j], hz_mem, hz_con⟩⟩)
          · have hB'_mem : B ∈ (Ω.updateAbsVals absId (A.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            exact hno' (Or.inr ⟨B, hB'_mem, hcon⟩)

/-! ### 2. `StateRel.toSymbolic_pair_of_update_fresh` -/

theorem State.countP_absId_eq_of_update {Ω Ω' : State} {h : Hole} {w : Val} (a : AbsId)
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.countP (fun B => B.absId == a) = Ω.abs.countP (fun B => B.absId == a) := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      simp only [State.updateAbsVals, List.countP_map]
      congr 1; funext B; simp only [Function.comp_apply]; split <;> rfl
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

theorem Hole.absId?_eq_none_of_not_insideAbs {h : Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    h.root.absId? = Option.none := by
  induction h with
  | id _ => rfl
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step _ _ ih => exact ih hnotAbs

theorem StateRelMEnv.toSymbolic_pair_of_update_fresh
    {S_l : EnvState} {Ω_ref Ω'_r : State} {h : Hole} {w₀ w₁ z : Val} {σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {hv₀ hv₁ : HLLC.Val}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some (.pair w₀ w₁))
    (hw₀ : w₀.isPlainVal = Bool.true)
    (hw₁ : w₁.isPlainVal = Bool.true)
    (heval₀ : EvalVal S_l.Ω S_l.ρ w₀ (some hv₀))
    (heval₁ : EvalVal S_l.Ω S_l.ρ w₁ (some hv₁))
    (hty₀ : w₀.ty = τ₀)
    (hty₁ : w₁.ty = τ₁)
    (huniq : ∀ absId, h.root.absId? = some absId → S_l.Ω.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hupd_ref : S_l.Ω.update h z = some Ω_ref)
    (hfresh₀ : Ω_ref.FreshSym σ₀)
    (hfresh₁ : Ω_ref.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd_r : S_l.Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r) :
    StateRelMEnv 0 S_l (S_l.stepTo Ω'_r ((S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) := by
  change S_l.Ω.lookup h = some (.pair w₀ w₁) at hlook
  have huniq_in : h.UniqueAbsIn S_l.Ω := Hole.uniqueAbsIn_iff_countP.mpr huniq
  obtain ⟨σ₀_t, hgt₀, hfresh_0t⟩ := S_l.Ω.exists_fresh_sym_gt (max σ₀ σ₁)
  obtain ⟨σ₁_t, hgt₁, hfresh_1t_l⟩ := S_l.Ω.exists_fresh_sym_gt σ₀_t
  have h0_lt_0t : σ₀ < σ₀_t := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt₀
  have h1_lt_0t : σ₁ < σ₀_t := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hgt₀
  have hne_t : σ₀_t ≠ σ₁_t := Nat.ne_of_lt hgt₁
  obtain ⟨Ω₁, hupd₁, hlook₁⟩ := State.update_lookup_self hlook (.pair (.sym σ₀_t τ₀) w₁)
  have hlook_fst : S_l.lookup (.step h .fst) = some w₀ := by change S_l.Ω.lookup _ = _; simp [State.lookup, hlook]
  have hlook_snd_l : S_l.Ω.lookup (.step h .snd) = some w₁ := by simp [State.lookup, hlook]
  have hupd_fst : S_l.Ω.update (.step h .fst) (.sym σ₀_t τ₀) = some Ω₁ := by simp [State.update, hlook, hupd₁]
  have hsize₀ : w₀.sizeof = τ₀.sizeof := by rw [← hty₀, Val.sizeof_ty]
  have hsize₁ : w₁.sizeof = τ₁.sizeof := by rw [← hty₁, Val.sizeof_ty]
  let ρ₁ := S_l.ρ.set (symVar σ₀_t) hv₀
  have hstep₁ : StateRelMEnv 0 S_l (S_l.stepTo Ω₁ ρ₁) :=
    .toSymbolic hlook_fst hw₀ hfresh_0t hupd_fst heval₀ hsize₀ hty₀ huniq_in
  have hfresh_1t : Ω₁.FreshSym σ₁_t :=
    State.FreshSym.of_update hfresh_1t_l hupd_fst (by simp [Val.containsSym, hne_t.symm])
  obtain ⟨Ω₂, hupd₂_from_l, hlook₂⟩ := State.update_lookup_self hlook (.pair (.sym σ₀_t τ₀) (.sym σ₁_t τ₁))
  have hupd₂ : Ω₁.update h (.pair (.sym σ₀_t τ₀) (.sym σ₁_t τ₁)) = some Ω₂ :=
    (State.update_idem hupd₁ _).trans hupd₂_from_l
  have hlook_snd₁ : (S_l.stepTo Ω₁ ρ₁).lookup (.step h .snd) = some w₁ := by
    change Ω₁.lookup _ = _; simp [State.lookup, hlook₁]
  have hupd_snd₁ : Ω₁.update (.step h .snd) (.sym σ₁_t τ₁) = some Ω₂ := by simp [State.update, hlook₁, hupd₂]
  have heval₁' : EvalVal Ω₁ ρ₁ w₁ (some hv₁) :=
    EvalVal.of_isPlainVal hw₁ heval₁ fun σ hc => by
      have hne_σ : σ ≠ σ₀_t := fun e => by subst e; rw [hfresh_0t.containsSym_false_of_lookup hlook_snd_l] at hc; cases hc
      simp [ρ₁, mt symVar_inj.mp hne_σ]
  let ρ₂ := ρ₁.set (symVar σ₁_t) hv₁
  have hstep₂ : StateRelMEnv 0 (S_l.stepTo Ω₁ ρ₁) (S_l.stepTo Ω₂ ρ₂) :=
    .toSymbolic hlook_snd₁ hw₁ hfresh_1t hupd_snd₁ heval₁' hsize₁ hty₁ (huniq_in.of_update hupd₁)
  have huniq₂ : ∀ absId, h.root.absId? = some absId → Ω₂.abs.countP (fun B => B.absId == absId) ≤ 1 :=
    fun a ha => by rw [State.countP_absId_eq_of_update a hupd₂_from_l]; exact huniq a ha
  have hfresh₀_Ω₂ : Ω₂.FreshSym σ₀ :=
    State.FreshSym.of_lookup_false_update hlook₂ ((State.update_idem hupd₂_from_l z).trans hupd_ref)
      (by simp [Val.containsSym, Nat.ne_of_lt h0_lt_0t, Nat.ne_of_lt (Nat.lt_trans h0_lt_0t hgt₁)]) huniq₂ hfresh₀
  obtain ⟨Ω₃, hupd₃_from_l, hlook₃⟩ := State.update_lookup_self hlook (.pair (.sym σ₀ τ₀) (.sym σ₁_t τ₁))
  have hupd₃ : Ω₂.update h (.pair (.sym σ₀ τ₀) (.sym σ₁_t τ₁)) = some Ω₃ :=
    (State.update_idem hupd₂_from_l _).trans hupd₃_from_l
  have hlook_fst₂ : (S_l.stepTo Ω₂ ρ₂).lookup (.step h .fst) = some (.sym σ₀_t τ₀) := by
    change Ω₂.lookup _ = _; simp [State.lookup, hlook₂]
  have hupd_fst₂ : Ω₂.update (.step h .fst) (.sym σ₀ τ₀) = some Ω₃ := by simp [State.update, hlook₂, hupd₃]
  have heval_0t : EvalVal Ω₂ ρ₂ (.sym σ₀_t τ₀) (some hv₀) := by
    simpa [ρ₂, ρ₁, mt symVar_inj.mp hne_t] using EvalVal.sym (Ω := Ω₂) (ρ := ρ₂) σ₀_t τ₀
  let ρ₃ := ρ₂.set (symVar σ₀) hv₀
  have hstep₃ : StateRelMEnv 0 (S_l.stepTo Ω₂ ρ₂) (S_l.stepTo Ω₃ ρ₃) :=
    .toSymbolic hlook_fst₂ rfl hfresh₀_Ω₂ hupd_fst₂ heval_0t rfl rfl (huniq_in.of_update hupd₂_from_l)
  have huniq₃ : ∀ absId, h.root.absId? = some absId → Ω₃.abs.countP (fun B => B.absId == absId) ≤ 1 :=
    fun a ha => by rw [State.countP_absId_eq_of_update a hupd₃_from_l]; exact huniq a ha
  have hfresh₁_Ω₃ : Ω₃.FreshSym σ₁ :=
    State.FreshSym.of_lookup_false_update hlook₃ ((State.update_idem hupd₃_from_l z).trans hupd_ref)
      (by simp [Val.containsSym, hne.symm, Nat.ne_of_lt (Nat.lt_trans h1_lt_0t hgt₁)]) huniq₃ hfresh₁
  have hupd₄ : Ω₃.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r :=
    (State.update_idem hupd₃_from_l _).trans hupd_r
  have hlook_snd₃ : (S_l.stepTo Ω₃ ρ₃).lookup (.step h .snd) = some (.sym σ₁_t τ₁) := by
    change Ω₃.lookup _ = _; simp [State.lookup, hlook₃]
  have hupd_snd₃ : Ω₃.update (.step h .snd) (.sym σ₁ τ₁) = some Ω'_r := by simp [State.update, hlook₃, hupd₄]
  have hne_1t_0 : σ₁_t ≠ σ₀ := Nat.ne_of_gt (Nat.lt_trans h0_lt_0t hgt₁)
  have heval_1t : EvalVal Ω₃ ρ₃ (.sym σ₁_t τ₁) (some hv₁) := by
    simpa [ρ₃, ρ₂, mt symVar_inj.mp hne_1t_0] using EvalVal.sym (Ω := Ω₃) (ρ := ρ₃) σ₁_t τ₁
  let ρ₄ := ρ₃.set (symVar σ₁) hv₁
  have hstep₄ : StateRelMEnv 0 (S_l.stepTo Ω₃ ρ₃) (S_l.stepTo Ω'_r ρ₄) :=
    .toSymbolic hlook_snd₃ rfl hfresh₁_Ω₃ hupd_snd₃ heval_1t rfl rfl (huniq_in.of_update hupd₃_from_l)
  have hstep₁₄ := ((hstep₁.trans_zero_right hstep₂).trans_zero_right hstep₃).trans_zero_right hstep₄
  have hfr_0t_r : Ω'_r.FreshSym σ₀_t := State.FreshSym.of_update hfresh_0t hupd_r
    (by simp [Val.containsSym, (Nat.ne_of_lt h0_lt_0t).symm, (Nat.ne_of_lt h1_lt_0t).symm])
  have hfr_1t_r : Ω'_r.FreshSym σ₁_t := State.FreshSym.of_update hfresh_1t_l hupd_r
    (by simp [Val.containsSym, hne_1t_0, Nat.ne_of_gt (Nat.lt_trans h1_lt_0t hgt₁)])
  refine hstep₁₄.trans_zero_right (StateRelMEnv.of_wf_left_eq (hstep₁₄.preserves_wf hS_l) _
    (HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_set hS_l.no_tmp (symVar_ne_tmpVar σ₀) _) (symVar_ne_tmpVar σ₁) _)
    (fun σ' hnot => ?_) (fun A _ => ?_) (fun id _ => ?_))
  · have hne0t : σ' ≠ σ₀_t := fun e => hnot (e ▸ hfr_0t_r)
    have hne1t : σ' ≠ σ₁_t := fun e => hnot (e ▸ hfr_1t_r)
    by_cases h1 : σ' = σ₁
    · subst h1; simp [ρ₄]
    · by_cases h0 : σ' = σ₀
      · subst h0; simp [ρ₄, ρ₃, mt symVar_inj.mp h1]
      · simp [ρ₄, ρ₃, ρ₂, ρ₁, mt symVar_inj.mp h1, mt symVar_inj.mp h0, mt symVar_inj.mp hne1t, mt symVar_inj.mp hne0t]
  · simp [ρ₄, ρ₃, ρ₂, ρ₁, (symVar_ne_backVar _ A.absId).symm]
  · simp [ρ₄, ρ₃, ρ₂, ρ₁, identToHLLC_ne_symVar id]

theorem StateRelEnv.toSymbolic_pair_of_update_fresh
    {S_l : EnvState} {Ω_ref Ω'_r : State} {h : Hole} {w₀ w₁ z : Val} {σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {hv₀ hv₁ : HLLC.Val}
    (hS_l : S_l.WF) (hlook : S_l.lookup h = some (.pair w₀ w₁))
    (hw₀ : w₀.isPlainVal = Bool.true) (hw₁ : w₁.isPlainVal = Bool.true)
    (heval₀ : EvalVal S_l.Ω S_l.ρ w₀ (some hv₀)) (heval₁ : EvalVal S_l.Ω S_l.ρ w₁ (some hv₁))
    (hty₀ : w₀.ty = τ₀) (hty₁ : w₁.ty = τ₁)
    (huniq : ∀ absId, h.root.absId? = some absId → S_l.Ω.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hupd_ref : S_l.Ω.update h z = some Ω_ref)
    (hfresh₀ : Ω_ref.FreshSym σ₀) (hfresh₁ : Ω_ref.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd_r : S_l.Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r) :
    StateRelEnv S_l (S_l.stepTo Ω'_r ((S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) :=
  (StateRelMEnv.toSymbolic_pair_of_update_fresh hS_l hlook hw₀ hw₁ heval₀ heval₁ hty₀ hty₁ huniq
    hupd_ref hfresh₀ hfresh₁ hne hupd_r).to_stateRelEnv

/-! ### 3. Plain-Value Containment & `toSymbolic` Commutation Helpers -/

theorem Val.containsBorrowShrRes_false_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.containsBorrowShrRes, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    cases h


theorem Val.canEndMutBor_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) :
    v.canEndMutBor = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.canEndMutBor, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    cases h

theorem Val.canEndMutBor_of_lookup_update {v u w v' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hu : u.canEndMutBor = Bool.true)
    (hupd : v.update vh w = some v')
    (hv' : v'.canEndMutBor = Bool.true) :
    v.canEndMutBor = Bool.true := by
  induction vh generalizing u w v' with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook; exact hu
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₁ : v₁.canEndMutBor = Bool.true := by
        have hp := Val.canEndMutBor_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.canEndMutBor, Bool.and_eq_true] at hp
        exact hp.2
      exact ih hmatch (by simp [Val.canEndMutBor, hu, hv₁]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₀ : v₀.canEndMutBor = Bool.true := by
        have hp := Val.canEndMutBor_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.canEndMutBor, Bool.and_eq_true] at hp
        exact hp.1
      exact ih hmatch (by simp [Val.canEndMutBor, hv₀, hu]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch (by simp [Val.canEndMutBor, hu]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact False.elim (by
        have hfalse : (Val.loanShr ℓ w).canEndMutBor = Bool.false := rfl
        have hp := Val.canEndMutBor_of_lookup hv' (Val.lookup_of_update hupd)
        rw [hfalse] at hp; contradiction)

theorem Val.loanShr_of_update_eq_loanShr {v v'_r : Val} {vh : ValHole}
    {σ : SymId} {τ : Ty} {ℓ : Loan} {u : Val}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.sym σ τ) = some (.loanShr ℓ v'_r)) :
    ∃ v'_l vh', v = .loanShr ℓ v'_l ∧ vh = Hole.ValHole.prepend .loanShr vh' ∧
      v'_l.lookup vh' = some u ∧ v'_l.update vh' (.sym σ τ) = some v'_r := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp [Val.update] at hupd
  · rw [Val.update_prepend] at hupd
    cases δ <;> cases v <;> simp at hupd
    rename_i ℓ₀ v'_l
    rcases hupd with ⟨hw', rfl⟩
    have hlook' : v'_l.lookup vh' = some u := by
      rwa [Val.lookup_prepend] at hlook
    exact ⟨v'_l, vh', rfl, rfl, hlook', hw'⟩

def IsActivateReservedStep (Ω Ω' : State) : Prop :=
  ∃ Ω₁ Ω₂ Ω₃ h_loan h_borrow ℓ τ τ_b v,
    Ω.lookup h_loan = some (.loanShr ℓ v) ∧
    Ω.lookup h_borrow = some (.borrowRes ℓ τ_b) ∧
    h_loan.insideAbs = Bool.false ∧
    h_borrow.insideAbs = Bool.false ∧
    v.canEndMutBor = Bool.true ∧
    h_loan.insideSharedValue = Bool.false ∧
    Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁ ∧
    Ω₁.update h_loan v = some Ω₂ ∧
    Ω₂.FreshLoan ℓ ∧
    Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃ ∧
    Ω₃.update h_loan (.loanMut ℓ τ) = some Ω' ∧
    v.sizeof = τ.sizeof ∧
    EqUpToRegions (stateValTy Ω v) τ

theorem IsActivateReservedStep.exists_reorgEnv {S : EnvState} {Ω' : State}
    (hS : S.WF) (h : IsActivateReservedStep S.Ω Ω') :
    ∃ ρ', ReorgEnv .llbcPlus S (S.stepTo Ω' ρ') ∧
      (∀ σ, ρ'.lookup? (symVar σ) = S.ρ.lookup? (symVar σ)) ∧
      (∀ a, ρ'.lookup? (backVar a) = S.ρ.lookup? (backVar a)) := by
  obtain ⟨Ω₁, Ω₂, Ω₃, h_loan, h_borrow, ℓ, τ, τ_b, v,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := h
  obtain ⟨ρ', href, hreorg⟩ := ReorgEnv.exists_activateReserved_of_wf (m := .llbcPlus) hS
    hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
    hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty
  exact ⟨ρ', hreorg, href.lookup?_symVar, href.lookup?_backVar⟩

def IsZeroOrOneEndSharedLoanNotAbs (Ω Ω' : State) : Prop :=
  Ω' = Ω ∨
  ∃ h ℓ v,
    h.insideAbs = Bool.false ∧
    Ω.lookup h = some (.loanShr ℓ v) ∧
    ¬ Ω.containsBorrowShrRes ℓ ∧
    Ω.update h v = some Ω'

theorem IsZeroOrOneEndSharedLoanNotAbs.toReorgEnv {S : EnvState} {Ω' : State}
    (h : IsZeroOrOneEndSharedLoanNotAbs S.Ω Ω') :
    ReorgEnv .llbcPlus S (S.stepTo Ω' S.ρ) := by
  rcases h with rfl | ⟨h, ℓ, v, hnotAbs, hlook, hnoBor, hupd⟩
  · cases S; exact .none
  · exact .endSharedLoan hlook hnoBor hupd
      (fun hc => by rw [hnotAbs] at hc; cases hc)
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)

def IsZeroOrOneExpandPair (Ω Ω' : State) : Prop :=
  Ω' = Ω ∨
  ∃ h σ σ₀ σ₁ τ₀ τ₁,
    Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)) ∧
    Ω.FreshSym σ₀ ∧
    Ω.FreshSym σ₁ ∧
    σ₀ ≠ σ₁ ∧
    Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω' ∧
    h.UniqueAbsIn Ω

def IsZeroOrOneExpandPairEnv (S S' : EnvState) : Prop :=
  S' = S ∨
  ∃ Ω' h σ σ₀ σ₁ τ₀ τ₁ hv₀ hv₁,
    S.lookup h = some (.sym σ (.pair τ₀ τ₁)) ∧
    S.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) ∧
    S.FreshSym σ₀ ∧
    S.FreshSym σ₁ ∧
    σ₀ ≠ σ₁ ∧
    S.Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω' ∧
    h.UniqueAbsIn S.Ω ∧
    S' = S.stepTo Ω' ((S.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)

theorem IsZeroOrOneExpandPairEnv.toReorgEnv {S S' : EnvState}
    (h : IsZeroOrOneExpandPairEnv S S') : ReorgEnv .llbcPlus S S' := by
  rcases h with rfl | ⟨Ω', h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁,
    hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
  · exact .none
  · exact .expandPair (Or.inl rfl) hlook hlook_ρ hfresh₀ hfresh₁ hne hupd huniq

def IsZeroOrOneEndMutBorrow (Ω Ω' : State) : Prop :=
  Ω' = Ω ∨
  ∃ Ω₁ h_loan h_borrow ℓ τ v,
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
    EqUpToRegions (stateValTy Ω v) τ

def IsZeroOrOneEndMutBorrowEnv (S S' : EnvState) : Prop :=
  S' = S ∨
  ∃ Ω₁ Ω' h_loan h_borrow ℓ τ v ρ',
    S.lookup h_loan = some (.loanMut ℓ τ) ∧
    S.lookup h_borrow = some (.borrowMut ℓ v) ∧
    h_borrow.insideBorrowedValue = Bool.false ∧
    h_borrow.insideAbs = Bool.false ∧
    v.canEndMutBor = Bool.true ∧
    S.Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁ ∧
    Ω₁.update h_loan v = some Ω' ∧
    ApplyReorgEndMutEnv S.Ω Ω' h_loan h_borrow ℓ τ v S.ρ ρ' ∧
    v.sizeof = τ.sizeof ∧
    (h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true) ∧
    h_loan.UniqueAbsIn S.Ω ∧
    EqUpToRegions (stateValTy S.Ω v) τ ∧
    S' = S.stepTo Ω' ρ'

theorem IsZeroOrOneEndMutBorrowEnv.toReorgEnv {S S' : EnvState}
    (h : IsZeroOrOneEndMutBorrowEnv S S') : ReorgEnv .llbcPlus S S' := by
  rcases h with rfl | ⟨Ω₁, Ω', h_loan, h_borrow, ℓ, τ, v, ρ',
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly, hsize, hplain_abs, huniq, hty, rfl⟩
  · exact .none
  · exact .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly hsize hplain_abs huniq hty

theorem IsZeroOrOneEndMutBorrow.exists_env {S : EnvState} {Ω' : State}
    (hS : S.WF) (h : IsZeroOrOneEndMutBorrow S.Ω Ω') :
    ∃ ρ', IsZeroOrOneEndMutBorrowEnv S (S.stepTo Ω' ρ') := by
  rcases h with rfl | ⟨Ω₁, h_loan, h_borrow, ℓ, τ, v,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq, hty⟩
  · exact ⟨S.ρ, .inl (by cases S; rfl)⟩
  · obtain ⟨ρ', happly⟩ := ApplyReorgEndMutEnv.exists_of_wf hS Ω' h_loan τ hbor
    exact ⟨ρ', .inr ⟨Ω₁, Ω', h_loan, h_borrow, ℓ, τ, v, ρ',
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly, hsize, hplain_abs, huniq, hty, rfl⟩⟩

theorem ReorgEnv.endSharedLoan_not_insideAbs_comm_toSymbolic_m
    {S_l : EnvState} {Ω_r Ω'_r : State} {h_sym h : Hole} {v_sym : Val} {σ : SymId} {τ : Ty}
    {hv_sym : HLLC.Val} {ℓ : Loan} {v_r : Val}
    (hlook_sym : S_l.lookup h_sym = some v_sym)
    (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : S_l.FreshSym σ)
    (hupd_sym : S_l.Ω.update h_sym (.sym σ τ) = some Ω_r)
    (heval_sym : EvalVal S_l.Ω S_l.ρ v_sym (some hv_sym))
    (hsize_sym : v_sym.sizeof = τ.sizeof)
    (hty_sym : v_sym.ty = τ)
    (huniq_sym : ∀ absId, h_sym.root.absId? = some absId → S_l.Ω.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_r.lookup h = some (.loanShr ℓ v_r))
    (hnoBor : ¬ Ω_r.containsBorrowShrRes ℓ)
    (hupd : Ω_r.update h v_r = some Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs S_l.Ω Ω'_l ∧
      StateRelMEnv 0 (S_l.stepTo Ω'_l S_l.ρ)
        (S_l.stepTo Ω'_r (S_l.ρ.set (symVar σ) hv_sym)) := by
  have huniq_in : h_sym.UniqueAbsIn S_l.Ω := Hole.uniqueAbsIn_iff_countP.mpr huniq_sym
  have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ τ) := State.lookup_of_update hupd_sym
  have hnoBor_l : ¬ S_l.Ω.containsBorrowShrRes ℓ :=
    State.not_containsBorrowShrRes_of_lookup_false_update hlook_sym hupd_sym
      (Val.containsBorrowShrRes_false_of_isPlainVal hplain_sym ℓ) huniq_sym hnoBor
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ) hlook with
    ⟨vh, rfl⟩ | hdisj
  · cases hlook_l : S_l.Ω.lookup h with
    | none =>
      change S_l.Ω.lookup _ = _ at hlook_sym
      rw [State.lookup_append_none hlook_l] at hlook_sym; contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some v_sym := by
        change S_l.Ω.lookup _ = _ at hlook_sym
        rwa [State.lookup_append hlook_l] at hlook_sym
      obtain ⟨w_r, hw_upd, hupd_h_r⟩ := State.update_append_inv hlook_l vh hupd_sym
      have hw_r_eq : w_r = .loanShr ℓ v_r := by
        have hlr := State.lookup_of_update hupd_h_r; rw [hlook] at hlr; exact (Option.some.inj hlr).symm
      subst hw_r_eq
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ := Val.loanShr_of_update_eq_loanShr hw_look hw_upd
      obtain ⟨Ω'_l, hupd_l, hlook'_l⟩ := State.update_lookup_self hlook_l v_l
      have hlook_vl : S_l.Ω.lookup (.step h .loanShr) = some v_l := by simp [State.lookup, hlook_l]
      have hfresh'_l : Ω'_l.FreshSym σ :=
        State.FreshSym.of_update hfresh_sym hupd_l (hfresh_sym.containsSym_false_of_lookup hlook_vl)
      have hlook'_vh : (S_l.stepTo Ω'_l S_l.ρ).lookup (h.append vh') = some v_sym := by
        change Ω'_l.lookup _ = _; rw [State.lookup_append hlook'_l]; exact hv_look
      have hupd'_vh : Ω'_l.update (h.append vh') (.sym σ τ) = some Ω'_r := by
        rw [State.update_append hlook'_l vh' hv_upd]
        exact (State.update_idem hupd_l v_r).trans ((State.update_idem hupd_h_r v_r).symm.trans hupd)
      exact ⟨Ω'_l, Or.inr ⟨h, ℓ, v_l, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
        StateRelMEnv.toSymbolic hlook'_vh hplain_sym hfresh'_l hupd'_vh
          (heval_sym.of_isPlainVal hplain_sym fun _ _ => rfl) hsize_sym hty_sym
          (Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; exact hnotAbs))⟩
  · have hlook_l : S_l.Ω.lookup h = some (.loanShr ℓ v_r) := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_sym] at hlook
    obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l v_r
    obtain ⟨Ω_end, hcomm₁, hcomm₂⟩ := State.update_comm_of_disjoint hdisj hupd_sym hupd_l
    rw [hupd] at hcomm₁; injection hcomm₁ with hEq; subst hEq
    have hlook'_sym : (S_l.stepTo Ω'_l S_l.ρ).lookup h_sym = some v_sym := by
      change Ω'_l.lookup _ = _; rw [State.lookup_of_update_disjoint hdisj.symm hupd_l]; exact hlook_sym
    have hlook_vr : S_l.Ω.lookup (.step h .loanShr) = some v_r := by simp [State.lookup, hlook_l]
    have hfresh'_l : Ω'_l.FreshSym σ :=
      State.FreshSym.of_update hfresh_sym hupd_l (hfresh_sym.containsSym_false_of_lookup hlook_vr)
    exact ⟨Ω'_l, Or.inr ⟨h, ℓ, v_r, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
      StateRelMEnv.toSymbolic hlook'_sym hplain_sym hfresh'_l hcomm₂
        (heval_sym.of_isPlainVal hplain_sym fun _ _ => rfl) hsize_sym hty_sym
        (huniq_in.of_update hupd_l)⟩

theorem ReorgEnv.endSharedReservedBorrow_comm_toSymbolic_m
    {S_l : EnvState} {Ω_r Ω'_r : State} {h_sym h h_loan : Hole} {v_sym v v'_r : Val}
    {σ : SymId} {τ : Ty} {hv_sym : HLLC.Val} {ℓ : Loan}
    (hlook_sym : S_l.lookup h_sym = some v_sym)
    (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : S_l.FreshSym σ)
    (hupd_sym : S_l.Ω.update h_sym (.sym σ τ) = some Ω_r)
    (heval_sym : EvalVal S_l.Ω S_l.ρ v_sym (some hv_sym))
    (hsize_sym : v_sym.sizeof = τ.sizeof)
    (hty_sym : v_sym.ty = τ)
    (huniq_sym : h_sym.UniqueAbsIn S_l.Ω)
    (hlook : Ω_r.lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hloan : Ω_r.lookup h_loan = some (.loanShr ℓ v'_r))
    (hupd : Ω_r.update h (.bot v.ty) = some Ω'_r) :
    ∃ Ω'_l,
      (∃ v'_l, S_l.Ω.lookup h = some v ∧ S_l.Ω.lookup h_loan = some (.loanShr ℓ v'_l) ∧
        S_l.Ω.update h (.bot v.ty) = some Ω'_l) ∧
      ReorgEnv .llbcPlus S_l (S_l.stepTo Ω'_l S_l.ρ) ∧
      StateRelMEnv 0 (S_l.stepTo Ω'_l S_l.ρ)
        (S_l.stepTo Ω'_r (S_l.ρ.set (symVar σ) hv_sym)) := by
  have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ τ) := State.lookup_of_update hupd_sym
  have hdisj_h : h_sym.Disjoint h := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ) hlook with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      have hatom_v : v.IsAtomic := by
        rcases hv with ⟨τ_b, rfl | rfl⟩
        · exact Val.isAtomic_borrowShr ℓ
        · exact Val.isAtomic_borrowRes ℓ
      rw [State.lookup_append hlook vh] at hlook_sym_r
      obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic hatom_v hlook_sym_r
      rcases hv with ⟨τ_b, rfl | rfl⟩ <;> cases heq
    · exact hdisj
  have hex_loan_l : ∃ v'_l, S_l.Ω.lookup h_loan = some (.loanShr ℓ v'_l) := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ) hloan with
      ⟨vh, rfl⟩ | hdisj_loan
    · cases hlook_loan_l : S_l.Ω.lookup h_loan with
      | none =>
        change S_l.Ω.lookup _ = _ at hlook_sym
        rw [State.lookup_append_none hlook_loan_l] at hlook_sym; contradiction
      | some w_l =>
        have hw_look : w_l.lookup vh = some v_sym := by
          change S_l.Ω.lookup _ = _ at hlook_sym
          rwa [State.lookup_append hlook_loan_l] at hlook_sym
        obtain ⟨w_r, hw_upd, hupd_loan_r⟩ := State.update_append_inv hlook_loan_l vh hupd_sym
        have hw_r_eq : w_r = .loanShr ℓ v'_r := by
          have hlr := State.lookup_of_update hupd_loan_r; rw [hloan] at hlr; exact (Option.some.inj hlr).symm
        subst hw_r_eq
        obtain ⟨v'_l, _, rfl, _, _, _⟩ := Val.loanShr_of_update_eq_loanShr hw_look hw_upd
        exact ⟨v'_l, rfl⟩
    · exact ⟨v'_r, by rwa [State.lookup_of_update_disjoint hdisj_loan hupd_sym] at hloan⟩
  obtain ⟨v'_l, hloan_l⟩ := hex_loan_l
  have hlook_l : S_l.Ω.lookup h = some v := by
    rwa [State.lookup_of_update_disjoint hdisj_h hupd_sym] at hlook
  obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.bot v.ty)
  obtain ⟨Ω_end, hcomm₁, hcomm₂⟩ := State.update_comm_of_disjoint hdisj_h hupd_sym hupd_l
  rw [hupd] at hcomm₁; injection hcomm₁ with hEq; subst hEq
  have hlook'_sym : (S_l.stepTo Ω'_l S_l.ρ).lookup h_sym = some v_sym := by
    change Ω'_l.lookup _ = _; rw [State.lookup_of_update_disjoint hdisj_h.symm hupd_l]; exact hlook_sym
  have hfresh'_l : Ω'_l.FreshSym σ := State.FreshSym.of_update hfresh_sym hupd_l rfl
  exact ⟨Ω'_l, ⟨v'_l, hlook_l, hloan_l, hupd_l⟩,
    .endSharedReservedBorrow hlook_l hv hnotInBor hnotInAbs hloan_l hupd_l,
    StateRelMEnv.toSymbolic hlook'_sym hplain_sym hfresh'_l hcomm₂
      (heval_sym.of_isPlainVal hplain_sym fun _ _ => rfl) hsize_sym hty_sym
      (huniq_sym.of_update hupd_l)⟩

theorem activateReserved_comm_toSymbolic_aux
    {Ω_l Ω_r Ω₁_r Ω₂_r Ω₃_r Ω'_r : State} {h_sym h_loan h_borrow : Hole}
    {v_sym v_r : Val} {σ : SymId} {τ_sym τ τ_b : Ty} {ℓ : Loan}
    (hlook_sym : Ω_l.lookup h_sym = some v_sym)
    (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : Ω_l.FreshSym σ)
    (hupd_sym : Ω_l.update h_sym (.sym σ τ_sym) = some Ω_r)
    (hsize_sym : v_sym.sizeof = τ_sym.sizeof)
    (hty_sym : v_sym.ty = τ_sym)
    (huniq_sym : ∀ absId, h_sym.root.absId? = some absId → Ω_l.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hloan : Ω_r.lookup h_loan = some (.loanShr ℓ v_r))
    (hbor : Ω_r.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω_r.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁_r)
    (hclear₂ : Ω₁_r.update h_loan v_r = some Ω₂_r)
    (hnoLoan : Ω₂_r.FreshLoan ℓ)
    (hupd₁ : Ω_r.update h_borrow (.borrowMut ℓ v_r) = some Ω₃_r)
    (hupd₂ : Ω₃_r.update h_loan (.loanMut ℓ τ) = some Ω'_r)
    (hsize : v_r.sizeof = τ.sizeof)
    (hty : EqUpToRegions (stateValTy Ω_r v_r) τ) :
    ∃ Ω'_l h'_sym, IsActivateReservedStep Ω_l Ω'_l ∧
      Ω'_l.lookup h'_sym = some v_sym ∧ Ω'_l.FreshSym σ ∧
      Ω'_l.update h'_sym (.sym σ τ_sym) = some Ω'_r ∧ h'_sym.UniqueAbsIn Ω'_l := by
  have huniq_in : h_sym.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_iff_countP.mpr huniq_sym
  have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ τ_sym) := State.lookup_of_update hupd_sym
  have hdisj_bor : h_sym.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ_sym) hbor with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rw [State.lookup_append hbor vh] at hlook_sym_r
      obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hlook_sym_r
      cases heq
    · exact hdisj
  have hdisj_bor_loan : h_borrow.Disjoint h_loan := by
    rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hloan with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hbor; rw [hbor] at hloan; cases hloan
      · have hbr := hbor
        rw [State.lookup_append hloan, Val.lookup_prepend] at hbr
        cases δ <;> try (simp [Val.lookup] at hbr)
        have hv_look : v_r.lookup vh' = some (.borrowRes ℓ τ_b) := by simpa [Val.lookup] using hbr
        have hc := Val.canEndMutBor_of_lookup hvalid hv_look
        simp [Val.canEndMutBor] at hc
    · exact hdisj
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowRes ℓ τ_b) := by
    rwa [State.lookup_of_update_disjoint hdisj_bor hupd_sym] at hbor
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ_sym) hloan with
    ⟨vh, rfl⟩ | hdisj_loan
  · -- `h_sym` is inside `h_loan` (`h_sym = h_loan.append vh`).
    cases hloan_l_opt : Ω_l.lookup h_loan with
    | none =>
      rw [State.lookup_append_none hloan_l_opt] at hlook_sym
      contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some v_sym := by
        rwa [State.lookup_append hloan_l_opt] at hlook_sym
      obtain ⟨w_r, hw_upd, hupd_loan_r⟩ := State.update_append_inv hloan_l_opt vh hupd_sym
      have hw_r_eq : w_r = .loanShr ℓ v_r := by
        have hlr := State.lookup_of_update hupd_loan_r
        rw [hloan] at hlr
        exact (Option.some.inj hlr).symm
      subst hw_r_eq
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_eq_loanShr hw_look hw_upd
      have hvalid_l : v_l.canEndMutBor = Bool.true :=
        Val.canEndMutBor_of_lookup_update hv_look
          (Val.canEndMutBor_of_isPlainVal hplain_sym) hv_upd hvalid
      have hsize_l : v_l.sizeof = τ.sizeof := by
        have heq := Val.update_sizeof_eq hv_look hv_upd (by simpa [Val.sizeof] using hsize_sym.symm)
        omega
      have hty_l : EqUpToRegions (stateValTy Ω_l v_l) τ := by
        have heq_ty : v_r.ty = v_l.ty :=
          Val.update_ty_eq hv_look hv_upd (by simpa [Val.ty] using hty_sym.symm)
        simpa [stateValTy, heq_ty] using hty
      obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 τ_b))
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l_opt]
      obtain ⟨Ω₂_l, hclear₂_l, hlook_2l⟩ := State.update_lookup_self hloan_1l v_l
      obtain ⟨Ω₁_mid, hcomm_c1, hcomm_c2⟩ :=
        State.update_comm_of_disjoint hdisj_bor_loan hclear₁_l hupd_loan_r
      rw [hclear₁] at hcomm_c2
      injection hcomm_c2 with hEq1; subst hEq1
      have hupd_2_to_r : Ω₂_l.update (h_loan.append vh') (.sym σ τ_sym) = some Ω₂_r := by
        rw [State.update_append hlook_2l vh' hv_upd]
        exact (State.update_idem hclear₂_l v_r).trans
          ((State.update_idem hcomm_c1 v_r).symm.trans hclear₂)
      have hlook_2_vh : Ω₂_l.lookup (h_loan.append vh') = some v_sym := by
        rw [State.lookup_append hlook_2l]; exact hv_look
      have hnotAbs_2_vh : (h_loan.append vh').insideAbs = Bool.false := by
        rw [Hole.insideAbs_append]; exact hloanNotAbs
      have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
        State.FreshLoan.of_lookup_false_update hlook_2_vh hupd_2_to_r
          (Val.containsLoan_false_of_isPlainVal hplain_sym ℓ)
          (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs_2_vh] at hc; cases hc) hnoLoan
      obtain ⟨Ω₃_l, hupd₁_l, hlook_3l_bor⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_l)
      have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l_opt]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
      have hlook_final_bor : Ω'_l.lookup h_borrow = some (.borrowMut ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan.symm hupd₂_l, hlook_3l_bor]
      have hlook_final_vh : Ω'_l.lookup ((Hole.step h_borrow .borrowMut).append vh') = some v_sym := by
        have hstep_bor : Ω'_l.lookup (.step h_borrow .borrowMut) = some v_l := by
          simp [State.lookup, hlook_final_bor]
        rw [State.lookup_append hstep_bor]; exact hv_look
      have hupd_final_vh : Ω'_l.update ((Hole.step h_borrow .borrowMut).append vh') (.sym σ τ_sym) =
          some Ω'_r := by
        have hbor_upd : (Val.borrowMut ℓ v_l).update (Hole.ValHole.prepend .borrowMut vh') (.sym σ τ_sym) =
            some (.borrowMut ℓ v_r) := by
          rw [Val.update_prepend]; simp [hv_upd]
        rw [← Hole.append_prepend, State.update_append hlook_final_bor _ hbor_upd]
        obtain ⟨Ω_vr, h_vr, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
        obtain ⟨Ω₃_mid, hc₁, hc₂⟩ :=
          State.update_comm_of_disjoint hdisj_bor_loan.symm hupd_loan_r h_vr
        rw [hupd₁] at hc₁
        injection hc₁ with hEq3; subst hEq3
        have h_vr_loan : Ω_vr.update h_loan (.loanMut ℓ τ) = some Ω'_r :=
          (State.update_idem hc₂ (.loanMut ℓ τ)).symm.trans hupd₂
        have h3l_bor : Ω₃_l.update h_borrow (.borrowMut ℓ v_r) = some Ω_vr :=
          (State.update_idem hupd₁_l (.borrowMut ℓ v_r)).trans h_vr
        obtain ⟨Ω_end, hd₁, hd₂⟩ :=
          State.update_comm_of_disjoint hdisj_bor_loan.symm hupd₂_l h3l_bor
        rw [h_vr_loan] at hd₂
        injection hd₂ with hEq4; subst hEq4
        exact hd₁
      have hlook_vl : Ω_l.lookup (.step h_loan .loanShr) = some v_l := by
        simp [State.lookup, hloan_l_opt]
      have hfresh_3l : Ω₃_l.FreshSym σ := by
        have hnosym_vl : v_l.containsSym σ = Bool.false :=
          hfresh_sym.containsSym_false_of_lookup hlook_vl
        exact State.FreshSym.of_update hfresh_sym hupd₁_l (by simp [Val.containsSym, hnosym_vl])
      have hfresh'_l : Ω'_l.FreshSym σ :=
        State.FreshSym.of_update hfresh_3l hupd₂_l rfl
      exact ⟨Ω'_l, (Hole.step h_borrow .borrowMut).append vh',
        ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, ℓ, τ, τ_b, v_l,
          hloan_l_opt, hbor_l, hloanNotAbs, hborNotAbs, hvalid_l, hnotInShr,
          hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize_l, hty_l⟩,
        hlook_final_vh, hfresh'_l, hupd_final_vh,
        Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; exact hborNotAbs)⟩
  · -- `h_sym` is disjoint from BOTH `h_borrow` and `h_loan`.
    have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rwa [State.lookup_of_update_disjoint hdisj_loan hupd_sym] at hloan
    obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 τ_b))
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l]
    obtain ⟨Ω₂_l, hclear₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ :=
      State.update_comm_of_disjoint hdisj_bor hupd_sym hclear₁_l
    rw [hclear₁] at hc₁; injection hc₁ with hEq1; subst hEq1
    obtain ⟨Ω₂_mid, hd₁, hd₂⟩ :=
      State.update_comm_of_disjoint hdisj_loan hc₂ hclear₂_l
    rw [hclear₂] at hd₁; injection hd₁ with hEq2; subst hEq2
    have hlook_2_sym : Ω₂_l.lookup h_sym = some v_sym := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hclear₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hclear₁_l, hlook_sym]
    have huniq_2 : ∀ absId, h_sym.root.absId? = some absId → Ω₂_l.abs.countP (fun B => B.absId == absId) ≤ 1 :=
      fun a ha => by
        rw [State.countP_absId_eq_of_update a hclear₂_l, State.countP_absId_eq_of_update a hclear₁_l]
        exact huniq_sym a ha
    have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
      State.FreshLoan.of_lookup_false_update hlook_2_sym hd₂
        (Val.containsLoan_false_of_isPlainVal hplain_sym ℓ) huniq_2 hnoLoan
    obtain ⟨Ω₃_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
    have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
    obtain ⟨Ω₃_mid, he₁, he₂⟩ :=
      State.update_comm_of_disjoint hdisj_bor hupd_sym hupd₁_l
    rw [hupd₁] at he₁; injection he₁ with hEq3; subst hEq3
    obtain ⟨Ω'_mid, hf₁, hf₂⟩ :=
      State.update_comm_of_disjoint hdisj_loan he₂ hupd₂_l
    rw [hupd₂] at hf₁; injection hf₁ with hEq4; subst hEq4
    have hlook'_sym : Ω'_l.lookup h_sym = some v_sym := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook_sym]
    have hlook_vr : Ω_l.lookup (.step h_loan .loanShr) = some v_r := by
      simp [State.lookup, hloan_l]
    have hfresh_3l : Ω₃_l.FreshSym σ := by
      have hnosym_vr : v_r.containsSym σ = Bool.false :=
        hfresh_sym.containsSym_false_of_lookup hlook_vr
      exact State.FreshSym.of_update hfresh_sym hupd₁_l (by simp [Val.containsSym, hnosym_vr])
    have hfresh'_l : Ω'_l.FreshSym σ :=
      State.FreshSym.of_update hfresh_3l hupd₂_l rfl
    exact ⟨Ω'_l, h_sym,
      ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, ℓ, τ, τ_b, v_r,
        hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize, hty⟩,
      hlook'_sym, hfresh'_l, hf₂, (huniq_in.of_update hupd₁_l).of_update hupd₂_l⟩

theorem ReorgEnv.activateReserved_comm_toSymbolic
    {S_l : EnvState} {Ω_r Ω₁_r Ω₂_r Ω₃_r Ω'_r : State} {h_sym h_loan h_borrow : Hole}
    {v_sym v_r : Val} {σ : SymId} {τ_sym τ τ_b : Ty} {hv_sym : HLLC.Val} {ℓ : Loan}
    (hlook_sym : S_l.lookup h_sym = some v_sym) (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : S_l.FreshSym σ) (hupd_sym : S_l.Ω.update h_sym (.sym σ τ_sym) = some Ω_r)
    (heval_sym : EvalVal S_l.Ω S_l.ρ v_sym (some hv_sym))
    (hsize_sym : v_sym.sizeof = τ_sym.sizeof) (hty_sym : v_sym.ty = τ_sym)
    (huniq_sym : ∀ absId, h_sym.root.absId? = some absId → S_l.Ω.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hloan : Ω_r.lookup h_loan = some (.loanShr ℓ v_r))
    (hbor : Ω_r.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω_r.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁_r)
    (hclear₂ : Ω₁_r.update h_loan v_r = some Ω₂_r)
    (hnoLoan : Ω₂_r.FreshLoan ℓ)
    (hupd₁ : Ω_r.update h_borrow (.borrowMut ℓ v_r) = some Ω₃_r)
    (hupd₂ : Ω₃_r.update h_loan (.loanMut ℓ τ) = some Ω'_r)
    (hsize : v_r.sizeof = τ.sizeof) (hty : EqUpToRegions (stateValTy Ω_r v_r) τ) :
    ∃ Ω'_l, IsActivateReservedStep S_l.Ω Ω'_l ∧
      ∀ ρ'_l ρ'_r,
        (S_l.stepTo Ω'_l ρ'_l).WF → (S_l.stepTo Ω'_r ρ'_r).WF →
        (∀ σ₀, ρ'_l.lookup? (symVar σ₀) = S_l.ρ.lookup? (symVar σ₀)) →
        (∀ a, ρ'_l.lookup? (backVar a) = S_l.ρ.lookup? (backVar a)) →
        (∀ σ₀, ρ'_r.lookup? (symVar σ₀) = (S_l.ρ.set (symVar σ) hv_sym).lookup? (symVar σ₀)) →
        (∀ a, ρ'_r.lookup? (backVar a) = S_l.ρ.lookup? (backVar a)) →
        StateRelEnv (S_l.stepTo Ω'_l ρ'_l) (S_l.stepTo Ω'_r ρ'_r) := by
  obtain ⟨Ω'_l, h'_sym, hs_l, hlook', hfresh', hupd', huniq'⟩ := activateReserved_comm_toSymbolic_aux
    hlook_sym hplain_sym hfresh_sym hupd_sym hsize_sym hty_sym huniq_sym
    hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty
  refine ⟨Ω'_l, hs_l, fun ρ'_l ρ'_r hwf_l hwf_r hsym_l hback_l hsym_r hback_r => ?_⟩
  have hstep : StateRelEnv (S_l.stepTo Ω'_l ρ'_l) (S_l.stepTo Ω'_r (ρ'_l.set (symVar σ) hv_sym)) :=
    .toSymbolic hlook' hplain_sym hfresh' hupd'
      (heval_sym.of_isPlainVal hplain_sym fun σ₀ _ => hsym_l σ₀) hsize_sym hty_sym huniq'
  refine hstep.trans (StateRelEnv.of_wf_sym_abs rfl (hstep.preserves_wf hwf_l) hwf_r (fun σ₀ _ => ?_)
    fun B _ f₀ f₁ hf₀ hf₁ => ?_)
  · dsimp [EnvState.stepTo]
    rw [hsym_r σ₀]; by_cases hEq : symVar σ₀ = symVar σ <;> simp [hEq, hsym_l σ₀]
  · dsimp [EnvState.stepTo] at hf₀ hf₁
    rw [HLLCEnv.lookup?_set_ne (symVar_ne_backVar σ B.absId).symm, hback_l] at hf₀
    rw [hback_r] at hf₁; rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _

/-! ### 4. `Reorg.expandPair` Commutation Helpers -/

theorem ReorgEnv.expandPair_comm_toSymbolic
    {S_l : EnvState} {Ω_r Ω'_r : State} {h_sym h : Hole} {v_sym : Val}
    {σ_s σ σ₀ σ₁ : SymId} {τ_s τ₀ τ₁ : Ty} {hv_sym hv₀ hv₁ : HLLC.Val}
    (hS_l : S_l.WF)
    (hlook_sym : S_l.lookup h_sym = some v_sym)
    (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : S_l.FreshSym σ_s)
    (hupd_sym : S_l.Ω.update h_sym (.sym σ_s τ_s) = some Ω_r)
    (heval_sym : EvalVal S_l.Ω S_l.ρ v_sym (some hv_sym))
    (hsize_sym : v_sym.sizeof = τ_s.sizeof)
    (hty_sym : v_sym.ty = τ_s)
    (huniq_sym : ∀ absId, h_sym.root.absId? = some absId → S_l.Ω.abs.countP (fun B => B.absId == absId) ≤ 1)
    (huniq_h : ∀ absId, h.root.absId? = some absId → S_l.Ω.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hlook : Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hlook_ρ : (S_l.ρ.set (symVar σ_s) hv_sym).lookup? (symVar σ) = some (.pair hv₀ hv₁))
    (hfresh₀ : Ω_r.FreshSym σ₀)
    (hfresh₁ : Ω_r.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧
      StateRelEnv S'_l
        (S_l.stepTo Ω'_r (((S_l.ρ.set (symVar σ_s) hv_sym).set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) := by
  have huniq_sym_in : h_sym.UniqueAbsIn S_l.Ω := Hole.uniqueAbsIn_iff_countP.mpr huniq_sym
  have huniq_h_in : h.UniqueAbsIn S_l.Ω := Hole.uniqueAbsIn_iff_countP.mpr huniq_h
  have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ_s τ_s) := State.lookup_of_update hupd_sym
  let ρ'_r := ((S_l.ρ.set (symVar σ_s) hv_sym).set (symVar σ₀) hv₀).set (symVar σ₁) hv₁
  have hno_r : ρ'_r.NoTmpVars := HLLCEnv.noTmpVars_set
    (HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_set hS_l.no_tmp (symVar_ne_tmpVar _) _) (symVar_ne_tmpVar _) _)
    (symVar_ne_tmpVar _) _
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ_s τ_s) hlook with ⟨vh, rfl⟩ | hdisj
  · rw [State.lookup_append hlook vh] at hlook_sym_r
    obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ (.pair τ₀ τ₁)) hlook_sym_r
    simp only [Hole.append] at hlook_sym hupd_sym huniq_sym; cases heq
    simp only [HLLCEnv.lookup?_set_self, Option.some.injEq] at hlook_ρ; subst hlook_ρ
    have hne_s0 : σ_s ≠ σ₀ := fun e => by have hc := hfresh₀.containsSym_false_of_lookup hlook; simp [Val.containsSym, e] at hc
    have hne_s1 : σ_s ≠ σ₁ := fun e => by have hc := hfresh₁.containsSym_false_of_lookup hlook; simp [Val.containsSym, e] at hc
    have hupd_l_r : S_l.Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r :=
      (State.update_idem hupd_sym _).symm.trans hupd
    have hfr_s_r : Ω'_r.FreshSym σ_s := State.FreshSym.of_update hfresh_sym hupd_l_r (by simp [Val.containsSym, hne_s0, hne_s1])
    cases v_sym with
    | pair w₀ w₁ =>
      simp only [Val.isPlainVal, Bool.and_eq_true] at hplain_sym
      simp only [Val.ty, Ty.pair.injEq] at hty_sym
      obtain ⟨ha, hb⟩ : EvalVal S_l.Ω S_l.ρ w₀ (some hv₀) ∧ EvalVal S_l.Ω S_l.ρ w₁ (some hv₁) := by
        generalize e : (some (HLLC.Val.pair hv₀ hv₁) : Option HLLC.Val) = out at heval_sym
        cases heval_sym with | @pair _ _ a? b? g₀ g₁ =>
          cases a? <;> cases b? <;> simp [pairHLLCOpt] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨g₀, g₁⟩
      have hp := StateRelMEnv.toSymbolic_pair_of_update_fresh hS_l hlook_sym hplain_sym.1 hplain_sym.2
        ha hb hty_sym.1 hty_sym.2 huniq_h hupd_sym hfresh₀ hfresh₁ hne hupd_l_r
      refine ⟨S_l, .inl rfl, (hp.trans_zero_right (StateRelMEnv.of_wf_left_eq (hp.preserves_wf hS_l) ρ'_r hno_r
        (fun σ' hnot => ?_) (fun A _ => by simp [ρ'_r, (symVar_ne_backVar _ A.absId).symm])
        (fun id _ => by simp [ρ'_r, identToHLLC_ne_symVar id]))).to_stateRelEnv⟩
      have hns : σ' ≠ σ_s := fun e => hnot (e ▸ hfr_s_r)
      by_cases h1 : σ' = σ₁
      · subst h1; simp [ρ'_r]
      · by_cases h0 : σ' = σ₀ <;> simp [ρ'_r, h0, mt symVar_inj.mp h1, mt symVar_inj.mp hns]
    | sym σ_l τ_l =>
      simp only [Val.ty] at hty_sym; subst hty_sym
      have hl_σl : S_l.ρ.lookup? (symVar σ_l) = some (.pair hv₀ hv₁) :=
        (EvalVal.sym σ_l (.pair τ₀ τ₁)).det heval_sym
      obtain ⟨σ₀', hgt₀', hfresh₀'⟩ := S_l.Ω.exists_fresh_sym_gt (max σ_s (max σ₀ σ₁))
      obtain ⟨σ₁', hgt₁', hfresh₁'⟩ := S_l.Ω.exists_fresh_sym_gt σ₀'
      have hne' : σ₀' ≠ σ₁' := Nat.ne_of_lt hgt₁'
      have h0_lt0 : σ₀ < σ₀' := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hgt₀'
      have h1_lt0 : σ₁ < σ₀' := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hgt₀'
      obtain ⟨Ω'_l, hupd_exp, hlook_exp⟩ := State.update_lookup_self hlook_sym (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁))
      let S'_l := S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁)
      have hs_l : IsZeroOrOneExpandPairEnv S_l S'_l :=
        .inr ⟨Ω'_l, h, σ_l, σ₀', σ₁', τ₀, τ₁, hv₀, hv₁, hlook_sym, hl_σl, hfresh₀', hfresh₁', hne', hupd_exp, huniq_h_in, rfl⟩
      have hS'_l : S'_l.WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
      have hp := StateRelMEnv.toSymbolic_pair_of_update_fresh hS'_l hlook_exp rfl rfl
        (by simpa [S'_l, mt symVar_inj.mp hne'] using EvalVal.sym (Ω := Ω'_l) (ρ := S'_l.ρ) σ₀' τ₀)
        (by simpa [S'_l] using EvalVal.sym (Ω := Ω'_l) (ρ := S'_l.ρ) σ₁' τ₁) rfl rfl
        (fun a ha => by dsimp [S'_l]; rw [State.countP_absId_eq_of_update a hupd_exp]; exact huniq_h a ha)
        ((State.update_idem hupd_exp _).trans hupd_sym) hfresh₀ hfresh₁ hne ((State.update_idem hupd_exp _).trans hupd_l_r)
      have hfr0' : Ω'_r.FreshSym σ₀' := State.FreshSym.of_update hfresh₀' hupd_l_r
        (by simp [Val.containsSym, Nat.ne_of_gt h0_lt0, Nat.ne_of_gt h1_lt0])
      have hfr1' : Ω'_r.FreshSym σ₁' := State.FreshSym.of_update hfresh₁' hupd_l_r
        (by simp [Val.containsSym, Nat.ne_of_gt (Nat.lt_trans h0_lt0 hgt₁'), Nat.ne_of_gt (Nat.lt_trans h1_lt0 hgt₁')])
      refine ⟨S'_l, hs_l, (hp.trans_zero_right (StateRelMEnv.of_wf_left_eq (hp.preserves_wf hS'_l) ρ'_r hno_r
        (fun σ' hnot => ?_) (fun A _ => by simp [S'_l, ρ'_r, (symVar_ne_backVar _ A.absId).symm])
        (fun id _ => by simp [S'_l, ρ'_r, identToHLLC_ne_symVar id]))).to_stateRelEnv⟩
      have hns : σ' ≠ σ_s := fun e => hnot (e ▸ hfr_s_r)
      have hn0' : σ' ≠ σ₀' := fun e => hnot (e ▸ hfr0')
      have hn1' : σ' ≠ σ₁' := fun e => hnot (e ▸ hfr1')
      by_cases h1 : σ' = σ₁
      · subst h1; simp [S'_l, ρ'_r]
      · by_cases h0 : σ' = σ₀ <;>
          simp [S'_l, ρ'_r, h0, mt symVar_inj.mp h1, mt symVar_inj.mp hns, mt symVar_inj.mp hn0', mt symVar_inj.mp hn1']
    | lit l => cases l <;> cases hty_sym
    | left _ _ | right _ _ => cases hty_sym
    | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ => cases hplain_sym
  · -- `h_sym.Disjoint h`:
    have hlook_l : S_l.Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_sym] at hlook
    have hne_σ_s : σ ≠ σ_s := fun e => by
      have hc := hfresh_sym.containsSym_false_of_lookup hlook_l; simp [Val.containsSym, e] at hc
    have hl_σ : S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) := by
      rwa [HLLCEnv.lookup?_set_ne (mt symVar_inj.mp hne_σ_s)] at hlook_ρ
    obtain ⟨σ₀', hgt₀', hfresh₀'⟩ := S_l.Ω.exists_fresh_sym_gt (max σ_s (max σ₀ σ₁))
    obtain ⟨σ₁', hgt₁', hfresh₁'⟩ := S_l.Ω.exists_fresh_sym_gt σ₀'
    have hne' : σ₀' ≠ σ₁' := Nat.ne_of_lt hgt₁'
    have hs_lt0 : σ_s < σ₀' := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt₀'
    have h0_lt0 : σ₀ < σ₀' := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hgt₀'
    have h1_lt0 : σ₁ < σ₀' := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hgt₀'
    have hne_s0 : σ_s ≠ σ₀' := Nat.ne_of_lt hs_lt0
    have hne_s1 : σ_s ≠ σ₁' := Nat.ne_of_lt (Nat.lt_trans hs_lt0 hgt₁')
    obtain ⟨Ω'_l, hupd_exp, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁))
    let S'_l := S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁)
    have hs_l : IsZeroOrOneExpandPairEnv S_l S'_l :=
      .inr ⟨Ω'_l, h, σ, σ₀', σ₁', τ₀, τ₁, hv₀, hv₁, hlook_l, hl_σ, hfresh₀', hfresh₁', hne', hupd_exp, huniq_h_in, rfl⟩
    have hS'_l : S'_l.WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
    obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_sym hupd_exp
    have hlook'_sym : S'_l.lookup h_sym = some v_sym := by
      change Ω'_l.lookup _ = _; rw [State.lookup_of_update_disjoint hdisj.symm hupd_exp]; exact hlook_sym
    have hfresh_s_exp : Ω'_l.FreshSym σ_s :=
      State.FreshSym.of_update hfresh_sym hupd_exp (by simp [Val.containsSym, hne_s0, hne_s1])
    have hev'_sym : EvalVal Ω'_l S'_l.ρ v_sym (some hv_sym) :=
      heval_sym.of_isPlainVal hplain_sym fun σ' hc => by
        have hn0 : σ' ≠ σ₀' := fun e => by rw [e, hfresh₀'.containsSym_false_of_lookup hlook_sym] at hc; cases hc
        have hn1 : σ' ≠ σ₁' := fun e => by rw [e, hfresh₁'.containsSym_false_of_lookup hlook_sym] at hc; cases hc
        simp [S'_l, mt symVar_inj.mp hn0, mt symVar_inj.mp hn1]
    have hstep_sym : StateRelMEnv 0 S'_l (S'_l.stepTo Ω_mid (S'_l.ρ.set (symVar σ_s) hv_sym)) :=
      StateRelMEnv.toSymbolic hlook'_sym hplain_sym hfresh_s_exp hc₂ hev'_sym hsize_sym hty_sym
        (huniq_sym_in.of_update hupd_exp)
    let S_mid := S'_l.stepTo Ω_mid (S'_l.ρ.set (symVar σ_s) hv_sym)
    have hS_mid : S_mid.WF := hstep_sym.preserves_wf hS'_l
    have hlook_mid : S_mid.lookup h = some (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) := State.lookup_of_update hc₁
    have huniq_mid : ∀ absId, h.root.absId? = some absId → S_mid.Ω.abs.countP (fun B => B.absId == absId) ≤ 1 :=
      fun a ha => by
        dsimp [S_mid]; rw [State.countP_absId_eq_of_update a hc₁, State.countP_absId_eq_of_update a hupd_sym]
        exact huniq_h a ha
    obtain ⟨Ω_ref, hupd_r_self, _⟩ := State.update_lookup_self hlook (.sym σ (.pair τ₀ τ₁))
    have hfresh₀_ref : Ω_ref.FreshSym σ₀ := State.FreshSym.of_update hfresh₀ hupd_r_self (hfresh₀.containsSym_false_of_lookup hlook)
    have hfresh₁_ref : Ω_ref.FreshSym σ₁ := State.FreshSym.of_update hfresh₁ hupd_r_self (hfresh₁.containsSym_false_of_lookup hlook)
    have hp := StateRelMEnv.toSymbolic_pair_of_update_fresh hS_mid hlook_mid rfl rfl
      (by simpa [S_mid, S'_l, mt symVar_inj.mp hne_s0.symm, mt symVar_inj.mp hne'] using EvalVal.sym (Ω := Ω_mid) (ρ := S_mid.ρ) σ₀' τ₀)
      (by simpa [S_mid, S'_l, mt symVar_inj.mp hne_s1.symm] using EvalVal.sym (Ω := Ω_mid) (ρ := S_mid.ρ) σ₁' τ₁)
      rfl rfl huniq_mid ((State.update_idem hc₁ _).trans hupd_r_self) hfresh₀_ref hfresh₁_ref hne
      ((State.update_idem hc₁ _).trans hupd)
    have hfr0' : Ω'_r.FreshSym σ₀' := State.FreshSym.of_update
      (State.FreshSym.of_update hfresh₀' hupd_sym (by simp [Val.containsSym, hne_s0.symm])) hupd
      (by simp [Val.containsSym, Nat.ne_of_gt h0_lt0, Nat.ne_of_gt h1_lt0])
    have hfr1' : Ω'_r.FreshSym σ₁' := State.FreshSym.of_update
      (State.FreshSym.of_update hfresh₁' hupd_sym (by simp [Val.containsSym, hne_s1.symm])) hupd
      (by simp [Val.containsSym, Nat.ne_of_gt (Nat.lt_trans h0_lt0 hgt₁'), Nat.ne_of_gt (Nat.lt_trans h1_lt0 hgt₁')])
    have hstep_all := hstep_sym.trans_zero_right hp
    refine ⟨S'_l, hs_l, (hstep_all.trans_zero_right (StateRelMEnv.of_wf_left_eq (hstep_all.preserves_wf hS'_l) ρ'_r hno_r
      (fun σ' hnot => ?_) (fun A _ => by simp [S_mid, S'_l, ρ'_r, (symVar_ne_backVar _ A.absId).symm])
      (fun id _ => by simp [S_mid, S'_l, ρ'_r, identToHLLC_ne_symVar id]))).to_stateRelEnv⟩
    have hn0' : σ' ≠ σ₀' := fun e => hnot (e ▸ hfr0')
    have hn1' : σ' ≠ σ₁' := fun e => hnot (e ▸ hfr1')
    by_cases h1 : σ' = σ₁
    · subst h1; simp [S_mid, S'_l, ρ'_r]
    · by_cases h0 : σ' = σ₀
      · subst h0; simp [S_mid, S'_l, ρ'_r, mt symVar_inj.mp h1]
      · by_cases hs : σ' = σ_s <;>
          simp [S_mid, S'_l, ρ'_r, hs, mt symVar_inj.mp h1, mt symVar_inj.mp h0, mt symVar_inj.mp hn0', mt symVar_inj.mp hn1']

theorem Val.containsSym_false_of_isAnonClearable {v : Val}
    (hclear : v.isAnonClearable = Bool.true) (σ : SymId) : v.containsSym σ = Bool.false := by
  induction v with
  | lit _ | bot _ => rfl
  | left v _ ih | right v _ ih => exact ih hclear
  | pair a b iha ihb =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hclear
    simp [Val.containsSym, iha hclear.1, ihb hclear.2]
  | _ => cases hclear

theorem State.root_ne_unnamed_of_lookup_containsSym {Ω : State} {u : Unnamed} {v_anon : Val}
    (hclear : v_anon.isAnonClearable = Bool.true)
    {h : Hole} {w : Val} (σ : SymId)
    (hlook : (Ω.set (.unnamed u) v_anon).lookup h = some w)
    (hcon : w.containsSym σ = Bool.true) :
    h.root ≠ .id (.unnamed u) := by
  intro hroot
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [hroot, Hole.ofRoot] at h_eq
  have hlook_u : (Ω.set (.unnamed u) v_anon).lookup (.id (.unnamed u)) = some v_anon :=
    State.set_self Ω (.unnamed u) v_anon
  rw [h_eq, State.lookup_append hlook_u vh] at hlook
  have hcon_anon := Val.containsSym_of_lookup hlook hcon
  rw [Val.containsSym_false_of_isAnonClearable hclear σ] at hcon_anon
  contradiction

theorem ReorgEnv.expandPair_comm_anonValue
    {S_l : EnvState} {Ω'_r : State} {u : Unnamed} {v_anon : Val} {hv?_anon : Option HLLC.Val}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : HLLC.Val}
    (hS_l : S_l.WF)
    (hfreshAnon : S_l (.unnamed u) = Option.none)
    (hclear : v_anon.isAnonClearable = Bool.true)
    (heval_anon : EvalValDefault S_l.Ω S_l.ρ v_anon hv?_anon)
    (hlook : (S_l.Ω.set (.unnamed u) v_anon).lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hlook_ρ : (S_l.ρ.setOpt (anonVar u) hv?_anon).lookup? (symVar σ) = some (.pair hv₀ hv₁))
    (hfresh₀ : (S_l.Ω.set (.unnamed u) v_anon).FreshSym σ₀)
    (hfresh₁ : (S_l.Ω.set (.unnamed u) v_anon).FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : (S_l.Ω.set (.unnamed u) v_anon).update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r)
    (huniq : h.UniqueAbsIn (S_l.Ω.set (.unnamed u) v_anon)) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧
      StateRelEnv S'_l
        (S_l.stepTo Ω'_r (((S_l.ρ.setOpt (anonVar u) hv?_anon).set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) := by
  change S_l.Ω (.unnamed u) = Option.none at hfreshAnon
  have hne_root : h.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsSym hclear σ hlook (by simp [Val.containsSym])
  have hlook_l : S_l.Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
    rwa [State.lookup_set_ne_root S_l.Ω v_anon hne_root] at hlook
  have hl_σ : S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) := by
    rwa [HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm] at hlook_ρ
  have huniq_l : h.UniqueAbsIn S_l.Ω := (Hole.uniqueAbsIn_set h S_l.Ω (.unnamed u) v_anon).mp huniq
  have hfresh₀_l : S_l.Ω.FreshSym σ₀ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfreshAnon] at hget; contradiction
      · exact hfresh₀ (Or.inl ⟨id', w, by rw [State.set_ne S_l.Ω _ hid, hget], hcon⟩)
    · exact hfresh₀ (Or.inr hA)
  have hfresh₁_l : S_l.Ω.FreshSym σ₁ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfreshAnon] at hget; contradiction
      · exact hfresh₁ (Or.inl ⟨id', w, by rw [State.set_ne S_l.Ω _ hid, hget], hcon⟩)
    · exact hfresh₁ (Or.inr hA)
  rw [State.update_set_ne_root S_l.Ω v_anon _ hne_root] at hupd
  cases hupd_l : S_l.Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) with
  | none => simp [hupd_l] at hupd
  | some Ω'_l =>
    simp only [hupd_l, Option.map_some, Option.some.injEq] at hupd; subst hupd
    have hfreshAnon' : Ω'_l (.unnamed u) = Option.none := by
      rw [State.update_apply_ne_root hupd_l hne_root, hfreshAnon]
    let S'_l := S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
    have hs_l : IsZeroOrOneExpandPairEnv S_l S'_l :=
      .inr ⟨Ω'_l, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hl_σ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩
    have hS'_l : S'_l.WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
    have hanon : StateRelMEnv 0 S'_l (S'_l.stepTo (Ω'_l.set (.unnamed u) v_anon) (S'_l.ρ.setOpt (anonVar u) hv?_anon)) :=
      .anonValue hfreshAnon' hclear (heval_anon.of_isAnonClearable hclear)
    let ρ'_r := (((S_l.ρ.setOpt (anonVar u) hv?_anon).set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
    refine ⟨S'_l, hs_l, (hanon.trans_zero_right (StateRelMEnv.of_wf_left_eq (hanon.preserves_wf hS'_l) ρ'_r
      (HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_setOpt hS_l.no_tmp (anonVar_ne_tmpVar u) _)
        (symVar_ne_tmpVar _) _) (symVar_ne_tmpVar _) _)
      (fun σ' _ => by
        dsimp [S'_l, ρ'_r]; rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ').symm]
        by_cases h1 : σ' = σ₁
        · subst h1; simp
        · by_cases h0 : σ' = σ₀ <;> simp [h0, mt symVar_inj.mp h1, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ').symm])
      (fun A _ => by simp [S'_l, ρ'_r, (symVar_ne_backVar _ A.absId).symm, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u A.absId).symm])
      (fun id _ => by
        dsimp [S'_l, ρ'_r]
        by_cases hid : identToHLLC id = anonVar u
        · cases hv?_anon <;> simp [HLLCEnv.setOpt, hid, anonVar_ne_symVar u]
        · simp [HLLCEnv.lookup?_setOpt_of_ne _ hid hv?_anon, identToHLLC_ne_symVar id]))).to_stateRelEnv⟩

theorem ReorgEnv.expandPair_comm_abs_only
    {S_l S_r : EnvState} {Ω'_r : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : HLLC.Val}
    (hS_l : S_l.WF)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : S_r.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hlook_ρ_l : S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁))
    (hfresh₀ : S_r.FreshSym σ₀)
    (hfresh₁ : S_r.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : S_r.Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r)
    (henv : S_r.Ω.env = S_l.Ω.env)
    (hstep : ∀ (x : State) (σ₀' σ₁' : SymId),
      StateRelEnv
        (S_l.stepTo { x with abs := S_l.Ω.abs } ((S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁))
        (S_r.stepTo { x with abs := S_r.Ω.abs } ((S_r.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁))) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧
      StateRelEnv S'_l (S_r.stepTo Ω'_r ((S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) := by
  have hlook_l : S_l.Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotAbs]; exact hlook
  let Ω_both : State := { S_l.Ω with abs := S_l.Ω.abs ++ S_r.Ω.abs }
  obtain ⟨σ₀', hgt₀', hfr₀'⟩ := Ω_both.exists_fresh_sym_gt (max σ₀ σ₁)
  obtain ⟨σ₁', hgt₁', hfr₁'⟩ := Ω_both.exists_fresh_sym_gt σ₀'
  have hne' : σ₀' ≠ σ₁' := Nat.ne_of_lt hgt₁'
  have h0_lt0 : σ₀ < σ₀' := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt₀'
  have h1_lt0 : σ₁ < σ₀' := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hgt₀'
  have hget_eq : ∀ i, S_r.Ω i = S_l.Ω i := fun i => by
    cases S_r with | mk Ω_r _ => cases S_l with | mk Ω_l _ => cases Ω_r; cases Ω_l; dsimp at henv ⊢; rw [henv]; rfl
  have hfresh₀' : S_l.Ω.FreshSym σ₀' := fun hc => hfr₀' (hc.imp id fun ⟨B, hB, h⟩ => ⟨B, List.mem_append_left _ hB, h⟩)
  have hfresh₁' : S_l.Ω.FreshSym σ₁' := fun hc => hfr₁' (hc.imp id fun ⟨B, hB, h⟩ => ⟨B, List.mem_append_left _ hB, h⟩)
  have hfresh₀'_r : S_r.Ω.FreshSym σ₀' := fun hc => hfr₀' (hc.imp (fun ⟨i, w, hg, h⟩ => ⟨i, w, (hget_eq i).symm.trans hg, h⟩) fun ⟨B, hB, h⟩ => ⟨B, List.mem_append_right _ hB, h⟩)
  have hfresh₁'_r : S_r.Ω.FreshSym σ₁' := fun hc => hfr₁' (hc.imp (fun ⟨i, w, hg, h⟩ => ⟨i, w, (hget_eq i).symm.trans hg, h⟩) fun ⟨B, hB, h⟩ => ⟨B, List.mem_append_right _ hB, h⟩)
  obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁))
  obtain ⟨hupd_mid, habs'_l⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := S_l.Ω) (Ω₂ := S_r.Ω) henv.symm hnotAbs hupd_l
  let S'_l := S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁)
  have hs_l : IsZeroOrOneExpandPairEnv S_l S'_l :=
    .inr ⟨Ω'_l, h, σ, σ₀', σ₁', τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ_l, hfresh₀', hfresh₁', hne', hupd_l,
      Hole.uniqueAbsIn_of_insideAbs_false hnotAbs, rfl⟩
  let S_mid := S_r.stepTo { Ω'_l with abs := S_r.Ω.abs } ((S_r.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁)
  have hstep_abs : StateRelEnv S'_l S_mid := by
    have hs := hstep Ω'_l σ₀' σ₁'; rwa [State.with_abs_eq_self habs'_l.symm] at hs
  have hS_mid : S_mid.WF := hstep_abs.preserves_wf (ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv)
  obtain ⟨Ω_ref, hupd_r_self, _⟩ := State.update_lookup_self hlook (.sym σ (.pair τ₀ τ₁))
  have hfresh₀_ref : Ω_ref.FreshSym σ₀ := State.FreshSym.of_update hfresh₀ hupd_r_self (hfresh₀.containsSym_false_of_lookup hlook)
  have hfresh₁_ref : Ω_ref.FreshSym σ₁ := State.FreshSym.of_update hfresh₁ hupd_r_self (hfresh₁.containsSym_false_of_lookup hlook)
  have hp := StateRelMEnv.toSymbolic_pair_of_update_fresh hS_mid (State.lookup_of_update hupd_mid) rfl rfl
    (by simpa [S_mid, mt symVar_inj.mp hne'] using EvalVal.sym (Ω := S_mid.Ω) (ρ := S_mid.ρ) σ₀' τ₀)
    (by simpa [S_mid] using EvalVal.sym (Ω := S_mid.Ω) (ρ := S_mid.ρ) σ₁' τ₁) rfl rfl
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc)
    ((State.update_idem hupd_mid _).trans hupd_r_self) hfresh₀_ref hfresh₁_ref hne ((State.update_idem hupd_mid _).trans hupd)
  have hfr0' : Ω'_r.FreshSym σ₀' := State.FreshSym.of_update hfresh₀'_r hupd
    (by simp [Val.containsSym, Nat.ne_of_gt h0_lt0, Nat.ne_of_gt h1_lt0])
  have hfr1' : Ω'_r.FreshSym σ₁' := State.FreshSym.of_update hfresh₁'_r hupd
    (by simp [Val.containsSym, Nat.ne_of_gt (Nat.lt_trans h0_lt0 hgt₁'), Nat.ne_of_gt (Nat.lt_trans h1_lt0 hgt₁')])
  let ρ'_r := ((S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
  have hno_Sr : S_r.ρ.NoTmpVars := fun i => by
    have h := hS_mid.no_tmp i
    simpa [S_mid, (symVar_ne_tmpVar _ i).symm] using h
  refine ⟨S'_l, hs_l, hstep_abs.trans (hp.trans_zero_right (StateRelMEnv.of_wf_left_eq (hp.preserves_wf hS_mid) ρ'_r
    (HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_set hno_Sr (symVar_ne_tmpVar _) _) (symVar_ne_tmpVar _) _)
    (fun σ' hnot => ?_) (fun A _ => by simp [S_mid, ρ'_r, (symVar_ne_backVar _ A.absId).symm])
    (fun id _ => by simp [S_mid, ρ'_r, identToHLLC_ne_symVar id]))).to_stateRelEnv⟩
  have hn0' : σ' ≠ σ₀' := fun e => hnot (e ▸ hfr0')
  have hn1' : σ' ≠ σ₁' := fun e => hnot (e ▸ hfr1')
  by_cases h1 : σ' = σ₁
  · subst h1; simp [S_mid, ρ'_r]
  · by_cases h0 : σ' = σ₀ <;> simp [S_mid, ρ'_r, h0, mt symVar_inj.mp h1, mt symVar_inj.mp hn0', mt symVar_inj.mp hn1']

theorem Hole.uniqueAbsIn_of_update_inv {Ω Ω' : State} {h h' : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') (huniq : h'.UniqueAbsIn Ω') :
    h'.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn at huniq ⊢
  cases habs : h'.absId? with
  | none => trivial
  | some a =>
    rw [habs] at huniq
    exact State.uniqueAbsAt_of_update_inv hupd huniq

theorem endMutBorrow_comm_toSymbolic_aux
    {Ω_l Ω_r Ω₁_r Ω'_r : State} {h_sym h_loan h_borrow : Hole}
    {v_sym v_r : Val} {σ : SymId} {τ_sym τ : Ty} {ℓ : Loan}
    (hlook_sym : Ω_l.lookup h_sym = some v_sym)
    (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : Ω_l.FreshSym σ)
    (hupd_sym : Ω_l.update h_sym (.sym σ τ_sym) = some Ω_r)
    (hsize_sym : v_sym.sizeof = τ_sym.sizeof)
    (hty_sym : v_sym.ty = τ_sym)
    (huniq_sym : h_sym.UniqueAbsIn Ω_l)
    (hloan : Ω_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω_r.lookup h_borrow = some (.borrowMut ℓ v_r))
    (_hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (_hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : Ω_r.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v_r = some Ω'_r)
    (hsize : v_r.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn Ω_r)
    (hty : EqUpToRegions (stateValTy Ω_r v_r) τ) :
    ∃ Ω₁_l Ω'_l h'_sym v_l,
      Ω_l.lookup h_loan = some (.loanMut ℓ τ) ∧
      Ω_l.lookup h_borrow = some (.borrowMut ℓ v_l) ∧
      v_l.canEndMutBor = Bool.true ∧
      Ω_l.update h_borrow (.bot (.refMut 0 v_l.ty)) = some Ω₁_l ∧
      Ω₁_l.update h_loan v_l = some Ω'_l ∧
      v_l.sizeof = τ.sizeof ∧
      (h_loan.insideAbs = Bool.true → v_l.hasPlainTy τ = Bool.true) ∧
      h_loan.UniqueAbsIn Ω_l ∧
      EqUpToRegions (stateValTy Ω_l v_l) τ ∧
      v_l.containsSym σ = Bool.false ∧
      (v_r = v_l ∨ ∃ vh', v_l.lookup vh' = some v_sym ∧ v_l.update vh' (.sym σ τ_sym) = some v_r) ∧
      Ω'_l.lookup h'_sym = some v_sym ∧ Ω'_l.FreshSym σ ∧
      Ω'_l.update h'_sym (.sym σ τ_sym) = some Ω'_r ∧ h'_sym.UniqueAbsIn Ω'_l := by
  have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd_sym huniq_loan
  have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ τ_sym) := State.lookup_of_update hupd_sym
  have hdisj_loan : h_sym.Disjoint h_loan := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ_sym) hloan with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rw [State.lookup_append hloan vh] at hlook_sym_r
      obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook_sym_r
      cases heq
    · exact hdisj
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
  have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
    rwa [State.lookup_of_update_disjoint hdisj_loan hupd_sym] at hloan
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ_sym) hbor with
    ⟨vh, rfl⟩ | hdisj_bor
  · -- `h_sym` is inside `h_borrow` (`h_sym = h_borrow.append vh`).
    cases hbor_l_opt : Ω_l.lookup h_borrow with
    | none =>
      rw [State.lookup_append_none hbor_l_opt] at hlook_sym
      contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some v_sym := by
        rwa [State.lookup_append hbor_l_opt] at hlook_sym
      obtain ⟨w_r, hw_upd, hupd_bor_r⟩ := State.update_append_inv hbor_l_opt vh hupd_sym
      have hw_r_eq : w_r = .borrowMut ℓ v_r := by
        have hbr := State.lookup_of_update hupd_bor_r
        rw [hbor] at hbr
        exact (Option.some.inj hbr).symm
      subst hw_r_eq
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.borrowMut_of_update_eq_borrowMut hw_look hw_upd
      have hvalid_l : v_l.canEndMutBor = Bool.true :=
        Val.canEndMutBor_of_lookup_update hv_look
          (Val.canEndMutBor_of_isPlainVal hplain_sym) hv_upd hvalid
      have hsize_l : v_l.sizeof = τ.sizeof := by
        have heq := Val.update_sizeof_eq hv_look hv_upd (by simpa [Val.sizeof] using hsize_sym.symm)
        omega
      have hty_eq : v_r.ty = v_l.ty :=
        Val.update_ty_eq hv_look hv_upd (by simpa [Val.ty] using hty_sym.symm)
      have hty_l : EqUpToRegions (stateValTy Ω_l v_l) τ := by
        simpa [← hty_eq] using hty
      have hplain_abs_l : h_loan.insideAbs = Bool.true → v_l.hasPlainTy τ = Bool.true := by
        intro hin
        have hpr := hplain_abs hin
        have hvl_plain : v_l.isPlainVal = Bool.true :=
          Val.isPlainVal_of_lookup_update hv_look hplain_sym hv_upd (Val.isPlainVal_of_hasPlainTy hpr)
        exact Val.hasPlainTy_iff.mpr ⟨hvl_plain, hty_eq.symm.trans (Val.ty_eq_of_hasPlainTy hpr)⟩
      obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l_opt (.bot (.refMut 0 v_l.ty))
      have h1_eq : Ω₁_l = Ω₁_r := by
        have h := (State.update_idem hupd_bor_r (.bot (.refMut 0 v_r.ty))).symm.trans hupd₁
        rw [hty_eq, hupd₁_l] at h
        exact Option.some.inj h
      subst h1_eq
      have hloan_1 : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
      obtain ⟨Ω'_l, hupd₂_l, hlook'_loan⟩ := State.update_lookup_self hloan_1 v_l
      have hlook'_vh : Ω'_l.lookup (h_loan.append vh') = some v_sym := by
        rw [State.lookup_append hlook'_loan]; exact hv_look
      have hupd'_vh : Ω'_l.update (h_loan.append vh') (.sym σ τ_sym) = some Ω'_r := by
        rw [State.update_append hlook'_loan vh' hv_upd]
        exact (State.update_idem hupd₂_l v_r).trans hupd₂
      have hlook_vl : Ω_l.lookup (.step h_borrow .borrowMut) = some v_l := by
        simp [State.lookup, hbor_l_opt]
      have hnosym_vl : v_l.containsSym σ = Bool.false :=
        hfresh_sym.containsSym_false_of_lookup hlook_vl
      have hfresh_1 : Ω₁_l.FreshSym σ :=
        State.FreshSym.of_update hfresh_sym hupd₁_l rfl
      have hfresh'_l : Ω'_l.FreshSym σ :=
        State.FreshSym.of_update hfresh_1 hupd₂_l hnosym_vl
      have huniq'_vh : (h_loan.append vh').UniqueAbsIn Ω'_l :=
        (Hole.uniqueAbsIn_append_iff h_loan vh' Ω'_l).mpr
          ((huniq_loan_l.of_update hupd₁_l).of_update hupd₂_l)
      exact ⟨Ω₁_l, Ω'_l, h_loan.append vh', v_l,
        hloan_l, rfl, hvalid_l, hupd₁_l, hupd₂_l, hsize_l, hplain_abs_l, huniq_loan_l, hty_l,
        hnosym_vl, .inr ⟨vh', hv_look, hv_upd⟩,
        hlook'_vh, hfresh'_l, hupd'_vh, huniq'_vh⟩
  · -- `h_sym` is disjoint from BOTH `h_loan` and `h_borrow`.
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rwa [State.lookup_of_update_disjoint hdisj_bor hupd_sym] at hbor
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ :=
      State.update_comm_of_disjoint hdisj_bor hupd_sym hupd₁_l
    rw [hupd₁] at hc₁; injection hc₁ with hEq1; subst hEq1
    obtain ⟨Ω'_mid, hd₁, hd₂⟩ :=
      State.update_comm_of_disjoint hdisj_loan hc₂ hupd₂_l
    rw [hupd₂] at hd₁; injection hd₁ with hEq2; subst hEq2
    have hlook'_sym : Ω'_l.lookup h_sym = some v_sym := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook_sym]
    have hlook_vr : Ω_l.lookup (.step h_borrow .borrowMut) = some v_r := by
      simp [State.lookup, hbor_l]
    have hnosym_vr : v_r.containsSym σ = Bool.false :=
      hfresh_sym.containsSym_false_of_lookup hlook_vr
    have hfresh_1l : Ω₁_l.FreshSym σ :=
      State.FreshSym.of_update hfresh_sym hupd₁_l rfl
    have hfresh'_l : Ω'_l.FreshSym σ :=
      State.FreshSym.of_update hfresh_1l hupd₂_l hnosym_vr
    exact ⟨Ω₁_l, Ω'_l, h_sym, v_r,
      hloan_l, hbor_l, hvalid, hupd₁_l, hupd₂_l, hsize, hplain_abs, huniq_loan_l, hty,
      hnosym_vr, .inl rfl,
      hlook'_sym, hfresh'_l, hd₂, (huniq_sym.of_update hupd₁_l).of_update hupd₂_l⟩

theorem EvalVal.of_plain_update_sym {Ω₁ Ω₂ : State} {ρ : HLLCEnv} {v v' v_sym : Val}
    {vh : ValHole} {σ : SymId} {τ_sym : Ty} {hv hv_sym : HLLC.Val}
    (hplain : v.isPlainVal = Bool.true) (hnosym : v.containsSym σ = Bool.false)
    (hlook : v.lookup vh = some v_sym) (hupd : v.update vh (.sym σ τ_sym) = some v')
    (hev_v : EvalVal Ω₁ ρ v (some hv)) (hev_sym : EvalVal Ω₁ ρ v_sym (some hv_sym)) :
    EvalVal Ω₂ (ρ.set (symVar σ) hv_sym) v' (some hv) := by
  induction v generalizing vh v' hv with
  | lit _ | sym _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; subst hlook hupd
      obtain rfl := Option.some.inj (hev_v.det hev_sym)
      simpa using EvalVal.sym (Ω := Ω₂) (ρ := ρ.set (symVar σ) hv) σ τ_sym
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
  | left a τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; subst hlook hupd
      obtain rfl := Option.some.inj (hev_v.det hev_sym)
      simpa using EvalVal.sym (Ω := Ω₂) (ρ := ρ.set (symVar σ) hv) σ τ_sym
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ <;> simp [Val.lookup] at hlook hupd
      rcases hupd with ⟨a', ha', rfl⟩
      generalize e : (some hv : Option HLLC.Val) = out at hev_v
      cases hev_v with | @left _ _ hv₀? ga =>
        cases hv₀? <;> simp at e; subst e; exact .left τ (ih hplain hnosym hlook ha' ga)
  | right a τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; subst hlook hupd
      obtain rfl := Option.some.inj (hev_v.det hev_sym)
      simpa using EvalVal.sym (Ω := Ω₂) (ρ := ρ.set (symVar σ) hv) σ τ_sym
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ <;> simp [Val.lookup] at hlook hupd
      rcases hupd with ⟨a', ha', rfl⟩
      generalize e : (some hv : Option HLLC.Val) = out at hev_v
      cases hev_v with | @right _ _ hv₀? ga =>
        cases hv₀? <;> simp at e; subst e; exact .right τ (ih hplain hnosym hlook ha' ga)
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hnosym
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; subst hlook hupd
      obtain rfl := Option.some.inj (hev_v.det hev_sym)
      simpa using EvalVal.sym (Ω := Ω₂) (ρ := ρ.set (symVar σ) hv) σ τ_sym
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      generalize e : (some hv : Option HLLC.Val) = out at hev_v
      cases hev_v with | @pair _ _ ha? hb? ga gb =>
        cases ha? <;> cases hb? <;> simp [pairHLLCOpt] at e; subst e
        cases δ <;> simp [Val.lookup] at hlook hupd
        · rcases hupd with ⟨a', ha', rfl⟩
          refine .pair (iha hplain.1 hnosym.1 hlook ha' ga) (gb.of_isPlainVal hplain.2 fun σ₀ hc => ?_)
          have hne : σ₀ ≠ σ := fun eq => by rw [eq, hnosym.2] at hc; cases hc
          simp [mt symVar_inj.mp hne]
        · rcases hupd with ⟨b', hb', rfl⟩
          refine .pair (ga.of_isPlainVal hplain.1 fun σ₀ hc => ?_) (ihb hplain.2 hnosym.2 hlook hb' gb)
          have hne : σ₀ ≠ σ := fun eq => by rw [eq, hnosym.1] at hc; cases hc
          simp [mt symVar_inj.mp hne]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases hplain

theorem Val.activeLoansMut_of_isPlainVal {v : Val} (hp : v.isPlainVal = Bool.true) :
    v.activeLoansMut = [] ∧ v.activeLoansMutTyped = [] := by
  induction v with
  | lit _ | sym _ _ => exact ⟨rfl, rfl⟩
  | left _ _ ih | right _ _ ih => exact ih hp
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    simp [Val.activeLoansMut, Val.activeLoansMutTyped, (iha hp.1).1, (iha hp.1).2, (ihb hp.2).1, (ihb hp.2).2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => cases hp

private theorem list_flatMap_set_eq {α β : Type} (f : α → List β) :
    ∀ (L : List α) (idx : Nat) {u w : α}, L[idx]? = some u → f w = f u →
      (L.set idx w).flatMap f = L.flatMap f
  | [], _, _, _, hget, _ => by cases hget
  | _ :: _, 0, _, _, hget, hf => by cases hget; simp [hf]
  | _ :: xs, n + 1, _, _, hget, hf => by simp [list_flatMap_set_eq f xs n hget hf]

theorem State.findAbs?_loansMut_of_update {Ω₁ Ω₂ : State} {h : Hole} {u w : Val}
    (hlook : Ω₁.lookup h = some u) (hupd : Ω₁.update h w = some Ω₂)
    (hlm : w.activeLoansMut = u.activeLoansMut)
    (hlmt : w.activeLoansMutTyped = u.activeLoansMutTyped) (absId : AbsId) :
    (Ω₂.findAbs? absId).isSome = (Ω₁.findAbs? absId).isSome ∧
    ∀ A₁ A₂, Ω₁.findAbs? absId = some A₁ → Ω₂.findAbs? absId = some A₂ →
      A₂.numLoansMut = A₁.numLoansMut ∧ A₂.loansMutTyped = A₁.loansMutTyped := by
  induction h generalizing u w Ω₂ with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd; subst hupd
    refine ⟨by simp [State.findAbs?_set], fun A₁ A₂ h₁ h₂ => ?_⟩
    rw [State.findAbs?_set, h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩
  | abs a idx =>
    simp only [State.lookup, State.update] at hlook hupd
    cases hfind : Ω₁.findAbs? a with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd; subst hupd
      by_cases heq : absId = a
      · subst heq
        rw [State.findAbs?_updateAbsVals_self hfind, hfind]
        refine ⟨rfl, fun A₁ A₂ h₁ h₂ => ?_⟩
        cases h₁; cases h₂
        exact ⟨congrArg List.length (list_flatMap_set_eq Val.activeLoansMut A.vals idx hlook hlm),
          list_flatMap_set_eq Val.activeLoansMutTyped A.vals idx hlook hlmt⟩
      · rw [State.findAbs?_updateAbsVals_ne Ω₁ heq]
        exact ⟨rfl, fun _ _ h₁ h₂ => by rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd <;>
      split at hlook <;> try contradiction
    all_goals {
      rename_i hm; rw [hm] at hupd; cases hlook
      exact ih hm hupd (by simp [Val.activeLoansMut, hlm]) (by simp [Val.activeLoansMutTyped, hlmt])
    }

theorem mkReorgEndMutClosureBody_congr (absId : AbsId) {A₁ A₂ A'₁ A'₂ : RegionAbs}
    (ℓ : Loan) (τ : Ty) (e_v : HLLC.Expr)
    (hm' : A'₂.numLoansMut = A'₁.numLoansMut)
    (hl' : A'₂.loansMutTyped = A'₁.loansMutTyped)
    (hl : A₂.loansMutTyped = A₁.loansMutTyped) :
    mkReorgEndMutClosureBody absId A₂ A'₂ ℓ τ e_v =
    mkReorgEndMutClosureBody absId A₁ A'₁ ℓ τ e_v := by
  simp only [mkReorgEndMutClosureBody, hm', hl', hl]

theorem ReorgEnv.endMutBorrow_comm_toSymbolic_m
    {S_l : EnvState} {Ω_r Ω₁_r Ω'_r : State} {h_sym h_loan h_borrow : Hole}
    {v_sym v_r : Val} {σ : SymId} {τ_sym τ : Ty} {hv_sym : HLLC.Val} {ℓ : Loan} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hlook_sym : S_l.lookup h_sym = some v_sym) (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : S_l.FreshSym σ) (hupd_sym : S_l.Ω.update h_sym (.sym σ τ_sym) = some Ω_r)
    (heval_sym : EvalVal S_l.Ω S_l.ρ v_sym (some hv_sym))
    (hsize_sym : v_sym.sizeof = τ_sym.sizeof) (hty_sym : v_sym.ty = τ_sym)
    (huniq_sym : h_sym.UniqueAbsIn S_l.Ω)
    (hloan : Ω_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω_r.lookup h_borrow = some (.borrowMut ℓ v_r))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : Ω_r.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v_r = some Ω'_r)
    (happly_r : ApplyReorgEndMutEnv Ω_r Ω'_r h_loan h_borrow ℓ τ v_r (S_l.ρ.set (symVar σ) hv_sym) ρ'_r)
    (hsize : v_r.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn Ω_r)
    (hty : EqUpToRegions (stateValTy Ω_r v_r) τ) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv_sym)).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv_sym)
  have hS_r : S_r.WF := (StateRelEnv.toSymbolic hlook_sym hplain_sym hfresh_sym hupd_sym
    heval_sym hsize_sym hty_sym huniq_sym).preserves_wf hS_l
  have hS'_r : (S_r.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
    (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize hplain_abs huniq_loan hty)
  obtain ⟨Ω₁_l, Ω'_l, h'_sym, v_l, hloan_l, hbor_l, hvalid_l, hupd₁_l, hupd₂_l, hsize_l,
    hplain_abs_l, huniq_loan_l, hty_l, hnosym_vl, hvr_rel, hlook'_sym, hfresh'_l, hupd'_sym, huniq'_sym⟩ :=
    endMutBorrow_comm_toSymbolic_aux hlook_sym hplain_sym hfresh_sym hupd_sym hsize_sym hty_sym huniq_sym
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan hty
  obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan τ hbor_l
  have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .inr ⟨Ω₁_l, Ω'_l, h_loan, h_borrow, ℓ, τ, v_l, ρ'_l, hloan_l, hbor_l, hnotInBor, hnotInAbs,
      hvalid_l, hupd₁_l, hupd₂_l, happly_l, hsize_l, hplain_abs_l, huniq_loan_l, hty_l, rfl⟩
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
  have hstep : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l) ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_r (ρ'_l.set (symVar σ) hv_sym)) :=
    .toSymbolic hlook'_sym hplain_sym hfresh'_l hupd'_sym
      (heval_sym.of_isPlainVal hplain_sym fun σ₀ _ => happly_l.lookup?_symVar σ₀) hsize_sym hty_sym huniq'_sym
  obtain ⟨hlm_s, hlmt_s⟩ := Val.activeLoansMut_of_isPlainVal hplain_sym
  have hback_eq : ∀ b, ρ'_l.lookup? (backVar b) = ρ'_r.lookup? (backVar b) := by
    intro b
    cases happly_l with
    | envRoot hnot_l _ =>
      cases happly_r with
      | envRoot _ _ => simp [applyHoleUpdateEnv_lookup?_backVar, (symVar_ne_backVar σ b).symm]
      | absSome hr_r _ _ _ _ | absNone hr_r _ => exact False.elim (hnot_l _ _ hr_r)
    | @absNone absId _ hr_l hn_l =>
      cases happly_r with
      | absNone _ _ => simp [(symVar_ne_backVar σ b).symm]
      | absSome hr_r hA_r hA'_r _ _ =>
        rw [hr_l] at hr_r; cases hr_r
        have hs0 := (State.findAbs?_loansMut_of_update hlook_sym hupd_sym hlm_s.symm hlmt_s.symm absId).1
        have hs1 := (State.findAbs?_loansMut_of_update hlook'_sym hupd'_sym hlm_s.symm hlmt_s.symm absId).1
        rcases hn_l with h | h
        · simp [h, hA_r] at hs0
        · simp [h, hA'_r] at hs1
      | envRoot hnot_r _ => exact False.elim (hnot_r _ _ hr_l)
    | @absSome absId _ A_l A'_l _ _ hr_l hA_l hA'_l hev_l _ =>
      cases happly_r with
      | envRoot hnot_r _ => exact False.elim (hnot_r _ _ hr_l)
      | absNone hr_r hn_r =>
        rw [hr_l] at hr_r; cases hr_r
        have hs0 := (State.findAbs?_loansMut_of_update hlook_sym hupd_sym hlm_s.symm hlmt_s.symm absId).1
        have hs1 := (State.findAbs?_loansMut_of_update hlook'_sym hupd'_sym hlm_s.symm hlmt_s.symm absId).1
        rcases hn_r with h | h
        · simp [h, hA_l] at hs0
        · simp [h, hA'_l] at hs1
      | @absSome _ _ A_r A'_r _ _ hr_r hA_r hA'_r hev_r _ =>
        rw [hr_l] at hr_r; cases hr_r
        have ⟨_, hA_lmt⟩ := (State.findAbs?_loansMut_of_update hlook_sym hupd_sym hlm_s.symm hlmt_s.symm absId).2 _ _ hA_l hA_r
        have ⟨hA'_m, hA'_lmt⟩ := (State.findAbs?_loansMut_of_update hlook'_sym hupd'_sym hlm_s.symm hlmt_s.symm absId).2 _ _ hA'_l hA'_r
        have hplain_vl := (Val.hasPlainTy_iff.mp (hplain_abs_l (Hole.insideAbs_eq_true_of_root_abs hr_l))).1
        obtain ⟨hv_v, rfl, hevp_l⟩ := hS_l.evalHoleOrVal_borrowMut_not_insideAbs hnotInAbs hbor_l hev_l
        have hev_vl := EvalVal.of_evalValWithPrev_isPlainVal hplain_vl hevp_l
        have hev_vr : EvalVal Ω_r (S_l.ρ.set (symVar σ) hv_sym) v_r (some hv_v) := by
          rcases hvr_rel with rfl | ⟨vh', hv_look, hv_upd⟩
          · refine hev_vl.of_isPlainVal hplain_vl fun σ₀ hc => ?_
            have hne : σ₀ ≠ σ := fun e => by rw [e, hnosym_vl] at hc; cases hc
            simp [mt symVar_inj.mp hne]
          · exact EvalVal.of_plain_update_sym hplain_vl hnosym_vl hv_look hv_upd hev_vl heval_sym
        cases EvalHoleOrVal.of_evalVal_some hev_vr hev_r
        by_cases hb : b = absId
        · subst hb
          simp only [HLLCEnv.lookup?_set, ↓reduceIte, Option.some.injEq, HLLC.Val.lam.injEq, true_and,
            mkReorgEndMutClosureBody_congr b ℓ τ (.val hv_v) hA'_m hA'_lmt hA_lmt]
          exact mkReorgEndMutClosureBody_substMany_eq b A_l A'_l ℓ τ hv_v hS_l.no_tmp hS_r.no_tmp
            (by simp [(symVar_ne_backVar σ b).symm])
        · simp [HLLCEnv.lookup?_set, mt backVar_inj.mp hb, (symVar_ne_backVar σ b).symm]
  refine ⟨_, hs_l, hstep.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_r
    (fun σ₀ _ => by
      dsimp [EnvState.stepTo]; rw [happly_r.lookup?_symVar]
      by_cases hEq : symVar σ₀ = symVar σ <;> simp [hEq, happly_l.lookup?_symVar])
    (fun B _ f₀ f₁ hf₀ hf₁ => by
      dsimp [EnvState.stepTo] at hf₀ hf₁
      rw [HLLCEnv.lookup?_set_ne (symVar_ne_backVar σ B.absId).symm, hback_eq B.absId, hf₁] at hf₀
      injection hf₀ with e; subst e; exact .refl _))⟩

theorem ReorgEnv.endSharedLoan_not_insideAbs_comm_abs_only_m {m : Nat}
    {S_l S_r : EnvState} {Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : S_r.lookup h = some (.loanShr ℓ v))
    (hnoBor_l : ¬ S_l.Ω.containsBorrowShrRes ℓ)
    (hupd : S_r.Ω.update h v = some Ω'_r)
    (henv : S_r.Ω.env = S_l.Ω.env)
    (hstep : ∀ x : State, StateRelMEnv m
      (S_l.stepTo { x with abs := S_l.Ω.abs } S_l.ρ)
      (S_r.stepTo { x with abs := S_r.Ω.abs } S_r.ρ)) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs S_l.Ω Ω'_l ∧
      StateRelMEnv m (S_l.stepTo Ω'_l S_l.ρ) (S_r.stepTo Ω'_r S_r.ρ) := by
  have hlook_l : S_l.Ω.lookup h = some (.loanShr ℓ v) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotAbs]; exact hlook
  obtain ⟨hupd_l, habs_eq⟩ := State.update_of_env_eq_not_insideAbs henv hnotAbs hupd
  have hrel_step := hstep Ω'_r
  rw [State.with_abs_eq_self habs_eq.symm] at hrel_step
  exact ⟨{ Ω'_r with abs := S_l.Ω.abs },
    Or.inr ⟨h, ℓ, v, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
    hrel_step⟩

theorem ReorgEnv.activateReserved_comm_abs_only
    {S_l S_r : EnvState} {Ω₁_r Ω₂_r Ω₃_r Ω'_r : State}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hloan : S_r.lookup h_loan = some (.loanShr ℓ v))
    (hbor : S_r.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : S_r.Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁_r)
    (hclear₂ : Ω₁_r.update h_loan v = some Ω₂_r)
    (hnoLoan_l : ({ Ω₂_r with abs := S_l.Ω.abs } : State).FreshLoan ℓ)
    (hupd₁ : S_r.Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃_r)
    (hupd₂ : Ω₃_r.update h_loan (.loanMut ℓ τ) = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hty : EqUpToRegions (stateValTy S_r.Ω v) τ)
    (henv : S_r.Ω.env = S_l.Ω.env)
    (hstep : ∀ ρ'_l ρ'_r : HLLCEnv,
      (S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } ρ'_l).WF →
      (S_r.stepTo { Ω'_r with abs := S_r.Ω.abs } ρ'_r).WF →
      (∀ σ, ρ'_l.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ)) →
      (∀ a, ρ'_l.lookup? (backVar a) = S_l.ρ.lookup? (backVar a)) →
      (∀ σ, ρ'_r.lookup? (symVar σ) = S_r.ρ.lookup? (symVar σ)) →
      (∀ a, ρ'_r.lookup? (backVar a) = S_r.ρ.lookup? (backVar a)) →
      StateRelEnv (S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } ρ'_l)
                  (S_r.stepTo { Ω'_r with abs := S_r.Ω.abs } ρ'_r)) :
    ∃ Ω'_l, IsActivateReservedStep S_l.Ω Ω'_l ∧
      ∀ ρ'_l ρ'_r,
        (S_l.stepTo Ω'_l ρ'_l).WF → (S_r.stepTo Ω'_r ρ'_r).WF →
        (∀ σ, ρ'_l.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ)) →
        (∀ a, ρ'_l.lookup? (backVar a) = S_l.ρ.lookup? (backVar a)) →
        (∀ σ, ρ'_r.lookup? (symVar σ) = S_r.ρ.lookup? (symVar σ)) →
        (∀ a, ρ'_r.lookup? (backVar a) = S_r.ρ.lookup? (backVar a)) →
        StateRelEnv (S_l.stepTo Ω'_l ρ'_l) (S_r.stepTo Ω'_r ρ'_r) := by
  have hloan_l : S_l.Ω.lookup h_loan = some (.loanShr ℓ v) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hloanNotAbs]; exact hloan
  have hbor_l : S_l.Ω.lookup h_borrow = some (.borrowRes ℓ τ_b) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hborNotAbs]; exact hbor
  obtain ⟨hclear₁_l, _⟩ := State.update_of_env_eq_not_insideAbs henv hborNotAbs hclear₁
  obtain ⟨hclear₂_l, _⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := S_l.Ω.abs })
      rfl hloanNotAbs hclear₂
  obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hborNotAbs hupd₁
  obtain ⟨hupd₂_l, habs₂⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₃_r) (Ω₂ := { Ω₃_r with abs := S_l.Ω.abs })
      rfl hloanNotAbs hupd₂
  have hΩ_eq : ({ Ω'_r with abs := S_r.Ω.abs } : State) = Ω'_r :=
    State.with_abs_eq_self (habs₂.trans habs₁).symm
  refine ⟨{ Ω'_r with abs := S_l.Ω.abs },
    ⟨{ Ω₁_r with abs := S_l.Ω.abs }, { Ω₂_r with abs := S_l.Ω.abs }, { Ω₃_r with abs := S_l.Ω.abs },
      h_loan, h_borrow, ℓ, τ, τ_b, v,
      hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize, hty⟩,
    fun ρ'_l ρ'_r hwf_l hwf_r hs_l hb_l hs_r hb_r => ?_⟩
  have hrel_step := hstep ρ'_l ρ'_r hwf_l (hΩ_eq.symm ▸ hwf_r) hs_l hb_l hs_r hb_r
  rwa [hΩ_eq] at hrel_step

/-! ### 6. `State.substLoan` Lookup, Update, and Freshness Pullback Lemmas -/

theorem State.lookup_substLoan (Ω : State) (h : Hole) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).lookup h = (Ω.lookup h).map (Val.substLoan ℓ_new ℓ_old) := by
  induction h with
  | id i => exact State.substLoan_apply Ω ℓ_new ℓ_old i
  | abs absId idx =>
    simp only [State.lookup, State.findAbs?_substLoan]
    cases Ω.findAbs? absId with
    | none => rfl
    | some A => simp [RegionAbs.substLoan]
  | step h δ ih =>
    cases δ <;> simp only [State.lookup, ih]
    all_goals {
      cases Ω.lookup h with
      | none => rfl
      | some v => cases v <;> rfl
    }

theorem State.update_substLoan (Ω : State) (h : Hole) (w : Val) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).update h (w.substLoan ℓ_new ℓ_old) =
      (Ω.update h w).map (fun Ω' => Ω'.substLoan ℓ_new ℓ_old) := by
  induction h generalizing w with
  | id i =>
    simp [State.update, State.substLoan_set]
  | abs absId idx =>
    simp only [State.update, State.findAbs?_substLoan]
    cases hA : Ω.findAbs? absId with
    | none => rfl
    | some A =>
      simp only [Option.map_some, RegionAbs.substLoan, List.length_map]
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ite_true, Option.map_some, Option.some.injEq]
        apply State.ext
        · intro id; simp
        · simp only [State.updateAbsVals, State.substLoan, List.map_map]
          apply List.map_congr_left
          intro B _
          by_cases hB : B.absId = absId
          · simp [hB, RegionAbs.substLoan, List.map_set]
          · simp [hB, RegionAbs.substLoan]
      · simp [hlt]
  | step h δ ih =>
    cases δ <;> simp only [State.update, State.lookup_substLoan]
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i v₀ v₁
        rw [← ih (.pair w v₁)]; rfl
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i v₀ v₁
        rw [← ih (.pair v₀ w)]; rfl
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i v₀ τ₁
        rw [← ih (.left w τ₁)]; rfl
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i v₀ τ₀
        rw [← ih (.right w τ₀)]; rfl
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i ℓ v₀
        rw [← ih (.borrowMut ℓ w)]; rfl
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i ℓ v₀
        rw [← ih (.loanShr ℓ w)]; rfl

theorem Val.substLoan_eq_self_of_containsLoan_false {v : Val} {ℓ_new ℓ_old : Loan}
    (h : v.containsLoan ℓ_old = Bool.false) : v.substLoan ℓ_new ℓ_old = v := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | loanMut ℓ τ | borrowShr ℓ | borrowRes ℓ =>
    simp only [Val.containsLoan] at h
    have hne : (ℓ == ℓ_old) = Bool.false := by
      cases he : ℓ == ℓ_old with
      | false => rfl
      | true => rw [eq_of_beq he] at h; simp at h
    simp [Val.substLoan, hne]
  | borrowMut ℓ v ih | loanShr ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    have hne : (ℓ == ℓ_old) = Bool.false := by
      cases he : ℓ == ℓ_old with
      | false => rfl
      | true => rw [eq_of_beq he] at h; simp at h
    simp [Val.substLoan, hne, ih h.2]
  | left v _ ih | right v _ ih =>
    simp only [Val.containsLoan] at h
    simp [Val.substLoan, ih h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    simp [Val.substLoan, ih₀ h.1, ih₁ h.2]

theorem State.substLoan_eq_self_of_freshLoan {Ω : State} {ℓ_new ℓ_old : Loan}
    (hfresh : Ω.FreshLoan ℓ_old) : Ω.substLoan ℓ_new ℓ_old = Ω := by
  apply State.ext
  · intro id
    rw [State.substLoan_apply]
    cases hg : Ω id with
    | none => rfl
    | some v =>
      have hf : v.containsLoan ℓ_old = Bool.false :=
        Bool.eq_false_iff.mpr (fun hc => hfresh (Or.inl ⟨id, v, hg, hc⟩))
      simp [Val.substLoan_eq_self_of_containsLoan_false hf]
  · simp only [State.substLoan]
    apply list_map_eq_self
    intro A hA
    rcases A with ⟨absId, regions, vals⟩
    simp only [RegionAbs.substLoan, RegionAbs.mk.injEq, true_and]
    apply list_map_eq_self
    intro v hv
    have hf : v.containsLoan ℓ_old = Bool.false :=
      Bool.eq_false_iff.mpr (fun hc => hfresh (Or.inr ⟨⟨absId, regions, vals⟩, hA,
        by simp only [RegionAbs.containsLoan, List.any_eq_true]; exact ⟨v, hv, hc⟩⟩))
    exact Val.substLoan_eq_self_of_containsLoan_false hf

theorem Val.canEndMutBor_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).canEndMutBor = v.canEndMutBor := by
  induction v <;> simp_all [Val.substLoan, Val.canEndMutBor]

theorem Hole.uniqueAbsIn_substLoan {h : Hole} {Ω : State} (ℓ_new ℓ_old : Loan) :
    h.UniqueAbsIn (Ω.substLoan ℓ_new ℓ_old) ↔ h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  cases h.absId? with
  | none => simp
  | some a =>
    simp only [State.UniqueAbsAt, State.substLoan, List.countP_map]
    rfl

/-! ### 7. Universal `moveValue` and `freshMutLoan` Step Pullback Toolkit -/

def Hole.replaceIdRoot : Hole → Ident → Hole → Hole
  | .id i, target, replacement => if i = target then replacement else .id i
  | .abs a idx, _, _ => .abs a idx
  | .step h δ, target, replacement => .step (h.replaceIdRoot target replacement) δ

theorem Hole.replaceIdRoot_eq_self {target : Ident} {rep h : Hole}
    (hne : h.root ≠ .id target) : h.replaceIdRoot target rep = h := by
  induction h with
  | id i =>
    have hi : i ≠ target := fun e => hne (by simp [Hole.root, e])
    simp [Hole.replaceIdRoot, hi]
  | abs _ _ => rfl
  | step h δ ih => simp [Hole.replaceIdRoot, ih hne]

theorem Hole.replaceIdRoot_id_append (target : Ident) (rep : Hole) (vh : ValHole) :
    ((Hole.id target).append vh).replaceIdRoot target rep = rep.append vh := by
  induction vh with
  | here => simp [Hole.replaceIdRoot]
  | step vh δ ih => simp [Hole.append, Hole.replaceIdRoot, ih]

theorem Hole.insideAbs_replaceIdRoot {target : Ident} {rep h : Hole}
    (hrep : rep.insideAbs = Bool.false) :
    (h.replaceIdRoot target rep).insideAbs = h.insideAbs := by
  induction h with
  | id i =>
    simp only [Hole.replaceIdRoot]
    split <;> simp [hrep, Hole.insideAbs]
  | abs _ _ => rfl
  | step h _ ih => exact ih

theorem Hole.insideBorrowedValue_replaceIdRoot {target : Ident} {rep h : Hole}
    (hrep : rep.insideBorrowedValue = Bool.false) :
    (h.replaceIdRoot target rep).insideBorrowedValue = h.insideBorrowedValue := by
  induction h with
  | id i =>
    simp only [Hole.replaceIdRoot]
    split <;> simp [hrep, Hole.insideBorrowedValue]
  | abs _ _ => rfl
  | step h δ ih => simp [Hole.replaceIdRoot, Hole.insideBorrowedValue, ih]

theorem Hole.insideSharedValue_of_insideBorrowedValue_false {h : Hole}
    (hb : h.insideBorrowedValue = Bool.false) : h.insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hb
    simp only [Hole.insideSharedValue, ih hb.2, Bool.or_false]
    cases δ <;> simp_all [ValStep.isBorrowed, ValStep.isShared]

theorem Hole.insideSharedValue_replaceIdRoot {target : Ident} {rep h : Hole}
    (hrep : rep.insideSharedValue = Bool.false) :
    (h.replaceIdRoot target rep).insideSharedValue = h.insideSharedValue := by
  induction h with
  | id i =>
    simp only [Hole.replaceIdRoot]
    split <;> simp [hrep, Hole.insideSharedValue]
  | abs _ _ => rfl
  | step h δ ih => simp [Hole.replaceIdRoot, Hole.insideSharedValue, ih]

theorem Val.hasOuterLoan_of_update {v u w v' : Val} {vh : ValHole}
    (hv : v.hasOuterLoan = Bool.false)
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh w = some v')
    (hw : w.hasOuterLoan = Bool.false ∨ u.hasOuterLoan = Bool.true) :
    v'.hasOuterLoan = Bool.false := by
  induction v generalizing vh v' with
  | loanMut _ _ | loanShr _ _ => cases hv
  | lit _ | bot _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook
      simp only [Val.update, Option.some.injEq] at hupd
      subst hlook hupd
      exact hw.elim id (fun hu => by rw [hv] at hu; cases hu)
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
  | borrowMut ℓ v₀ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook
      simp only [Val.update, Option.some.injEq] at hupd
      subst hlook hupd
      exact hw.elim id (fun hu => by cases hu)
    · rw [Val.update_prepend] at hupd
      cases δ <;> simp at hupd
      rcases hupd with ⟨_, _, rfl⟩
      rfl
  | left v₀ τ₁ ih | right v₀ τ₁ ih =>
    simp only [Val.hasOuterLoan] at hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook
      simp only [Val.update, Option.some.injEq] at hupd
      subst hlook hupd
      exact hw.elim id (fun hu => by simp [Val.hasOuterLoan, hv] at hu)
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ <;> simp [Val.lookup] at hlook hupd
      rcases hupd with ⟨v'₀, hv'₀, rfl⟩
      simpa [Val.hasOuterLoan] using ih hv hlook hv'₀
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasOuterLoan, Bool.or_eq_false_iff] at hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook
      simp only [Val.update, Option.some.injEq] at hupd
      subst hlook hupd
      exact hw.elim id (fun hu => by simp [Val.hasOuterLoan, hv.1, hv.2] at hu)
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ <;> simp [Val.lookup] at hlook hupd
      · rcases hupd with ⟨v'₀, hv'₀, rfl⟩
        simp [Val.hasOuterLoan, ih₀ hv.1 hlook hv'₀, hv.2]
      · rcases hupd with ⟨v'₁, hv'₁, rfl⟩
        simp [Val.hasOuterLoan, hv.1, ih₁ hv.2 hlook hv'₁]

theorem Val.eqUpToRegions_ty_of_update {v v' u w : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh w = some v')
    (hty : EqUpToRegions w.ty u.ty) :
    EqUpToRegions v'.ty v.ty := by
  induction vh generalizing u w v' with
  | here =>
    simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
    subst hlook hupd
    exact hty
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair hty (.refl _))
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair (.refl _) hty)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.sum hty (.refl _))
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.sum (.refl _) hty)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.refMut 0 0 hty)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd hty

def MoveValueRel (h_mv : Hole) (u : Unnamed) (τ_mv : Ty) (Ω_l Ω_r : State) : Prop :=
  h_mv.insideBorrowedValue = Bool.false ∧
  h_mv.insideAbs = Bool.false ∧
  ∃ v_mv Ω₁,
    Ω_l.lookup h_mv = some v_mv ∧
    v_mv.hasOuterLoan = Bool.false ∧
    Ω_l.update h_mv (.bot τ_mv) = some Ω₁ ∧
    Ω₁ (.unnamed u) = Option.none ∧
    v_mv.sizeof = τ_mv.sizeof ∧
    EqUpToRegions v_mv.ty τ_mv ∧
    Ω_r = Ω₁.set (.unnamed u) v_mv

theorem MoveValueRel.exists_stateRelMEnv {h_mv : Hole} {u : Unnamed} {τ_mv : Ty}
    {S_l : EnvState} {Ω_r : State} (hS_l : S_l.WF) (hm : MoveValueRel h_mv u τ_mv S_l.Ω Ω_r) :
    ∃ ρ_r, StateRelMEnv 0 S_l (S_l.stepTo Ω_r ρ_r) ∧
      (∀ σ, ρ_r.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ)) ∧
      (∀ a, ρ_r.lookup? (backVar a) = S_l.ρ.lookup? (backVar a)) := by
  obtain ⟨hnotBor, hnotAbs, v_mv, Ω₁, hlook, hnoOuter, hupd, hfresh, hsize, hty, rfl⟩ := hm
  cases hb : v_mv.isBot
  · obtain ⟨hv?, heval⟩ := EvalHoleOrVal.exists_of_wf hS_l h_mv fun _ hc => containsBorrowShrRes_of_lookup hlook hc
    obtain ⟨_, htr⟩ := heval.toHoleOrValToExprHLLC
    have hhllc : StateRelHLLC S_l.Ω (Ω₁.set (.unnamed u) v_mv) .panic _ :=
      .moveValue hlook hnoOuter hnotBor hnotAbs hupd hfresh htr hsize hb (eqUpToRegions_stateValTy_iff.mpr hty)
    obtain ⟨ρ', href⟩ := RefreshHoleRootEnv.exists_of_wf_find hS_l (hhllc.preserves_wf hS_l.wf_Ω)
      (hhllc.preserves_uniqueLoanShr hS_l.wf_Ω.allUniqueAbs hS_l.uniqueLoanShr) h_mv
      (S_l.ρ.setOpt (anonVar u) hv?) fun ℓ _ =>
        findSharedLoanVal?_hole_relocate hS_l.wf_Ω.allUniqueAbs hS_l.uniqueLoanShr
          (Hole.insideSharedValue_of_insideBorrowedValue_false hnotBor) hlook hupd hfresh rfl (Nat.le_refl _) rfl
    exact ⟨ρ', .moveValue hlook hnoOuter hnotBor hnotAbs hupd hfresh heval href hsize hb
      (eqUpToRegions_stateValTy_iff.mpr hty),
      fun σ => (href.lookup?_symVar σ).trans (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm hv?),
      fun a => (href.lookup?_backVar a).trans (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u a).symm hv?)⟩
  · cases v_mv <;> simp [Val.isBot] at hb
    rename_i τ₁
    exact ⟨S_l.ρ.setOpt (anonVar u) (some (defaultHLLCVal τ₁)),
      StateRelMEnv.trans_zero_left
        (.botCongr hlook hupd hty (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs))
        (.anonValue hfresh rfl (.bot τ₁)),
      fun σ => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm _,
      fun a => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u a).symm _⟩

theorem MoveValueRel.toStateRelMEnv {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {S_l S_r : EnvState}
    (hS_l : S_l.WF) (hS_r : S_r.WF) (hm : MoveValueRel h_mv u τ_mv S_l.Ω S_r.Ω)
    (hsym : ∀ σ, ¬ S_r.Ω.FreshSym σ → S_l.ρ.lookup? (symVar σ) = S_r.ρ.lookup? (symVar σ))
    (habs : ∀ A ∈ S_r.Ω.abs, ∀ f₀ f₁,
      S_l.ρ.lookup? (backVar A.absId) = some f₀ → S_r.ρ.lookup? (backVar A.absId) = some f₁ →
      ClosureEquiv f₀ f₁) :
    StateRelMEnv 0 S_l S_r := by
  obtain ⟨ρ_mid, hstep, hs_mid, hb_mid⟩ := hm.exists_stateRelMEnv hS_l
  exact hstep.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS_l) hS_r
    (fun σ hnot => (hs_mid σ).trans (hsym σ hnot))
    (fun A hA f₀ f₁ hf₀ hf₁ => habs A hA f₀ f₁ ((hb_mid A.absId).symm.trans hf₀) hf₁))

theorem MoveValueRel.toStateRelEnv {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {S_l S_r : EnvState}
    (hS_l : S_l.WF) (hS_r : S_r.WF) (hm : MoveValueRel h_mv u τ_mv S_l.Ω S_r.Ω)
    (hsym : ∀ σ, ¬ S_r.Ω.FreshSym σ → S_l.ρ.lookup? (symVar σ) = S_r.ρ.lookup? (symVar σ))
    (habs : ∀ A ∈ S_r.Ω.abs, ∀ f₀ f₁,
      S_l.ρ.lookup? (backVar A.absId) = some f₀ → S_r.ρ.lookup? (backVar A.absId) = some f₁ →
      ClosureEquiv f₀ f₁) :
    StateRelEnv S_l S_r :=
  (hm.toStateRelMEnv hS_l hS_r hsym habs).to_stateRelEnv

theorem MoveValueRel.step_pullback
    {h_mv h : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r Ω'_r : State} {u_val w_val : Val}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r)
    (hlook : Ω_r.lookup h = some u_val)
    (hupd : Ω_r.update h w_val = some Ω'_r)
    (hbot_guard : ∀ vh, u_val.lookup vh = some (.bot τ_mv) →
      ∃ δ vh', vh = Hole.ValHole.prepend δ vh' ∧ δ.isBorrowed = Bool.true)
    (hsize_w : w_val.sizeof = u_val.sizeof)
    (houter_w : w_val.hasOuterLoan = Bool.false ∨ u_val.hasOuterLoan = Bool.true)
    (hty_w : EqUpToRegions w_val.ty u_val.ty := by first | exact .refl _ | decide | assumption) :
    ∃ Ω'_l,
      Ω_l.lookup (h.replaceIdRoot (.unnamed u) h_mv) = some u_val ∧
      Ω_l.update (h.replaceIdRoot (.unnamed u) h_mv) w_val = some Ω'_l ∧
      MoveValueRel h_mv u τ_mv Ω'_l Ω'_r := by
  obtain ⟨hnotBor, hnotAbs, v_mv, Ω₁, hlook_mv, hnoOuter, hupd_mv, hfresh_u, hsize_mv, hty_mv, rfl⟩ := hm
  by_cases hroot : h.root = .id (.unnamed u)
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    rw [hroot, Hole.ofRoot] at h_eq
    subst h_eq
    rw [Hole.replaceIdRoot_id_append]
    have hlook_u : (Ω₁.set (.unnamed u) v_mv).lookup (.id (.unnamed u)) = some v_mv :=
      State.set_self Ω₁ (.unnamed u) v_mv
    have hv_look : v_mv.lookup vh = some u_val := by
      rwa [State.lookup_append hlook_u vh] at hlook
    obtain ⟨v'_mv, hv_upd, hupd_u⟩ := State.update_append_inv hlook_u vh hupd
    simp only [State.update, State.set_set_self, Option.some.injEq] at hupd_u
    subst hupd_u
    have hlook'_l : Ω_l.lookup (h_mv.append vh) = some u_val := by
      rw [State.lookup_append hlook_mv vh]; exact hv_look
    obtain ⟨Ω'_l, hupd_mv', hlook_mv'⟩ := State.update_lookup_self hlook_mv v'_mv
    have hupd'_l : Ω_l.update (h_mv.append vh) w_val = some Ω'_l := by
      rw [State.update_append hlook_mv vh hv_upd]; exact hupd_mv'
    have hupd_bot' : Ω'_l.update h_mv (.bot τ_mv) = some Ω₁ :=
      (State.update_idem hupd_mv' _).trans hupd_mv
    have hsize' : v'_mv.sizeof = τ_mv.sizeof := by
      rw [Val.update_sizeof_eq hv_look hv_upd hsize_w, hsize_mv]
    have hty' : EqUpToRegions v'_mv.ty τ_mv :=
      (Val.eqUpToRegions_ty_of_update hv_look hv_upd hty_w).trans hty_mv
    have houter' : v'_mv.hasOuterLoan = Bool.false :=
      Val.hasOuterLoan_of_update hnoOuter hv_look hv_upd houter_w
    exact ⟨Ω'_l, hlook'_l, hupd'_l, hnotBor, hnotAbs, v'_mv, Ω₁,
      hlook_mv', houter', hupd_bot', hfresh_u, hsize', hty', rfl⟩
  · rw [Hole.replaceIdRoot_eq_self hroot]
    have hlook₁ : Ω₁.lookup h = some u_val := by
      rwa [State.lookup_set_ne_root Ω₁ v_mv hroot] at hlook
    have hlook_bot : Ω₁.lookup h_mv = some (.bot τ_mv) := State.lookup_of_update hupd_mv
    have hdisj : h_mv.Disjoint h := by
      rcases Hole.trichotomy_of_lookup_isAtomic hlook_bot Val.isAtomic_bot hlook₁ with
        ⟨vh, heq⟩ | hdisj
      · exfalso
        rw [heq, State.lookup_append hlook₁ vh] at hlook_bot
        obtain ⟨δ, vh', rfl, hbor_δ⟩ := hbot_guard vh hlook_bot
        rw [Hole.append_prepend] at heq
        have hin : h_mv.insideBorrowedValue = Bool.true := by
          rw [heq, Hole.insideBorrowedValue_append, Hole.insideBorrowedValue, hbor_δ]
          simp
        rw [hnotBor] at hin; cases hin
      · exact hdisj
    have hlook_l : Ω_l.lookup h = some u_val := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_mv] at hlook₁
    rw [State.update_set_ne_root Ω₁ v_mv w_val hroot] at hupd
    cases hupd₁ : Ω₁.update h w_val with
    | none => simp [hupd₁] at hupd
    | some Ω'₁ =>
      simp only [hupd₁, Option.map_some, Option.some.injEq] at hupd
      subst hupd
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l w_val
      obtain ⟨Ω_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_mv hupd_l
      rw [hupd₁] at hc₁; injection hc₁ with hEq; subst hEq
      have hlook_mv' : Ω'_l.lookup h_mv = some v_mv := by
        rw [State.lookup_of_update_disjoint hdisj.symm hupd_l, hlook_mv]
      have hfresh_u' : Ω'₁ (.unnamed u) = Option.none := by
        rw [State.update_apply_ne_root hupd₁ hroot, hfresh_u]
      exact ⟨Ω'_l, hlook_l, hupd_l, hnotBor, hnotAbs, v_mv, Ω'₁,
        hlook_mv', hnoOuter, hc₂, hfresh_u', hsize_mv, hty_mv, rfl⟩

theorem MoveValueRel.freshLoan {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r : State} {ℓ : Loan}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r) (hf : Ω_r.FreshLoan ℓ) : Ω_l.FreshLoan ℓ := by
  obtain ⟨_, hnotAbs, v_mv, Ω₁, hlook_mv, _, hupd_mv, hfresh_u, _, _, rfl⟩ := hm
  have hv_no : v_mv.containsLoan ℓ = Bool.false :=
    hf.containsLoan_false_of_lookup (h := .id (.unnamed u)) (State.set_self Ω₁ (.unnamed u) v_mv)
  have hf₁ : Ω₁.FreshLoan ℓ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfresh_u] at hget; cases hget
      · exact hf (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ v_mv hid, hget], hcon⟩)
    · exact hf (Or.inr hA)
  exact State.FreshLoan.of_lookup_false_update hlook_mv hupd_mv hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hf₁

theorem MoveValueRel.not_containsBorrowShrRes
    {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r : State} {ℓ : Loan}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r) (hno : ¬ Ω_r.containsBorrowShrRes ℓ) :
    ¬ Ω_l.containsBorrowShrRes ℓ := by
  obtain ⟨_, hnotAbs, v_mv, Ω₁, hlook_mv, _, hupd_mv, hfresh_u, _, _, rfl⟩ := hm
  have hv_no : v_mv.containsBorrowShrRes ℓ = Bool.false := by
    cases hc : v_mv.containsBorrowShrRes ℓ with
    | false => rfl
    | true => exact False.elim (hno (Or.inl ⟨.unnamed u, v_mv, State.set_self Ω₁ _ v_mv, hc⟩))
  have hno₁ : ¬ Ω₁.containsBorrowShrRes ℓ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfresh_u] at hget; cases hget
      · exact hno (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ v_mv hid, hget], hcon⟩)
    · exact hno (Or.inr hA)
  exact State.not_containsBorrowShrRes_of_lookup_false_update hlook_mv hupd_mv hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hno₁

theorem MoveValueRel.freshSym {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r : State} {σ : SymId}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r) (hf : Ω_r.FreshSym σ) : Ω_l.FreshSym σ := by
  obtain ⟨_, hnotAbs, v_mv, Ω₁, hlook_mv, _, hupd_mv, hfresh_u, _, _, rfl⟩ := hm
  have hv_no : v_mv.containsSym σ = Bool.false :=
    hf.containsSym_false_of_lookup (h := .id (.unnamed u)) (State.set_self Ω₁ (.unnamed u) v_mv)
  have hf₁ : Ω₁.FreshSym σ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfresh_u] at hget; cases hget
      · exact hf (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ v_mv hid, hget], hcon⟩)
    · exact hf (Or.inr hA)
  exact State.FreshSym.of_lookup_false_update hlook_mv hupd_mv hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hf₁

theorem MoveValueRel.uniqueAbsIn {h_mv h : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r : State}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r) (hu : h.UniqueAbsIn Ω_r) :
    (h.replaceIdRoot (.unnamed u) h_mv).UniqueAbsIn Ω_l := by
  obtain ⟨_, hnotAbs, v_mv, Ω₁, _, _, hupd_mv, _, _, _, rfl⟩ := hm
  by_cases hr : h.root = .id (.unnamed u)
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    rw [hr, Hole.ofRoot] at h_eq
    rw [h_eq, Hole.replaceIdRoot_id_append]
    exact Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; exact hnotAbs)
  · rw [Hole.replaceIdRoot_eq_self hr]
    exact Hole.uniqueAbsIn_of_update_inv hupd_mv ((Hole.uniqueAbsIn_set h Ω₁ (.unnamed u) v_mv).mp hu)

def Hole.unwrapIdBorrowMut : Hole → Ident → Hole → Hole
  | .id i, _, _ => .id i
  | .abs a idx, _, _ => .abs a idx
  | .step h δ, target, rep =>
    if h = .id target ∧ δ = .borrowMut then
      rep
    else
      .step (h.unwrapIdBorrowMut target rep) δ

theorem Hole.unwrapIdBorrowMut_eq_self {target : Ident} {rep h : Hole}
    (hne : h.root ≠ .id target) : h.unwrapIdBorrowMut target rep = h := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    have hc : ¬ (h = .id target ∧ δ = .borrowMut) := by
      rintro ⟨rfl, _⟩; exact hne rfl
    simp [Hole.unwrapIdBorrowMut, hc, ih hne]

theorem Hole.unwrapIdBorrowMut_step_append (target : Ident) (rep : Hole) (vh : ValHole) :
    ((Hole.step (.id target) .borrowMut).append vh).unwrapIdBorrowMut target rep = rep.append vh := by
  induction vh with
  | here => simp [Hole.unwrapIdBorrowMut]
  | step vh δ ih =>
    have hne : (Hole.step (.id target) .borrowMut).append vh ≠ .id target := by
      intro heq
      have hd := congrArg Hole.depth heq
      simp [Hole.depth] at hd
    simp [Hole.append, Hole.unwrapIdBorrowMut, hne, ih]

theorem Hole.insideAbs_unwrapIdBorrowMut {target : Ident} {rep h : Hole}
    (hrep : rep.insideAbs = Bool.false) :
    (h.unwrapIdBorrowMut target rep).insideAbs = h.insideAbs := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.unwrapIdBorrowMut]
    split
    · rename_i hc; rw [hc.1]; simp [hrep, Hole.insideAbs]
    · simp [Hole.insideAbs, ih]

theorem Hole.insideSharedValue_unwrapIdBorrowMut_false {target : Ident} {rep h : Hole}
    (hrep : rep.insideSharedValue = Bool.false)
    (hh : h.insideSharedValue = Bool.false) :
    (h.unwrapIdBorrowMut target rep).insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideSharedValue, Bool.or_eq_false_iff] at hh
    simp only [Hole.unwrapIdBorrowMut]
    split
    · exact hrep
    · simp [Hole.insideSharedValue, hh.1, ih hh.2]

def FreshMutLoanRel (h_m : Hole) (ℓ_m : Loan) (τ_m : Ty) (u : Unnamed) (Ω_l Ω_r : State) : Prop :=
  h_m.insideSharedValue = Bool.false ∧
  h_m.insideAbs = Bool.false ∧
  Ω_l.FreshLoan ℓ_m ∧
  ∃ v_m Ω₁,
    Ω_l.lookup h_m = some v_m ∧
    Ω_l.update h_m (.loanMut ℓ_m τ_m) = some Ω₁ ∧
    Ω₁ (.unnamed u) = Option.none ∧
    v_m.sizeof = τ_m.sizeof ∧
    EqUpToRegions v_m.ty τ_m ∧
    Ω_r = Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)

theorem FreshMutLoanRel.exists_stateRelMEnv {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed}
    {S_l : EnvState} {Ω_r : State} (hS_l : S_l.WF) (hm : FreshMutLoanRel h_m ℓ_m τ_m u S_l.Ω Ω_r) :
    ∃ ρ_r, StateRelMEnv 0 S_l (S_l.stepTo Ω_r ρ_r) ∧
      (∀ σ, ρ_r.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ)) ∧
      (∀ a, ρ_r.lookup? (backVar a) = S_l.ρ.lookup? (backVar a)) := by
  obtain ⟨hnotShr, hnotAbs, hfreshL, v_m, Ω₁, hlook, hupd, hfreshU, hsize, hty, rfl⟩ := hm
  obtain ⟨hv?, heval⟩ := EvalHoleOrVal.exists_of_wf hS_l h_m fun _ hc => containsBorrowShrRes_of_lookup hlook hc
  obtain ⟨_, htr⟩ := heval.toHoleOrValToExprHLLC
  have hhllc : StateRelHLLC S_l.Ω (Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)) .panic _ :=
    .freshMutLoan hlook hfreshL hupd hfreshU htr hsize hnotShr hnotAbs (eqUpToRegions_stateValTy_iff.mpr hty)
  obtain ⟨ρ', href⟩ := RefreshHoleRootEnv.exists_of_wf_find hS_l (hhllc.preserves_wf hS_l.wf_Ω)
    (hhllc.preserves_uniqueLoanShr hS_l.wf_Ω.allUniqueAbs hS_l.uniqueLoanShr) h_m
    (initFreshMutLoanRootEnv h_m v_m τ_m (S_l.ρ.setOpt (anonVar u) hv?)) fun ℓ _ =>
      findSharedLoanVal?_hole_relocate hS_l.wf_Ω.allUniqueAbs hS_l.uniqueLoanShr
        hnotShr hlook hupd hfreshU rfl (Nat.le_refl _) rfl
  exact ⟨ρ', .freshMutLoan hlook hfreshL hupd hfreshU heval href hsize hnotShr hnotAbs
    (eqUpToRegions_stateValTy_iff.mpr hty),
    fun σ => (href.lookup?_symVar σ).trans ((initFreshMutLoanRootEnv_lookup?_symVar h_m v_m τ_m _ σ).trans
      (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm hv?)),
    fun a => (href.lookup?_backVar a).trans ((initFreshMutLoanRootEnv_lookup?_backVar h_m v_m τ_m _ a).trans
      (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u a).symm hv?))⟩

theorem FreshMutLoanRel.toStateRelMEnv {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed}
    {S_l S_r : EnvState} (hS_l : S_l.WF) (hS_r : S_r.WF) (hm : FreshMutLoanRel h_m ℓ_m τ_m u S_l.Ω S_r.Ω)
    (hsym : ∀ σ, ¬ S_r.Ω.FreshSym σ → S_l.ρ.lookup? (symVar σ) = S_r.ρ.lookup? (symVar σ))
    (habs : ∀ A ∈ S_r.Ω.abs, ∀ f₀ f₁,
      S_l.ρ.lookup? (backVar A.absId) = some f₀ → S_r.ρ.lookup? (backVar A.absId) = some f₁ →
      ClosureEquiv f₀ f₁) :
    StateRelMEnv 0 S_l S_r := by
  obtain ⟨ρ_mid, hstep, hs_mid, hb_mid⟩ := hm.exists_stateRelMEnv hS_l
  exact hstep.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS_l) hS_r
    (fun σ hnot => (hs_mid σ).trans (hsym σ hnot))
    (fun A hA f₀ f₁ hf₀ hf₁ => habs A hA f₀ f₁ ((hb_mid A.absId).symm.trans hf₀) hf₁))

theorem FreshMutLoanRel.toStateRelEnv {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed}
    {S_l S_r : EnvState} (hS_l : S_l.WF) (hS_r : S_r.WF) (hm : FreshMutLoanRel h_m ℓ_m τ_m u S_l.Ω S_r.Ω)
    (hsym : ∀ σ, ¬ S_r.Ω.FreshSym σ → S_l.ρ.lookup? (symVar σ) = S_r.ρ.lookup? (symVar σ))
    (habs : ∀ A ∈ S_r.Ω.abs, ∀ f₀ f₁,
      S_l.ρ.lookup? (backVar A.absId) = some f₀ → S_r.ρ.lookup? (backVar A.absId) = some f₁ →
      ClosureEquiv f₀ f₁) :
    StateRelEnv S_l S_r :=
  (hm.toStateRelMEnv hS_l hS_r hsym habs).to_stateRelEnv

theorem FreshMutLoanRel.step_pullback
    {h_m h : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r Ω'_r : State} {u_val w_val : Val}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r)
    (hlook : Ω_r.lookup h = some u_val)
    (hupd : Ω_r.update h w_val = some Ω'_r)
    (hne_u : h ≠ .id (.unnamed u))
    (hlm_guard : ∀ vh, u_val.lookup vh = some (.loanMut ℓ_m τ_m) →
      vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh')
    (hsize_w : w_val.sizeof = u_val.sizeof)
    (hw_noLoan : w_val.containsLoan ℓ_m = Bool.false)
    (hty_w : EqUpToRegions w_val.ty u_val.ty := by first | exact .refl _ | decide | assumption) :
    ∃ Ω'_l,
      Ω_l.lookup (h.unwrapIdBorrowMut (.unnamed u) h_m) = some u_val ∧
      Ω_l.update (h.unwrapIdBorrowMut (.unnamed u) h_m) w_val = some Ω'_l ∧
      FreshMutLoanRel h_m ℓ_m τ_m u Ω'_l Ω'_r := by
  obtain ⟨hnotShr, hnotAbs, hfreshL, v_m, Ω₁, hlook_m, hupd_m, hfreshU, hsize_m, hty_m, rfl⟩ := hm
  by_cases hroot : h.root = .id (.unnamed u)
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    rw [hroot, Hole.ofRoot] at h_eq
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hne_u h_eq)
    · have hlook_u : (Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)).lookup (.id (.unnamed u)) =
          some (.borrowMut ℓ_m v_m) := State.set_self Ω₁ (.unnamed u) _
      have hl := hlook
      rw [h_eq, State.lookup_append hlook_u, Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup] at hl
      rw [h_eq] at hupd
      obtain ⟨w_u, hw_upd, hupd_u⟩ :=
        State.update_append_inv hlook_u (Hole.ValHole.prepend .borrowMut vh') hupd
      rw [Hole.append_prepend] at h_eq
      subst h_eq
      rw [Hole.unwrapIdBorrowMut_step_append]
      rw [Val.update_prepend] at hw_upd
      rcases Option.map_eq_some_iff.mp hw_upd with ⟨v'_m, hv_upd, rfl⟩
      simp only [State.update, State.set_set_self, Option.some.injEq] at hupd_u
      subst hupd_u
      have hlook'_l : Ω_l.lookup (h_m.append vh') = some u_val := by
        rw [State.lookup_append hlook_m vh']; exact hl
      obtain ⟨Ω'_l, hupd_m', hlook_m'⟩ := State.update_lookup_self hlook_m v'_m
      have hupd'_l : Ω_l.update (h_m.append vh') w_val = some Ω'_l := by
        rw [State.update_append hlook_m vh' hv_upd]; exact hupd_m'
      have hupd_lm' : Ω'_l.update h_m (.loanMut ℓ_m τ_m) = some Ω₁ :=
        (State.update_idem hupd_m' _).trans hupd_m
      have hsize' : v'_m.sizeof = τ_m.sizeof := by
        rw [Val.update_sizeof_eq hl hv_upd hsize_w, hsize_m]
      have hty' : EqUpToRegions v'_m.ty τ_m :=
        (Val.eqUpToRegions_ty_of_update hl hv_upd hty_w).trans hty_m
      have hfreshL' : Ω'_l.FreshLoan ℓ_m :=
        State.FreshLoan.of_update hfreshL hupd'_l hw_noLoan
      exact ⟨Ω'_l, hlook'_l, hupd'_l, hnotShr, hnotAbs, hfreshL', v'_m, Ω₁,
        hlook_m', hupd_lm', hfreshU, hsize', hty', rfl⟩
  · rw [Hole.unwrapIdBorrowMut_eq_self hroot]
    have hlook₁ : Ω₁.lookup h = some u_val := by
      rwa [State.lookup_set_ne_root Ω₁ _ hroot] at hlook
    have hlook_lm : Ω₁.lookup h_m = some (.loanMut ℓ_m τ_m) := State.lookup_of_update hupd_m
    have hdisj : h_m.Disjoint h := by
      rcases Hole.trichotomy_of_lookup_isAtomic hlook_lm (Val.isAtomic_loanMut ℓ_m) hlook₁ with
        ⟨vh, heq⟩ | hdisj
      · exfalso
        rw [heq, State.lookup_append hlook₁ vh] at hlook_lm
        obtain ⟨_, vh', rfl⟩ := hlm_guard vh hlook_lm
        rw [Hole.append_prepend] at heq
        have hin : h_m.insideSharedValue = Bool.true := by
          rw [heq]; exact Hole.insideSharedValue_step_loanShr_append h vh'
        rw [hnotShr] at hin; cases hin
      · exact hdisj
    have hlook_l : Ω_l.lookup h = some u_val := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_m] at hlook₁
    rw [State.update_set_ne_root Ω₁ _ w_val hroot] at hupd
    cases hupd₁ : Ω₁.update h w_val with
    | none => simp [hupd₁] at hupd
    | some Ω'₁ =>
      simp only [hupd₁, Option.map_some, Option.some.injEq] at hupd
      subst hupd
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l w_val
      obtain ⟨Ω_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_m hupd_l
      rw [hupd₁] at hc₁; injection hc₁ with hEq; subst hEq
      have hlook_m' : Ω'_l.lookup h_m = some v_m := by
        rw [State.lookup_of_update_disjoint hdisj.symm hupd_l, hlook_m]
      have hfreshU' : Ω'₁ (.unnamed u) = Option.none := by
        rw [State.update_apply_ne_root hupd₁ hroot, hfreshU]
      have hfreshL' : Ω'_l.FreshLoan ℓ_m :=
        State.FreshLoan.of_update hfreshL hupd_l hw_noLoan
      exact ⟨Ω'_l, hlook_l, hupd_l, hnotShr, hnotAbs, hfreshL', v_m, Ω'₁,
        hlook_m', hc₂, hfreshU', hsize_m, hty_m, rfl⟩

theorem FreshMutLoanRel.freshLoan
    {h_m : Hole} {ℓ_m ℓ : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r) (hf : Ω_r.FreshLoan ℓ) : Ω_l.FreshLoan ℓ := by
  obtain ⟨_, hnotAbs, _, v_m, Ω₁, hlook_m, hupd_m, hfreshU, _, _, rfl⟩ := hm
  have hv_bor : (Val.borrowMut ℓ_m v_m).containsLoan ℓ = Bool.false :=
    hf.containsLoan_false_of_lookup (h := .id (.unnamed u)) (State.set_self Ω₁ (.unnamed u) _)
  have hv_no : v_m.containsLoan ℓ = Bool.false := by
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hv_bor; exact hv_bor.2
  have hf₁ : Ω₁.FreshLoan ℓ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfreshU] at hget; cases hget
      · exact hf (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ _ hid, hget], hcon⟩)
    · exact hf (Or.inr hA)
  exact State.FreshLoan.of_lookup_false_update hlook_m hupd_m hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hf₁

theorem FreshMutLoanRel.not_containsBorrowShrRes
    {h_m : Hole} {ℓ_m ℓ : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r) (hno : ¬ Ω_r.containsBorrowShrRes ℓ) :
    ¬ Ω_l.containsBorrowShrRes ℓ := by
  obtain ⟨_, hnotAbs, _, v_m, Ω₁, hlook_m, hupd_m, hfreshU, _, _, rfl⟩ := hm
  have hv_no : v_m.containsBorrowShrRes ℓ = Bool.false := by
    cases hc : v_m.containsBorrowShrRes ℓ with
    | false => rfl
    | true =>
      exact False.elim (hno (Or.inl ⟨.unnamed u, .borrowMut ℓ_m v_m,
        State.set_self Ω₁ _ _, by simp [Val.containsBorrowShrRes, hc]⟩))
  have hno₁ : ¬ Ω₁.containsBorrowShrRes ℓ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfreshU] at hget; cases hget
      · exact hno (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ _ hid, hget], hcon⟩)
    · exact hno (Or.inr hA)
  exact State.not_containsBorrowShrRes_of_lookup_false_update hlook_m hupd_m hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hno₁

theorem FreshMutLoanRel.freshSym
    {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State} {σ : SymId}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r) (hf : Ω_r.FreshSym σ) : Ω_l.FreshSym σ := by
  obtain ⟨_, hnotAbs, _, v_m, Ω₁, hlook_m, hupd_m, hfreshU, _, _, rfl⟩ := hm
  have hv_bor : (Val.borrowMut ℓ_m v_m).containsSym σ = Bool.false :=
    hf.containsSym_false_of_lookup (h := .id (.unnamed u)) (State.set_self Ω₁ (.unnamed u) _)
  have hv_no : v_m.containsSym σ = Bool.false := hv_bor
  have hf₁ : Ω₁.FreshSym σ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfreshU] at hget; cases hget
      · exact hf (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ _ hid, hget], hcon⟩)
    · exact hf (Or.inr hA)
  exact State.FreshSym.of_lookup_false_update hlook_m hupd_m hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hf₁

theorem FreshMutLoanRel.uniqueAbsIn
    {h_m h : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r) (hu : h.UniqueAbsIn Ω_r) :
    (h.unwrapIdBorrowMut (.unnamed u) h_m).UniqueAbsIn Ω_l := by
  obtain ⟨_, hnotAbs, _, v_m, Ω₁, _, hupd_m, _, _, _, rfl⟩ := hm
  by_cases hr : h.root = .id (.unnamed u)
  · have hnotAbs_h : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hr
    exact Hole.uniqueAbsIn_of_insideAbs_false
      (by rw [Hole.insideAbs_unwrapIdBorrowMut hnotAbs]; exact hnotAbs_h)
  · rw [Hole.unwrapIdBorrowMut_eq_self hr]
    exact Hole.uniqueAbsIn_of_update_inv hupd_m
      ((Hole.uniqueAbsIn_set h Ω₁ (.unnamed u) (.borrowMut ℓ_m v_m)).mp hu)

theorem SharedReborrowVal.split_fst_mem_allLoansShr {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) {p : Loan × Loan} (hp : p ∈ splits) :
    p.1 ∈ v.allLoansShr := by
  induction hpart with
  | lit | borrowShr | sym => cases hp
  | left _ _ ih | right _ _ ih => exact ih hp
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.allLoansShr, List.mem_append]
    rcases List.mem_append.mp hp with hp₁ | hp₂
    · exact Or.inl (ih₁ hp₁)
    · exact Or.inr (ih₂ hp₂)
  | loanShr_keep _ ih | loanShr_fresh _ ih =>
    simp only [Val.allLoansShr, List.mem_cons]
    exact Or.inr (ih hp)
  | @loanShr_split_keep ℓ_a ℓ_r w wk wf splits' _ ih =>
    simp only [Val.allLoansShr, List.mem_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Or.inl rfl
    · exact Or.inr (ih hp')
  | @loanShr_split_fresh ℓ_a ℓ_r w wk wf splits' _ ih =>
    simp only [Val.allLoansShr, List.mem_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Or.inl rfl
    · exact Or.inr (ih hp')

theorem State.containsLoanShr_of_lookup_val {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hcon : v.containsLoanShr ℓ = Bool.true) :
    Ω.containsLoanShr ℓ := by
  induction h generalizing v with
  | id i => exact Or.inl ⟨i, v, hlook, hcon⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hfind,
        List.any_eq_true.mpr ⟨v, List.mem_of_getElem? hlook, hcon⟩⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; exact ih hp (by simp [Val.containsLoanShr, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; exact ih hp (by simp [Val.containsLoanShr, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hp; cases hlook; exact ih hp (by simp [Val.containsLoanShr, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hp; cases hlook; exact ih hp (by simp [Val.containsLoanShr, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ' u₀ hp; cases hlook; exact ih hp (by simp [Val.containsLoanShr, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ' u₀ hp; cases hlook; exact ih hp (by simp [Val.containsLoanShr, hcon])

theorem State.lookup_eq_of_abs_eq_insideAbs {Ω₁ Ω₂ : State} {h : Hole}
    (habs : Ω₁.abs = Ω₂.abs) (hin : h.insideAbs = Bool.true) :
    Ω₁.lookup h = Ω₂.lookup h := by
  induction h with
  | id _ => simp [Hole.insideAbs] at hin
  | abs a idx => simp [State.lookup, State.findAbs?, habs]
  | step h₀ δ ih =>
    have := ih hin
    cases δ <;> simp [State.lookup, this]

theorem State.update_of_abs_eq_insideAbs {Ω₁ Ω₂ Ω'₁ : State} {h : Hole} {w : Val}
    (habs : Ω₁.abs = Ω₂.abs) (hin : h.insideAbs = Bool.true)
    (hupd : Ω₁.update h w = some Ω'₁) :
    Ω₂.update h w = some { Ω₂ with abs := Ω'₁.abs } ∧ Ω'₁.env = Ω₁.env := by
  induction h generalizing w Ω'₁ with
  | id _ => simp [Hole.insideAbs] at hin
  | abs a idx =>
    simp only [State.update, State.findAbs?] at hupd ⊢
    rw [← habs]
    cases hf : Ω₁.abs.find? (fun A => A.absId == a) with
    | none => simp [hf] at hupd
    | some A =>
      simp only [hf] at hupd ⊢
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd ⊢
        subst hupd
        exact ⟨by simp [State.updateAbsVals, habs], rfl⟩
      · simp [hlt] at hupd
  | step h₀ δ ih =>
    have hlook_eq := State.lookup_eq_of_abs_eq_insideAbs habs (h := h₀) hin
    cases δ <;> simp only [State.update] at hupd ⊢ <;> rw [← hlook_eq]
    · (split at hupd <;> try contradiction); exact ih hin hupd
    · (split at hupd <;> try contradiction); exact ih hin hupd
    · (split at hupd <;> try contradiction); exact ih hin hupd
    · (split at hupd <;> try contradiction); exact ih hin hupd
    · (split at hupd <;> try contradiction); exact ih hin hupd
    · (split at hupd <;> try contradiction); exact ih hin hupd

theorem Val.canTakeImmBor_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.canTakeImmBor = Bool.true) (hlook : v.lookup vh = some u) :
    u.canTakeImmBor = Bool.true := by
  induction vh generalizing u with
  | here => simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> (split at hlook <;> try contradiction)
    · have hp := ih ‹_›; simp only [Val.canTakeImmBor, Bool.and_eq_true] at hp; cases hlook; exact hp.1
    · have hp := ih ‹_›; simp only [Val.canTakeImmBor, Bool.and_eq_true] at hp; cases hlook; exact hp.2
    · have hp := ih ‹_›; cases hlook; exact hp
    · have hp := ih ‹_›; cases hlook; exact hp
    · have hp := ih ‹_›; cases hlook; exact hp
    · have hp := ih ‹_›; cases hlook; exact hp

theorem State.exists_loanShr_after_update
    {Ω Ω' : State} {h_u h_l : Hole} {u_val w_val v_l : Val} {ℓ₀ : Loan}
    (hlook_l : Ω.lookup h_l = some (.loanShr ℓ₀ v_l))
    (hlook_u : Ω.lookup h_u = some u_val)
    (hupd_u : Ω.update h_u w_val = some Ω')
    (hno_ls : ∀ vh w, u_val.lookup vh ≠ some (.loanShr ℓ₀ w)) :
    ∃ v'_l, Ω'.lookup h_l = some (.loanShr ℓ₀ v'_l) := by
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
      rcases Option.map_eq_some_iff.mp hw_upd with ⟨v'_l, _, rfl⟩
      exact ⟨v'_l, State.lookup_of_update hupd_hl⟩
  · have hdisj : h_u.Disjoint h_l := by
      refine ⟨?_, hp⟩
      intro hp_u
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_u
      rw [State.lookup_append hlook_u vh] at hlook_l
      exact hno_ls vh v_l hlook_l
    exact ⟨v_l, by rw [State.lookup_of_update_disjoint hdisj hupd_u, hlook_l]⟩

theorem AtMostOneOf.of_relocate_disjoint {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω_mid Ω' : State} {h_src h_dst : Hole} {u_src w_src u_dst w_dst : Val}
    (hamo : AtMostOneOf cnt Ω)
    (hdisj : h_dst.Disjoint h_src)
    (hlook_src : Ω.lookup h_src = some u_src)
    (hlook_dst : Ω.lookup h_dst = some u_dst)
    (hupd₁ : Ω.update h_dst w_dst = some Ω_mid)
    (hupd₂ : Ω_mid.update h_src w_src = some Ω')
    (huniq_src : h_src.UniqueAbsIn Ω)
    (huniq_dst : h_dst.UniqueAbsIn Ω)
    (hw_src : cnt w_src = 0)
    (hu_dst : cnt u_dst = 0)
    (hw_dst : cnt w_dst ≤ cnt u_src) :
    AtMostOneOf cnt Ω' := by
  obtain ⟨Ω_s, hupd_s, _⟩ := State.update_lookup_self hlook_src w_src
  obtain ⟨Ω_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd₁ hupd_s
  rw [hupd₂] at hc₁; injection hc₁ with hEq; subst hEq
  have hlook_dst_s : Ω_s.lookup h_dst = some u_dst := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd_s, hlook_dst]
  have huniq_dst_s : h_dst.UniqueAbsIn Ω_s := huniq_dst.of_update hupd_s
  cases hcu : cnt u_src with
  | zero =>
    have h_s := hamo.of_update_le hadd hlook_src hupd_s huniq_src (by omega)
    exact h_s.of_update_le hadd hlook_dst_s hc₂ huniq_dst_s (by omega)
  | succ n =>
    obtain ⟨hu1, hz_s⟩ := hamo.zero_of_update_pos hadd hlook_src hupd_s huniq_src (by omega) hw_src
    exact AtMostOneOf.of_zero_update hadd hz_s hlook_dst_s hc₂ huniq_dst_s (by omega)

theorem Val.containsBorrowShrRes_false_of_lookup_not {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hno : ¬ Ω.containsBorrowShrRes ℓ) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    cases hc : v.containsBorrowShrRes ℓ with
    | false => rfl
    | true => exact False.elim (hno (Or.inl ⟨i, v, hlook, hc⟩))
  | abs id₀ _ =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      cases hc : v.containsBorrowShrRes ℓ with
      | false => rfl
      | true =>
        refine False.elim (hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩))
        simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, hc⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsBorrowShrRes]

theorem State.not_containsBorrowShrRes_of_update_any
    {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hno : ¬ Ω.containsBorrowShrRes ℓ)
    (hw : w.containsBorrowShrRes ℓ = Bool.false) :
    ¬ Ω'.containsBorrowShrRes ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    rintro (⟨id', v', hget, hcon⟩ | hA)
    · simp only [State.set_apply] at hget
      split at hget
      · cases hget; rw [hw] at hcon; cases hcon
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
    · exact hno (Or.inr hA)
  | abs id₀ idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      cases hupd
      rintro (hE | ⟨B', hB', hcon⟩)
      · exact hno (Or.inl hE)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == id₀
        · simp only [hEq, ↓reduceIte, RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; cases hucon
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hno (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      have hp := Val.containsBorrowShrRes_false_of_lookup_not ‹_› hno
      simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowShrRes, hw, hp.2])
    · split at hupd <;> try contradiction
      have hp := Val.containsBorrowShrRes_false_of_lookup_not ‹_› hno
      simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowShrRes, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw

theorem isZeroOf_countLoanMut_iff {Ω : State} {ℓ : Loan} :
    IsZeroOf (Val.countLoanMut ℓ) Ω ↔ ¬ Ω.containsLoanMut ℓ :=
  isZeroOf_iff_not_exists (fun _ => Val.containsLoanMut_iff_countLoanMut_pos)

theorem State.ValidSubstLoan.of_update_eq
    {Ω Ω' : State} {h : Hole} {u w : Val} {ℓ₀ : Loan}
    (hv : Ω.ValidSubstLoan ℓ₀)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') (huniq : h.UniqueAbsIn Ω)
    (hlm : w.countLoanMut ℓ₀ = u.countLoanMut ℓ₀)
    (hbm : w.countBorrowMut ℓ₀ = u.countBorrowMut ℓ₀)
    (hls : w.countLoanShr ℓ₀ = u.countLoanShr ℓ₀)
    (hbs : w.countBorrowShrRes ℓ₀ = u.countBorrowShrRes ℓ₀) :
    Ω'.ValidSubstLoan ℓ₀ := by
  have h1 := IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ₀).toHoleAdditive hlook hupd huniq hlm
  have h2 := IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ₀).toHoleAdditive hlook hupd huniq hbm
  have h3 := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ₀) hlook hupd huniq hls
  have h4 := IsZeroOf.iff_of_update_eq (valHoleAdditive_countBorrowShrRes ℓ₀) hlook hupd huniq hbs
  rw [isZeroOf_countLoanMut_iff, isZeroOf_countLoanMut_iff] at h1
  rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at h2
  rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at h3
  rw [isZeroOf_countBorrowShrRes_iff, isZeroOf_countBorrowShrRes_iff] at h4
  rcases hv with ⟨hc_lm, hamo_bm, hn_ls, hn_bs⟩ | ⟨hc_ls, hn_lm, hn_bm⟩
  · refine Or.inl ⟨Classical.byContradiction fun hno => h1.mp hno hc_lm, ?_, h3.mpr hn_ls, h4.mpr hn_bs⟩
    rw [atMostOneBorrowMut_iff] at hamo_bm ⊢
    exact hamo_bm.of_update_le (valStepAdditive_countBorrowMut ℓ₀) hlook hupd huniq (by omega)
  · exact Or.inr ⟨Classical.byContradiction fun hno => h3.mp hno hc_ls, h1.mpr hn_lm, h2.mpr hn_bm⟩

theorem Val.containsLoan_of_containsBorrowShrRes {v : Val} {ℓ : Loan}
    (h : v.containsBorrowShrRes ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | borrowShr _ | borrowRes _ => exact h
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => cases h
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.containsLoan, ih h]
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    simp [Val.containsLoan, h.imp ih₀ ih₁]

theorem State.ValidSubstLoan.of_relocate_disjoint
    {Ω Ω_mid Ω' : State} {h_src h_dst : Hole} {u_src w_src u_dst w_dst : Val} {ℓ₀ : Loan}
    (hv : Ω.ValidSubstLoan ℓ₀)
    (hdisj : h_dst.Disjoint h_src)
    (hlook_src : Ω.lookup h_src = some u_src) (hlook_dst : Ω.lookup h_dst = some u_dst)
    (hupd₁ : Ω.update h_dst w_dst = some Ω_mid) (hupd₂ : Ω_mid.update h_src w_src = some Ω')
    (huniq_src : h_src.UniqueAbsIn Ω) (huniq_dst : h_dst.UniqueAbsIn Ω)
    (hw_src : w_src.containsLoan ℓ₀ = Bool.false)
    (hu_dst : u_dst.containsLoan ℓ₀ = Bool.false)
    (hlm : w_dst.countLoanMut ℓ₀ = u_src.countLoanMut ℓ₀)
    (hbm : w_dst.countBorrowMut ℓ₀ = u_src.countBorrowMut ℓ₀)
    (hls : w_dst.countLoanShr ℓ₀ = u_src.countLoanShr ℓ₀)
    (hbs : w_dst.countBorrowShrRes ℓ₀ = u_src.countBorrowShrRes ℓ₀) :
    Ω'.ValidSubstLoan ℓ₀ := by
  have hz_cnt : ∀ z : Val, z.containsLoan ℓ₀ = Bool.false →
      z.countLoanMut ℓ₀ = 0 ∧ z.countBorrowMut ℓ₀ = 0 ∧
      z.countLoanShr ℓ₀ = 0 ∧ z.countBorrowShrRes ℓ₀ = 0 := by
    intro z hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases hc : z.countLoanMut ℓ₀ with
      | zero => rfl
      | succ n =>
        have hpos : 1 ≤ z.countLoanMut ℓ₀ := by rw [hc]; omega
        have hcon := Val.containsLoan_of_containsLoanMut (Val.containsLoanMut_iff_countLoanMut_pos.mpr hpos)
        rw [hz] at hcon; cases hcon
    · cases hc : z.countBorrowMut ℓ₀ with
      | zero => rfl
      | succ n =>
        have hpos : 1 ≤ z.countBorrowMut ℓ₀ := by rw [hc]; omega
        have hcon := Val.containsLoan_of_containsBorrowMut (Val.containsBorrowMut_iff_countBorrowMut_pos.mpr hpos)
        rw [hz] at hcon; cases hcon
    · cases hc : z.countLoanShr ℓ₀ with
      | zero => rfl
      | succ n =>
        have hpos : 1 ≤ z.countLoanShr ℓ₀ := by rw [hc]; omega
        have hcon := Val.containsLoan_of_containsLoanShr (Val.containsLoanShr_iff_countLoanShr_pos.mpr hpos)
        rw [hz] at hcon; cases hcon
    · cases hc : z.countBorrowShrRes ℓ₀ with
      | zero => rfl
      | succ n =>
        have hpos : 1 ≤ z.countBorrowShrRes ℓ₀ := by rw [hc]; omega
        have hcon := Val.containsLoan_of_containsBorrowShrRes (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr hpos)
        rw [hz] at hcon; cases hcon
  obtain ⟨hws1, hws2, hws3, hws4⟩ := hz_cnt w_src hw_src
  obtain ⟨hud1, hud2, hud3, hud4⟩ := hz_cnt u_dst hu_dst
  have h1 := IsZeroOf.iff_of_relocate_disjoint (valStepAdditive_countLoanMut ℓ₀).toHoleAdditive
    hdisj hlook_src hlook_dst hupd₁ hupd₂ huniq_src huniq_dst hws1 hud1 hlm
  have h2 := IsZeroOf.iff_of_relocate_disjoint (valStepAdditive_countBorrowMut ℓ₀).toHoleAdditive
    hdisj hlook_src hlook_dst hupd₁ hupd₂ huniq_src huniq_dst hws2 hud2 hbm
  have h3 := IsZeroOf.iff_of_relocate_disjoint (valHoleAdditive_countLoanShr ℓ₀)
    hdisj hlook_src hlook_dst hupd₁ hupd₂ huniq_src huniq_dst hws3 hud3 hls
  have h4 := IsZeroOf.iff_of_relocate_disjoint (valHoleAdditive_countBorrowShrRes ℓ₀)
    hdisj hlook_src hlook_dst hupd₁ hupd₂ huniq_src huniq_dst hws4 hud4 hbs
  rw [isZeroOf_countLoanMut_iff, isZeroOf_countLoanMut_iff] at h1
  rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at h2
  rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at h3
  rw [isZeroOf_countBorrowShrRes_iff, isZeroOf_countBorrowShrRes_iff] at h4
  rcases hv with ⟨hc_lm, hamo_bm, hn_ls, hn_bs⟩ | ⟨hc_ls, hn_lm, hn_bm⟩
  · refine Or.inl ⟨Classical.byContradiction fun hno => h1.mp hno hc_lm, ?_, h3.mpr hn_ls, h4.mpr hn_bs⟩
    rw [atMostOneBorrowMut_iff] at hamo_bm ⊢
    exact AtMostOneOf.of_relocate_disjoint (valStepAdditive_countBorrowMut ℓ₀)
      hamo_bm hdisj hlook_src hlook_dst hupd₁ hupd₂ huniq_src huniq_dst hws2 hud2 (by omega)
  · exact Or.inr ⟨Classical.byContradiction fun hno => h3.mp hno hc_ls, h1.mpr hn_lm, h2.mpr hn_bm⟩

theorem Val.containsLoan_substLoan_new (ℓ_new ℓ_old : Loan) (v : Val)
    (hc : v.containsLoan ℓ_old = Bool.true) :
    (v.substLoan ℓ_new ℓ_old).containsLoan ℓ_new = Bool.true := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => cases hc
  | loanMut ℓ _ | borrowShr ℓ | borrowRes ℓ =>
    simp only [Val.containsLoan, beq_iff_eq] at hc; subst hc
    simp [Val.substLoan, Val.containsLoan]
  | borrowMut ℓ v ih | loanShr ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | hv
    · simp [Val.substLoan, Val.containsLoan]
    · simp [Val.substLoan, Val.containsLoan, ih hv]
  | left v _ ih | right v _ ih => exact ih hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hc
    simp [Val.substLoan, Val.containsLoan, hc.imp ih₀ ih₁]

theorem Val.containsLoan_substLoan_other {ℓ_new ℓ_old ℓ : Loan}
    (hne_new : ℓ ≠ ℓ_new) (hne_old : ℓ ≠ ℓ_old) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).containsLoan ℓ = v.containsLoan ℓ := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | loanMut ℓ' _ | borrowShr ℓ' | borrowRes ℓ' =>
    simp only [Val.substLoan, Val.containsLoan]
    split
    · rename_i h; rw [eq_of_beq h]; simp [beq_false_of_ne hne_new, beq_false_of_ne hne_old]
    · rfl
  | borrowMut ℓ' v ih | loanShr ℓ' v ih =>
    simp only [Val.substLoan, Val.containsLoan, ih]
    split
    · rename_i h; rw [eq_of_beq h]; simp [beq_false_of_ne hne_new, beq_false_of_ne hne_old]
    · rfl
  | left _ _ ih | right _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ => simp [Val.substLoan, Val.containsLoan, ih₀, ih₁]

theorem State.FreshLoan.of_substLoan_new {Ω : State} {ℓ_new ℓ_old : Loan}
    (hf : (Ω.substLoan ℓ_new ℓ_old).FreshLoan ℓ_new) : Ω.FreshLoan ℓ_old := by
  rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
  · refine hf (Or.inl ⟨id, v.substLoan ℓ_new ℓ_old, by simp [hg], Val.containsLoan_substLoan_new ℓ_new ℓ_old v hc⟩)
  · simp only [RegionAbs.containsLoan, List.any_eq_true] at hc
    obtain ⟨v, hv, hvc⟩ := hc
    refine hf (Or.inr ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, ?_⟩)
    simp only [RegionAbs.substLoan, RegionAbs.containsLoan, List.any_eq_true, List.mem_map]
    exact ⟨v.substLoan ℓ_new ℓ_old, ⟨v, hv, rfl⟩, Val.containsLoan_substLoan_new ℓ_new ℓ_old v hvc⟩

theorem State.FreshLoan.of_substLoan_other {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hne_new : ℓ ≠ ℓ_new) (hne_old : ℓ ≠ ℓ_old)
    (hf : (Ω.substLoan ℓ_new ℓ_old).FreshLoan ℓ) : Ω.FreshLoan ℓ := by
  rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
  · refine hf (Or.inl ⟨id, v.substLoan ℓ_new ℓ_old, by simp [hg], ?_⟩)
    rwa [Val.containsLoan_substLoan_other hne_new hne_old]
  · simp only [RegionAbs.containsLoan, List.any_eq_true] at hc
    obtain ⟨v, hv, hvc⟩ := hc
    refine hf (Or.inr ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, ?_⟩)
    simp only [RegionAbs.substLoan, RegionAbs.containsLoan, List.any_eq_true, List.mem_map]
    refine ⟨v.substLoan ℓ_new ℓ_old, ⟨v, hv, rfl⟩, ?_⟩
    rwa [Val.containsLoan_substLoan_other hne_new hne_old]

def BorrowMutTagRel (h_m : Hole) (ℓ₀ ℓ₁ : Loan) (τ_m : Ty) (Ω_l Ω₁ : State) : Prop :=
  h_m.UniqueAbsIn Ω_l ∧
  Ω_l.FreshLoan ℓ₁ ∧
  ∃ v_m,
    Ω_l.lookup h_m = some (.borrowMut ℓ₀ v_m) ∧
    Ω_l.update h_m (.borrowMut ℓ₁ v_m) = some Ω₁ ∧
    v_m.sizeof = τ_m.sizeof ∧
    EqUpToRegions v_m.ty τ_m

theorem BorrowMutTagRel.step_pullback
    {h_m h : Hole} {ℓ₀ ℓ₁ : Loan} {τ_m : Ty} {Ω_l Ω₁ Ω'₁ : State} {u_val w_val : Val}
    (hm : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω_l Ω₁)
    (hlook : Ω₁.lookup h = some u_val)
    (hupd : Ω₁.update h w_val = some Ω'₁)
    (hnot_pref : ¬ h.IsPrefixOf h_m)
    (hsize_w : w_val.sizeof = u_val.sizeof)
    (hw_noLoan : w_val.containsLoan ℓ₁ = Bool.false)
    (hty_w : EqUpToRegions w_val.ty u_val.ty := by first | exact .refl _ | decide | assumption) :
    ∃ Ω'_l,
      Ω_l.lookup h = some u_val ∧
      Ω_l.update h w_val = some Ω'_l ∧
      BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω'_l Ω'₁ := by
  obtain ⟨huniq_m, hfresh₁, v_m, hlook_m, hupd_m, hsize_m, hty_m⟩ := hm
  have hlook_m₁ : Ω₁.lookup h_m = some (.borrowMut ℓ₁ v_m) := State.lookup_of_update hupd_m
  by_cases hp : h_m.IsPrefixOf h
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hnot_pref (Hole.isPrefixOf_refl h_m))
    · have hl := hlook
      rw [State.lookup_append hlook_m₁, Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup] at hl
      obtain ⟨w_m, hw_upd, hupd_m'₁⟩ :=
        State.update_append_inv hlook_m₁ (Hole.ValHole.prepend .borrowMut vh') hupd
      rw [Val.update_prepend] at hw_upd
      rcases Option.map_eq_some_iff.mp hw_upd with ⟨v'_m, hv_upd, rfl⟩
      have hlook_l : Ω_l.lookup (h_m.append (Hole.ValHole.prepend .borrowMut vh')) = some u_val := by
        rw [State.lookup_append hlook_m, Val.lookup_prepend]; simpa [Val.lookup] using hl
      obtain ⟨Ω'_l, hupd_m_l, hlook_m'_l⟩ := State.update_lookup_self hlook_m (.borrowMut ℓ₀ v'_m)
      have hbm_upd : (Val.borrowMut ℓ₀ v_m).update (Hole.ValHole.prepend .borrowMut vh') w_val =
          some (.borrowMut ℓ₀ v'_m) := by
        rw [Val.update_prepend]; simp [hv_upd]
      have hupd_l : Ω_l.update (h_m.append (Hole.ValHole.prepend .borrowMut vh')) w_val = some Ω'_l := by
        rw [State.update_append hlook_m _ hbm_upd]; exact hupd_m_l
      have hupd_m_to_1 : Ω'_l.update h_m (.borrowMut ℓ₁ v'_m) = some Ω'₁ :=
        (State.update_idem hupd_m_l _).trans ((State.update_idem hupd_m _).symm.trans hupd_m'₁)
      exact ⟨Ω'_l, hlook_l, hupd_l, huniq_m.of_update hupd_l,
        State.FreshLoan.of_update hfresh₁ hupd_l hw_noLoan, v'_m, hlook_m'_l, hupd_m_to_1,
        by rw [Val.update_sizeof_eq hl hv_upd hsize_w, hsize_m],
        (Val.eqUpToRegions_ty_of_update hl hv_upd hty_w).trans hty_m⟩
  · have hdisj : h_m.Disjoint h := ⟨hp, hnot_pref⟩
    have hlook_l : Ω_l.lookup h = some u_val := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_m] at hlook
    obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l w_val
    obtain ⟨Ω'_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_m hupd_l
    rw [hupd] at hc₁; injection hc₁ with heq; subst heq
    have hlook_m'_l : Ω'_l.lookup h_m = some (.borrowMut ℓ₀ v_m) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd_l, hlook_m]
    exact ⟨Ω'_l, hlook_l, hupd_l, huniq_m.of_update hupd_l,
      State.FreshLoan.of_update hfresh₁ hupd_l hw_noLoan, v_m, hlook_m'_l, hc₂, hsize_m, hty_m⟩

theorem BorrowMutTagRel.freshLoan {h_m : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_m : Ty} {Ω_l Ω₁ : State}
    (hm : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω_l Ω₁) (hne₀ : ℓ ≠ ℓ₀) (hf₁ : Ω₁.FreshLoan ℓ) :
    Ω_l.FreshLoan ℓ := by
  obtain ⟨huniq_m, _, v_m, hlook_m, hupd_m, _, _⟩ := hm
  have hv_m : v_m.containsLoan ℓ = Bool.false := by
    have hlook_step : Ω₁.lookup (.step h_m .borrowMut) = some v_m := by
      simp [State.lookup, State.lookup_of_update hupd_m]
    exact hf₁.containsLoan_false_of_lookup hlook_step
  exact State.FreshLoan.of_lookup_false_update hlook_m hupd_m
    (by simp [Val.containsLoan, beq_false_of_ne hne₀, hv_m])
    (Hole.uniqueAbsIn_iff_countP.mp huniq_m) hf₁



theorem StateRelMEnv.preserves_noMixedLoans {m : Nat} {S_l S_r : EnvState}
    (h : StateRelMEnv m S_l S_r) (hno : S_l.Ω.NoMixedLoans) : S_r.Ω.NoMixedLoans :=
  let ⟨_, hh⟩ := h.to_stateRelEnv.exists_hllc (.val (.lit .unit))
  hh.preserves_noMixedLoans hno

/-- A reflexive or single-step reorganization ending a shared or reserved borrow
    at a hole outside region abstractions and borrowed values. -/
def IsZeroOrOneEndSharedReservedBorrow (Ω Ω' : State) : Prop :=
  Ω' = Ω ∨
  ∃ (h h_loan : Hole) (ℓ : Loan) (v v' : Val),
    Ω.lookup h = some v ∧
    (∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b) ∧
    h.insideBorrowedValue = Bool.false ∧
    h.insideAbs = Bool.false ∧
    Ω.lookup h_loan = some (.loanShr ℓ v') ∧
    Ω.update h (.bot v.ty) = some Ω'

theorem IsZeroOrOneEndSharedReservedBorrow.toReorgEnv {S : EnvState} {Ω' : State}
    (h : IsZeroOrOneEndSharedReservedBorrow S.Ω Ω') :
    ReorgEnv .llbcPlus S (S.stepTo Ω' S.ρ) := by
  rcases h with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
  · cases S; exact .none
  · exact .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd

theorem endSharedReservedBorrow_comm_abs_only {m : Nat} {S_l S_r : EnvState} {Ω'_r : State}
    {h : Hole} {ℓ : Loan} {v : Val}
    (hlook : S_r.lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hloan_l : ∃ h_loan_l v'_l, S_l.Ω.lookup h_loan_l = some (.loanShr ℓ v'_l))
    (hupd : S_r.Ω.update h (.bot v.ty) = some Ω'_r)
    (henv : S_r.Ω.env = S_l.Ω.env)
    (hstep : ∀ Ω'_r : State, StateRelMEnv m
      (S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } S_l.ρ)
      (S_r.stepTo { Ω'_r with abs := S_r.Ω.abs } S_r.ρ)) :
    ∃ Ω'_l, IsZeroOrOneEndSharedReservedBorrow S_l.Ω Ω'_l ∧
      StateRelMEnv m (S_l.stepTo Ω'_l S_l.ρ) (S_r.stepTo Ω'_r S_r.ρ) := by
  have hlook_l : S_l.Ω.lookup h = some v := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs]; exact hlook
  obtain ⟨h_loan_l, v'_l, hloan_l⟩ := hloan_l
  obtain ⟨hupd_l, habs_eq⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd
  have hrel_step := hstep Ω'_r
  rw [State.with_abs_eq_self habs_eq.symm] at hrel_step
  exact ⟨{ Ω'_r with abs := S_l.Ω.abs },
    Or.inr ⟨h, h_loan_l, ℓ, v, v'_l, hlook_l, hv, hnotInBor, hnotInAbs, hloan_l, hupd_l⟩,
    hrel_step⟩

theorem State.lookup_of_removeAbs {Ω : State} {absId : AbsId} {h : Hole} {w : Val}
    (hlook : (Ω.removeAbs absId).lookup h = some w) :
    Ω.lookup h = some w := by
  have hne : h.root.absId? ≠ some absId := by
    intro heq
    induction h generalizing w with
    | id i => simp [Hole.root, HoleRoot.absId?] at heq
    | abs a idx =>
      simp only [Hole.root, HoleRoot.absId?, Option.some.injEq] at heq
      subst heq
      simp only [State.lookup, State.findAbs?_removeAbs_self] at hlook
      cases hlook
    | step h₀ δ ih =>
      cases δ <;> simp only [State.lookup] at hlook <;>
        (split at hlook <;> try contradiction
         exact ih ‹_› heq)
  rwa [← State.lookup_removeAbs_ne_root Ω hne]

theorem State.findAbs?_removeAbs_imp {Ω : State} {remId absId : AbsId} {A : RegionAbs}
    (hfind : (Ω.removeAbs remId).findAbs? absId = some A) :
    Ω.findAbs? absId = some A := by
  by_cases heq : absId = remId
  · subst heq
    rw [State.findAbs?_removeAbs_self] at hfind
    cases hfind
  · rwa [State.findAbs?_removeAbs_ne Ω heq] at hfind

theorem State.exists_lookup_of_mem_abs {Ω : State} {A : RegionAbs} {v₀ u : Val} {vh : ValHole}
    (hA : Ω.findAbs? A.absId = some A)
    (hmem : v₀ ∈ A.vals)
    (hsub : v₀.lookup vh = some u) :
    ∃ h_l, Ω.lookup h_l = some u := by
  obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hmem
  have hget? : A.vals[idx]? = some v₀ := by simp [hlt, hget]
  have hroot : Ω.lookup (.abs A.absId idx) = some v₀ := by
    simp [State.lookup, hA, hget?]
  exact ⟨(Hole.abs A.absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

theorem ToAbs.exists_lookup_loanShr {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) {A : RegionAbs} {u₀ : Val} {vh : ValHole} {ℓ : Loan} {w : Val}
    (hA : A ∈ As) (hu₀ : u₀ ∈ A.vals)
    (hsub : u₀.lookup vh = some (.loanShr ℓ w)) :
    ∃ vh', v.lookup vh' = some (.loanShr ℓ w) := by
  induction hto generalizing A u₀ vh with
  | empty _ =>
    nomatch hA
  | plain _ _ hplain =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    have hcon := Val.containsLoan_of_lookup hsub (by simp [Val.containsLoan] : (Val.loanShr ℓ w).containsLoan ℓ = Bool.true)
    rw [Val.containsLoan_false_of_hasNoLoansOrBorrows (Val.hasNoLoansOrBorrows_of_isPlainVal' hplain) ℓ] at hcon
    cases hcon
  | sumLeft _ ih =>
    obtain ⟨vh', hvh'⟩ := ih hA hu₀ hsub
    exact ⟨Hole.ValHole.prepend .left vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
  | sumRight _ ih =>
    obtain ⟨vh', hvh'⟩ := ih hA hu₀ hsub
    exact ⟨Hole.ValHole.prepend .right vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
  | pair _ _ _ ihl ihr =>
    rcases List.mem_append.mp hA with hAl | hAr
    · obtain ⟨vh', hvh'⟩ := ihl hAl hu₀ hsub
      exact ⟨Hole.ValHole.prepend .fst vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
    · obtain ⟨vh', hvh'⟩ := ihr hAr hu₀ hsub
      exact ⟨Hole.ValHole.prepend .snd vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
  | sharedBorrow _ _ ℓ' _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ') hsub
    cases hEq
  | sharedLoan _ _ _ _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    exact ⟨vh, hsub⟩
  | mutLoan _ _ ℓ' _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ') hsub
    cases hEq
  | @mutBorrow ℓ' v_in As_in _ _ τ _ _ _ _ _ ih =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_cons, List.mem_flatMap] at hu₀
    rcases hu₀ with rfl | ⟨A_in, hA_in, hu_in⟩
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hsub
      · rw [Val.lookup_prepend] at hsub
        cases δ₀ <;> simp [Val.lookup] at hsub
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ) hsub
        cases hEq
    · obtain ⟨vh', hvh'⟩ := ih hA_in hu_in hsub
      exact ⟨Hole.ValHole.prepend .borrowMut vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩

theorem Val.outerLoanShr?_of_update_prepend
    {v u' v' : Val} {δ₀ : ValStep} {vh : ValHole}
    (hupd : v.update (Hole.ValHole.prepend δ₀ vh) u' = some v') :
    v'.outerLoanShr? = v.outerLoanShr? := by
  induction vh generalizing u' v' with
  | here =>
    cases δ₀ <;> simp only [Hole.ValHole.prepend, Val.update, Val.lookup] at hupd <;>
      split at hupd <;> try contradiction
    all_goals rename_i hm; cases hm; simp only [Option.some.injEq] at hupd; subst hupd; rfl
  | step vh δ ih =>
    cases δ <;> simp only [Hole.ValHole.prepend, Val.update] at hupd <;>
      split at hupd <;> try contradiction
    all_goals exact ih hupd

theorem State.exists_lookup_loanShr_of_update_loanShr
    {Ω Ω' : State} {h_l h_t : Hole} {ℓ₀ ℓ : Loan} {u₀ v_t : Val}
    (hlook_l0 : Ω.lookup h_l = some (.loanShr ℓ₀ u₀))
    (hlook_t : Ω.lookup h_t = some v_t)
    (hupd : Ω.update h_t (.loanShr ℓ v_t) = some Ω') :
    ∃ h_l' u₀', Ω'.lookup h_l' = some (.loanShr ℓ₀ u₀') := by
  by_cases hp : h_t.IsPrefixOf h_l
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hstep : Ω'.lookup (h_t.step .loanShr) = some v_t := by
      simp [State.lookup, State.lookup_of_update hupd]
    refine ⟨(h_t.step .loanShr).append vh, u₀, ?_⟩
    rw [State.lookup_append hstep vh, ← State.lookup_append hlook_t vh, hlook_l0]
  · by_cases hp' : h_l.IsPrefixOf h_t
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · exact False.elim (hp (Hole.isPrefixOf_refl _))
      · obtain ⟨z, hz_upd, hΩ_upd⟩ := State.update_append_inv hlook_l0 (Hole.ValHole.prepend δ₀ vh') hupd
        have hout := Val.outerLoanShr?_of_update_prepend hz_upd
        cases z with
        | loanShr ℓ' u' =>
          simp only [Val.outerLoanShr?, Option.some.injEq] at hout; subst hout
          exact ⟨h_l, u', State.lookup_of_update hΩ_upd⟩
        | _ => simp [Val.outerLoanShr?] at hout
    · have hdisj : h_t.Disjoint h_l := ⟨hp, hp'⟩
      exact ⟨h_l, u₀, by rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l0]⟩

theorem State.exists_loanShr_of_updateAbsVals_clearValue
    {Ω : State} {A : RegionAbs} {v : Val} {pre suf : List Val}
    (hA : Ω.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [v] ++ suf)
    {h_r : Hole} {ℓ : Loan} {w : Val}
    (hloan_r : (Ω.updateAbsVals A.absId (pre ++ suf)).lookup h_r = some (.loanShr ℓ w)) :
    ∃ h_l, Ω.lookup h_l = some (.loanShr ℓ w) := by
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · by_cases heq : absId = A.absId
    · subst heq
      rw [State.findAbs?_updateAbsVals_self hA] at hfind
      injection hfind with hEq; subst hEq
      have hmem' : v₀ ∈ pre ++ suf := List.mem_of_getElem? hget
      have hmem : v₀ ∈ A.vals := by
        rw [hvals]
        simp only [List.mem_append] at hmem' ⊢
        rcases hmem' with h | h <;> simp [h]
      exact State.exists_lookup_of_mem_abs hA hmem hsub
    · rw [State.findAbs?_updateAbsVals_ne Ω heq] at hfind
      have hroot : Ω.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

end LeanDev.LLBCSharp
