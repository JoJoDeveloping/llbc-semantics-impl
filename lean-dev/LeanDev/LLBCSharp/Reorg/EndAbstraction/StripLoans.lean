import LeanDev.LLBCSharp.Reorg.EndShrResBorrow
import LeanDev.LLBCSharp.Reorg.ActivateReserved
import LeanDev.LLBCSharp.Reborrow.Sync

namespace LeanDev.LLBCSharp

theorem ReleaseAbsVals.snoc_sharedBorrow {Ω Ω' : State} {vs : List Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
    (hrel : ReleaseAbsVals Ω vs Ω') (hfresh : Ω' (.unnamed u) = Option.none) :
    ReleaseAbsVals Ω (vs ++ [.borrowShr ℓ τ]) (Ω'.set (.unnamed u) (.borrowShr ℓ τ)) := by
  induction hrel with
  | nil _ => exact .sharedBorrow hfresh (.nil _)
  | plain hp _ ih => exact .plain hp (ih hfresh)
  | sharedBorrow hf _ ih => exact .sharedBorrow hf (ih hfresh)
  | mutBorrow hfa hfs _ hsize hty hv' ih => exact .mutBorrow hfa hfs (ih hfresh) hsize hty hv'

alias ReleaseAbsVals.snoc_sharedBorrow_local := ReleaseAbsVals.snoc_sharedBorrow

theorem ReleaseAbsVals.containsLoanMut_false {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {w : Val} (hw : w ∈ vs) (ℓ : Loan) :
    w.containsLoanMut ℓ = Bool.false := by
  induction hrel with
  | nil _ => nomatch hw
  | plain hp _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Val.containsLoanMut_false_of_hasNoLoansOrBorrows hp ℓ
    · exact ih hw'
  | sharedBorrow _ _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · rfl
    · exact ih hw'
  | mutBorrow _ _ _ _ _ hv' ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Val.containsLoanMut_false_of_hasNoLoansOrBorrows
        (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv') ℓ
    · exact ih hw'

alias ReleaseAbsVals.containsLoanMut_false_of_mem := ReleaseAbsVals.containsLoanMut_false

theorem ReleaseAbsVals.not_lookup_loanShr {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {w : Val} (hw : w ∈ vs) {vh : ValHole} {ℓ : Loan} {v : Val}
    (hlook : w.lookup vh = some (.loanShr ℓ v)) : False := by
  induction hrel with
  | nil _ => nomatch hw
  | plain hp _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
      rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon
    · exact ih hw'
  | sharedBorrow _ _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr _) hlook; cases hEq
    · exact ih hw'
  | mutBorrow _ _ _ _ _ hp ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Val.lookup] at hlook
      · rw [Val.lookup_prepend] at hlook
        cases δ <;> simp [Val.lookup] at hlook
        have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
        rw [Val.containsLoan_false_of_hasNoLoansOrBorrows
          (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hp) ℓ] at hcon; cases hcon
    · exact ih hw'

theorem Hole.root_absId?_ne_some_of_lookup_loanShr
    {Ω : State} {a : AbsId} {A : RegionAbs} {h : Hole} {ℓ : Loan} {v : Val} {Ω' : State}
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hA : Ω.findAbs? a = some A)
    (hrel : ReleaseAbsVals (Ω.removeAbs a) A.vals Ω') :
    h.root.absId? ≠ some a := by
  intro heq
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i => rw [hr] at heq; simp [HoleRoot.absId?] at heq
  | abs absId idx =>
    rw [hr] at heq h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at heq
    rw [heq, Hole.ofRoot] at h_eq; rw [h_eq] at hlook
    cases hlook₀ : Ω.lookup (.abs a idx) with
    | none => rw [State.lookup_append_none hlook₀] at hlook; contradiction
    | some w =>
      rw [State.lookup_append hlook₀] at hlook
      simp only [State.lookup, hA] at hlook₀
      exact hrel.not_lookup_loanShr (List.mem_of_getElem? hlook₀) hlook

alias Hole.root_absId?_ne_some_of_lookup_loanShr' := Hole.root_absId?_ne_some_of_lookup_loanShr


/-- A single `Reorg.endAbstraction` step ending abstraction `a`. -/
inductive IsEndAbstractionAt (a : AbsId) : State → State → Prop where
  | step {Ω Ω' : State} {A : RegionAbs}
      (hA : Ω.findAbs? A.absId = some A)
      (hrel : ReleaseAbsVals (Ω.removeAbs A.absId) A.vals Ω')
      (huniq : Ω.UniqueAbsAt A.absId)
      (hId : A.absId = a := by first | rfl | assumption | symm; assumption) :
      IsEndAbstractionAt a Ω Ω'

/-- A zero or one `Reorg.endAbstraction` step. -/
inductive IsEndAbstractionSeq : State → State → Prop where
  | refl (Ω : State) : IsEndAbstractionSeq Ω Ω
  | step {Ω Ω' : State} {A : RegionAbs}
      (hA : Ω.findAbs? A.absId = some A)
      (hrel : ReleaseAbsVals (Ω.removeAbs A.absId) A.vals Ω')
      (huniq : Ω.UniqueAbsAt A.absId) :
      IsEndAbstractionSeq Ω Ω'

theorem IsEndAbstractionAt.toSeq {a : AbsId} {Ω Ω' : State}
    (h : IsEndAbstractionAt a Ω Ω') : IsEndAbstractionSeq Ω Ω' := by
  cases h with
  | step hA hrel huniq _ => exact .step hA hrel huniq

theorem IsEndAbstractionAt.toReorg {a : AbsId} {Ω Ω' : State}
    (h : IsEndAbstractionAt a Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  cases h with
  | step hA hrel huniq _ => exact .endAbstraction (Or.inl rfl) hA hrel huniq

theorem StateRelM.trans₀ {Ω₀ Ω₁ Ω₂ : State}
    (h₁ : StateRelM 0 Ω₀ Ω₁) (h₂ : StateRelM 0 Ω₁ Ω₂) : StateRelM 0 Ω₀ Ω₂ :=
  h₁.trans h₂

theorem StateRelM.of_set_bot {Ω : State} {u : Unnamed} {τ : Ty}
    (hfresh : Ω (.unnamed u) = Option.none) :
    StateRelM 0 (Ω.set (.unnamed u) (.bot τ)) Ω := by
  have hstep := StateRelM.toAbs (Ω_l := Ω.set (.unnamed u) (.bot τ)) (u := u) (As := [])
    (Ω.set_self (.unnamed u) (.bot τ)) (ToAbs.empty rfl) (by simp) (by simp)
  have hEq : ((Ω.set (.unnamed u) (.bot τ)).erase (.unnamed u)).pushAbsList [] = Ω := by
    rw [State.erase_set_of_none hfresh]; simp [State.pushAbsList]
  rwa [hEq] at hstep

theorem StateRelM.rename_unnamed {Ω : State} {u₁ u₂ : Unnamed} {v : Val}
    (hu₁ : Ω (.unnamed u₁) = Option.none) (hu₂ : Ω (.unnamed u₂) = Option.none)
    (hnoOuter : v.hasOuterLoan = Bool.false) :
    StateRelM 0 (Ω.set (.unnamed u₁) v) (Ω.set (.unnamed u₂) v) := by
  by_cases heq : u₁ = u₂
  · subst heq; exact .refl _
  · cases hb : v.isBot with
    | true =>
      cases v <;> simp [Val.isBot] at hb
      exact (StateRelM.of_set_bot hu₁).trans₀ (StateRelM.anonValue hu₂ rfl)
    | false =>
      have hne : Ident.unnamed u₁ ≠ .unnamed u₂ := fun h => heq (Ident.unnamed.inj h)
      let τ := v.ty
      have hlook₁ : (Ω.set (.unnamed u₁) v).lookup (.id (.unnamed u₁)) = some v :=
        Ω.set_self (.unnamed u₁) v
      have hupd₁ : (Ω.set (.unnamed u₁) v).update (.id (.unnamed u₁)) (.bot τ) =
          some (Ω.set (.unnamed u₁) (.bot τ)) := by
        simp [State.update, State.set_set_self]
      have hfresh₂ : (Ω.set (.unnamed u₁) (.bot τ)) (.unnamed u₂) = Option.none := by
        rw [State.set_ne _ _ hne.symm, hu₂]
      have hstep₁ : StateRelM 0 (Ω.set (.unnamed u₁) v)
          ((Ω.set (.unnamed u₁) (.bot τ)).set (.unnamed u₂) v) :=
        .moveValue hlook₁ hnoOuter rfl rfl hupd₁ hfresh₂ (Val.sizeof_ty v).symm hb
          (eqUpToRegions_stateValTy_iff.mpr (.refl _))
      have hcomm : (Ω.set (.unnamed u₁) (.bot τ)).set (.unnamed u₂) v =
          (Ω.set (.unnamed u₂) v).set (.unnamed u₁) (.bot τ) := by
        refine State.ext (fun id' => ?_) rfl
        simp only [State.set_apply]
        by_cases h₁ : id' = .unnamed u₁
        · subst h₁; simp [heq]
        · simp [h₁]
      have hfresh₁' : (Ω.set (.unnamed u₂) v) (.unnamed u₁) = Option.none := by
        rw [State.set_ne _ _ hne, hu₁]
      rw [hcomm] at hstep₁
      exact hstep₁.trans₀ (StateRelM.of_set_bot hfresh₁')

theorem StateRelM.rename_mutBorrow_sym {Ω : State} {u : Unnamed} {ℓ : Loan} {σ₁ σ₂ : SymId} {τ : Ty}
    (hfresh : (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₁ τ))).FreshSym σ₂) :
    StateRelM 0 (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₁ τ)))
      (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₂ τ))) := by
  have hlook : (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₁ τ))).lookup
      (.step (.id (.unnamed u)) .borrowMut) = some (.sym σ₁ τ) := by
    simp [State.lookup]
  have hupd : (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₁ τ))).update
      (.step (.id (.unnamed u)) .borrowMut) (.sym σ₂ τ) =
      some (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₂ τ))) := by
    simp [State.update, State.lookup, State.set_set_self]
  exact .toSymbolic hlook rfl hfresh hupd rfl

theorem StateRelM.move_unnamed_to_unnamed {Ω : State} {u_src u_dst : Unnamed} {w : Val}
    (hlook : Ω (.unnamed u_src) = some w) (hnoOuter : w.hasOuterLoan = Bool.false)
    (hne : u_src ≠ u_dst) (hfresh : Ω (.unnamed u_dst) = Option.none) :
    StateRelM 0 Ω ((Ω.erase (.unnamed u_src)).set (.unnamed u_dst) w) := by
  have hne_id : Ident.unnamed u_dst ≠ Ident.unnamed u_src := fun h => hne (Ident.unnamed.inj h).symm
  have hu₁ : (Ω.erase (.unnamed u_src)) (.unnamed u_src) = Option.none := Ω.erase_self _
  have hu₂ : (Ω.erase (.unnamed u_src)) (.unnamed u_dst) = Option.none := by
    rw [State.erase_ne Ω hne_id, hfresh]
  have hset : (Ω.erase (.unnamed u_src)).set (.unnamed u_src) w = Ω := State.set_erase_of_eq hlook
  simpa only [hset] using StateRelM.rename_unnamed hu₁ hu₂ hnoOuter

theorem StateRelM.toSymbolic_of_freshOutsideHole {Ω_l Ω_r : State} {h : Hole}
    {w : Val} {σ : SymId} {τ : Ty}
    (hlook : Ω_l.lookup h = some w) (hplain : w.isPlainVal = Bool.true)
    (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
    (hsize : w.sizeof = τ.sizeof) (hty : w.ty = τ) (huniq : h.UniqueAbsIn Ω_l)
    (hfreshOut : ∀ w', w'.containsSym σ = Bool.false → ∀ Ω', Ω_l.update h w' = some Ω' → Ω'.FreshSym σ) :
    StateRelM 0 Ω_l Ω_r := by
  obtain ⟨σ_tmp, hgt, hfresh_tmp⟩ := Ω_l.exists_fresh_sym_gt σ
  have hne : σ ≠ σ_tmp := Nat.ne_of_lt hgt
  obtain ⟨Ω_tmp, hupd_tmp, hlook_tmp⟩ := State.update_lookup_self hlook (.sym σ_tmp τ)
  have hstep₁ : StateRelM 0 Ω_l Ω_tmp :=
    .toSymbolic hlook hplain hfresh_tmp hupd_tmp hsize hty huniq
  have hfresh_σ : Ω_tmp.FreshSym σ :=
    hfreshOut (.sym σ_tmp τ) (by simp [Val.containsSym, hne]) Ω_tmp hupd_tmp
  have hupd_r : Ω_tmp.update h (.sym σ τ) = some Ω_r :=
    (State.update_idem hupd_tmp (.sym σ τ)).trans hupd
  exact hstep₁.trans₀ (.toSymbolic hlook_tmp rfl hfresh_σ hupd_r rfl rfl (huniq.of_update hupd_tmp))

theorem ReleaseAbsVals.exists_min_rel_m {Ω Ω' : State} {vs : List Val}
    (h : ReleaseAbsVals Ω vs Ω') (bound : Nat) :
    ∃ Ω'_min, ReleaseAbsValsMin bound Ω vs Ω'_min ∧ StateRelM 0 Ω'_min Ω' := by
  induction h generalizing bound with
  | nil Ω₀ => exact ⟨Ω₀, .nil Ω₀, .refl Ω₀⟩
  | plain hplain _ ih =>
    obtain ⟨Ω'_min, hmin, hrel⟩ := ih bound
    exact ⟨Ω'_min, .plain hplain hmin, hrel⟩
  | @sharedBorrow Ω₀ Ω₁ ℓ τ vs u hfresh _ ih =>
    obtain ⟨u', hu', hfresh_u'⟩ := Ω₀.exists_fresh_unnamed_gt (max bound u)
    have hbound_lt_u' : bound < u' := Nat.lt_of_le_of_lt (Nat.le_max_left bound u) hu'
    have hu_lt_u' : u < u' := Nat.lt_of_le_of_lt (Nat.le_max_right bound u) hu'
    have hne_u : Ident.unnamed u' ≠ .unnamed u := fun e => Nat.ne_of_gt hu_lt_u' (Ident.unnamed.inj e)
    obtain ⟨Ω'_min₀, hmin₀, hrel₀⟩ := ih u'
    let Ω_base := Ω'_min₀.erase (.unnamed u)
    have hmin_erased : ReleaseAbsValsMin u' Ω₀ vs Ω_base := by
      have h := hmin₀.erase_comm (id := .unnamed u) (Nat.le_of_lt hu_lt_u')
      rwa [State.erase_set_of_none hfresh] at h
    have hmin_step : ReleaseAbsValsMin bound Ω₀ (.borrowShr ℓ τ :: vs)
        (Ω_base.set (.unnamed u') (.borrowShr ℓ τ)) :=
      .sharedBorrow hbound_lt_u' hfresh_u'
        ((hmin_erased.set_comm (id := .unnamed u') (v₀ := .borrowShr ℓ τ)
          (Nat.le_refl u') (Nat.zero_le u')).mono (Nat.le_of_lt hbound_lt_u'))
    have hbase_u : Ω_base (.unnamed u) = Option.none := Ω'_min₀.erase_self (.unnamed u)
    have hbase_u' : Ω_base (.unnamed u') = Option.none := by
      rw [State.erase_ne Ω'_min₀ hne_u, hmin₀.apply_le_bound (id := .unnamed u') (Nat.le_refl u'),
          State.set_ne Ω₀ _ hne_u, hfresh_u']
    have hset_base_u : Ω_base.set (.unnamed u) (.borrowShr ℓ τ) = Ω'_min₀ := by
      apply State.set_erase_of_eq
      rw [hmin₀.apply_le_bound (id := .unnamed u) (Nat.le_of_lt hu_lt_u'), State.set_self]
    have hrel_rename : StateRelM 0 (Ω_base.set (.unnamed u') (.borrowShr ℓ τ)) Ω'_min₀ := by
      rw [← hset_base_u]; exact StateRelM.rename_unnamed hbase_u' hbase_u rfl
    exact ⟨Ω_base.set (.unnamed u') (.borrowShr ℓ τ), hmin_step, hrel_rename.trans₀ hrel₀⟩
  | @mutBorrow Ω₀ Ω₁ ℓ v' vs u σ τ hfreshAnon hfreshSym _ hsize hty hv' ih =>
    obtain ⟨u', hu', hfresh_u'⟩ := Ω₀.exists_fresh_unnamed_gt (max bound u)
    obtain ⟨σ', hσ', hfresh_σ'⟩ := Ω₀.exists_fresh_sym_gt (max bound σ)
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
    have hne_u : Ident.unnamed u' ≠ .unnamed u := fun e => Nat.ne_of_gt hu_lt_u' (Ident.unnamed.inj e)
    obtain ⟨Ω'_min₀, hmin₀, hrel₀⟩ := ih b₁
    let Ω_base := Ω'_min₀.erase (.unnamed u)
    have hmin_erased : ReleaseAbsValsMin b₁ Ω₀ vs Ω_base := by
      have h := hmin₀.erase_comm (id := .unnamed u) hu_le_b₁
      rwa [State.erase_set_of_none hfreshAnon] at h
    have hmin_step : ReleaseAbsValsMin bound Ω₀ (.borrowMut ℓ v' :: vs)
        (Ω_base.set (.unnamed u') (.borrowMut ℓ (.sym σ' τ))) :=
      .mutBorrow hbound_lt_u' hbound_lt_σ' hfresh_u' hfresh_σ'
        ((hmin_erased.set_comm (id := .unnamed u') (v₀ := .borrowMut ℓ (.sym σ' τ))
          hu'_le_b₁ hσ'_le_b₁).mono hbound_le_b₁) hsize hty hv'
    have hbase_u : Ω_base (.unnamed u) = Option.none := Ω'_min₀.erase_self (.unnamed u)
    have hbase_u' : Ω_base (.unnamed u') = Option.none := by
      rw [State.erase_ne Ω'_min₀ hne_u, hmin₀.apply_le_bound (id := .unnamed u') hu'_le_b₁,
          State.set_ne Ω₀ _ hne_u, hfresh_u']
    have hset_base_u : Ω_base.set (.unnamed u) (.borrowMut ℓ (.sym σ τ)) = Ω'_min₀ := by
      apply State.set_erase_of_eq
      rw [hmin₀.apply_le_bound (id := .unnamed u) hu_le_b₁, State.set_self]
    have hrel_u : StateRelM 0 (Ω_base.set (.unnamed u') (.borrowMut ℓ (.sym σ' τ)))
        (Ω_base.set (.unnamed u) (.borrowMut ℓ (.sym σ' τ))) :=
      StateRelM.rename_unnamed hbase_u' hbase_u rfl
    have hfresh_σ_set : (Ω_base.set (.unnamed u) (.borrowMut ℓ (.sym σ' τ))).FreshSym σ := by
      have hne_σ : (σ == σ') = Bool.false := beq_false_of_ne (Nat.ne_of_lt hσ_lt_σ')
      exact State.FreshSym.of_update (h := .id (.unnamed u))
        (hmin_erased.containsSym_false_le_bound hσ_le_b₁ hfreshSym) rfl
        (by simp [Val.containsSym, hne_σ])
    have hrel_σ : StateRelM 0 (Ω_base.set (.unnamed u) (.borrowMut ℓ (.sym σ' τ))) Ω'_min₀ := by
      rw [← hset_base_u]; exact StateRelM.rename_mutBorrow_sym hfresh_σ_set
    exact ⟨Ω_base.set (.unnamed u') (.borrowMut ℓ (.sym σ' τ)),
      hmin_step, hrel_u.trans₀ (hrel_σ.trans₀ hrel₀)⟩

theorem IsEndAbstractionSeq.toReorg {Ω Ω' : State}
    (h : IsEndAbstractionSeq Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  induction h with
  | refl => exact .none _
  | step hA hrel huniq => exact .endAbstraction (Or.inl rfl) hA hrel huniq

theorem ReleaseAbsValsMin.set_some_comm {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {id : Ident} {w₁ w₂ : Val}
    (hrel : ReleaseAbsValsMin bound (Ω.set id w₁) vs Ω')
    (hsym : ∀ σ, w₂.containsSym σ = w₁.containsSym σ) :
    ReleaseAbsValsMin bound (Ω.set id w₂) vs (Ω'.set id w₂) ∧ Ω' id = some w₁ := by
  generalize hΩ₀ : Ω.set id w₁ = Ω₀ at hrel
  induction hrel generalizing Ω with
  | nil _ =>
    subst hΩ₀
    rw [State.set_set_self]
    exact ⟨.nil _, State.set_self _ _ _⟩
  | plain hplain _ ih =>
    obtain ⟨hrel₂, hget⟩ := ih hΩ₀
    exact ⟨.plain hplain hrel₂, hget⟩
  | @sharedBorrow _ _ ℓ τ _ u hgt hfresh _ ih =>
    subst hΩ₀
    have hne : id ≠ .unnamed u := fun e => by
      rw [← e, State.set_self] at hfresh; cases hfresh
    have hfresh₂ : (Ω.set id w₂) (.unnamed u) = none := by
      rw [State.set_ne _ _ hne.symm]
      rwa [State.set_ne _ _ hne.symm] at hfresh
    obtain ⟨hrel₂, hget⟩ := ih (State.set_comm_of_ne Ω hne w₁ (.borrowShr ℓ τ)).symm
    rw [← State.set_comm_of_ne Ω hne w₂ (.borrowShr ℓ τ)] at hrel₂
    exact ⟨.sharedBorrow hgt hfresh₂ hrel₂, hget⟩
  | @mutBorrow _ _ ℓ v' _ u σ τ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize hty hv' ih =>
    subst hΩ₀
    have hne : id ≠ .unnamed u := fun e => by
      rw [← e, State.set_self] at hfreshAnon; cases hfreshAnon
    have hfreshAnon₂ : (Ω.set id w₂) (.unnamed u) = none := by
      rw [State.set_ne _ _ hne.symm]
      rwa [State.set_ne _ _ hne.symm] at hfreshAnon
    have hfreshSym₂ : (Ω.set id w₂).FreshSym σ :=
      State.FreshSym.set_eq_of_containsSym_eq hsym hfreshSym
    obtain ⟨hrel₂, hget⟩ := ih (State.set_comm_of_ne Ω hne w₁ (.borrowMut ℓ (.sym σ τ))).symm
    rw [← State.set_comm_of_ne Ω hne w₂ (.borrowMut ℓ (.sym σ τ))] at hrel₂
    exact ⟨.mutBorrow hgtAnon hgtSym hfreshAnon₂ hfreshSym₂ hrel₂ hsize hty hv', hget⟩

theorem ReleaseAbsVals.valHole_eq_here_of_lookup_borrowMut {Ω₀ Ω' : State}
    {vs : List Val} {w : Val} {vh : ValHole} {ℓ : Loan} {v : Val}
    (hrel : ReleaseAbsVals Ω₀ vs Ω')
    (hw : w ∈ vs)
    (hlook : w.lookup vh = some (.borrowMut ℓ v)) :
    vh = .here := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hw
  have hperm : (w :: (pre ++ suf)).Perm (pre ++ w :: suf) := List.perm_middle.symm
  have hrel' := hrel.of_perm hperm
  cases hrel' with
  | plain hp _ =>
    exact False.elim (Val.not_lookup_borrowMut_of_hasNoLoansOrBorrows hp hlook)
  | sharedBorrow _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
  | mutBorrow _ _ _ _ _ hv' =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · rfl
    · rw [Val.lookup_prepend] at hlook
      cases δ <;> simp [Val.lookup] at hlook
      exact False.elim (Val.not_lookup_borrowMut_of_hasNoLoansOrBorrows
        (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv') hlook)

theorem ReleaseAbsValsMin.of_set_borrowMut {bound : Nat} {Ω₀ Ω₁' : State}
    {vals : List Val} {idx : Nat} {ℓ₀ ℓ₁ : Loan} {v : Val}
    (hget : vals[idx]? = some (.borrowMut ℓ₀ v))
    (hmin : ReleaseAbsValsMin bound Ω₀ (vals.set idx (.borrowMut ℓ₁ v)) Ω₁') :
    ∃ Ω₀' u' σ' τ',
      ReleaseAbsValsMin bound Ω₀ vals Ω₀' ∧
      Ω₀'.lookup (.id (.unnamed u')) = some (.borrowMut ℓ₀ (.sym σ' τ')) ∧
      Ω₀'.update (.id (.unnamed u')) (.borrowMut ℓ₁ (.sym σ' τ')) = some Ω₁' ∧
      v.sizeof = τ'.sizeof ∧
      v.ty = τ' := by
  induction vals generalizing idx Ω₀ with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.set_cons_zero] at hmin
      cases hmin with
      | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
      | @mutBorrow _ _ _ _ _ u' σ' τ' hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        obtain ⟨hrest₀, hget₁'⟩ :=
          hrest.set_some_comm (w₂ := .borrowMut ℓ₀ (.sym σ' τ')) (fun _ => rfl)
        refine ⟨Ω₁'.set (.unnamed u') (.borrowMut ℓ₀ (.sym σ' τ')), u', σ', τ',
          .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest₀ hsize hty hv',
          State.set_self _ _ _, ?_, hsize, hty⟩
        simp only [State.update, State.set_set_self, Option.some.injEq]
        refine State.ext (fun id' => ?_) rfl
        by_cases h : id' = .unnamed u'
        · subst h; rw [State.set_self, hget₁']
        · rw [State.set_ne _ _ h]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ] at hmin
      cases hmin with
      | plain hp hrest =>
        obtain ⟨Ω₀', u', σ', τ', hrel₀, hlook', hupd', hsize', hty'⟩ := ih hget hrest
        exact ⟨Ω₀', u', σ', τ', .plain hp hrel₀, hlook', hupd', hsize', hty'⟩
      | sharedBorrow hgt hfresh hrest =>
        obtain ⟨Ω₀', u', σ', τ', hrel₀, hlook', hupd', hsize', hty'⟩ := ih hget hrest
        exact ⟨Ω₀', u', σ', τ', .sharedBorrow hgt hfresh hrel₀, hlook', hupd', hsize', hty'⟩
      | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        obtain ⟨Ω₀', u', σ', τ', hrel₀, hlook', hupd', hsize', hty'⟩ := ih hget hrest
        exact ⟨Ω₀', u', σ', τ',
          .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrel₀ hsize hty hv',
          hlook', hupd', hsize', hty'⟩

/-- `Reorg.endAbstraction` commutes across `StateRel.reborrowMutBorrow`. -/
theorem endAbstraction_comm_reborrowMutBorrow {Ω_l Ω₁ Ω'_r : State} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val} {τ : Ty} {u : Unnamed} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn Ω_l)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hA : (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hA₁ : Ω₁.findAbs? A.absId = some A := hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  by_cases hne : h.root.absId? = some A.absId
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    cases hr : h.root with
    | id i => rw [hr] at hne; simp [HoleRoot.absId?] at hne
    | abs absId₀ idx =>
      rw [hr] at hne h_eq
      simp only [HoleRoot.absId?, Option.some.injEq] at hne
      rw [hne, Hole.ofRoot] at h_eq
      rw [h_eq] at hlook hupd
      cases hlook₀ : Ω_l.lookup (.abs A.absId idx) with
      | none => rw [State.lookup_append_none hlook₀] at hlook; contradiction
      | some w_l =>
        rw [State.lookup_append hlook₀] at hlook
        obtain ⟨w_r, hw_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
        have hlook_wr : w_r.lookup vh = some (.borrowMut ℓ₁ v) := Val.lookup_of_update hw_upd
        simp only [State.lookup] at hlook₀
        simp only [State.update] at hupd₀
        cases hA_l : Ω_l.findAbs? A.absId with
        | none => simp [hA_l] at hlook₀
        | some A_l =>
          simp only [hA_l] at hlook₀ hupd₀
          have hlt : idx < A_l.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
          subst hupd₀
          have hId_l : A_l.absId = A.absId :=
            eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA_l)
          have hA_eq : A = { A_l with vals := A_l.vals.set idx w_r } := by
            have hfind' := findAbs?_updateAbsVals_eq hA_l (A_l.vals.set idx w_r)
            rw [hfind'] at hA₁
            exact (Option.some.inj hA₁).symm
          have hwr_mem : w_r ∈ A.vals := by
            rw [hA_eq]
            exact List.mem_of_getElem? (by rw [List.getElem?_set_self hlt])
          have hvh_here : vh = .here :=
            ReleaseAbsVals.valHole_eq_here_of_lookup_borrowMut hrel_vals hwr_mem hlook_wr
          subst hvh_here
          simp only [Val.lookup, Option.some.injEq] at hlook
          simp only [Val.update, Option.some.injEq] at hw_upd
          subst hlook; subst hw_upd
          obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel_m hrel_vals u
          rw [State.removeAbs_set, State.removeAbs_updateAbsVals_self, hA_eq] at hmin
          obtain ⟨Ω₁'_l, hmin₁, rfl⟩ := hmin.pullback_set hfreshAnon (Nat.le_refl u)
          obtain ⟨Ω'_l, u', σ', τ', hmin_l, hlook_u', hupd_u', hsize_τ', hty_τ'⟩ :=
            ReleaseAbsValsMin.of_set_borrowMut hlook₀ hmin₁
          have hfresh_u : Ω₁'_l (.unnamed u) = Option.none := by
            rw [hmin₁.apply_le_bound (id := .unnamed u) (Nat.le_refl u)]
            exact hfreshAnon
          have ⟨hAl_mem, _⟩ := State.mem_abs_of_findAbs? hA_l
          have hvs : ∀ w ∈ A_l.vals, w.containsLoan ℓ₁ = Bool.false :=
            fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' hfreshLoan hAl_mem hw
          have hfreshLoan_l' : Ω'_l.FreshLoan ℓ₁ :=
            ReleaseAbsValsMin.freshLoan hmin_l hvs (hfreshLoan.of_removeAbs A_l.absId)
          have hsize_sym : (Val.sym σ' τ').sizeof = τ.sizeof := by
            simp [Val.sizeof, ← hsize_τ', hsize]
          have hty_sym : EqUpToRegions (stateValTy Ω'_l (.sym σ' τ')) τ := by
            simpa [stateValTy_eq, Val.ty, ← hty_τ'] using hty
          refine ⟨Ω'_l, .step (hId_l ▸ hA_l) (hId_l ▸ hmin_l.to_releaseAbsVals) (hId_l ▸ huniqA_l), ?_⟩
          exact StateRelM.trans₀
            (StateRelM.reborrowMutBorrow hlook_u' hfreshLoan_l' hupd_u' hfresh_u hsize_sym trivial hty_sym)
            hrel_min
  · have hA_l : Ω_l.findAbs? A.absId = some A := by
      rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₁
    let bound := max (Ω_l.removeAbs A.absId).maxSym (max u h.root.unnamedId)
    obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel_m hrel_vals bound
    rw [State.removeAbs_set] at hmin
    obtain ⟨Ω₁'_l, hmin₁, rfl⟩ :=
      hmin.pullback_set hfreshAnon
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    have hupd_rem : (Ω_l.removeAbs A.absId).update h (.borrowMut ℓ₁ v) = some (Ω₁.removeAbs A.absId) :=
      State.update_removeAbs_ne_root hne hupd
    have hlook_rem : (Ω_l.removeAbs A.absId).lookup h = some (.borrowMut ℓ₀ v) := by
      rw [State.lookup_removeAbs_ne_root Ω_l hne, hlook]
    obtain ⟨Ω'_l, hmin_l, hupd_l'⟩ :=
      hmin₁.pullback_update hupd_rem
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt))
    have hlook_l' : Ω'_l.lookup h = some (.borrowMut ℓ₀ v) := by
      rw [hmin_l.lookup_eq (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)), hlook_rem]
    have hfresh_l' : Ω₁'_l (.unnamed u) = Option.none := by
      rw [hmin₁.apply_le_bound (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))]
      exact hfreshAnon
    have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA_l
    have hvs : ∀ w ∈ A.vals, w.containsLoan ℓ₁ = Bool.false :=
      fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' hfreshLoan hA_mem hw
    have hfreshLoan_l' : Ω'_l.FreshLoan ℓ₁ :=
      ReleaseAbsValsMin.freshLoan hmin_l hvs (hfreshLoan.of_removeAbs A.absId)
    have huniq_l' : h.UniqueAbsIn Ω'_l :=
      (hmin_l.uniqueAbsIn_iff h).mpr (huniq.removeAbs A.absId)
    refine ⟨Ω'_l, .step hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
    exact StateRelM.trans₀
      (StateRelM.reborrowMutBorrow hlook_l' hfreshLoan_l' hupd_l' hfresh_l' hsize huniq_l' hty)
      hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.absEndDupSharedBorrow` when `A.absId ≠ A_dup.absId`. -/
theorem endAbstraction_comm_absEndDupSharedBorrow_ne {Ω_l Ω'_r : State} {A_dup A : RegionAbs}
    {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
    (hA_dup : Ω_l.findAbs? A_dup.absId = some A_dup)
    (hvals : A_dup.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
    (hloan : ∃ h v, Ω_l.lookup h = some (.loanShr ℓ v))
    (huniq_dup : Ω_l.UniqueAbsAt A_dup.absId)
    (hEq_id : A.absId ≠ A_dup.absId)
    (hA : (Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  obtain ⟨h_l, v_l, hlook_l⟩ := hloan
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_updateAbsVals_ne Ω_l hEq_id] at hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
    (State.uniqueAbsAt_updateAbsVals Ω_l A_dup.absId _ A.absId).mp huniqA
  let bound := max (Ω_l.removeAbs A.absId).maxSym h_l.root.unnamedId
  obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel_m hrel_vals bound
  rw [State.removeAbs_updateAbsVals_ne Ω_l (Ne.symm hEq_id)] at hmin
  let Ω'_l : State := { Ω'_min with abs := (Ω_l.removeAbs A.absId).abs }
  have hmin_l : ReleaseAbsValsMin bound (Ω_l.removeAbs A.absId) A.vals Ω'_l :=
    hmin.with_abs_of_maxSym_le (Nat.le_max_left _ _)
  have hrel_l := hmin_l.to_releaseAbsVals
  have hne_loan : h_l.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_lookup_loanShr' hlook_l hA_l hrel_l
  have hlook_l' : Ω'_l.lookup h_l = some (.loanShr ℓ v_l) := by
    rw [hmin_l.lookup_eq (Nat.le_max_right _ _), State.lookup_removeAbs_ne_root Ω_l hne_loan, hlook_l]
  have hA_dup' : Ω'_l.findAbs? A_dup.absId = some A_dup := by
    change (Ω_l.removeAbs A.absId).findAbs? A_dup.absId = some A_dup
    rw [State.findAbs?_removeAbs_ne Ω_l (Ne.symm hEq_id)]
    exact hA_dup
  have hupd_eq : Ω'_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf) = Ω'_min := by
    refine State.ext (fun _ => rfl) ?_
    simp only [State.updateAbsVals, Ω'_l]
    exact hmin.abs_eq.symm
  refine ⟨Ω'_l, .step hA_l hrel_l huniqA_l, ?_⟩
  have hstep := StateRelM.absEndDupSharedBorrow hA_dup' hvals ⟨h_l, v_l, hlook_l'⟩ (huniq_dup.removeAbs A.absId)
  rw [hupd_eq] at hstep
  exact hstep.trans₀ hrel_min

theorem ReleaseAbsVals.valHole_eq_here_of_lookup_borrowShr {Ω₀ Ω' : State}
    {vs : List Val} {w : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hrel : ReleaseAbsVals Ω₀ vs Ω') (hw : w ∈ vs)
    (hlook : w.lookup vh = some (.borrowShr ℓ τ)) : vh = .here := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hw
  have hrel' := hrel.of_perm List.perm_middle.symm
  cases hrel' with
  | plain hp _ =>
    have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
    rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon
  | sharedBorrow _ _ =>
    exact (Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr _) hlook).1
  | mutBorrow _ _ _ _ _ hp =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      cases δ <;> simp [Val.lookup] at hlook
      have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
      rw [Val.containsLoan_false_of_hasNoLoansOrBorrows
        (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hp) ℓ] at hcon; cases hcon

theorem ReleaseAbsVals.not_lookup_borrowRes {Ω₀ Ω' : State}
    {vs : List Val} {w : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hrel : ReleaseAbsVals Ω₀ vs Ω') (hw : w ∈ vs)
    (hlook : w.lookup vh = some (.borrowRes ℓ τ)) : False := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hw
  have hrel' := hrel.of_perm List.perm_middle.symm
  cases hrel' with
  | plain hp _ =>
    have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
    rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon
  | sharedBorrow _ _ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr _) hlook; cases hEq
  | mutBorrow _ _ _ _ _ hp =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      cases δ <;> simp [Val.lookup] at hlook
      have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
      rw [Val.containsLoan_false_of_hasNoLoansOrBorrows
        (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hp) ℓ] at hcon; cases hcon

theorem ReleaseAbsValsMin.of_set_borrowShr {bound : Nat} {Ω₀ Ω₁' : State}
    {vals : List Val} {idx : Nat} {ℓ₀ ℓ₁ : Loan} {τ : Ty}
    (hget : vals[idx]? = some (.borrowShr ℓ₀ τ))
    (hmin : ReleaseAbsValsMin bound Ω₀ (vals.set idx (.borrowShr ℓ₁ τ)) Ω₁') :
    ∃ Ω₀' u',
      ReleaseAbsValsMin bound Ω₀ vals Ω₀' ∧
      Ω₀'.lookup (.id (.unnamed u')) = some (.borrowShr ℓ₀ τ) ∧
      Ω₀'.update (.id (.unnamed u')) (.borrowShr ℓ₁ τ) = some Ω₁' := by
  induction vals generalizing idx Ω₀ with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp only [List.set_cons_zero] at hmin
      cases hmin with
      | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
      | @sharedBorrow _ _ _ _ _ u' hgt hfresh hrest =>
        obtain ⟨hrest₀, hget₁'⟩ := hrest.set_some_comm (w₂ := .borrowShr ℓ₀ τ) (fun _ => rfl)
        refine ⟨Ω₁'.set (.unnamed u') (.borrowShr ℓ₀ τ), u',
          .sharedBorrow hgt hfresh hrest₀, State.set_self _ _ _, ?_⟩
        simp only [State.update, State.set_set_self, Option.some.injEq]
        refine State.ext (fun id' => ?_) rfl
        by_cases h : id' = .unnamed u'
        · subst h; rw [State.set_self, hget₁']
        · rw [State.set_ne _ _ h]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ] at hmin
      cases hmin with
      | plain hp hrest =>
        obtain ⟨Ω₀', u', hrel₀, hlook', hupd'⟩ := ih hget hrest
        exact ⟨Ω₀', u', .plain hp hrel₀, hlook', hupd'⟩
      | sharedBorrow hgt hfresh hrest =>
        obtain ⟨Ω₀', u', hrel₀, hlook', hupd'⟩ := ih hget hrest
        exact ⟨Ω₀', u', .sharedBorrow hgt hfresh hrel₀, hlook', hupd'⟩
      | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        obtain ⟨Ω₀', u', hrel₀, hlook', hupd'⟩ := ih hget hrest
        exact ⟨Ω₀', u', .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrel₀ hsize hty hv', hlook', hupd'⟩

theorem Hole.root_ne_unnamed_of_lookup_none {Ω : State} {h : Hole} {w : Val} {u : Unnamed}
    (hlook : Ω.lookup h = some w) (hfresh : Ω (.unnamed u) = none) :
    h.root ≠ .id (.unnamed u) := by
  intro hr
  obtain ⟨vh, heq⟩ := Hole.exists_root_append h
  rw [heq, hr, Hole.ofRoot, State.lookup_append_none (h := .id (.unnamed u)) hfresh] at hlook
  cases hlook

theorem ReleaseAbsValsMin.pullback_update_borrow {bound : Nat} {Ω_l Ω_r Ω'_r : State}
    {h : Hole} {u_b w_b : Val} {vs : List Val}
    (hlook : Ω_l.lookup h = some u_b)
    (hupd : Ω_l.update h w_b = some Ω_r)
    (hfresh_imp : ∀ σ, bound < σ → Ω_r.FreshSym σ → Ω_l.FreshSym σ)
    (hrel : ReleaseAbsValsMin bound Ω_r vs Ω'_r) :
    ∃ Ω'_l, ReleaseAbsValsMin bound Ω_l vs Ω'_l ∧
      Ω'_l.lookup h = some u_b ∧ Ω'_l.update h w_b = some Ω'_r := by
  induction hrel generalizing Ω_l with
  | nil _ => exact ⟨Ω_l, .nil Ω_l, hlook, hupd⟩
  | plain hplain _ ih =>
    obtain ⟨Ω'_l, hrel_l, hlook_l, hupd_l⟩ := ih hlook hupd hfresh_imp
    exact ⟨Ω'_l, .plain hplain hrel_l, hlook_l, hupd_l⟩
  | @sharedBorrow Ω₀ _ ℓ τ _ u hgt hfresh _ ih =>
    have hne : h.root ≠ .id (.unnamed u) :=
      Hole.root_ne_unnamed_of_lookup_none (State.lookup_of_update hupd) hfresh
    have hfresh_l : Ω_l (.unnamed u) = none := by
      rw [← State.update_apply_ne_root hupd hne, hfresh]
    have hlook_set : (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).lookup h = some u_b := by
      rw [State.lookup_set_ne_root Ω_l (.borrowShr ℓ τ) hne, hlook]
    have hupd_set : (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).update h w_b =
        some (Ω₀.set (.unnamed u) (.borrowShr ℓ τ)) := by
      rw [State.update_set_ne_root Ω_l (.borrowShr ℓ τ) w_b hne, hupd]; rfl
    have hfresh_imp_set : ∀ σ, bound < σ →
        (Ω₀.set (.unnamed u) (.borrowShr ℓ τ)).FreshSym σ →
        (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).FreshSym σ := by
      intro σ hσ hfr_set
      have hfr₀ : Ω₀.FreshSym σ := by
        rintro (⟨id', v', hlook', hcon'⟩ | hA)
        · by_cases hid : id' = .unnamed u
          · subst hid; rw [hfresh] at hlook'; contradiction
          · exact hfr_set (Or.inl ⟨id', v', by rw [State.set_ne Ω₀ _ hid, hlook'], hcon'⟩)
        · exact hfr_set (Or.inr hA)
      exact State.FreshSym.of_update (h := .id (.unnamed u)) (hfresh_imp σ hσ hfr₀) rfl rfl
    obtain ⟨Ω'_l, hrel_l, hlook_l, hupd_l⟩ := ih hlook_set hupd_set hfresh_imp_set
    exact ⟨Ω'_l, .sharedBorrow hgt hfresh_l hrel_l, hlook_l, hupd_l⟩
  | @mutBorrow Ω₀ _ ℓ v' _ u σ₀ τ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hne : h.root ≠ .id (.unnamed u) :=
      Hole.root_ne_unnamed_of_lookup_none (State.lookup_of_update hupd) hfreshAnon
    have hfreshAnon_l : Ω_l (.unnamed u) = none := by
      rw [← State.update_apply_ne_root hupd hne, hfreshAnon]
    have hfreshSym_l : Ω_l.FreshSym σ₀ := hfresh_imp σ₀ hgtSym hfreshSym
    have hlook_set : (Ω_l.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))).lookup h = some u_b := by
      rw [State.lookup_set_ne_root Ω_l (.borrowMut ℓ (.sym σ₀ τ)) hne, hlook]
    have hupd_set : (Ω_l.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))).update h w_b =
        some (Ω₀.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))) := by
      rw [State.update_set_ne_root Ω_l (.borrowMut ℓ (.sym σ₀ τ)) w_b hne, hupd]; rfl
    have hfresh_imp_set : ∀ σ, bound < σ →
        (Ω₀.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))).FreshSym σ →
        (Ω_l.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))).FreshSym σ := by
      intro σ hσ hfr_set
      have hne_σ : σ ≠ σ₀ := fun hEq => by
        subst hEq
        exact hfr_set (Or.inl ⟨.unnamed u, .borrowMut ℓ (.sym σ τ),
          State.set_self Ω₀ (.unnamed u) _, by simp [Val.containsSym]⟩)
      have hfr₀ : Ω₀.FreshSym σ := by
        rintro (⟨id', v'', hlook', hcon'⟩ | hA)
        · by_cases hid : id' = .unnamed u
          · subst hid; rw [hfreshAnon] at hlook'; contradiction
          · exact hfr_set (Or.inl ⟨id', v'', by rw [State.set_ne Ω₀ _ hid, hlook'], hcon'⟩)
        · exact hfr_set (Or.inr hA)
      exact State.FreshSym.of_update (h := .id (.unnamed u)) (hfresh_imp σ hσ hfr₀) rfl
        (by simp [Val.containsSym, hne_σ])
    obtain ⟨Ω'_l, hrel_l, hlook_l, hupd_l⟩ := ih hlook_set hupd_set hfresh_imp_set
    exact ⟨Ω'_l, .mutBorrow hgtAnon hgtSym hfreshAnon_l hfreshSym_l hrel_l hsize hty hv', hlook_l, hupd_l⟩

theorem State.FreshSym.of_update_removeAbs_noSym {Ω₁ Ω₂ : State} {h : Hole} {u_b w_b : Val}
    {a : AbsId} {σ : SymId}
    (hlook : Ω₁.lookup h = some u_b)
    (hupd : Ω₁.update h w_b = some Ω₂)
    (hw_sym : w_b.containsSym σ = Bool.false)
    (hf : (Ω₁.removeAbs a).FreshSym σ) :
    (Ω₂.removeAbs a).FreshSym σ := by
  by_cases hne : h.root.absId? = some a
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    cases hr : h.root with
    | id i => rw [hr] at hne; simp [HoleRoot.absId?] at hne
    | abs absId₀ idx =>
      rw [hr] at hne h_eq
      simp only [HoleRoot.absId?, Option.some.injEq] at hne
      rw [hne, Hole.ofRoot] at h_eq; rw [h_eq] at hlook hupd
      cases hlook₀ : Ω₁.lookup (.abs a idx) with
      | none => rw [State.lookup_append_none hlook₀] at hlook; contradiction
      | some w_l =>
        obtain ⟨w_r, _, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
        simp only [State.update] at hupd₀
        cases hA₁ : Ω₁.findAbs? a with
        | none => simp [hA₁] at hupd₀
        | some A₁ =>
          simp only [hA₁] at hupd₀
          split at hupd₀ <;> try contradiction
          simp only [Option.some.injEq] at hupd₀; subst hupd₀
          rw [State.removeAbs_updateAbsVals_self]
          exact hf
  · exact State.FreshSym.of_update hf (State.update_removeAbs_ne_root hne hupd) hw_sym

theorem RewriteBorrowShr.freshSym_removeAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    {a : AbsId} {σ : SymId}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hf : (Ω₁.removeAbs a).FreshSym σ) :
    (Ω₂.removeAbs a).FreshSym σ := by
  induction hrew with
  | refl => exact hf
  | step _ hlook hupd _ ih => exact State.FreshSym.of_update_removeAbs_noSym hlook hupd rfl ih

theorem ReleaseAbsValsMin.pullback_borrowShr_step {bound : Nat} {Ω₁ Ω₂ Ω'_2 : State}
    {h : Hole} {ℓ₀ ℓ₁ : Loan} {τ : Ty} {a : AbsId} {A₂ : RegionAbs}
    (hlook : Ω₁.lookup h = some (.borrowShr ℓ₀ τ))
    (hupd : Ω₁.update h (.borrowShr ℓ₁ τ) = some Ω₂)
    (huniq : h.UniqueAbsIn Ω₁)
    (hA₂ : Ω₂.findAbs? a = some A₂)
    (hmin₂ : ReleaseAbsValsMin bound (Ω₂.removeAbs a) A₂.vals Ω'_2)
    (hfresh₁ : ∀ σ, bound < σ → (Ω₁.removeAbs a).FreshSym σ) :
    ∃ A₁ Ω'_1 h',
      Ω₁.findAbs? a = some A₁ ∧
      ReleaseAbsValsMin bound (Ω₁.removeAbs a) A₁.vals Ω'_1 ∧
      Ω'_1.lookup h' = some (.borrowShr ℓ₀ τ) ∧
      Ω'_1.update h' (.borrowShr ℓ₁ τ) = some Ω'_2 ∧
      h'.UniqueAbsIn Ω'_1 := by
  by_cases hne : h.root.absId? = some a
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    cases hr : h.root with
    | id i => rw [hr] at hne; simp [HoleRoot.absId?] at hne
    | abs absId₀ idx =>
      rw [hr] at hne h_eq
      simp only [HoleRoot.absId?, Option.some.injEq] at hne
      rw [hne, Hole.ofRoot] at h_eq; rw [h_eq] at hlook hupd
      cases hlook₀ : Ω₁.lookup (.abs a idx) with
      | none => rw [State.lookup_append_none hlook₀] at hlook; contradiction
      | some w_l =>
        rw [State.lookup_append hlook₀] at hlook
        obtain ⟨w_r, hw_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
        have hlook_wr : w_r.lookup vh = some (.borrowShr ℓ₁ τ) := Val.lookup_of_update hw_upd
        simp only [State.lookup] at hlook₀; simp only [State.update] at hupd₀
        cases hA₁ : Ω₁.findAbs? a with
        | none => simp [hA₁] at hlook₀
        | some A₁ =>
          simp only [hA₁] at hlook₀ hupd₀
          have hlt : idx < A₁.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀; subst hupd₀
          have hA_eq : A₂ = { A₁ with vals := A₁.vals.set idx w_r } := by
            rw [findAbs?_updateAbsVals_eq hA₁ (A₁.vals.set idx w_r)] at hA₂
            exact (Option.some.inj hA₂).symm
          have hwr_mem : w_r ∈ A₂.vals := by
            rw [hA_eq]; exact List.mem_of_getElem? (by rw [List.getElem?_set_self hlt])
          have hvh_here : vh = .here :=
            ReleaseAbsVals.valHole_eq_here_of_lookup_borrowShr hmin₂.to_releaseAbsVals hwr_mem hlook_wr
          subst hvh_here
          simp only [Val.lookup, Option.some.injEq] at hlook
          simp only [Val.update, Option.some.injEq] at hw_upd
          subst hlook; subst hw_upd
          rw [State.removeAbs_updateAbsVals_self, hA_eq] at hmin₂
          obtain ⟨Ω'_1, u', hmin₁, hlook_u', hupd_u'⟩ :=
            ReleaseAbsValsMin.of_set_borrowShr hlook₀ hmin₂
          exact ⟨A₁, Ω'_1, .id (.unnamed u'), rfl, hmin₁, hlook_u', hupd_u', trivial⟩
  · have hA₁ : Ω₁.findAbs? a = some A₂ := by
      rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₂
    have hlook_rem : (Ω₁.removeAbs a).lookup h = some (.borrowShr ℓ₀ τ) := by
      rw [State.lookup_removeAbs_ne_root Ω₁ hne, hlook]
    have hupd_rem : (Ω₁.removeAbs a).update h (.borrowShr ℓ₁ τ) = some (Ω₂.removeAbs a) :=
      State.update_removeAbs_ne_root hne hupd
    obtain ⟨Ω'_1, hmin₁, hlook_1', hupd_1'⟩ :=
      hmin₂.pullback_update_borrow hlook_rem hupd_rem (fun σ hgt _ => hfresh₁ σ hgt)
    exact ⟨A₂, Ω'_1, h, hA₁, hmin₁, hlook_1', hupd_1',
      (hmin₁.uniqueAbsIn_iff h).mpr (huniq.removeAbs a)⟩

theorem RewriteBorrowShr.uniqueAbsAt_inv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {a : AbsId}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (huniq : Ω₂.UniqueAbsAt a) :
    Ω₁.UniqueAbsAt a := by
  induction hrew with
  | refl => exact huniq
  | step _ _ hupd _ ih => exact ih (State.uniqueAbsAt_of_update_inv hupd huniq)

theorem ReleaseAbsValsMin.pullback_rewriteBorrowShr {bound : Nat} {Ω₁ Ω₂ Ω'_2 : State}
    {ℓ₀ ℓ₁ : Loan} {a : AbsId} {A₂ : RegionAbs}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hA₂ : Ω₂.findAbs? a = some A₂)
    (hmin₂ : ReleaseAbsValsMin bound (Ω₂.removeAbs a) A₂.vals Ω'_2)
    (hfresh₁ : ∀ σ, bound < σ → (Ω₁.removeAbs a).FreshSym σ) :
    ∃ A₁ Ω'_1,
      Ω₁.findAbs? a = some A₁ ∧
      ReleaseAbsValsMin bound (Ω₁.removeAbs a) A₁.vals Ω'_1 ∧
      RewriteBorrowShr ℓ₀ ℓ₁ Ω'_1 Ω'_2 := by
  induction hrew generalizing A₂ Ω'_2 with
  | refl => exact ⟨A₂, Ω'_2, hA₂, hmin₂, .refl Ω'_2⟩
  | step hprev hlook hupd huniq ih =>
    obtain ⟨A_mid, Ω'_mid, h', hA_mid, hmin_mid, hlook', hupd', huniq'⟩ :=
      ReleaseAbsValsMin.pullback_borrowShr_step hlook hupd huniq hA₂ hmin₂
        (fun σ hgt => hprev.freshSym_removeAbs (hfresh₁ σ hgt))
    obtain ⟨A₁, Ω'_1, hA₁, hmin₁, hrew'⟩ := ih hA_mid hmin_mid
    exact ⟨A₁, Ω'_1, hA₁, hmin₁, .step hrew' hlook' hupd' huniq'⟩

theorem RewriteBorrowShrList.freshAbsId {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    {a : AbsId} (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hf : Ω₁.FreshAbsId a) :
    Ω₂.FreshAbsId a := by
  induction hrew with
  | nil => exact hf
  | cons hstep _ ih => exact ih (hstep.freshAbsId hf)

theorem RewriteBorrowShrList.freshSym_removeAbs {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    {a : AbsId} {σ : SymId}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hf : (Ω₁.removeAbs a).FreshSym σ) :
    (Ω₂.removeAbs a).FreshSym σ := by
  induction hrew with
  | nil => exact hf
  | cons hstep _ ih => exact ih (hstep.freshSym_removeAbs hf)

theorem RewriteBorrowShrList.uniqueAbsAt_inv {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    {a : AbsId} (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (huniq : Ω₂.UniqueAbsAt a) :
    Ω₁.UniqueAbsAt a := by
  induction hrew with
  | nil => exact huniq
  | cons hstep _ ih => exact hstep.uniqueAbsAt_inv (ih huniq)

theorem ReleaseAbsValsMin.pullback_rewriteBorrowShrList {bound : Nat} {Ω₁ Ω₂ Ω'_2 : State}
    {splits : List (Loan × Loan)} {a : AbsId} {A₂ : RegionAbs}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hA₂ : Ω₂.findAbs? a = some A₂)
    (hmin₂ : ReleaseAbsValsMin bound (Ω₂.removeAbs a) A₂.vals Ω'_2)
    (hfresh₁ : ∀ σ, bound < σ → (Ω₁.removeAbs a).FreshSym σ) :
    ∃ A₁ Ω'_1,
      Ω₁.findAbs? a = some A₁ ∧
      ReleaseAbsValsMin bound (Ω₁.removeAbs a) A₁.vals Ω'_1 ∧
      RewriteBorrowShrList splits Ω'_1 Ω'_2 := by
  induction hrew generalizing A₂ Ω'_2 with
  | nil _ => exact ⟨A₂, Ω'_2, hA₂, hmin₂, .nil Ω'_2⟩
  | cons hstep _ ih =>
    obtain ⟨A_mid, Ω'_mid, hA_mid, hmin_mid, hrest'⟩ :=
      ih hA₂ hmin₂ (fun σ hgt => hstep.freshSym_removeAbs (hfresh₁ σ hgt))
    obtain ⟨A₁, Ω'_1, hA₁, hmin₁, hstep'⟩ :=
      ReleaseAbsValsMin.pullback_rewriteBorrowShr hstep hA_mid hmin_mid hfresh₁
    exact ⟨A₁, Ω'_1, hA₁, hmin₁, .cons hstep' hrest'⟩

theorem ReleaseAbsValsMin.not_containsLoanShr_mut_borrowMut {bound : Nat} {Ω Ω' : State}
    {vs : List Val} {ℓ₀ : Loan}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω')
    (hvs : ∀ w ∈ vs, w.containsBorrowMut ℓ₀ = Bool.false)
    (hno : ¬ Ω.containsLoanShr ℓ₀ ∧ ¬ Ω.containsLoanMut ℓ₀ ∧ ¬ Ω.containsBorrowMut ℓ₀) :
    ¬ Ω'.containsLoanShr ℓ₀ ∧ ¬ Ω'.containsLoanMut ℓ₀ ∧ ¬ Ω'.containsBorrowMut ℓ₀ := by
  induction hrel with
  | nil _ => exact hno
  | plain _ _ ih => exact ih (fun w hw => hvs w (.tail _ hw)) hno
  | @sharedBorrow Ω₀ _ ℓ τ _ u _ _ _ ih =>
    apply ih (fun w hw => hvs w (.tail _ hw))
    refine ⟨?_, ?_, ?_⟩
    · rintro (⟨id', v', hlook', hcon'⟩ | hA)
      · simp only [State.set_apply] at hlook'
        split at hlook'
        · injection hlook' with hEq; subst hEq; simp [Val.containsLoanShr] at hcon'
        · exact hno.1 (Or.inl ⟨id', v', hlook', hcon'⟩)
      · exact hno.1 (Or.inr hA)
    · rintro (⟨id', v', hlook', hcon'⟩ | hA)
      · simp only [State.set_apply] at hlook'
        split at hlook'
        · injection hlook' with hEq; subst hEq; simp [Val.containsLoanMut] at hcon'
        · exact hno.2.1 (Or.inl ⟨id', v', hlook', hcon'⟩)
      · exact hno.2.1 (Or.inr hA)
    · rintro (⟨id', v', hlook', hcon'⟩ | hA)
      · simp only [State.set_apply] at hlook'
        split at hlook'
        · injection hlook' with hEq; subst hEq; simp [Val.containsBorrowMut] at hcon'
        · exact hno.2.2 (Or.inl ⟨id', v', hlook', hcon'⟩)
      · exact hno.2.2 (Or.inr hA)
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ _ _ _ _ _ _ _ _ ih =>
    apply ih (fun w hw => hvs w (.tail _ hw))
    have hbm : (Val.borrowMut ℓ v').containsBorrowMut ℓ₀ = Bool.false := hvs _ (.head _)
    simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hbm
    refine ⟨?_, ?_, ?_⟩
    · rintro (⟨id', v'', hlook', hcon'⟩ | hA)
      · simp only [State.set_apply] at hlook'
        split at hlook'
        · injection hlook' with hEq; subst hEq; simp [Val.containsLoanShr] at hcon'
        · exact hno.1 (Or.inl ⟨id', v'', hlook', hcon'⟩)
      · exact hno.1 (Or.inr hA)
    · rintro (⟨id', v'', hlook', hcon'⟩ | hA)
      · simp only [State.set_apply] at hlook'
        split at hlook'
        · injection hlook' with hEq; subst hEq; simp [Val.containsLoanMut] at hcon'
        · exact hno.2.1 (Or.inl ⟨id', v'', hlook', hcon'⟩)
      · exact hno.2.1 (Or.inr hA)
    · rintro (⟨id', v'', hlook', hcon'⟩ | hA)
      · simp only [State.set_apply] at hlook'
        split at hlook'
        · injection hlook' with hEq; subst hEq; simp [Val.containsBorrowMut, hbm.1] at hcon'
        · exact hno.2.2 (Or.inl ⟨id', v'', hlook', hcon'⟩)
      · exact hno.2.2 (Or.inr hA)

theorem ReleaseAbsValsMin.not_contains_of_update_unit {bound : Nat} {Ω_l Ω'_l Ω'_c : State}
    {h_loan : Hole} {u_loan : Val} {a : AbsId} {A₁ : RegionAbs} {ℓ' : Loan}
    (hlook : Ω_l.lookup h_loan = some u_loan)
    (hne : h_loan.root.absId? ≠ some a)
    (hA_l : Ω_l.findAbs? a = some A₁)
    (hroot : h_loan.root.unnamedId ≤ bound)
    (hmin_l : ReleaseAbsValsMin bound (Ω_l.removeAbs a) A₁.vals Ω'_l)
    (hno_l : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (hupd'_c : Ω'_l.update h_loan (.lit .unit) = some Ω'_c) :
    ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
  have hno_c := hno_l Ω_c hupd_c
  have hA_c : Ω_c.findAbs? a = some A₁ := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd_c]
  have hupd_rem_c : (Ω_l.removeAbs a).update h_loan (.lit .unit) = some (Ω_c.removeAbs a) :=
    State.update_removeAbs_ne_root hne hupd_c
  obtain ⟨Ω'_c1, hupd'_c1, hmin_c⟩ :=
    hmin_l.update_comm hupd_rem_c hroot (Nat.zero_le bound)
  rw [hupd'_c1] at hupd'_c
  injection hupd'_c with hEq; subst hEq
  have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA_c
  have hvs : ∀ w ∈ A₁.vals, w.containsBorrowMut ℓ' = Bool.false := by
    intro w hw
    cases hcon : w.containsBorrowMut ℓ'
    · rfl
    · exact False.elim (hno_c.2.2 (Or.inr ⟨A₁, hA_mem, List.any_eq_true.mpr ⟨w, hw, hcon⟩⟩))
  refine hmin_c.not_containsLoanShr_mut_borrowMut hvs ⟨?_, ?_, ?_⟩
  · rintro (h | ⟨B, hB, hcon⟩)
    · exact hno_c.1 (Or.inl h)
    · exact hno_c.1 (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)
  · rintro (h | ⟨B, hB, hcon⟩)
    · exact hno_c.2.1 (Or.inl h)
    · exact hno_c.2.1 (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)
  · rintro (h | ⟨B, hB, hcon⟩)
    · exact hno_c.2.2 (Or.inl h)
    · exact hno_c.2.2 (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)

theorem SharedReborrowVal.mono_freshSym_le_maxSym {Ω₁ Ω₂ : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω₁ v v_k v_f splits)
    (hfresh : ∀ σ : SymId, σ ≤ v_f.maxSym → Ω₁.FreshSym σ → Ω₂.FreshSym σ) :
    SharedReborrowVal Ω₂ v v_k v_f splits := by
  induction h with
  | lit l => exact .lit l
  | borrowShr ℓ τ => exact .borrowShr ℓ τ
  | sym hplain hfs hsize hty => exact .sym hplain (hfresh _ (Nat.le_refl _) hfs) hsize hty
  | left τ _ ih => exact .left τ (ih hfresh)
  | right τ _ ih => exact .right τ (ih hfresh)
  | pair _ _ hdisj ih₁ ih₂ =>
    exact .pair
      (ih₁ (fun σ hle => hfresh σ (Nat.le_trans hle (Nat.le_max_left _ _))))
      (ih₂ (fun σ hle => hfresh σ (Nat.le_trans hle (Nat.le_max_right _ _))))
      hdisj
  | loanShr_keep _ ih => exact .loanShr_keep (ih hfresh)
  | loanShr_fresh _ ih => exact .loanShr_fresh (ih hfresh)
  | loanShr_split_keep _ ih => exact .loanShr_split_keep (ih hfresh)
  | loanShr_split_fresh _ ih => exact .loanShr_split_fresh (ih hfresh)

/-- `Reorg.endAbstraction` commutes across `StateRel.reborrowSharedBorrow`. -/
theorem endAbstraction_comm_reborrowSharedBorrow {Ω_l Ω₁ Ω₂ Ω_r Ω'_r : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {A : RegionAbs}
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hA : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  let B_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }
  have hfreshAbs_r : Ω_r.FreshAbsId absId :=
    hrewSplits.freshAbsId (hrew.freshAbsId (State.freshAbsId_of_update hfreshAbs hupd))
  have hne_id : A.absId ≠ absId := by
    intro hEq
    rw [hEq, State.findAbs?_pushAbs_self hfreshAbs_r] at hA
    injection hA with hA_eq
    have hmem : Val.loanShr ℓ₁ v_fresh ∈ A.vals := by rw [← hA_eq]; simp
    exact hrel_vals.not_loanShr_mem hmem
  have hA_r : Ω_r.findAbs? A.absId = some A := by
    rwa [State.findAbs?_pushAbs_ne Ω_r hne_id] at hA
  have huniqA_r : Ω_r.UniqueAbsAt A.absId := State.uniqueAbsAt_of_pushAbsList huniqA
  let bound := max (Ω_r.removeAbs A.absId).maxSym
    (max (Ω₁.removeAbs A.absId).maxSym
      (max (Ω_l.removeAbs A.absId).maxSym (max v_fresh.maxSym h_loan.root.unnamedId)))
  obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel_m hrel_vals bound
  rw [State.removeAbs_pushAbs_ne Ω_r hne_id.symm] at hmin
  let Ω'_r_min : State := { Ω'_min with abs := (Ω_r.removeAbs A.absId).abs }
  have hmin_r : ReleaseAbsValsMin bound (Ω_r.removeAbs A.absId) A.vals Ω'_r_min :=
    hmin.with_abs_of_maxSym_le (Nat.le_max_left _ _)
  have hfresh₁_bound : ∀ σ', bound < σ' → (Ω₁.removeAbs A.absId).FreshSym σ' :=
    fun σ' hgt => State.freshSym_of_maxSym_lt
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hgt)
  obtain ⟨A₂, Ω₂'_l, hA₂, hmin₂, hrewSplits'⟩ :=
    ReleaseAbsValsMin.pullback_rewriteBorrowShrList hrewSplits hA_r hmin_r
      (fun σ' hgt => hrew.freshSym_removeAbs (hfresh₁_bound σ' hgt))
  obtain ⟨A₁, Ω₁'_l, hA₁, hmin₁, hrew'⟩ :=
    ReleaseAbsValsMin.pullback_rewriteBorrowShr hrew hA₂ hmin₂ hfresh₁_bound
  have hne : h_loan.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_lookup_loanShr'
      (State.lookup_of_update hupd) hA₁ hmin₁.to_releaseAbsVals
  have hA_l : Ω_l.findAbs? A.absId = some A₁ := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₁
  have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
    State.uniqueAbsAt_of_update_inv hupd (hrew.uniqueAbsAt_inv (hrewSplits.uniqueAbsAt_inv huniqA_r))
  have hlook_rem : (Ω_l.removeAbs A.absId).lookup h_loan = some (.loanShr ℓ₀ v) := by
    rw [State.lookup_removeAbs_ne_root Ω_l hne, hloan]
  have hupd_rem : (Ω_l.removeAbs A.absId).update h_loan (.loanShr ℓ₀ v_keep) =
      some (Ω₁.removeAbs A.absId) :=
    State.update_removeAbs_ne_root hne hupd
  have hle_Ωl : (Ω_l.removeAbs A.absId).maxSym ≤ bound :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  obtain ⟨Ω'_l, hmin_l, hlook_l', hupd_l'⟩ :=
    hmin₁.pullback_update_borrow hlook_rem hupd_rem
      (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt hle_Ωl hgt))
  have ⟨hA₁_mem, hId₁⟩ := State.mem_abs_of_findAbs? hA_l
  have hfreshLoan_l' : Ω'_l.FreshLoan ℓ₁ :=
    ReleaseAbsValsMin.freshLoan hmin_l
      (fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' hfreshLoan hA₁_mem hw)
      (hfreshLoan.of_removeAbs A.absId)
  have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 := fun p hp =>
    ReleaseAbsValsMin.freshLoan hmin_l
      (fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' (hfreshSplits p hp) hA₁_mem hw)
      ((hfreshSplits p hp).of_removeAbs A.absId)
  have hfreshAbs_l' : Ω'_l.FreshAbsId absId :=
    hmin_l.freshAbsId (hfreshAbs.of_removeAbs A.absId)
  have hle_vf : v_fresh.maxSym ≤ bound :=
    Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh splits :=
    hpart.mono_freshSym_le_maxSym (fun σ hle hfs =>
      hmin_l.freshSym_of_le_bound (Nat.le_trans hle hle_vf) (hfs.of_removeAbs A.absId))
  have hle_root : h_loan.root.unnamedId ≤ bound :=
    Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' :=
    fun _ hupd'_c ℓ' hℓ' =>
      hmin_l.not_contains_of_update_unit hloan hne hA_l hle_root
        (fun Ω_c hupd_c => huniqInner Ω_c hupd_c ℓ' hℓ') hupd'_c
  have huniq' : h_loan.UniqueAbsIn Ω'_l :=
    (hmin_l.uniqueAbsIn_iff h_loan).mpr (huniq.removeAbs A.absId)
  have hpush_eq : Ω'_r_min.pushAbs B_new = Ω'_min := by
    apply State.ext
    · intro _; rfl
    · exact hmin.abs_eq.symm
  refine ⟨Ω'_l, .step (hId₁ ▸ hA_l) (hId₁ ▸ hmin_l.to_releaseAbsVals) (hId₁ ▸ huniqA_l), ?_⟩
  have hstep := StateRelM.reborrowSharedBorrow hlook_l' hpart' hfreshLoan_l' hfreshAbs_l'
    hupd_l' hrew' hnodupInner huniqInner' huniq' hfreshSplits' hneSplits hnodupSplits hrewSplits'
    (regions := regions)
  rw [hpush_eq] at hstep
  exact hstep.trans₀ hrel_min

theorem Hole.root_absId?_ne_some_of_lookup_borrowRes
    {Ω : State} {a : AbsId} {A : RegionAbs} {h : Hole} {ℓ : Loan} {τ : Ty} {Ω' : State}
    (hlook : Ω.lookup h = some (.borrowRes ℓ τ))
    (hA : Ω.findAbs? a = some A)
    (hrel : ReleaseAbsVals (Ω.removeAbs a) A.vals Ω') :
    h.root.absId? ≠ some a := by
  intro heq
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i => rw [hr] at heq; simp [HoleRoot.absId?] at heq
  | abs absId idx =>
    rw [hr] at heq h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at heq
    rw [heq, Hole.ofRoot] at h_eq; rw [h_eq] at hlook
    cases hlook₀ : Ω.lookup (.abs a idx) with
    | none => rw [State.lookup_append_none hlook₀] at hlook; contradiction
    | some w =>
      rw [State.lookup_append hlook₀] at hlook
      simp only [State.lookup, hA] at hlook₀
      exact hrel.not_lookup_borrowRes (List.mem_of_getElem? hlook₀) hlook

theorem ReleaseAbsValsMin.containsBorrowShrRes_of_state {bound : Nat} {Ω Ω' : State}
    {vs : List Val} {ℓ₀ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω')
    (hcon : Ω.containsBorrowShrRes ℓ₀) :
    Ω'.containsBorrowShrRes ℓ₀ := by
  induction hmin with
  | nil _ => exact hcon
  | plain _ _ ih => exact ih hcon
  | @sharedBorrow Ω₀ _ ℓ τ _ u _ hfresh _ ih =>
    apply ih
    rcases hcon with ⟨id', v', hlook', hcon'⟩ | hB
    · have hne : id' ≠ .unnamed u := fun e => by rw [e, hfresh] at hlook'; cases hlook'
      exact Or.inl ⟨id', v', by rw [State.set_ne Ω₀ _ hne, hlook'], hcon'⟩
    · exact Or.inr hB
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ _ _ hfreshAnon _ _ _ _ _ ih =>
    apply ih
    rcases hcon with ⟨id', v'', hlook', hcon'⟩ | hB
    · have hne : id' ≠ .unnamed u := fun e => by rw [e, hfreshAnon] at hlook'; cases hlook'
      exact Or.inl ⟨id', v'', by rw [State.set_ne Ω₀ _ hne, hlook'], hcon'⟩
    · exact Or.inr hB

theorem ReleaseAbsValsMin.containsBorrowShrRes_of_vals {bound : Nat} {Ω Ω' : State}
    {vs : List Val} {ℓ₀ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω')
    (hcon : ∃ w ∈ vs, w.containsBorrowShrRes ℓ₀ = Bool.true) :
    Ω'.containsBorrowShrRes ℓ₀ := by
  induction hmin with
  | nil _ => simp at hcon
  | plain hp _ ih =>
    rcases hcon with ⟨w, hw, hcon_w⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · rw [Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows hp ℓ₀] at hcon_w; cases hcon_w
    · exact ih ⟨w, hw', hcon_w⟩
  | @sharedBorrow Ω₀ _ ℓ τ _ u _ _ hrest ih =>
    rcases hcon with ⟨w, hw, hcon_w⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hrest.containsBorrowShrRes_of_state
        (Or.inl ⟨.unnamed u, .borrowShr ℓ τ, State.set_self _ _ _, hcon_w⟩)
    · exact ih ⟨w, hw', hcon_w⟩
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ _ _ _ _ _ _ _ hv' ih =>
    rcases hcon with ⟨w, hw, hcon_w⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · simp only [Val.containsBorrowShrRes] at hcon_w
      rw [Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows
        (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv') ℓ₀] at hcon_w; cases hcon_w
    · exact ih ⟨w, hw', hcon_w⟩

theorem ReleaseAbsValsMin.containsBorrowShrRes_of_orig {bound : Nat} {Ω Ω' : State}
    {a : AbsId} {A : RegionAbs} {ℓ₀ : Loan}
    (hA : Ω.findAbs? a = some A)
    (huniq : Ω.UniqueAbsAt a)
    (hmin : ReleaseAbsValsMin bound (Ω.removeAbs a) A.vals Ω')
    (hcon : Ω.containsBorrowShrRes ℓ₀) :
    Ω'.containsBorrowShrRes ℓ₀ := by
  rcases hcon with ⟨id', v', hlook', hcon'⟩ | ⟨B, hB, hconB⟩
  · exact hmin.containsBorrowShrRes_of_state (Or.inl ⟨id', v', hlook', hcon'⟩)
  · by_cases hEq : B.absId = a
    · rw [eq_of_findAbs?_of_uniqueAbsAt hA huniq hB hEq] at hconB
      exact hmin.containsBorrowShrRes_of_vals (List.any_eq_true.mp hconB)
    · exact hmin.containsBorrowShrRes_of_state
        (Or.inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hEq⟩, hconB⟩)

theorem RewriteBorrowShrRes.freshSym_removeAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    {a : AbsId} {σ : SymId}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hf : (Ω₁.removeAbs a).FreshSym σ) :
    (Ω₂.removeAbs a).FreshSym σ := by
  induction hrew with
  | refl => exact hf
  | stepShr _ hlook hupd _ ih => exact State.FreshSym.of_update_removeAbs_noSym hlook hupd rfl ih
  | stepRes _ hlook hupd _ ih => exact State.FreshSym.of_update_removeAbs_noSym hlook hupd rfl ih

theorem RewriteBorrowShrRes.uniqueAbsAt_inv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {a : AbsId}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (huniq : Ω₂.UniqueAbsAt a) :
    Ω₁.UniqueAbsAt a := by
  induction hrew with
  | refl => exact huniq
  | stepShr _ _ hupd _ ih => exact ih (State.uniqueAbsAt_of_update_inv hupd huniq)
  | stepRes _ _ hupd _ ih => exact ih (State.uniqueAbsAt_of_update_inv hupd huniq)

theorem ReleaseAbsValsMin.pullback_borrowRes_step {bound : Nat} {Ω₁ Ω₂ Ω'_2 : State}
    {h : Hole} {ℓ₀ ℓ₁ : Loan} {τ : Ty} {a : AbsId} {A₂ : RegionAbs}
    (hlook : Ω₁.lookup h = some (.borrowRes ℓ₀ τ))
    (hupd : Ω₁.update h (.borrowRes ℓ₁ τ) = some Ω₂)
    (huniq : h.UniqueAbsIn Ω₁)
    (hA₂ : Ω₂.findAbs? a = some A₂)
    (hmin₂ : ReleaseAbsValsMin bound (Ω₂.removeAbs a) A₂.vals Ω'_2)
    (hfresh₁ : ∀ σ, bound < σ → (Ω₁.removeAbs a).FreshSym σ) :
    ∃ A₁ Ω'_1 h',
      Ω₁.findAbs? a = some A₁ ∧
      ReleaseAbsValsMin bound (Ω₁.removeAbs a) A₁.vals Ω'_1 ∧
      Ω'_1.lookup h' = some (.borrowRes ℓ₀ τ) ∧
      Ω'_1.update h' (.borrowRes ℓ₁ τ) = some Ω'_2 ∧
      h'.UniqueAbsIn Ω'_1 := by
  have hne : h.root.absId? ≠ some a :=
    Hole.root_absId?_ne_some_of_lookup_borrowRes
      (State.lookup_of_update hupd) hA₂ hmin₂.to_releaseAbsVals
  have hA₁ : Ω₁.findAbs? a = some A₂ := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₂
  have hlook_rem : (Ω₁.removeAbs a).lookup h = some (.borrowRes ℓ₀ τ) := by
    rw [State.lookup_removeAbs_ne_root Ω₁ hne, hlook]
  have hupd_rem : (Ω₁.removeAbs a).update h (.borrowRes ℓ₁ τ) = some (Ω₂.removeAbs a) :=
    State.update_removeAbs_ne_root hne hupd
  obtain ⟨Ω'_1, hmin₁, hlook_1', hupd_1'⟩ :=
    hmin₂.pullback_update_borrow hlook_rem hupd_rem (fun σ hgt _ => hfresh₁ σ hgt)
  exact ⟨A₂, Ω'_1, h, hA₁, hmin₁, hlook_1', hupd_1',
    (hmin₁.uniqueAbsIn_iff h).mpr (huniq.removeAbs a)⟩

theorem ReleaseAbsValsMin.pullback_rewriteBorrowShrRes {bound : Nat} {Ω₁ Ω₂ Ω'_2 : State}
    {ℓ₀ ℓ₁ : Loan} {a : AbsId} {A₂ : RegionAbs}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hA₂ : Ω₂.findAbs? a = some A₂)
    (hmin₂ : ReleaseAbsValsMin bound (Ω₂.removeAbs a) A₂.vals Ω'_2)
    (hfresh₁ : ∀ σ, bound < σ → (Ω₁.removeAbs a).FreshSym σ) :
    ∃ A₁ Ω'_1,
      Ω₁.findAbs? a = some A₁ ∧
      ReleaseAbsValsMin bound (Ω₁.removeAbs a) A₁.vals Ω'_1 ∧
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'_1 Ω'_2 := by
  induction hrew generalizing A₂ Ω'_2 with
  | refl => exact ⟨A₂, Ω'_2, hA₂, hmin₂, .refl Ω'_2⟩
  | stepShr hprev hlook hupd huniq ih =>
    obtain ⟨A_mid, Ω'_mid, h', hA_mid, hmin_mid, hlook', hupd', huniq'⟩ :=
      ReleaseAbsValsMin.pullback_borrowShr_step hlook hupd huniq hA₂ hmin₂
        (fun σ hgt => hprev.freshSym_removeAbs (hfresh₁ σ hgt))
    obtain ⟨A₁, Ω'_1, hA₁, hmin₁, hrew'⟩ := ih hA_mid hmin_mid
    exact ⟨A₁, Ω'_1, hA₁, hmin₁, .stepShr hrew' hlook' hupd' huniq'⟩
  | stepRes hprev hlook hupd huniq ih =>
    obtain ⟨A_mid, Ω'_mid, h', hA_mid, hmin_mid, hlook', hupd', huniq'⟩ :=
      ReleaseAbsValsMin.pullback_borrowRes_step hlook hupd huniq hA₂ hmin₂
        (fun σ hgt => hprev.freshSym_removeAbs (hfresh₁ σ hgt))
    obtain ⟨A₁, Ω'_1, hA₁, hmin₁, hrew'⟩ := ih hA_mid hmin_mid
    exact ⟨A₁, Ω'_1, hA₁, hmin₁, .stepRes hrew' hlook' hupd' huniq'⟩

theorem ReleaseAbsValsMin.not_containsLoanShr {bound : Nat} {Ω Ω' : State}
    {vs : List Val} {ℓ₀ : Loan}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω')
    (hno : ¬ Ω.containsLoanShr ℓ₀) :
    ¬ Ω'.containsLoanShr ℓ₀ := by
  induction hrel with
  | nil _ => exact hno
  | plain _ _ ih => exact ih hno
  | @sharedBorrow Ω₀ _ ℓ τ _ u _ _ _ ih =>
    apply ih
    rintro (⟨id', v', hlook', hcon'⟩ | hA)
    · simp only [State.set_apply] at hlook'
      split at hlook'
      · injection hlook' with hEq; subst hEq; simp [Val.containsLoanShr] at hcon'
      · exact hno (Or.inl ⟨id', v', hlook', hcon'⟩)
    · exact hno (Or.inr hA)
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ _ _ _ _ _ _ _ _ ih =>
    apply ih
    rintro (⟨id', v'', hlook', hcon'⟩ | hA)
    · simp only [State.set_apply] at hlook'
      split at hlook'
      · injection hlook' with hEq; subst hEq; simp [Val.containsLoanShr] at hcon'
      · exact hno (Or.inl ⟨id', v'', hlook', hcon'⟩)
    · exact hno (Or.inr hA)

theorem ReleaseAbsValsMin.pullback_rewriteBorrowShrRes_with_noMut
    {bound : Nat} {Ω₁ Ω₂ Ω'_2 : State}
    {ℓ₀ ℓ₁ : Loan} {a : AbsId} {A₂ : RegionAbs}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hA₂ : Ω₂.findAbs? a = some A₂)
    (huniq₂ : Ω₂.UniqueAbsAt a)
    (hmin₂ : ReleaseAbsValsMin bound (Ω₂.removeAbs a) A₂.vals Ω'_2)
    (hfresh₁ : ∀ σ, bound < σ → (Ω₁.removeAbs a).FreshSym σ) :
    ∃ A₁ Ω'_1,
      Ω₁.findAbs? a = some A₁ ∧
      ReleaseAbsValsMin bound (Ω₁.removeAbs a) A₁.vals Ω'_1 ∧
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'_1 Ω'_2 ∧
      (Ω'_1 = Ω'_2 ∨ (¬ Ω'_2.containsBorrowShrRes ℓ₀ → Ω'_2.FreshLoan ℓ₀)) := by
  rcases hnoMut with rfl | hfn
  · exact ⟨A₂, Ω'_2, hA₂, hmin₂, .refl Ω'_2, Or.inl rfl⟩
  · obtain ⟨A₁, Ω'_1, hA₁, hmin₁, hrew'⟩ :=
      ReleaseAbsValsMin.pullback_rewriteBorrowShrRes hrew hA₂ hmin₂ hfresh₁
    refine ⟨A₁, Ω'_1, hA₁, hmin₁, hrew', Or.inr (fun hnoBor' => ?_)⟩
    have hfresh₂ : Ω₂.FreshLoan ℓ₀ :=
      hfn (fun hcon => hnoBor' (hmin₂.containsBorrowShrRes_of_orig hA₂ huniq₂ hcon))
    have ⟨hA₂_mem, _⟩ := State.mem_abs_of_findAbs? hA₂
    exact ReleaseAbsValsMin.freshLoan hmin₂
      (fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' hfresh₂ hA₂_mem hw)
      (hfresh₂.of_removeAbs a)

/-- `Reorg.endAbstraction` commutes across `StateRel.reborrowSharedLoan`. -/
theorem endAbstraction_comm_reborrowSharedLoan {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {A : RegionAbs}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hA : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  let B_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }
  have hfreshAbs_r : Ω₃.FreshAbsId absId :=
    hrewSplits.freshAbsId (hrew.freshAbsId (State.freshAbsId_of_update hfreshAbs hupd))
  have hne_id : A.absId ≠ absId := by
    intro hEq
    rw [hEq, State.findAbs?_pushAbs_self hfreshAbs_r] at hA
    injection hA with hA_eq
    have hmem : Val.loanShr ℓ₀ v_keep ∈ A.vals := by rw [← hA_eq]; simp
    exact hrel_vals.not_loanShr_mem hmem
  have hA_r : Ω₃.findAbs? A.absId = some A := by
    rwa [State.findAbs?_pushAbs_ne Ω₃ hne_id] at hA
  have huniqA_r : Ω₃.UniqueAbsAt A.absId := State.uniqueAbsAt_of_pushAbsList huniqA
  let bound := max (Ω₃.removeAbs A.absId).maxSym
    (max (Ω₁.removeAbs A.absId).maxSym
      (max (Ω_l.removeAbs A.absId).maxSym (max v_fresh.maxSym h_loan.root.unnamedId)))
  obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel_m hrel_vals bound
  rw [State.removeAbs_pushAbs_ne Ω₃ hne_id.symm] at hmin
  let Ω'_r_min : State := { Ω'_min with abs := (Ω₃.removeAbs A.absId).abs }
  have hmin_r : ReleaseAbsValsMin bound (Ω₃.removeAbs A.absId) A.vals Ω'_r_min :=
    hmin.with_abs_of_maxSym_le (Nat.le_max_left _ _)
  have hfresh₁_bound : ∀ σ', bound < σ' → (Ω₁.removeAbs A.absId).FreshSym σ' :=
    fun σ' hgt => State.freshSym_of_maxSym_lt
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hgt)
  obtain ⟨A₂, Ω₂'_l, hA₂, hmin₂, hrewSplits'⟩ :=
    ReleaseAbsValsMin.pullback_rewriteBorrowShrList hrewSplits hA_r hmin_r
      (fun σ' hgt => hrew.freshSym_removeAbs (hfresh₁_bound σ' hgt))
  have huniqA_2 : Ω₂.UniqueAbsAt A.absId := hrewSplits.uniqueAbsAt_inv huniqA_r
  obtain ⟨A₁, Ω₁'_l, hA₁, hmin₁, hrew', hnoMut'⟩ :=
    ReleaseAbsValsMin.pullback_rewriteBorrowShrRes_with_noMut hrew hnoMut hA₂ huniqA_2 hmin₂
      hfresh₁_bound
  have hne : h_loan.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_lookup_loanShr'
      (State.lookup_of_update hupd) hA₁ hmin₁.to_releaseAbsVals
  have hA_l : Ω_l.findAbs? A.absId = some A₁ := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₁
  have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
    State.uniqueAbsAt_of_update_inv hupd (hrew.uniqueAbsAt_inv huniqA_2)
  have hlook_rem : (Ω_l.removeAbs A.absId).lookup h_loan = some (.loanShr ℓ₀ v) := by
    rw [State.lookup_removeAbs_ne_root Ω_l hne, hlook]
  have hupd_rem : (Ω_l.removeAbs A.absId).update h_loan (.loanShr ℓ₁ v_fresh) =
      some (Ω₁.removeAbs A.absId) :=
    State.update_removeAbs_ne_root hne hupd
  have hle_Ωl : (Ω_l.removeAbs A.absId).maxSym ≤ bound :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  obtain ⟨Ω'_l, hmin_l, hlook_l', hupd_l'⟩ :=
    hmin₁.pullback_update_borrow hlook_rem hupd_rem
      (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt hle_Ωl hgt))
  have ⟨hA₁_mem, hId₁⟩ := State.mem_abs_of_findAbs? hA_l
  have hfreshLoan_l' : Ω'_l.FreshLoan ℓ₁ :=
    ReleaseAbsValsMin.freshLoan hmin_l
      (fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' hfreshLoan hA₁_mem hw)
      (hfreshLoan.of_removeAbs A.absId)
  have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 := fun p hp =>
    ReleaseAbsValsMin.freshLoan hmin_l
      (fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' (hfreshSplits p hp) hA₁_mem hw)
      ((hfreshSplits p hp).of_removeAbs A.absId)
  have hfreshAbs_l' : Ω'_l.FreshAbsId absId :=
    hmin_l.freshAbsId (hfreshAbs.of_removeAbs A.absId)
  have hnoLoanShr' : ¬ Ω₁'_l.containsLoanShr ℓ₀ := by
    refine hmin₁.not_containsLoanShr ?_
    rintro (h | ⟨B, hB, hcon⟩)
    · exact hnoLoanShr (Or.inl h)
    · exact hnoLoanShr (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)
  have hle_vf : v_fresh.maxSym ≤ bound :=
    Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh splits :=
    hpart.mono_freshSym_le_maxSym (fun σ hle hfs =>
      hmin_l.freshSym_of_le_bound (Nat.le_trans hle hle_vf) (hfs.of_removeAbs A.absId))
  have hle_root : h_loan.root.unnamedId ≤ bound :=
    Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' :=
    fun _ hupd'_c ℓ' hℓ' =>
      hmin_l.not_contains_of_update_unit hlook hne hA_l hle_root
        (fun Ω_c hupd_c => huniqInner Ω_c hupd_c ℓ' hℓ') hupd'_c
  have huniq' : h_loan.UniqueAbsIn Ω'_l :=
    (hmin_l.uniqueAbsIn_iff h_loan).mpr (huniq.removeAbs A.absId)
  have hpush_eq : Ω'_r_min.pushAbs B_new = Ω'_min := by
    apply State.ext
    · intro _; rfl
    · exact hmin.abs_eq.symm
  refine ⟨Ω'_l, .step (hId₁ ▸ hA_l) (hId₁ ▸ hmin_l.to_releaseAbsVals) (hId₁ ▸ huniqA_l), ?_⟩
  have hstep := StateRelM.reborrowSharedLoan hlook_l' hpart' hfreshLoan_l' hfreshAbs_l'
    hupd_l' hnoLoanShr' hrew' hnoMut' hnodupInner huniqInner' huniq'
    hfreshSplits' hneSplits hnodupSplits hrewSplits' (regions := regions)
  rw [hpush_eq] at hstep
  exact hstep.trans₀ hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.mergeAbs` when `A_step.absId ≠ A_m.absId`. -/
theorem endAbstraction_comm_mergeAbs_ne {Ω_l Ω'_r : State} {A₀ A₁ A_m A_step : RegionAbs}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbs A₀ A₁ A_m)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId)
    (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_m.absId)
    (hnoDupShr : ∀ ℓ : Loan,
      A₁.containsBorrowShrRes ℓ = Bool.true → A_m.containsBorrowShrRes ℓ = Bool.false →
        ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false)
    (hne_m : A_step.absId ≠ A_m.absId)
    (hA : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).findAbs? A_step.absId = some A_step)
    (hrel_vals : ReleaseAbsVals
      ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).removeAbs A_step.absId)
      A_step.vals Ω'_r)
    (huniqA : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).UniqueAbsAt A_step.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A_step.absId Ω_l Ω'_l ∧ StateRelM 1 Ω'_l Ω'_r := by
  let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
  have hA_rem : Ω_rem.findAbs? A_step.absId = some A_step := by
    rwa [State.findAbs?_pushAbs_ne Ω_rem hne_m] at hA
  have hne₁ : A_step.absId ≠ A₁.absId := fun hEq => by
    change ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).findAbs? A_step.absId = some A_step at hA_rem
    rw [hEq, State.findAbs?_removeAbs_self] at hA_rem; contradiction
  have hA_rem₀ : (Ω_l.removeAbs A₀.absId).findAbs? A_step.absId = some A_step := by
    change ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).findAbs? A_step.absId = some A_step at hA_rem
    rwa [State.findAbs?_removeAbs_ne _ hne₁] at hA_rem
  have hne₀ : A_step.absId ≠ A₀.absId := fun hEq => by
    rw [hEq, State.findAbs?_removeAbs_self] at hA_rem₀; contradiction
  have hA_l : Ω_l.findAbs? A_step.absId = some A_step := by
    rwa [State.findAbs?_removeAbs_ne _ hne₀] at hA_rem₀
  have huniqA_rem : Ω_rem.UniqueAbsAt A_step.absId :=
    State.uniqueAbsAt_of_pushAbsList (As := [A_m]) huniqA
  have huniqA_l : Ω_l.UniqueAbsAt A_step.absId :=
    State.uniqueAbsAt_of_removeAbs_ne hne₀ (State.uniqueAbsAt_of_removeAbs_ne hne₁ huniqA_rem)
  let bound := max (Ω_l.removeAbs A_step.absId).maxSym (Ω_rem.removeAbs A_step.absId).maxSym
  obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel_m hrel_vals bound
  let Ω'_l : State := { Ω'_min with abs := (Ω_l.removeAbs A_step.absId).abs }
  have hmin_l : ReleaseAbsValsMin bound (Ω_l.removeAbs A_step.absId) A_step.vals Ω'_l :=
    hmin.with_abs_of_maxSym_le (Nat.le_max_left _ _)
  let Ω'_rem : State := (Ω'_l.removeAbs A₀.absId).removeAbs A₁.absId
  have hrem_abs_eq : Ω'_rem.abs = (Ω_rem.removeAbs A_step.absId).abs := by
    have hcomm : (Ω_l.removeAbs A_step.absId).removeAbs A₀.absId =
        (Ω_l.removeAbs A₀.absId).removeAbs A_step.absId := State.removeAbs_comm _ _ _
    have hcomm₂ : ((Ω_l.removeAbs A₀.absId).removeAbs A_step.absId).removeAbs A₁.absId =
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).removeAbs A_step.absId := State.removeAbs_comm _ _ _
    change (((Ω_l.removeAbs A_step.absId).removeAbs A₀.absId).removeAbs A₁.absId).abs = _
    rw [hcomm, hcomm₂]
  have hmin_rem : ReleaseAbsValsMin bound (Ω_rem.removeAbs A_step.absId) A_step.vals Ω'_rem := by
    have h := hmin.with_abs_of_maxSym_le (abs' := (Ω_rem.removeAbs A_step.absId).abs) (Nat.le_max_right _ _)
    have hEq : { Ω'_min with abs := (Ω_rem.removeAbs A_step.absId).abs } = Ω'_rem :=
      State.ext (fun _ => rfl) hrem_abs_eq.symm
    rwa [hEq] at h
  have hA₀' : Ω'_l.findAbs? A₀.absId = some A₀ := by
    change (Ω_l.removeAbs A_step.absId).findAbs? A₀.absId = some A₀
    rwa [State.findAbs?_removeAbs_ne Ω_l (Ne.symm hne₀)]
  have hA₁' : Ω'_l.findAbs? A₁.absId = some A₁ := by
    change (Ω_l.removeAbs A_step.absId).findAbs? A₁.absId = some A₁
    rwa [State.findAbs?_removeAbs_ne Ω_l (Ne.symm hne₁)]
  have hfreshAbs' : Ω'_rem.FreshAbsId A_m.absId := by
    change (Ω'_rem).FreshAbsId A_m.absId
    rintro ⟨B, hB, hId⟩
    rw [hrem_abs_eq] at hB
    exact (hfreshAbs.of_removeAbs A_step.absId) ⟨B, hB, hId⟩
  have hnoDupShr' : ∀ ℓ : Loan,
      A₁.containsBorrowShrRes ℓ = Bool.true → A_m.containsBorrowShrRes ℓ = Bool.false →
        ¬ Ω'_rem.containsLoanShr ℓ := by
    intro ℓ h₁ h₂
    refine hmin_rem.not_containsLoanShr ?_
    rintro (h | ⟨B, hB, hc⟩)
    · exact hnoDupShr ℓ h₁ h₂ (Or.inl h)
    · exact hnoDupShr ℓ h₁ h₂ (Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
  have ⟨hA_rem_mem, _⟩ := State.mem_abs_of_findAbs? hA_rem
  have hnoDupMut' : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
        Ω'_rem.FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false := by
    intro ℓ h₁ h₂
    obtain ⟨hf_rem, hc_m⟩ := hnoDupMut ℓ h₁ h₂
    refine ⟨ReleaseAbsValsMin.freshLoan hmin_rem
      (fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' hf_rem hA_rem_mem hw)
      (hf_rem.of_removeAbs A_step.absId), hc_m⟩
  have hpush_eq : Ω'_rem.pushAbs A_m = Ω'_min := by
    refine State.ext (fun _ => rfl) ?_
    calc (Ω'_rem.pushAbs A_m).abs
      _ = Ω'_rem.abs ++ [A_m] := rfl
      _ = (Ω_rem.removeAbs A_step.absId).abs ++ [A_m] := by rw [hrem_abs_eq]
      _ = ((Ω_rem.pushAbs A_m).removeAbs A_step.absId).abs := by
        rw [State.removeAbs_pushAbs_ne Ω_rem (Ne.symm hne_m)]; rfl
      _ = Ω'_min.abs := hmin.abs_eq.symm
  refine ⟨Ω'_l, .step hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
  have hstep := StateRelM.mergeAbs hA₀' hA₁' hne hmerge
    (huniq₀.removeAbs A_step.absId) (huniq₁.removeAbs A_step.absId)
    hfreshAbs' hnoDupShr' hnoDupMut'
  rw [hpush_eq] at hstep
  exact hstep.trans hrel_min

theorem StateRel.of_set_bot {Ω : State} {u : Unnamed} {τ : Ty}
    (hfresh : Ω (.unnamed u) = Option.none) :
    StateRel (Ω.set (.unnamed u) (.bot τ)) Ω := by
  have hstep := StateRel.toAbs (Ω_l := Ω.set (.unnamed u) (.bot τ)) (u := u) (As := [])
    (State.set_self Ω (.unnamed u) (.bot τ)) (.empty rfl) (by simp) (by simp)
  have hEq : ((Ω.set (.unnamed u) (.bot τ)).erase (.unnamed u)).pushAbsList [] = Ω := by
    rw [State.erase_set_of_none hfresh]
    exact State.ext (fun _ => rfl) (by simp [State.pushAbsList])
  rwa [hEq] at hstep

/-- `Reorg.endAbstraction` commutes across `StateRel.absEndDupSharedBorrow` when `A.absId = A_dup.absId`. -/
theorem endAbstraction_comm_absEndDupSharedBorrow_eq {Ω_l Ω'_r : State} {A_dup A : RegionAbs}
    {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
    (hA_dup : Ω_l.findAbs? A_dup.absId = some A_dup)
    (hvals : A_dup.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
    (hloan : ∃ h v, Ω_l.lookup h = some (.loanShr ℓ v))
    (huniq_dup : Ω_l.UniqueAbsAt A_dup.absId)
    (hEq_id : A.absId = A_dup.absId)
    (hA : (Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals
      ((Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).removeAbs A.absId)
      A.vals Ω'_r)
    (_huniqA : (Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).UniqueAbsAt A.absId) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨h_l, v_l, hlook_l⟩ := hloan
  have hA_eq : A = { A_dup with vals := pre ++ [.borrowShr ℓ τ₁] ++ suf } := by
    rw [hEq_id, State.findAbs?_updateAbsVals_self hA_dup] at hA
    exact (Option.some.inj hA).symm
  have hrem_eq : (Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).removeAbs A.absId =
      Ω_l.removeAbs A_dup.absId := by
    rw [hEq_id]
    exact State.removeAbs_updateAbsVals_self Ω_l A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)
  rw [hrem_eq, hA_eq] at hrel_vals
  let bound := h_l.root.unnamedId
  obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel hrel_vals bound
  obtain ⟨u_dup, hgt_dup, hfresh_dup⟩ := Ω'_min.exists_fresh_unnamed_gt bound
  have hperm : ((pre ++ [Val.borrowShr ℓ τ₁] ++ suf) ++ [Val.borrowShr ℓ τ₂]).Perm A_dup.vals := by
    rw [hvals]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      List.Perm.append_left pre (List.Perm.cons (Val.borrowShr ℓ τ₁) (List.perm_append_singleton (Val.borrowShr ℓ τ₂) suf))
  have hrel_dup : ReleaseAbsVals (Ω_l.removeAbs A_dup.absId) A_dup.vals
      (Ω'_min.set (.unnamed u_dup) (.borrowShr ℓ τ₂)) :=
    (hmin.to_releaseAbsVals.snoc_sharedBorrow hfresh_dup).of_perm hperm.symm
  have hne_loan : h_l.root.absId? ≠ some A_dup.absId := by
    intro heq
    obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_l
    cases hr : h_l.root with
    | id i => rw [hr] at heq; simp [HoleRoot.absId?] at heq
    | abs absId idx =>
      rw [hr] at heq h_eq
      simp only [HoleRoot.absId?, Option.some.injEq] at heq
      rw [heq, Hole.ofRoot] at h_eq; rw [h_eq] at hlook_l
      cases hlook₀ : Ω_l.lookup (.abs A_dup.absId idx) with
      | none => rw [State.lookup_append_none hlook₀] at hlook_l; contradiction
      | some w =>
        rw [State.lookup_append hlook₀] at hlook_l
        simp only [State.lookup, hA_dup] at hlook₀
        exact hrel_dup.not_lookup_loanShr (List.mem_of_getElem? hlook₀) hlook_l
  have hlook_min : Ω'_min.lookup h_l = some (.loanShr ℓ v_l) := by
    rw [hmin.lookup_eq (Nat.le_refl bound), State.lookup_removeAbs_ne_root Ω_l hne_loan, hlook_l]
  have hne_root_dup : h_l.root ≠ .id (.unnamed u_dup) := fun hEq => by
    have : h_l.root.unnamedId = u_dup := by rw [hEq]; rfl
    omega
  let Ω₁_l := Ω'_min.set (.unnamed u_dup) (.borrowShr ℓ τ₂)
  have hlook₁_loan : Ω₁_l.lookup h_l = some (.loanShr ℓ v_l) := by
    rw [State.lookup_set_ne_root Ω'_min _ hne_root_dup, hlook_min]
  have hlook₁_bor : Ω₁_l.lookup (.id (.unnamed u_dup)) = some (.borrowShr ℓ τ₂) :=
    State.set_self Ω'_min (.unnamed u_dup) (.borrowShr ℓ τ₂)
  have hupd₁_bot : Ω₁_l.update (.id (.unnamed u_dup)) (.bot (.ref 0 τ₂)) =
      some (Ω'_min.set (.unnamed u_dup) (.bot (.ref 0 τ₂))) := by
    simp [Ω₁_l, State.update, State.set_set_self]
  refine ⟨Ω'_min.set (.unnamed u_dup) (.bot (.ref 0 τ₂)),
    .seq (.endAbstraction (Or.inl rfl) hA_dup hrel_dup huniq_dup)
      (.endSharedReservedBorrow hlook₁_bor ⟨τ₂, Or.inl rfl⟩ rfl rfl hlook₁_loan hupd₁_bot),
    StateRel.trans (StateRel.of_set_bot hfresh_dup) hrel_min⟩

/-- `Reorg.endAbstraction` commutes across `StateRel.absEndSharedLoan` when `h.root.absId? = some A.absId`. -/
theorem endAbstraction_comm_absEndSharedLoan_eq {Ω_l Ω_r Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    {A : RegionAbs}
    (_hinAbs : h.insideAbs = Bool.true)
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ)
    (hupd : Ω_l.update h v = some Ω_r)
    (hfreshLoan : Ω_r.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn Ω_l)
    (_hne : h.root.absId? = some A.absId)
    (hA : Ω_r.findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r)
    (huniqA : Ω_r.UniqueAbsAt A.absId) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r :=
  ⟨Ω'_r,
    .seq (.endSharedLoan hlook hnoBor hupd (fun _ => hfreshLoan) huniq)
      (.endAbstraction (Or.inl rfl) hA hrel_vals huniqA),
    .refl Ω'_r⟩
theorem ReleaseAbsVals.snoc_plain {Ω Ω' : State} {vs : List Val} {v : Val}
    (hrel : ReleaseAbsVals Ω vs Ω') (hplain : v.hasNoLoansOrBorrows = Bool.true) :
    ReleaseAbsVals Ω (vs ++ [v]) Ω' := by
  induction hrel with
  | nil _ => exact .plain hplain (.nil _)
  | plain hp _ ih => exact .plain hp ih
  | sharedBorrow hf _ ih => exact .sharedBorrow hf ih
  | mutBorrow hfa hfs _ hsize hty hv' ih => exact .mutBorrow hfa hfs ih hsize hty hv'

theorem ReleaseAbsVals.snoc_mutBorrow {Ω Ω' : State} {vs : List Val}
    {ℓ : Loan} {v' : Val} {u : Unnamed} {σ : SymId} {τ : Ty}
    (hrel : ReleaseAbsVals Ω vs Ω')
    (hfreshAnon : Ω' (.unnamed u) = Option.none)
    (hfreshSym : Ω'.FreshSym σ)
    (hsize : v'.sizeof = τ.sizeof)
    (hty : v'.ty = τ)
    (hv' : v'.isPlainOrIgnored = Bool.true) :
    ReleaseAbsVals Ω (vs ++ [.borrowMut ℓ v']) (Ω'.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))) := by
  induction hrel with
  | nil _ => exact .mutBorrow hfreshAnon hfreshSym (.nil _) hsize hty hv'
  | plain hp _ ih => exact .plain hp (ih hfreshAnon hfreshSym)
  | sharedBorrow hf _ ih => exact .sharedBorrow hf (ih hfreshAnon hfreshSym)
  | mutBorrow hfa hfs _ hs ht hv ih =>
    exact .mutBorrow hfa hfs (ih hfreshAnon hfreshSym) hs ht hv

theorem ReleaseAbsVals.apply_of_set {Ω Ω' : State} {vs : List Val} {id : Ident} {w : Val}
    (hrel : ReleaseAbsVals (Ω.set id w) vs Ω') :
    Ω' id = some w := by
  generalize hΩ₀ : Ω.set id w = Ω₀ at hrel
  induction hrel generalizing Ω with
  | nil _ => subst hΩ₀; exact State.set_self _ _ _
  | plain _ _ ih => exact ih hΩ₀
  | @sharedBorrow _ _ ℓ τ _ u hf _ ih =>
    subst hΩ₀
    have hne : id ≠ .unnamed u := fun e => by rw [← e, State.set_self] at hf; cases hf
    exact ih (State.set_comm_of_ne Ω hne w (.borrowShr ℓ τ)).symm
  | @mutBorrow _ _ ℓ _ _ u σ τ hfa _ _ _ _ _ ih =>
    subst hΩ₀
    have hne : id ≠ .unnamed u := fun e => by rw [← e, State.set_self] at hfa; cases hfa
    exact ih (State.set_comm_of_ne Ω hne w (.borrowMut ℓ (.sym σ τ))).symm

theorem ReleaseAbsVals.set_comm_of_target_none {Ω Ω' : State} {vs : List Val} {id : Ident} {w : Val}
    (hrel : ReleaseAbsVals Ω vs Ω')
    (hnone : Ω' id = Option.none)
    (hnoSym : ∀ σ, w.containsSym σ = Bool.false) :
    ReleaseAbsVals (Ω.set id w) vs (Ω'.set id w) := by
  induction hrel with
  | nil _ => exact .nil _
  | plain hp _ ih => exact .plain hp (ih hnone)
  | @sharedBorrow Ω₀ _ ℓ τ _ u hf hrest ih =>
    have hne : id ≠ .unnamed u := fun e => by
      subst e; rw [hrest.apply_of_set] at hnone; cases hnone
    have hf' : (Ω₀.set id w) (.unnamed u) = Option.none := by
      rw [State.set_ne _ _ hne.symm, hf]
    have ih' := ih hnone
    rw [State.set_comm_of_ne Ω₀ hne.symm] at ih'
    exact .sharedBorrow hf' ih'
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ hfa hfs hrest hsize hty hv' ih =>
    have hne : id ≠ .unnamed u := fun e => by
      subst e; rw [hrest.apply_of_set] at hnone; cases hnone
    have hfa' : (Ω₀.set id w) (.unnamed u) = Option.none := by
      rw [State.set_ne _ _ hne.symm, hfa]
    have hfs' : (Ω₀.set id w).FreshSym σ := by
      rintro (⟨id', z, hget, hcon⟩ | hA)
      · by_cases heq : id' = id
        · subst heq; rw [State.set_self] at hget; injection hget with hz; subst hz
          rw [hnoSym] at hcon; cases hcon
        · rw [State.set_ne _ _ heq] at hget
          exact hfs (Or.inl ⟨id', z, hget, hcon⟩)
      · exact hfs (Or.inr hA)
    have ih' := ih hnone
    rw [State.set_comm_of_ne Ω₀ hne.symm] at ih'
    exact .mutBorrow hfa' hfs' ih' hsize hty hv'

theorem MergeAbs.decompose_no_loanShr {A₀ A₁ A_m : RegionAbs}
    (hmerge : MergeAbs A₀ A₁ A_m)
    (hnoShr : ∀ ℓ v, .loanShr ℓ v ∉ A_m.vals) :
    ∃ (vals₀_kept vals₁_kept : List Val) (cancels : List (Loan × Ty × Ty)),
      A_m.vals = vals₀_kept ++ vals₁_kept ∧
      A₀.vals.Perm (vals₀_kept ++ cancels.map (fun p => .loanMut p.1 p.2.1)) ∧
      A₁.vals.Perm (vals₁_kept ++ cancels.map (fun p => .borrowMut p.1 (.ignored p.2.2))) ∧
      (∀ p ∈ cancels, p.2.2.sizeof = p.2.1.sizeof) := by
  induction hmerge with
  | union B₀ B₁ _ =>
    exact ⟨B₀.vals, B₁.vals, [], rfl, by simp, by simp, by simp⟩
  | @sharedCancel _ _ _ ℓ τ v pre₁ suf₁ hloan hvals₁ hmerge' _ =>
    exfalso
    exact hnoShr ℓ v (MergeAbs.loanShr_mem_right (MergeAbs.sharedCancel hloan hvals₁ hmerge') hloan)
  | @mutCancel B₀ B₁ _ ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    obtain ⟨v₀, v₁, cs, hm, hp₀, hp₁, hs⟩ := ih hnoShr
    refine ⟨v₀, v₁, (ℓ, τ, τ) :: cs, hm, ?_, ?_, ?_⟩
    · rw [hvals₀, List.append_assoc]
      exact List.perm_middle.trans ((List.Perm.cons _ hp₀).trans List.perm_middle.symm)
    · rw [hvals₁, List.append_assoc]
      exact List.perm_middle.trans ((List.Perm.cons _ hp₁).trans List.perm_middle.symm)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · rfl
      · exact hs p hp'

/-- Same-type variant of `MergeAbs` where `mutCancel` cancels `.loanMut ℓ τ` with
    `.borrowMut ℓ (.ignored τ)` of the exact same type `τ`. -/
inductive MergeAbsSameTy : RegionAbs → RegionAbs → RegionAbs → Prop where
  | union (A₀ A₁ : RegionAbs) (absId : AbsId) :
      MergeAbsSameTy A₀ A₁
        { absId := absId, regions := A₀.regions ++ A₁.regions, vals := A₀.vals ++ A₁.vals }
  | mutCancel {A₀ A₁ A : RegionAbs} {ℓ : Loan} {τ : Ty} {pre₀ suf₀ pre₁ suf₁ : List Val}
      (hvals₀ : A₀.vals = pre₀ ++ [.loanMut ℓ τ] ++ suf₀)
      (hvals₁ : A₁.vals = pre₁ ++ [.borrowMut ℓ (.ignored τ)] ++ suf₁)
      (hmerge : MergeAbsSameTy { A₀ with vals := pre₀ ++ suf₀ } { A₁ with vals := pre₁ ++ suf₁ } A) :
      MergeAbsSameTy A₀ A₁ A
  | sharedCancel {A₀ A₁ A : RegionAbs} {ℓ : Loan} {τ : Ty} {v : Val} {pre₁ suf₁ : List Val}
      (hloan : .loanShr ℓ v ∈ A₀.vals)
      (hvals₁ : A₁.vals = pre₁ ++ [.borrowShr ℓ τ] ++ suf₁)
      (hmerge : MergeAbsSameTy A₀ { A₁ with vals := pre₁ ++ suf₁ } A) :
      MergeAbsSameTy A₀ A₁ A

theorem MergeAbsSameTy.decompose {A₀ A₁ A_m : RegionAbs}
    (hmerge : MergeAbsSameTy A₀ A₁ A_m) :
    ∃ (vals₀_kept vals₁_kept : List Val) (shrCancels : List (Loan × Ty)) (mutCancels : List (Loan × Ty)),
      A_m.vals = vals₀_kept ++ vals₁_kept ∧
      A₀.vals.Perm (vals₀_kept ++ mutCancels.map (fun p => .loanMut p.1 p.2)) ∧
      A₁.vals.Perm (vals₁_kept ++ shrCancels.map (fun p => .borrowShr p.1 p.2) ++
        mutCancels.map (fun p => .borrowMut p.1 (.ignored p.2))) ∧
      (∀ p ∈ shrCancels, ∃ v, .loanShr p.1 v ∈ vals₀_kept) := by
  induction hmerge with
  | union B₀ B₁ _ =>
    exact ⟨B₀.vals, B₁.vals, [], [], rfl, by simp, by simp, by simp⟩
  | @mutCancel B₀ B₁ _ ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    obtain ⟨v₀, v₁, scs, mcs, hm, hp₀, hp₁, hshr⟩ := ih
    refine ⟨v₀, v₁, scs, (ℓ, τ) :: mcs, hm, ?_, ?_, hshr⟩
    · rw [hvals₀, List.append_assoc]
      exact List.perm_middle.trans ((List.Perm.cons _ hp₀).trans List.perm_middle.symm)
    · rw [hvals₁, List.append_assoc]
      exact List.perm_middle.trans ((List.Perm.cons _ hp₁).trans List.perm_middle.symm)
  | @sharedCancel B₀ B₁ _ ℓ τ v pre₁ suf₁ hloan hvals₁ _ ih =>
    obtain ⟨v₀, v₁, scs, mcs, hm, hp₀, hp₁, hshr⟩ := ih
    have hv₀ : Val.loanShr ℓ v ∈ v₀ := by
      rcases List.mem_append.mp (hp₀.subset hloan) with h | h
      · exact h
      · obtain ⟨p, _, hp⟩ := List.mem_map.mp h; cases hp
    refine ⟨v₀, v₁, (ℓ, τ) :: scs, mcs, hm, hp₀, ?_, ?_⟩
    · rw [hvals₁, List.append_assoc]
      have hmid : (Val.borrowShr ℓ τ :: (v₁ ++ scs.map (fun p => .borrowShr p.1 p.2) ++
          mcs.map (fun p => .borrowMut p.1 (.ignored p.2)))).Perm
          (v₁ ++ ((ℓ, τ) :: scs).map (fun p => .borrowShr p.1 p.2) ++ mcs.map (fun p => .borrowMut p.1 (.ignored p.2))) := by
        simp only [List.map_cons, List.append_assoc]
        exact List.perm_middle.symm
      exact List.perm_middle.trans ((List.Perm.cons _ hp₁).trans hmid)
    · intro p' hp'
      rcases List.mem_cons.mp hp' with rfl | hp''
      · exact ⟨v, hv₀⟩
      · exact hshr p' hp''

theorem List.Perm.exists_getElem?_set {α : Type _} {l rest : List α} {x : α} (y : α)
    (hp : l.Perm (x :: rest)) :
    ∃ idx, l[idx]? = some x ∧ (l.set idx y).Perm (y :: rest) := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem (hp.mem_iff.mpr (.head rest))
  have htail : (pre ++ suf).Perm rest :=
    List.Perm.cons_inv (List.perm_middle.symm.trans hp)
  refine ⟨pre.length, ?_, ?_⟩
  · simp
  · rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
    exact List.perm_middle.trans (List.Perm.cons y htail)

def setMutCancelBor (Ω : State) (t : Unnamed × SymId × Loan × Ty) : State :=
  Ω.set (.unnamed t.1) (.borrowMut t.2.2.1 (.sym t.2.1 t.2.2.2))

theorem foldl_setMutCancelBor_abs (ts : List (Unnamed × SymId × Loan × Ty)) (Ω : State) :
    (ts.foldl setMutCancelBor Ω).abs = Ω.abs := by
  induction ts generalizing Ω with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem foldl_setMutCancelBor_apply_not_mem (ts : List (Unnamed × SymId × Loan × Ty))
    (Ω : State) {u : Unnamed} (hnot : u ∉ ts.map (·.1)) :
    (ts.foldl setMutCancelBor Ω) (.unnamed u) = Ω (.unnamed u) := by
  induction ts generalizing Ω with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : Ident.unnamed u ≠ .unnamed t.1 := fun e => hnot.1 (Ident.unnamed.inj e)
    rw [List.foldl_cons, ih _ hnot.2]
    exact State.set_ne Ω _ hne

theorem foldl_setMutCancelBor_set_not_mem (ts : List (Unnamed × SymId × Loan × Ty))
    (Ω : State) {u : Unnamed} (w : Val) (hnot : u ∉ ts.map (·.1)) :
    (ts.foldl setMutCancelBor Ω).set (.unnamed u) w =
      ts.foldl setMutCancelBor (Ω.set (.unnamed u) w) := by
  induction ts generalizing Ω with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : Ident.unnamed t.1 ≠ .unnamed u := fun e => hnot.1 (Ident.unnamed.inj e).symm
    simp only [List.foldl_cons, setMutCancelBor]
    rw [ih _ hnot.2, State.set_comm_of_ne Ω hne]

theorem foldl_setMutCancelBor_updateAbsVals (ts : List (Unnamed × SymId × Loan × Ty))
    (Ω : State) (a : AbsId) (vals' : List Val) :
    (ts.foldl setMutCancelBor Ω).updateAbsVals a vals' =
      ts.foldl setMutCancelBor (Ω.updateAbsVals a vals') := by
  induction ts generalizing Ω with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons, setMutCancelBor]
    have hcomm : (Ω.set (.unnamed t.1) (.borrowMut t.2.2.1 (.sym t.2.1 t.2.2.2))).updateAbsVals a vals' =
        (Ω.updateAbsVals a vals').set (.unnamed t.1) (.borrowMut t.2.2.1 (.sym t.2.1 t.2.2.2)) :=
      State.ext (fun _ => rfl) rfl
    rw [ih, hcomm]

theorem ReleaseAbsVals.append_mutCancels {Ω₀ Ω₁ : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω₀ vs Ω₁) (Ω_fin : State) (mcs : List (Loan × Ty)) :
    ∃ ts : List (Unnamed × SymId × Loan × Ty),
      ReleaseAbsVals Ω₀ (vs ++ mcs.map (fun p => .borrowMut p.1 (.ignored p.2)))
        (ts.foldl setMutCancelBor Ω₁) ∧
      ts.map (fun t => (t.2.2.1, t.2.2.2)) = mcs ∧
      (ts.map (·.1)).Nodup ∧
      (∀ t ∈ ts, Ω₁ (.unnamed t.1) = Option.none ∧ Ω_fin (.unnamed t.1) = Option.none) := by
  induction mcs generalizing vs Ω₁ with
  | nil =>
    exact ⟨[], by simpa using hrel, rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | cons p mcs ih =>
    rcases p with ⟨ℓ, τ⟩
    obtain ⟨u, hfresh₁, hfresh_fin⟩ := State.exists_common_fresh_unnamed Ω₁ Ω_fin
    obtain ⟨σ, _, hfreshSym⟩ := Ω₁.exists_fresh_sym_gt 0
    have hstep : ReleaseAbsVals Ω₀ (vs ++ [.borrowMut ℓ (.ignored τ)])
        (setMutCancelBor Ω₁ (u, σ, ℓ, τ)) :=
      hrel.snoc_mutBorrow hfresh₁ hfreshSym rfl rfl rfl
    obtain ⟨ts, hrel', hmap, hnodup, hfresh_ts⟩ := ih hstep
    have hu_not_mem : u ∉ ts.map (·.1) := by
      intro hmem
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
      have hnone := (hfresh_ts t ht).1
      simp [setMutCancelBor] at hnone
    refine ⟨(u, σ, ℓ, τ) :: ts, ?_, ?_, List.nodup_cons.mpr ⟨hu_not_mem, hnodup⟩, ?_⟩
    · simpa [List.append_assoc] using hrel'
    · simp [hmap]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨hfresh₁, hfresh_fin⟩
      · obtain ⟨hf₁, hff⟩ := hfresh_ts t ht'
        have hne : Ident.unnamed t.1 ≠ .unnamed u := fun e =>
          hu_not_mem (Ident.unnamed.inj e ▸ List.mem_map_of_mem ht')
        rw [setMutCancelBor, State.set_ne Ω₁ _ hne] at hf₁
        exact ⟨hf₁, hff⟩

theorem reorg_endMutCancelBors {Ω_base Ω_rem_cur Ω_fin Ω'_r : State}
    {B₀ : RegionAbs} {rest : List Val} {ts : List (Unnamed × SymId × Loan × Ty)}
    (hnodup : (ts.map (·.1)).Nodup)
    (hB₀ : Ω_base.findAbs? B₀.absId = some B₀)
    (huniq₀ : Ω_base.UniqueAbsAt B₀.absId)
    (hrem : Ω_base.removeAbs B₀.absId = Ω_rem_cur)
    (hperm : B₀.vals.Perm (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ rest))
    (hrel₀ : ReleaseAbsVals Ω_rem_cur rest Ω_fin)
    (hrel_fin : StateRel Ω_fin Ω'_r)
    (hfresh_fin : ∀ t ∈ ts, Ω_fin (.unnamed t.1) = Option.none) :
    ∃ Ω'_l, Reorg .llbcPlus (ts.foldl setMutCancelBor Ω_base) Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction ts generalizing Ω_base Ω_rem_cur Ω_fin B₀ rest with
  | nil =>
    have hrel_B₀ : ReleaseAbsVals (Ω_base.removeAbs B₀.absId) B₀.vals Ω_fin := by
      rw [hrem]; exact hrel₀.of_perm hperm
    exact ⟨Ω_fin, .endAbstraction (Or.inl rfl) hB₀ hrel_B₀ huniq₀, hrel_fin⟩
  | cons t ts ih =>
    rcases t with ⟨u, σ, ℓ, τ⟩
    obtain ⟨hu_not, hnodup'⟩ := List.nodup_cons.mp hnodup
    obtain ⟨idx, hget, hperm_set⟩ := List.Perm.exists_getElem?_set (.sym σ τ) hperm
    let Ω_cur := ((u, σ, ℓ, τ) :: ts).foldl setMutCancelBor Ω_base
    have hcur_abs : Ω_cur.findAbs? B₀.absId = some B₀ := by
      simp only [State.findAbs?, Ω_cur, foldl_setMutCancelBor_abs]; exact hB₀
    have hloan_cur : Ω_cur.lookup (.abs B₀.absId idx) = some (.loanMut ℓ τ) := by
      simp [State.lookup, hcur_abs, hget]
    have hbor_cur : Ω_cur.lookup (.id (.unnamed u)) = some (.borrowMut ℓ (.sym σ τ)) := by
      change Ω_cur (.unnamed u) = _
      simp only [Ω_cur, List.foldl_cons, foldl_setMutCancelBor_apply_not_mem ts _ hu_not,
        setMutCancelBor, State.set_self]
    let Ω₁_step := ts.foldl setMutCancelBor (Ω_base.set (.unnamed u) (.bot (.refMut 0 τ)))
    have hupd₁ : Ω_cur.update (.id (.unnamed u)) (.bot (.refMut 0 τ)) = some Ω₁_step := by
      simp only [State.update, Option.some.injEq]
      simp only [Ω_cur, List.foldl_cons, foldl_setMutCancelBor_set_not_mem ts _ (.bot (.refMut 0 τ)) hu_not,
        setMutCancelBor, State.set_set_self, Ω₁_step]
    let vals' := B₀.vals.set idx (.sym σ τ)
    let Ω_base' := (Ω_base.set (.unnamed u) (.bot (.refMut 0 τ))).updateAbsVals B₀.absId vals'
    have hupd₂ : Ω₁_step.update (.abs B₀.absId idx) (.sym σ τ) =
        some (ts.foldl setMutCancelBor Ω_base') := by
      have h₁_abs : Ω₁_step.findAbs? B₀.absId = some B₀ := by
        simp only [State.findAbs?, Ω₁_step, foldl_setMutCancelBor_abs]; exact hB₀
      have hlt : idx < B₀.vals.length := (List.getElem?_eq_some_iff.mp hget).1
      simp only [State.update, h₁_abs, hlt, ↓reduceIte, Option.some.injEq, Ω₁_step]
      exact foldl_setMutCancelBor_updateAbsVals ts (Ω_base.set (.unnamed u) (.bot (.refMut 0 τ))) B₀.absId vals'
    have huniq_cur : (Hole.abs B₀.absId idx).UniqueAbsIn Ω_cur := by
      simp only [Hole.UniqueAbsIn, Hole.absId?, State.UniqueAbsAt, Ω_cur, foldl_setMutCancelBor_abs]
      exact huniq₀
    have hstep_reorg : Reorg .llbcPlus Ω_cur (ts.foldl setMutCancelBor Ω_base') :=
      .endMutBorrow hloan_cur hbor_cur rfl rfl rfl hupd₁ hupd₂ rfl
        (fun _ => by simp [Val.hasPlainTy]) huniq_cur
        (eqUpToRegions_stateValTy_iff.mpr (.refl _))
    let B₀' : RegionAbs := { B₀ with vals := vals' }
    have hB₀' : Ω_base'.findAbs? B₀'.absId = some B₀' :=
      State.findAbs?_updateAbsVals_self hB₀ vals'
    have huniq₀' : Ω_base'.UniqueAbsAt B₀'.absId :=
      (State.uniqueAbsAt_updateAbsVals (Ω_base.set (.unnamed u) (.bot (.refMut 0 τ))) B₀.absId vals' B₀.absId).mpr huniq₀
    have hrem' : Ω_base'.removeAbs B₀'.absId = Ω_rem_cur.set (.unnamed u) (.bot (.refMut 0 τ)) := by
      change ((Ω_base.set (.unnamed u) (.bot (.refMut 0 τ))).updateAbsVals B₀.absId vals').removeAbs B₀.absId = _
      rw [State.removeAbs_updateAbsVals_self, State.removeAbs_set, hrem]
    have hperm' : B₀'.vals.Perm (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ (rest ++ [.sym σ τ])) := by
      have hmid : (Val.sym σ τ :: (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ rest)).Perm
          ((ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ rest) ++ [.sym σ τ]) :=
        (List.perm_append_singleton _ _).symm
      simpa only [List.append_assoc] using hperm_set.trans hmid
    have hfu : Ω_fin (.unnamed u) = Option.none := hfresh_fin (u, σ, ℓ, τ) (.head ts)
    have hrel₀' : ReleaseAbsVals (Ω_rem_cur.set (.unnamed u) (.bot (.refMut 0 τ))) (rest ++ [.sym σ τ])
        (Ω_fin.set (.unnamed u) (.bot (.refMut 0 τ))) :=
      (hrel₀.set_comm_of_target_none hfu (fun _ => rfl)).snoc_plain rfl
    have hrel_fin' : StateRel (Ω_fin.set (.unnamed u) (.bot (.refMut 0 τ))) Ω'_r :=
      StateRel.trans (StateRel.of_set_bot hfu) hrel_fin
    have hfresh_fin' : ∀ t' ∈ ts, (Ω_fin.set (.unnamed u) (.bot (.refMut 0 τ))) (.unnamed t'.1) = Option.none := by
      intro t' ht'
      have hne : Ident.unnamed t'.1 ≠ .unnamed u := fun e =>
        hu_not (Ident.unnamed.inj e ▸ List.mem_map_of_mem (f := (·.1)) ht')
      rw [State.set_ne Ω_fin _ hne]
      exact hfresh_fin t' (.tail _ ht')
    obtain ⟨Ω'_l, hreorg_rest, hrel_final⟩ :=
      ih hnodup' hB₀' huniq₀' hrem' hperm' hrel₀' hrel_fin' hfresh_fin'
    exact ⟨Ω'_l, .seq hstep_reorg hreorg_rest, hrel_final⟩

/-- `Reorg.endAbstraction` commutes across `StateRel.mergeAbs` (with `MergeAbsSameTy`)
    when `A_step.absId = A_m.absId`. -/
theorem endAbstraction_comm_mergeAbs_same_ty {Ω_l Ω'_r : State} {A₀ A₁ A_m A_step : RegionAbs}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbsSameTy A₀ A₁ A_m)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId)
    (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_m.absId)
    (hEq_m : A_step.absId = A_m.absId)
    (hA : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).findAbs? A_step.absId = some A_step)
    (hrel_vals : ReleaseAbsVals
      ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).removeAbs A_step.absId)
      A_step.vals Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
  have hA_step_eq : A_step = A_m := by
    rw [hEq_m, State.findAbs?_pushAbs_self hfreshAbs] at hA
    exact Option.some.inj hA.symm
  have hrem_eq : (Ω_rem.pushAbs A_m).removeAbs A_step.absId = Ω_rem := by
    rw [hEq_m]; exact State.removeAbs_pushAbs_self hfreshAbs
  rw [hrem_eq, hA_step_eq] at hrel_vals
  obtain ⟨v₀, v₁, scs, mcs, hm, hp₀, hp₁, hshr⟩ := hmerge.decompose
  rw [hm] at hrel_vals
  have hscs : scs = [] := by
    cases scs with
    | nil => rfl
    | cons p _ =>
      obtain ⟨v, hv⟩ := hshr p (.head _)
      exact False.elim (hrel_vals.not_loanShr_mem (List.mem_append_left v₁ hv))
  subst hscs
  have hrel_swapped : ReleaseAbsVals Ω_rem (v₁ ++ v₀) Ω'_r :=
    hrel_vals.of_perm List.perm_append_comm
  let bound := max (Ω_l.removeAbs A₁.absId).maxSym Ω_rem.maxSym
  obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel hrel_swapped bound
  obtain ⟨Ω_mid_min, hmin₁, hmin₀⟩ := ReleaseAbsValsMin.append_iff.mp hmin
  let Ω_mid_l : State := { Ω_mid_min with abs := (Ω_l.removeAbs A₁.absId).abs }
  have hmin₁_l : ReleaseAbsValsMin bound (Ω_l.removeAbs A₁.absId) v₁ Ω_mid_l :=
    hmin₁.with_abs_of_maxSym_le (Nat.le_max_left _ _)
  obtain ⟨ts, hrel₁_mcs, hmap_ts, hnodup_ts, hfresh_ts⟩ :=
    hmin₁_l.to_releaseAbsVals.append_mutCancels Ω'_min mcs
  have hp₁' : A₁.vals.Perm (v₁ ++ mcs.map (fun p => .borrowMut p.1 (.ignored p.2))) := by
    simpa using hp₁
  have hrel_A₁ : ReleaseAbsVals (Ω_l.removeAbs A₁.absId) A₁.vals
      (ts.foldl setMutCancelBor Ω_mid_l) :=
    hrel₁_mcs.of_perm hp₁'
  have hA₀_mid : Ω_mid_l.findAbs? A₀.absId = some A₀ := by
    change (Ω_l.removeAbs A₁.absId).findAbs? A₀.absId = some A₀
    rwa [State.findAbs?_removeAbs_ne Ω_l hne]
  have huniq₀_mid : Ω_mid_l.UniqueAbsAt A₀.absId := huniq₀.removeAbs A₁.absId
  have hrem_mid : Ω_mid_l.removeAbs A₀.absId = Ω_mid_min := by
    refine State.ext (fun _ => rfl) ?_
    change ((Ω_l.removeAbs A₁.absId).removeAbs A₀.absId).abs = Ω_mid_min.abs
    rw [State.removeAbs_comm]
    exact hmin₁.abs_eq.symm
  have hts_loans : ts.map (fun t => Val.loanMut t.2.2.1 t.2.2.2) =
      mcs.map (fun p => Val.loanMut p.1 p.2) := by
    rw [← hmap_ts, List.map_map]; rfl
  have hp₀' : A₀.vals.Perm (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ v₀) := by
    rw [hts_loans]; exact hp₀.trans List.perm_append_comm
  obtain ⟨Ω'_l, hreorg_rest, hrel_final⟩ :=
    reorg_endMutCancelBors hnodup_ts hA₀_mid huniq₀_mid hrem_mid hp₀'
      hmin₀.to_releaseAbsVals hrel_min (fun t ht => (hfresh_ts t ht).2)
  exact ⟨Ω'_l, .seq (.endAbstraction (Or.inl rfl) hA₁ hrel_A₁ huniq₁) hreorg_rest, hrel_final⟩

/-! ## `Val.stripLoansShr`, `IsEndAbsWithLoans`, and `CanEndAbsWithLoans` -/

/-- Recursively strip all `loan^s` wrappers throughout a value `v`. -/
def Val.stripLoansShr : Val → Val
  | .loanShr _ v => v.stripLoansShr
  | .pair v₀ v₁ => .pair v₀.stripLoansShr v₁.stripLoansShr
  | .left v τ => .left v.stripLoansShr τ
  | .right v τ => .right v.stripLoansShr τ
  | .borrowMut ℓ v => .borrowMut ℓ v.stripLoansShr
  | v => v

@[simp]
theorem Val.stripLoansShr_containsLoanShr (v : Val) (ℓ : Loan) :
    v.stripLoansShr.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [Val.stripLoansShr, Val.containsLoanShr]

@[simp]
theorem Val.stripLoansShr_allLoansShr (v : Val) :
    v.stripLoansShr.allLoansShr = [] := by
  induction v <;> simp_all [Val.stripLoansShr, Val.allLoansShr]

@[simp]
theorem Val.stripLoansShr_containsBorrowShrRes (v : Val) (ℓ : Loan) :
    v.stripLoansShr.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  induction v <;> simp_all [Val.stripLoansShr, Val.containsBorrowShrRes]

@[simp]
theorem Val.stripLoansShr_containsLoanMut (v : Val) (ℓ : Loan) :
    v.stripLoansShr.containsLoanMut ℓ = v.containsLoanMut ℓ := by
  induction v <;> simp_all [Val.stripLoansShr, Val.containsLoanMut]

@[simp]
theorem Val.stripLoansShr_containsBorrowMut (v : Val) (ℓ : Loan) :
    v.stripLoansShr.containsBorrowMut ℓ = v.containsBorrowMut ℓ := by
  induction v <;> simp_all [Val.stripLoansShr, Val.containsBorrowMut]

@[simp]
theorem Val.stripLoansShr_containsSym (v : Val) (σ : SymId) :
    v.stripLoansShr.containsSym σ = v.containsSym σ := by
  induction v <;> simp_all [Val.stripLoansShr, Val.containsSym]

@[simp]
theorem Val.stripLoansShr_sizeof (v : Val) :
    v.stripLoansShr.sizeof = v.sizeof := by
  induction v <;> simp_all [Val.stripLoansShr, Val.sizeof]

@[simp]
theorem Val.stripLoansShr_ty (v : Val) :
    v.stripLoansShr.ty = v.ty := by
  induction v <;> simp_all [Val.stripLoansShr, Val.ty]

@[simp]
theorem Val.stripLoansShr_hasNoBorrows (v : Val) :
    v.stripLoansShr.hasNoBorrows = v.hasNoBorrows := by
  induction v <;> simp_all [Val.stripLoansShr, Val.hasNoBorrows]

@[simp]
theorem Val.stripLoansShr_isEnvVal (v : Val) :
    v.stripLoansShr.isEnvVal = v.isEnvVal := by
  induction v <;> simp_all [Val.stripLoansShr, Val.isEnvVal]

theorem Val.containsLoan_eq_or_stripLoansShr (v : Val) (ℓ : Loan) :
    v.containsLoan ℓ = (v.containsLoanShr ℓ || v.stripLoansShr.containsLoan ℓ) := by
  induction v <;> simp_all [Val.stripLoansShr, Val.containsLoan, Val.containsLoanShr] <;> grind

theorem Val.stripLoansShr_eq_self_of_allLoansShr_nil {v : Val}
    (h : v.allLoansShr = []) : v.stripLoansShr = v := by
  induction v <;> simp_all [Val.stripLoansShr, Val.allLoansShr]

/-- Zero or more `Reorg.endSharedLoan` steps inside abstraction `a`, followed by
    `Reorg.endAbstraction` on `a`. -/
inductive IsEndAbsWithLoans (a : AbsId) : State → State → Prop where
  | endAbs {Ω Ω' : State} {A : RegionAbs}
      (hA : Ω.findAbs? a = some A)
      (hrel : ReleaseAbsVals (Ω.removeAbs a) A.vals Ω')
      (huniq : Ω.UniqueAbsAt a) :
      IsEndAbsWithLoans a Ω Ω'
  | endLoan {Ω Ω₁ Ω' : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hroot : h.root.absId? = some a)
      (hlook : Ω.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hupd : Ω.update h v = some Ω₁)
      (hfresh : Ω₁.FreshLoan ℓ)
      (huniq : h.UniqueAbsIn Ω)
      (hrest : IsEndAbsWithLoans a Ω₁ Ω') :
      IsEndAbsWithLoans a Ω Ω'

theorem IsEndAbsWithLoans.toReorg {a : AbsId} {Ω Ω' : State}
    (h : IsEndAbsWithLoans a Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  induction h with
  | @endAbs _ _ A hA hrel huniq =>
    have hId : A.absId = a :=
      eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA)
    exact .endAbstraction (Or.inl rfl) (hId ▸ hA) (hId ▸ hrel) (hId ▸ huniq)
  | endLoan _ hlook hnoBor hupd hfresh huniq _ ih =>
    exact .seq (.endSharedLoan hlook hnoBor hupd (fun _ => hfresh) huniq) ih

/-- Closed-form characterization of `IsEndAbsWithLoans a Ω Ω'`. -/
inductive CanEndAbsWithLoans (a : AbsId) (Ω Ω' : State) : Prop where
  | mk {A : RegionAbs}
      (hA : Ω.findAbs? a = some A)
      (huniq : Ω.UniqueAbsAt a)
      (hrel : ReleaseAbsVals (Ω.removeAbs a) (A.vals.map Val.stripLoansShr) Ω')
      (hnodup : (A.vals.flatMap Val.allLoansShr).Nodup)
      (hfresh : ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr,
        (Ω.removeAbs a).FreshLoan ℓ ∧
        ∀ w ∈ A.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false) :
      CanEndAbsWithLoans a Ω Ω'

theorem Val.update_loanShr_invariants {w u w' : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : w.lookup vh = some (.loanShr ℓ u))
    (hupd : w.update vh u = some w') :
    w'.stripLoansShr = w.stripLoansShr ∧
    w.allLoansShr.Perm (ℓ :: w'.allLoansShr) := by
  induction w generalizing vh w' with
  | lit l =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
  | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
  | left v τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
      rw [Val.update_prepend] at hupd
      rcases Option.map_eq_some_iff.mp hupd with ⟨v', hv', rfl⟩
      obtain ⟨hs, hp⟩ := ih hlook hv'
      exact ⟨by simp [Val.stripLoansShr, hs], hp⟩
  | right v τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
      rw [Val.update_prepend] at hupd
      rcases Option.map_eq_some_iff.mp hupd with ⟨v', hv', rfl⟩
      obtain ⟨hs, hp⟩ := ih hlook hv'
      exact ⟨by simp [Val.stripLoansShr, hs], hp⟩
  | borrowMut ℓ₀ v ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
      rw [Val.update_prepend] at hupd
      rcases Option.map_eq_some_iff.mp hupd with ⟨v', hv', rfl⟩
      obtain ⟨hs, hp⟩ := ih hlook hv'
      exact ⟨by simp [Val.stripLoansShr, hs], hp⟩
  | loanShr ℓ₀ v ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook
      rcases hlook with ⟨rfl, rfl⟩
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      exact ⟨rfl, List.Perm.refl _⟩
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
      rw [Val.update_prepend] at hupd
      rcases Option.map_eq_some_iff.mp hupd with ⟨v', hv', rfl⟩
      obtain ⟨hs, hp⟩ := ih hlook hv'
      exact ⟨hs, (List.Perm.cons ℓ₀ hp).trans (List.Perm.swap ℓ ℓ₀ _)⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
      · rw [Val.update_prepend] at hupd
        rcases Option.map_eq_some_iff.mp hupd with ⟨v₀', hv₀', rfl⟩
        obtain ⟨hs, hp⟩ := ih₀ hlook hv₀'
        exact ⟨by simp [Val.stripLoansShr, hs], hp.append_right _⟩
      · rw [Val.update_prepend] at hupd
        rcases Option.map_eq_some_iff.mp hupd with ⟨v₁', hv₁', rfl⟩
        obtain ⟨hs, hp⟩ := ih₁ hlook hv₁'
        refine ⟨by simp [Val.stripLoansShr, hs], ?_⟩
        exact (List.Perm.append_left v₀.allLoansShr hp).trans List.perm_middle

theorem Val.exists_lookup_loanShr_of_allLoansShr_ne_nil {w : Val}
    (hne : w.allLoansShr ≠ []) :
    ∃ vh ℓ u w', w.lookup vh = some (.loanShr ℓ u) ∧ w.update vh u = some w' := by
  induction w with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.allLoansShr] at hne
  | loanShr ℓ u _ =>
    exact ⟨.here, ℓ, u, u, rfl, rfl⟩
  | left v τ ih =>
    obtain ⟨vh, ℓ, u, v', hl, hu⟩ := ih hne
    exact ⟨Hole.ValHole.prepend .left vh, ℓ, u, .left v' τ,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
      by rw [Val.update_prepend]; simp [hu]⟩
  | right v τ ih =>
    obtain ⟨vh, ℓ, u, v', hl, hu⟩ := ih hne
    exact ⟨Hole.ValHole.prepend .right vh, ℓ, u, .right v' τ,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
      by rw [Val.update_prepend]; simp [hu]⟩
  | borrowMut ℓ₀ v ih =>
    obtain ⟨vh, ℓ, u, v', hl, hu⟩ := ih hne
    exact ⟨Hole.ValHole.prepend .borrowMut vh, ℓ, u, .borrowMut ℓ₀ v',
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
      by rw [Val.update_prepend]; simp [hu]⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    by_cases h₀ : v₀.allLoansShr = []
    · have h₁ : v₁.allLoansShr ≠ [] := by simpa [Val.allLoansShr, h₀] using hne
      obtain ⟨vh, ℓ, u, v₁', hl, hu⟩ := ih₁ h₁
      exact ⟨Hole.ValHole.prepend .snd vh, ℓ, u, .pair v₀ v₁',
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
        by rw [Val.update_prepend]; simp [hu]⟩
    · obtain ⟨vh, ℓ, u, v₀', hl, hu⟩ := ih₀ h₀
      exact ⟨Hole.ValHole.prepend .fst vh, ℓ, u, .pair v₀' v₁,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
        by rw [Val.update_prepend]; simp [hu]⟩

theorem List.map_set_eq_of_eq {α β : Type _} (f : α → β) {l : List α} {idx : Nat} {w w' : α}
    (hget : l[idx]? = some w) (heq : f w' = f w) :
    (l.set idx w').map f = l.map f := by
  induction l generalizing idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp [heq]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      simp [ih hget]

theorem List.flatMap_set_perm {α β : Type _} (f : α → List β) {l : List α} {idx : Nat}
    {w w' : α} {x : β}
    (hget : l[idx]? = some w) (hp : (f w).Perm (x :: f w')) :
    (l.flatMap f).Perm (x :: (l.set idx w').flatMap f) := by
  induction l generalizing idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simpa [List.flatMap_cons] using hp.append_right (tl.flatMap f)
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      simpa [List.flatMap_cons] using
        (List.Perm.append_left (f hd) (ih hget)).trans List.perm_middle

theorem IsEndAbsWithLoans.to_canEndAbsWithLoans {a : AbsId} {Ω Ω' : State}
    (h : IsEndAbsWithLoans a Ω Ω') : CanEndAbsWithLoans a Ω Ω' := by
  induction h with
  | @endAbs Ω₀ Ω' A hA hrel huniq =>
    have hall_nil : A.vals.flatMap Val.allLoansShr = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro w hw
      cases hls : w.allLoansShr with
      | nil => rfl
      | cons ℓ _ =>
        obtain ⟨vh, _, u, _, hlook_vh, _⟩ :=
          Val.exists_lookup_loanShr_of_allLoansShr_ne_nil (w := w) (by simp [hls])
        exact False.elim (hrel.not_lookup_loanShr hw hlook_vh)
    have hmap_eq : A.vals.map Val.stripLoansShr = A.vals := by
      have hall := List.flatMap_eq_nil_iff.mp hall_nil
      clear hA hrel hall_nil
      revert hall
      induction A.vals with
      | nil => intro _; rfl
      | cons hd tl ih_l =>
        intro hall
        simp [Val.stripLoansShr_eq_self_of_allLoansShr_nil (hall hd (.head tl)),
          ih_l (fun z hz => hall z (.tail hd hz))]
    exact ⟨hA, huniq, hmap_eq.symm ▸ hrel, by simp [hall_nil], by simp [hall_nil]⟩
  | @endLoan Ω₀ Ω₁ Ω' h_s ℓ v hroot hlook hnoBor hupd hfresh _ _ ih =>
    rcases ih with ⟨hA₁, huniq₁, hrel₁, hnodup₁, hfresh₁⟩
    obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_s
    cases hr : h_s.root with
    | id i => rw [hr] at hroot; simp [HoleRoot.absId?] at hroot
    | abs absId₀ idx =>
      rw [hr] at hroot h_eq
      simp only [HoleRoot.absId?, Option.some.injEq] at hroot
      rw [hroot] at h_eq
      simp only [Hole.ofRoot] at h_eq
      rw [h_eq] at hlook hupd
      cases hlook₀ : Ω₀.lookup (.abs a idx) with
      | none => rw [State.lookup_append_none hlook₀] at hlook; contradiction
      | some w =>
        rw [State.lookup_append hlook₀] at hlook
        obtain ⟨w', hw_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
        simp only [State.lookup] at hlook₀
        simp only [State.update] at hupd₀
        cases hA₀ : Ω₀.findAbs? a with
        | none => simp [hA₀] at hlook₀
        | some A₀ =>
          simp only [hA₀] at hlook₀ hupd₀
          have hlt : idx < A₀.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
          subst hupd₀
          have hId₀ : A₀.absId = a :=
            eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA₀)
          have hfind' : (Ω₀.updateAbsVals a (A₀.vals.set idx w')).findAbs? a =
              some { A₀ with vals := A₀.vals.set idx w' } := by
            simpa [hId₀] using State.findAbs?_updateAbsVals_self hA₀ (A₀.vals.set idx w')
          rw [hfind'] at hA₁; injection hA₁ with hA₁_eq; subst hA₁_eq
          obtain ⟨hstrip_eq, hperm_w⟩ := Val.update_loanShr_invariants hlook hw_upd
          have hmap_eq := List.map_set_eq_of_eq Val.stripLoansShr hlook₀ hstrip_eq
          have hrem_eq := State.removeAbs_updateAbsVals_self Ω₀ a (A₀.vals.set idx w')
          rw [hrem_eq, hmap_eq] at hrel₁
          have huniq₀ : Ω₀.UniqueAbsAt a :=
            (State.uniqueAbsAt_updateAbsVals Ω₀ a _ a).mp huniq₁
          have hperm_all := List.flatMap_set_perm Val.allLoansShr hlook₀ hperm_w
          have ⟨hA₁_mem, _⟩ := State.mem_abs_of_findAbs? hfind'
          have hℓ_not_in₁ : ℓ ∉ (A₀.vals.set idx w').flatMap Val.allLoansShr := by
            intro hmem
            obtain ⟨z, hz, hzl⟩ := List.mem_flatMap.mp hmem
            have hcon := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hzl)
            rw [State.FreshLoan.containsLoan_false_of_mem_abs' hfresh hA₁_mem hz] at hcon
            cases hcon
          have hnodup₀ : (A₀.vals.flatMap Val.allLoansShr).Nodup :=
            hperm_all.nodup_iff.mpr (List.nodup_cons.mpr ⟨hℓ_not_in₁, hnodup₁⟩)
          refine ⟨hA₀, huniq₀, hrel₁, hnodup₀, ?_⟩
          intro ℓ' hℓ'
          rcases List.mem_cons.mp (hperm_all.subset hℓ') with rfl | hℓ''
          · refine ⟨by rw [← hrem_eq]; exact hfresh.of_removeAbs a, ?_⟩
            rw [← hmap_eq]
            intro z hz
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
            have hcon_y := State.FreshLoan.containsLoan_false_of_mem_abs' hfresh hA₁_mem hy
            rw [Val.containsLoan_eq_or_stripLoansShr] at hcon_y
            exact (Bool.or_eq_false_iff.mp hcon_y).2
          · obtain ⟨hf_rem, hf_strip⟩ := hfresh₁ ℓ' hℓ''
            rw [hrem_eq] at hf_rem; rw [hmap_eq] at hf_strip
            exact ⟨hf_rem, hf_strip⟩

theorem CanEndAbsWithLoans.to_isEndAbsWithLoans_aux (n : Nat) :
    ∀ {a : AbsId} {Ω Ω' : State} {A : RegionAbs},
      (A.vals.flatMap Val.allLoansShr).length = n →
      Ω.findAbs? a = some A →
      Ω.UniqueAbsAt a →
      ReleaseAbsVals (Ω.removeAbs a) (A.vals.map Val.stripLoansShr) Ω' →
      (A.vals.flatMap Val.allLoansShr).Nodup →
      (∀ ℓ ∈ A.vals.flatMap Val.allLoansShr,
        (Ω.removeAbs a).FreshLoan ℓ ∧
        ∀ w ∈ A.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false) →
      IsEndAbsWithLoans a Ω Ω' := by
  induction n with
  | zero =>
    intro a Ω Ω' A hlen hA huniq hrel _ _
    have hall_nil : A.vals.flatMap Val.allLoansShr = [] := List.eq_nil_of_length_eq_zero hlen
    have hall := List.flatMap_eq_nil_iff.mp hall_nil
    have hmap_eq : A.vals.map Val.stripLoansShr = A.vals := by
      clear hA hrel hall_nil hlen
      revert hall
      induction A.vals with
      | nil => intro _; rfl
      | cons hd tl ih_l =>
        intro hall
        simp [Val.stripLoansShr_eq_self_of_allLoansShr_nil (hall hd (.head tl)),
          ih_l (fun z hz => hall z (.tail hd hz))]
    rw [hmap_eq] at hrel
    exact .endAbs hA hrel huniq
  | succ n ih =>
    intro a Ω Ω' A hlen hA huniq hrel hnodup hfresh
    have hne_all : A.vals.flatMap Val.allLoansShr ≠ [] := by intro e; simp [e] at hlen
    have hex_w : ∃ w ∈ A.vals, w.allLoansShr ≠ [] := by
      apply Classical.byContradiction
      intro hno
      apply hne_all
      rw [List.flatMap_eq_nil_iff]
      intro w hw
      exact Classical.byContradiction fun hne => hno ⟨w, hw, hne⟩
    obtain ⟨w, hw_mem, hw_ne⟩ := hex_w
    obtain ⟨pre, suf, hvals_eq⟩ := List.append_of_mem hw_mem
    let idx := pre.length
    have hget : A.vals[idx]? = some w := by simp [hvals_eq, idx]
    obtain ⟨vh, ℓ, u, w', hlook_vh, hupd_vh⟩ :=
      Val.exists_lookup_loanShr_of_allLoansShr_ne_nil hw_ne
    obtain ⟨hstrip_eq, hperm_w⟩ := Val.update_loanShr_invariants hlook_vh hupd_vh
    have hperm_all := List.flatMap_set_perm Val.allLoansShr hget hperm_w
    have hℓ_mem : ℓ ∈ A.vals.flatMap Val.allLoansShr := hperm_all.mem_iff.mpr (.head _)
    obtain ⟨hf_rem_ℓ, hf_strip_ℓ⟩ := hfresh ℓ hℓ_mem
    obtain ⟨hℓ_not_rest, hnodup'⟩ := List.nodup_cons.mp (hperm_all.nodup_iff.mp hnodup)
    let h_s := (Hole.abs a idx).append vh
    have hroot : h_s.root.absId? = some a := by simp [h_s, Hole.root_append, Hole.root, HoleRoot.absId?]
    have hlook₀ : Ω.lookup (.abs a idx) = some w := by simp [State.lookup, hA, hget]
    have hlook : Ω.lookup h_s = some (.loanShr ℓ u) := by
      rw [State.lookup_append hlook₀]; exact hlook_vh
    let vals' := A.vals.set idx w'
    let Ω₁ := Ω.updateAbsVals a vals'
    have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hget).1
    have hupd₀ : Ω.update (.abs a idx) w' = some Ω₁ := by
      simp [State.update, hA, hlt, Ω₁, vals']
    have hupd : Ω.update h_s u = some Ω₁ := by
      rw [State.update_append hlook₀ vh hupd_vh]; exact hupd₀
    have hnoBor : ¬ Ω.containsBorrowShrRes ℓ := by
      rintro (⟨id', z, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hf_rem_ℓ (Or.inl ⟨id', z, hg, Val.containsLoan_of_containsBorrowShrRes hc⟩)
      · by_cases heq : B.absId = a
        · have hBeq := uniqueAbsAt_eq_of_findAbs huniq hA _ hB heq
          subst hBeq
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
          rw [← Val.stripLoansShr_containsBorrowShrRes] at hzc
          have hcon := Val.containsLoan_of_containsBorrowShrRes hzc
          rw [hf_strip_ℓ z.stripLoansShr (List.mem_map_of_mem hz)] at hcon; cases hcon
        · exact hf_rem_ℓ (Or.inr ⟨B, List.mem_filter.mpr ⟨hB, by simpa using heq⟩,
            by obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
               exact List.any_eq_true.mpr ⟨z, hz, Val.containsLoan_of_containsBorrowShrRes hzc⟩⟩)
    have hId : A.absId = a :=
      eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA)
    have hA₁ : Ω₁.findAbs? a = some { A with vals := vals' } := by
      simpa [hId] using State.findAbs?_updateAbsVals_self hA vals'
    have huniq₁ : Ω₁.UniqueAbsAt a :=
      (State.uniqueAbsAt_updateAbsVals Ω a vals' a).mpr huniq
    have hrem₁ : Ω₁.removeAbs a = Ω.removeAbs a :=
      State.removeAbs_updateAbsVals_self Ω a vals'
    have hmap_eq : vals'.map Val.stripLoansShr = A.vals.map Val.stripLoansShr :=
      List.map_set_eq_of_eq Val.stripLoansShr hget hstrip_eq
    have hfresh₁_ℓ : Ω₁.FreshLoan ℓ := by
      rintro (⟨id', z, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hf_rem_ℓ (Or.inl ⟨id', z, hg, hc⟩)
      · by_cases heq : B.absId = a
        · have hBeq := uniqueAbsAt_eq_of_findAbs huniq₁ hA₁ B hB heq
          subst hBeq
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
          rw [Val.containsLoan_eq_or_stripLoansShr] at hzc
          rcases (Bool.or_eq_true _ _).mp hzc with hls | hst
          · exact hℓ_not_rest (List.mem_flatMap.mpr ⟨z, hz, Val.mem_allLoansShr_iff.mpr hls⟩)
          · have hst' := hf_strip_ℓ z.stripLoansShr (hmap_eq ▸ List.mem_map_of_mem hz)
            rw [hst'] at hst; cases hst
        · exact hf_rem_ℓ (Or.inr ⟨B, by rw [← hrem₁]; exact List.mem_filter.mpr ⟨hB, by simpa using heq⟩, hc⟩)
    have hlen' : (vals'.flatMap Val.allLoansShr).length = n := by
      have hp_len : (A.vals.flatMap Val.allLoansShr).length =
          (ℓ :: vals'.flatMap Val.allLoansShr).length := hperm_all.length_eq
      simp only [List.length_cons, hlen] at hp_len
      omega
    have huniq_s : h_s.UniqueAbsIn Ω := by
      simp [Hole.UniqueAbsIn, Hole.absId?_eq_root_absId?, hroot, huniq]
    refine .endLoan hroot hlook hnoBor hupd hfresh₁_ℓ huniq_s
      (ih hlen' hA₁ huniq₁ (by rwa [hrem₁, hmap_eq]) hnodup' ?_)
    intro ℓ' hℓ'
    have hmem₀ : ℓ' ∈ A.vals.flatMap Val.allLoansShr := hperm_all.mem_iff.mpr (.tail _ hℓ')
    obtain ⟨hf_r, hf_s⟩ := hfresh ℓ' hmem₀
    exact ⟨hrem₁.symm ▸ hf_r, hmap_eq.symm ▸ hf_s⟩

theorem CanEndAbsWithLoans.to_isEndAbsWithLoans {a : AbsId} {Ω Ω' : State}
    (h : CanEndAbsWithLoans a Ω Ω') : IsEndAbsWithLoans a Ω Ω' := by
  rcases h with ⟨hA, huniq, hrel, hnodup, hfresh⟩
  exact CanEndAbsWithLoans.to_isEndAbsWithLoans_aux _ rfl hA huniq hrel hnodup hfresh

end LeanDev.LLBCSharp
