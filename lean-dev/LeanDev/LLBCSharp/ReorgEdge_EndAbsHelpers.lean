import LeanDev.LLBCSharp.ReorgPreservation
import LeanDev.LLBCSharp.ReorgEdge_EndShrResBorrow

namespace LeanDev.LLBCSharp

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
  · have hne : Ident.unnamed u₁ ≠ .unnamed u₂ := fun h => heq (Ident.unnamed.inj h)
    let τ := Ty.ofSize v.sizeof
    have hlook₁ : (Ω.set (.unnamed u₁) v).lookup (.id (.unnamed u₁)) = some v :=
      Ω.set_self (.unnamed u₁) v
    have hupd₁ : (Ω.set (.unnamed u₁) v).update (.id (.unnamed u₁)) (.bot τ) =
        some (Ω.set (.unnamed u₁) (.bot τ)) := by
      simp [State.update, State.set_set_self]
    have hfresh₂ : (Ω.set (.unnamed u₁) (.bot τ)) (.unnamed u₂) = Option.none := by
      rw [State.set_ne _ _ hne.symm, hu₂]
    have hstep₁ : StateRelM 0 (Ω.set (.unnamed u₁) v)
        ((Ω.set (.unnamed u₁) (.bot τ)).set (.unnamed u₂) v) :=
      .moveValue hlook₁ hnoOuter rfl rfl hupd₁ hfresh₂ (Val.sizeof_ofSize v)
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
  | @sharedBorrow Ω₀ Ω₁ ℓ vs u hfresh _ ih =>
    obtain ⟨u', hu', hfresh_u'⟩ := Ω₀.exists_fresh_unnamed_gt (max bound u)
    have hbound_lt_u' : bound < u' := Nat.lt_of_le_of_lt (Nat.le_max_left bound u) hu'
    have hu_lt_u' : u < u' := Nat.lt_of_le_of_lt (Nat.le_max_right bound u) hu'
    have hne_u : Ident.unnamed u' ≠ .unnamed u := fun e => Nat.ne_of_gt hu_lt_u' (Ident.unnamed.inj e)
    obtain ⟨Ω'_min₀, hmin₀, hrel₀⟩ := ih u'
    let Ω_base := Ω'_min₀.erase (.unnamed u)
    have hmin_erased : ReleaseAbsValsMin u' Ω₀ vs Ω_base := by
      have h := hmin₀.erase_comm (id := .unnamed u) (Nat.le_of_lt hu_lt_u')
      rwa [State.erase_set_of_none hfresh] at h
    have hmin_step : ReleaseAbsValsMin bound Ω₀ (.borrowShr ℓ :: vs)
        (Ω_base.set (.unnamed u') (.borrowShr ℓ)) :=
      .sharedBorrow hbound_lt_u' hfresh_u'
        ((hmin_erased.set_comm (id := .unnamed u') (v₀ := .borrowShr ℓ)
          (Nat.le_refl u') (Nat.zero_le u')).mono (Nat.le_of_lt hbound_lt_u'))
    have hbase_u : Ω_base (.unnamed u) = Option.none := Ω'_min₀.erase_self (.unnamed u)
    have hbase_u' : Ω_base (.unnamed u') = Option.none := by
      rw [State.erase_ne Ω'_min₀ hne_u, hmin₀.apply_le_bound (id := .unnamed u') (Nat.le_refl u'),
          State.set_ne Ω₀ _ hne_u, hfresh_u']
    have hset_base_u : Ω_base.set (.unnamed u) (.borrowShr ℓ) = Ω'_min₀ := by
      apply State.set_erase_of_eq
      rw [hmin₀.apply_le_bound (id := .unnamed u) (Nat.le_of_lt hu_lt_u'), State.set_self]
    have hrel_rename : StateRelM 0 (Ω_base.set (.unnamed u') (.borrowShr ℓ)) Ω'_min₀ := by
      rw [← hset_base_u]; exact StateRelM.rename_unnamed hbase_u' hbase_u rfl
    exact ⟨Ω_base.set (.unnamed u') (.borrowShr ℓ), hmin_step, hrel_rename.trans₀ hrel₀⟩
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
  | @sharedBorrow _ _ ℓ _ u hgt hfresh _ ih =>
    subst hΩ₀
    have hne : id ≠ .unnamed u := fun e => by
      rw [← e, State.set_self] at hfresh; cases hfresh
    have hfresh₂ : (Ω.set id w₂) (.unnamed u) = none := by
      rw [State.set_ne _ _ hne.symm]
      rwa [State.set_ne _ _ hne.symm] at hfresh
    obtain ⟨hrel₂, hget⟩ := ih (State.set_comm_of_ne Ω hne w₁ (.borrowShr ℓ)).symm
    rw [← State.set_comm_of_ne Ω hne w₂ (.borrowShr ℓ)] at hrel₂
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
      v.sizeof = τ'.sizeof := by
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
          State.set_self _ _ _, ?_, hsize⟩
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
        obtain ⟨Ω₀', u', σ', τ', hrel₀, hlook', hupd', hsize'⟩ := ih hget hrest
        exact ⟨Ω₀', u', σ', τ', .plain hp hrel₀, hlook', hupd', hsize'⟩
      | sharedBorrow hgt hfresh hrest =>
        obtain ⟨Ω₀', u', σ', τ', hrel₀, hlook', hupd', hsize'⟩ := ih hget hrest
        exact ⟨Ω₀', u', σ', τ', .sharedBorrow hgt hfresh hrel₀, hlook', hupd', hsize'⟩
      | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        obtain ⟨Ω₀', u', σ', τ', hrel₀, hlook', hupd', hsize'⟩ := ih hget hrest
        exact ⟨Ω₀', u', σ', τ',
          .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrel₀ hsize hty hv',
          hlook', hupd', hsize'⟩

/-- `Reorg.endAbstraction` commutes across `StateRel.reborrowMutBorrow`. -/
theorem endAbstraction_comm_reborrowMutBorrow {Ω_l Ω₁ Ω'_r : State} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val} {τ : Ty} {u : Unnamed} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn Ω_l)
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
          obtain ⟨Ω'_l, u', σ', τ', hmin_l, hlook_u', hupd_u', hsize_τ'⟩ :=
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
          refine ⟨Ω'_l, .step (hId_l ▸ hA_l) (hId_l ▸ hmin_l.to_releaseAbsVals) (hId_l ▸ huniqA_l), ?_⟩
          exact StateRelM.trans₀
            (StateRelM.reborrowMutBorrow hlook_u' hfreshLoan_l' hupd_u' hfresh_u hsize_sym trivial)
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
      (StateRelM.reborrowMutBorrow hlook_l' hfreshLoan_l' hupd_l' hfresh_l' hsize huniq_l')
      hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.absEndDupSharedBorrow` when `A.absId ≠ A_dup.absId`. -/
theorem endAbstraction_comm_absEndDupSharedBorrow_ne {Ω_l Ω'_r : State} {A_dup A : RegionAbs}
    {ℓ : Loan} {pre suf : List Val}
    (hA_dup : Ω_l.findAbs? A_dup.absId = some A_dup)
    (hvals : A_dup.vals = pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ suf)
    (hloan : ∃ h v, Ω_l.lookup h = some (.loanShr ℓ v))
    (huniq_dup : Ω_l.UniqueAbsAt A_dup.absId)
    (hEq_id : A.absId ≠ A_dup.absId)
    (hA : (Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf)).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf)).UniqueAbsAt A.absId) :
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
  have hupd_eq : Ω'_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf) = Ω'_min := by
    refine State.ext (fun _ => rfl) ?_
    simp only [State.updateAbsVals, Ω'_l]
    exact hmin.abs_eq.symm
  refine ⟨Ω'_l, .step hA_l hrel_l huniqA_l, ?_⟩
  have hstep := StateRelM.absEndDupSharedBorrow hA_dup' hvals ⟨h_l, v_l, hlook_l'⟩ (huniq_dup.removeAbs A.absId)
  rw [hupd_eq] at hstep
  exact hstep.trans₀ hrel_min

private theorem ReleaseAbsVals.valHole_eq_here_of_lookup_borrowShr {Ω₀ Ω' : State}
    {vs : List Val} {w : Val} {vh : ValHole} {ℓ : Loan}
    (hrel : ReleaseAbsVals Ω₀ vs Ω') (hw : w ∈ vs)
    (hlook : w.lookup vh = some (.borrowShr ℓ)) : vh = .here := by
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

private theorem ReleaseAbsVals.not_lookup_borrowRes {Ω₀ Ω' : State}
    {vs : List Val} {w : Val} {vh : ValHole} {ℓ : Loan}
    (hrel : ReleaseAbsVals Ω₀ vs Ω') (hw : w ∈ vs)
    (hlook : w.lookup vh = some (.borrowRes ℓ)) : False := by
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

private theorem ReleaseAbsValsMin.of_set_borrowShr {bound : Nat} {Ω₀ Ω₁' : State}
    {vals : List Val} {idx : Nat} {ℓ₀ ℓ₁ : Loan}
    (hget : vals[idx]? = some (.borrowShr ℓ₀))
    (hmin : ReleaseAbsValsMin bound Ω₀ (vals.set idx (.borrowShr ℓ₁)) Ω₁') :
    ∃ Ω₀' u',
      ReleaseAbsValsMin bound Ω₀ vals Ω₀' ∧
      Ω₀'.lookup (.id (.unnamed u')) = some (.borrowShr ℓ₀) ∧
      Ω₀'.update (.id (.unnamed u')) (.borrowShr ℓ₁) = some Ω₁' := by
  induction vals generalizing idx Ω₀ with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp only [List.set_cons_zero] at hmin
      cases hmin with
      | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
      | @sharedBorrow _ _ _ _ u' hgt hfresh hrest =>
        obtain ⟨hrest₀, hget₁'⟩ := hrest.set_some_comm (w₂ := .borrowShr ℓ₀) (fun _ => rfl)
        refine ⟨Ω₁'.set (.unnamed u') (.borrowShr ℓ₀), u',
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

private theorem Hole.root_ne_unnamed_of_lookup_none {Ω : State} {h : Hole} {w : Val} {u : Unnamed}
    (hlook : Ω.lookup h = some w) (hfresh : Ω (.unnamed u) = none) :
    h.root ≠ .id (.unnamed u) := by
  intro hr
  obtain ⟨vh, heq⟩ := Hole.exists_root_append h
  rw [heq, hr, Hole.ofRoot, State.lookup_append_none (h := .id (.unnamed u)) hfresh] at hlook
  cases hlook

private theorem ReleaseAbsValsMin.pullback_update_borrow {bound : Nat} {Ω_l Ω_r Ω'_r : State}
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
  | @sharedBorrow Ω₀ _ ℓ _ u hgt hfresh _ ih =>
    have hne : h.root ≠ .id (.unnamed u) :=
      Hole.root_ne_unnamed_of_lookup_none (State.lookup_of_update hupd) hfresh
    have hfresh_l : Ω_l (.unnamed u) = none := by
      rw [← State.update_apply_ne_root hupd hne, hfresh]
    have hlook_set : (Ω_l.set (.unnamed u) (.borrowShr ℓ)).lookup h = some u_b := by
      rw [State.lookup_set_ne_root Ω_l (.borrowShr ℓ) hne, hlook]
    have hupd_set : (Ω_l.set (.unnamed u) (.borrowShr ℓ)).update h w_b =
        some (Ω₀.set (.unnamed u) (.borrowShr ℓ)) := by
      rw [State.update_set_ne_root Ω_l (.borrowShr ℓ) w_b hne, hupd]; rfl
    have hfresh_imp_set : ∀ σ, bound < σ →
        (Ω₀.set (.unnamed u) (.borrowShr ℓ)).FreshSym σ →
        (Ω_l.set (.unnamed u) (.borrowShr ℓ)).FreshSym σ := by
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

private theorem State.FreshSym.of_update_removeAbs_noSym {Ω₁ Ω₂ : State} {h : Hole} {u_b w_b : Val}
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

private theorem RewriteBorrowShr.freshSym_removeAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    {a : AbsId} {σ : SymId}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hf : (Ω₁.removeAbs a).FreshSym σ) :
    (Ω₂.removeAbs a).FreshSym σ := by
  induction hrew with
  | refl => exact hf
  | step _ hlook hupd _ ih => exact State.FreshSym.of_update_removeAbs_noSym hlook hupd rfl ih

private theorem ReleaseAbsValsMin.pullback_borrowShr_step {bound : Nat} {Ω₁ Ω₂ Ω'_2 : State}
    {h : Hole} {ℓ₀ ℓ₁ : Loan} {a : AbsId} {A₂ : RegionAbs}
    (hlook : Ω₁.lookup h = some (.borrowShr ℓ₀))
    (hupd : Ω₁.update h (.borrowShr ℓ₁) = some Ω₂)
    (huniq : h.UniqueAbsIn Ω₁)
    (hA₂ : Ω₂.findAbs? a = some A₂)
    (hmin₂ : ReleaseAbsValsMin bound (Ω₂.removeAbs a) A₂.vals Ω'_2)
    (hfresh₁ : ∀ σ, bound < σ → (Ω₁.removeAbs a).FreshSym σ) :
    ∃ A₁ Ω'_1 h',
      Ω₁.findAbs? a = some A₁ ∧
      ReleaseAbsValsMin bound (Ω₁.removeAbs a) A₁.vals Ω'_1 ∧
      Ω'_1.lookup h' = some (.borrowShr ℓ₀) ∧
      Ω'_1.update h' (.borrowShr ℓ₁) = some Ω'_2 ∧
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
        have hlook_wr : w_r.lookup vh = some (.borrowShr ℓ₁) := Val.lookup_of_update hw_upd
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
    have hlook_rem : (Ω₁.removeAbs a).lookup h = some (.borrowShr ℓ₀) := by
      rw [State.lookup_removeAbs_ne_root Ω₁ hne, hlook]
    have hupd_rem : (Ω₁.removeAbs a).update h (.borrowShr ℓ₁) = some (Ω₂.removeAbs a) :=
      State.update_removeAbs_ne_root hne hupd
    obtain ⟨Ω'_1, hmin₁, hlook_1', hupd_1'⟩ :=
      hmin₂.pullback_update_borrow hlook_rem hupd_rem (fun σ hgt _ => hfresh₁ σ hgt)
    exact ⟨A₂, Ω'_1, h, hA₁, hmin₁, hlook_1', hupd_1',
      (hmin₁.uniqueAbsIn_iff h).mpr (huniq.removeAbs a)⟩

private theorem RewriteBorrowShr.uniqueAbsAt_inv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {a : AbsId}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (huniq : Ω₂.UniqueAbsAt a) :
    Ω₁.UniqueAbsAt a := by
  induction hrew with
  | refl => exact huniq
  | step _ _ hupd _ ih => exact ih (State.uniqueAbsAt_of_update_inv hupd huniq)

private theorem ReleaseAbsValsMin.pullback_rewriteBorrowShr {bound : Nat} {Ω₁ Ω₂ Ω'_2 : State}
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

private theorem RewriteBorrowShrList.freshAbsId {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    {a : AbsId} (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hf : Ω₁.FreshAbsId a) :
    Ω₂.FreshAbsId a := by
  induction hrew with
  | nil => exact hf
  | cons hstep _ ih => exact ih (hstep.freshAbsId hf)

private theorem RewriteBorrowShrList.freshSym_removeAbs {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    {a : AbsId} {σ : SymId}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hf : (Ω₁.removeAbs a).FreshSym σ) :
    (Ω₂.removeAbs a).FreshSym σ := by
  induction hrew with
  | nil => exact hf
  | cons hstep _ ih => exact ih (hstep.freshSym_removeAbs hf)

private theorem RewriteBorrowShrList.uniqueAbsAt_inv {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    {a : AbsId} (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (huniq : Ω₂.UniqueAbsAt a) :
    Ω₁.UniqueAbsAt a := by
  induction hrew with
  | nil => exact huniq
  | cons hstep _ ih => exact hstep.uniqueAbsAt_inv (ih huniq)

private theorem ReleaseAbsValsMin.pullback_rewriteBorrowShrList {bound : Nat} {Ω₁ Ω₂ Ω'_2 : State}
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

private theorem ReleaseAbsValsMin.not_containsLoanShr_mut_borrowMut {bound : Nat} {Ω Ω' : State}
    {vs : List Val} {ℓ₀ : Loan}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω')
    (hvs : ∀ w ∈ vs, w.containsBorrowMut ℓ₀ = Bool.false)
    (hno : ¬ Ω.containsLoanShr ℓ₀ ∧ ¬ Ω.containsLoanMut ℓ₀ ∧ ¬ Ω.containsBorrowMut ℓ₀) :
    ¬ Ω'.containsLoanShr ℓ₀ ∧ ¬ Ω'.containsLoanMut ℓ₀ ∧ ¬ Ω'.containsBorrowMut ℓ₀ := by
  induction hrel with
  | nil _ => exact hno
  | plain _ _ ih => exact ih (fun w hw => hvs w (.tail _ hw)) hno
  | @sharedBorrow Ω₀ _ ℓ _ u _ _ _ ih =>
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

private theorem ReleaseAbsValsMin.not_contains_of_update_unit {bound : Nat} {Ω_l Ω'_l Ω'_c : State}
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

private theorem SharedReborrowVal.mono_freshSym_le_maxSym {Ω₁ Ω₂ : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω₁ v v_k v_f splits)
    (hfresh : ∀ σ : SymId, σ ≤ v_f.maxSym → Ω₁.FreshSym σ → Ω₂.FreshSym σ) :
    SharedReborrowVal Ω₂ v v_k v_f splits := by
  induction h with
  | lit l => exact .lit l
  | borrowShr ℓ => exact .borrowShr ℓ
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
    (hA : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  let B_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }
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

private theorem Hole.root_absId?_ne_some_of_lookup_borrowRes
    {Ω : State} {a : AbsId} {A : RegionAbs} {h : Hole} {ℓ : Loan} {Ω' : State}
    (hlook : Ω.lookup h = some (.borrowRes ℓ))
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

private theorem ReleaseAbsValsMin.containsBorrowShrRes_of_state {bound : Nat} {Ω Ω' : State}
    {vs : List Val} {ℓ₀ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω')
    (hcon : Ω.containsBorrowShrRes ℓ₀) :
    Ω'.containsBorrowShrRes ℓ₀ := by
  induction hmin with
  | nil _ => exact hcon
  | plain _ _ ih => exact ih hcon
  | @sharedBorrow Ω₀ _ ℓ _ u _ hfresh _ ih =>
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

private theorem ReleaseAbsValsMin.containsBorrowShrRes_of_vals {bound : Nat} {Ω Ω' : State}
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
  | @sharedBorrow Ω₀ _ ℓ _ u _ _ hrest ih =>
    rcases hcon with ⟨w, hw, hcon_w⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hrest.containsBorrowShrRes_of_state
        (Or.inl ⟨.unnamed u, .borrowShr ℓ, State.set_self _ _ _, hcon_w⟩)
    · exact ih ⟨w, hw', hcon_w⟩
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ _ _ _ _ _ _ _ hv' ih =>
    rcases hcon with ⟨w, hw, hcon_w⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · simp only [Val.containsBorrowShrRes] at hcon_w
      rw [Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows
        (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv') ℓ₀] at hcon_w; cases hcon_w
    · exact ih ⟨w, hw', hcon_w⟩

private theorem ReleaseAbsValsMin.containsBorrowShrRes_of_orig {bound : Nat} {Ω Ω' : State}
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

private theorem RewriteBorrowShrRes.freshSym_removeAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    {a : AbsId} {σ : SymId}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hf : (Ω₁.removeAbs a).FreshSym σ) :
    (Ω₂.removeAbs a).FreshSym σ := by
  induction hrew with
  | refl => exact hf
  | stepShr _ hlook hupd _ ih => exact State.FreshSym.of_update_removeAbs_noSym hlook hupd rfl ih
  | stepRes _ hlook hupd _ ih => exact State.FreshSym.of_update_removeAbs_noSym hlook hupd rfl ih

private theorem RewriteBorrowShrRes.uniqueAbsAt_inv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {a : AbsId}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (huniq : Ω₂.UniqueAbsAt a) :
    Ω₁.UniqueAbsAt a := by
  induction hrew with
  | refl => exact huniq
  | stepShr _ _ hupd _ ih => exact ih (State.uniqueAbsAt_of_update_inv hupd huniq)
  | stepRes _ _ hupd _ ih => exact ih (State.uniqueAbsAt_of_update_inv hupd huniq)

private theorem ReleaseAbsValsMin.pullback_borrowRes_step {bound : Nat} {Ω₁ Ω₂ Ω'_2 : State}
    {h : Hole} {ℓ₀ ℓ₁ : Loan} {a : AbsId} {A₂ : RegionAbs}
    (hlook : Ω₁.lookup h = some (.borrowRes ℓ₀))
    (hupd : Ω₁.update h (.borrowRes ℓ₁) = some Ω₂)
    (huniq : h.UniqueAbsIn Ω₁)
    (hA₂ : Ω₂.findAbs? a = some A₂)
    (hmin₂ : ReleaseAbsValsMin bound (Ω₂.removeAbs a) A₂.vals Ω'_2)
    (hfresh₁ : ∀ σ, bound < σ → (Ω₁.removeAbs a).FreshSym σ) :
    ∃ A₁ Ω'_1 h',
      Ω₁.findAbs? a = some A₁ ∧
      ReleaseAbsValsMin bound (Ω₁.removeAbs a) A₁.vals Ω'_1 ∧
      Ω'_1.lookup h' = some (.borrowRes ℓ₀) ∧
      Ω'_1.update h' (.borrowRes ℓ₁) = some Ω'_2 ∧
      h'.UniqueAbsIn Ω'_1 := by
  have hne : h.root.absId? ≠ some a :=
    Hole.root_absId?_ne_some_of_lookup_borrowRes
      (State.lookup_of_update hupd) hA₂ hmin₂.to_releaseAbsVals
  have hA₁ : Ω₁.findAbs? a = some A₂ := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₂
  have hlook_rem : (Ω₁.removeAbs a).lookup h = some (.borrowRes ℓ₀) := by
    rw [State.lookup_removeAbs_ne_root Ω₁ hne, hlook]
  have hupd_rem : (Ω₁.removeAbs a).update h (.borrowRes ℓ₁) = some (Ω₂.removeAbs a) :=
    State.update_removeAbs_ne_root hne hupd
  obtain ⟨Ω'_1, hmin₁, hlook_1', hupd_1'⟩ :=
    hmin₂.pullback_update_borrow hlook_rem hupd_rem (fun σ hgt _ => hfresh₁ σ hgt)
  exact ⟨A₂, Ω'_1, h, hA₁, hmin₁, hlook_1', hupd_1',
    (hmin₁.uniqueAbsIn_iff h).mpr (huniq.removeAbs a)⟩

private theorem ReleaseAbsValsMin.pullback_rewriteBorrowShrRes {bound : Nat} {Ω₁ Ω₂ Ω'_2 : State}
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

private theorem ReleaseAbsValsMin.not_containsLoanShr {bound : Nat} {Ω Ω' : State}
    {vs : List Val} {ℓ₀ : Loan}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω')
    (hno : ¬ Ω.containsLoanShr ℓ₀) :
    ¬ Ω'.containsLoanShr ℓ₀ := by
  induction hrel with
  | nil _ => exact hno
  | plain _ _ ih => exact ih hno
  | @sharedBorrow Ω₀ _ ℓ _ u _ _ _ ih =>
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

private theorem ReleaseAbsValsMin.pullback_rewriteBorrowShrRes_with_noMut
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
    (hA : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  let B_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }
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

private theorem StateRel.of_set_bot {Ω : State} {u : Unnamed} {τ : Ty}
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
    {ℓ : Loan} {pre suf : List Val}
    (hA_dup : Ω_l.findAbs? A_dup.absId = some A_dup)
    (hvals : A_dup.vals = pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ suf)
    (hloan : ∃ h v, Ω_l.lookup h = some (.loanShr ℓ v))
    (huniq_dup : Ω_l.UniqueAbsAt A_dup.absId)
    (hEq_id : A.absId = A_dup.absId)
    (hA : (Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals
      ((Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf)).removeAbs A.absId)
      A.vals Ω'_r)
    (_huniqA : (Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf)).UniqueAbsAt A.absId) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨h_l, v_l, hlook_l⟩ := hloan
  have hA_eq : A = { A_dup with vals := pre ++ [.borrowShr ℓ] ++ suf } := by
    rw [hEq_id, State.findAbs?_updateAbsVals_self hA_dup] at hA
    exact (Option.some.inj hA).symm
  have hrem_eq : (Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf)).removeAbs A.absId =
      Ω_l.removeAbs A_dup.absId := by
    rw [hEq_id]
    exact State.removeAbs_updateAbsVals_self Ω_l A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf)
  rw [hrem_eq, hA_eq] at hrel_vals
  let bound := h_l.root.unnamedId
  obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel hrel_vals bound
  obtain ⟨u_dup, hgt_dup, hfresh_dup⟩ := Ω'_min.exists_fresh_unnamed_gt bound
  have hperm : ((pre ++ [Val.borrowShr ℓ] ++ suf) ++ [Val.borrowShr ℓ]).Perm A_dup.vals := by
    rw [hvals]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      List.Perm.append_left pre (List.Perm.cons (Val.borrowShr ℓ) (List.perm_append_singleton (Val.borrowShr ℓ) suf))
  have hrel_dup : ReleaseAbsVals (Ω_l.removeAbs A_dup.absId) A_dup.vals
      (Ω'_min.set (.unnamed u_dup) (.borrowShr ℓ)) :=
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
  let Ω₁_l := Ω'_min.set (.unnamed u_dup) (.borrowShr ℓ)
  have hlook₁_loan : Ω₁_l.lookup h_l = some (.loanShr ℓ v_l) := by
    rw [State.lookup_set_ne_root Ω'_min _ hne_root_dup, hlook_min]
  have hlook₁_bor : Ω₁_l.lookup (.id (.unnamed u_dup)) = some (.borrowShr ℓ) :=
    State.set_self Ω'_min (.unnamed u_dup) (.borrowShr ℓ)
  have hupd₁_bot : Ω₁_l.update (.id (.unnamed u_dup)) .bot =
      some (Ω'_min.set (.unnamed u_dup) .bot) := by
    simp [Ω₁_l, State.update, State.set_set_self]
  refine ⟨Ω'_min.set (.unnamed u_dup) .bot,
    .seq (.endAbstraction (Or.inl rfl) hA_dup hrel_dup huniq_dup)
      (.endSharedReservedBorrow hlook₁_bor (Or.inl rfl) rfl rfl hlook₁_loan hupd₁_bot),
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
  | @sharedBorrow _ _ ℓ _ u hf _ ih =>
    subst hΩ₀
    have hne : id ≠ .unnamed u := fun e => by rw [← e, State.set_self] at hf; cases hf
    exact ih (State.set_comm_of_ne Ω hne w (.borrowShr ℓ)).symm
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
  | @sharedBorrow Ω₀ _ ℓ _ u hf hrest ih =>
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
  | @sharedCancel _ _ _ ℓ v pre₁ suf₁ hloan hvals₁ hmerge' _ =>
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
  | sharedCancel {A₀ A₁ A : RegionAbs} {ℓ : Loan} {v : Val} {pre₁ suf₁ : List Val}
      (hloan : .loanShr ℓ v ∈ A₀.vals)
      (hvals₁ : A₁.vals = pre₁ ++ [.borrowShr ℓ] ++ suf₁)
      (hmerge : MergeAbsSameTy A₀ { A₁ with vals := pre₁ ++ suf₁ } A) :
      MergeAbsSameTy A₀ A₁ A

theorem MergeAbsSameTy.decompose {A₀ A₁ A_m : RegionAbs}
    (hmerge : MergeAbsSameTy A₀ A₁ A_m) :
    ∃ (vals₀_kept vals₁_kept : List Val) (shrCancels : List Loan) (mutCancels : List (Loan × Ty)),
      A_m.vals = vals₀_kept ++ vals₁_kept ∧
      A₀.vals.Perm (vals₀_kept ++ mutCancels.map (fun p => .loanMut p.1 p.2)) ∧
      A₁.vals.Perm (vals₁_kept ++ shrCancels.map .borrowShr ++
        mutCancels.map (fun p => .borrowMut p.1 (.ignored p.2))) ∧
      (∀ ℓ ∈ shrCancels, ∃ v, .loanShr ℓ v ∈ vals₀_kept) := by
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
  | @sharedCancel B₀ B₁ _ ℓ v pre₁ suf₁ hloan hvals₁ _ ih =>
    obtain ⟨v₀, v₁, scs, mcs, hm, hp₀, hp₁, hshr⟩ := ih
    have hv₀ : Val.loanShr ℓ v ∈ v₀ := by
      rcases List.mem_append.mp (hp₀.subset hloan) with h | h
      · exact h
      · obtain ⟨p, _, hp⟩ := List.mem_map.mp h; cases hp
    refine ⟨v₀, v₁, ℓ :: scs, mcs, hm, hp₀, ?_, ?_⟩
    · rw [hvals₁, List.append_assoc]
      have hmid : (Val.borrowShr ℓ :: (v₁ ++ scs.map .borrowShr ++
          mcs.map (fun p => .borrowMut p.1 (.ignored p.2)))).Perm
          (v₁ ++ (ℓ :: scs).map .borrowShr ++ mcs.map (fun p => .borrowMut p.1 (.ignored p.2))) := by
        simp only [List.map_cons, List.append_assoc]
        exact List.perm_middle.symm
      exact List.perm_middle.trans ((List.Perm.cons _ hp₁).trans hmid)
    · intro ℓ' hℓ'
      rcases List.mem_cons.mp hℓ' with rfl | hℓ''
      · exact ⟨v, hv₀⟩
      · exact hshr ℓ' hℓ''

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
    let Ω₁_step := ts.foldl setMutCancelBor (Ω_base.set (.unnamed u) .bot)
    have hupd₁ : Ω_cur.update (.id (.unnamed u)) .bot = some Ω₁_step := by
      simp only [State.update, Option.some.injEq]
      simp only [Ω_cur, List.foldl_cons, foldl_setMutCancelBor_set_not_mem ts _ .bot hu_not,
        setMutCancelBor, State.set_set_self, Ω₁_step]
    let vals' := B₀.vals.set idx (.sym σ τ)
    let Ω_base' := (Ω_base.set (.unnamed u) .bot).updateAbsVals B₀.absId vals'
    have hupd₂ : Ω₁_step.update (.abs B₀.absId idx) (.sym σ τ) =
        some (ts.foldl setMutCancelBor Ω_base') := by
      have h₁_abs : Ω₁_step.findAbs? B₀.absId = some B₀ := by
        simp only [State.findAbs?, Ω₁_step, foldl_setMutCancelBor_abs]; exact hB₀
      have hlt : idx < B₀.vals.length := (List.getElem?_eq_some_iff.mp hget).1
      simp only [State.update, h₁_abs, hlt, ↓reduceIte, Option.some.injEq, Ω₁_step]
      exact foldl_setMutCancelBor_updateAbsVals ts (Ω_base.set (.unnamed u) .bot) B₀.absId vals'
    have huniq_cur : (Hole.abs B₀.absId idx).UniqueAbsIn Ω_cur := by
      simp only [Hole.UniqueAbsIn, Hole.absId?, State.UniqueAbsAt, Ω_cur, foldl_setMutCancelBor_abs]
      exact huniq₀
    have hstep_reorg : Reorg .llbcPlus Ω_cur (ts.foldl setMutCancelBor Ω_base') :=
      .endMutBorrow hloan_cur hbor_cur rfl rfl rfl hupd₁ hupd₂ rfl
        (fun _ => by simp [Val.hasPlainTy]) huniq_cur
    let B₀' : RegionAbs := { B₀ with vals := vals' }
    have hB₀' : Ω_base'.findAbs? B₀'.absId = some B₀' :=
      State.findAbs?_updateAbsVals_self hB₀ vals'
    have huniq₀' : Ω_base'.UniqueAbsAt B₀'.absId :=
      (State.uniqueAbsAt_updateAbsVals (Ω_base.set (.unnamed u) .bot) B₀.absId vals' B₀.absId).mpr huniq₀
    have hrem' : Ω_base'.removeAbs B₀'.absId = Ω_rem_cur.set (.unnamed u) .bot := by
      change ((Ω_base.set (.unnamed u) .bot).updateAbsVals B₀.absId vals').removeAbs B₀.absId = _
      rw [State.removeAbs_updateAbsVals_self, State.removeAbs_set, hrem]
    have hperm' : B₀'.vals.Perm (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ (rest ++ [.sym σ τ])) := by
      have hmid : (Val.sym σ τ :: (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ rest)).Perm
          ((ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ rest) ++ [.sym σ τ]) :=
        (List.perm_append_singleton _ _).symm
      simpa only [List.append_assoc] using hperm_set.trans hmid
    have hfu : Ω_fin (.unnamed u) = Option.none := hfresh_fin (u, σ, ℓ, τ) (.head ts)
    have hrel₀' : ReleaseAbsVals (Ω_rem_cur.set (.unnamed u) .bot) (rest ++ [.sym σ τ])
        (Ω_fin.set (.unnamed u) .bot) :=
      (hrel₀.set_comm_of_target_none hfu (fun _ => rfl)).snoc_plain rfl
    have hrel_fin' : StateRel (Ω_fin.set (.unnamed u) .bot) Ω'_r :=
      StateRel.trans (StateRel.of_set_bot hfu) hrel_fin
    have hfresh_fin' : ∀ t' ∈ ts, (Ω_fin.set (.unnamed u) .bot) (.unnamed t'.1) = Option.none := by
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
    | cons ℓ _ =>
      obtain ⟨v, hv⟩ := hshr ℓ (.head _)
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
  | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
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

/-! ## `IsEndAbsOrLoanSeq` and `IsEndAbsWithLoans` Commutation Helpers -/

/-- Sequence of commutable left-hand `Reorg .llbcPlus` steps produced when commuting
    `IsEndAbsWithLoans` across `MergeAbsSameTy`, `reborrowSharedBorrow`, and `reborrowSharedLoan`. -/
inductive IsEndAbsOrLoanSeq : State → State → Prop where
  | refl (Ω : State) : IsEndAbsOrLoanSeq Ω Ω
  | trans {Ω₀ Ω₁ Ω₂ : State} :
      IsEndAbsOrLoanSeq Ω₀ Ω₁ → IsEndAbsOrLoanSeq Ω₁ Ω₂ → IsEndAbsOrLoanSeq Ω₀ Ω₂
  | endAbs {a : AbsId} {Ω Ω' : State} : IsEndAbsWithLoans a Ω Ω' → IsEndAbsOrLoanSeq Ω Ω'
  | shrResBor {Ω Ω' : State} : IsZeroOrOneEndSharedReservedBorrow Ω Ω' → IsEndAbsOrLoanSeq Ω Ω'
  | mutBor {Ω Ω' : State} : IsZeroOrOneEndMutBorrow Ω Ω' → IsEndAbsOrLoanSeq Ω Ω'
  | shrLoanNotAbs {Ω Ω' : State} : IsZeroOrOneEndSharedLoanNotAbs Ω Ω' → IsEndAbsOrLoanSeq Ω Ω'

theorem IsEndAbsOrLoanSeq.toReorg {Ω Ω' : State}
    (h : IsEndAbsOrLoanSeq Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  induction h with
  | refl Ω => exact .none Ω
  | trans _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | endAbs h => exact h.toReorg
  | shrResBor h => exact h.toReorg
  | mutBor h => exact h.toReorg
  | shrLoanNotAbs h => exact h.toReorg

/-- Closure of `IsZeroOrOneEndSharedLoanNotAbs` (zero or more non-abstraction `endSharedLoan` steps,
    with no `endAbstraction` steps). -/
inductive IsEndLoanNotAbsSeq : State → State → Prop where
  | refl (Ω : State) : IsEndLoanNotAbsSeq Ω Ω
  | step {Ω₀ Ω₁ Ω₂ : State} :
      IsZeroOrOneEndSharedLoanNotAbs Ω₀ Ω₁ → IsEndLoanNotAbsSeq Ω₁ Ω₂ → IsEndLoanNotAbsSeq Ω₀ Ω₂

theorem IsEndLoanNotAbsSeq.toReorg {Ω Ω' : State}
    (h : IsEndLoanNotAbsSeq Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  induction h with
  | refl Ω => exact .none Ω
  | step h₁ _ ih => exact .seq h₁.toReorg ih

theorem IsEndLoanNotAbsSeq.toEndAbsOrLoanSeq {Ω Ω' : State}
    (h : IsEndLoanNotAbsSeq Ω Ω') : IsEndAbsOrLoanSeq Ω Ω' := by
  induction h with
  | refl Ω => exact .refl Ω
  | step h₁ _ ih => exact .trans (.shrLoanNotAbs h₁) ih

private theorem List.Perm.flatMap_perm {α β : Type _} (f : α → List β) {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction hp with
  | nil => exact .nil
  | cons x _ ih => simpa only [List.flatMap_cons] using ih.append_left (f x)
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right (l.flatMap f)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def setShrCancelBor (Ω : State) (s : Unnamed × Loan) : State :=
  Ω.set (.unnamed s.1) (.borrowShr s.2)

private theorem foldl_setShrCancelBor_abs (ss : List (Unnamed × Loan)) (Ω : State) :
    (ss.foldl setShrCancelBor Ω).abs = Ω.abs := by
  induction ss generalizing Ω with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem foldl_setShrCancelBor_apply_not_mem (ss : List (Unnamed × Loan))
    (Ω : State) {u : Unnamed} (hnot : u ∉ ss.map (·.1)) :
    (ss.foldl setShrCancelBor Ω) (.unnamed u) = Ω (.unnamed u) := by
  induction ss generalizing Ω with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : Ident.unnamed u ≠ .unnamed s.1 := fun e => hnot.1 (Ident.unnamed.inj e)
    rw [List.foldl_cons, ih _ hnot.2]
    exact State.set_ne Ω _ hne

private theorem foldl_setShrCancelBor_set_not_mem (ss : List (Unnamed × Loan))
    (Ω : State) {u : Unnamed} (w : Val) (hnot : u ∉ ss.map (·.1)) :
    (ss.foldl setShrCancelBor Ω).set (.unnamed u) w =
      ss.foldl setShrCancelBor (Ω.set (.unnamed u) w) := by
  induction ss generalizing Ω with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : Ident.unnamed s.1 ≠ .unnamed u := fun e => hnot.1 (Ident.unnamed.inj e).symm
    simp only [List.foldl_cons, setShrCancelBor]
    rw [ih _ hnot.2, State.set_comm_of_ne Ω hne]

private theorem ReleaseAbsVals.append_shrCancels {Ω₀ Ω₁ : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω₀ vs Ω₁) (Ω_fin : State) (scs : List Loan) :
    ∃ ss : List (Unnamed × Loan),
      ReleaseAbsVals Ω₀ (vs ++ scs.map .borrowShr) (ss.foldl setShrCancelBor Ω₁) ∧
      ss.map (·.2) = scs ∧
      (ss.map (·.1)).Nodup ∧
      (∀ s ∈ ss, Ω₁ (.unnamed s.1) = Option.none ∧ Ω_fin (.unnamed s.1) = Option.none) := by
  induction scs generalizing vs Ω₁ with
  | nil =>
    exact ⟨[], by simpa using hrel, rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | cons ℓ scs ih =>
    obtain ⟨u, hfresh₁, hfresh_fin⟩ := State.exists_common_fresh_unnamed Ω₁ Ω_fin
    have hstep : ReleaseAbsVals Ω₀ (vs ++ [.borrowShr ℓ]) (setShrCancelBor Ω₁ (u, ℓ)) :=
      hrel.snoc_sharedBorrow hfresh₁
    obtain ⟨ss, hrel', hmap, hnodup, hfresh_ss⟩ := ih hstep
    have hu_not_mem : u ∉ ss.map (·.1) := by
      intro hmem
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmem
      have hnone := (hfresh_ss s hs).1
      simp [setShrCancelBor] at hnone
    refine ⟨(u, ℓ) :: ss, ?_, ?_, List.nodup_cons.mpr ⟨hu_not_mem, hnodup⟩, ?_⟩
    · simpa [List.append_assoc] using hrel'
    · simp [hmap]
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨hfresh₁, hfresh_fin⟩
      · obtain ⟨hf₁, hff⟩ := hfresh_ss s hs'
        have hne : Ident.unnamed s.1 ≠ .unnamed u := fun e =>
          hu_not_mem (Ident.unnamed.inj e ▸ List.mem_map_of_mem hs')
        rw [setShrCancelBor, State.set_ne Ω₁ _ hne] at hf₁
        exact ⟨hf₁, hff⟩

private theorem State.FreshLoan.of_set_bot {Ω : State} {id : Ident} {τ : Ty} {ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) : (Ω.set id (.bot τ)).FreshLoan ℓ := by
  rintro (⟨id', z, hg, hc⟩ | hB)
  · by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; injection hg with hz; subst hz
      simp [Val.containsLoan] at hc
    · rw [State.set_ne _ _ heq] at hg
      exact hf (Or.inl ⟨id', z, hg, hc⟩)
  · exact hf (Or.inr hB)

private theorem seq_endMutCancelBors {Ω_base Ω_rem_cur Ω_fin Ω'_r : State}
    {B₀ : RegionAbs} {rest : List Val} {ts : List (Unnamed × SymId × Loan × Ty)}
    (hnodup : (ts.map (·.1)).Nodup)
    (hB₀ : Ω_base.findAbs? B₀.absId = some B₀)
    (huniq₀ : Ω_base.UniqueAbsAt B₀.absId)
    (hrem : Ω_base.removeAbs B₀.absId = Ω_rem_cur)
    (hperm : B₀.vals.Perm (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ rest))
    (hrel₀ : ReleaseAbsVals Ω_rem_cur (rest.map Val.stripLoansShr) Ω_fin)
    (hnodup_loans : (rest.flatMap Val.allLoansShr).Nodup)
    (hfresh_loans : ∀ ℓ ∈ rest.flatMap Val.allLoansShr,
      Ω_rem_cur.FreshLoan ℓ ∧
      ∀ w ∈ rest.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false)
    (hrel_fin : StateRelM 0 Ω_fin Ω'_r)
    (hfresh_fin : ∀ t ∈ ts, Ω_fin (.unnamed t.1) = Option.none) :
    ∃ Ω'_l, IsEndAbsOrLoanSeq (ts.foldl setMutCancelBor Ω_base) Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  induction ts generalizing Ω_base Ω_rem_cur Ω_fin B₀ rest with
  | nil =>
    simp only [List.map_nil, List.nil_append] at hperm
    have hperm_strip := hperm.map Val.stripLoansShr
    have hperm_all := List.Perm.flatMap_perm Val.allLoansShr hperm
    have hrel_B₀ : ReleaseAbsVals (Ω_base.removeAbs B₀.absId) (B₀.vals.map Val.stripLoansShr) Ω_fin := by
      rw [hrem]; exact hrel₀.of_perm hperm_strip
    have hcan : CanEndAbsWithLoans B₀.absId Ω_base Ω_fin :=
      ⟨hB₀, huniq₀, hrel_B₀, hperm_all.nodup_iff.mpr hnodup_loans, fun ℓ hℓ =>
        let ⟨hf, hw⟩ := hfresh_loans ℓ (hperm_all.subset hℓ)
        ⟨hrem ▸ hf, fun w hwm => hw w (hperm_strip.subset hwm)⟩⟩
    exact ⟨Ω_fin, .endAbs hcan.to_isEndAbsWithLoans, hrel_fin⟩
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
    let Ω₁_step := ts.foldl setMutCancelBor (Ω_base.set (.unnamed u) .bot)
    have hupd₁ : Ω_cur.update (.id (.unnamed u)) .bot = some Ω₁_step := by
      simp only [State.update, Ω_cur, List.foldl_cons,
        foldl_setMutCancelBor_set_not_mem ts _ .bot hu_not, setMutCancelBor, State.set_set_self, Ω₁_step]
    let vals' := B₀.vals.set idx (.sym σ τ)
    let Ω_base' := (Ω_base.set (.unnamed u) .bot).updateAbsVals B₀.absId vals'
    have hupd₂ : Ω₁_step.update (.abs B₀.absId idx) (.sym σ τ) =
        some (ts.foldl setMutCancelBor Ω_base') := by
      have h₁_abs : Ω₁_step.findAbs? B₀.absId = some B₀ := by
        simp only [State.findAbs?, Ω₁_step, foldl_setMutCancelBor_abs]; exact hB₀
      have hlt : idx < B₀.vals.length := (List.getElem?_eq_some_iff.mp hget).1
      simp only [State.update, h₁_abs, hlt, ↓reduceIte, Option.some.injEq, Ω₁_step]
      exact foldl_setMutCancelBor_updateAbsVals ts (Ω_base.set (.unnamed u) .bot) B₀.absId vals'
    have huniq_cur : (Hole.abs B₀.absId idx).UniqueAbsIn Ω_cur := by
      simp only [Hole.UniqueAbsIn, Hole.absId?, State.UniqueAbsAt, Ω_cur, foldl_setMutCancelBor_abs]
      exact huniq₀
    have hstep_mut : IsZeroOrOneEndMutBorrow Ω_cur (ts.foldl setMutCancelBor Ω_base') :=
      Or.inr ⟨Ω₁_step, .abs B₀.absId idx, .id (.unnamed u), ℓ, τ, .sym σ τ,
        hloan_cur, hbor_cur, rfl, rfl, rfl, hupd₁, hupd₂, rfl,
        fun _ => by simp [Val.hasPlainTy], huniq_cur⟩
    let B₀' : RegionAbs := { B₀ with vals := vals' }
    have hB₀' : Ω_base'.findAbs? B₀'.absId = some B₀' :=
      State.findAbs?_updateAbsVals_self hB₀ vals'
    have huniq₀' : Ω_base'.UniqueAbsAt B₀'.absId :=
      (State.uniqueAbsAt_updateAbsVals (Ω_base.set (.unnamed u) .bot) B₀.absId vals' B₀.absId).mpr huniq₀
    have hrem' : Ω_base'.removeAbs B₀'.absId = Ω_rem_cur.set (.unnamed u) .bot := by
      change ((Ω_base.set (.unnamed u) .bot).updateAbsVals B₀.absId vals').removeAbs B₀.absId = _
      rw [State.removeAbs_updateAbsVals_self, State.removeAbs_set, hrem]
    have hperm' : B₀'.vals.Perm (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ (rest ++ [Val.sym σ τ])) := by
      have hmid : (Val.sym σ τ :: (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ rest)).Perm
          ((ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ rest) ++ [Val.sym σ τ]) :=
        (List.perm_append_singleton _ _).symm
      simpa only [List.append_assoc] using hperm_set.trans hmid
    have hfu : Ω_fin (.unnamed u) = Option.none := hfresh_fin (u, σ, ℓ, τ) (.head ts)
    have hrel₀' : ReleaseAbsVals (Ω_rem_cur.set (.unnamed u) .bot)
        ((rest ++ [Val.sym σ τ]).map Val.stripLoansShr) (Ω_fin.set (.unnamed u) .bot) := by
      simpa [Val.stripLoansShr] using
        (hrel₀.set_comm_of_target_none hfu (fun _ => rfl)).snoc_plain rfl
    have hnodup_loans' : ((rest ++ [Val.sym σ τ]).flatMap Val.allLoansShr).Nodup := by
      simpa [Val.allLoansShr] using hnodup_loans
    have hfresh_loans' : ∀ ℓ' ∈ (rest ++ [Val.sym σ τ]).flatMap Val.allLoansShr,
        (Ω_rem_cur.set (.unnamed u) .bot).FreshLoan ℓ' ∧
        ∀ w ∈ (rest ++ [Val.sym σ τ]).map Val.stripLoansShr, w.containsLoan ℓ' = Bool.false := by
      intro ℓ' hℓ'
      have hℓ'_rest : ℓ' ∈ rest.flatMap Val.allLoansShr := by simpa [Val.allLoansShr] using hℓ'
      obtain ⟨hf, hw⟩ := hfresh_loans ℓ' hℓ'_rest
      refine ⟨hf.of_set_bot, fun w hwm => ?_⟩
      have hwm_or : w ∈ rest.map Val.stripLoansShr ∨ w = Val.sym σ τ := by
        simpa [Val.stripLoansShr] using hwm
      rcases hwm_or with hwm' | rfl
      · exact hw w hwm'
      · rfl
    have hrel_fin' : StateRelM 0 (Ω_fin.set (.unnamed u) .bot) Ω'_r :=
      (StateRelM.of_set_bot hfu).trans₀ hrel_fin
    have hfresh_fin' : ∀ t' ∈ ts, (Ω_fin.set (.unnamed u) .bot) (.unnamed t'.1) = Option.none := by
      intro t' ht'
      have hne : Ident.unnamed t'.1 ≠ .unnamed u := fun e =>
        hu_not (Ident.unnamed.inj e ▸ List.mem_map_of_mem (f := (·.1)) ht')
      rw [State.set_ne Ω_fin _ hne]
      exact hfresh_fin t' (.tail _ ht')
    obtain ⟨Ω'_l, hseq_rest, hrel_final⟩ :=
      ih hnodup' hB₀' huniq₀' hrem' hperm' hrel₀' hnodup_loans' hfresh_loans' hrel_fin' hfresh_fin'
    exact ⟨Ω'_l, .trans (.mutBor hstep_mut) hseq_rest, hrel_final⟩

private theorem not_mem_of_foldl_setMutCancelBor_none
    {ts : List (Unnamed × SymId × Loan × Ty)} {Ω : State} {u : Unnamed}
    (hnone : (ts.foldl setMutCancelBor Ω) (.unnamed u) = Option.none) :
    u ∉ ts.map (·.1) := by
  induction ts generalizing Ω with
  | nil => intro h; nomatch h
  | cons t ts ih =>
    simp only [List.foldl_cons] at hnone
    have hnot_tl : u ∉ ts.map (·.1) := ih hnone
    rw [foldl_setMutCancelBor_apply_not_mem ts _ hnot_tl] at hnone
    intro hmem
    rcases List.mem_cons.mp hmem with hhead | htail
    · subst hhead; simp [setMutCancelBor] at hnone
    · exact hnot_tl htail

private theorem seq_endShrCancelBors {Ω_base Ω_rem_cur Ω_fin Ω'_r : State}
    {B₀ : RegionAbs} {rest : List Val}
    {ts : List (Unnamed × SymId × Loan × Ty)} {ss : List (Unnamed × Loan)}
    (hnodup_ss : (ss.map (·.1)).Nodup)
    (hshr : ∀ s ∈ ss, ∃ v, .loanShr s.2 v ∈ B₀.vals)
    (hfresh_ss : ∀ s ∈ ss,
      (ts.foldl setMutCancelBor Ω_base) (.unnamed s.1) = Option.none ∧
      Ω_fin (.unnamed s.1) = Option.none)
    (hnodup_ts : (ts.map (·.1)).Nodup)
    (hB₀ : Ω_base.findAbs? B₀.absId = some B₀)
    (huniq₀ : Ω_base.UniqueAbsAt B₀.absId)
    (hrem : Ω_base.removeAbs B₀.absId = Ω_rem_cur)
    (hperm : B₀.vals.Perm (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ rest))
    (hrel₀ : ReleaseAbsVals Ω_rem_cur (rest.map Val.stripLoansShr) Ω_fin)
    (hnodup_loans : (rest.flatMap Val.allLoansShr).Nodup)
    (hfresh_loans : ∀ ℓ ∈ rest.flatMap Val.allLoansShr,
      Ω_rem_cur.FreshLoan ℓ ∧
      ∀ w ∈ rest.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false)
    (hrel_fin : StateRelM 0 Ω_fin Ω'_r)
    (hfresh_ts_fin : ∀ t ∈ ts, Ω_fin (.unnamed t.1) = Option.none) :
    ∃ Ω'_l,
      IsEndAbsOrLoanSeq (ss.foldl setShrCancelBor (ts.foldl setMutCancelBor Ω_base)) Ω'_l ∧
      StateRelM 0 Ω'_l Ω'_r := by
  induction ss generalizing Ω_base Ω_rem_cur Ω_fin with
  | nil =>
    exact seq_endMutCancelBors hnodup_ts hB₀ huniq₀ hrem hperm hrel₀
      hnodup_loans hfresh_loans hrel_fin hfresh_ts_fin
  | cons s ss ih =>
    rcases s with ⟨u, ℓ⟩
    obtain ⟨hu_not_ss, hnodup_ss'⟩ := List.nodup_cons.mp hnodup_ss
    obtain ⟨hf_ts, hfu⟩ := hfresh_ss (u, ℓ) (.head ss)
    have hu_not_ts : u ∉ ts.map (·.1) := not_mem_of_foldl_setMutCancelBor_none hf_ts
    obtain ⟨v_s, hv_s⟩ := hshr (u, ℓ) (.head ss)
    obtain ⟨pre_s, suf_s, hvals_s⟩ := List.append_of_mem hv_s
    let idx_s := pre_s.length
    have hget_s : B₀.vals[idx_s]? = some (.loanShr ℓ v_s) := by simp [hvals_s, idx_s]
    let Ω_cur := ((u, ℓ) :: ss).foldl setShrCancelBor (ts.foldl setMutCancelBor Ω_base)
    have hcur_abs : Ω_cur.findAbs? B₀.absId = some B₀ := by
      simp only [State.findAbs?, Ω_cur, foldl_setShrCancelBor_abs, foldl_setMutCancelBor_abs]
      exact hB₀
    have hloan_cur : Ω_cur.lookup (.abs B₀.absId idx_s) = some (.loanShr ℓ v_s) := by
      simp [State.lookup, hcur_abs, hget_s]
    have hbor_cur : Ω_cur.lookup (.id (.unnamed u)) = some (.borrowShr ℓ) := by
      change Ω_cur (.unnamed u) = _
      simp only [Ω_cur, List.foldl_cons, foldl_setShrCancelBor_apply_not_mem ss _ hu_not_ss,
        setShrCancelBor, State.set_self]
    let Ω_base' := Ω_base.set (.unnamed u) .bot
    have hupd_cur : Ω_cur.update (.id (.unnamed u)) .bot =
        some (ss.foldl setShrCancelBor (ts.foldl setMutCancelBor Ω_base')) := by
      simp only [State.update, Ω_cur, List.foldl_cons,
        foldl_setShrCancelBor_set_not_mem ss _ .bot hu_not_ss, setShrCancelBor, State.set_set_self,
        foldl_setMutCancelBor_set_not_mem ts _ .bot hu_not_ts, Ω_base']
    have hstep_shr : IsZeroOrOneEndSharedReservedBorrow Ω_cur
        (ss.foldl setShrCancelBor (ts.foldl setMutCancelBor Ω_base')) :=
      Or.inr ⟨.id (.unnamed u), .abs B₀.absId idx_s, ℓ, .borrowShr ℓ, v_s,
        hbor_cur, Or.inl rfl, rfl, rfl, hloan_cur, hupd_cur⟩
    have hrem' : Ω_base'.removeAbs B₀.absId = Ω_rem_cur.set (.unnamed u) .bot := by
      rw [State.removeAbs_set, hrem]
    have hrel₀' : ReleaseAbsVals (Ω_rem_cur.set (.unnamed u) .bot)
        (rest.map Val.stripLoansShr) (Ω_fin.set (.unnamed u) .bot) :=
      hrel₀.set_comm_of_target_none hfu (fun _ => rfl)
    have hfresh_loans' : ∀ ℓ' ∈ rest.flatMap Val.allLoansShr,
        (Ω_rem_cur.set (.unnamed u) .bot).FreshLoan ℓ' ∧
        ∀ w ∈ rest.map Val.stripLoansShr, w.containsLoan ℓ' = Bool.false :=
      fun ℓ' hℓ' => let ⟨hf, hw⟩ := hfresh_loans ℓ' hℓ'; ⟨hf.of_set_bot, hw⟩
    have hrel_fin' : StateRelM 0 (Ω_fin.set (.unnamed u) .bot) Ω'_r :=
      (StateRelM.of_set_bot hfu).trans₀ hrel_fin
    have hfresh_ss' : ∀ s' ∈ ss,
        (ts.foldl setMutCancelBor Ω_base') (.unnamed s'.1) = Option.none ∧
        (Ω_fin.set (.unnamed u) .bot) (.unnamed s'.1) = Option.none := by
      intro s' hs'
      have hne : Ident.unnamed s'.1 ≠ .unnamed u := fun e =>
        hu_not_ss (Ident.unnamed.inj e ▸ List.mem_map_of_mem (f := (·.1)) hs')
      rw [← foldl_setMutCancelBor_set_not_mem ts Ω_base .bot hu_not_ts,
          State.set_ne _ _ hne, State.set_ne Ω_fin _ hne]
      exact hfresh_ss s' (.tail _ hs')
    have hfresh_ts_fin' : ∀ t ∈ ts, (Ω_fin.set (.unnamed u) .bot) (.unnamed t.1) = Option.none := by
      intro t ht
      have hne : Ident.unnamed t.1 ≠ .unnamed u := fun e =>
        hu_not_ts (Ident.unnamed.inj e ▸ List.mem_map_of_mem (f := (·.1)) ht)
      rw [State.set_ne Ω_fin _ hne]
      exact hfresh_ts_fin t ht
    obtain ⟨Ω'_l, hseq_rest, hrel_final⟩ :=
      ih hnodup_ss' (fun s' hs' => hshr s' (.tail _ hs')) hfresh_ss'
        hB₀ huniq₀ hrem' hrel₀' hfresh_loans' hrel_fin' hfresh_ts_fin'
    exact ⟨Ω'_l, .trans (.shrResBor hstep_shr) hseq_rest, hrel_final⟩

private theorem nodup_append_parts {α : Type _} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).Nodup) :
    l₁.Nodup ∧ l₂.Nodup ∧ ∀ x ∈ l₁, x ∉ l₂ := by
  induction l₁ with
  | nil => exact ⟨List.nodup_nil, h, fun _ hx => nomatch hx⟩
  | cons a tl ih =>
    obtain ⟨ha_not, htl⟩ := List.nodup_cons.mp h
    obtain ⟨hn₁, hn₂, hdisj⟩ := ih htl
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ha_not (List.mem_append_left l₂ hm), hn₁⟩, hn₂, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact fun hm => ha_not (List.mem_append_right tl hm)
    · exact hdisj x hx'

private theorem canEnd_A₁_invariants {Ω_l Ω'_r : State} {A₀ A₁ A_m : RegionAbs}
    {v₀ v₁ : List Val} {scs : List Loan} {mcs : List (Loan × Ty)}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId)
    (hm : A_m.vals = v₀ ++ v₁)
    (hp₀ : A₀.vals.Perm (v₀ ++ mcs.map (fun p => .loanMut p.1 p.2)))
    (hp₁ : A₁.vals.Perm (v₁ ++ scs.map .borrowShr ++
      mcs.map (fun p => .borrowMut p.1 (.ignored p.2))))
    (hshr : ∀ ℓ ∈ scs, ∃ v, .loanShr ℓ v ∈ v₀)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false)
    (hrel_m : ReleaseAbsVals ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId)
      (A_m.vals.map Val.stripLoansShr) Ω'_r)
    (hnodup_m : (A_m.vals.flatMap Val.allLoansShr).Nodup)
    (hfresh_m : ∀ ℓ ∈ A_m.vals.flatMap Val.allLoansShr,
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧
      ∀ w ∈ A_m.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false) :
    (A₁.vals.flatMap Val.allLoansShr).Nodup ∧
    (∀ ℓ ∈ A₁.vals.flatMap Val.allLoansShr,
      (Ω_l.removeAbs A₁.absId).FreshLoan ℓ ∧
      ∀ w ∈ A₁.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false) := by
  have hnil_scs : (scs.map Val.borrowShr).flatMap Val.allLoansShr = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
  have hnil_mcs : (mcs.map (fun p : Loan × Ty => Val.borrowMut p.1 (.ignored p.2))).flatMap Val.allLoansShr = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
  have hperm_all₁ : (A₁.vals.flatMap Val.allLoansShr).Perm (v₁.flatMap Val.allLoansShr) := by
    have hp := List.Perm.flatMap_perm Val.allLoansShr hp₁
    simpa only [List.flatMap_append, hnil_scs, hnil_mcs, List.append_nil] using hp
  have hnodup_split : (v₀.flatMap Val.allLoansShr ++ v₁.flatMap Val.allLoansShr).Nodup := by
    simpa only [hm, List.flatMap_append] using hnodup_m
  obtain ⟨_, hnodup_v₁, hdisj_v₀_v₁⟩ := nodup_append_parts hnodup_split
  refine ⟨hperm_all₁.nodup_iff.mpr hnodup_v₁, fun ℓ hℓ_A₁ => ?_⟩
  have hℓ_v₁ : ℓ ∈ v₁.flatMap Val.allLoansShr := hperm_all₁.subset hℓ_A₁
  have hℓ_m : ℓ ∈ A_m.vals.flatMap Val.allLoansShr := by
    rw [hm, List.flatMap_append]; exact List.mem_append_right _ hℓ_v₁
  obtain ⟨hf_rem, hf_strip⟩ := hfresh_m ℓ hℓ_m
  have hne_mcs : ∀ p ∈ mcs, ℓ ≠ p.1 := by
    rintro ⟨ℓ_m, τ_m⟩ hp hEq; subst hEq
    have hmem_A₀ : Val.loanMut ℓ τ_m ∈ A₀.vals :=
      hp₀.mem_iff.mpr (List.mem_append_right _ (List.mem_map_of_mem hp))
    have hA₀_mut : A₀.containsLoanMut ℓ = Bool.true :=
      List.any_eq_true.mpr ⟨.loanMut ℓ τ_m, hmem_A₀, by simp [Val.containsLoanMut]⟩
    have hAm_mut : A_m.containsLoanMut ℓ = Bool.false := by
      cases hc : A_m.containsLoanMut ℓ with
      | false => rfl
      | true =>
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
        rw [← Val.stripLoansShr_containsLoanMut] at hzc
        rw [hrel_m.containsLoanMut_false_of_mem (List.mem_map_of_mem hz) ℓ] at hzc
        cases hzc
    have hAm_false := (hnoDupMut ℓ hA₀_mut hAm_mut).2
    obtain ⟨z, hz, hzl⟩ := List.mem_flatMap.mp hℓ_m
    have hAm_true : A_m.containsLoan ℓ = Bool.true :=
      List.any_eq_true.mpr ⟨z, hz, Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hzl)⟩
    rw [hAm_false] at hAm_true; cases hAm_true
  have hne_scs : ∀ ℓ_s ∈ scs, ℓ ≠ ℓ_s := by
    intro ℓ_s hℓ_s hEq; subst hEq
    obtain ⟨v_s, hv_s⟩ := hshr ℓ hℓ_s
    have hℓ_v₀ : ℓ ∈ v₀.flatMap Val.allLoansShr :=
      List.mem_flatMap.mpr ⟨.loanShr ℓ v_s, hv_s, .head _⟩
    exact hdisj_v₀_v₁ ℓ hℓ_v₀ hℓ_v₁
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨B, hB, hc⟩)
    · exact hf_rem (Or.inl h)
    · obtain ⟨hB_mem, hB_ne₁⟩ := List.mem_filter.mp hB
      by_cases hBeq₀ : B.absId = A₀.absId
      · have hB_eq := uniqueAbsAt_eq_of_findAbs huniq₀ hA₀ B hB_mem hBeq₀
        subst hB_eq
        obtain ⟨u, hu, huc⟩ := List.any_eq_true.mp hc
        rcases List.mem_append.mp (hp₀.subset hu) with hu₀ | hu_m
        · rw [Val.containsLoan_eq_or_stripLoansShr] at huc
          rcases (Bool.or_eq_true _ _).mp huc with hls | hst
          · exact hdisj_v₀_v₁ ℓ (List.mem_flatMap.mpr ⟨u, hu₀, Val.mem_allLoansShr_iff.mpr hls⟩) hℓ_v₁
          · have hst' := hf_strip u.stripLoansShr
              (by rw [hm]; exact List.mem_map_of_mem (List.mem_append_left v₁ hu₀))
            rw [hst'] at hst; cases hst
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu_m
          simp only [Val.containsLoan, beq_iff_eq] at huc
          exact hne_mcs p hp huc
      · exact hf_rem (Or.inr ⟨B, List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨hB_mem, bne_iff_ne.mpr hBeq₀⟩, hB_ne₁⟩, hc⟩)
  · intro w hw
    have hw_perm := (hp₁.map Val.stripLoansShr).subset hw
    simp only [List.map_append] at hw_perm
    rcases List.mem_append.mp hw_perm with hw_l | hw_m
    · rcases List.mem_append.mp hw_l with hw₁ | hw_s
      · exact hf_strip w (by rw [hm, List.map_append]; exact List.mem_append_right _ hw₁)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw_s
        obtain ⟨ℓ_s, hℓ_s, rfl⟩ := List.mem_map.mp hx
        simp only [Val.stripLoansShr, Val.containsLoan, beq_eq_false_iff_ne]
        exact hne_scs ℓ_s hℓ_s
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw_m
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      simp only [Val.stripLoansShr, Val.containsLoan, Bool.or_false, beq_eq_false_iff_ne]
      exact hne_mcs p hp

/-- `IsEndAbsWithLoans` commutes across `StateRel.mergeAbs` (with `MergeAbsSameTy`)
    when `a = A_m.absId`. -/
theorem endAbsWithLoans_comm_mergeAbs_same_ty {Ω_l Ω'_r : State} {A₀ A₁ A_m : RegionAbs} {a : AbsId}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbsSameTy A₀ A₁ A_m)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId)
    (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_m.absId)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false)
    (hEq_m : a = A_m.absId)
    (hstep : IsEndAbsWithLoans a (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m) Ω'_r) :
    ∃ Ω'_l, IsEndAbsOrLoanSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
  rcases hstep.to_canEndAbsWithLoans with ⟨hA, _, hrel_vals, hnodup_m, hfresh_m⟩
  rw [hEq_m, State.findAbs?_pushAbs_self hfreshAbs] at hA
  injection hA with hA_eq; subst hA_eq
  have hrem_eq : (Ω_rem.pushAbs A_m).removeAbs a = Ω_rem := by
    rw [hEq_m]; exact State.removeAbs_pushAbs_self hfreshAbs
  rw [hrem_eq] at hrel_vals hfresh_m
  obtain ⟨v₀, v₁, scs, mcs, hm, hp₀, hp₁, hshr⟩ := hmerge.decompose
  obtain ⟨hnodup_A₁, hfresh_A₁⟩ :=
    canEnd_A₁_invariants hA₀ huniq₀ hm hp₀ hp₁ hshr hnoDupMut hrel_vals hnodup_m hfresh_m
  have hrel_swapped : ReleaseAbsVals Ω_rem (v₁.map Val.stripLoansShr ++ v₀.map Val.stripLoansShr) Ω'_r := by
    rw [hm, List.map_append] at hrel_vals
    exact hrel_vals.of_perm List.perm_append_comm
  let bound := max (Ω_l.removeAbs A₁.absId).maxSym Ω_rem.maxSym
  obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel_m hrel_swapped bound
  obtain ⟨Ω_mid_min, hmin₁, hmin₀⟩ := ReleaseAbsValsMin.append_iff.mp hmin
  let Ω_mid_l : State := { Ω_mid_min with abs := (Ω_l.removeAbs A₁.absId).abs }
  have hmin₁_l : ReleaseAbsValsMin bound (Ω_l.removeAbs A₁.absId) (v₁.map Val.stripLoansShr) Ω_mid_l :=
    hmin₁.with_abs_of_maxSym_le (Nat.le_max_left _ _)
  obtain ⟨ts, hrel₁_mcs, hmap_ts, hnodup_ts, hfresh_ts⟩ :=
    hmin₁_l.to_releaseAbsVals.append_mutCancels Ω'_min mcs
  obtain ⟨ss, hrel₁_all, hmap_ss, hnodup_ss, hfresh_ss⟩ :=
    hrel₁_mcs.append_shrCancels Ω'_min scs
  have hp₁_strip : (A₁.vals.map Val.stripLoansShr).Perm
      (v₁.map Val.stripLoansShr ++ mcs.map (fun p => .borrowMut p.1 (.ignored p.2)) ++
        scs.map .borrowShr) := by
    have hms : (scs.map Val.borrowShr).map Val.stripLoansShr = scs.map Val.borrowShr := by
      rw [List.map_map]; rfl
    have hmm : (mcs.map (fun p : Loan × Ty => Val.borrowMut p.1 (.ignored p.2))).map Val.stripLoansShr =
        mcs.map (fun p => .borrowMut p.1 (.ignored p.2)) := by
      rw [List.map_map]; rfl
    have hp := hp₁.map Val.stripLoansShr
    simp only [List.map_append, hms, hmm, List.append_assoc] at hp ⊢
    exact hp.trans (List.Perm.append_left _ List.perm_append_comm)
  have hcan_A₁ : CanEndAbsWithLoans A₁.absId Ω_l
      (ss.foldl setShrCancelBor (ts.foldl setMutCancelBor Ω_mid_l)) :=
    ⟨hA₁, huniq₁, hrel₁_all.of_perm hp₁_strip, hnodup_A₁, hfresh_A₁⟩
  have hA₀_mid : Ω_mid_l.findAbs? A₀.absId = some A₀ := by
    change (Ω_l.removeAbs A₁.absId).findAbs? A₀.absId = some A₀
    rwa [State.findAbs?_removeAbs_ne Ω_l hne]
  have hrem_mid : Ω_mid_l.removeAbs A₀.absId = Ω_mid_min := by
    refine State.ext (fun _ => rfl) ?_
    change ((Ω_l.removeAbs A₁.absId).removeAbs A₀.absId).abs = Ω_mid_min.abs
    rw [State.removeAbs_comm]; exact hmin₁.abs_eq.symm
  have hp₀' : A₀.vals.Perm (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ v₀) := by
    have hts_loans : ts.map (fun t => Val.loanMut t.2.2.1 t.2.2.2) =
        mcs.map (fun p => Val.loanMut p.1 p.2) := by rw [← hmap_ts, List.map_map]; rfl
    rw [hts_loans]; exact hp₀.trans List.perm_append_comm
  have hshr_ss : ∀ s ∈ ss, ∃ v, .loanShr s.2 v ∈ A₀.vals := by
    intro s hs
    have hs_mem : s.2 ∈ scs := hmap_ss ▸ List.mem_map_of_mem (f := (·.2)) hs
    obtain ⟨v, hv⟩ := hshr s.2 hs_mem
    exact ⟨v, hp₀.mem_iff.mpr (List.mem_append_left _ hv)⟩
  have hnodup_v₀ : (v₀.flatMap Val.allLoansShr).Nodup :=
    (nodup_append_parts (by simpa only [hm, List.flatMap_append] using hnodup_m)).1
  have hfresh_v₀ : ∀ ℓ ∈ v₀.flatMap Val.allLoansShr,
      Ω_mid_min.FreshLoan ℓ ∧ ∀ w ∈ v₀.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false := by
    intro ℓ hℓ
    obtain ⟨hf_rem, hf_strip⟩ := hfresh_m ℓ (by rw [hm, List.flatMap_append]; exact List.mem_append_left _ hℓ)
    exact ⟨ReleaseAbsValsMin.freshLoan hmin₁
      (fun w hw => hf_strip w (by rw [hm, List.map_append]; exact List.mem_append_right _ hw)) hf_rem,
      fun w hw => hf_strip w (by rw [hm, List.map_append]; exact List.mem_append_left _ hw)⟩
  obtain ⟨Ω'_l, hseq_rest, hrel_final⟩ :=
    seq_endShrCancelBors hnodup_ss hshr_ss hfresh_ss hnodup_ts hA₀_mid (huniq₀.removeAbs A₁.absId)
      hrem_mid hp₀' hmin₀.to_releaseAbsVals hnodup_v₀ hfresh_v₀ hrel_min (fun t ht => (hfresh_ts t ht).2)
  exact ⟨Ω'_l, .trans (.endAbs hcan_A₁.to_isEndAbsWithLoans) hseq_rest, hrel_final⟩

/-! ## Helpers for `reborrowSharedBorrow_eq` and `reborrowSharedLoan_eq` -/

private theorem State.AllUniqueAbs.findAbs?_of_mem {Ω : State} {B : RegionAbs}
    (hu : Ω.AllUniqueAbs) (hB : B ∈ Ω.abs) : Ω.findAbs? B.absId = some B := by
  simp only [State.AllUniqueAbs, State.findAbs?] at hu ⊢
  generalize Ω.abs = As at hu hB
  induction As with
  | nil => nomatch hB
  | cons C As ih =>
    obtain ⟨hnot, hu'⟩ := List.nodup_cons.mp hu
    rcases List.mem_cons.mp hB with rfl | hB'
    · simp [List.find?]
    · have hne : (C.absId == B.absId) = Bool.false :=
        beq_eq_false_iff_ne.mpr fun e => hnot (e ▸ List.mem_map_of_mem hB')
      simp [List.find?, hne, ih hu' hB']

private theorem State.AllUniqueAbs.of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hu : Ω.AllUniqueAbs) (hupd : Ω.update h w = some Ω') : Ω'.AllUniqueAbs := by
  obtain ⟨v_r, hupd₀⟩ := State.update_eq_update_root hupd
  cases hr : h.root with
  | id i =>
    rw [hr] at hupd₀; simp only [Hole.ofRoot, State.update, Option.some.injEq] at hupd₀
    subst hupd₀; exact hu
  | abs absId idx =>
    rw [hr] at hupd₀; simp only [Hole.ofRoot, State.update] at hupd₀
    cases hf : Ω.findAbs? absId with
    | none => simp [hf] at hupd₀
    | some A =>
      simp only [hf] at hupd₀; split at hupd₀ <;> try contradiction
      simp only [Option.some.injEq] at hupd₀; subst hupd₀
      have hmap : ((Ω.updateAbsVals absId (A.vals.set idx v_r)).abs.map RegionAbs.absId) =
          Ω.abs.map RegionAbs.absId := by
        simp only [State.updateAbsVals, List.map_map]
        congr 1; funext B; simp only [Function.comp_apply]; split <;> rfl
      simpa only [State.AllUniqueAbs, hmap] using hu

private theorem State.exists_lookup_loanShr_of_containsLoanShr {Ω : State} {ℓ : Loan}
    (hu : Ω.AllUniqueAbs) (hc : Ω.containsLoanShr ℓ) :
    ∃ h u, Ω.lookup h = some (.loanShr ℓ u) := by
  rcases hc with ⟨id, v, hg, hv⟩ | ⟨B, hB, hBv⟩
  · obtain ⟨vh, u, hl⟩ := Val.exists_lookup_loanShr_of_containsLoanShr hv
    have hroot : Ω.lookup (.id id) = some v := hg
    exact ⟨(Hole.id id).append vh, u, by rw [State.lookup_append hroot]; exact hl⟩
  · obtain ⟨v, hv_mem, hv⟩ := List.any_eq_true.mp hBv
    obtain ⟨pre, suf, hvals⟩ := List.append_of_mem hv_mem
    obtain ⟨vh, u, hl⟩ := Val.exists_lookup_loanShr_of_containsLoanShr hv
    have hroot : Ω.lookup (.abs B.absId pre.length) = some v := by
      simp [State.lookup, hu.findAbs?_of_mem hB, hvals]
    exact ⟨(Hole.abs B.absId pre.length).append vh, u, by rw [State.lookup_append hroot]; exact hl⟩

private inductive StripLoansVal : Val → Val → List Loan → Prop where
  | refl (v : Val) : StripLoansVal v v []
  | left {v v' : Val} {ls : List Loan} (τ : Ty) :
      StripLoansVal v v' ls → StripLoansVal (.left v τ) (.left v' τ) ls
  | right {v v' : Val} {ls : List Loan} (τ : Ty) :
      StripLoansVal v v' ls → StripLoansVal (.right v τ) (.right v' τ) ls
  | pair {a a' b b' : Val} {ls_a ls_b : List Loan} :
      StripLoansVal a a' ls_a → StripLoansVal b b' ls_b →
      StripLoansVal (.pair a b) (.pair a' b') (ls_a ++ ls_b)
  | loanShr_keep {ℓ : Loan} {v v' : Val} {ls : List Loan} :
      StripLoansVal v v' ls → StripLoansVal (.loanShr ℓ v) (.loanShr ℓ v') ls
  | loanShr_strip {ℓ : Loan} {v v' : Val} {ls : List Loan} :
      StripLoansVal v v' ls → StripLoansVal (.loanShr ℓ v) v' (ℓ :: ls)

private theorem StripLoansVal.eq_of_nil {v v' : Val} {ls : List Loan}
    (hs : StripLoansVal v v' ls) (hnil : ls = []) : v' = v := by
  induction hs with
  | refl _ => rfl
  | left _ _ ih => rw [ih hnil]
  | right _ _ ih => rw [ih hnil]
  | pair _ _ iha ihb =>
    obtain ⟨ha, hb⟩ := List.append_eq_nil_iff.mp hnil
    rw [iha ha, ihb hb]
  | loanShr_keep _ ih => rw [ih hnil]
  | loanShr_strip _ _ => cases hnil

private theorem StripLoansVal.invariants {v v' : Val} {ls : List Loan}
    (hs : StripLoansVal v v' ls) (ℓ : Loan) :
    v'.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ ∧
    v'.containsLoanMut ℓ = v.containsLoanMut ℓ ∧
    v'.containsBorrowMut ℓ = v.containsBorrowMut ℓ := by
  induction hs with
  | refl _ => exact ⟨rfl, rfl, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_strip _ ih =>
    simpa [Val.containsBorrowShrRes, Val.containsLoanMut, Val.containsBorrowMut] using ih
  | pair _ _ iha ihb =>
    simp [Val.containsBorrowShrRes, Val.containsLoanMut, Val.containsBorrowMut,
      iha.1, iha.2.1, iha.2.2, ihb.1, ihb.2.1, ihb.2.2]

private theorem StripLoansVal.peel_one {w w' : Val} {ls : List Loan}
    (hs : StripLoansVal w w' ls) (hne : ls ≠ []) :
    ∃ vh ℓ u w₁ ls₁,
      w.lookup vh = some (.loanShr ℓ u) ∧
      w.update vh u = some w₁ ∧
      StripLoansVal w₁ w' ls₁ ∧
      ls.Perm (ℓ :: ls₁) := by
  induction hs with
  | refl _ => exact False.elim (hne rfl)
  | loanShr_strip hrest _ =>
    exact ⟨.here, _, _, _, _, rfl, rfl, hrest, List.Perm.refl _⟩
  | loanShr_keep _ ih =>
    obtain ⟨vh, ℓ, u, v₁, ls₁, hl, hu, hs₁, hp₁⟩ := ih hne
    exact ⟨Hole.ValHole.prepend .loanShr vh, ℓ, u, .loanShr _ v₁, ls₁,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
      by rw [Val.update_prepend]; simp [hu], .loanShr_keep hs₁, hp₁⟩
  | left τ _ ih =>
    obtain ⟨vh, ℓ, u, v₁, ls₁, hl, hu, hs₁, hp₁⟩ := ih hne
    exact ⟨Hole.ValHole.prepend .left vh, ℓ, u, .left v₁ τ, ls₁,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
      by rw [Val.update_prepend]; simp [hu], .left τ hs₁, hp₁⟩
  | right τ _ ih =>
    obtain ⟨vh, ℓ, u, v₁, ls₁, hl, hu, hs₁, hp₁⟩ := ih hne
    exact ⟨Hole.ValHole.prepend .right vh, ℓ, u, .right v₁ τ, ls₁,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
      by rw [Val.update_prepend]; simp [hu], .right τ hs₁, hp₁⟩
  | @pair a a' b b' ls_a ls_b h_a h_b iha ihb =>
    by_cases ha : ls_a = []
    · have ha_eq := h_a.eq_of_nil ha; subst ha_eq; subst ha
      simp only [List.nil_append] at hne ⊢
      obtain ⟨vh, ℓ, u, b₁, ls₁, hl, hu, hs₁, hp₁⟩ := ihb hne
      exact ⟨Hole.ValHole.prepend .snd vh, ℓ, u, .pair a' b₁, ls₁,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
        by rw [Val.update_prepend]; simp [hu], .pair (.refl a') hs₁, hp₁⟩
    · obtain ⟨vh, ℓ, u, a₁, ls_a₁, hl, hu, hs₁, hp₁⟩ := iha ha
      exact ⟨Hole.ValHole.prepend .fst vh, ℓ, u, .pair a₁ b, ls_a₁ ++ ls_b,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
        by rw [Val.update_prepend]; simp [hu], .pair hs₁ h_b, hp₁.append_right ls_b⟩

private theorem Val.update_loanShr_preserves_parts {w u w' : Val} {vh : ValHole} {ℓ ℓ' : Loan}
    (hlook : w.lookup vh = some (.loanShr ℓ u))
    (hupd : w.update vh u = some w') :
    w'.containsLoanMut ℓ' = w.containsLoanMut ℓ' ∧
    w'.containsBorrowMut ℓ' = w.containsBorrowMut ℓ' ∧
    w'.containsBorrowShrRes ℓ' = w.containsBorrowShrRes ℓ' := by
  obtain ⟨hs, _⟩ := Val.update_loanShr_invariants hlook hupd
  refine ⟨?_, ?_, ?_⟩
  · rw [← Val.stripLoansShr_containsLoanMut w', hs, Val.stripLoansShr_containsLoanMut]
  · rw [← Val.stripLoansShr_containsBorrowMut w', hs, Val.stripLoansShr_containsBorrowMut]
  · rw [← Val.stripLoansShr_containsBorrowShrRes w', hs, Val.stripLoansShr_containsBorrowShrRes]

private theorem freshLoan_after_strip_one {Ω Ω₁ : State} {h_loan : Hole} {ℓ₀ ℓ : Loan} {v v₁ : Val}
    (hlook : Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hupd₁ : Ω.update h_loan (.loanShr ℓ₀ v₁) = some Ω₁)
    (hne₀ : ℓ ≠ ℓ₀)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hℓ_in_v : ℓ ∈ v.allLoansShr)
    (hℓ_not_v₁ : ℓ ∉ v₁.allLoansShr)
    (hnoMut_v₁ : v₁.containsLoanMut ℓ = Bool.false ∧ v₁.containsBorrowMut ℓ = Bool.false)
    (hbor_eq : v₁.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ)
    (huniqInner : ∀ Ω_c, Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') :
    Ω₁.FreshLoan ℓ := by
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
  obtain ⟨hc_ls, hc_lm, hc_bm⟩ := huniqInner Ω_c hupd_c ℓ hℓ_in_v
  have hupd_c_1 : Ω_c.update h_loan (.loanShr ℓ₀ v₁) = some Ω₁ :=
    (State.update_idem hupd_c _).trans hupd₁
  have hv₁_ls : v₁.containsLoanShr ℓ = Bool.false := by
    cases hc : v₁.containsLoanShr ℓ with
    | false => rfl
    | true => exact False.elim (hℓ_not_v₁ (Val.mem_allLoansShr_iff.mpr hc))
  have hw_ls : (Val.loanShr ℓ₀ v₁).containsLoanShr ℓ = Bool.false := by
    simp [Val.containsLoanShr, beq_eq_false_iff_ne.mpr hne₀, hv₁_ls]
  have hv_bor : v.containsBorrowShrRes ℓ = Bool.false := by
    simpa [Val.containsBorrowShrRes] using Val.containsBorrowShrRes_false_of_lookup_not hlook hnoBor
  exact State.freshLoan_of_not_parts
    (State.not_containsLoanMut_of_update_any hupd_c_1 hc_lm (by simpa [Val.containsLoanMut] using hnoMut_v₁.1))
    (State.not_containsBorrowMut_of_update_any hupd_c_1 hc_bm (by simpa [Val.containsBorrowMut] using hnoMut_v₁.2))
    (State.not_containsLoanShr_of_update_any hupd_c_1 hc_ls hw_ls)
    (State.not_containsBorrowShrRes_of_update_any hupd₁ hnoBor (by simp [Val.containsBorrowShrRes, hbor_eq, hv_bor]))

private theorem StripLoansVal.execute_at_loanShr_aux (n : Nat) :
    ∀ {Ω Ω_target : State} {h_loan : Hole} {ℓ₀ : Loan} {v v' : Val} {ls : List Loan},
      ls.length = n →
      StripLoansVal v v' ls →
      Ω.lookup h_loan = some (.loanShr ℓ₀ v) →
      Ω.update h_loan (.loanShr ℓ₀ v') = some Ω_target →
      h_loan.UniqueAbsIn Ω →
      v.allLoansShr.Nodup →
      (∀ ℓ, v.containsLoanMut ℓ = Bool.false ∧ v.containsBorrowMut ℓ = Bool.false) →
      (∀ Ω_c, Ω.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr,
          ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') →
      (∀ ℓ' ∈ ls, ℓ' ≠ ℓ₀ ∧ ¬ Ω.containsBorrowShrRes ℓ') →
      (h_loan.insideAbs = Bool.false → IsEndLoanNotAbsSeq Ω Ω_target) ∧
      (h_loan.insideAbs = Bool.true → StateRelM 0 Ω Ω_target) := by
  induction n with
  | zero =>
    intro Ω Ω_target h_loan ℓ₀ v v' ls hlen hstrip hlook hupd_t huniq _ _ _ _
    have hv_eq := hstrip.eq_of_nil (List.eq_nil_of_length_eq_zero hlen)
    subst hv_eq
    rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd_t
    injection hupd_t with hEq; subst hEq
    exact ⟨fun _ => .refl Ω, fun _ => .refl Ω⟩
  | succ n ih =>
    intro Ω Ω_target h_loan ℓ₀ v v' ls hlen hstrip hlook hupd_t huniq hnodup hnoMut huniqIn hbor
    obtain ⟨vh, ℓ, u, v₁, ls₁, hlook_vh, hupd_vh, hs₁, hp_ls⟩ :=
      hstrip.peel_one (fun e => by simp [e] at hlen)
    obtain ⟨_, hp_all⟩ := Val.update_loanShr_invariants hlook_vh hupd_vh
    obtain ⟨hne₀, hnoBor_ℓ⟩ := hbor ℓ (hp_ls.mem_iff.mpr (.head _))
    obtain ⟨hℓ_not_v₁, hnodup₁⟩ := List.nodup_cons.mp (hp_all.nodup_iff.mp hnodup)
    let h_s := (h_loan.step .loanShr).append vh
    have hlook_step : Ω.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hlook]
    have hlook_s : Ω.lookup h_s = some (.loanShr ℓ u) := by
      rw [State.lookup_append hlook_step]; exact hlook_vh
    obtain ⟨Ω₁, hupd₁_loan, hlook₁_loan⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v₁)
    have hupd_s : Ω.update h_s u = some Ω₁ := by
      have hstep_upd : Ω.update (h_loan.step .loanShr) v₁ = Ω.update h_loan (.loanShr ℓ₀ v₁) := by
        simp [State.update, hlook]
      rw [State.update_append hlook_step vh hupd_vh, hstep_upd, hupd₁_loan]
    have hlen₁ : ls₁.length = n := by
      have hl := hp_ls.length_eq; simp only [List.length_cons, hlen] at hl; omega
    have hnoMut₁ : ∀ ℓ', v₁.containsLoanMut ℓ' = Bool.false ∧ v₁.containsBorrowMut ℓ' = Bool.false := by
      intro ℓ'
      obtain ⟨hlm, hbm, _⟩ := Val.update_loanShr_preserves_parts hlook_vh hupd_vh (ℓ' := ℓ')
      exact ⟨hlm.trans (hnoMut ℓ').1, hbm.trans (hnoMut ℓ').2⟩
    have hbor₁ : ∀ ℓ' ∈ ls₁, ℓ' ≠ ℓ₀ ∧ ¬ Ω₁.containsBorrowShrRes ℓ' := by
      intro ℓ' hℓ'
      obtain ⟨hne', hnb'⟩ := hbor ℓ' (hp_ls.mem_iff.mpr (.tail _ hℓ'))
      obtain ⟨_, _, hbs⟩ := Val.update_loanShr_preserves_parts hlook_vh hupd_vh (ℓ' := ℓ')
      have hv_b : v.containsBorrowShrRes ℓ' = Bool.false := by
        simpa [Val.containsBorrowShrRes] using Val.containsBorrowShrRes_false_of_lookup_not hlook hnb'
      exact ⟨hne', State.not_containsBorrowShrRes_of_update_any hupd₁_loan hnb'
        (by simp [Val.containsBorrowShrRes, hbs, hv_b])⟩
    have hrest := ih hlen₁ hs₁ hlook₁_loan ((State.update_idem hupd₁_loan _).trans hupd_t)
      (huniq.of_update hupd₁_loan) hnodup₁ hnoMut₁
      (fun Ω_c hc ℓ' hℓ' => huniqIn Ω_c ((State.update_idem hupd₁_loan _).symm.trans hc) ℓ'
        (hp_all.mem_iff.mpr (.tail _ hℓ')))
      hbor₁
    refine ⟨fun hf => ?_, fun ht => ?_⟩
    · have hin_s : h_s.insideAbs = Bool.false := by simp [h_s, Hole.insideAbs_append, Hole.insideAbs, hf]
      exact .step (Or.inr ⟨h_s, ℓ, u, hin_s, hlook_s, hnoBor_ℓ, hupd_s⟩) (hrest.1 hf)
    · have hin_s : h_s.insideAbs = Bool.true := by simp [h_s, Hole.insideAbs_append, Hole.insideAbs, ht]
      have hfresh₁ := freshLoan_after_strip_one hlook hupd₁_loan hne₀ hnoBor_ℓ
        (hp_all.mem_iff.mpr (.head _)) hℓ_not_v₁ (hnoMut₁ ℓ)
        (Val.update_loanShr_preserves_parts hlook_vh hupd_vh).2.2 huniqIn
      have huniq_s : h_s.UniqueAbsIn Ω := by
        simpa [h_s, Hole.UniqueAbsIn, Hole.absId?_eq_root_absId?, Hole.root_append, Hole.root] using huniq
      exact (StateRelM.absEndSharedLoan hin_s hlook_s hnoBor_ℓ hupd_s hfresh₁ huniq_s).trans₀ (hrest.2 ht)

private theorem StripLoansVal.execute_at_loanShr {Ω Ω_target : State} {h_loan : Hole}
    {ℓ₀ : Loan} {v v' : Val} {ls : List Loan}
    (hstrip : StripLoansVal v v' ls)
    (hlook : Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hupd_t : Ω.update h_loan (.loanShr ℓ₀ v') = some Ω_target)
    (huniq : h_loan.UniqueAbsIn Ω)
    (hnodup : v.allLoansShr.Nodup)
    (hnoMut : ∀ ℓ, v.containsLoanMut ℓ = Bool.false ∧ v.containsBorrowMut ℓ = Bool.false)
    (huniqIn : ∀ Ω_c, Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (hbor : ∀ ℓ' ∈ ls, ℓ' ≠ ℓ₀ ∧ ¬ Ω.containsBorrowShrRes ℓ') :
    ∃ Ω_mid, IsEndLoanNotAbsSeq Ω Ω_mid ∧ StateRelM 0 Ω_mid Ω_target := by
  have h := StripLoansVal.execute_at_loanShr_aux ls.length rfl hstrip hlook hupd_t
    huniq hnodup hnoMut huniqIn hbor
  cases hin : h_loan.insideAbs with
  | false => exact ⟨Ω_target, h.1 hin, .refl Ω_target⟩
  | true => exact ⟨Ω, .refl Ω, h.2 hin⟩

private theorem Val.stripLoansShr_eq_of_isPlainVal {v : Val}
    (hp : v.isPlainVal = Bool.true) : v.stripLoansShr = v := by
  induction v <;> simp_all [Val.isPlainVal, Val.stripLoansShr]

private inductive SplitRenameVal (ls_ended : List Loan) : List (Loan × Loan) → Val → Val → Prop where
  | refl (v : Val) : SplitRenameVal ls_ended [] v v
  | left {splits : List (Loan × Loan)} {v v' : Val} (τ : Ty) :
      SplitRenameVal ls_ended splits v v' →
      SplitRenameVal ls_ended splits (.left v τ) (.left v' τ)
  | right {splits : List (Loan × Loan)} {v v' : Val} (τ : Ty) :
      SplitRenameVal ls_ended splits v v' →
      SplitRenameVal ls_ended splits (.right v τ) (.right v' τ)
  | pair {splits_a splits_b : List (Loan × Loan)} {a a' b b' : Val} :
      SplitRenameVal ls_ended splits_a a a' →
      SplitRenameVal ls_ended splits_b b b' →
      SplitRenameVal ls_ended (splits_a ++ splits_b) (.pair a b) (.pair a' b')
  | loanShr_keep {splits : List (Loan × Loan)} {ℓ : Loan} {v v' : Val} :
      SplitRenameVal ls_ended splits v v' →
      SplitRenameVal ls_ended splits (.loanShr ℓ v) (.loanShr ℓ v')
  | loanShr_noop {splits : List (Loan × Loan)} {ℓ_a ℓ_r : Loan} {v v' : Val}
      (hmem : ℓ_r ∈ ls_ended) :
      SplitRenameVal ls_ended splits v v' →
      SplitRenameVal ls_ended ((ℓ_a, ℓ_r) :: splits) (.loanShr ℓ_a v) (.loanShr ℓ_a v')
  | loanShr_rename {splits : List (Loan × Loan)} {ℓ_a ℓ_r : Loan} {v v' : Val}
      (hmem : ℓ_a ∈ ls_ended) :
      SplitRenameVal ls_ended splits v v' →
      SplitRenameVal ls_ended ((ℓ_a, ℓ_r) :: splits) (.loanShr ℓ_a v) (.loanShr ℓ_r v')

private theorem SplitRenameVal.mono {ls₁ ls₂ : List Loan} {splits : List (Loan × Loan)} {w w' : Val}
    (hsub : ∀ ℓ ∈ ls₁, ℓ ∈ ls₂) (hs : SplitRenameVal ls₁ splits w w') :
    SplitRenameVal ls₂ splits w w' := by
  induction hs with
  | refl v => exact .refl v
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | pair _ _ iha ihb => exact .pair iha ihb
  | loanShr_keep _ ih => exact .loanShr_keep ih
  | loanShr_noop hm _ ih => exact .loanShr_noop (hsub _ hm) ih
  | loanShr_rename hm _ ih => exact .loanShr_rename (hsub _ hm) ih

private theorem SplitRenameVal.eq_of_nil {ls : List Loan} {splits : List (Loan × Loan)} {w w' : Val}
    (hs : SplitRenameVal ls splits w w') (hnil : splits = []) : w' = w := by
  induction hs with
  | refl _ => rfl
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih => rw [ih hnil]
  | pair _ _ iha ihb =>
    obtain ⟨ha, hb⟩ := List.append_eq_nil_iff.mp hnil
    rw [iha ha, ihb hb]
  | loanShr_noop _ _ _ | loanShr_rename _ _ _ => simp at hnil

private theorem SplitRenameVal.containsSym_eq {ls : List Loan} {splits : List (Loan × Loan)}
    {w w' : Val} (hs : SplitRenameVal ls splits w w') (σ : SymId) :
    w'.containsSym σ = w.containsSym σ := by
  induction hs <;> simp_all [Val.containsSym]

private theorem SplitRenameVal.fst_sublist_allLoansShr {ls : List Loan} {splits : List (Loan × Loan)}
    {w w' : Val} (hs : SplitRenameVal ls splits w w') :
    (splits.map Prod.fst).Sublist w.allLoansShr := by
  induction hs with
  | refl _ => simp
  | left _ _ ih | right _ _ ih => simpa [Val.allLoansShr] using ih
  | pair _ _ iha ihb => simpa [List.map_append, Val.allLoansShr] using iha.append ihb
  | loanShr_keep _ ih => simpa [Val.allLoansShr] using List.Sublist.cons _ ih
  | loanShr_noop _ _ ih | loanShr_rename _ _ ih =>
    simp only [List.map_cons, Val.allLoansShr]
    exact List.Sublist.cons_cons _ ih

private theorem SplitRenameVal.allLoansShr_mem_or {ls : List Loan} {splits : List (Loan × Loan)}
    {w w' : Val} (hs : SplitRenameVal ls splits w w') {ℓ : Loan} (hℓ : ℓ ∈ w.allLoansShr) :
    ℓ ∈ ls ∨ ℓ ∈ w'.allLoansShr := by
  induction hs with
  | refl _ => exact Or.inr hℓ
  | left _ _ ih | right _ _ ih => exact ih hℓ
  | pair _ _ iha ihb =>
    rcases List.mem_append.mp hℓ with ha | hb
    · exact (iha ha).imp id (List.mem_append_left _)
    · exact (ihb hb).imp id (List.mem_append_right _)
  | loanShr_keep _ ih | loanShr_noop _ _ ih =>
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · exact Or.inr (.head _)
    · exact (ih hℓ').imp id (.tail _)
  | loanShr_rename hm _ ih =>
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · exact Or.inl hm
    · exact (ih hℓ').imp id (.tail _)

private theorem SplitRenameVal.substLoan_of_not_mem {ls : List Loan} {splits : List (Loan × Loan)}
    {w w' : Val} {ℓ_new ℓ_old : Loan}
    (hs : SplitRenameVal ls splits w w')
    (hnot_fst : ℓ_old ∉ w.allLoansShr)
    (hnot_snd : ℓ_old ∉ splits.map Prod.snd) :
    SplitRenameVal ls splits (w.substLoan ℓ_new ℓ_old) (w'.substLoan ℓ_new ℓ_old) := by
  induction hs with
  | refl v => exact .refl (v.substLoan ℓ_new ℓ_old)
  | left τ _ ih =>
    exact .left τ (ih (by simpa [Val.allLoansShr] using hnot_fst) hnot_snd)
  | right τ _ ih =>
    exact .right τ (ih (by simpa [Val.allLoansShr] using hnot_fst) hnot_snd)
  | pair _ _ iha ihb =>
    simp only [Val.allLoansShr, List.mem_append, not_or] at hnot_fst
    simp only [List.map_append, List.mem_append, not_or] at hnot_snd
    exact .pair (iha hnot_fst.1 hnot_snd.1) (ihb hnot_fst.2 hnot_snd.2)
  | @loanShr_keep _ ℓ _ _ _ ih =>
    simp only [Val.allLoansShr, List.mem_cons, not_or] at hnot_fst
    have hne : (ℓ == ℓ_old) = Bool.false := beq_false_of_ne (Ne.symm hnot_fst.1)
    simpa [Val.substLoan, hne] using .loanShr_keep (ih hnot_fst.2 hnot_snd)
  | @loanShr_noop _ ℓ_a ℓ_r _ _ hm _ ih =>
    simp only [Val.allLoansShr, List.mem_cons, not_or] at hnot_fst
    simp only [List.map_cons, List.mem_cons, not_or] at hnot_snd
    have hne : (ℓ_a == ℓ_old) = Bool.false := beq_false_of_ne (Ne.symm hnot_fst.1)
    simpa [Val.substLoan, hne] using .loanShr_noop hm (ih hnot_fst.2 hnot_snd.2)
  | @loanShr_rename _ ℓ_a ℓ_r _ _ hm _ ih =>
    simp only [Val.allLoansShr, List.mem_cons, not_or] at hnot_fst
    simp only [List.map_cons, List.mem_cons, not_or] at hnot_snd
    have hne_a : (ℓ_a == ℓ_old) = Bool.false := beq_false_of_ne (Ne.symm hnot_fst.1)
    have hne_r : (ℓ_r == ℓ_old) = Bool.false := beq_false_of_ne (Ne.symm hnot_snd.1)
    simpa [Val.substLoan, hne_a, hne_r] using .loanShr_rename hm (ih hnot_fst.2 hnot_snd.2)

private theorem SplitRenameVal.peel_cons {ls_ended : List Loan} {ℓ_a ℓ_r : Loan}
    {splits' : List (Loan × Loan)} {w w' : Val}
    (hs : SplitRenameVal ls_ended ((ℓ_a, ℓ_r) :: splits') w w')
    (hnodup : w.allLoansShr.Nodup)
    (hne : ℓ_r ≠ ℓ_a)
    (hnot_snd : ℓ_a ∉ splits'.map Prod.snd) :
    ℓ_a ∈ w.allLoansShr ∧
      ((ℓ_r ∈ ls_ended ∧ SplitRenameVal ls_ended splits' w w') ∨
       (ℓ_a ∈ ls_ended ∧ SplitRenameVal ls_ended splits' (w.substLoan ℓ_r ℓ_a) (w'.substLoan ℓ_r ℓ_a))) := by
  generalize hsp : (ℓ_a, ℓ_r) :: splits' = sp at hs
  induction hs generalizing splits' with
  | refl _ => simp at hsp
  | left τ _ ih =>
    obtain ⟨hm, hcases⟩ := ih (by simpa [Val.allLoansShr] using hnodup) hnot_snd hsp
    refine ⟨by simpa [Val.allLoansShr] using hm, ?_⟩
    rcases hcases with ⟨hr, hs'⟩ | ⟨ha, hs'⟩
    · exact Or.inl ⟨hr, .left τ hs'⟩
    · exact Or.inr ⟨ha, .left τ hs'⟩
  | right τ _ ih =>
    obtain ⟨hm, hcases⟩ := ih (by simpa [Val.allLoansShr] using hnodup) hnot_snd hsp
    refine ⟨by simpa [Val.allLoansShr] using hm, ?_⟩
    rcases hcases with ⟨hr, hs'⟩ | ⟨ha, hs'⟩
    · exact Or.inl ⟨hr, .right τ hs'⟩
    · exact Or.inr ⟨ha, .right τ hs'⟩
  | @loanShr_keep _ ℓ u u' _ ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnodup
    obtain ⟨hm, hcases⟩ := ih hnodup.2 hnot_snd hsp
    have hne_ℓ : (ℓ == ℓ_a) = Bool.false := beq_false_of_ne (fun e => hnodup.1 (e ▸ hm))
    refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
    rcases hcases with ⟨hr, hs'⟩ | ⟨ha, hs'⟩
    · exact Or.inl ⟨hr, .loanShr_keep hs'⟩
    · exact Or.inr ⟨ha, by simpa [Val.substLoan, hne_ℓ] using .loanShr_keep hs'⟩
  | @loanShr_noop _ ℓ_a' ℓ_r' u u' hm hsub _ =>
    injection hsp with hhd htl; injection hhd with ha_eq hr_eq; subst ha_eq hr_eq htl
    exact ⟨.head _, Or.inl ⟨hm, .loanShr_keep hsub⟩⟩
  | @loanShr_rename _ ℓ_a' ℓ_r' u u' hm hsub _ =>
    injection hsp with hhd htl; injection hhd with ha_eq hr_eq; subst ha_eq hr_eq htl
    simp only [Val.allLoansShr, List.nodup_cons] at hnodup
    have hne_ra : (ℓ_r == ℓ_a) = Bool.false := beq_false_of_ne hne
    refine ⟨.head _, Or.inr ⟨hm, ?_⟩⟩
    simpa [Val.substLoan, hne_ra] using .loanShr_keep (hsub.substLoan_of_not_mem hnodup.1 hnot_snd)
  | @pair splits_a splits_b a a' b b' ha hb iha ihb =>
    have hnodup_ab : (a.allLoansShr ++ b.allLoansShr).Nodup := by simpa [Val.allLoansShr] using hnodup
    obtain ⟨hnodup_a, hnodup_b, hdisj_ab⟩ := List.nodup_append.mp hnodup_ab
    cases splits_a with
    | nil =>
      simp only [List.nil_append] at hsp
      have ha_eq := ha.eq_of_nil rfl; subst ha_eq
      obtain ⟨hm_b, hcases⟩ := ihb hnodup_b hnot_snd hsp
      refine ⟨by simpa [Val.allLoansShr] using List.mem_append_right _ hm_b, ?_⟩
      rcases hcases with ⟨hr, hsb'⟩ | ⟨ha_m, hsb'⟩
      · exact Or.inl ⟨hr, by simpa using .pair ha hsb'⟩
      · exact Or.inr ⟨ha_m, by simpa [Val.substLoan] using .pair (SplitRenameVal.refl (a'.substLoan ℓ_r ℓ_a)) hsb'⟩
    | cons p splits_a' =>
      simp only [List.cons_append, List.cons.injEq] at hsp
      obtain ⟨rfl, rfl⟩ := hsp
      simp only [List.map_append, List.mem_append, not_or] at hnot_snd
      obtain ⟨hm_a, hcases⟩ := iha hnodup_a hnot_snd.1 rfl
      have hnot_b : ℓ_a ∉ b.allLoansShr := fun hb_m => hdisj_ab _ hm_a _ hb_m rfl
      refine ⟨by simpa [Val.allLoansShr] using List.mem_append_left _ hm_a, ?_⟩
      rcases hcases with ⟨hr, hsa'⟩ | ⟨ha_m, hsa'⟩
      · exact Or.inl ⟨hr, .pair hsa' hb⟩
      · exact Or.inr ⟨ha_m, .pair hsa' (hb.substLoan_of_not_mem hnot_b hnot_snd.2)⟩

private theorem SharedReborrowVal.factor_keep {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    ∃ v_s ls_strip,
      StripLoansVal v v_s ls_strip ∧
      SplitRenameVal v_f.allLoansShr splits v_s v_k ∧
      (∀ ℓ ∈ ls_strip, ℓ ∈ v_f.allLoansShr) := by
  induction h with
  | lit l => exact ⟨.lit l, [], .refl _, .refl _, by simp⟩
  | borrowShr ℓ => exact ⟨.borrowShr ℓ, [], .refl _, .refl _, by simp⟩
  | sym _ _ _ _ => exact ⟨_, [], .refl _, .refl _, by simp⟩
  | left τ _ ih =>
    obtain ⟨v_s, ls, hs, hr, hmem⟩ := ih
    exact ⟨.left v_s τ, ls, .left τ hs, .left τ hr, hmem⟩
  | right τ _ ih =>
    obtain ⟨v_s, ls, hs, hr, hmem⟩ := ih
    exact ⟨.right v_s τ, ls, .right τ hs, .right τ hr, hmem⟩
  | pair _ _ _ iha ihb =>
    obtain ⟨a_s, lsa, hsa, hra, hma⟩ := iha
    obtain ⟨b_s, lsb, hsb, hrb, hmb⟩ := ihb
    refine ⟨.pair a_s b_s, lsa ++ lsb, .pair hsa hsb, .pair (hra.mono ?_) (hrb.mono ?_), ?_⟩
    · intro ℓ hℓ; exact List.mem_append_left _ hℓ
    · intro ℓ hℓ; exact List.mem_append_right _ hℓ
    · intro ℓ hℓ
      rcases List.mem_append.mp hℓ with ha | hb
      · exact List.mem_append_left _ (hma ℓ ha)
      · exact List.mem_append_right _ (hmb ℓ hb)
  | loanShr_keep _ ih =>
    obtain ⟨v_s, ls, hs, hr, hmem⟩ := ih
    exact ⟨.loanShr _ v_s, ls, .loanShr_keep hs, .loanShr_keep hr, hmem⟩
  | loanShr_fresh _ ih =>
    obtain ⟨v_s, ls, hs, hr, hmem⟩ := ih
    refine ⟨v_s, _ :: ls, .loanShr_strip hs, hr.mono (fun _ hm => .tail _ hm), ?_⟩
    intro ℓ hℓ
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · exact .head _
    · exact .tail _ (hmem ℓ hℓ')
  | loanShr_split_keep _ ih =>
    obtain ⟨v_s, ls, hs, hr, hmem⟩ := ih
    exact ⟨.loanShr _ v_s, ls, .loanShr_keep hs,
      .loanShr_noop (.head _) (hr.mono (fun _ hm => .tail _ hm)),
      fun ℓ hℓ => .tail _ (hmem ℓ hℓ)⟩
  | loanShr_split_fresh _ ih =>
    obtain ⟨v_s, ls, hs, hr, hmem⟩ := ih
    exact ⟨.loanShr _ v_s, ls, .loanShr_keep hs,
      .loanShr_rename (.head _) (hr.mono (fun _ hm => .tail _ hm)),
      fun ℓ hℓ => .tail _ (hmem ℓ hℓ)⟩

private theorem SharedReborrowVal.noMut_and_borEq {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    v.containsLoanMut ℓ = Bool.false ∧
    v.containsBorrowMut ℓ = Bool.false ∧
    v_k.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ ∧
    v_f.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  induction h with
  | lit _ | borrowShr _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | sym hp _ _ _ =>
    have heq := Val.stripLoansShr_eq_of_isPlainVal hp
    have hno : ∀ w : Val, w.isPlainVal = Bool.true →
        w.containsLoanMut ℓ = Bool.false ∧ w.containsBorrowMut ℓ = Bool.false ∧
        w.containsBorrowShrRes ℓ = Bool.false := by
      intro w hw; induction w <;> simp_all [Val.isPlainVal, Val.containsLoanMut,
        Val.containsBorrowMut, Val.containsBorrowShrRes]
    obtain ⟨h₁, h₂, h₃⟩ := hno _ hp
    exact ⟨h₁, h₂, rfl, h₃.symm⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.containsLoanMut, Val.containsBorrowMut, Val.containsBorrowShrRes] using ih
  | pair _ _ _ iha ihb =>
    simp [Val.containsLoanMut, Val.containsBorrowMut, Val.containsBorrowShrRes,
      iha.1, iha.2.1, iha.2.2.1, iha.2.2.2, ihb.1, ihb.2.1, ihb.2.2.1, ihb.2.2.2]

private theorem SharedReborrowVal.stripLoansShr_shape {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    (∀ ℓ u, v_k.stripLoansShr ≠ .borrowMut ℓ u ∧ v_f.stripLoansShr ≠ .borrowMut ℓ u) ∧
    (∀ ℓ, (v_k.stripLoansShr = .borrowShr ℓ ∨ v_f.stripLoansShr = .borrowShr ℓ) →
      ∃ vh, v.lookup vh = some (.borrowShr ℓ)) := by
  induction h with
  | lit _ => exact ⟨fun _ _ => ⟨by simp [Val.stripLoansShr], by simp [Val.stripLoansShr]⟩,
      fun _ h => by simp [Val.stripLoansShr] at h⟩
  | borrowShr ℓ₀ =>
    refine ⟨fun _ _ => ⟨by simp [Val.stripLoansShr], by simp [Val.stripLoansShr]⟩, fun ℓ h => ?_⟩
    rcases h with h | h <;> (simp only [Val.stripLoansShr, Val.borrowShr.injEq] at h; subst h; exact ⟨.here, rfl⟩)
  | sym hp _ _ _ =>
    rw [Val.stripLoansShr_eq_of_isPlainVal hp]
    refine ⟨fun _ _ => ⟨fun e => by simp [e, Val.isPlainVal] at hp, by simp [Val.stripLoansShr]⟩, fun _ h => ?_⟩
    rcases h with e | e
    · simp [e, Val.isPlainVal] at hp
    · simp [Val.stripLoansShr] at e
  | left _ _ _ | right _ _ _ | pair _ _ _ _ _ =>
    exact ⟨fun _ _ => ⟨by simp [Val.stripLoansShr], by simp [Val.stripLoansShr]⟩,
      fun _ h => by simp [Val.stripLoansShr] at h⟩
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    refine ⟨ih.1, fun ℓ h => ?_⟩
    obtain ⟨vh, hl⟩ := ih.2 ℓ h
    exact ⟨Hole.ValHole.prepend .loanShr vh, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩

private theorem RewriteBorrowShr.eq_of_freshLoan {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hf : Ω₂.FreshLoan ℓ₁) : Ω₁ = Ω₂ := by
  cases hrew with
  | refl => rfl
  | step _ _ hupd _ =>
    exfalso
    have hc := hf.containsLoan_false_of_lookup (State.lookup_of_update hupd)
    simp [Val.containsLoan] at hc

private theorem RewriteBorrowShr.freshLoan_bwd {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hne : ℓ₀ ≠ ℓ) (hf : Ω₂.FreshLoan ℓ) :
    Ω₁.FreshLoan ℓ := by
  induction hrew with
  | refl => exact hf
  | step _ hlook hupd huniq ih =>
    have hinv := (State.update_idem hupd _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    exact ih (State.FreshLoan.of_update hf hinv (by simp [Val.containsLoan, beq_false_of_ne hne.symm]))

private theorem RewriteBorrowShrList.freshLoan_bwd {splits : List (Loan × Loan)} {ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hne : ∀ p ∈ splits, p.1 ≠ ℓ) (hf : Ω₂.FreshLoan ℓ) :
    Ω₁.FreshLoan ℓ := by
  induction hrew with
  | nil => exact hf
  | cons hhead _ ih =>
    exact hhead.freshLoan_bwd (hne _ (.head _)) (ih (fun p hp => hne p (.tail _ hp)) hf)

private theorem RewriteBorrowShr.substLoan_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hne : ℓ₁ ≠ ℓ₀) (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) :
    Ω₂.substLoan ℓ₁ ℓ₀ = Ω₁.substLoan ℓ₁ ℓ₀ := by
  induction hrew with
  | refl => rfl
  | @step Ω_prev Ω_curr h _ hlook hupd huniq ih =>
    have hupd_subst := State.update_substLoan Ω_prev h (.borrowShr ℓ₁) ℓ₁ ℓ₀
    have hlook_subst : (Ω_prev.substLoan ℓ₁ ℓ₀).lookup h = some (.borrowShr ℓ₁) := by
      rw [State.lookup_substLoan, hlook]; simp [Val.substLoan]
    have hw_subst : (Val.borrowShr ℓ₁).substLoan ℓ₁ ℓ₀ = .borrowShr ℓ₁ := by
      simp [Val.substLoan, beq_false_of_ne hne]
    rw [hw_subst, hupd, Option.map_some,
        State.update_self_of_lookup_uniqueAbsIn ((Hole.uniqueAbsIn_substLoan ℓ₁ ℓ₀).mpr huniq) hlook_subst]
      at hupd_subst
    exact (Option.some.inj hupd_subst).symm.trans ih

private theorem RewriteBorrowShr.not_contains_inv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) :
    (∀ ℓ, ¬ Ω₂.containsLoanShr ℓ → ¬ Ω₁.containsLoanShr ℓ) ∧
    (∀ ℓ, ¬ Ω₂.containsLoanMut ℓ → ¬ Ω₁.containsLoanMut ℓ) ∧
    (∀ ℓ, ¬ Ω₂.containsBorrowMut ℓ → ¬ Ω₁.containsBorrowMut ℓ) ∧
    (∀ ℓ, ℓ ≠ ℓ₀ → ¬ Ω₂.containsBorrowShrRes ℓ → ¬ Ω₁.containsBorrowShrRes ℓ) := by
  induction hrew with
  | refl => exact ⟨fun _ => id, fun _ => id, fun _ => id, fun _ _ => id⟩
  | step _ hlook hupd huniq ih =>
    have hinv := (State.update_idem hupd _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    exact ⟨fun ℓ h => ih.1 ℓ (State.not_containsLoanShr_of_update_any hinv h rfl),
      fun ℓ h => ih.2.1 ℓ (State.not_containsLoanMut_of_update_any hinv h rfl),
      fun ℓ h => ih.2.2.1 ℓ (State.not_containsBorrowMut_of_update_any hinv h rfl),
      fun ℓ hne h => ih.2.2.2 ℓ hne (State.not_containsBorrowShrRes_of_update_any hinv h
        (by simp [Val.containsBorrowShrRes, hne]))⟩

private theorem RewriteBorrowShrList.containsLoanShr_fwd {splits : List (Loan × Loan)} {ℓ : Loan}
    {Ω₁ Ω₂ : State} (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hc : Ω₁.containsLoanShr ℓ) :
    Ω₂.containsLoanShr ℓ := by
  induction hrew with
  | nil => exact hc
  | cons hhead _ ih =>
    exact ih (Classical.byContradiction fun hno => hhead.not_contains_inv.1 ℓ hno hc)

private theorem RewriteBorrowShrList.allUniqueAbs {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hu : Ω₁.AllUniqueAbs) : Ω₂.AllUniqueAbs := by
  simpa only [State.AllUniqueAbs, hrew.abs_map_absId_eq] using hu

private theorem Val.allLoansShr_substLoan (w : Val) (ℓ_new ℓ_old : Loan) :
    (w.substLoan ℓ_new ℓ_old).allLoansShr =
      w.allLoansShr.map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) := by
  induction w <;> simp_all [Val.substLoan, Val.allLoansShr]

private theorem nodup_map_substLoan {l : List Loan} (hnodup : l.Nodup) {ℓ_new ℓ_old : Loan}
    (hnot : ℓ_new ∉ l) :
    (l.map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ)).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup hnot
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    refine ⟨fun y hy hEq => ?_, ih hnodup.2 hnot.2⟩
    by_cases hx : x == ℓ_old <;> by_cases hy' : y == ℓ_old
    · exact hnodup.1 ((eq_of_beq hx).trans (eq_of_beq hy').symm ▸ hy)
    · simp only [hx, hy', ↓reduceIte, Bool.false_eq_true] at hEq
      exact hnot.2 (hEq ▸ hy)
    · simp only [hx, hy', ↓reduceIte, Bool.false_eq_true] at hEq
      exact hnot.1 hEq
    · simp only [hx, hy', Bool.false_eq_true, ↓reduceIte] at hEq
      exact hnodup.1 (hEq ▸ hy)

private theorem Val.nodup_allLoansShr_substLoan {w : Val} (hnodup : w.allLoansShr.Nodup)
    {ℓ_new ℓ_old : Loan} (hnot : ℓ_new ∉ w.allLoansShr) :
    (w.substLoan ℓ_new ℓ_old).allLoansShr.Nodup := by
  rw [Val.allLoansShr_substLoan]
  exact nodup_map_substLoan hnodup hnot

private theorem Val.not_mem_allLoansShr_substLoan {w : Val} {ℓ_new ℓ_old ℓ : Loan}
    (hnot : ℓ ∉ w.allLoansShr) (hne : ℓ ≠ ℓ_new) :
    ℓ ∉ (w.substLoan ℓ_new ℓ_old).allLoansShr := by
  rw [Val.allLoansShr_substLoan, List.mem_map]
  rintro ⟨y, hy, hEq⟩
  by_cases hy' : y == ℓ_old
  · simp only [hy', ↓reduceIte] at hEq; exact hne hEq.symm
  · simp only [hy', Bool.false_eq_true, ↓reduceIte] at hEq; exact hnot (hEq ▸ hy)

private theorem Val.noMut_substLoan {w : Val}
    (hno : ∀ ℓ, w.containsLoanMut ℓ = Bool.false ∧ w.containsBorrowMut ℓ = Bool.false)
    (ℓ_new ℓ_old ℓ : Loan) :
    (w.substLoan ℓ_new ℓ_old).containsLoanMut ℓ = Bool.false ∧
    (w.substLoan ℓ_new ℓ_old).containsBorrowMut ℓ = Bool.false := by
  induction w with
  | lit _ | bot _ | sym _ _ | ignored _ | borrowShr _ | borrowRes _ =>
    simp [Val.substLoan, Val.containsLoanMut, Val.containsBorrowMut]
  | loanMut ℓ₀ _ =>
    have h₀ := (hno ℓ₀).1; simp [Val.containsLoanMut] at h₀
  | borrowMut ℓ₀ _ _ =>
    have h₀ := (hno ℓ₀).2; simp [Val.containsBorrowMut] at h₀
  | left u _ ih | right u _ ih | loanShr _ u ih =>
    exact ih (fun ℓ' => by simpa [Val.containsLoanMut, Val.containsBorrowMut] using hno ℓ')
  | pair a b iha ihb =>
    have ha := iha (fun ℓ' => ⟨(Bool.or_eq_false_iff.mp (hno ℓ').1).1, (Bool.or_eq_false_iff.mp (hno ℓ').2).1⟩)
    have hb := ihb (fun ℓ' => ⟨(Bool.or_eq_false_iff.mp (hno ℓ').1).2, (Bool.or_eq_false_iff.mp (hno ℓ').2).2⟩)
    simp [Val.substLoan, Val.containsLoanMut, Val.containsBorrowMut, ha.1, ha.2, hb.1, hb.2]

private theorem Val.containsLoan_substLoan_false {w : Val} {ℓ_new ℓ_old ℓ : Loan}
    (hc : w.containsLoan ℓ = Bool.false) (hne : ℓ ≠ ℓ_new) :
    (w.substLoan ℓ_new ℓ_old).containsLoan ℓ = Bool.false := by
  have hne_b : (ℓ == ℓ_new) = Bool.false := beq_false_of_ne hne
  induction w with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih => exact ih hc
  | pair _ _ iha ihb =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc
    simp [Val.substLoan, Val.containsLoan, iha hc.1, ihb hc.2]
  | loanMut ℓ₀ _ | borrowShr ℓ₀ | borrowRes ℓ₀ =>
    simp only [Val.substLoan, Val.containsLoan] at hc ⊢
    split <;> simp [hne_b, hc]
  | borrowMut ℓ₀ _ ih | loanShr ℓ₀ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc
    simp only [Val.substLoan, Val.containsLoan, ih hc.2, Bool.or_false]
    split <;> simp [hne_b, hc.1]

private theorem State.FreshLoan.substLoan {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) (hne : ℓ ≠ ℓ_new) :
    (Ω.substLoan ℓ_new ℓ_old).FreshLoan ℓ := by
  rintro (⟨id, z, hlook, hc⟩ | ⟨B, hB, hc⟩)
  · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hlook
    obtain ⟨w, hw, rfl⟩ := hlook
    have hcw : w.containsLoan ℓ = Bool.false :=
      Bool.eq_false_iff.mpr fun hct => hf (Or.inl ⟨id, w, hw, hct⟩)
    rw [Val.containsLoan_substLoan_false hcw hne] at hc; cases hc
  · simp only [State.substLoan, List.mem_map] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    simp only [RegionAbs.containsLoan, RegionAbs.substLoan, List.any_map, List.any_eq_true,
      Function.comp_apply] at hc
    obtain ⟨w, hw, hcw⟩ := hc
    have hcw₀ : w.containsLoan ℓ = Bool.false :=
      Bool.eq_false_iff.mpr fun hct => hf (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, hct⟩⟩)
    rw [Val.containsLoan_substLoan_false hcw₀ hne] at hcw; cases hcw

private theorem SplitRenameVal.execute {ls_ended : List Loan} {splits : List (Loan × Loan)}
    {Ω_cur Ω_rew Ω₃ : State} {h_loan : Hole} {ℓ_root : Loan} {w w' : Val}
    (hs : SplitRenameVal ls_ended splits w w')
    (hrew : RewriteBorrowShrList splits Ω_rew Ω₃)
    (hlook : Ω_cur.lookup h_loan = some (.loanShr ℓ_root w))
    (hupd : Ω_cur.update h_loan (.loanShr ℓ_root w') = some Ω_rew)
    (huniq : h_loan.UniqueAbsIn Ω_cur)
    (hnodup_w : w.allLoansShr.Nodup)
    (hnodup_s : (splits.map Prod.snd).Nodup)
    (hnoMut_w : ∀ ℓ, w.containsLoanMut ℓ = Bool.false ∧ w.containsBorrowMut ℓ = Bool.false)
    (hf_ended : ∀ ℓ' ∈ ls_ended, Ω₃.FreshLoan ℓ' ∧ ℓ' ≠ ℓ_root)
    (hf_snd : ∀ p ∈ splits, Ω_cur.FreshLoan p.2) :
    StateRelM 0 Ω_cur Ω₃ := by
  induction hrew generalizing Ω_cur w w' with
  | nil _ =>
    have hw_eq := hs.eq_of_nil rfl; subst hw_eq
    rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd
    injection hupd with hEq; subst hEq; exact .refl _
  | @cons ℓ_a ℓ_r splits' Ω_rew Ω_mid Ω₃ hhead htail ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup_s
    have hfs_r := hf_snd (ℓ_a, ℓ_r) (.head _)
    have hlook_no_r := hfs_r.containsLoan_false_of_lookup hlook
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hlook_no_r
    have hr_not_w : ℓ_r ∉ w.allLoansShr := fun hm => by
      have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hm)
      rw [hlook_no_r.2] at hc; cases hc
    have hnodup_fst : ((ℓ_a, ℓ_r) :: splits').map Prod.fst |>.Nodup :=
      hs.fst_sublist_allLoansShr.nodup hnodup_w
    simp only [List.map_cons, List.nodup_cons] at hnodup_fst
    have ha_mem_w : ℓ_a ∈ w.allLoansShr :=
      hs.fst_sublist_allLoansShr.subset (.head _)
    have hne_ra : ℓ_r ≠ ℓ_a := fun e => hr_not_w (e ▸ ha_mem_w)
    have ha_not_snd : ℓ_a ∉ splits'.map Prod.snd := by
      rw [List.mem_map]; rintro ⟨q, hq, hq_eq⟩
      have hfq := (hf_snd q (.tail _ hq)).containsLoan_false_of_lookup hlook
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hfq
      have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp ha_mem_w)
      rw [← hq_eq, hfq.2] at hc; cases hc
    obtain ⟨_, hcases⟩ := hs.peel_cons hnodup_w hne_ra ha_not_snd
    rcases hcases with ⟨hr_end, hs'⟩ | ⟨ha_end, hs'⟩
    · have hf_mid_r : Ω_mid.FreshLoan ℓ_r :=
        htail.freshLoan_bwd (fun q hq hEq => hr_not_w (hEq ▸ hs'.fst_sublist_allLoansShr.subset (List.mem_map_of_mem hq)))
          (hf_ended ℓ_r hr_end).1
      have hEq_rew := hhead.eq_of_freshLoan hf_mid_r
      subst hEq_rew
      exact ih hs' hlook hupd huniq hnodup_w hnodup_s.2 hnoMut_w hf_ended
        (fun q hq => hf_snd q (.tail _ hq))
    · have hf_mid_a : Ω_mid.FreshLoan ℓ_a :=
        htail.freshLoan_bwd (fun q hq hEq => hnodup_fst.1 (hEq ▸ List.mem_map_of_mem hq))
          (hf_ended ℓ_a ha_end).1
      have hsub_rew : Ω_rew.substLoan ℓ_r ℓ_a = Ω_mid :=
        (RewriteBorrowShr.substLoan_eq hne_ra hhead).symm.trans
          (State.substLoan_eq_self_of_freshLoan hf_mid_a)
      have hne_root_a : ℓ_root ≠ ℓ_a := (hf_ended ℓ_a ha_end).2.symm
      have hne_root_b : (ℓ_root == ℓ_a) = Bool.false := beq_false_of_ne hne_root_a
      have hupd_inv : Ω_rew.update h_loan (.loanShr ℓ_root w) = some Ω_cur :=
        (State.update_idem hupd _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
      have hvalid_a : Ω_cur.ValidSubstLoan ℓ_a :=
        Or.inr ⟨State.containsLoanShr_of_lookup_val hlook
            (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp ha_mem_w]),
          State.not_containsLoanMut_of_update_any hupd_inv
            (hhead.not_contains_inv.2.1 ℓ_a (fun hc => hf_mid_a (State.containsLoan_of_containsLoanMut hc)))
            (by simpa [Val.containsLoanMut] using (hnoMut_w ℓ_a).1),
          State.not_containsBorrowMut_of_update_any hupd_inv
            (hhead.not_contains_inv.2.2.1 ℓ_a (fun hc => hf_mid_a (State.containsLoan_of_containsBorrowMut hc)))
            (by simpa [Val.containsBorrowMut] using (hnoMut_w ℓ_a).2)⟩
      have hstep₁ : StateRelM 0 Ω_cur (Ω_cur.substLoan ℓ_r ℓ_a) :=
        StateRelM.substLoan hfs_r hvalid_a
      have hlook' : (Ω_cur.substLoan ℓ_r ℓ_a).lookup h_loan =
          some (.loanShr ℓ_root (w.substLoan ℓ_r ℓ_a)) := by
        rw [State.lookup_substLoan, hlook]; simp [Val.substLoan, hne_root_b]
      have hupd' : (Ω_cur.substLoan ℓ_r ℓ_a).update h_loan (.loanShr ℓ_root (w'.substLoan ℓ_r ℓ_a)) =
          some Ω_mid := by
        have hu := State.update_substLoan Ω_cur h_loan (.loanShr ℓ_root w') ℓ_r ℓ_a
        simp only [Val.substLoan, hne_root_b, Bool.false_eq_true, ↓reduceIte,
          hupd, Option.map_some, hsub_rew] at hu
        exact hu
      refine hstep₁.trans₀ (ih hs' hlook' hupd' ((Hole.uniqueAbsIn_substLoan ℓ_r ℓ_a).mpr huniq)
        (Val.nodup_allLoansShr_substLoan hnodup_w hr_not_w) hnodup_s.2
        (Val.noMut_substLoan hnoMut_w ℓ_r ℓ_a) hf_ended
        (fun q hq => ?_))
      have hne_qr : q.2 ≠ ℓ_r := fun e => hnodup_s.1 (e ▸ List.mem_map_of_mem hq)
      exact (hf_snd q (.tail _ hq)).substLoan hne_qr

private theorem StripLoansVal.allLoansShr_mem_or {v v' : Val} {ls : List Loan}
    (hs : StripLoansVal v v' ls) {ℓ : Loan} (hℓ : ℓ ∈ v.allLoansShr) :
    ℓ ∈ ls ∨ ℓ ∈ v'.allLoansShr := by
  induction hs with
  | refl _ => exact Or.inr hℓ
  | left _ _ ih | right _ _ ih => exact ih hℓ
  | loanShr_strip _ ih =>
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · exact Or.inl (.head _)
    · exact (ih hℓ').imp (.tail _) id
  | loanShr_keep _ ih =>
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · exact Or.inr (.head _)
    · exact (ih hℓ').imp id (.tail _)
  | pair _ _ iha ihb =>
    rcases List.mem_append.mp hℓ with ha | hb
    · exact (iha ha).imp (List.mem_append_left _) (List.mem_append_left _)
    · exact (ihb hb).imp (List.mem_append_right _) (List.mem_append_right _)

private theorem StripLoansVal.allLoansShr_perm {v v' : Val} {ls : List Loan}
    (hs : StripLoansVal v v' ls) : (ls ++ v'.allLoansShr).Perm v.allLoansShr := by
  induction hs with
  | refl _ => simp
  | left _ _ ih | right _ _ ih => simpa [Val.allLoansShr] using ih
  | @loanShr_strip ℓ _ _ _ _ ih => simpa [Val.allLoansShr] using List.Perm.cons ℓ ih
  | @loanShr_keep ℓ _ _ ls_u _ ih =>
    simpa [Val.allLoansShr] using
      (List.perm_middle (l₁ := ls_u) (a := ℓ) (l₂ := _)).trans (List.Perm.cons ℓ ih)
  | @pair a a' b b' lsa lsb _ _ iha ihb =>
    have h₁ : ((lsa ++ lsb) ++ (a'.allLoansShr ++ b'.allLoansShr)).Perm
        ((lsa ++ a'.allLoansShr) ++ (lsb ++ b'.allLoansShr)) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm_assoc lsb a'.allLoansShr b'.allLoansShr).append_left lsa
    exact h₁.trans (iha.append ihb)

private theorem StripLoansVal.noMut_eq {v v' : Val} {ls : List Loan}
    (hs : StripLoansVal v v' ls) (ℓ : Loan) :
    v'.containsLoanMut ℓ = v.containsLoanMut ℓ ∧ v'.containsBorrowMut ℓ = v.containsBorrowMut ℓ := by
  induction hs <;> simp_all [Val.containsLoanMut, Val.containsBorrowMut]

private theorem StripLoansVal.containsLoan_false {v v' : Val} {ls : List Loan}
    (hs : StripLoansVal v v' ls) {ℓ : Loan} (hc : v.containsLoan ℓ = Bool.false) :
    v'.containsLoan ℓ = Bool.false := by
  induction hs with
  | refl _ => exact hc
  | left _ _ ih | right _ _ ih => exact ih hc
  | loanShr_strip _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc
    exact ih hc.2
  | loanShr_keep _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc ⊢
    exact ⟨hc.1, ih hc.2⟩
  | pair _ _ iha ihb =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc ⊢
    exact ⟨iha hc.1, ihb hc.2⟩

private theorem State.FreshLoan.not_containsBorrowShrRes {Ω : State} {ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) : ¬ Ω.containsBorrowShrRes ℓ := by
  rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
  · exact hf (Or.inl ⟨id, z, hg, Val.containsLoan_of_containsBorrowShrRes hc⟩)
  · obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    exact hf (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨z, hz, Val.containsLoan_of_containsBorrowShrRes hzc⟩⟩)

private theorem release_two_borrows_rel {Ω_base Ω'_r : State} {h_first : Hole}
    {ℓ_first : Loan} {u_first w_sec : Val}
    (hu_abs : Ω_base.AllUniqueAbs)
    (hlook_first : Ω_base.lookup h_first = some (.loanShr ℓ_first u_first))
    (hnot_mut : ∀ ℓ u, w_sec ≠ .borrowMut ℓ u)
    (hbacked : ∀ ℓ', w_sec = .borrowShr ℓ' → Ω_base.containsLoanShr ℓ')
    (hrel : ReleaseAbsVals Ω_base [.borrowShr ℓ_first, w_sec] Ω'_r) :
    StateRelM 0 Ω_base Ω'_r := by
  cases hrel with
  | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
  | @sharedBorrow _ _ _ _ u₀ hfresh_u₀ hrest =>
    have hstep₀ : StateRelM 0 Ω_base (Ω_base.set (.unnamed u₀) (.borrowShr ℓ_first)) :=
      .freshSharedBorrow hlook_first hfresh_u₀
    generalize hw : w_sec = w₀ at hrest
    cases hrest with
    | plain _ hnil => cases hnil; exact hstep₀
    | mutBorrow _ _ _ _ _ _ => exact False.elim (hnot_mut _ _ hw)
    | @sharedBorrow _ _ ℓ' _ u₁ hfresh_u₁ hnil =>
      cases hnil
      have hc_set : (Ω_base.set (.unnamed u₀) (.borrowShr ℓ_first)).containsLoanShr ℓ' :=
        State.containsLoanShr_set_of_none hfresh_u₀ (hbacked ℓ' hw)
      obtain ⟨h', u', hlook'⟩ := State.exists_lookup_loanShr_of_containsLoanShr
        (Ω := Ω_base.set (.unnamed u₀) (.borrowShr ℓ_first)) hu_abs hc_set
      exact hstep₀.trans₀ (.freshSharedBorrow hlook' hfresh_u₁)

/-- `IsEndAbsWithLoans` commutes across `StateRel.reborrowSharedBorrow` when `a = absId`. -/
theorem endAbsWithLoans_comm_reborrowSharedBorrow_eq {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val} {splits : List (Loan × Loan)}
    {absId a : AbsId} {regions : List RegionVar}
    (hΩ_l : Ω_l.WF)
    (hhasLoan : ∀ ℓ : Loan, (∃ h, Ω_l.lookup h = some (.borrowShr ℓ)) → Ω_l.containsLoanShr ℓ)
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (_hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (_hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hEq : a = absId)
    (hstep : IsEndAbsWithLoans a
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }) Ω'_r) :
    ∃ Ω'_l, IsEndLoanNotAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  rcases hstep.to_canEndAbsWithLoans with ⟨hA, _, hrel_vals, _, hfresh_new⟩
  have hfreshAbs_3 : Ω₃.FreshAbsId absId :=
    hrewSplits.freshAbsId (hrew.freshAbsId (State.freshAbsId_of_update hfreshAbs hupd))
  rw [hEq, State.findAbs?_pushAbs_self hfreshAbs_3] at hA
  injection hA with hA_eq; subst hA_eq
  have hrem_eq :
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }).removeAbs a =
        Ω₃ := by
    rw [hEq]; exact State.removeAbs_pushAbs_self hfreshAbs_3
  rw [hrem_eq] at hrel_vals hfresh_new
  obtain ⟨v_s, ls_strip, hstrip, hrename, hstrip_mem⟩ := hpart.factor_keep
  have hperm_vs := hstrip.allLoansShr_perm
  have hnodup_ls_vs : (ls_strip ++ v_s.allLoansShr).Nodup := hperm_vs.nodup_iff.mpr hnodupInner
  obtain ⟨_, hnodup_vs, hdisj_ls_vs⟩ := List.nodup_append.mp hnodup_ls_vs
  have hlook_no₁ := _hfreshLoan.containsLoan_false_of_lookup hloan
  simp only [Val.containsLoan, Bool.or_eq_false_iff] at hlook_no₁
  have hp1_ne_1 : ∀ p ∈ splits, p.1 ≠ ℓ₁ := by
    intro p hp rfl
    have hm : p.1 ∈ v.allLoansShr :=
      hperm_vs.subset (List.mem_append_right _ (hrename.fst_sublist_allLoansShr.subset (List.mem_map_of_mem hp)))
    have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hm)
    rw [hlook_no₁.2] at hc; cases hc
  have hEq₁₂ : Ω₁ = Ω₂ :=
    hrew.eq_of_freshLoan (hrewSplits.freshLoan_bwd hp1_ne_1 (hfresh_new ℓ₁ (by simp [Val.allLoansShr])).1)
  subst hEq₁₂
  obtain ⟨Ω_s, hupd_s, hlook_s⟩ := State.update_lookup_self hloan (.loanShr ℓ₀ v_s)
  have hbor_strip : ∀ ℓ' ∈ ls_strip, ℓ' ≠ ℓ₀ ∧ ¬ Ω_l.containsBorrowShrRes ℓ' := by
    intro ℓ' hℓ'
    obtain ⟨hf₃, hstrip₁⟩ := hfresh_new ℓ' (by simp [Val.allLoansShr, hstrip_mem ℓ' hℓ'])
    have hne₀ : ℓ' ≠ ℓ₀ := by
      have hc := hstrip₁ (.borrowShr ℓ₀) (by simp [Val.stripLoansShr])
      simp only [Val.containsLoan, beq_eq_false_iff_ne] at hc; exact hc
    have hp1_ne : ∀ p ∈ splits, p.1 ≠ ℓ' := fun p hp hEq =>
      hdisj_ls_vs ℓ' hℓ' p.1 (hrename.fst_sublist_allLoansShr.subset (List.mem_map_of_mem hp)) hEq.symm
    have hnb₁ : ¬ Ω₁.containsBorrowShrRes ℓ' :=
      (hrewSplits.freshLoan_bwd hp1_ne hf₃).not_containsBorrowShrRes
    have hupd_inv : Ω₁.update h_loan (.loanShr ℓ₀ v) = some Ω_l :=
      (State.update_idem hupd _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hloan)
    have hvk_b : v_keep.containsBorrowShrRes ℓ' = Bool.false := by
      simpa [Val.containsBorrowShrRes] using
        Val.containsBorrowShrRes_false_of_lookup_not (State.lookup_of_update hupd) hnb₁
    exact ⟨hne₀, State.not_containsBorrowShrRes_of_update_any hupd_inv hnb₁
      (by simp [Val.containsBorrowShrRes, ← (hpart.noMut_and_borEq ℓ').2.2.1, hvk_b])⟩
  obtain ⟨Ω'_l, hseq_l, hrel_s⟩ := StripLoansVal.execute_at_loanShr hstrip
    hloan hupd_s huniq hnodupInner
    (fun ℓ => ⟨(hpart.noMut_and_borEq ℓ).1, (hpart.noMut_and_borEq ℓ).2.1⟩) huniqInner hbor_strip
  have hrel_3 : StateRelM 0 Ω_s Ω₃ :=
    hrename.execute hrewSplits hlook_s ((State.update_idem hupd_s _).trans hupd)
      (huniq.of_update hupd_s) hnodup_vs hnodupSplits
      (fun ℓ => ⟨(hstrip.noMut_eq ℓ).1.trans (hpart.noMut_and_borEq ℓ).1,
        (hstrip.noMut_eq ℓ).2.trans (hpart.noMut_and_borEq ℓ).2.1⟩)
      (fun ℓ' hℓ' => by
        obtain ⟨hf₃, hst₃⟩ := hfresh_new ℓ' (by simp [Val.allLoansShr, hℓ'])
        have hc := hst₃ (.borrowShr ℓ₀) (by simp [Val.stripLoansShr])
        simp only [Val.containsLoan, beq_eq_false_iff_ne] at hc
        exact ⟨hf₃, hc⟩)
      (fun p hp => by
        have hf_l := hfreshSplits p hp
        have hno_l := hf_l.containsLoan_false_of_lookup hloan
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno_l
        exact State.FreshLoan.of_update hf_l hupd_s
          (by simp [Val.containsLoan, hno_l.1, hstrip.containsLoan_false hno_l.2]))
  have hu_abs₃ : Ω₃.AllUniqueAbs := hrewSplits.allUniqueAbs (hΩ_l.allUniqueAbs.of_update hupd)
  obtain ⟨h_first, u_first, hlook_first⟩ := State.exists_lookup_loanShr_of_containsLoanShr (ℓ := ℓ₀) hu_abs₃
    (hrewSplits.containsLoanShr_fwd (State.containsLoanShr_of_lookup_val (ℓ := ℓ₀) (State.lookup_of_update hupd)
      (by simp [Val.containsLoanShr])))
  refine ⟨Ω'_l, hseq_l, hrel_s.trans₀ (hrel_3.trans₀ (release_two_borrows_rel hu_abs₃
    hlook_first (fun ℓ u => (hpart.stripLoansShr_shape.1 ℓ u).2)
    (fun ℓ' hw => ?_) (by simpa [Val.stripLoansShr] using hrel_vals)))⟩
  obtain ⟨vh, hlook_vh⟩ := hpart.stripLoansShr_shape.2 ℓ' (Or.inr hw)
  have hlook_step : Ω_l.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
  have hc_l : Ω_l.containsLoanShr ℓ' :=
    hhasLoan ℓ' ⟨(h_loan.step .loanShr).append vh, by rw [State.lookup_append hlook_step]; exact hlook_vh⟩
  have hnot_vf : ℓ' ∉ v_fresh.allLoansShr := fun hm => by
    have hf_st := (hfresh_new ℓ' (by simp [Val.allLoansShr, hm])).2
      v_fresh.stripLoansShr (by simp [Val.stripLoansShr])
    simp [hw, Val.containsLoan] at hf_st
  apply hrewSplits.containsLoanShr_fwd
  apply Classical.byContradiction; intro hno₁
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
  have hno_c : ¬ Ω_c.containsLoanShr ℓ' :=
    State.not_containsLoanShr_of_update_any ((State.update_idem hupd _).trans hupd_c) hno₁ rfl
  have hupd_cl : Ω_c.update h_loan (.loanShr ℓ₀ v) = some Ω_l :=
    (State.update_idem hupd_c _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hloan)
  cases hc_w : (Val.loanShr ℓ₀ v).containsLoanShr ℓ' with
  | false => exact State.not_containsLoanShr_of_update_any hupd_cl hno_c hc_w hc_l
  | true =>
    simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc_w
    rcases hc_w with rfl | hv_c
    · exact hno₁ (State.containsLoanShr_of_lookup_val (State.lookup_of_update hupd)
        (by simp [Val.containsLoanShr]))
    · rcases hstrip.allLoansShr_mem_or (Val.mem_allLoansShr_iff.mpr hv_c) with hm | hvs
      · exact hnot_vf (hstrip_mem ℓ' hm)
      · rcases hrename.allLoansShr_mem_or hvs with hm | hvk
        · exact hnot_vf hm
        · exact hno₁ (State.containsLoanShr_of_lookup_val (State.lookup_of_update hupd)
            (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hvk]))

private inductive CoarsenVal (Ω : State) : Val → Val → Prop where
  | refl (v : Val) : CoarsenVal Ω v v
  | sym {v : Val} {σ : SymId} {τ : Ty}
      (hplain : v.isPlainVal = Bool.true)
      (hfresh : Ω.FreshSym σ)
      (hsize : v.sizeof = τ.sizeof)
      (hty : v.ty = τ) :
      CoarsenVal Ω v (.sym σ τ)
  | left {v v_f : Val} (τ : Ty) (h : CoarsenVal Ω v v_f) :
      CoarsenVal Ω (.left v τ) (.left v_f τ)
  | right {v v_f : Val} (τ : Ty) (h : CoarsenVal Ω v v_f) :
      CoarsenVal Ω (.right v τ) (.right v_f τ)
  | loanShr {ℓ : Loan} {v v_f : Val} (h : CoarsenVal Ω v v_f) :
      CoarsenVal Ω (.loanShr ℓ v) (.loanShr ℓ v_f)
  | pair {a a_f b b_f : Val}
      (ha : CoarsenVal Ω a a_f) (hb : CoarsenVal Ω b b_f)
      (hdisj : ∀ σ : SymId, a_f.containsSym σ = Bool.false ∨ b_f.containsSym σ = Bool.false) :
      CoarsenVal Ω (.pair a b) (.pair a_f b_f)

private theorem CoarsenVal.allLoansShr_eq {Ω : State} {v_s v_f : Val}
    (hc : CoarsenVal Ω v_s v_f) : v_f.allLoansShr = v_s.allLoansShr := by
  induction hc with
  | refl _ => rfl
  | @sym v₀ _ _ hp _ _ _ =>
    rw [← Val.stripLoansShr_eq_of_isPlainVal hp, Val.stripLoansShr_allLoansShr]; rfl
  | left _ _ ih | right _ _ ih | loanShr _ ih => simp [Val.allLoansShr, ih]
  | pair _ _ _ iha ihb => simp [Val.allLoansShr, iha, ihb]

private theorem CoarsenVal.noMut_eq {Ω : State} {v_s v_f : Val}
    (hc : CoarsenVal Ω v_s v_f)
    (hno : v_s.containsLoanMut ℓ = Bool.false ∧ v_s.containsBorrowMut ℓ = Bool.false) :
    v_f.containsLoanMut ℓ = Bool.false ∧ v_f.containsBorrowMut ℓ = Bool.false := by
  induction hc with
  | refl _ => exact hno
  | sym _ _ _ _ => exact ⟨rfl, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr _ ih =>
    exact ih (by simpa [Val.containsLoanMut, Val.containsBorrowMut] using hno)
  | pair _ _ _ iha ihb =>
    simp only [Val.containsLoanMut, Val.containsBorrowMut, Bool.or_eq_false_iff] at hno ⊢
    exact ⟨⟨(iha ⟨hno.1.1, hno.2.1⟩).1, (ihb ⟨hno.1.2, hno.2.2⟩).1⟩,
      ⟨(iha ⟨hno.1.1, hno.2.1⟩).2, (ihb ⟨hno.1.2, hno.2.2⟩).2⟩⟩

private theorem CoarsenVal.containsLoan_false {Ω : State} {v_s v_f : Val}
    (hc : CoarsenVal Ω v_s v_f) {ℓ : Loan} (hno : v_s.containsLoan ℓ = Bool.false) :
    v_f.containsLoan ℓ = Bool.false := by
  induction hc with
  | refl _ => exact hno
  | sym _ _ _ _ => rfl
  | left _ _ ih | right _ _ ih => exact ih hno
  | loanShr _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno ⊢
    exact ⟨hno.1, ih hno.2⟩
  | pair _ _ _ iha ihb =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno ⊢
    exact ⟨iha hno.1, ihb hno.2⟩

private theorem CoarsenVal.execute_aux {Ω₀ Ω Ω' : State} {h : Hole} {v_s v_f : Val}
    (hc : CoarsenVal Ω₀ v_s v_f)
    (hfs : ∀ σ, v_f.containsSym σ = Bool.true → Ω₀.FreshSym σ → Ω.FreshSym σ)
    (hlook : Ω.lookup h = some v_s)
    (hupd : Ω.update h v_f = some Ω')
    (huniq : h.UniqueAbsIn Ω) :
    StateRelM 0 Ω Ω' := by
  induction hc generalizing Ω Ω' h with
  | refl v =>
    rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd
    injection hupd with hEq; subst hEq; exact .refl Ω
  | @sym v₀ σ τ hp hf hsize hty =>
    exact .toSymbolic hlook hp (hfs σ (by simp [Val.containsSym]) hf) hupd hsize hty huniq
  | left τ _ ih =>
    exact ih (h := h.step .left) (fun σ hσ hf => hfs σ (by simpa [Val.containsSym] using hσ) hf)
      (by simp [State.lookup, hlook]) (by simp [State.update, hlook, hupd]) huniq
  | right τ _ ih =>
    exact ih (h := h.step .right) (fun σ hσ hf => hfs σ (by simpa [Val.containsSym] using hσ) hf)
      (by simp [State.lookup, hlook]) (by simp [State.update, hlook, hupd]) huniq
  | loanShr _ ih =>
    exact ih (h := h.step .loanShr) (fun σ hσ hf => hfs σ (by simpa [Val.containsSym] using hσ) hf)
      (by simp [State.lookup, hlook]) (by simp [State.update, hlook, hupd]) huniq
  | @pair a a_f b b_f _ _ hdisj iha ihb =>
    obtain ⟨Ω_mid, hupd_mid, hlook_mid⟩ := State.update_lookup_self hlook (.pair a_f b)
    have hupd_fst : Ω.update (h.step .fst) a_f = some Ω_mid := by simp [State.update, hlook, hupd_mid]
    have hstep₁ : StateRelM 0 Ω Ω_mid :=
      iha (fun σ hσ hf => hfs σ (by simp [Val.containsSym, hσ]) hf)
        (by simp [State.lookup, hlook]) hupd_fst huniq
    have hupd_snd : Ω_mid.update (h.step .snd) b_f = some Ω' := by
      simp only [State.update, hlook_mid]
      exact (State.update_idem hupd_mid _).trans hupd
    refine hstep₁.trans₀ (ihb (fun σ hσ hf => ?_)
      (by simp [State.lookup, hlook_mid]) hupd_snd (huniq.of_update hupd_fst))
    exact State.FreshSym.of_update (hfs σ (by simp [Val.containsSym, hσ]) hf) hupd_fst
      ((hdisj σ).resolve_right (by simp [hσ]))

private theorem StripLoansVal.containsSym_eq {v v_s : Val} {ls : List Loan}
    (hs : StripLoansVal v v_s ls) (σ : SymId) : v_s.containsSym σ = v.containsSym σ := by
  induction hs <;> simp_all [Val.containsSym]

private theorem SharedReborrowVal.factor_strip_coarsen {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    ∃ v_s v_c ls_strip,
      StripLoansVal v v_s ls_strip ∧
      CoarsenVal Ω v_s v_c ∧
      SplitRenameVal v_k.allLoansShr splits v_c v_f ∧
      (∀ ℓ ∈ ls_strip, ℓ ∈ v_k.allLoansShr) := by
  induction h with
  | lit l => exact ⟨.lit l, .lit l, [], .refl _, .refl _, .refl _, by simp⟩
  | borrowShr ℓ => exact ⟨.borrowShr ℓ, .borrowShr ℓ, [], .refl _, .refl _, .refl _, by simp⟩
  | @sym v₀ _ _ hp hf hsize hty =>
    exact ⟨v₀, _, [], .refl v₀, .sym hp hf hsize hty, .refl _, by simp⟩
  | left τ _ ih =>
    obtain ⟨v_s, v_c, ls, hs, hc, hr, hmem⟩ := ih
    exact ⟨.left v_s τ, .left v_c τ, ls, .left τ hs, .left τ hc, .left τ hr, hmem⟩
  | right τ _ ih =>
    obtain ⟨v_s, v_c, ls, hs, hc, hr, hmem⟩ := ih
    exact ⟨.right v_s τ, .right v_c τ, ls, .right τ hs, .right τ hc, .right τ hr, hmem⟩
  | pair _ _ hdisj iha ihb =>
    obtain ⟨a_s, a_c, lsa, hsa, hca, hra, hma⟩ := iha
    obtain ⟨b_s, b_c, lsb, hsb, hcb, hrb, hmb⟩ := ihb
    have hdisj_c : ∀ σ : SymId, a_c.containsSym σ = Bool.false ∨ b_c.containsSym σ = Bool.false := by
      intro σ
      rw [← hra.containsSym_eq σ, ← hrb.containsSym_eq σ]
      exact hdisj σ
    refine ⟨.pair a_s b_s, .pair a_c b_c, lsa ++ lsb, .pair hsa hsb, .pair hca hcb hdisj_c,
      .pair (hra.mono ?_) (hrb.mono ?_), ?_⟩
    · intro ℓ hℓ; exact List.mem_append_left _ hℓ
    · intro ℓ hℓ; exact List.mem_append_right _ hℓ
    · intro ℓ hℓ
      rcases List.mem_append.mp hℓ with ha | hb
      · exact List.mem_append_left _ (hma ℓ ha)
      · exact List.mem_append_right _ (hmb ℓ hb)
  | loanShr_keep _ ih =>
    obtain ⟨v_s, v_c, ls, hs, hc, hr, hmem⟩ := ih
    refine ⟨v_s, v_c, _ :: ls, .loanShr_strip hs, hc, hr.mono (fun _ hm => .tail _ hm), ?_⟩
    intro ℓ hℓ
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · exact .head _
    · exact .tail _ (hmem ℓ hℓ')
  | loanShr_fresh _ ih =>
    obtain ⟨v_s, v_c, ls, hs, hc, hr, hmem⟩ := ih
    exact ⟨.loanShr _ v_s, .loanShr _ v_c, ls, .loanShr_keep hs, .loanShr hc, .loanShr_keep hr, hmem⟩
  | loanShr_split_keep _ ih =>
    obtain ⟨v_s, v_c, ls, hs, hc, hr, hmem⟩ := ih
    exact ⟨.loanShr _ v_s, .loanShr _ v_c, ls, .loanShr_keep hs, .loanShr hc,
      .loanShr_rename (.head _) (hr.mono (fun _ hm => .tail _ hm)),
      fun ℓ hℓ => .tail _ (hmem ℓ hℓ)⟩
  | loanShr_split_fresh _ ih =>
    obtain ⟨v_s, v_c, ls, hs, hc, hr, hmem⟩ := ih
    exact ⟨.loanShr _ v_s, .loanShr _ v_c, ls, .loanShr_keep hs, .loanShr hc,
      .loanShr_noop (.head _) (hr.mono (fun _ hm => .tail _ hm)),
      fun ℓ hℓ => .tail _ (hmem ℓ hℓ)⟩

private theorem RewriteBorrowShrRes.allUniqueAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hu : Ω₁.AllUniqueAbs) : Ω₂.AllUniqueAbs := by
  induction hrew with
  | refl => exact hu
  | stepShr _ _ hupd _ ih => exact ih.of_update hupd
  | stepRes _ _ hupd _ ih => exact ih.of_update hupd

private theorem RewriteBorrowShrRes.not_contains_inv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) :
    (∀ ℓ, ¬ Ω₂.containsLoanShr ℓ → ¬ Ω₁.containsLoanShr ℓ) ∧
    (∀ ℓ, ¬ Ω₂.containsLoanMut ℓ → ¬ Ω₁.containsLoanMut ℓ) ∧
    (∀ ℓ, ¬ Ω₂.containsBorrowMut ℓ → ¬ Ω₁.containsBorrowMut ℓ) ∧
    (∀ ℓ, ℓ ≠ ℓ₀ → ¬ Ω₂.containsBorrowShrRes ℓ → ¬ Ω₁.containsBorrowShrRes ℓ) := by
  induction hrew with
  | refl => exact ⟨fun _ => id, fun _ => id, fun _ => id, fun _ _ => id⟩
  | stepShr _ hlook hupd huniq ih =>
    have hinv := (State.update_idem hupd _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    exact ⟨fun ℓ h => ih.1 ℓ (State.not_containsLoanShr_of_update_any hinv h rfl),
      fun ℓ h => ih.2.1 ℓ (State.not_containsLoanMut_of_update_any hinv h rfl),
      fun ℓ h => ih.2.2.1 ℓ (State.not_containsBorrowMut_of_update_any hinv h rfl),
      fun ℓ hne h => ih.2.2.2 ℓ hne (State.not_containsBorrowShrRes_of_update_any hinv h
        (by simp [Val.containsBorrowShrRes, hne]))⟩
  | stepRes _ hlook hupd huniq ih =>
    have hinv := (State.update_idem hupd _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    exact ⟨fun ℓ h => ih.1 ℓ (State.not_containsLoanShr_of_update_any hinv h rfl),
      fun ℓ h => ih.2.1 ℓ (State.not_containsLoanMut_of_update_any hinv h rfl),
      fun ℓ h => ih.2.2.1 ℓ (State.not_containsBorrowMut_of_update_any hinv h rfl),
      fun ℓ hne h => ih.2.2.2 ℓ hne (State.not_containsBorrowShrRes_of_update_any hinv h
        (by simp [Val.containsBorrowShrRes, hne]))⟩

private theorem RewriteBorrowShrRes.containsLoanShr_fwd {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hc : Ω₁.containsLoanShr ℓ) :
    Ω₂.containsLoanShr ℓ :=
  Classical.byContradiction fun hno₂ => hrew.not_contains_inv.1 ℓ hno₂ hc

private theorem RewriteBorrowShrRes.substLoan_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hne : ℓ₁ ≠ ℓ₀) (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) :
    Ω₂.substLoan ℓ₁ ℓ₀ = Ω₁.substLoan ℓ₁ ℓ₀ := by
  induction hrew with
  | refl => rfl
  | @stepShr Ω_prev Ω_curr h _ hlook hupd huniq ih =>
    have hupd_subst := State.update_substLoan Ω_prev h (.borrowShr ℓ₁) ℓ₁ ℓ₀
    have hlook_subst : (Ω_prev.substLoan ℓ₁ ℓ₀).lookup h = some (.borrowShr ℓ₁) := by
      rw [State.lookup_substLoan, hlook]; simp [Val.substLoan]
    have hw_subst : (Val.borrowShr ℓ₁).substLoan ℓ₁ ℓ₀ = .borrowShr ℓ₁ := by
      simp [Val.substLoan, beq_false_of_ne hne]
    rw [hw_subst, hupd, Option.map_some,
        State.update_self_of_lookup_uniqueAbsIn ((Hole.uniqueAbsIn_substLoan ℓ₁ ℓ₀).mpr huniq) hlook_subst]
      at hupd_subst
    exact (Option.some.inj hupd_subst).symm.trans ih
  | @stepRes Ω_prev Ω_curr h _ hlook hupd huniq ih =>
    have hupd_subst := State.update_substLoan Ω_prev h (.borrowRes ℓ₁) ℓ₁ ℓ₀
    have hlook_subst : (Ω_prev.substLoan ℓ₁ ℓ₀).lookup h = some (.borrowRes ℓ₁) := by
      rw [State.lookup_substLoan, hlook]; simp [Val.substLoan]
    have hw_subst : (Val.borrowRes ℓ₁).substLoan ℓ₁ ℓ₀ = .borrowRes ℓ₁ := by
      simp [Val.substLoan, beq_false_of_ne hne]
    rw [hw_subst, hupd, Option.map_some,
        State.update_self_of_lookup_uniqueAbsIn ((Hole.uniqueAbsIn_substLoan ℓ₁ ℓ₀).mpr huniq) hlook_subst]
      at hupd_subst
    exact (Option.some.inj hupd_subst).symm.trans ih

private theorem SharedReborrowVal.fresh_noMut {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    v_f.containsLoanMut ℓ = Bool.false ∧ v_f.containsBorrowMut ℓ = Bool.false := by
  induction h <;> simp_all [Val.containsLoanMut, Val.containsBorrowMut]

/-- `IsEndAbsWithLoans` commutes across `StateRel.reborrowSharedLoan` when `a = absId`. -/
theorem endAbsWithLoans_comm_reborrowSharedLoan_eq {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val} {splits : List (Loan × Loan)}
    {absId a : AbsId} {regions : List RegionVar}
    (hΩ_l : Ω_l.WF)
    (hhasLoan : ∀ ℓ : Loan, (∃ h, Ω_l.lookup h = some (.borrowShr ℓ)) → Ω_l.containsLoanShr ℓ)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (_hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (_hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (_hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hEq : a = absId)
    (hstep : IsEndAbsWithLoans a
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) Ω'_r) :
    ∃ Ω'_l, IsEndLoanNotAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  rcases hstep.to_canEndAbsWithLoans with ⟨hA, _, hrel_vals, hnodup_new, hfresh_new⟩
  have hfreshAbs_3 : Ω₃.FreshAbsId absId :=
    hrewSplits.freshAbsId (hrew.freshAbsId (State.freshAbsId_of_update hfreshAbs hupd))
  rw [hEq, State.findAbs?_pushAbs_self hfreshAbs_3] at hA
  injection hA with hA_eq; subst hA_eq
  have hrem_eq :
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).removeAbs a =
        Ω₃ := by
    rw [hEq]; exact State.removeAbs_pushAbs_self hfreshAbs_3
  rw [hrem_eq] at hrel_vals hfresh_new
  simp only [List.flatMap_cons, List.flatMap_nil, Val.allLoansShr, List.nil_append,
    List.append_nil] at hnodup_new
  obtain ⟨hℓ₀_not_vk, _⟩ := List.nodup_cons.mp hnodup_new
  have hf₃_ℓ₀ : Ω₃.FreshLoan ℓ₀ := (hfresh_new ℓ₀ (by simp [Val.allLoansShr])).1
  have hlook_no₁ := hfreshLoan.containsLoan_false_of_lookup hlook
  simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hlook_no₁
  obtain ⟨hne₀₁, hv_no₁⟩ := hlook_no₁
  obtain ⟨v_s, v_c, ls_strip, hstrip, hcoarsen, hrename, hstrip_mem⟩ := hpart.factor_strip_coarsen
  have hperm_vs := hstrip.allLoansShr_perm
  have hnodup_ls_vs : (ls_strip ++ v_s.allLoansShr).Nodup := hperm_vs.nodup_iff.mpr hnodupInner
  obtain ⟨_, hnodup_vs, hdisj_ls_vs⟩ := List.nodup_append.mp hnodup_ls_vs
  have hnodup_vc : v_c.allLoansShr.Nodup := hcoarsen.allLoansShr_eq.symm ▸ hnodup_vs
  have hℓ₀_not_vc : ℓ₀ ∉ v_c.allLoansShr := by
    intro hmc
    rcases hrename.allLoansShr_mem_or hmc with hvk | hvf
    · exact hℓ₀_not_vk hvk
    · exact _hnoLoanShr (State.containsLoanShr_of_lookup_val (State.lookup_of_update hupd)
        (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hvf]))
  have hp1_ne_0 : ∀ p ∈ splits, p.1 ≠ ℓ₀ := fun p hp hEq =>
    hℓ₀_not_vc (hEq ▸ hrename.fst_sublist_allLoansShr.subset (List.mem_map_of_mem hp))
  have hf₂_ℓ₀ : Ω₂.FreshLoan ℓ₀ := hrewSplits.freshLoan_bwd hp1_ne_0 hf₃_ℓ₀
  obtain ⟨Ω_s, hupd_s, hlook_s⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v_s)
  obtain ⟨Ω_c, hupd_c, hlook_c⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v_c)
  have hbor_strip : ∀ ℓ' ∈ ls_strip, ℓ' ≠ ℓ₀ ∧ ¬ Ω_l.containsBorrowShrRes ℓ' := by
    intro ℓ' hℓ'
    have hvk' := hstrip_mem ℓ' hℓ'
    have hne₀ : ℓ' ≠ ℓ₀ := fun e => hℓ₀_not_vk (e ▸ hvk')
    have hp1_ne : ∀ p ∈ splits, p.1 ≠ ℓ' := fun p hp hEq =>
      hdisj_ls_vs ℓ' hℓ' p.1 (hcoarsen.allLoansShr_eq ▸ hrename.fst_sublist_allLoansShr.subset (List.mem_map_of_mem hp)) hEq.symm
    have hnb₂ : ¬ Ω₂.containsBorrowShrRes ℓ' :=
      (hrewSplits.freshLoan_bwd hp1_ne (hfresh_new ℓ' (by simp [Val.allLoansShr, hvk'])).1).not_containsBorrowShrRes
    have hnb₁ : ¬ Ω₁.containsBorrowShrRes ℓ' := hrew.not_contains_inv.2.2.2 ℓ' hne₀ hnb₂
    have hupd_inv : Ω₁.update h_loan (.loanShr ℓ₀ v) = some Ω_l :=
      (State.update_idem hupd _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    have hvf_b : v_fresh.containsBorrowShrRes ℓ' = Bool.false := by
      simpa [Val.containsBorrowShrRes] using
        Val.containsBorrowShrRes_false_of_lookup_not (State.lookup_of_update hupd) hnb₁
    exact ⟨hne₀, State.not_containsBorrowShrRes_of_update_any hupd_inv hnb₁
      (by simp [Val.containsBorrowShrRes, ← (hpart.noMut_and_borEq ℓ').2.2.2, hvf_b])⟩
  obtain ⟨Ω'_l, hseq_l, hrel_s⟩ := StripLoansVal.execute_at_loanShr hstrip hlook hupd_s huniq
    hnodupInner (fun ℓ => ⟨(hpart.noMut_and_borEq ℓ).1, (hpart.noMut_and_borEq ℓ).2.1⟩) huniqInner hbor_strip
  have hrel_c : StateRelM 0 Ω_s Ω_c :=
    hcoarsen.execute_aux (h := h_loan.step .loanShr)
      (fun σ _ hf => State.FreshSym.of_update hf hupd_s
        (by simpa [Val.containsSym, hstrip.containsSym_eq σ] using hf.containsSym_false_of_lookup hlook))
      (by simp [State.lookup, hlook_s])
      (by simp only [State.update, hlook_s]; exact (State.update_idem hupd_s _).trans hupd_c)
      (huniq.of_update hupd_s)
  have hvc_no₁ : v_c.containsLoan ℓ₁ = Bool.false :=
    hcoarsen.containsLoan_false (hstrip.containsLoan_false hv_no₁)
  have hf_c_1 : Ω_c.FreshLoan ℓ₁ :=
    State.FreshLoan.of_update hfreshLoan hupd_c (by simp [Val.containsLoan, hne₀₁, hvc_no₁])
  have hvc_noMut : ∀ ℓ, v_c.containsLoanMut ℓ = Bool.false ∧ v_c.containsBorrowMut ℓ = Bool.false :=
    fun ℓ => hcoarsen.noMut_eq ⟨(hstrip.noMut_eq ℓ).1.trans (hpart.noMut_and_borEq ℓ).1,
      (hstrip.noMut_eq ℓ).2.trans (hpart.noMut_and_borEq ℓ).2.1⟩
  have hupd_1c : Ω₁.update h_loan (.loanShr ℓ₀ v_c) = some Ω_c :=
    (State.update_idem hupd _).trans hupd_c
  have hvalid_c_0 : Ω_c.ValidSubstLoan ℓ₀ :=
    Or.inr ⟨State.containsLoanShr_of_lookup_val hlook_c (by simp [Val.containsLoanShr]),
      State.not_containsLoanMut_of_update_any hupd_1c
        (hrew.not_contains_inv.2.1 ℓ₀ (fun hc => hf₂_ℓ₀ (State.containsLoan_of_containsLoanMut hc)))
        (by simpa [Val.containsLoanMut] using (hvc_noMut ℓ₀).1),
      State.not_containsBorrowMut_of_update_any hupd_1c
        (hrew.not_contains_inv.2.2.1 ℓ₀ (fun hc => hf₂_ℓ₀ (State.containsLoan_of_containsBorrowMut hc)))
        (by simpa [Val.containsBorrowMut] using (hvc_noMut ℓ₀).2)⟩
  have hrel_subst0 : StateRelM 0 Ω_c (Ω_c.substLoan ℓ₁ ℓ₀) :=
    StateRelM.substLoan hf_c_1 hvalid_c_0
  have hupd_c1 : Ω_c.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁ :=
    (State.update_idem hupd_c _).trans hupd
  have hsub_12 : Ω₁.substLoan ℓ₁ ℓ₀ = Ω₂ :=
    (RewriteBorrowShrRes.substLoan_eq hne₀₁ hrew).symm.trans
      (State.substLoan_eq_self_of_freshLoan hf₂_ℓ₀)
  have hupd_c_sub : (Ω_c.substLoan ℓ₁ ℓ₀).update h_loan (.loanShr ℓ₁ (v_fresh.substLoan ℓ₁ ℓ₀)) = some Ω₂ := by
    have hu := State.update_substLoan Ω_c h_loan (.loanShr ℓ₁ v_fresh) ℓ₁ ℓ₀
    simp only [Val.substLoan, beq_false_of_ne hne₀₁, Bool.false_eq_true, ↓reduceIte,
      hupd_c1, Option.map_some, hsub_12] at hu
    exact hu
  have hlook_c_sub : (Ω_c.substLoan ℓ₁ ℓ₀).lookup h_loan = some (.loanShr ℓ₁ (v_c.substLoan ℓ₁ ℓ₀)) := by
    rw [State.lookup_substLoan, hlook_c]; simp [Val.substLoan]
  have hℓ₀_not_snd : ℓ₀ ∉ splits.map Prod.snd := by
    rw [List.mem_map]; rintro ⟨p, hp, hp_eq⟩
    have hno := (hfreshSplits p hp).containsLoan_false_of_lookup hlook
    simp [← hp_eq, Val.containsLoan] at hno
  have hℓ₁_not_vc : ℓ₁ ∉ v_c.allLoansShr := fun hm => by
    have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hm)
    rw [hvc_no₁] at hc; cases hc
  have hrel_3 : StateRelM 0 (Ω_c.substLoan ℓ₁ ℓ₀) Ω₃ :=
    (hrename.substLoan_of_not_mem hℓ₀_not_vc hℓ₀_not_snd).execute hrewSplits
      hlook_c_sub hupd_c_sub ((Hole.uniqueAbsIn_substLoan ℓ₁ ℓ₀).mpr (huniq.of_update hupd_c))
      (Val.nodup_allLoansShr_substLoan hnodup_vc hℓ₁_not_vc) hnodupSplits
      (Val.noMut_substLoan hvc_noMut ℓ₁ ℓ₀)
      (fun ℓ' hℓ' => by
        obtain ⟨hf₃, hst₃⟩ := hfresh_new ℓ' (by simp [Val.allLoansShr, hℓ'])
        have hc := hst₃ (.borrowShr ℓ₁) (by simp [Val.stripLoansShr])
        simp only [Val.containsLoan, beq_eq_false_iff_ne] at hc
        exact ⟨hf₃, hc⟩)
      (fun p hp => by
        have hf_l := hfreshSplits p hp
        have hno_l := hf_l.containsLoan_false_of_lookup hlook
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno_l
        have hf_c : Ω_c.FreshLoan p.2 :=
          State.FreshLoan.of_update hf_l hupd_c
            (by simp [Val.containsLoan, hno_l.1, hcoarsen.containsLoan_false (hstrip.containsLoan_false hno_l.2)])
        exact hf_c.substLoan (_hneSplits p hp))
  have hu_abs₃ : Ω₃.AllUniqueAbs :=
    hrewSplits.allUniqueAbs (hrew.allUniqueAbs (hΩ_l.allUniqueAbs.of_update hupd))
  obtain ⟨h_first, u_first, hlook_first⟩ := State.exists_lookup_loanShr_of_containsLoanShr (ℓ := ℓ₁) hu_abs₃
    (hrewSplits.containsLoanShr_fwd (hrew.containsLoanShr_fwd
      (State.containsLoanShr_of_lookup_val (ℓ := ℓ₁) (State.lookup_of_update hupd)
        (by simp [Val.containsLoanShr]))))
  refine ⟨Ω'_l, hseq_l, hrel_s.trans₀ (hrel_c.trans₀ (hrel_subst0.trans₀ (hrel_3.trans₀
    (release_two_borrows_rel hu_abs₃ hlook_first (fun ℓ u => (hpart.stripLoansShr_shape.1 ℓ u).1)
      (fun ℓ' hw => ?_) (by simpa [Val.stripLoansShr] using hrel_vals)))))⟩
  obtain ⟨vh, hlook_vh⟩ := hpart.stripLoansShr_shape.2 ℓ' (Or.inl hw)
  have hlook_step : Ω_l.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hlook]
  have hc_l : Ω_l.containsLoanShr ℓ' :=
    hhasLoan ℓ' ⟨(h_loan.step .loanShr).append vh, by rw [State.lookup_append hlook_step]; exact hlook_vh⟩
  have hne'_0 : ℓ' ≠ ℓ₀ := by
    have hf := (hfresh_new ℓ₀ (by simp [Val.allLoansShr])).2 v_keep.stripLoansShr (by simp [Val.stripLoansShr])
    simp [hw, Val.containsLoan] at hf; exact Ne.symm hf
  have hnot_vk : ℓ' ∉ v_keep.allLoansShr := fun hm => by
    have hf := (hfresh_new ℓ' (by simp [Val.allLoansShr, hm])).2 v_keep.stripLoansShr (by simp [Val.stripLoansShr])
    simp [hw, Val.containsLoan] at hf
  apply hrewSplits.containsLoanShr_fwd
  apply hrew.containsLoanShr_fwd
  apply Classical.byContradiction; intro hno₁
  obtain ⟨Ω_u, hupd_u, _⟩ := State.update_lookup_self hlook (.lit .unit)
  have hno_u : ¬ Ω_u.containsLoanShr ℓ' :=
    State.not_containsLoanShr_of_update_any ((State.update_idem hupd _).trans hupd_u) hno₁ rfl
  have hupd_ul : Ω_u.update h_loan (.loanShr ℓ₀ v) = some Ω_l :=
    (State.update_idem hupd_u _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
  cases hc_w : (Val.loanShr ℓ₀ v).containsLoanShr ℓ' with
  | false => exact State.not_containsLoanShr_of_update_any hupd_ul hno_u hc_w hc_l
  | true =>
    simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc_w
    rcases hc_w with hEq₀ | hv_c
    · exact hne'_0 hEq₀
    · rcases hstrip.allLoansShr_mem_or (Val.mem_allLoansShr_iff.mpr hv_c) with hm | hvs
      · exact hnot_vk (hstrip_mem ℓ' hm)
      · rw [← hcoarsen.allLoansShr_eq] at hvs
        rcases hrename.allLoansShr_mem_or hvs with hm | hvf
        · exact hnot_vk hm
        · exact hno₁ (State.containsLoanShr_of_lookup_val (State.lookup_of_update hupd)
            (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hvf]))

end LeanDev.LLBCSharp

