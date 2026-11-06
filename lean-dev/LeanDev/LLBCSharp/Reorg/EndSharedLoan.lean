import LeanDev.LLBCSharp.Reorg.Pullback
import LeanDev.LLBCSharp.Reorg.EndShrResBorrow

namespace LeanDev.LLBCSharp

private theorem Val.loanShr_of_update_ne_loanShr {w_l u w v_r : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : w_l.lookup vh = some u)
    (hupd : w_l.update vh w = some (.loanShr ℓ v_r))
    (hne : w ≠ .loanShr ℓ v_r) :
    ∃ v_l vh', w_l = .loanShr ℓ v_l ∧ vh = Hole.ValHole.prepend .loanShr vh' ∧
      v_l.lookup vh' = some u ∧ v_l.update vh' w = some v_r := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp only [Val.update, Option.some.injEq] at hupd
    exact False.elim (hne hupd)
  · cases w_l <;> rw [Val.update_prepend] at hupd <;> cases δ <;> simp at hupd
    rename_i ℓ' v_l
    rcases hupd with ⟨hv_upd, rfl⟩
    rw [Val.lookup_prepend] at hlook
    exact ⟨v_l, vh', rfl, rfl, by simpa [Val.lookup] using hlook, hv_upd⟩

def IsEndSharedLoanNotAbsOn (ℓ : Loan) (Ω Ω' : State) : Prop :=
  ∃ h v,
    h.insideAbs = Bool.false ∧
    Ω.lookup h = some (.loanShr ℓ v) ∧
    ¬ Ω.containsBorrowShrRes ℓ ∧
    Ω.update h v = some Ω'

def IsExpandPairStep (Ω Ω' : State) : Prop :=
  ∃ h σ σ₀ σ₁ τ₀ τ₁,
    Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)) ∧
    Ω.FreshSym σ₀ ∧
    Ω.FreshSym σ₁ ∧
    σ₀ ≠ σ₁ ∧
    Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω' ∧
    h.UniqueAbsIn Ω


def IsEndMutBorrowStep (ℓ : Loan) (Ω Ω' : State) : Prop :=
  ∃ h_loan h_borrow τ v Ω₁,
    Ω.lookup h_loan = some (.loanMut ℓ τ) ∧
    Ω.lookup h_borrow = some (.borrowMut ℓ v) ∧
    h_borrow.insideBorrowedValue = Bool.false ∧
    h_borrow.insideAbs = Bool.false ∧
    v.canEndMutBor = Bool.true ∧
    Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁ ∧
    Ω₁.update h_loan v = some Ω' ∧
    v.sizeof = τ.sizeof ∧
    (h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true) ∧
    h_loan.UniqueAbsIn Ω

private theorem Val.canTakeImmBor_of_update_priv {v w v' : Val} {vh : ValHole}
    (hv : v.canTakeImmBor = Bool.true) (hw : w.canTakeImmBor = Bool.true)
    (hupd : v.update vh w = some v') : v'.canTakeImmBor = Bool.true := by
  induction v generalizing vh v' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw
    · rw [Val.update_prepend] at hupd; cases δ <;> simp at hupd
  | left v₀ τ ih | right v₀ τ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw
    · simp only [Val.canTakeImmBor] at hv; rw [Val.update_prepend] at hupd
      cases δ <;> simp at hupd
      rcases hupd with ⟨v'₀, hu, rfl⟩; simp [Val.canTakeImmBor, ih hv hu]
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw
    · simp only [Val.canTakeImmBor, Bool.and_eq_true] at hv; rw [Val.update_prepend] at hupd
      cases δ <;> simp at hupd
      · rcases hupd with ⟨v'₀, hu, rfl⟩; simp [Val.canTakeImmBor, ih₀ hv.1 hu, hv.2]
      · rcases hupd with ⟨v'₁, hu, rfl⟩; simp [Val.canTakeImmBor, hv.1, ih₁ hv.2 hu]

private theorem Val.ty_eq_of_update_eq_ty {v u w v' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v') (hty : w.ty = u.ty) :
    v'.ty = v.ty := by
  induction v generalizing vh v' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      subst hlook hupd; exact hty
    · rw [Val.update_prepend] at hupd; cases δ <;> simp at hupd
  | left v₀ τ ih | right v₀ τ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      subst hlook hupd; exact hty
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ <;> simp at hupd <;> rcases hupd with ⟨v'₀, hu, rfl⟩ <;>
        simp [Val.lookup] at hlook <;> simp [Val.ty, ih hlook hu]
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      subst hlook hupd; exact hty
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ <;> simp at hupd
      · rcases hupd with ⟨v'₀, hu, rfl⟩; simp [Val.lookup] at hlook; simp [Val.ty, ih₀ hlook hu]
      · rcases hupd with ⟨v'₁, hu, rfl⟩; simp [Val.lookup] at hlook; simp [Val.ty, ih₁ hlook hu]

theorem not_containsBorrowShrRes_of_updateAbsVals
  {Ω_l : State} {A : RegionAbs} {vals' : List Val} {ℓ : Loan}
  (hA : Ω_l.findAbs? A.absId = some A)
  (huniq : Ω_l.UniqueAbsAt A.absId)
  (hnoBor_r : ¬ (Ω_l.updateAbsVals A.absId vals').containsBorrowShrRes ℓ)
  (hsub : ∀ z ∈ A.vals, z.containsBorrowShrRes ℓ = Bool.true → ∃ w ∈ vals', w.containsBorrowShrRes ℓ = Bool.true) :
  ¬ Ω_l.containsBorrowShrRes ℓ := by
  have ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hA
  rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
  · exact hnoBor_r (Or.inl ⟨id, z, hg, hc⟩)
  · by_cases hBeq : B.absId = A.absId
    · have hBA : B = A := RegionAbs.eq_of_countP_le_one huniq hA_mem hB hA_id hBeq
      subst hBA
      simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc
      obtain ⟨z, hz, hzc⟩ := hc
      obtain ⟨z', hz', hz'c⟩ := hsub z hz hzc
      refine hnoBor_r (Or.inr ⟨{ B with vals := vals' }, ?_, List.any_eq_true.mpr ⟨z', hz', hz'c⟩⟩)
      simp only [State.updateAbsVals, List.mem_map]
      exact ⟨B, hB, by simp⟩
    · refine hnoBor_r (Or.inr ⟨B, ?_, hc⟩)
      simp only [State.updateAbsVals, List.mem_map]
      exact ⟨B, hB, by simp [hBeq]⟩

theorem endSharedLoan_not_insideAbs_comm_toAbs
  {Ω_l Ω'_r : State} {u : Unnamed} {v_u : Val} {As : List RegionAbs}
  (hlook_u : Ω_l (.unnamed u) = some v_u)
  (htoAbs : ToAbs v_u As)
  (hnodup : (As.map RegionAbs.absId).Nodup)
  (hfreshAbs : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
  (hstep : IsZeroOrOneEndSharedLoanNotAbs ((Ω_l.erase (.unnamed u)).pushAbsList As) Ω'_r) :
  ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let Ω_e := Ω_l.erase (.unnamed u)
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook, hnoBor, hupd⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.toAbs hlook_u htoAbs hnodup hfreshAbs⟩
  · have hlook_e : Ω_e.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotAbs, hlook]
    have hne_s : h_s.root ≠ .id (.unnamed u) := by
      intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_s
      rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup, Ω_e])] at hlook_e
      cases hlook_e
    have hlook_l : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rwa [State.lookup_erase_ne_root Ω_l hne_s] at hlook_e
    obtain ⟨hupd_e, habs_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotAbs hupd
    rw [State.update_erase_ne_root Ω_l v_s hne_s, Option.map_eq_some_iff] at hupd_e
    obtain ⟨Ω'_l, hupd_l, h'_eq⟩ := hupd_e
    have hvu_no : v_u.containsBorrowShrRes ℓ_s = Bool.false := by
      cases hc : v_u.containsBorrowShrRes ℓ_s with
      | false => rfl
      | true =>
        have ⟨A, hA, hAc⟩ := (ToAbs.containsBorrowShrRes_iff htoAbs ℓ_s).mpr hc
        exact False.elim (hnoBor (Or.inr ⟨A, by simp [State.pushAbsList, hA], hAc⟩))
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
      rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases hid : id = .unnamed u
        · subst hid
          rw [hg] at hlook_u; injection hlook_u with e; subst e
          rw [hvu_no] at hc; cases hc
        · have hg' : Ω_e.get? id = some z := by
            change (Ω_l.erase (.unnamed u)) id = some z
            rw [State.erase_apply]
            simp [hid, hg]
          exact hnoBor (Or.inl ⟨id, z, hg', hc⟩)
      · exact hnoBor (Or.inr ⟨B, by simp [State.pushAbsList, hB], hc⟩)
    have hlook'_u : Ω'_l (.unnamed u) = some v_u := by
      rw [State.update_apply_ne_root hupd_l hne_s, hlook_u]
    have habs'_l : Ω'_l.abs = Ω_l.abs := (State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_l) rfl hnotAbs hupd_l).2
    have hfreshAbs' : ∀ A ∈ As, Ω'_l.FreshAbsId A.absId := fun A hA ⟨B, hB, hid⟩ =>
      hfreshAbs A hA ⟨B, habs'_l ▸ hB, hid⟩
    have hΩ'_r_eq : Ω'_r = (Ω'_l.erase (.unnamed u)).pushAbsList As := by
      apply State.ext
      · intro id
        exact (congrArg (fun s : State => s id) h'_eq).symm
      · simp only [State.pushAbsList, State.erase_abs, habs'_l]; exact habs_u
    rw [hΩ'_r_eq]
    exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩, StateRel.toAbs hlook'_u htoAbs hnodup hfreshAbs'⟩

theorem endSharedLoan_not_insideAbs_comm_moveValue
  {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r Ω'_r : State}
  (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r)
  (hstep : IsZeroOrOneEndSharedLoanNotAbs Ω_r Ω'_r) :
  ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook, hnoBor, hupd⟩
  · exact ⟨Ω_l, Or.inl rfl, hm.toStateRel⟩
  · have hbot : ∀ vh, (Val.loanShr ℓ_s v_s).lookup vh = some (.bot τ_mv) →
        ∃ δ vh', vh = Hole.ValHole.prepend δ vh' ∧ δ.isBorrowed = Bool.true := by
      intro vh hl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · nomatch hl
      · rw [Val.lookup_prepend] at hl
        cases δ <;> simp [Val.lookup] at hl
        exact ⟨.loanShr, vh', rfl, rfl⟩
    obtain ⟨Ω'_l, hlook_l, hupd_l, hm'⟩ := hm.step_pullback hlook hupd hbot rfl (Or.inr rfl) (.refl _)
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := hm.not_containsBorrowShrRes hnoBor
    have hnotAbs_l : (h_s.replaceIdRoot (.unnamed u) h_mv).insideAbs = Bool.false := by
      obtain ⟨_, h_notAbs, _⟩ := hm
      rw [Hole.insideAbs_replaceIdRoot h_notAbs, hnotAbs]
    exact ⟨Ω'_l, Or.inr ⟨h_s.replaceIdRoot (.unnamed u) h_mv, ℓ_s, v_s, hnotAbs_l, hlook_l, hnoBor_l, hupd_l⟩, hm'.toStateRel⟩

theorem endSharedLoan_not_insideAbs_comm_freshMutLoan
  {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r Ω'_r : State}
  (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r)
  (hstep : IsZeroOrOneEndSharedLoanNotAbs Ω_r Ω'_r) :
  ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook, hnoBor, hupd⟩
  · exact ⟨Ω_l, Or.inl rfl, hm.toStateRel⟩
  · have hne_u : h_s ≠ .id (.unnamed u) := by
      intro hEq; subst hEq; obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hm
      simp [State.lookup] at hlook
    have hlm_guard : ∀ vh, (Val.loanShr ℓ_s v_s).lookup vh = some (.loanMut ℓ_m τ_m) →
        vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh' := by
      intro vh hl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · nomatch hl
      · rw [Val.lookup_prepend] at hl
        cases δ <;> simp [Val.lookup] at hl
        exact And.intro (by cases vh' <;> intro contra <;> injection contra) ⟨vh', rfl⟩
    have hno_lm : v_s.containsLoan ℓ_m = Bool.false := by
      obtain ⟨hnotSV, _, hfreshL, v_m, Ω₁, hlook_m, hupd_m, _, _, _, hEq⟩ := hm
      by_cases hroot : h_s.root = .id (.unnamed u)
      · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_s
        rw [hroot, Hole.ofRoot] at h_eq
        have hl := hlook
        have hset : (Ω₁.set (.unnamed u) (Val.borrowMut ℓ_m v_m)).lookup (.id (.unnamed u)) = some (Val.borrowMut ℓ_m v_m) :=
          State.set_self Ω₁ (.unnamed u) (Val.borrowMut ℓ_m v_m)
        rw [h_eq, hEq, State.lookup_append hset] at hl
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · exact False.elim (hne_u h_eq)
        · rw [Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hc := hfreshL.containsLoan_false_of_lookup (h := h_m.append vh') (by rw [State.lookup_append hlook_m vh']; exact hl)
          simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
      · have hdisj : h_s.Disjoint (.id (.unnamed u)) := Hole.disjoint_of_ne_root hroot
        have hl := hlook
        rw [hEq, State.lookup_set_ne_root Ω₁ (Val.borrowMut ℓ_m v_m) hroot] at hl
        rcases Hole.trichotomy_of_lookup_isAtomic (State.lookup_of_update hupd_m) (Val.isAtomic_loanMut ℓ_m) hl with ⟨vh, heq⟩ | hd
        · exfalso
          have hlook_m' := State.lookup_of_update hupd_m
          have hl' : Ω₁.lookup (h_s.append vh) = (Val.loanShr ℓ_s v_s).lookup vh := State.lookup_append hl vh
          rw [← heq] at hl'
          rw [hlook_m'] at hl'
          have hl'' : (Val.loanShr ℓ_s v_s).lookup vh = some (.loanMut ℓ_m τ_m) := hl'.symm
          obtain ⟨_, ⟨vh', rfl⟩⟩ := hlm_guard vh hl''
          rw [heq, Hole.append_prepend, Hole.insideSharedValue_step_loanShr_append] at hnotSV
          cases hnotSV
        · have hlook_l : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
            rw [State.lookup_of_update_disjoint hd hupd_m] at hl
            exact hl
          have hc := hfreshL.containsLoan_false_of_lookup hlook_l
          simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
    obtain ⟨Ω'_l, hlook_l, hupd_l, hm'⟩ := hm.step_pullback hlook hupd hne_u hlm_guard rfl hno_lm (.refl _)
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := hm.not_containsBorrowShrRes hnoBor
    have hnotAbs_l : (h_s.unwrapIdBorrowMut (.unnamed u) h_m).insideAbs = Bool.false := by
      obtain ⟨_, h_notAbs, _⟩ := hm
      rw [Hole.insideAbs_unwrapIdBorrowMut h_notAbs, hnotAbs]
    exact ⟨Ω'_l, Or.inr ⟨h_s.unwrapIdBorrowMut (.unnamed u) h_m, ℓ_s, v_s, hnotAbs_l, hlook_l, hnoBor_l, hupd_l⟩, hm'.toStateRel⟩
theorem endSharedLoan_not_insideAbs_comm_freshSharedLoan
  {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val} {ℓ : Loan}
  (hlook : Ω_l.lookup h = some v)
  (hfreshLoan : Ω_l.FreshLoan ℓ)
  (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
  (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
  (huniq : h.UniqueAbsIn Ω_l)
  (hnotStepShr : ∀ h', h ≠ .step h' .loanShr)
  (hcan : v.canTakeImmBor = Bool.true)
  (hstep : IsZeroOrOneEndSharedLoanNotAbs Ω_r Ω'_r) :
  ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs_s, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan⟩
  · by_cases heq : h_s = h
    · cases heq
      have hlook_s' := State.lookup_of_update hupd
      rw [hlook_s'] at hlook_s
      injection hlook_s with heq'
      injection heq' with _ hvs_eq
      subst hvs_eq
      have hupd'_s : Ω_r.update h v = some Ω_l := by
        rw [State.update_idem hupd]
        exact State.update_self_of_lookup_uniqueAbsIn huniq hlook
      rw [hupd'_s] at hupd_s; injection hupd_s with heq_O; subst heq_O
      exact ⟨Ω_l, Or.inl rfl, StateRel.refl Ω_l⟩
    · by_cases hp : h_s.IsPrefixOf h
      · obtain ⟨vh, h_eq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at h_eq; exact False.elim (heq h_eq.symm)
        · have hl := State.lookup_of_update hupd
          rw [h_eq, State.lookup_append hlook_s, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          obtain ⟨v'_s, hv_upd, hv_look⟩ := Val.update_lookup_self v_s vh' hl v
          have hw_upd : (Val.loanShr ℓ_s v_s).update (Hole.ValHole.prepend .loanShr vh') v = some (.loanShr ℓ_s v'_s) := by
            rw [Val.update_prepend]
            simp [hv_upd]
          have hupd'_l_eq : Ω_r.update h v = Ω_r.update h_s (.loanShr ℓ_s v'_s) := by
            rw [h_eq]
            exact State.update_append hlook_s _ hw_upd
          have hupd'_l : Ω_r.update h v = some Ω_l := by
            rw [State.update_idem hupd]
            exact State.update_self_of_lookup_uniqueAbsIn huniq hlook
          have hupd_l_hs : Ω_r.update h_s (.loanShr ℓ_s v'_s) = some Ω_l := by
            rw [← hupd'_l_eq]; exact hupd'_l
          have hlook_l_hs : Ω_l.lookup h_s = some (.loanShr ℓ_s v'_s) :=
            State.lookup_of_update hupd_l_hs
          obtain ⟨Ω'_l, hupd_l, hlook_l_s⟩ := State.update_lookup_self hlook_l_hs v'_s
          have hupd_l_full : Ω'_l.update (h_s.append vh') (.loanShr ℓ v) = some Ω'_r := by
            have h_eq2 : Ω'_l.update (h_s.append vh') (.loanShr ℓ v) = Ω'_l.update h_s v_s := by
              have hv_upd2 : v'_s.update vh' (.loanShr ℓ v) = some v_s := by
                rw [Val.update_idem hv_upd, Val.update_self_of_lookup hl]
              exact State.update_append hlook_l_s vh' hv_upd2
            rw [h_eq2]
            have h_eq3 : Ω'_l.update h_s v_s = Ω_l.update h_s v_s := State.update_idem hupd_l v_s
            rw [h_eq3]
            have h_eq4 : Ω_l.update h_s v_s = Ω_r.update h_s v_s := State.update_idem hupd_l_hs v_s
            rw [h_eq4]
            exact hupd_s
          have hnotAbs_l : (h_s.append vh').insideAbs = Bool.false := by
            have hc : (h_s.append vh').insideAbs = h_s.insideAbs := by
              clear hupd_l hlook_l_hs hl hlook_s hupd_s hlook h_eq hv_upd hv_look hw_upd hupd_l_full
              induction vh' with
              | here => rfl
              | step vh'' δ ih => exact ih
            rw [hc]
            exact hnotAbs_s
          have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
            have hc : (Val.loanShr ℓ v).containsBorrowShrRes ℓ_s = Bool.false :=
              Val.containsBorrowShrRes_false_of_lookup_not (State.lookup_of_update hupd) hnoBor_s
            exact State.not_containsBorrowShrRes_of_update_any hupd'_l hnoBor_s (by simp [Val.containsBorrowShrRes] at hc; exact hc)
          have hlook_l_s' : Ω'_l.lookup (h_s.append vh') = some v := by
            rw [State.lookup_append hlook_l_s vh']
            exact hv_look
          have hfreshLoan' : Ω'_l.FreshLoan ℓ := by
            have hvs_no : v'_s.containsLoan ℓ = Bool.false := by
              have hc := hfreshLoan.containsLoan_false_of_lookup (h := h_s) hlook_l_hs
              simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
            exact State.FreshLoan.of_update hfreshLoan hupd_l hvs_no
          have huniq' : (h_s.append vh').UniqueAbsIn Ω'_l := by
            rw [Hole.UniqueAbsIn, Hole.absId?_eq_none_of_insideAbs_false hnotAbs_l]
            exact trivial
          have hnotStepShr' : ∀ h', h_s.append vh' ≠ .step h' .loanShr := by
            intro h' hstep_eq
            cases vh' with
            | here =>
              exact hnotStepShr h_s (by rw [h_eq, Hole.append_prepend, Hole.append_here])
            | step vh'' δ' =>
              simp only [Hole.append_step, Hole.step.injEq] at hstep_eq
              exact hnotStepShr ((h_s.step .loanShr).append vh'')
                (by rw [h_eq, Hole.append_prepend, Hole.append_step, hstep_eq.2])
          exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_s, v'_s, hnotAbs_s, hlook_l_hs, hnoBor_l, hupd_l⟩,
            StateRel.freshSharedLoan hlook_l_s' hfreshLoan' hupd_l_full hnotLoanShr huniq' hnotStepShr' hcan⟩
      · by_cases hp' : h.IsPrefixOf h_s
        · obtain ⟨vh, h_eq⟩ := Hole.isPrefixOf_iff_append.mp hp'
          rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
          · simp [Hole.append] at h_eq; exact False.elim (heq h_eq)
          · have hl_s := hlook_s
            rw [h_eq, State.lookup_append (State.lookup_of_update hupd), Val.lookup_prepend] at hl_s
            cases δ <;> simp [Val.lookup] at hl_s
            obtain ⟨v'_s, hv_upd, hv_look⟩ := Val.update_lookup_self v vh' hl_s v_s
            have hupd_l_eq : Ω_l.update (h.append vh') v_s = Ω_l.update h v'_s :=
              State.update_append hlook vh' hv_upd
            have hupd_r_eq : Ω_r.update h_s v_s = Ω_r.update h (.loanShr ℓ v'_s) := by
              rw [h_eq]
              have hv_upd_r : (Val.loanShr ℓ v).update (Hole.ValHole.prepend .loanShr vh') v_s = some (.loanShr ℓ v'_s) := by
                rw [Val.update_prepend]
                simp [hv_upd]
              exact State.update_append (State.lookup_of_update hupd) _ hv_upd_r
            obtain ⟨Ω'_l, hupd_l, hlook_l'⟩ := State.update_lookup_self hlook v'_s
            have hupd_l_full : Ω_l.update (h.append vh') v_s = some Ω'_l := by
              rw [hupd_l_eq, hupd_l]
            have hnotAbs_l : (h.append vh').insideAbs = Bool.false := by
              have hc : ∀ vh, (h.append vh).insideAbs = h.insideAbs := by
                intro vh
                clear hupd_l hlook_l' hl_s hlook_s hupd_s hlook hupd_l_full
                induction vh with
                | here => rfl
                | step vh'' δ' ih => exact ih
              rw [hc, ← hc (Hole.ValHole.prepend ValStep.loanShr vh'), ← h_eq]
              exact hnotAbs_s
            have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
              have hupd_inv : Ω_r.update h v = some Ω_l := by
                rw [State.update_idem hupd]
                exact State.update_self_of_lookup_uniqueAbsIn huniq hlook
              have hc : (Val.loanShr ℓ v).containsBorrowShrRes ℓ_s = Bool.false :=
                Val.containsBorrowShrRes_false_of_lookup_not (State.lookup_of_update hupd) hnoBor_s
              have hc' : v.containsBorrowShrRes ℓ_s = Bool.false := by
                simp [Val.containsBorrowShrRes] at hc; exact hc
              exact State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_s hc'
            have hlook_l_s' : Ω'_l.lookup (h.append vh') = some v_s := by
              rw [State.lookup_append hlook_l' vh']
              exact hv_look
            have hfreshLoan' : Ω'_l.FreshLoan ℓ := by
              have hvs_no : v_s.containsLoan ℓ = Bool.false := by
                have hl_s' : Ω_l.lookup (h.append vh') = some (Val.loanShr ℓ_s v_s) := by
                  rw [State.lookup_append hlook vh']; exact hl_s
                have hc := hfreshLoan.containsLoan_false_of_lookup hl_s'
                simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
              exact State.FreshLoan.of_update hfreshLoan hupd_l_full hvs_no
            have hnotLoanShr' : ∀ ℓ₀ w, v'_s ≠ .loanShr ℓ₀ w := by
              intro ℓ₀ w heq
              rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ_inner, vh'', rfl⟩
              · simp only [Val.update, Option.some.injEq] at hv_upd; subst hv_upd
                simp only [Val.lookup, Option.some.injEq] at hl_s; subst hl_s
                exact hnotLoanShr _ _ rfl
              · rw [Val.update_prepend] at hv_upd
                have map_eq_some : ∀ {α β} {f : α → β} {o : Option α} {y}, Option.map f o = some y → ∃ x, o = some x ∧ f x = y := by
                  intro _ _ _ o _ h
                  cases o
                  · contradiction
                  · exact ⟨_, rfl, Option.some.inj h⟩
                cases δ_inner <;> cases v <;> dsimp only [Val.update, Option.bind] at hv_upd
                all_goals {
                  try cases hv_upd
                  try obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hv_upd
                  try subst hv_upd
                  try cases heq
                  try {
                    rcases map_eq_some hv_upd with ⟨v₀', h_upd_v, h_upd_eq⟩
                    cases h_upd_eq
                  }
                  try exact hnotLoanShr _ _ rfl
                }
            have hupd'_s : Ω'_l.update h (.loanShr ℓ v'_s) = some Ω'_r := by
              rw [State.update_idem hupd] at hupd_r_eq
              have hc : Ω'_l.update h (.loanShr ℓ v'_s) = Ω_l.update h (.loanShr ℓ v'_s) :=
                State.update_idem hupd_l _
              rw [hc, ← hupd_r_eq, hupd_s]
            have huniq' : h.UniqueAbsIn Ω'_l := huniq.of_update hupd_l_full
            have hlook_l_hs' : Ω_l.lookup (h.append vh') = some (.loanShr ℓ_s v_s) := by
              rw [State.lookup_append hlook vh']; exact hl_s
            exact ⟨Ω'_l, Or.inr ⟨h.append vh', ℓ_s, v_s, hnotAbs_l, hlook_l_hs', hnoBor_l, hupd_l_full⟩,
              StateRel.freshSharedLoan hlook_l' hfreshLoan' hupd'_s hnotLoanShr' huniq' hnotStepShr
                (Val.canTakeImmBor_of_update_priv hcan (by simpa [Val.canTakeImmBor] using Val.canTakeImmBor_of_lookup hcan hl_s) hv_upd)⟩
        · have hdisj : h_s.Disjoint h := ⟨hp, hp'⟩
          have hlook_l : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
            rwa [State.lookup_of_update_disjoint hdisj.symm hupd] at hlook_s
          obtain ⟨Ω_mid, hupd_s_l, _⟩ := State.update_lookup_self hlook_l v_s
          obtain ⟨Ω'_r_eq, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj.symm hupd hupd_s_l
          have heq : Ω'_r_eq = Ω'_r := by rw [hupd_s] at hc₁; injection hc₁ with h_eq; exact h_eq.symm
          subst heq
          have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
            have hupd_inv : Ω_r.update h v = some Ω_l := by
              rw [State.update_idem hupd]
              exact State.update_self_of_lookup_uniqueAbsIn huniq hlook
            have hc : (Val.loanShr ℓ v).containsBorrowShrRes ℓ_s = Bool.false :=
              Val.containsBorrowShrRes_false_of_lookup_not (State.lookup_of_update hupd) hnoBor_s
            have hc' : v.containsBorrowShrRes ℓ_s = Bool.false := by
              simp [Val.containsBorrowShrRes] at hc; exact hc
            exact State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_s hc'
          have hfreshLoan_mid : Ω_mid.FreshLoan ℓ := by
            have hvs_bs : v_s.containsLoan ℓ = Bool.false := by
              have hc := hfreshLoan.containsLoan_false_of_lookup hlook_l
              simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc
              exact hc.2
            exact State.FreshLoan.of_update hfreshLoan hupd_s_l hvs_bs
          have hlook_m : Ω_mid.lookup h = some v := by
            rw [State.lookup_of_update_disjoint hdisj hupd_s_l, hlook]
          have huniq_m : h.UniqueAbsIn Ω_mid := huniq.of_update hupd_s_l
          exact ⟨Ω_mid, Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs_s, hlook_l, hnoBor_l, hupd_s_l⟩,
            StateRel.freshSharedLoan hlook_m hfreshLoan_mid hc₂ hnotLoanShr huniq_m hnotStepShr hcan⟩
theorem endSharedLoan_not_insideAbs_comm_freshSharedBorrow
  {Ω_l Ω'_r : State} {h₀ : Hole} {ℓ₀ : Loan} {τ_shr : Ty} {v₀ : Val} {u : Unnamed}
  (hlook₀ : Ω_l.lookup h₀ = some (.loanShr ℓ₀ v₀))
  (hfreshAnon : Ω_l (.unnamed u) = Option.none)
  (hty_shr : EqUpToRegions v₀.ty τ_shr)
  (hstep : IsZeroOrOneEndSharedLoanNotAbs (Ω_l.set (.unnamed u) (.borrowShr ℓ₀ τ_shr)) Ω'_r) :
  ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let Ω_r := Ω_l.set (.unnamed u) (.borrowShr ℓ₀ τ_shr)
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook, hnoBor, hupd⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.freshSharedBorrow hlook₀ hfreshAnon hty_shr⟩
  · have hne_ℓ : ℓ_s ≠ ℓ₀ := by
      intro heq
      subst heq
      exact hnoBor (Or.inl ⟨.unnamed u, .borrowShr ℓ_s τ_shr, State.set_self Ω_l (.unnamed u) (.borrowShr ℓ_s τ_shr), by simp [Val.containsBorrowShrRes]⟩)
    have hne_root : h_s.root ≠ .id (.unnamed u) := by
      intro h_eq
      obtain ⟨vh, heq⟩ := Hole.exists_root_append h_s
      have hset_look : Ω_r.lookup (.id (.unnamed u)) = some (.borrowShr ℓ₀ τ_shr) := State.set_self Ω_l (.unnamed u) (.borrowShr ℓ₀ τ_shr)
      rw [heq, h_eq, Hole.ofRoot, State.lookup_append hset_look] at hlook
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · cases hlook
      · rw [Val.lookup_prepend] at hlook
        cases δ <;> simp [Val.lookup] at hlook
    rw [State.update_set_ne_root Ω_l (.borrowShr ℓ₀ τ_shr) v_s hne_root, Option.map_eq_some_iff] at hupd
    obtain ⟨Ω'_l, hupd_l, h'_eq⟩ := hupd
    have hlook_l : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rwa [State.lookup_set_ne_root _ _ hne_root] at hlook
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
      rintro (⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases heq : id = .unnamed u
        · subst heq
          rw [hg] at hfreshAnon; cases hfreshAnon
        · exact hnoBor (Or.inl ⟨id, w, by rw [State.set_ne Ω_l (.borrowShr ℓ₀ τ_shr) heq, hg], hc⟩)
      · exact hnoBor (Or.inr ⟨B, hB, hc⟩)
    have hlook'_₀ : ∃ h'₀ v'₀, Ω'_l.lookup h'₀ = some (.loanShr ℓ₀ v'₀) ∧ EqUpToRegions v'₀.ty v₀.ty := by
      by_cases hp : h₀.IsPrefixOf h_s
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp only [Hole.append] at hlook_l; rw [hlook_l] at hlook₀; injection hlook₀ with heq; injection heq with heq2; cases heq2; cases hne_ℓ rfl
        · obtain ⟨w_l, hw_upd, hupd_hl⟩ := State.update_append_inv hlook₀ (Hole.ValHole.prepend δ vh') hupd_l
          have hl := hlook_l
          rw [State.lookup_append hlook₀, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          rw [Val.update_prepend] at hw_upd
          rcases Option.map_eq_some_iff.mp hw_upd with ⟨v'₀, hv'_upd, rfl⟩
          exact ⟨h₀, v'₀, State.lookup_of_update hupd_hl, Val.eqUpToRegions_ty_of_update hl hv'_upd (.refl _)⟩
      · by_cases hp_s : h_s.IsPrefixOf h₀
        · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_s
          rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
          · simp only [Hole.append] at hlook₀; rw [hlook₀] at hlook_l; injection hlook_l with heq; injection heq with heq2; cases heq2; cases hne_ℓ rfl
          · have hl := hlook₀
            rw [State.lookup_append hlook_l, Val.lookup_prepend] at hl
            cases δ <;> simp [Val.lookup] at hl
            have hlook'_₀ : Ω'_l.lookup (h_s.append vh') = some (.loanShr ℓ₀ v₀) := by
              rw [State.lookup_append (State.lookup_of_update hupd_l)]; exact hl
            exact ⟨h_s.append vh', v₀, hlook'_₀, .refl _⟩
        · have hdisj : h₀.Disjoint h_s := ⟨hp, hp_s⟩
          exact ⟨h₀, v₀, by rw [State.lookup_of_update_disjoint hdisj.symm hupd_l, hlook₀], .refl _⟩
    obtain ⟨h'₀, v'₀, hlook'₀_eq, hty_v0⟩ := hlook'_₀
    exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩, by
      rw [← h'_eq]
      exact StateRel.freshSharedBorrow hlook'₀_eq
        (by rw [State.update_apply_ne_root hupd_l hne_root, hfreshAnon])
        (hty_v0.trans hty_shr)⟩
theorem endSharedLoan_not_insideAbs_comm_anonValue
  {Ω_l Ω'_r : State} {u : Unnamed} {v_anon : Val}
  (hfreshAnon : Ω_l (.unnamed u) = Option.none)
  (hclear : v_anon.isAnonClearable = true)
  (hstep : IsZeroOrOneEndSharedLoanNotAbs (Ω_l.set (.unnamed u) v_anon) Ω'_r) :
  ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let Ω_r := Ω_l.set (.unnamed u) v_anon
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook, hnoBor, hupd⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.anonValue hfreshAnon hclear⟩
  · have hne_root : h_s.root ≠ .id (.unnamed u) :=
      State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ_s hlook (by simp [Val.containsLoan])
    rw [State.update_set_ne_root Ω_l v_anon v_s hne_root, Option.map_eq_some_iff] at hupd
    obtain ⟨Ω'_l, hupd_l, h'_eq⟩ := hupd
    have hlook_l : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rwa [State.lookup_set_ne_root _ _ hne_root] at hlook
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
      rintro (⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases heq : id = .unnamed u
        · subst heq
          rw [hg] at hfreshAnon; cases hfreshAnon
        · exact hnoBor (Or.inl ⟨id, w, by rw [State.set_ne Ω_l v_anon heq, hg], hc⟩)
      · exact hnoBor (Or.inr ⟨B, hB, hc⟩)
    exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩, by
      rw [← h'_eq]
      exact StateRel.anonValue (by rw [State.update_apply_ne_root hupd_l hne_root, hfreshAnon]) hclear⟩

theorem Val.containsBorrowShrRes_substLoan (ℓ_new ℓ_old ℓ : Loan) (v : Val)
    (h : v.containsBorrowShrRes ℓ = Bool.true) :
    (v.substLoan ℓ_new ℓ_old).containsBorrowShrRes (if ℓ == ℓ_old then ℓ_new else ℓ) = Bool.true := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ | loanMut _ _ => cases h
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp only [Val.containsBorrowShrRes, beq_iff_eq] at h; subst h
    simp [Val.substLoan, Val.containsBorrowShrRes]
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp only [Val.containsBorrowShrRes] at h
    simp only [Val.substLoan, Val.containsBorrowShrRes]
    exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    simp only [Val.substLoan, Val.containsBorrowShrRes, Bool.or_eq_true]
    rcases h with h₀ | h₁
    · exact Or.inl (ih₀ h₀)
    · exact Or.inr (ih₁ h₁)

theorem State.containsBorrowShrRes_substLoan (ℓ_new ℓ_old ℓ : Loan) (Ω : State)
    (h : Ω.containsBorrowShrRes ℓ) :
    (Ω.substLoan ℓ_new ℓ_old).containsBorrowShrRes (if ℓ == ℓ_old then ℓ_new else ℓ) := by
  rcases h with ⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩
  · exact Or.inl ⟨id, v.substLoan ℓ_new ℓ_old, by simp [State.substLoan_apply, hg],
      Val.containsBorrowShrRes_substLoan ℓ_new ℓ_old ℓ v hc⟩
  · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc
    obtain ⟨v, hv, hvc⟩ := hc
    refine Or.inr ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, ?_⟩
    simp only [RegionAbs.substLoan, RegionAbs.containsBorrowShrRes, List.any_eq_true, List.mem_map]
    exact ⟨v.substLoan ℓ_new ℓ_old, ⟨v, hv, rfl⟩,
      Val.containsBorrowShrRes_substLoan ℓ_new ℓ_old ℓ v hvc⟩

theorem Val.containsLoan_iff_or {ℓ : Loan} {v : Val} :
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

theorem State.freshLoan_of_not_parts {Ω : State} {ℓ : Loan}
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

theorem endSharedLoan_not_insideAbs_comm_substLoan
    {Ω_l Ω'_r : State} {ℓ_new ℓ_old : Loan}
    (hfresh_new : Ω_l.FreshLoan ℓ_new)
    (hvalid_old : Ω_l.ValidSubstLoan ℓ_old)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs (Ω_l.substLoan ℓ_new ℓ_old) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook, hnoBor, hupd⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.substLoan hfresh_new hvalid_old⟩
  · rw [State.lookup_substLoan, Option.map_eq_some_iff] at hlook
    obtain ⟨u_s, hlook_l, hu_s_eq⟩ := hlook
    cases u_s <;> simp [Val.substLoan] at hu_s_eq
    rename_i ℓ_l v_l
    rcases hu_s_eq with ⟨hℓ_l, rfl⟩
    have hℓ_l_beq : (if ℓ_l == ℓ_old then ℓ_new else ℓ_l) = ℓ_s := by
      by_cases h : ℓ_l = ℓ_old <;> simp_all
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_l := fun hc => by
      have hsub := State.containsBorrowShrRes_substLoan ℓ_new ℓ_old ℓ_l Ω_l hc
      rw [hℓ_l_beq] at hsub
      exact hnoBor hsub
    obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l v_l
    have hu_eq : Ω'_r = Ω'_l.substLoan ℓ_new ℓ_old := by
      have h := State.update_substLoan Ω_l h_s v_l ℓ_new ℓ_old
      simp only [hupd, hupd_l, Option.map_some, Option.some.injEq] at h
      exact h
    subst hu_eq
    have hvl_no_new : v_l.containsLoan ℓ_new = Bool.false := by
      have hc := hfresh_new.containsLoan_false_of_lookup hlook_l
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
    have hfresh_new' : Ω'_l.FreshLoan ℓ_new :=
      State.FreshLoan.of_update hfresh_new hupd_l hvl_no_new
    have huniq_s : h_s.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_insideAbs_false hnotAbs
    by_cases hEqOld : ℓ_l = ℓ_old
    · subst hEqOld
      have h1 := IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ_l).toHoleAdditive
        hlook_l hupd_l huniq_s rfl
      have h2 := IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ_l).toHoleAdditive
        hlook_l hupd_l huniq_s rfl
      have h4 := IsZeroOf.iff_of_update_eq (valHoleAdditive_countBorrowShrRes ℓ_l)
        hlook_l hupd_l huniq_s rfl
      rw [isZeroOf_countLoanMut_iff, isZeroOf_countLoanMut_iff] at h1
      rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at h2
      rw [isZeroOf_countBorrowShrRes_iff, isZeroOf_countBorrowShrRes_iff] at h4
      have hls_l : Ω_l.containsLoanShr ℓ_l := by
        apply Classical.byContradiction; intro hno
        exact IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ_l)
          hlook_l huniq_s (by simp [Val.countLoanShr])
          (isZeroOf_countLoanShr_iff.mpr hno)
      rcases hvalid_old with ⟨_, _, hn_ls, _⟩ | ⟨_, hn_lm, hn_bm⟩
      · exact False.elim (hn_ls hls_l)
      · have hn_lm' : ¬ Ω'_l.containsLoanMut ℓ_l := h1.mpr hn_lm
        have hn_bm' : ¬ Ω'_l.containsBorrowMut ℓ_l := h2.mpr hn_bm
        have hn_bs' : ¬ Ω'_l.containsBorrowShrRes ℓ_l := h4.mpr hnoBor_l
        by_cases hls' : Ω'_l.containsLoanShr ℓ_l
        · exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_l, v_l, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
            StateRel.substLoan hfresh_new' (Or.inr ⟨hls', hn_lm', hn_bm'⟩)⟩
        · have hf_old : Ω'_l.FreshLoan ℓ_l :=
            State.freshLoan_of_not_parts hn_lm' hn_bm' hls' hn_bs'
          rw [State.substLoan_eq_self_of_freshLoan hf_old]
          exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_l, v_l, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
            StateRel.refl Ω'_l⟩
    · have hvalid_old' : Ω'_l.ValidSubstLoan ℓ_old :=
        hvalid_old.of_update_eq hlook_l hupd_l huniq_s rfl rfl
          (by simp [Val.countLoanShr, beq_false_of_ne (Ne.symm hEqOld)]) rfl
      exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_l, v_l, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
        StateRel.substLoan hfresh_new' hvalid_old'⟩

theorem not_containsBorrowShrRes_of_removeAbs_empty
    {Ω : State} {A : RegionAbs} {ℓ : Loan}
    (hA : Ω.findAbs? A.absId = some A)
    (hempty : A.vals = [])
    (huniq : Ω.UniqueAbsAt A.absId)
    (hno : ¬ (Ω.removeAbs A.absId).containsBorrowShrRes ℓ) :
    ¬ Ω.containsBorrowShrRes ℓ := by
  have ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hA
  rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
  · exact hno (Or.inl ⟨id, z, hg, hc⟩)
  · by_cases hBeq : B.absId = A.absId
    · have hBA : B = A := RegionAbs.eq_of_countP_le_one huniq hA_mem hB hA_id hBeq
      subst hBA; simp [RegionAbs.containsBorrowShrRes, hempty] at hc
    · refine hno (Or.inr ⟨B, by simp [State.removeAbs, List.mem_filter, hB, hBeq], hc⟩)

theorem Val.containsBorrowShrRes_false_of_hasNoBorrowsOrBot {v : Val} (h : v.hasNoBorrowsOrBot = Bool.true) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ | loanMut _ _ => rfl
  | left v _ ih | right v _ ih | loanShr _ v ih =>
    simp only [hasNoBorrowsOrBot] at h
    simp only [containsBorrowShrRes, ih h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [hasNoBorrowsOrBot, Bool.and_eq_true] at h
    simp only [containsBorrowShrRes, ih₀ h.1, ih₁ h.2, Bool.or_self]
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    cases h

theorem SharedReborrowVal.containsBorrowShrRes_eq {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hp : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = (v_k.containsBorrowShrRes ℓ || v_f.containsBorrowShrRes ℓ) := by
  induction hp with
  | lit _ => rfl
  | borrowShr ℓ' _ => simp [Val.containsBorrowShrRes]
  | @sym w _ _ hplain _ _ _ =>
    simp [Val.containsBorrowShrRes_false_of_isPlainVal hplain ℓ, Val.containsBorrowShrRes]
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.containsBorrowShrRes] using ih
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.containsBorrowShrRes, ih₁, ih₂]
    cases v_k₁ : ‹Val›.containsBorrowShrRes ℓ <;> simp_all [Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]

theorem endSharedLoan_not_insideAbs_comm_absEndSharedLoan
    {Ω_l Ω_r Ω'_r : State} {h_a : Hole} {ℓ₀ : Loan} {v₀ : Val}
    (hinAbs : h_a.insideAbs = Bool.true)
    (hlook_a : Ω_l.lookup h_a = some (.loanShr ℓ₀ v₀))
    (hnoBor_a : ¬ Ω_l.containsBorrowShrRes ℓ₀)
    (hupd_a : Ω_l.update h_a v₀ = some Ω_r)
    (hfresh₀ : Ω_r.FreshLoan ℓ₀)
    (huniq_a : h_a.UniqueAbsIn Ω_l)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.absEndSharedLoan hinAbs hlook_a hnoBor_a hupd_a hfresh₀ huniq_a⟩
  · obtain ⟨_, henv⟩ := State.update_of_abs_eq_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_l) rfl hinAbs hupd_a
    have hne₀ : ℓ_s ≠ ℓ₀ := fun heq => by
      subst heq; have hc := hfresh₀.containsLoan_false_of_lookup hlook_s; simp [Val.containsLoan] at hc
    have hlook_sl : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotAbs, hlook_s]
    obtain ⟨hupd_sl, habs_u⟩ := State.update_of_env_eq_not_insideAbs henv hnotAbs hupd_s
    have hlook_vs : Ω_r.lookup (.step h_s .loanShr) = some v_s := by simp [State.lookup, hlook_s]
    have hvs_no₀ : v_s.containsLoan ℓ₀ = Bool.false := hfresh₀.containsLoan_false_of_lookup hlook_vs
    have hvs_bs₀ : v_s.containsBorrowShrRes ℓ₀ = Bool.false := by
      cases hc : v_s.containsBorrowShrRes ℓ₀ with
      | false => rfl
      | true =>
        have hcon := Val.containsLoan_of_containsBorrowShrRes hc
        rw [hvs_no₀] at hcon; cases hcon
    have hnoBor'_a : ¬ ({ Ω'_r with abs := Ω_l.abs } : State).containsBorrowShrRes ℓ₀ :=
      State.not_containsBorrowShrRes_of_update_any hupd_sl hnoBor_a
        (by simp [hvs_bs₀])
    have hlook'_a : ({ Ω'_r with abs := Ω_l.abs } : State).lookup h_a = some (.loanShr ℓ₀ v₀) := by
      rw [State.lookup_eq_of_abs_eq_insideAbs (Ω₁ := { Ω'_r with abs := Ω_l.abs }) (Ω₂ := Ω_l) rfl hinAbs, hlook_a]
    have hupd'_a : ({ Ω'_r with abs := Ω_l.abs } : State).update h_a v₀ = some Ω'_r := by
      obtain ⟨hu, _⟩ := State.update_of_abs_eq_insideAbs (Ω₁ := Ω_l) (Ω₂ := { Ω'_r with abs := Ω_l.abs }) rfl hinAbs hupd_a
      rwa [State.with_abs_eq_self habs_u.symm] at hu
    have hfresh'₀ : Ω'_r.FreshLoan ℓ₀ :=
      State.FreshLoan.of_update hfresh₀ hupd_s (by simp [hvs_no₀])
    have hlook_v0_r : Ω_r.lookup h_a = some v₀ := State.lookup_of_update hupd_a
    have hv0_no_s : v₀.containsBorrowShrRes ℓ_s = Bool.false :=
      State.not_containsBorrowShrRes_of_lookup hnoBor_s hlook_v0_r
    have hu_no_s : (Val.loanShr ℓ₀ v₀).containsBorrowShrRes ℓ_s = Bool.false := by
      simp [Val.containsBorrowShrRes, hv0_no_s]
    have hnoBor_sl : ¬ Ω_l.containsBorrowShrRes ℓ_s :=
      State.not_containsBorrowShrRes_of_lookup_false_update
        hlook_a hupd_a hu_no_s (Hole.uniqueAbsIn_iff_countP.mp huniq_a) hnoBor_s
    exact ⟨{ Ω'_r with abs := Ω_l.abs },
      Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_sl, hnoBor_sl, hupd_sl⟩,
      StateRelM.absEndSharedLoan hinAbs hlook'_a hnoBor'_a hupd'_a hfresh'₀ huniq_a⟩

theorem State.exists_loanShr_after_endSharedLoan
    {Ω Ω' : State} {h_s h_l : Hole} {ℓ_s ℓ₀ : Loan} {v_s v_l : Val}
    (hlook_l : Ω.lookup h_l = some (.loanShr ℓ₀ v_l))
    (hlook_s : Ω.lookup h_s = some (.loanShr ℓ_s v_s))
    (hupd_s : Ω.update h_s v_s = some Ω')
    (hne : ℓ_s ≠ ℓ₀) :
    ∃ h'_l v'_l, Ω'.lookup h'_l = some (.loanShr ℓ₀ v'_l) := by
  by_cases hp_ls : h_l.IsPrefixOf h_s
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_ls
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Hole.append] at hlook_s
      rw [hlook_l] at hlook_s; injection hlook_s with heq
      injection heq with heq_l
      exact False.elim (hne heq_l.symm)
    · obtain ⟨w_l, hw_upd, hupd_hl⟩ := State.update_append_inv hlook_l (Hole.ValHole.prepend δ vh') hupd_s
      have hl := hlook_s
      rw [State.lookup_append hlook_l, Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup] at hl
      rw [Val.update_prepend] at hw_upd
      rcases Option.map_eq_some_iff.mp hw_upd with ⟨v'_l, _, rfl⟩
      exact ⟨h_l, v'_l, State.lookup_of_update hupd_hl⟩
  · by_cases hp_sl : h_s.IsPrefixOf h_l
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_sl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Hole.append] at hlook_l
        rw [hlook_s] at hlook_l; injection hlook_l with heq
        injection heq with heq_l
        exact False.elim (hne heq_l)
      · have hl := hlook_l
        rw [State.lookup_append hlook_s, Val.lookup_prepend] at hl
        cases δ <;> simp only [Val.lookup, Option.bind] at hl <;> try contradiction
        have hlook_s' : Ω'.lookup h_s = some v_s := State.lookup_of_update hupd_s
        refine ⟨h_s.append vh', v_l, ?_⟩
        rw [State.lookup_append hlook_s', hl]
    · have hdisj : h_s.Disjoint h_l := ⟨hp_sl, hp_ls⟩
      refine ⟨h_l, v_l, ?_⟩
      rw [State.lookup_of_update_disjoint hdisj hupd_s, hlook_l]

theorem endSharedLoan_not_insideAbs_comm_absEndDupSharedBorrow
    {Ω_l Ω'_r : State} {A : RegionAbs} {ℓ₀ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ₀ τ₁, .borrowShr ℓ₀ τ₂] ++ suf)
    (hloan₀ : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ₀ v_loan))
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.absEndDupSharedBorrow hA hvals hloan₀ huniq⟩
  · have hlook_sl : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)) (Ω₂ := Ω_l) rfl hnotAbs, hlook_s]
    obtain ⟨hupd_sl, habs_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)) (Ω₂ := Ω_l) rfl hnotAbs hupd_s
    have hne₀ : ℓ_s ≠ ℓ₀ := by
      have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA
      intro heq; subst heq
      refine hnoBor_s (Or.inr ⟨{ A with vals := pre ++ [.borrowShr ℓ_s τ₁] ++ suf }, ?_, ?_⟩)
      · simp only [State.updateAbsVals, List.mem_map]
        exact ⟨A, hA_mem, by simp⟩
      · simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
    have hnoBor_sl := not_containsBorrowShrRes_of_updateAbsVals hA huniq hnoBor_s
      (fun z hz hzc => by
        rw [hvals] at hz; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with (hp | (rfl | rfl)) | hs
        · exact ⟨z, by simp [hp], hzc⟩
        · exact ⟨.borrowShr ℓ₀ τ₁, by simp, hzc⟩
        · exact ⟨.borrowShr ℓ₀ τ₁, by simp, by simpa [Val.containsBorrowShrRes] using hzc⟩
        · exact ⟨z, by simp [hs], hzc⟩)
    obtain ⟨h_l0, v_l0, hl0⟩ := hloan₀
    obtain ⟨h'_l0, v'_l0, hl0'⟩ := State.exists_loanShr_after_endSharedLoan hl0 hlook_sl hupd_sl hne₀
    have hstep_rel := StateRelM.absEndDupSharedBorrow (Ω_l := { Ω'_r with abs := Ω_l.abs }) hA hvals ⟨h'_l0, v'_l0, hl0'⟩ huniq
    have hΩ'_eq : ({ Ω'_r with abs := Ω_l.abs } : State).updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf) = Ω'_r := by
      apply State.ext
      · intro _; rfl
      · simp only [State.updateAbsVals]; exact habs_u.symm
    rw [hΩ'_eq] at hstep_rel
    exact ⟨{ Ω'_r with abs := Ω_l.abs },
      Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_sl, hnoBor_sl, hupd_sl⟩,
      hstep_rel⟩

theorem State.containsLoanShr_of_lookup {Ω : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (huniq : h.UniqueAbsIn Ω) :
    Ω.containsLoanShr ℓ := by
  apply Classical.byContradiction; intro hno
  exact IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ)
    hlook huniq (by simp [Val.countLoanShr]) (isZeroOf_countLoanShr_iff.mpr hno)

theorem endSharedLoan_not_insideAbs_comm_mergeAbs
    {Ω_l Ω'_r : State} {A₀ A₁ A : RegionAbs}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbs A₀ A₁ A)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId)
    (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoDupShr : ∀ ℓ : Loan,
      A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
        ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs
      (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM 1 Ω'_l Ω'_r := by
  let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut⟩
  · have hlook_sl : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_l) rfl hnotAbs, hlook_s]
    obtain ⟨hupd_sl, habs_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_l) rfl hnotAbs hupd_s
    have hlook_s_rem : Ω_rem.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hnotAbs, hlook_s]
    have hnoBor_sl : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
      have ⟨hA₀_mem, hA₀_id⟩ := State.mem_abs_of_findAbs? hA₀
      have ⟨hA₁_mem, hA₁_id⟩ := State.mem_abs_of_findAbs? hA₁
      rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hnoBor_s (Or.inl ⟨id, z, hg, hc⟩)
      · by_cases hb0 : B.absId = A₀.absId
        · have hBA : B = A₀ := RegionAbs.eq_of_countP_le_one huniq₀ hA₀_mem hB hA₀_id hb0
          subst hBA
          have hA_c := MergeAbs.containsBorrowShrRes_of_left hmerge hc
          exact hnoBor_s (Or.inr ⟨A, by simp [State.pushAbs], hA_c⟩)
        · by_cases hb1 : B.absId = A₁.absId
          · have hBA : B = A₁ := RegionAbs.eq_of_countP_le_one huniq₁ hA₁_mem hB hA₁_id hb1
            subst hBA
            rcases MergeAbs.containsBorrowShrRes_of_right hmerge hc with hA_c | ⟨w, hw⟩
            · exact hnoBor_s (Or.inr ⟨A, by simp [State.pushAbs], hA_c⟩)
            · by_cases hA_br : A.containsBorrowShrRes ℓ_s = Bool.true
              · exact hnoBor_s (Or.inr ⟨A, by simp [State.pushAbs], hA_br⟩)
              · rw [Bool.not_eq_true] at hA_br
                have hno := hnoDupShr ℓ_s hc hA_br
                exact hno (State.containsLoanShr_of_lookup hlook_s_rem (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs))
          · refine hnoBor_s (Or.inr ⟨B, ?_, hc⟩)
            simp only [State.pushAbs, List.mem_append, List.mem_singleton]
            left
            simp [State.removeAbs, List.mem_filter, hB, hb0, hb1]
    obtain ⟨hupd_rem, habs_rem_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hnotAbs hupd_s
    have hnoDupShr' : ∀ ℓ : Loan,
        A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId).containsLoanShr ℓ := by
      intro ℓ h1 h2
      have hno0 := hnoDupShr ℓ h1 h2
      have hne_ls : ℓ ≠ ℓ_s := fun heq => by
        subst heq
        rcases MergeAbs.containsBorrowShrRes_of_right hmerge h1 with hA_c | ⟨w, hw⟩
        · rw [hA_c] at h2; contradiction
        · by_cases hA_br : A.containsBorrowShrRes ℓ = Bool.true
          · rw [hA_br] at h2; contradiction
          · rw [Bool.not_eq_true] at hA_br
            apply (hnoDupShr ℓ h1 hA_br)
            exact State.containsLoanShr_of_lookup hlook_s_rem (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
      have hrem_eq : (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId) =
          { Ω'_r with abs := Ω_rem.abs } := by
        apply State.ext
        · intro _; rfl
        · rfl
      rw [hrem_eq]
      have hcount_eq : Val.countLoanShr ℓ v_s = Val.countLoanShr ℓ (.loanShr ℓ_s v_s) := by
        dsimp [Val.countLoanShr]; rw [beq_false_of_ne hne_ls]; simp
      have huniq_rem : h_s.UniqueAbsIn Ω_rem := Hole.uniqueAbsIn_of_insideAbs_false hnotAbs
      have hiff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ)
        hlook_s_rem hupd_rem huniq_rem hcount_eq
      rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hiff
      exact hiff.mpr hno0
    have hnoDupMut' : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId).FreshLoan ℓ ∧
            A.containsLoan ℓ = Bool.false := by
      intro ℓ h1 h2
      obtain ⟨hf0, hA_c⟩ := hnoDupMut ℓ h1 h2
      have hc0 := hf0.containsLoan_false_of_lookup hlook_s_rem
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc0
      have hne_ls : ℓ ≠ ℓ_s := fun heq => by subst heq; simp at hc0
      have hvs_no := hc0.2
      have hf' : (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId).FreshLoan ℓ := by
        have hfresh_rem' : ({ Ω'_r with abs := Ω_rem.abs } : State).FreshLoan ℓ :=
          State.FreshLoan.of_update hf0 hupd_rem (by simp [hvs_no])
        have hrem_eq : (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId) =
            { Ω'_r with abs := Ω_rem.abs } := by
          apply State.ext
          · intro _; rfl
          · rfl
        rwa [hrem_eq]
      exact ⟨hf', hA_c⟩
    have hΩ'_eq : Ω'_r = ((({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A := by
      apply State.ext
      · intro _; rfl
      · change Ω'_r.abs = (Ω_rem.pushAbs A).abs; exact habs_u
    rw [hΩ'_eq]
    exact ⟨{ Ω'_r with abs := Ω_l.abs },
      Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_sl, hnoBor_sl, hupd_sl⟩,
      StateRelM.mergeAbs (Ω_l := { Ω'_r with abs := Ω_l.abs }) hA₀ hA₁ hne hmerge huniq₀ huniq₁
        hfreshAbs hnoDupShr' hnoDupMut'⟩

theorem endSharedLoan_not_insideAbs_pullback_pushAbs {Ω Ω'_r : State} {A : RegionAbs}
    (hstep : IsZeroOrOneEndSharedLoanNotAbs (Ω.pushAbs A) Ω'_r) :
    ∃ Ω', IsZeroOrOneEndSharedLoanNotAbs Ω Ω' ∧ Ω'_r = Ω'.pushAbs A ∧
      (∀ ℓ_s, ¬ (Ω.pushAbs A).containsBorrowShrRes ℓ_s →
        ¬ Ω.containsBorrowShrRes ℓ_s ∧ A.containsBorrowShrRes ℓ_s = Bool.false) := by
  have hnoBor_imp : ∀ ℓ_s, ¬ (Ω.pushAbs A).containsBorrowShrRes ℓ_s →
      ¬ Ω.containsBorrowShrRes ℓ_s ∧ A.containsBorrowShrRes ℓ_s = Bool.false := by
    intro ℓ_s hno
    refine ⟨fun hc => ?_, ?_⟩
    · rcases hc with ⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact hno (Or.inl ⟨id, z, hg, hc⟩)
      · exact hno (Or.inr ⟨B, by simp [State.pushAbs, hB], hc⟩)
    · cases hc : A.containsBorrowShrRes ℓ_s with
      | false => rfl
      | true => exact False.elim (hno (Or.inr ⟨A, by simp [State.pushAbs], hc⟩))
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω, Or.inl rfl, rfl, hnoBor_imp⟩
  · have hlook_0 : Ω.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω.pushAbs A) (Ω₂ := Ω) rfl hnotAbs, hlook_s]
    obtain ⟨hupd_0, habs_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω.pushAbs A) (Ω₂ := Ω) rfl hnotAbs hupd_s
    have hnoBor_0 := (hnoBor_imp ℓ_s hnoBor_s).1
    have hΩ'_eq : Ω'_r = ({ Ω'_r with abs := Ω.abs } : State).pushAbs A := by
      apply State.ext
      · intro _; rfl
      · simp only [State.pushAbs]; exact habs_u
    exact ⟨{ Ω'_r with abs := Ω.abs }, Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_0, hnoBor_0, hupd_0⟩, hΩ'_eq, hnoBor_imp⟩

def IsEndSharedLoanStepOn (ℓ : Loan) (Ω Ω' : State) : Prop :=
  ∃ h v,
    h.insideAbs = Bool.false ∧
    Ω.lookup h = some (.loanShr ℓ v) ∧
    ¬ Ω.containsBorrowShrRes ℓ ∧
    Ω.update h v = some Ω'

theorem IsEndSharedLoanStepOn.toZeroOrOne {ℓ : Loan} {Ω Ω' : State}
    (h : IsEndSharedLoanStepOn ℓ Ω Ω') : IsZeroOrOneEndSharedLoanNotAbs Ω Ω' :=
  let ⟨h, v, hnotAbs, hlook, hnoBor, hupd⟩ := h
  Or.inr ⟨h, ℓ, v, hnotAbs, hlook, hnoBor, hupd⟩

theorem endSharedLoan_comm_borrowShrStep
    {Ω_l Ω_r Ω'_r : State} {h_b : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_s : Ty}
    (hlook_b : Ω_l.lookup h_b = some (.borrowShr ℓ₀ τ_s))
    (hupd_b : Ω_l.update h_b (.borrowShr ℓ₁ τ_s) = some Ω_r)
    (huniq_b : h_b.UniqueAbsIn Ω_l)
    (hne₀ : ℓ ≠ ℓ₀)
    (hstep : IsEndSharedLoanStepOn ℓ Ω_r Ω'_r) :
    ∃ Ω'_l, IsEndSharedLoanStepOn ℓ Ω_l Ω'_l ∧
      ∃ h'_b, Ω'_l.lookup h'_b = some (.borrowShr ℓ₀ τ_s) ∧
        Ω'_l.update h'_b (.borrowShr ℓ₁ τ_s) = some Ω'_r ∧ h'_b.UniqueAbsIn Ω'_l := by
  obtain ⟨h_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩ := hstep
  have hlook_b_r : Ω_r.lookup h_b = some (.borrowShr ℓ₁ τ_s) := State.lookup_of_update hupd_b
  have hupd_inv : Ω_r.update h_b (.borrowShr ℓ₀ τ_s) = some Ω_l := by
    rw [State.update_idem hupd_b]
    exact State.update_self_of_lookup_uniqueAbsIn huniq_b hlook_b
  have hc0 : (Val.borrowShr ℓ₀ τ_s).containsBorrowShrRes ℓ = Bool.false := by
    simp only [Val.containsBorrowShrRes]; exact beq_false_of_ne hne₀
  have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ :=
    State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_s hc0
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r (Val.isAtomic_borrowShr ℓ₁) hlook_s with
    ⟨vh, rfl⟩ | hdisj
  · cases hlook_sl_opt : Ω_l.lookup h_s with
    | none => rw [State.lookup_append_none hlook_sl_opt] at hlook_b; contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some (.borrowShr ℓ₀ τ_s) := by
        rwa [State.lookup_append hlook_sl_opt] at hlook_b
      obtain ⟨w_r, hw_upd, hupd_loan_r⟩ :=
        State.update_append_inv hlook_sl_opt vh hupd_b
      have hw_r_eq : w_r = .loanShr ℓ v_s :=
        Option.some.inj ((State.lookup_of_update hupd_loan_r).symm.trans hlook_s)
      subst hw_r_eq
      obtain ⟨v_sl, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_ne_loanShr hw_look hw_upd (by rintro ⟨⟩)
      obtain ⟨Ω'_l, hupd_sl, hlook_l'_s⟩ := State.update_lookup_self hlook_sl_opt v_sl
      have hlook_new : Ω'_l.lookup (h_s.append vh') = some (.borrowShr ℓ₀ τ_s) := by
        rw [State.lookup_append hlook_l'_s]; exact hv_look
      have hupd_new : Ω'_l.update (h_s.append vh') (.borrowShr ℓ₁ τ_s) = some Ω'_r := by
        have h1 := State.update_append hlook_l'_s vh' hv_upd
        have h2 := State.update_idem hupd_sl v_s
        have h3 := State.update_idem hupd_loan_r v_s
        rw [h1, h2, ← h3, hupd_s]
      have hnotAbs_new : (h_s.append vh').insideAbs = Bool.false := by
        rw [Hole.insideAbs_append]; exact hnotAbs
      have huniq_new : (h_s.append vh').UniqueAbsIn Ω'_l :=
        Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_new
      exact ⟨Ω'_l, ⟨h_s, v_sl, hnotAbs, hlook_sl_opt, hnoBor_l, hupd_sl⟩,
        h_s.append vh', hlook_new, hupd_new, huniq_new⟩
  · have hlook_sl : Ω_l.lookup h_s = some (.loanShr ℓ v_s) := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_b] at hlook_s
    obtain ⟨Ω'_l, hupd_sl, _⟩ := State.update_lookup_self hlook_sl v_s
    obtain ⟨Ω'_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_b hupd_sl
    rw [hupd_s] at hc₁; injection hc₁ with heq; subst heq
    have hlook_b' : Ω'_l.lookup h_b = some (.borrowShr ℓ₀ τ_s) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd_sl, hlook_b]
    have huniq_b' : h_b.UniqueAbsIn Ω'_l := huniq_b.of_update hupd_sl
    exact ⟨Ω'_l, ⟨h_s, v_s, hnotAbs, hlook_sl, hnoBor_l, hupd_sl⟩, h_b, hlook_b', hc₂, huniq_b'⟩

theorem endSharedLoan_comm_borrowResStep
    {Ω_l Ω_r Ω'_r : State} {h_b : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_s : Ty}
    (hlook_b : Ω_l.lookup h_b = some (.borrowRes ℓ₀ τ_s))
    (hupd_b : Ω_l.update h_b (.borrowRes ℓ₁ τ_s) = some Ω_r)
    (huniq_b : h_b.UniqueAbsIn Ω_l)
    (hne₀ : ℓ ≠ ℓ₀)
    (hstep : IsEndSharedLoanStepOn ℓ Ω_r Ω'_r) :
    ∃ Ω'_l, IsEndSharedLoanStepOn ℓ Ω_l Ω'_l ∧
      ∃ h'_b, Ω'_l.lookup h'_b = some (.borrowRes ℓ₀ τ_s) ∧
        Ω'_l.update h'_b (.borrowRes ℓ₁ τ_s) = some Ω'_r ∧ h'_b.UniqueAbsIn Ω'_l := by
  obtain ⟨h_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩ := hstep
  have hlook_b_r : Ω_r.lookup h_b = some (.borrowRes ℓ₁ τ_s) := State.lookup_of_update hupd_b
  have hupd_inv : Ω_r.update h_b (.borrowRes ℓ₀ τ_s) = some Ω_l := by
    rw [State.update_idem hupd_b]
    exact State.update_self_of_lookup_uniqueAbsIn huniq_b hlook_b
  have hc0 : (Val.borrowRes ℓ₀ τ_s).containsBorrowShrRes ℓ = Bool.false := by
    simp only [Val.containsBorrowShrRes]; exact beq_false_of_ne hne₀
  have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ :=
    State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_s hc0
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r (Val.isAtomic_borrowRes ℓ₁) hlook_s with
    ⟨vh, rfl⟩ | hdisj
  · cases hlook_sl_opt : Ω_l.lookup h_s with
    | none => rw [State.lookup_append_none hlook_sl_opt] at hlook_b; contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some (.borrowRes ℓ₀ τ_s) := by
        rwa [State.lookup_append hlook_sl_opt] at hlook_b
      obtain ⟨w_r, hw_upd, hupd_loan_r⟩ :=
        State.update_append_inv hlook_sl_opt vh hupd_b
      have hw_r_eq : w_r = .loanShr ℓ v_s :=
        Option.some.inj ((State.lookup_of_update hupd_loan_r).symm.trans hlook_s)
      subst hw_r_eq
      obtain ⟨v_sl, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_ne_loanShr hw_look hw_upd (by rintro ⟨⟩)
      obtain ⟨Ω'_l, hupd_sl, hlook_l'_s⟩ := State.update_lookup_self hlook_sl_opt v_sl
      have hlook_new : Ω'_l.lookup (h_s.append vh') = some (.borrowRes ℓ₀ τ_s) := by
        rw [State.lookup_append hlook_l'_s]; exact hv_look
      have hupd_new : Ω'_l.update (h_s.append vh') (.borrowRes ℓ₁ τ_s) = some Ω'_r := by
        have h1 := State.update_append hlook_l'_s vh' hv_upd
        have h2 := State.update_idem hupd_sl v_s
        have h3 := State.update_idem hupd_loan_r v_s
        rw [h1, h2, ← h3, hupd_s]
      have hnotAbs_new : (h_s.append vh').insideAbs = Bool.false := by
        rw [Hole.insideAbs_append]; exact hnotAbs
      have huniq_new : (h_s.append vh').UniqueAbsIn Ω'_l :=
        Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_new
      exact ⟨Ω'_l, ⟨h_s, v_sl, hnotAbs, hlook_sl_opt, hnoBor_l, hupd_sl⟩,
        h_s.append vh', hlook_new, hupd_new, huniq_new⟩
  · have hlook_sl : Ω_l.lookup h_s = some (.loanShr ℓ v_s) := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_b] at hlook_s
    obtain ⟨Ω'_l, hupd_sl, _⟩ := State.update_lookup_self hlook_sl v_s
    obtain ⟨Ω'_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_b hupd_sl
    rw [hupd_s] at hc₁; injection hc₁ with heq; subst heq
    have hlook_b' : Ω'_l.lookup h_b = some (.borrowRes ℓ₀ τ_s) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd_sl, hlook_b]
    have huniq_b' : h_b.UniqueAbsIn Ω'_l := huniq_b.of_update hupd_sl
    exact ⟨Ω'_l, ⟨h_s, v_s, hnotAbs, hlook_sl, hnoBor_l, hupd_sl⟩, h_b, hlook_b', hc₂, huniq_b'⟩

theorem endSharedLoan_comm_rewriteBorrowShr
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hne₀ : ℓ ≠ ℓ₀)
    (hstep : IsEndSharedLoanStepOn ℓ Ω₂ Ω'₂) :
    ∃ Ω'₁, IsEndSharedLoanStepOn ℓ Ω₁ Ω'₁ ∧ RewriteBorrowShr ℓ₀ ℓ₁ Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | refl => exact ⟨Ω'₂, hstep, .refl Ω'₂⟩
  | step _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      endSharedLoan_comm_borrowShrStep hlook hupd huniq hne₀ hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .step hrew' hlook' hupd' huniq'⟩

theorem endSharedLoan_comm_rewriteBorrowShrRes
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hne₀ : ℓ ≠ ℓ₀)
    (hstep : IsEndSharedLoanStepOn ℓ Ω₂ Ω'₂) :
    ∃ Ω'₁, IsEndSharedLoanStepOn ℓ Ω₁ Ω'₁ ∧ RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | refl => exact ⟨Ω'₂, hstep, .refl Ω'₂⟩
  | stepShr _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      endSharedLoan_comm_borrowShrStep hlook hupd huniq hne₀ hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .stepShr hrew' hlook' hupd' huniq'⟩
  | stepRes _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      endSharedLoan_comm_borrowResStep hlook hupd huniq hne₀ hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .stepRes hrew' hlook' hupd' huniq'⟩

def IsRawEndSharedLoanStepOn (ℓ : Loan) (Ω Ω' : State) : Prop :=
  ∃ h v,
    h.insideAbs = Bool.false ∧
    Ω.lookup h = some (.loanShr ℓ v) ∧
    Ω.update h v = some Ω'

theorem rawEndSharedLoan_comm_borrowShrStep
    {Ω_l Ω_r Ω'_r : State} {h_b : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_s : Ty}
    (hlook_b : Ω_l.lookup h_b = some (.borrowShr ℓ₀ τ_s))
    (hupd_b : Ω_l.update h_b (.borrowShr ℓ₁ τ_s) = some Ω_r)
    (huniq_b : h_b.UniqueAbsIn Ω_l)
    (hstep : IsRawEndSharedLoanStepOn ℓ Ω_r Ω'_r) :
    ∃ Ω'_l, IsRawEndSharedLoanStepOn ℓ Ω_l Ω'_l ∧
      ∃ h'_b, Ω'_l.lookup h'_b = some (.borrowShr ℓ₀ τ_s) ∧
        Ω'_l.update h'_b (.borrowShr ℓ₁ τ_s) = some Ω'_r ∧ h'_b.UniqueAbsIn Ω'_l := by
  obtain ⟨h_s, v_s, hnotAbs, hlook_s, hupd_s⟩ := hstep
  have hlook_b_r : Ω_r.lookup h_b = some (.borrowShr ℓ₁ τ_s) := State.lookup_of_update hupd_b
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r (Val.isAtomic_borrowShr ℓ₁) hlook_s with
    ⟨vh, rfl⟩ | hdisj
  · cases hlook_sl_opt : Ω_l.lookup h_s with
    | none => rw [State.lookup_append_none hlook_sl_opt] at hlook_b; contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some (.borrowShr ℓ₀ τ_s) := by
        rwa [State.lookup_append hlook_sl_opt] at hlook_b
      obtain ⟨w_r, hw_upd, hupd_loan_r⟩ :=
        State.update_append_inv hlook_sl_opt vh hupd_b
      have hw_r_eq : w_r = .loanShr ℓ v_s :=
        Option.some.inj ((State.lookup_of_update hupd_loan_r).symm.trans hlook_s)
      subst hw_r_eq
      obtain ⟨v_sl, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_ne_loanShr hw_look hw_upd (by rintro ⟨⟩)
      obtain ⟨Ω'_l, hupd_sl, hlook_l'_s⟩ := State.update_lookup_self hlook_sl_opt v_sl
      have hlook_new : Ω'_l.lookup (h_s.append vh') = some (.borrowShr ℓ₀ τ_s) := by
        rw [State.lookup_append hlook_l'_s]; exact hv_look
      have hupd_new : Ω'_l.update (h_s.append vh') (.borrowShr ℓ₁ τ_s) = some Ω'_r := by
        have h1 := State.update_append hlook_l'_s vh' hv_upd
        have h2 := State.update_idem hupd_sl v_s
        have h3 := State.update_idem hupd_loan_r v_s
        rw [h1, h2, ← h3, hupd_s]
      have hnotAbs_new : (h_s.append vh').insideAbs = Bool.false := by
        rw [Hole.insideAbs_append]; exact hnotAbs
      have huniq_new : (h_s.append vh').UniqueAbsIn Ω'_l :=
        Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_new
      exact ⟨Ω'_l, ⟨h_s, v_sl, hnotAbs, hlook_sl_opt, hupd_sl⟩,
        h_s.append vh', hlook_new, hupd_new, huniq_new⟩
  · have hlook_sl : Ω_l.lookup h_s = some (.loanShr ℓ v_s) := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_b] at hlook_s
    obtain ⟨Ω'_l, hupd_sl, _⟩ := State.update_lookup_self hlook_sl v_s
    obtain ⟨Ω'_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_b hupd_sl
    rw [hupd_s] at hc₁; injection hc₁ with heq; subst heq
    have hlook_b' : Ω'_l.lookup h_b = some (.borrowShr ℓ₀ τ_s) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd_sl, hlook_b]
    have huniq_b' : h_b.UniqueAbsIn Ω'_l := huniq_b.of_update hupd_sl
    exact ⟨Ω'_l, ⟨h_s, v_s, hnotAbs, hlook_sl, hupd_sl⟩, h_b, hlook_b', hc₂, huniq_b'⟩

theorem rawEndSharedLoan_comm_borrowResStep
    {Ω_l Ω_r Ω'_r : State} {h_b : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_s : Ty}
    (hlook_b : Ω_l.lookup h_b = some (.borrowRes ℓ₀ τ_s))
    (hupd_b : Ω_l.update h_b (.borrowRes ℓ₁ τ_s) = some Ω_r)
    (huniq_b : h_b.UniqueAbsIn Ω_l)
    (hstep : IsRawEndSharedLoanStepOn ℓ Ω_r Ω'_r) :
    ∃ Ω'_l, IsRawEndSharedLoanStepOn ℓ Ω_l Ω'_l ∧
      ∃ h'_b, Ω'_l.lookup h'_b = some (.borrowRes ℓ₀ τ_s) ∧
        Ω'_l.update h'_b (.borrowRes ℓ₁ τ_s) = some Ω'_r ∧ h'_b.UniqueAbsIn Ω'_l := by
  obtain ⟨h_s, v_s, hnotAbs, hlook_s, hupd_s⟩ := hstep
  have hlook_b_r : Ω_r.lookup h_b = some (.borrowRes ℓ₁ τ_s) := State.lookup_of_update hupd_b
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r (Val.isAtomic_borrowRes ℓ₁) hlook_s with
    ⟨vh, rfl⟩ | hdisj
  · cases hlook_sl_opt : Ω_l.lookup h_s with
    | none => rw [State.lookup_append_none hlook_sl_opt] at hlook_b; contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some (.borrowRes ℓ₀ τ_s) := by
        rwa [State.lookup_append hlook_sl_opt] at hlook_b
      obtain ⟨w_r, hw_upd, hupd_loan_r⟩ :=
        State.update_append_inv hlook_sl_opt vh hupd_b
      have hw_r_eq : w_r = .loanShr ℓ v_s :=
        Option.some.inj ((State.lookup_of_update hupd_loan_r).symm.trans hlook_s)
      subst hw_r_eq
      obtain ⟨v_sl, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_ne_loanShr hw_look hw_upd (by rintro ⟨⟩)
      obtain ⟨Ω'_l, hupd_sl, hlook_l'_s⟩ := State.update_lookup_self hlook_sl_opt v_sl
      have hlook_new : Ω'_l.lookup (h_s.append vh') = some (.borrowRes ℓ₀ τ_s) := by
        rw [State.lookup_append hlook_l'_s]; exact hv_look
      have hupd_new : Ω'_l.update (h_s.append vh') (.borrowRes ℓ₁ τ_s) = some Ω'_r := by
        have h1 := State.update_append hlook_l'_s vh' hv_upd
        have h2 := State.update_idem hupd_sl v_s
        have h3 := State.update_idem hupd_loan_r v_s
        rw [h1, h2, ← h3, hupd_s]
      have hnotAbs_new : (h_s.append vh').insideAbs = Bool.false := by
        rw [Hole.insideAbs_append]; exact hnotAbs
      have huniq_new : (h_s.append vh').UniqueAbsIn Ω'_l :=
        Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_new
      exact ⟨Ω'_l, ⟨h_s, v_sl, hnotAbs, hlook_sl_opt, hupd_sl⟩,
        h_s.append vh', hlook_new, hupd_new, huniq_new⟩
  · have hlook_sl : Ω_l.lookup h_s = some (.loanShr ℓ v_s) := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_b] at hlook_s
    obtain ⟨Ω'_l, hupd_sl, _⟩ := State.update_lookup_self hlook_sl v_s
    obtain ⟨Ω'_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_b hupd_sl
    rw [hupd_s] at hc₁; injection hc₁ with heq; subst heq
    have hlook_b' : Ω'_l.lookup h_b = some (.borrowRes ℓ₀ τ_s) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd_sl, hlook_b]
    have huniq_b' : h_b.UniqueAbsIn Ω'_l := huniq_b.of_update hupd_sl
    exact ⟨Ω'_l, ⟨h_s, v_s, hnotAbs, hlook_sl, hupd_sl⟩, h_b, hlook_b', hc₂, huniq_b'⟩

theorem rawEndSharedLoan_comm_rewriteBorrowShr
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hstep : IsRawEndSharedLoanStepOn ℓ Ω₂ Ω'₂) :
    ∃ Ω'₁, IsRawEndSharedLoanStepOn ℓ Ω₁ Ω'₁ ∧ RewriteBorrowShr ℓ₀ ℓ₁ Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | refl => exact ⟨Ω'₂, hstep, .refl Ω'₂⟩
  | step _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      rawEndSharedLoan_comm_borrowShrStep hlook hupd huniq hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .step hrew' hlook' hupd' huniq'⟩

theorem rawEndSharedLoan_comm_rewriteBorrowShrRes
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hstep : IsRawEndSharedLoanStepOn ℓ Ω₂ Ω'₂) :
    ∃ Ω'₁, IsRawEndSharedLoanStepOn ℓ Ω₁ Ω'₁ ∧ RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | refl => exact ⟨Ω'₂, hstep, .refl Ω'₂⟩
  | stepShr _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      rawEndSharedLoan_comm_borrowShrStep hlook hupd huniq hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .stepShr hrew' hlook' hupd' huniq'⟩
  | stepRes _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      rawEndSharedLoan_comm_borrowResStep hlook hupd huniq hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .stepRes hrew' hlook' hupd' huniq'⟩

theorem rawEndSharedLoan_comm_rewriteBorrowShrList
    {splits : List (Loan × Loan)} {ℓ : Loan} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hstep : IsRawEndSharedLoanStepOn ℓ Ω₂ Ω'₂) :
    ∃ Ω'₁, IsRawEndSharedLoanStepOn ℓ Ω₁ Ω'₁ ∧ RewriteBorrowShrList splits Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | nil _ => exact ⟨Ω'₂, hstep, .nil Ω'₂⟩
  | cons hstep_rew _ ih =>
    obtain ⟨Ω'_mid, hstep_mid, hrew_rest⟩ := ih hstep
    obtain ⟨Ω'₁, hstep₁, hrew_head⟩ := rawEndSharedLoan_comm_rewriteBorrowShr hstep_rew hstep_mid
    exact ⟨Ω'₁, hstep₁, .cons hrew_head hrew_rest⟩

theorem RewriteBorrowShr.not_containsBorrowShrRes_of_ne
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hne₀ : ℓ ≠ ℓ₀)
    (hno : ¬ Ω₂.containsBorrowShrRes ℓ) :
    ¬ Ω₁.containsBorrowShrRes ℓ := by
  induction hrew with
  | refl => exact hno
  | @step _ _ _ τ_s _ hlook hupd huniq ih =>
    have hupd_inv :=
      (State.update_idem hupd (.borrowShr ℓ₀ τ_s)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    have hc0 : (Val.borrowShr ℓ₀ τ_s).containsBorrowShrRes ℓ = Bool.false := by
      simp only [Val.containsBorrowShrRes]; exact beq_false_of_ne hne₀
    exact ih (State.not_containsBorrowShrRes_of_update_any hupd_inv hno hc0)

theorem RewriteBorrowShrRes.not_containsBorrowShrRes_of_ne
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hne₀ : ℓ ≠ ℓ₀)
    (hno : ¬ Ω₂.containsBorrowShrRes ℓ) :
    ¬ Ω₁.containsBorrowShrRes ℓ := by
  induction hrew with
  | refl => exact hno
  | @stepShr _ _ _ τ_s _ hlook hupd huniq ih =>
    have hupd_inv :=
      (State.update_idem hupd (.borrowShr ℓ₀ τ_s)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    have hc0 : (Val.borrowShr ℓ₀ τ_s).containsBorrowShrRes ℓ = Bool.false := by
      simp only [Val.containsBorrowShrRes]; exact beq_false_of_ne hne₀
    exact ih (State.not_containsBorrowShrRes_of_update_any hupd_inv hno hc0)
  | @stepRes _ _ _ τ_s _ hlook hupd huniq ih =>
    have hupd_inv :=
      (State.update_idem hupd (.borrowRes ℓ₀ τ_s)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    have hc0 : (Val.borrowRes ℓ₀ τ_s).containsBorrowShrRes ℓ = Bool.false := by
      simp only [Val.containsBorrowShrRes]; exact beq_false_of_ne hne₀
    exact ih (State.not_containsBorrowShrRes_of_update_any hupd_inv hno hc0)

theorem RewriteBorrowShrList.not_containsBorrowShrRes_of_ne
    {splits : List (Loan × Loan)} {ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hne : ∀ p ∈ splits, ℓ ≠ p.1)
    (hno : ¬ Ω₂.containsBorrowShrRes ℓ) :
    ¬ Ω₁.containsBorrowShrRes ℓ := by
  induction hrew with
  | nil _ => exact hno
  | cons hstep _ ih =>
    have hno_mid := ih (fun p hp => hne p (List.mem_cons_of_mem _ hp)) hno
    exact RewriteBorrowShr.not_containsBorrowShrRes_of_ne hstep
      (hne _ List.mem_cons_self) hno_mid

theorem RewriteBorrowShr.preserves_noBorrowShrRes_of_ne
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hne₁ : ℓ ≠ ℓ₁)
    (hno : ¬ Ω₁.containsBorrowShrRes ℓ) :
    ¬ Ω₂.containsBorrowShrRes ℓ := by
  induction hrew with
  | refl => exact hno
  | @step _ _ _ τ_s _ _ hupd _ ih =>
    have hc1 : (Val.borrowShr ℓ₁ τ_s).containsBorrowShrRes ℓ = Bool.false := by
      simp only [Val.containsBorrowShrRes]; exact beq_false_of_ne hne₁
    exact State.not_containsBorrowShrRes_of_update_any hupd ih hc1

theorem RewriteBorrowShr.preserves_noLoanShr {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanShr ℓ) :
    ¬ Ω₂.containsLoanShr ℓ := by
  induction hrew with
  | refl => exact hno
  | step _ hlook hupd huniq ih =>
    have hiff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq rfl
    rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hiff
    exact hiff.mpr ih

theorem RewriteBorrowShr.preserves_noBorrowMut {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsBorrowMut ℓ) :
    ¬ Ω₂.containsBorrowMut ℓ := by
  induction hrew with
  | refl => exact hno
  | step _ hlook hupd huniq ih =>
    have hiff := IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ).toHoleAdditive hlook hupd huniq rfl
    rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at hiff
    exact hiff.mpr ih

theorem RewriteBorrowShrList.preserves_noLoanShr {splits : List (Loan × Loan)} {ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanShr ℓ) :
    ¬ Ω₂.containsLoanShr ℓ := by
  induction hrew with
  | nil _ => exact hno
  | cons hstep _ ih => exact ih (RewriteBorrowShr.preserves_noLoanShr hstep hno)

theorem RewriteBorrowShrList.preserves_noLoanMut {splits : List (Loan × Loan)} {ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanMut ℓ) :
    ¬ Ω₂.containsLoanMut ℓ := by
  induction hrew with
  | nil _ => exact hno
  | cons hstep _ ih => exact ih (RewriteBorrowShr.preserves_noLoanMut hstep hno)

theorem RewriteBorrowShrList.preserves_noBorrowMut {splits : List (Loan × Loan)} {ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hno : ¬ Ω₁.containsBorrowMut ℓ) :
    ¬ Ω₂.containsBorrowMut ℓ := by
  induction hrew with
  | nil _ => exact hno
  | cons hstep _ ih => exact ih (RewriteBorrowShr.preserves_noBorrowMut hstep hno)

theorem RewriteBorrowShr.preserves_freshLoan_of_ne {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hne₁ : ℓ ≠ ℓ₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hfresh : Ω₁.FreshLoan ℓ) :
    Ω₂.FreshLoan ℓ := by
  induction hrew with
  | refl => exact hfresh
  | step _ _ hupd _ ih =>
    exact State.FreshLoan.of_update ih hupd (by simp [Val.containsLoan, beq_false_of_ne hne₁])

theorem RewriteBorrowShr.freshLoan_of_freshLoan_right_ne {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hne₀ : ℓ ≠ ℓ₀)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hfresh : Ω₂.FreshLoan ℓ) :
    Ω₁.FreshLoan ℓ := by
  induction hrew with
  | refl => exact hfresh
  | @step _ _ _ τ_s _ hlook hupd huniq ih =>
    have hupd_inv :=
      (State.update_idem hupd (.borrowShr ℓ₀ τ_s)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    exact ih (State.FreshLoan.of_update hfresh hupd_inv (by simp [Val.containsLoan, beq_false_of_ne hne₀]))

theorem RewriteBorrowShrList.preserves_freshLoan_of_ne {splits : List (Loan × Loan)} {ℓ : Loan} {Ω₁ Ω₂ : State}
    (hne : ∀ p ∈ splits, ℓ ≠ p.2)
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hfresh : Ω₁.FreshLoan ℓ) :
    Ω₂.FreshLoan ℓ := by
  induction hrew with
  | nil _ => exact hfresh
  | cons hstep _ ih =>
    exact ih (fun p hp => hne p (List.mem_cons_of_mem _ hp))
      (RewriteBorrowShr.preserves_freshLoan_of_ne (hne _ List.mem_cons_self) hstep hfresh)

theorem RewriteBorrowShr.eq_of_not_containsBorrowShrRes
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hno : ¬ Ω₂.containsBorrowShrRes ℓ₁) :
    Ω₁ = Ω₂ := by
  cases hrew with
  | refl => rfl
  | step _ _ hupd _ =>
    have hc := State.not_containsBorrowShrRes_of_lookup hno (State.lookup_of_update hupd)
    simp [Val.containsBorrowShrRes] at hc

theorem RewriteBorrowShr.comm_borrowShrStep
    {ℓ_s ℓ_r' ℓ_a ℓ_b : Loan} {τ_b : Ty} {Ω_a Ω_b Ω_c : State} {h_b : Hole}
    (hrew : RewriteBorrowShr ℓ_s ℓ_r' Ω_a Ω_b)
    (hlook_b : Ω_b.lookup h_b = some (.borrowShr ℓ_a τ_b))
    (hupd_b : Ω_b.update h_b (.borrowShr ℓ_b τ_b) = some Ω_c)
    (huniq_b : h_b.UniqueAbsIn Ω_b)
    (hne : ℓ_a ≠ ℓ_r') :
    ∃ Ω'_a,
      Ω_a.lookup h_b = some (.borrowShr ℓ_a τ_b) ∧
      Ω_a.update h_b (.borrowShr ℓ_b τ_b) = some Ω'_a ∧
      h_b.UniqueAbsIn Ω_a ∧
      RewriteBorrowShr ℓ_s ℓ_r' Ω'_a Ω_c := by
  induction hrew generalizing Ω_c with
  | refl => exact ⟨Ω_c, hlook_b, hupd_b, huniq_b, .refl Ω_c⟩
  | @step Ω₁ Ω₂ h_s τ_s _ hlook_s hupd_s huniq_s ih =>
    have hlook_s2 : Ω₂.lookup h_s = some (.borrowShr ℓ_r' τ_s) := State.lookup_of_update hupd_s
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_s2 (Val.isAtomic_borrowShr ℓ_r') hlook_b with
      ⟨vh, rfl⟩ | hdisj
    · have hl : (Val.borrowShr ℓ_a τ_b).lookup vh = some (.borrowShr ℓ_r' τ_s) := by
        rwa [State.lookup_append hlook_b] at hlook_s2
      obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ_a) hl
      injection heq with heq_l
      exact False.elim (hne heq_l.symm)
    · have hlook_1_b : Ω₁.lookup h_b = some (.borrowShr ℓ_a τ_b) := by
        rwa [State.lookup_of_update_disjoint hdisj hupd_s] at hlook_b
      obtain ⟨Ω'₁, hupd_1_b, _⟩ := State.update_lookup_self hlook_1_b (.borrowShr ℓ_b τ_b)
      obtain ⟨Ω'_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_s hupd_1_b
      rw [hupd_b] at hc₁; injection hc₁ with heq; subst heq
      have hupd_s_inv : Ω₂.update h_s (.borrowShr ℓ_s τ_s) = some Ω₁ := by
        rw [State.update_idem hupd_s]
        exact State.update_self_of_lookup_uniqueAbsIn huniq_s hlook_s
      have huniq_1_b : h_b.UniqueAbsIn Ω₁ := huniq_b.of_update hupd_s_inv
      obtain ⟨Ω'_a, hlook_a_b, hupd_a_b, huniq_a_b, hrew'⟩ :=
        ih hlook_1_b hupd_1_b huniq_1_b
      have hlook'_s : Ω'₁.lookup h_s = some (.borrowShr ℓ_s τ_s) := by
        rw [State.lookup_of_update_disjoint hdisj.symm hupd_1_b, hlook_s]
      have huniq'_s : h_s.UniqueAbsIn Ω'₁ := huniq_s.of_update hupd_1_b
      exact ⟨Ω'_a, hlook_a_b, hupd_a_b, huniq_a_b, .step hrew' hlook'_s hc₂ huniq'_s⟩

theorem RewriteBorrowShr.comm_rewriteBorrowShr
    {ℓ_s ℓ_r' ℓ_a ℓ_b : Loan} {Ω_a Ω_b Ω_c : State}
    (hrew₁ : RewriteBorrowShr ℓ_s ℓ_r' Ω_a Ω_b)
    (hrew₂ : RewriteBorrowShr ℓ_a ℓ_b Ω_b Ω_c)
    (hne : ℓ_a ≠ ℓ_r') :
    ∃ Ω'_a, RewriteBorrowShr ℓ_a ℓ_b Ω_a Ω'_a ∧ RewriteBorrowShr ℓ_s ℓ_r' Ω'_a Ω_c := by
  induction hrew₂ generalizing Ω_a with
  | refl => exact ⟨Ω_a, .refl Ω_a, hrew₁⟩
  | step _ hlook hupd huniq ih =>
    obtain ⟨Ω'_a_mid, hrew₂_mid, hrew₁_mid⟩ := ih hrew₁
    obtain ⟨Ω'_a, hlook', hupd', huniq', hrew₁'⟩ :=
      RewriteBorrowShr.comm_borrowShrStep hrew₁_mid hlook hupd huniq hne
    exact ⟨Ω'_a, .step hrew₂_mid hlook' hupd' huniq', hrew₁'⟩

theorem RewriteBorrowShrList.comm_head
    {splits : List (Loan × Loan)} {ℓ_s ℓ_r' : Loan} {Ω₁ Ω₂ Ω₃ : State}
    (hrew₁ : RewriteBorrowShr ℓ_s ℓ_r' Ω₁ Ω₂)
    (hrew₂ : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hne : ∀ p ∈ splits, p.1 ≠ ℓ_r') :
    ∃ Ω'₂, RewriteBorrowShrList splits Ω₁ Ω'₂ ∧ RewriteBorrowShr ℓ_s ℓ_r' Ω'₂ Ω₃ := by
  induction hrew₂ generalizing Ω₁ with
  | nil _ => exact ⟨Ω₁, .nil Ω₁, hrew₁⟩
  | cons hstep _ ih =>
    obtain ⟨Ω_mid, hstep', hrew₁_mid⟩ :=
      RewriteBorrowShr.comm_rewriteBorrowShr hrew₁ hstep (hne _ List.mem_cons_self)
    obtain ⟨Ω'₂, hrest', hrew₁'⟩ :=
      ih hrew₁_mid (fun p hp => hne p (List.mem_cons_of_mem _ hp))
    exact ⟨Ω'₂, .cons hstep' hrest', hrew₁'⟩

theorem RewriteBorrowShrList.extract_split
    {splits₁ splits₂ : List (Loan × Loan)} {ℓ_s ℓ_r' : Loan} {Ω₁ Ω₃ : State}
    (hrew : RewriteBorrowShrList (splits₁ ++ (ℓ_s, ℓ_r') :: splits₂) Ω₁ Ω₃)
    (hne : ∀ p ∈ splits₂, p.1 ≠ ℓ_r') :
    ∃ Ω₂, RewriteBorrowShrList (splits₁ ++ splits₂) Ω₁ Ω₂ ∧ RewriteBorrowShr ℓ_s ℓ_r' Ω₂ Ω₃ := by
  induction splits₁ generalizing Ω₁ with
  | nil =>
    cases hrew with
    | cons hstep hrest =>
      exact RewriteBorrowShrList.comm_head hstep hrest hne
  | cons hd tl ih =>
    cases hrew with
    | cons hstep hrest =>
      obtain ⟨Ω₂, hrest', hlast⟩ := ih hrest
      exact ⟨Ω₂, .cons hstep hrest', hlast⟩

theorem endSharedLoan_preserve_noLoanShrMut_disjoint
    {Ω_l Ω'_l : State} {h_s h_loan : Hole} {v_l v_s : Val} {ℓ_s ℓ' : Loan}
    (hdisj : h_loan.Disjoint h_s)
    (hnotAbs : h_s.insideAbs = Bool.false)
    (hlook_loan : Ω_l.lookup h_loan = some v_l)
    (hlook_s : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s))
    (hupd_s : Ω_l.update h_s v_s = some Ω'_l)
    (hne : ℓ' ≠ ℓ_s)
    (hno : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') :
    ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
      ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
  intro Ω'_c hupd_c'
  obtain ⟨Ω_c0, hupd_c0, _⟩ := State.update_lookup_self hlook_loan (.lit .unit)
  obtain ⟨hc0_ls, hc0_lm, hc0_bm⟩ := hno Ω_c0 hupd_c0
  obtain ⟨Ω_ce, hce_1, hce_2⟩ := State.update_comm_of_disjoint hdisj hupd_c0 hupd_s
  rw [hupd_c'] at hce_2; injection hce_2 with e; subst e
  have hlook_s_c0 : Ω_c0.lookup h_s = some (.loanShr ℓ_s v_s) := by
    rw [State.lookup_of_update_disjoint hdisj hupd_c0, hlook_s]
  have huniq_s0 := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_c0) hnotAbs
  have hls_iff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ')
    hlook_s_c0 hce_1 huniq_s0 (by simp [Val.countLoanShr, beq_false_of_ne hne])
  have hlm_iff := IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ').toHoleAdditive
    hlook_s_c0 hce_1 huniq_s0 (by simp [Val.countLoanMut])
  have hbm_iff := IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ').toHoleAdditive
    hlook_s_c0 hce_1 huniq_s0 (by simp [Val.countBorrowMut])
  rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hls_iff
  rw [isZeroOf_countLoanMut_iff, isZeroOf_countLoanMut_iff] at hlm_iff
  rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at hbm_iff
  exact ⟨hls_iff.mpr hc0_ls, hlm_iff.mpr hc0_lm, hbm_iff.mpr hc0_bm⟩

theorem Val.mem_allLoansShr_of_lookup {v w : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some (.loanShr ℓ w)) :
    ℓ ∈ v.allLoansShr := by
  rw [Val.mem_allLoansShr_iff]
  cases hc : v.containsLoanShr ℓ with
  | true => rfl
  | false =>
    have hfalse := Val.containsLoanShr_false_of_lookup hlook hc
    simp [Val.containsLoanShr] at hfalse

theorem SharedReborrowVal.splits_fst_sublist_allLoansShr
    {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) :
    (splits.map Prod.fst).Sublist v.allLoansShr := by
  induction hpart with
  | lit _ | borrowShr _ | sym _ _ _ _ => simp [Val.allLoansShr]
  | left _ _ ih | right _ _ ih => simpa [Val.allLoansShr] using ih
  | pair _ _ _ iha ihb =>
    simp only [List.map_append, Val.allLoansShr]
    exact iha.append ihb
  | loanShr_keep _ ih | loanShr_fresh _ ih =>
    simp only [Val.allLoansShr]
    exact List.Sublist.cons _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simp only [List.map_cons, Val.allLoansShr]
    exact List.Sublist.cons_cons _ ih

theorem SharedReborrowVal.containsLoanShr_imp
    {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)} {ℓ : Loan}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hc : v_k.containsLoanShr ℓ = Bool.true ∨ v_f.containsLoanShr ℓ = Bool.true)
    (hne : ∀ p ∈ splits, p.2 ≠ ℓ) :
    v.containsLoanShr ℓ = Bool.true := by
  induction hpart with
  | lit _ | borrowShr _ =>
    rcases hc with h | h <;> exact h
  | sym _ _ _ _ =>
    rcases hc with h | h
    · exact h
    · simp [Val.containsLoanShr] at h
  | left _ _ ih | right _ _ ih =>
    exact ih hc hne
  | pair _ _ _ iha ihb =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hc ⊢
    rcases hc with (ha | hb) | (ha | hb)
    · exact Or.inl (iha (Or.inl ha) (fun p hp => hne p (List.mem_append_left _ hp)))
    · exact Or.inr (ihb (Or.inl hb) (fun p hp => hne p (List.mem_append_right _ hp)))
    · exact Or.inl (iha (Or.inr ha) (fun p hp => hne p (List.mem_append_left _ hp)))
    · exact Or.inr (ihb (Or.inr hb) (fun p hp => hne p (List.mem_append_right _ hp)))
  | loanShr_keep _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hc ⊢
    rcases hc with (heq | hk) | hf
    · exact Or.inl heq
    · exact Or.inr (ih (Or.inl hk) hne)
    · exact Or.inr (ih (Or.inr hf) hne)
  | loanShr_fresh _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hc ⊢
    rcases hc with hk | (heq | hf)
    · exact Or.inr (ih (Or.inl hk) hne)
    · exact Or.inl heq
    · exact Or.inr (ih (Or.inr hf) hne)
  | loanShr_split_keep _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hc ⊢
    have hne_head : ℓ ≠ _ := Ne.symm (hne _ List.mem_cons_self)
    have hne_tail := fun p hp => hne p (List.mem_cons_of_mem _ hp)
    rcases hc with (heq | hk) | (heq_r | hf)
    · exact Or.inl heq
    · exact Or.inr (ih (Or.inl hk) hne_tail)
    · exact False.elim (hne_head (beq_iff_eq.mp heq_r))
    · exact Or.inr (ih (Or.inr hf) hne_tail)
  | loanShr_split_fresh _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hc ⊢
    have hne_head : ℓ ≠ _ := Ne.symm (hne _ List.mem_cons_self)
    have hne_tail := fun p hp => hne p (List.mem_cons_of_mem _ hp)
    rcases hc with (heq_r | hk) | (heq | hf)
    · exact False.elim (hne_head (beq_iff_eq.mp heq_r))
    · exact Or.inr (ih (Or.inl hk) hne_tail)
    · exact Or.inl heq
    · exact Or.inr (ih (Or.inr hf) hne_tail)

theorem SharedReborrowVal.containsLoanShr_false_of_ne
    {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)} {ℓ : Loan}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hv : v.containsLoanShr ℓ = Bool.false)
    (hne : ∀ p ∈ splits, p.2 ≠ ℓ) :
    v_k.containsLoanShr ℓ = Bool.false ∧ v_f.containsLoanShr ℓ = Bool.false := by
  refine ⟨?_, ?_⟩
  · cases hc : v_k.containsLoanShr ℓ with
    | false => rfl
    | true =>
      have ht := hpart.containsLoanShr_imp (Or.inl hc) hne
      rw [hv] at ht; cases ht
  · cases hc : v_f.containsLoanShr ℓ with
    | false => rfl
    | true =>
      have ht := hpart.containsLoanShr_imp (Or.inr hc) hne
      rw [hv] at ht; cases ht
theorem SharedReborrowVal.containsLoanMut_BorrowMut_false
    {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    v_k.containsLoanMut ℓ = Bool.false ∧ v_k.containsBorrowMut ℓ = Bool.false ∧
    v_f.containsLoanMut ℓ = Bool.false ∧ v_f.containsBorrowMut ℓ = Bool.false := by
  induction hpart with
  | lit _ | borrowShr _ =>
    simp [Val.containsLoanMut, Val.containsBorrowMut]
  | @sym w _ _ hplain _ _ _ =>
    have hw_no : w.containsLoan ℓ = Bool.false := Val.containsLoan_false_of_isPlainVal hplain ℓ
    have hlm : w.containsLoanMut ℓ = Bool.false := by
      cases hc : w.containsLoanMut ℓ with
      | false => rfl
      | true => have h := Val.containsLoan_of_containsLoanMut hc; rw [hw_no] at h; cases h
    have hbm : w.containsBorrowMut ℓ = Bool.false := by
      cases hc : w.containsBorrowMut ℓ with
      | false => rfl
      | true => have h := Val.containsLoan_of_containsBorrowMut hc; rw [hw_no] at h; cases h
    exact ⟨hlm, hbm, rfl, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.containsLoanMut, Val.containsBorrowMut] using ih
  | pair _ _ _ iha ihb =>
    simp [Val.containsLoanMut, Val.containsBorrowMut, iha.1, iha.2.1, iha.2.2.1, iha.2.2.2,
      ihb.1, ihb.2.1, ihb.2.2.1, ihb.2.2.2]

theorem Val.containsLoan_false_of_parts {v : Val} {ℓ : Loan}
    (hlm : v.containsLoanMut ℓ = Bool.false)
    (hbm : v.containsBorrowMut ℓ = Bool.false)
    (hls : v.containsLoanShr ℓ = Bool.false)
    (hbs : v.containsBorrowShrRes ℓ = Bool.false) :
    v.containsLoan ℓ = Bool.false := by
  cases hc : v.containsLoan ℓ with
  | false => rfl
  | true =>
    rcases Val.containsLoan_iff_or.mp hc with h | h | h | h
    · rw [hlm] at h; cases h
    · rw [hbm] at h; cases h
    · rw [hls] at h; cases h
    · rw [hbs] at h; cases h

theorem SharedReborrowVal.containsLoan_false_of_ne
    {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)} {ℓ : Loan}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hv : v.containsLoan ℓ = Bool.false)
    (hne : ∀ p ∈ splits, p.2 ≠ ℓ) :
    v_k.containsLoan ℓ = Bool.false ∧ v_f.containsLoan ℓ = Bool.false := by
  have hv_ls : v.containsLoanShr ℓ = Bool.false := by
    cases hc : v.containsLoanShr ℓ with
    | false => rfl
    | true => have h := Val.containsLoan_of_containsLoanShr hc; rw [hv] at h; cases h
  have hv_bs : v.containsBorrowShrRes ℓ = Bool.false := by
    cases hc : v.containsBorrowShrRes ℓ with
    | false => rfl
    | true => have h := Val.containsLoan_of_containsBorrowShrRes hc; rw [hv] at h; cases h
  have ⟨hk_ls, hf_ls⟩ := hpart.containsLoanShr_false_of_ne hv_ls hne
  have hbs_eq := (hpart.containsBorrowShrRes_eq ℓ).symm
  rw [hv_bs] at hbs_eq
  simp only [Bool.or_eq_false_iff] at hbs_eq
  have ⟨hk_lm, hk_bm, hf_lm, hf_bm⟩ := hpart.containsLoanMut_BorrowMut_false ℓ
  exact ⟨Val.containsLoan_false_of_parts hk_lm hk_bm hk_ls hbs_eq.1,
    Val.containsLoan_false_of_parts hf_lm hf_bm hf_ls hbs_eq.2⟩

theorem SharedReborrowVal.endSharedLoan_keep {Ω : State} {v v_k v_f v_k' : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    {vh_k : ValHole} {ℓ : Loan} {w_k : Val}
    (hlook_k : v_k.lookup vh_k = some (.loanShr ℓ w_k))
    (hupd_k : v_k.update vh_k w_k = some v_k') :
    (∃ vh_v w v',
      v.lookup vh_v = some (.loanShr ℓ w) ∧
      v.update vh_v w = some v' ∧
      SharedReborrowVal Ω v' v_k' v_f splits ∧
      v'.allLoansShr.Sublist v.allLoansShr ∧
      (v.allLoansShr.Nodup → ℓ ∉ v'.allLoansShr)) ∨
    (∃ ℓ_a splits₁ splits₂,
      splits = splits₁ ++ (ℓ_a, ℓ) :: splits₂ ∧
      SharedReborrowVal Ω v v_k' v_f (splits₁ ++ splits₂)) ∨
    (∃ ℓ_r' v_f_pre splits₁ splits₂,
      splits = splits₁ ++ (ℓ, ℓ_r') :: splits₂ ∧
      SharedReborrowVal Ω v v_k' v_f_pre (splits₁ ++ splits₂) ∧
      ℓ ∈ v.allLoansShr ∧
      ℓ ∈ v_f_pre.allLoansShr ∧
      (∀ σ, v_f_pre.containsSym σ = v_f.containsSym σ) ∧
      (v.allLoansShr.Nodup → (∀ p ∈ splits, p.2 ≠ ℓ) →
        v_k'.containsLoanShr ℓ = Bool.false ∧ v_f.containsLoanShr ℓ = Bool.false) ∧
      (v_f.containsLoan ℓ = Bool.false → v_f_pre.substLoan ℓ_r' ℓ = v_f)) := by
  induction hpart generalizing vh_k v_k' with
  | lit l =>
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_k; cases heq
  | borrowShr ℓ' =>
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ') hlook_k; cases heq
  | sym hplain _ _ _ =>
    have hp := Val.isPlainVal_of_lookup hplain hlook_k; simp [Val.isPlainVal] at hp
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_k
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp [Val.lookup] at hlook_k
      rw [Val.update_prepend] at hupd_k
      rcases Option.map_eq_some_iff.mp hupd_k with ⟨v'_k, hv_upd, rfl⟩
      rcases ih hlook_k hv_upd with
        ⟨vh_v, w, v', hlook, hupd, hpart', hsub, hnotMem⟩ |
        ⟨ℓ_a, splits₁, splits₂, hsp, hpart'⟩ |
        ⟨ℓ_r', v_f_pre, splits₁, splits₂, hsp, hpart', hmem, hmem_pre, hsym, hnoShr, hsubst⟩
      · refine Or.inl ⟨Hole.ValHole.prepend .left vh_v, w, .left v' τ, ?_, ?_, .left τ hpart', hsub, hnotMem⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
        · rw [Val.update_prepend]; simp [hupd]
      · exact Or.inr (Or.inl ⟨ℓ_a, splits₁, splits₂, hsp, .left τ hpart'⟩)
      · refine Or.inr (Or.inr ⟨ℓ_r', .left v_f_pre τ, splits₁, splits₂, hsp, .left τ hpart', hmem, hmem_pre,
          fun σ => hsym σ, hnoShr, fun hno => ?_⟩)
        simp only [Val.containsLoan] at hno
        simp [Val.substLoan, hsubst hno]
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_k
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp [Val.lookup] at hlook_k
      rw [Val.update_prepend] at hupd_k
      rcases Option.map_eq_some_iff.mp hupd_k with ⟨v'_k, hv_upd, rfl⟩
      rcases ih hlook_k hv_upd with
        ⟨vh_v, w, v', hlook, hupd, hpart', hsub, hnotMem⟩ |
        ⟨ℓ_a, splits₁, splits₂, hsp, hpart'⟩ |
        ⟨ℓ_r', v_f_pre, splits₁, splits₂, hsp, hpart', hmem, hmem_pre, hsym, hnoShr, hsubst⟩
      · refine Or.inl ⟨Hole.ValHole.prepend .right vh_v, w, .right v' τ, ?_, ?_, .right τ hpart', hsub, hnotMem⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
        · rw [Val.update_prepend]; simp [hupd]
      · exact Or.inr (Or.inl ⟨ℓ_a, splits₁, splits₂, hsp, .right τ hpart'⟩)
      · refine Or.inr (Or.inr ⟨ℓ_r', .right v_f_pre τ, splits₁, splits₂, hsp, .right τ hpart', hmem, hmem_pre,
          fun σ => hsym σ, hnoShr, fun hno => ?_⟩)
        simp only [Val.containsLoan] at hno
        simp [Val.substLoan, hsubst hno]
  | @pair a a_k a_f b b_k b_f sa sb ha hb hdisj iha ihb =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_k
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp [Val.lookup] at hlook_k
      · rw [Val.update_prepend] at hupd_k
        rcases Option.map_eq_some_iff.mp hupd_k with ⟨a'_k, ha_upd, rfl⟩
        rcases iha hlook_k ha_upd with
          ⟨vh_v, w, a', hlook, hupd, hpart', hsub, hnotMem⟩ |
          ⟨ℓ_a, splits₁, splits₂, hsp, hpart'⟩ |
          ⟨ℓ_r', a_f_pre, splits₁, splits₂, hsp, hpart', hmem, hmem_pre, hsym, hnoShr, hsubst⟩
        · refine Or.inl ⟨Hole.ValHole.prepend .fst vh_v, w, .pair a' b, ?_, ?_,
            .pair hpart' hb hdisj, hsub.append (List.Sublist.refl _), ?_⟩
          · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
          · rw [Val.update_prepend]; simp [hupd]
          · intro hnodup
            simp only [Val.allLoansShr, List.nodup_append] at hnodup
            have hmem_a : ℓ ∈ a.allLoansShr := Val.mem_allLoansShr_of_lookup hlook
            simp only [Val.allLoansShr, List.mem_append, not_or]
            exact ⟨hnotMem hnodup.1, fun hmem_b => hnodup.2.2 ℓ hmem_a ℓ hmem_b rfl⟩
        · refine Or.inr (Or.inl ⟨ℓ_a, splits₁, splits₂ ++ sb, by simp [hsp], ?_⟩)
          simpa [List.append_assoc] using SharedReborrowVal.pair hpart' hb hdisj
        · have hdisj' : ∀ σ, a_f_pre.containsSym σ = Bool.false ∨ b_f.containsSym σ = Bool.false := by
            intro σ; rw [hsym σ]; exact hdisj σ
          refine Or.inr (Or.inr ⟨ℓ_r', .pair a_f_pre b_f, splits₁, splits₂ ++ sb,
            by simp [hsp], by simpa [List.append_assoc] using SharedReborrowVal.pair hpart' hb hdisj',
            by simp [Val.allLoansShr, hmem], by simp [Val.allLoansShr, hmem_pre],
            fun σ => by simp [Val.containsSym, hsym σ], ?_, ?_⟩)
          · intro hnodup hne
            simp only [Val.allLoansShr, List.nodup_append] at hnodup
            have ⟨ha'_k, ha_f⟩ := hnoShr hnodup.1 (fun p hp => hne p (List.mem_append_left _ hp))
            have hb_not : ℓ ∉ b.allLoansShr := fun hmb => hnodup.2.2 ℓ hmem ℓ hmb rfl
            have hb_ls : b.containsLoanShr ℓ = Bool.false :=
              Bool.eq_false_iff.mpr (fun hc => hb_not (Val.mem_allLoansShr_iff.mpr hc))
            have ⟨hb_k, hb_f⟩ := hb.containsLoanShr_false_of_ne hb_ls
              (fun p hp => hne p (List.mem_append_right _ hp))
            simp [Val.containsLoanShr, ha'_k, ha_f, hb_k, hb_f]
          · intro hno
            simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
            simp [Val.substLoan, hsubst hno.1, Val.substLoan_eq_self_of_containsLoan_false hno.2]
      · rw [Val.update_prepend] at hupd_k
        rcases Option.map_eq_some_iff.mp hupd_k with ⟨b'_k, hb_upd, rfl⟩
        rcases ihb hlook_k hb_upd with
          ⟨vh_v, w, b', hlook, hupd, hpart', hsub, hnotMem⟩ |
          ⟨ℓ_a, splits₁, splits₂, hsp, hpart'⟩ |
          ⟨ℓ_r', b_f_pre, splits₁, splits₂, hsp, hpart', hmem, hmem_pre, hsym, hnoShr, hsubst⟩
        · refine Or.inl ⟨Hole.ValHole.prepend .snd vh_v, w, .pair a b', ?_, ?_,
            .pair ha hpart' hdisj, (List.Sublist.refl _).append hsub, ?_⟩
          · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
          · rw [Val.update_prepend]; simp [hupd]
          · intro hnodup
            simp only [Val.allLoansShr, List.nodup_append] at hnodup
            have hmem_b : ℓ ∈ b.allLoansShr := Val.mem_allLoansShr_of_lookup hlook
            simp only [Val.allLoansShr, List.mem_append, not_or]
            exact ⟨fun hmem_a => hnodup.2.2 ℓ hmem_a ℓ hmem_b rfl, hnotMem hnodup.2.1⟩
        · refine Or.inr (Or.inl ⟨ℓ_a, sa ++ splits₁, splits₂, by simp [hsp, List.append_assoc], ?_⟩)
          simpa [List.append_assoc] using SharedReborrowVal.pair ha hpart' hdisj
        · have hdisj' : ∀ σ, a_f.containsSym σ = Bool.false ∨ b_f_pre.containsSym σ = Bool.false := by
            intro σ; rw [hsym σ]; exact hdisj σ
          refine Or.inr (Or.inr ⟨ℓ_r', .pair a_f b_f_pre, sa ++ splits₁, splits₂,
            by simp [hsp, List.append_assoc], by simpa [List.append_assoc] using SharedReborrowVal.pair ha hpart' hdisj',
            by simp [Val.allLoansShr, hmem], by simp [Val.allLoansShr, hmem_pre],
            fun σ => by simp [Val.containsSym, hsym σ], ?_, ?_⟩)
          · intro hnodup hne
            simp only [Val.allLoansShr, List.nodup_append] at hnodup
            have ⟨hb'_k, hb_f⟩ := hnoShr hnodup.2.1 (fun p hp => hne p (List.mem_append_right _ hp))
            have ha_not : ℓ ∉ a.allLoansShr := fun hma => hnodup.2.2 ℓ hma ℓ hmem rfl
            have ha_ls : a.containsLoanShr ℓ = Bool.false :=
              Bool.eq_false_iff.mpr (fun hc => ha_not (Val.mem_allLoansShr_iff.mpr hc))
            have ⟨ha_k, ha_f⟩ := ha.containsLoanShr_false_of_ne ha_ls
              (fun p hp => hne p (List.mem_append_left _ hp))
            simp [Val.containsLoanShr, ha_k, ha_f, hb'_k, hb_f]
          · intro hno
            simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
            simp [Val.substLoan, Val.substLoan_eq_self_of_containsLoan_false hno.1, hsubst hno.2]
  | @loanShr_keep ℓ₀ v₀ v₀_k v₀_f splits₀ hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_k
      rcases hlook_k with ⟨rfl, rfl⟩
      simp only [Val.update, Option.some.injEq] at hupd_k
      subst hupd_k
      refine Or.inl ⟨.here, v₀, v₀, rfl, rfl, hinner, List.Sublist.cons ℓ₀ (List.Sublist.refl _), ?_⟩
      intro hnodup
      exact (List.nodup_cons.mp hnodup).1
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp [Val.lookup] at hlook_k
      rw [Val.update_prepend] at hupd_k
      rcases Option.map_eq_some_iff.mp hupd_k with ⟨v'_k, hv_upd, rfl⟩
      rcases ih hlook_k hv_upd with
        ⟨vh_v, w, v', hlook, hupd, hpart', hsub, hnotMem⟩ |
        ⟨ℓ_a, splits₁, splits₂, hsp, hpart'⟩ |
        ⟨ℓ_r', v_f_pre, splits₁, splits₂, hsp, hpart', hmem, hmem_pre, hsym, hnoShr, hsubst⟩
      · refine Or.inl ⟨Hole.ValHole.prepend .loanShr vh_v, w, .loanShr ℓ₀ v', ?_, ?_,
          .loanShr_keep hpart', List.Sublist.cons_cons ℓ₀ hsub, ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
        · rw [Val.update_prepend]; simp [hupd]
        · intro hnodup
          obtain ⟨hn_head, hn_tail⟩ := List.nodup_cons.mp hnodup
          have hmem₀ : ℓ ∈ v₀.allLoansShr := Val.mem_allLoansShr_of_lookup hlook
          simp only [Val.allLoansShr, List.mem_cons, not_or]
          exact ⟨fun heq => hn_head (heq ▸ hmem₀), hnotMem hn_tail⟩
      · exact Or.inr (Or.inl ⟨ℓ_a, splits₁, splits₂, hsp, .loanShr_keep hpart'⟩)
      · refine Or.inr (Or.inr ⟨ℓ_r', v_f_pre, splits₁, splits₂, hsp, .loanShr_keep hpart',
          List.mem_cons_of_mem _ hmem, hmem_pre, hsym, ?_, hsubst⟩)
        intro hnodup hne
        obtain ⟨hn_head, hn_tail⟩ := List.nodup_cons.mp hnodup
        have hne₀ : ℓ ≠ ℓ₀ := fun heq => hn_head (heq ▸ hmem)
        have ⟨hk', hf'⟩ := hnoShr hn_tail hne
        exact ⟨by simp [Val.containsLoanShr, beq_false_of_ne hne₀, hk'], hf'⟩
  | @loanShr_fresh ℓ₀ v₀ v₀_k v₀_f splits₀ _ ih =>
    rcases ih hlook_k hupd_k with
      ⟨vh_v, w, v', hlook, hupd, hpart', hsub, hnotMem⟩ |
      ⟨ℓ_a, splits₁, splits₂, hsp, hpart'⟩ |
      ⟨ℓ_r', v_f_pre, splits₁, splits₂, hsp, hpart', hmem, hmem_pre, hsym, hnoShr, hsubst⟩
    · refine Or.inl ⟨Hole.ValHole.prepend .loanShr vh_v, w, .loanShr ℓ₀ v', ?_, ?_,
        .loanShr_fresh hpart', List.Sublist.cons_cons ℓ₀ hsub, ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
      · rw [Val.update_prepend]; simp [hupd]
      · intro hnodup
        obtain ⟨hn_head, hn_tail⟩ := List.nodup_cons.mp hnodup
        have hmem₀ : ℓ ∈ v₀.allLoansShr := Val.mem_allLoansShr_of_lookup hlook
        simp only [Val.allLoansShr, List.mem_cons, not_or]
        exact ⟨fun heq => hn_head (heq ▸ hmem₀), hnotMem hn_tail⟩
    · exact Or.inr (Or.inl ⟨ℓ_a, splits₁, splits₂, hsp, .loanShr_fresh hpart'⟩)
    · refine Or.inr (Or.inr ⟨ℓ_r', .loanShr ℓ₀ v_f_pre, splits₁, splits₂, hsp,
        .loanShr_fresh hpart', List.mem_cons_of_mem _ hmem, List.mem_cons_of_mem _ hmem_pre,
        fun σ => by simp [Val.containsSym, hsym σ], ?_, ?_⟩)
      · intro hnodup hne
        obtain ⟨hn_head, hn_tail⟩ := List.nodup_cons.mp hnodup
        have hne₀ : ℓ ≠ ℓ₀ := fun heq => hn_head (heq ▸ hmem)
        have ⟨hk', hf'⟩ := hnoShr hn_tail hne
        exact ⟨hk', by simp [Val.containsLoanShr, beq_false_of_ne hne₀, hf']⟩
      · intro hno
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
        have hne₀ : (ℓ₀ == ℓ) = Bool.false :=
          beq_false_of_ne (fun heq => by subst heq; simp at hno)
        simp [Val.substLoan, hne₀, hsubst hno.2]
  | @loanShr_split_keep ℓ_a ℓ_r v₀ v₀_k v₀_f splits₀ hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_k
      rcases hlook_k with ⟨rfl, rfl⟩
      simp only [Val.update, Option.some.injEq] at hupd_k
      subst hupd_k
      refine Or.inr (Or.inr ⟨ℓ_r, .loanShr ℓ_a v₀_f, [], splits₀, rfl,
        .loanShr_fresh hinner, List.mem_cons_self, List.mem_cons_self,
        fun _ => rfl, ?_, ?_⟩)
      · intro hnodup hne
        obtain ⟨hn_head, _⟩ := List.nodup_cons.mp hnodup
        have hv₀_ls : v₀.containsLoanShr ℓ_a = Bool.false :=
          Bool.eq_false_iff.mpr (fun hc => hn_head (Val.mem_allLoansShr_iff.mpr hc))
        have ⟨hk, hf⟩ := hinner.containsLoanShr_false_of_ne hv₀_ls
          (fun p hp => hne p (List.mem_cons_of_mem _ hp))
        have hne_r : ℓ_a ≠ ℓ_r := Ne.symm (hne (ℓ_a, ℓ_r) List.mem_cons_self)
        exact ⟨hk, by simp [Val.containsLoanShr, beq_false_of_ne hne_r, hf]⟩
      · intro hno
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
        simp [Val.substLoan, Val.substLoan_eq_self_of_containsLoan_false hno.2]
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp [Val.lookup] at hlook_k
      rw [Val.update_prepend] at hupd_k
      rcases Option.map_eq_some_iff.mp hupd_k with ⟨v'_k, hv_upd, rfl⟩
      rcases ih hlook_k hv_upd with
        ⟨vh_v, w, v', hlook, hupd, hpart', hsub, hnotMem⟩ |
        ⟨ℓ_a', splits₁, splits₂, hsp, hpart'⟩ |
        ⟨ℓ_r', v_f_pre, splits₁, splits₂, hsp, hpart', hmem, hmem_pre, hsym, hnoShr, hsubst⟩
      · refine Or.inl ⟨Hole.ValHole.prepend .loanShr vh_v, w, .loanShr ℓ_a v', ?_, ?_,
          .loanShr_split_keep hpart', List.Sublist.cons_cons ℓ_a hsub, ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
        · rw [Val.update_prepend]; simp [hupd]
        · intro hnodup
          obtain ⟨hn_head, hn_tail⟩ := List.nodup_cons.mp hnodup
          have hmem₀ : ℓ ∈ v₀.allLoansShr := Val.mem_allLoansShr_of_lookup hlook
          simp only [Val.allLoansShr, List.mem_cons, not_or]
          exact ⟨fun heq => hn_head (heq ▸ hmem₀), hnotMem hn_tail⟩
      · exact Or.inr (Or.inl ⟨ℓ_a', (ℓ_a, ℓ_r) :: splits₁, splits₂, by simp [hsp],
          .loanShr_split_keep hpart'⟩)
      · refine Or.inr (Or.inr ⟨ℓ_r', .loanShr ℓ_r v_f_pre, (ℓ_a, ℓ_r) :: splits₁, splits₂,
          by simp [hsp], .loanShr_split_keep hpart',
          List.mem_cons_of_mem _ hmem, List.mem_cons_of_mem _ hmem_pre,
          fun σ => by simp [Val.containsSym, hsym σ], ?_, ?_⟩)
        · intro hnodup hne
          obtain ⟨hn_head, hn_tail⟩ := List.nodup_cons.mp hnodup
          have hne_a : ℓ ≠ ℓ_a := fun heq => hn_head (heq ▸ hmem)
          have hne_r : ℓ ≠ ℓ_r := Ne.symm (hne (ℓ_a, ℓ_r) List.mem_cons_self)
          have ⟨hk', hf'⟩ := hnoShr hn_tail (fun p hp => hne p (List.mem_cons_of_mem _ hp))
          exact ⟨by simp [Val.containsLoanShr, beq_false_of_ne hne_a, hk'],
            by simp [Val.containsLoanShr, beq_false_of_ne hne_r, hf']⟩
        · intro hno
          simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
          have hne_r : (ℓ_r == ℓ) = Bool.false :=
            beq_false_of_ne (fun heq => by subst heq; simp at hno)
          simp [Val.substLoan, hne_r, hsubst hno.2]
  | @loanShr_split_fresh ℓ_a ℓ_r v₀ v₀_k v₀_f splits₀ hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_k
      rcases hlook_k with ⟨rfl, rfl⟩
      simp only [Val.update, Option.some.injEq] at hupd_k
      subst hupd_k
      exact Or.inr (Or.inl ⟨ℓ_a, [], splits₀, rfl, .loanShr_fresh hinner⟩)
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp [Val.lookup] at hlook_k
      rw [Val.update_prepend] at hupd_k
      rcases Option.map_eq_some_iff.mp hupd_k with ⟨v'_k, hv_upd, rfl⟩
      rcases ih hlook_k hv_upd with
        ⟨vh_v, w, v', hlook, hupd, hpart', hsub, hnotMem⟩ |
        ⟨ℓ_a', splits₁, splits₂, hsp, hpart'⟩ |
        ⟨ℓ_r', v_f_pre, splits₁, splits₂, hsp, hpart', hmem, hmem_pre, hsym, hnoShr, hsubst⟩
      · refine Or.inl ⟨Hole.ValHole.prepend .loanShr vh_v, w, .loanShr ℓ_a v', ?_, ?_,
          .loanShr_split_fresh hpart', List.Sublist.cons_cons ℓ_a hsub, ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
        · rw [Val.update_prepend]; simp [hupd]
        · intro hnodup
          obtain ⟨hn_head, hn_tail⟩ := List.nodup_cons.mp hnodup
          have hmem₀ : ℓ ∈ v₀.allLoansShr := Val.mem_allLoansShr_of_lookup hlook
          simp only [Val.allLoansShr, List.mem_cons, not_or]
          exact ⟨fun heq => hn_head (heq ▸ hmem₀), hnotMem hn_tail⟩
      · exact Or.inr (Or.inl ⟨ℓ_a', (ℓ_a, ℓ_r) :: splits₁, splits₂, by simp [hsp],
          .loanShr_split_fresh hpart'⟩)
      · refine Or.inr (Or.inr ⟨ℓ_r', .loanShr ℓ_a v_f_pre, (ℓ_a, ℓ_r) :: splits₁, splits₂,
          by simp [hsp], .loanShr_split_fresh hpart',
          List.mem_cons_of_mem _ hmem, List.mem_cons_of_mem _ hmem_pre,
          fun σ => by simp [Val.containsSym, hsym σ], ?_, ?_⟩)
        · intro hnodup hne
          obtain ⟨hn_head, hn_tail⟩ := List.nodup_cons.mp hnodup
          have hne_a : ℓ ≠ ℓ_a := fun heq => hn_head (heq ▸ hmem)
          have hne_r : ℓ ≠ ℓ_r := Ne.symm (hne (ℓ_a, ℓ_r) List.mem_cons_self)
          have ⟨hk', hf'⟩ := hnoShr hn_tail (fun p hp => hne p (List.mem_cons_of_mem _ hp))
          exact ⟨by simp [Val.containsLoanShr, beq_false_of_ne hne_r, hk'],
            by simp [Val.containsLoanShr, beq_false_of_ne hne_a, hf']⟩
        · intro hno
          simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
          have hne_a : (ℓ_a == ℓ) = Bool.false :=
            beq_false_of_ne (fun heq => by subst heq; simp at hno)
          simp [Val.substLoan, hne_a, hsubst hno.2]

theorem SharedReborrowVal.endSharedLoan_fresh {Ω : State} {v v_k v_f v_f' : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    {vh_f : ValHole} {ℓ : Loan} {w_f : Val}
    (hlook_f : v_f.lookup vh_f = some (.loanShr ℓ w_f))
    (hupd_f : v_f.update vh_f w_f = some v_f') :
    (∀ σ, v_f'.containsSym σ = v_f.containsSym σ) ∧
    ((∃ vh_v w v',
      v.lookup vh_v = some (.loanShr ℓ w) ∧
      v.update vh_v w = some v' ∧
      SharedReborrowVal Ω v' v_k v_f' splits ∧
      v'.allLoansShr.Sublist v.allLoansShr ∧
      (v.allLoansShr.Nodup → ℓ ∉ v'.allLoansShr)) ∨
    (∃ ℓ_a splits₁ splits₂,
      splits = splits₁ ++ (ℓ_a, ℓ) :: splits₂ ∧
      SharedReborrowVal Ω v v_k v_f' (splits₁ ++ splits₂)) ∨
    (∃ ℓ_r' v_k_pre splits₁ splits₂,
      splits = splits₁ ++ (ℓ, ℓ_r') :: splits₂ ∧
      SharedReborrowVal Ω v v_k_pre v_f' (splits₁ ++ splits₂) ∧
      ℓ ∈ v.allLoansShr ∧
      ℓ ∈ v_k_pre.allLoansShr ∧
      (v.allLoansShr.Nodup → (∀ p ∈ splits, p.2 ≠ ℓ) →
        v_k.containsLoanShr ℓ = Bool.false ∧ v_f'.containsLoanShr ℓ = Bool.false) ∧
      (v_k.containsLoan ℓ = Bool.false → v_k_pre.substLoan ℓ_r' ℓ = v_k))) := by
  induction hpart generalizing vh_f v_f' with
  | lit l =>
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_f; cases heq
  | borrowShr ℓ' =>
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ') hlook_f; cases heq
  | sym hplain _ _ _ =>
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym _ _) hlook_f; cases heq
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_f
    · rw [Val.lookup_prepend] at hlook_f
      cases δ₀ <;> simp [Val.lookup] at hlook_f
      rw [Val.update_prepend] at hupd_f
      rcases Option.map_eq_some_iff.mp hupd_f with ⟨v'_f, hv_upd, rfl⟩
      obtain ⟨hsym, hcases⟩ := ih hlook_f hv_upd
      refine ⟨fun σ => by simp [Val.containsSym, hsym σ], ?_⟩
      rcases hcases with
        ⟨vh_v, w, v', hlook, hupd, hpart', hsub, hnotMem⟩ |
        ⟨ℓ_a, splits₁, splits₂, hsp, hpart'⟩ |
        ⟨ℓ_r', v_k_pre, splits₁, splits₂, hsp, hpart', hmem, hmem_pre, hnoShr, hsubst⟩
      · refine Or.inl ⟨Hole.ValHole.prepend .left vh_v, w, .left v' τ, ?_, ?_, .left τ hpart', hsub, hnotMem⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
        · rw [Val.update_prepend]; simp [hupd]
      · exact Or.inr (Or.inl ⟨ℓ_a, splits₁, splits₂, hsp, .left τ hpart'⟩)
      · refine Or.inr (Or.inr ⟨ℓ_r', .left v_k_pre τ, splits₁, splits₂, hsp, .left τ hpart', hmem, hmem_pre,
          hnoShr, fun hno => ?_⟩)
        simp only [Val.containsLoan] at hno
        simp [Val.substLoan, hsubst hno]
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_f
    · rw [Val.lookup_prepend] at hlook_f
      cases δ₀ <;> simp [Val.lookup] at hlook_f
      rw [Val.update_prepend] at hupd_f
      rcases Option.map_eq_some_iff.mp hupd_f with ⟨v'_f, hv_upd, rfl⟩
      obtain ⟨hsym, hcases⟩ := ih hlook_f hv_upd
      refine ⟨fun σ => by simp [Val.containsSym, hsym σ], ?_⟩
      rcases hcases with
        ⟨vh_v, w, v', hlook, hupd, hpart', hsub, hnotMem⟩ |
        ⟨ℓ_a, splits₁, splits₂, hsp, hpart'⟩ |
        ⟨ℓ_r', v_k_pre, splits₁, splits₂, hsp, hpart', hmem, hmem_pre, hnoShr, hsubst⟩
      · refine Or.inl ⟨Hole.ValHole.prepend .right vh_v, w, .right v' τ, ?_, ?_, .right τ hpart', hsub, hnotMem⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
        · rw [Val.update_prepend]; simp [hupd]
      · exact Or.inr (Or.inl ⟨ℓ_a, splits₁, splits₂, hsp, .right τ hpart'⟩)
      · refine Or.inr (Or.inr ⟨ℓ_r', .right v_k_pre τ, splits₁, splits₂, hsp, .right τ hpart', hmem, hmem_pre,
          hnoShr, fun hno => ?_⟩)
        simp only [Val.containsLoan] at hno
        simp [Val.substLoan, hsubst hno]
  | @pair a a_k a_f b b_k b_f sa sb ha hb hdisj iha ihb =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_f
    · rw [Val.lookup_prepend] at hlook_f
      cases δ₀ <;> simp [Val.lookup] at hlook_f
      · rw [Val.update_prepend] at hupd_f
        rcases Option.map_eq_some_iff.mp hupd_f with ⟨a'_f, ha_upd, rfl⟩
        obtain ⟨hsym, hcases⟩ := iha hlook_f ha_upd
        have hdisj' : ∀ σ, a'_f.containsSym σ = Bool.false ∨ b_f.containsSym σ = Bool.false := by
          intro σ; rw [hsym σ]; exact hdisj σ
        refine ⟨fun σ => by simp [Val.containsSym, hsym σ], ?_⟩
        rcases hcases with
          ⟨vh_v, w, a', hlook, hupd, hpart', hsub, hnotMem⟩ |
          ⟨ℓ_a, splits₁, splits₂, hsp, hpart'⟩ |
          ⟨ℓ_r', a_k_pre, splits₁, splits₂, hsp, hpart', hmem, hmem_pre, hnoShr, hsubst⟩
        · refine Or.inl ⟨Hole.ValHole.prepend .fst vh_v, w, .pair a' b, ?_, ?_,
            .pair hpart' hb hdisj', hsub.append (List.Sublist.refl _), ?_⟩
          · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
          · rw [Val.update_prepend]; simp [hupd]
          · intro hnodup
            simp only [Val.allLoansShr, List.nodup_append] at hnodup
            have hmem_a : ℓ ∈ a.allLoansShr := Val.mem_allLoansShr_of_lookup hlook
            simp only [Val.allLoansShr, List.mem_append, not_or]
            exact ⟨hnotMem hnodup.1, fun hmem_b => hnodup.2.2 ℓ hmem_a ℓ hmem_b rfl⟩
        · refine Or.inr (Or.inl ⟨ℓ_a, splits₁, splits₂ ++ sb, by simp [hsp], ?_⟩)
          simpa [List.append_assoc] using SharedReborrowVal.pair hpart' hb hdisj'
        · refine Or.inr (Or.inr ⟨ℓ_r', .pair a_k_pre b_k, splits₁, splits₂ ++ sb,
            by simp [hsp], by simpa [List.append_assoc] using SharedReborrowVal.pair hpart' hb hdisj',
            by simp [Val.allLoansShr, hmem], by simp [Val.allLoansShr, hmem_pre], ?_, ?_⟩)
          · intro hnodup hne
            simp only [Val.allLoansShr, List.nodup_append] at hnodup
            have ⟨ha_k, ha'_f⟩ := hnoShr hnodup.1 (fun p hp => hne p (List.mem_append_left _ hp))
            have hb_not : ℓ ∉ b.allLoansShr := fun hmb => hnodup.2.2 ℓ hmem ℓ hmb rfl
            have hb_ls : b.containsLoanShr ℓ = Bool.false :=
              Bool.eq_false_iff.mpr (fun hc => hb_not (Val.mem_allLoansShr_iff.mpr hc))
            have ⟨hb_k, hb_f⟩ := hb.containsLoanShr_false_of_ne hb_ls
              (fun p hp => hne p (List.mem_append_right _ hp))
            simp [Val.containsLoanShr, ha_k, ha'_f, hb_k, hb_f]
          · intro hno
            simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
            simp [Val.substLoan, hsubst hno.1, Val.substLoan_eq_self_of_containsLoan_false hno.2]
      · rw [Val.update_prepend] at hupd_f
        rcases Option.map_eq_some_iff.mp hupd_f with ⟨b'_f, hb_upd, rfl⟩
        obtain ⟨hsym, hcases⟩ := ihb hlook_f hb_upd
        have hdisj' : ∀ σ, a_f.containsSym σ = Bool.false ∨ b'_f.containsSym σ = Bool.false := by
          intro σ; rw [hsym σ]; exact hdisj σ
        refine ⟨fun σ => by simp [Val.containsSym, hsym σ], ?_⟩
        rcases hcases with
          ⟨vh_v, w, b', hlook, hupd, hpart', hsub, hnotMem⟩ |
          ⟨ℓ_a, splits₁, splits₂, hsp, hpart'⟩ |
          ⟨ℓ_r', b_k_pre, splits₁, splits₂, hsp, hpart', hmem, hmem_pre, hnoShr, hsubst⟩
        · refine Or.inl ⟨Hole.ValHole.prepend .snd vh_v, w, .pair a b', ?_, ?_,
            .pair ha hpart' hdisj', (List.Sublist.refl _).append hsub, ?_⟩
          · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
          · rw [Val.update_prepend]; simp [hupd]
          · intro hnodup
            simp only [Val.allLoansShr, List.nodup_append] at hnodup
            have hmem_b : ℓ ∈ b.allLoansShr := Val.mem_allLoansShr_of_lookup hlook
            simp only [Val.allLoansShr, List.mem_append, not_or]
            exact ⟨fun hmem_a => hnodup.2.2 ℓ hmem_a ℓ hmem_b rfl, hnotMem hnodup.2.1⟩
        · refine Or.inr (Or.inl ⟨ℓ_a, sa ++ splits₁, splits₂, by simp [hsp, List.append_assoc], ?_⟩)
          simpa [List.append_assoc] using SharedReborrowVal.pair ha hpart' hdisj'
        · refine Or.inr (Or.inr ⟨ℓ_r', .pair a_k b_k_pre, sa ++ splits₁, splits₂,
            by simp [hsp, List.append_assoc], by simpa [List.append_assoc] using SharedReborrowVal.pair ha hpart' hdisj',
            by simp [Val.allLoansShr, hmem], by simp [Val.allLoansShr, hmem_pre], ?_, ?_⟩)
          · intro hnodup hne
            simp only [Val.allLoansShr, List.nodup_append] at hnodup
            have ⟨hb_k, hb'_f⟩ := hnoShr hnodup.2.1 (fun p hp => hne p (List.mem_append_right _ hp))
            have ha_not : ℓ ∉ a.allLoansShr := fun hma => hnodup.2.2 ℓ hma ℓ hmem rfl
            have ha_ls : a.containsLoanShr ℓ = Bool.false :=
              Bool.eq_false_iff.mpr (fun hc => ha_not (Val.mem_allLoansShr_iff.mpr hc))
            have ⟨ha_k, ha_f⟩ := ha.containsLoanShr_false_of_ne ha_ls
              (fun p hp => hne p (List.mem_append_left _ hp))
            simp [Val.containsLoanShr, ha_k, ha_f, hb_k, hb'_f]
          · intro hno
            simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
            simp [Val.substLoan, Val.substLoan_eq_self_of_containsLoan_false hno.1, hsubst hno.2]
  | @loanShr_keep ℓ₀ v₀ v₀_k v₀_f splits₀ _ ih =>
    obtain ⟨hsym, hcases⟩ := ih hlook_f hupd_f
    refine ⟨hsym, ?_⟩
    rcases hcases with
      ⟨vh_v, w, v', hlook, hupd, hpart', hsub, hnotMem⟩ |
      ⟨ℓ_a, splits₁, splits₂, hsp, hpart'⟩ |
      ⟨ℓ_r', v_k_pre, splits₁, splits₂, hsp, hpart', hmem, hmem_pre, hnoShr, hsubst⟩
    · refine Or.inl ⟨Hole.ValHole.prepend .loanShr vh_v, w, .loanShr ℓ₀ v', ?_, ?_,
        .loanShr_keep hpart', List.Sublist.cons_cons ℓ₀ hsub, ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
      · rw [Val.update_prepend]; simp [hupd]
      · intro hnodup
        obtain ⟨hn_head, hn_tail⟩ := List.nodup_cons.mp hnodup
        have hmem₀ : ℓ ∈ v₀.allLoansShr := Val.mem_allLoansShr_of_lookup hlook
        simp only [Val.allLoansShr, List.mem_cons, not_or]
        exact ⟨fun heq => hn_head (heq ▸ hmem₀), hnotMem hn_tail⟩
    · exact Or.inr (Or.inl ⟨ℓ_a, splits₁, splits₂, hsp, .loanShr_keep hpart'⟩)
    · refine Or.inr (Or.inr ⟨ℓ_r', .loanShr ℓ₀ v_k_pre, splits₁, splits₂, hsp,
        .loanShr_keep hpart', List.mem_cons_of_mem _ hmem, List.mem_cons_of_mem _ hmem_pre, ?_, ?_⟩)
      · intro hnodup hne
        obtain ⟨hn_head, hn_tail⟩ := List.nodup_cons.mp hnodup
        have hne₀ : ℓ ≠ ℓ₀ := fun heq => hn_head (heq ▸ hmem)
        have ⟨hk', hf'⟩ := hnoShr hn_tail hne
        exact ⟨by simp [Val.containsLoanShr, beq_false_of_ne hne₀, hk'], hf'⟩
      · intro hno
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
        have hne₀ : (ℓ₀ == ℓ) = Bool.false :=
          beq_false_of_ne (fun heq => by subst heq; simp at hno)
        simp [Val.substLoan, hne₀, hsubst hno.2]
  | @loanShr_fresh ℓ₀ v₀ v₀_k v₀_f splits₀ hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_f
      rcases hlook_f with ⟨rfl, rfl⟩
      simp only [Val.update, Option.some.injEq] at hupd_f
      subst hupd_f
      refine ⟨fun _ => rfl, Or.inl ⟨.here, v₀, v₀, rfl, rfl, hinner, List.Sublist.cons ℓ₀ (List.Sublist.refl _), ?_⟩⟩
      intro hnodup
      exact (List.nodup_cons.mp hnodup).1
    · rw [Val.lookup_prepend] at hlook_f
      cases δ₀ <;> simp [Val.lookup] at hlook_f
      rw [Val.update_prepend] at hupd_f
      rcases Option.map_eq_some_iff.mp hupd_f with ⟨v'_f, hv_upd, rfl⟩
      obtain ⟨hsym, hcases⟩ := ih hlook_f hv_upd
      refine ⟨fun σ => by simp [Val.containsSym, hsym σ], ?_⟩
      rcases hcases with
        ⟨vh_v, w, v', hlook, hupd, hpart', hsub, hnotMem⟩ |
        ⟨ℓ_a, splits₁, splits₂, hsp, hpart'⟩ |
        ⟨ℓ_r', v_k_pre, splits₁, splits₂, hsp, hpart', hmem, hmem_pre, hnoShr, hsubst⟩
      · refine Or.inl ⟨Hole.ValHole.prepend .loanShr vh_v, w, .loanShr ℓ₀ v', ?_, ?_,
          .loanShr_fresh hpart', List.Sublist.cons_cons ℓ₀ hsub, ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
        · rw [Val.update_prepend]; simp [hupd]
        · intro hnodup
          obtain ⟨hn_head, hn_tail⟩ := List.nodup_cons.mp hnodup
          have hmem₀ : ℓ ∈ v₀.allLoansShr := Val.mem_allLoansShr_of_lookup hlook
          simp only [Val.allLoansShr, List.mem_cons, not_or]
          exact ⟨fun heq => hn_head (heq ▸ hmem₀), hnotMem hn_tail⟩
      · exact Or.inr (Or.inl ⟨ℓ_a, splits₁, splits₂, hsp, .loanShr_fresh hpart'⟩)
      · refine Or.inr (Or.inr ⟨ℓ_r', v_k_pre, splits₁, splits₂, hsp, .loanShr_fresh hpart',
          List.mem_cons_of_mem _ hmem, hmem_pre, ?_, hsubst⟩)
        intro hnodup hne
        obtain ⟨hn_head, hn_tail⟩ := List.nodup_cons.mp hnodup
        have hne₀ : ℓ ≠ ℓ₀ := fun heq => hn_head (heq ▸ hmem)
        have ⟨hk', hf'⟩ := hnoShr hn_tail hne
        exact ⟨hk', by simp [Val.containsLoanShr, beq_false_of_ne hne₀, hf']⟩
  | @loanShr_split_keep ℓ_a ℓ_r v₀ v₀_k v₀_f splits₀ hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_f
      rcases hlook_f with ⟨rfl, rfl⟩
      simp only [Val.update, Option.some.injEq] at hupd_f
      subst hupd_f
      exact ⟨fun _ => rfl, Or.inr (Or.inl ⟨ℓ_a, [], splits₀, rfl, .loanShr_keep hinner⟩)⟩
    · rw [Val.lookup_prepend] at hlook_f
      cases δ₀ <;> simp [Val.lookup] at hlook_f
      rw [Val.update_prepend] at hupd_f
      rcases Option.map_eq_some_iff.mp hupd_f with ⟨v'_f, hv_upd, rfl⟩
      obtain ⟨hsym, hcases⟩ := ih hlook_f hv_upd
      refine ⟨fun σ => by simp [Val.containsSym, hsym σ], ?_⟩
      rcases hcases with
        ⟨vh_v, w, v', hlook, hupd, hpart', hsub, hnotMem⟩ |
        ⟨ℓ_a', splits₁, splits₂, hsp, hpart'⟩ |
        ⟨ℓ_r', v_k_pre, splits₁, splits₂, hsp, hpart', hmem, hmem_pre, hnoShr, hsubst⟩
      · refine Or.inl ⟨Hole.ValHole.prepend .loanShr vh_v, w, .loanShr ℓ_a v', ?_, ?_,
          .loanShr_split_keep hpart', List.Sublist.cons_cons ℓ_a hsub, ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
        · rw [Val.update_prepend]; simp [hupd]
        · intro hnodup
          obtain ⟨hn_head, hn_tail⟩ := List.nodup_cons.mp hnodup
          have hmem₀ : ℓ ∈ v₀.allLoansShr := Val.mem_allLoansShr_of_lookup hlook
          simp only [Val.allLoansShr, List.mem_cons, not_or]
          exact ⟨fun heq => hn_head (heq ▸ hmem₀), hnotMem hn_tail⟩
      · exact Or.inr (Or.inl ⟨ℓ_a', (ℓ_a, ℓ_r) :: splits₁, splits₂, by simp [hsp],
          .loanShr_split_keep hpart'⟩)
      · refine Or.inr (Or.inr ⟨ℓ_r', .loanShr ℓ_a v_k_pre, (ℓ_a, ℓ_r) :: splits₁, splits₂,
          by simp [hsp], .loanShr_split_keep hpart',
          List.mem_cons_of_mem _ hmem, List.mem_cons_of_mem _ hmem_pre, ?_, ?_⟩)
        · intro hnodup hne
          obtain ⟨hn_head, hn_tail⟩ := List.nodup_cons.mp hnodup
          have hne_a : ℓ ≠ ℓ_a := fun heq => hn_head (heq ▸ hmem)
          have hne_r : ℓ ≠ ℓ_r := Ne.symm (hne (ℓ_a, ℓ_r) List.mem_cons_self)
          have ⟨hk', hf'⟩ := hnoShr hn_tail (fun p hp => hne p (List.mem_cons_of_mem _ hp))
          exact ⟨by simp [Val.containsLoanShr, beq_false_of_ne hne_a, hk'],
            by simp [Val.containsLoanShr, beq_false_of_ne hne_r, hf']⟩
        · intro hno
          simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
          have hne_a : (ℓ_a == ℓ) = Bool.false :=
            beq_false_of_ne (fun heq => by subst heq; simp at hno)
          simp [Val.substLoan, hne_a, hsubst hno.2]
  | @loanShr_split_fresh ℓ_a ℓ_r v₀ v₀_k v₀_f splits₀ hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_f
      rcases hlook_f with ⟨rfl, rfl⟩
      simp only [Val.update, Option.some.injEq] at hupd_f
      subst hupd_f
      refine ⟨fun _ => rfl, Or.inr (Or.inr ⟨ℓ_r, .loanShr ℓ_a v₀_k, [], splits₀, rfl,
        .loanShr_keep hinner, List.mem_cons_self, List.mem_cons_self, ?_, ?_⟩)⟩
      · intro hnodup hne
        obtain ⟨hn_head, _⟩ := List.nodup_cons.mp hnodup
        have hv₀_ls : v₀.containsLoanShr ℓ_a = Bool.false :=
          Bool.eq_false_iff.mpr (fun hc => hn_head (Val.mem_allLoansShr_iff.mpr hc))
        have ⟨hk, hf⟩ := hinner.containsLoanShr_false_of_ne hv₀_ls
          (fun p hp => hne p (List.mem_cons_of_mem _ hp))
        have hne_r : ℓ_a ≠ ℓ_r := Ne.symm (hne (ℓ_a, ℓ_r) List.mem_cons_self)
        exact ⟨by simp [Val.containsLoanShr, beq_false_of_ne hne_r, hk], hf⟩
      · intro hno
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
        simp [Val.substLoan, Val.substLoan_eq_self_of_containsLoan_false hno.2]
    · rw [Val.lookup_prepend] at hlook_f
      cases δ₀ <;> simp [Val.lookup] at hlook_f
      rw [Val.update_prepend] at hupd_f
      rcases Option.map_eq_some_iff.mp hupd_f with ⟨v'_f, hv_upd, rfl⟩
      obtain ⟨hsym, hcases⟩ := ih hlook_f hv_upd
      refine ⟨fun σ => by simp [Val.containsSym, hsym σ], ?_⟩
      rcases hcases with
        ⟨vh_v, w, v', hlook, hupd, hpart', hsub, hnotMem⟩ |
        ⟨ℓ_a', splits₁, splits₂, hsp, hpart'⟩ |
        ⟨ℓ_r', v_k_pre, splits₁, splits₂, hsp, hpart', hmem, hmem_pre, hnoShr, hsubst⟩
      · refine Or.inl ⟨Hole.ValHole.prepend .loanShr vh_v, w, .loanShr ℓ_a v', ?_, ?_,
          .loanShr_split_fresh hpart', List.Sublist.cons_cons ℓ_a hsub, ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
        · rw [Val.update_prepend]; simp [hupd]
        · intro hnodup
          obtain ⟨hn_head, hn_tail⟩ := List.nodup_cons.mp hnodup
          have hmem₀ : ℓ ∈ v₀.allLoansShr := Val.mem_allLoansShr_of_lookup hlook
          simp only [Val.allLoansShr, List.mem_cons, not_or]
          exact ⟨fun heq => hn_head (heq ▸ hmem₀), hnotMem hn_tail⟩
      · exact Or.inr (Or.inl ⟨ℓ_a', (ℓ_a, ℓ_r) :: splits₁, splits₂, by simp [hsp],
          .loanShr_split_fresh hpart'⟩)
      · refine Or.inr (Or.inr ⟨ℓ_r', .loanShr ℓ_r v_k_pre, (ℓ_a, ℓ_r) :: splits₁, splits₂,
          by simp [hsp], .loanShr_split_fresh hpart',
          List.mem_cons_of_mem _ hmem, List.mem_cons_of_mem _ hmem_pre, ?_, ?_⟩)
        · intro hnodup hne
          obtain ⟨hn_head, hn_tail⟩ := List.nodup_cons.mp hnodup
          have hne_a : ℓ ≠ ℓ_a := fun heq => hn_head (heq ▸ hmem)
          have hne_r : ℓ ≠ ℓ_r := Ne.symm (hne (ℓ_a, ℓ_r) List.mem_cons_self)
          have ⟨hk', hf'⟩ := hnoShr hn_tail (fun p hp => hne p (List.mem_cons_of_mem _ hp))
          exact ⟨by simp [Val.containsLoanShr, beq_false_of_ne hne_r, hk'],
            by simp [Val.containsLoanShr, beq_false_of_ne hne_a, hf']⟩
        · intro hno
          simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
          have hne_r : (ℓ_r == ℓ) = Bool.false :=
            beq_false_of_ne (fun heq => by subst heq; simp at hno)
          simp [Val.substLoan, hne_r, hsubst hno.2]

theorem ne_of_mem_allLoansShr_disjoint_loanShr
    {Ω_l : State} {h_loan h_s : Hole} {v : Val} {ℓ₀ ℓ_s ℓ' : Loan} {v_s : Val}
    (hlook_loan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hlook_s : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s))
    (hdisj : h_loan.Disjoint h_s)
    (hnotAbs_s : h_s.insideAbs = Bool.false)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ')
    (hmem : ℓ' ∈ v.allLoansShr) :
    ℓ' ≠ ℓ_s := by
  rintro rfl
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook_loan (.lit .unit)
  have hno := huniqInner Ω_c hupd_c ℓ' hmem
  have hlook_s_c : Ω_c.lookup h_s = some (.loanShr ℓ' v_s) := by
    rw [State.lookup_of_update_disjoint hdisj hupd_c, hlook_s]
  have hpos : (Val.loanShr ℓ' v_s).countLoanShr ℓ' > 0 := by simp [Val.countLoanShr]; omega
  exact IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ')
    hlook_s_c (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_s) hpos
    (isZeroOf_countLoanShr_iff.mpr hno)

theorem endSharedLoan_comm_disjoint_loanShr
    {Ω_l Ω₁ Ω'₁ : State} {h_loan h_s : Hole} {v_l w_l v_s : Val} {ℓ_a ℓ_b ℓ : Loan}
    (hdisj : h_loan.Disjoint h_s)
    (hnotAbs : h_s.insideAbs = Bool.false)
    (hlook_loan : Ω_l.lookup h_loan = some (.loanShr ℓ_a v_l))
    (hupd_loan : Ω_l.update h_loan (.loanShr ℓ_b w_l) = some Ω₁)
    (huniq_loan : h_loan.UniqueAbsIn Ω_l)
    (hlook_s : Ω₁.lookup h_s = some (.loanShr ℓ v_s))
    (hupd_s : Ω₁.update h_s v_s = some Ω'₁) :
    ∃ Ω'_l,
      (¬ Ω_l.containsBorrowShrRes ℓ → IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l) ∧
      Ω'_l.lookup h_loan = some (.loanShr ℓ_a v_l) ∧
      Ω'_l.update h_loan (.loanShr ℓ_b w_l) = some Ω'₁ ∧
      h_loan.UniqueAbsIn Ω'_l ∧
      Ω_l.lookup h_s = some (.loanShr ℓ v_s) ∧
      Ω_l.update h_s v_s = some Ω'_l := by
  have hlook_s_l : Ω_l.lookup h_s = some (.loanShr ℓ v_s) := by
    rwa [State.lookup_of_update_disjoint hdisj hupd_loan] at hlook_s
  obtain ⟨Ω'_l, hupd_s_l, _⟩ := State.update_lookup_self hlook_s_l v_s
  obtain ⟨Ω'_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_loan hupd_s_l
  rw [hupd_s] at hc₁; injection hc₁ with heq; subst heq
  have hlook_loan' : Ω'_l.lookup h_loan = some (.loanShr ℓ_a v_l) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd_s_l, hlook_loan]
  have huniq_loan' : h_loan.UniqueAbsIn Ω'_l := huniq_loan.of_update hupd_s_l
  have hstep_l : ¬ Ω_l.containsBorrowShrRes ℓ → IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l :=
    fun hnoBor_l => Or.inr ⟨h_s, ℓ, v_s, hnotAbs, hlook_s_l, hnoBor_l, hupd_s_l⟩
  exact ⟨Ω'_l, hstep_l, hlook_loan', hc₂, huniq_loan', hlook_s_l, hupd_s_l⟩

theorem endSharedLoan_comm_prefix_loanShr
    {Ω_l Ω₁ Ω'₁ : State} {h_loan h_s : Hole} {v_l w_l v_s : Val} {ℓ_a ℓ_b ℓ : Loan}
    (hp : h_s.IsPrefixOf h_loan)
    (hne : ℓ ≠ ℓ_b)
    (hnotAbs : h_s.insideAbs = Bool.false)
    (hlook_loan : Ω_l.lookup h_loan = some (.loanShr ℓ_a v_l))
    (hupd_loan : Ω_l.update h_loan (.loanShr ℓ_b w_l) = some Ω₁)
    (hlook_s : Ω₁.lookup h_s = some (.loanShr ℓ v_s))
    (hupd_s : Ω₁.update h_s v_s = some Ω'₁) :
    ∃ Ω'_l h'_loan v_sl vh',
      (¬ Ω_l.containsBorrowShrRes ℓ → IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l) ∧
      Ω'_l.lookup h'_loan = some (.loanShr ℓ_a v_l) ∧
      Ω'_l.update h'_loan (.loanShr ℓ_b w_l) = some Ω'₁ ∧
      h'_loan.UniqueAbsIn Ω'_l ∧
      Ω_l.lookup h_s = some (.loanShr ℓ v_sl) ∧
      Ω_l.update h_s v_sl = some Ω'_l ∧
      h_loan = h_s.append (Hole.ValHole.prepend .loanShr vh') ∧
      h'_loan = h_s.append vh' ∧
      v_sl.lookup vh' = some (.loanShr ℓ_a v_l) := by
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  cases hloan_l_opt : Ω_l.lookup h_s with
  | none => rw [State.lookup_append_none hloan_l_opt] at hlook_loan; contradiction
  | some u_s =>
    have hw_look : u_s.lookup vh = some (.loanShr ℓ_a v_l) := by
      rwa [State.lookup_append hloan_l_opt] at hlook_loan
    obtain ⟨w_r, hw_upd, hupd_loan_1⟩ := State.update_append_inv hloan_l_opt vh hupd_loan
    have hw_r_eq : w_r = .loanShr ℓ v_s :=
      Option.some.inj ((State.lookup_of_update hupd_loan_1).symm.trans hlook_s)
    subst hw_r_eq
    obtain ⟨v_sl, vh', rfl, rfl, hv_look, hv_upd⟩ :=
      Val.loanShr_of_update_ne_loanShr hw_look hw_upd (fun heq => hne (by injection heq with h; exact h.symm))
    obtain ⟨Ω'_l, hupd_l, hlook_l'_s⟩ := State.update_lookup_self hloan_l_opt v_sl
    have hlook_new : Ω'_l.lookup (h_s.append vh') = some (.loanShr ℓ_a v_l) := by
      rw [State.lookup_append hlook_l'_s]; exact hv_look
    have hupd_new : Ω'_l.update (h_s.append vh') (.loanShr ℓ_b w_l) = some Ω'₁ := by
      have h1 := State.update_append hlook_l'_s vh' hv_upd
      have h2 := State.update_idem hupd_l v_s
      have h3 := State.update_idem hupd_loan_1 v_s
      rw [h1, h2, ← h3, hupd_s]
    have hnotAbs_new : (h_s.append vh').insideAbs = Bool.false := by
      rw [Hole.insideAbs_append]; exact hnotAbs
    have huniq_new : (h_s.append vh').UniqueAbsIn Ω'_l :=
      Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_new
    exact ⟨Ω'_l, h_s.append vh', v_sl, vh',
      (fun hnoBor_l => Or.inr ⟨h_s, ℓ, v_sl, hnotAbs, hloan_l_opt, hnoBor_l, hupd_l⟩),
      hlook_new, hupd_new, huniq_new, rfl, hupd_l, rfl, rfl, hv_look⟩

theorem ne_of_mem_allLoansShr_prefix_loanShr
    {Ω_l : State} {h_s h_loan : Hole} {v_sl : Val} {ℓ_s ℓ_a ℓ' : Loan} {v_l : Val} {vh' : ValHole}
    (hlook_s : Ω_l.lookup h_s = some (.loanShr ℓ_s v_sl))
    (h_loan_eq : h_loan = h_s.append (Hole.ValHole.prepend .loanShr vh'))
    (hv_look : v_sl.lookup vh' = some (.loanShr ℓ_a v_l))
    (hnotAbs : h_s.insideAbs = Bool.false)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c → ¬ Ω_c.containsLoanShr ℓ') :
    ℓ' ≠ ℓ_s := by
  rintro rfl
  obtain ⟨v'_sl, hv_upd, _⟩ := Val.update_lookup_self v_sl vh' hv_look (.lit .unit)
  have hw_upd : (Val.loanShr ℓ' v_sl).update (Hole.ValHole.prepend .loanShr vh') (.lit .unit) = some (.loanShr ℓ' v'_sl) := by
    rw [Val.update_prepend]; simp [hv_upd]
  have hupd_c_eq : Ω_l.update h_loan (.lit .unit) = Ω_l.update h_s (.loanShr ℓ' v'_sl) := by
    rw [h_loan_eq]
    exact State.update_append hlook_s _ hw_upd
  obtain ⟨Ω_c, hupd_s_c, hlook_s_c⟩ := State.update_lookup_self hlook_s (.loanShr ℓ' v'_sl)
  have hupd_c : Ω_l.update h_loan (.lit .unit) = some Ω_c := by
    rw [hupd_c_eq, hupd_s_c]
  have hno := huniqInner Ω_c hupd_c
  have huniq_s := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_c) hnotAbs
  have hpos : (Val.loanShr ℓ' v'_sl).countLoanShr ℓ' > 0 := by simp [Val.countLoanShr]; omega
  exact IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ')
    hlook_s_c huniq_s hpos (isZeroOf_countLoanShr_iff.mpr hno)

theorem endSharedLoan_preserve_noLoanShrMut_prefix
    {Ω_l Ω'_l : State} {h_s h_loan h'_loan : Hole} {v_sl : Val} {ℓ_s ℓ_a ℓ' : Loan} {v_l : Val} {vh' : ValHole}
    (hlook_s : Ω_l.lookup h_s = some (.loanShr ℓ_s v_sl))
    (hupd_s : Ω_l.update h_s v_sl = some Ω'_l)
    (hnotAbs : h_s.insideAbs = Bool.false)
    (h_loan_eq : h_loan = h_s.append (Hole.ValHole.prepend .loanShr vh'))
    (h'_loan_eq : h'_loan = h_s.append vh')
    (hv_look : v_sl.lookup vh' = some (.loanShr ℓ_a v_l))
    (hne : ℓ' ≠ ℓ_s)
    (hno : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') :
    ∀ Ω'_c, Ω'_l.update h'_loan (.lit .unit) = some Ω'_c →
      ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
  intro Ω'_c hupd'_c
  obtain ⟨v'_sl, hv_upd, _⟩ := Val.update_lookup_self v_sl vh' hv_look (.lit .unit)
  have hw_upd : (Val.loanShr ℓ_s v_sl).update (Hole.ValHole.prepend .loanShr vh') (.lit .unit) = some (.loanShr ℓ_s v'_sl) := by
    rw [Val.update_prepend]
    simp [hv_upd]
  have hupd_c_eq : Ω_l.update h_loan (.lit .unit) = Ω_l.update h_s (.loanShr ℓ_s v'_sl) := by
    rw [h_loan_eq]
    exact State.update_append hlook_s _ hw_upd
  obtain ⟨Ω_c, hupd_s_c, hlook_s_c⟩ := State.update_lookup_self hlook_s (.loanShr ℓ_s v'_sl)
  have hupd_c : Ω_l.update h_loan (.lit .unit) = some Ω_c := by
    rw [hupd_c_eq, hupd_s_c]
  obtain ⟨hc_ls, hc_lm, hc_bm⟩ := hno Ω_c hupd_c
  have hlook_l'_s : Ω'_l.lookup h_s = some v_sl := State.lookup_of_update hupd_s
  have hupd'_c_eq : Ω'_l.update h'_loan (.lit .unit) = Ω'_l.update h_s v'_sl := by
    rw [h'_loan_eq]
    exact State.update_append hlook_l'_s vh' hv_upd
  have hupd_idem : Ω'_l.update h_s v'_sl = Ω_l.update h_s v'_sl :=
    State.update_idem hupd_s v'_sl
  have hupd_c_idem : Ω_c.update h_s v'_sl = Ω_l.update h_s v'_sl :=
    State.update_idem hupd_s_c v'_sl
  rw [hupd'_c_eq, hupd_idem, ← hupd_c_idem] at hupd'_c
  have huniq_s := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_c) hnotAbs
  have hls_iff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ')
    hlook_s_c hupd'_c huniq_s (by simp [Val.countLoanShr, beq_false_of_ne hne])
  have hlm_iff := IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ').toHoleAdditive
    hlook_s_c hupd'_c huniq_s (by simp [Val.countLoanMut])
  have hbm_iff := IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ').toHoleAdditive
    hlook_s_c hupd'_c huniq_s (by simp [Val.countBorrowMut])
  rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hls_iff
  rw [isZeroOf_countLoanMut_iff, isZeroOf_countLoanMut_iff] at hlm_iff
  rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at hbm_iff
  exact ⟨hls_iff.mpr hc_ls, hlm_iff.mpr hc_lm, hbm_iff.mpr hc_bm⟩

theorem endSharedLoan_step_preserves_freshSym {Ω Ω' : State}
    (hs : IsZeroOrOneEndSharedLoanNotAbs Ω Ω') {σ : SymId} (hf : Ω.FreshSym σ) : Ω'.FreshSym σ := by
  rcases hs with rfl | ⟨h, ℓ, v, _, hlook, _, hupd⟩
  · exact hf
  · have hv_no : v.containsSym σ = Bool.false :=
      hf.containsSym_false_of_lookup (h := .step h .loanShr) (by simp [State.lookup, hlook])
    exact State.FreshSym.of_update hf hupd hv_no

theorem endSharedLoan_step_preserves_freshLoan {Ω Ω' : State} {ℓ' : Loan}
    (hs : IsZeroOrOneEndSharedLoanNotAbs Ω Ω') (hf : Ω.FreshLoan ℓ') : Ω'.FreshLoan ℓ' := by
  rcases hs with rfl | ⟨h, ℓ, v, _, hlook, _, hupd⟩
  · exact hf
  · have hv_no : v.containsLoan ℓ' = Bool.false := by
      have hc := hf.containsLoan_false_of_lookup hlook
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
    exact State.FreshLoan.of_update hf hupd hv_no

theorem endSharedLoan_step_preserves_freshAbsId {Ω Ω' : State} {absId : AbsId}
    (hs : IsZeroOrOneEndSharedLoanNotAbs Ω Ω') (hf : Ω.FreshAbsId absId) : Ω'.FreshAbsId absId := by
  rcases hs with rfl | ⟨h, ℓ, v, hnotAbs, _, _, hupd⟩
  · exact hf
  · have habs : Ω'.abs = Ω.abs :=
      (State.update_of_env_eq_not_insideAbs (Ω₁ := Ω) (Ω₂ := Ω) rfl hnotAbs hupd).2
    rintro ⟨A, hA, hid⟩
    rw [habs] at hA
    exact hf ⟨A, hA, hid⟩

theorem RewriteBorrowShr.substLoan_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hne : ℓ₁ ≠ ℓ₀) (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) :
    Ω₂.substLoan ℓ₁ ℓ₀ = Ω₁.substLoan ℓ₁ ℓ₀ := by
  induction hrew with
  | refl => rfl
  | @step Ω_prev Ω_curr h τ_s hprev hlook hupd huniq ih =>
    have hupd_subst := State.update_substLoan Ω_prev h (.borrowShr ℓ₁ τ_s) ℓ₁ ℓ₀
    have hlook_subst : (Ω_prev.substLoan ℓ₁ ℓ₀).lookup h = some (.borrowShr ℓ₁ τ_s) := by
      rw [State.lookup_substLoan, hlook]
      simp only [Option.map_some, Val.substLoan, beq_self_eq_true, ite_true]
    have hw_subst : (Val.borrowShr ℓ₁ τ_s).substLoan ℓ₁ ℓ₀ = .borrowShr ℓ₁ τ_s := by
      dsimp [Val.substLoan]
      rw [beq_false_of_ne hne]
      rfl
    rw [hw_subst, hupd, Option.map_some] at hupd_subst
    have huniq_subst : h.UniqueAbsIn (Ω_prev.substLoan ℓ₁ ℓ₀) :=
      (Hole.uniqueAbsIn_substLoan ℓ₁ ℓ₀).mpr huniq
    have hself := State.update_self_of_lookup_uniqueAbsIn huniq_subst hlook_subst
    rw [hself] at hupd_subst
    injection hupd_subst with heq
    rw [← heq, ih]

theorem RewriteBorrowShrRes.preserves_noBorrowMut {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsBorrowMut ℓ) :
    ¬ Ω₂.containsBorrowMut ℓ := by
  induction hrew with
  | refl => exact hno
  | stepShr _ hlook hupd huniq ih =>
    have hiff := IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ).toHoleAdditive hlook hupd huniq rfl
    rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at hiff
    exact hiff.mpr ih
  | stepRes _ hlook hupd huniq ih =>
    have hiff := IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ).toHoleAdditive hlook hupd huniq rfl
    rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at hiff
    exact hiff.mpr ih

theorem ne_of_mem_allLoansShr_of_freshLoan
    {Ω_l : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ₂ : Loan} {v : Val}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hmem : ℓ₁ ∈ v.allLoansShr)
    (hfresh : Ω_l.FreshLoan ℓ₂) :
    ℓ₁ ≠ ℓ₂ := by
  rintro rfl
  have hc := hfresh.containsLoan_false_of_lookup hlook
  simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc
  have hls : v.containsLoanShr ℓ₁ = Bool.true := Val.mem_allLoansShr_iff.mp hmem
  have hcl := Val.containsLoan_of_containsLoanShr hls
  rw [hc.2] at hcl; cases hcl

theorem sublist_append_of_eq_append_cons
    {α : Type _} {l l₁ l₂ : List α} {x : α}
    (h : l = l₁ ++ x :: l₂) :
    (l₁ ++ l₂).Sublist l := by
  subst h
  exact (List.Sublist.refl l₁).append (List.Sublist.cons x (List.Sublist.refl l₂))

theorem ne_snd_of_nodup_map_snd_append_cons
    {splits splits₁ splits₂ : List (Loan × Loan)} {a b : Loan}
    (hsp : splits = splits₁ ++ (a, b) :: splits₂)
    (hnodup : (splits.map Prod.snd).Nodup) :
    ∀ p ∈ splits₁ ++ splits₂, b ≠ p.2 := by
  subst hsp
  induction splits₁ with
  | nil =>
    simp only [List.nil_append, List.map_cons, List.nodup_cons] at hnodup
    intro p hp heq
    exact hnodup.1 (heq ▸ List.mem_map_of_mem hp)
  | cons hd tl ih =>
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnodup
    intro p hp heq
    rcases List.mem_cons.mp hp with rfl | htl
    · apply hnodup.1
      rw [← heq]
      exact List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self)
    · exact ih hnodup.2 p htl heq

theorem Val.countLoanMut_eq_zero_of_containsLoanMut_false {v : Val} {ℓ : Loan}
    (h : v.containsLoanMut ℓ = Bool.false) : v.countLoanMut ℓ = 0 := by
  cases hc : v.countLoanMut ℓ with
  | zero => rfl
  | succ _ =>
    have hpos : 0 < v.countLoanMut ℓ := by omega
    have ht := Val.containsLoanMut_iff_countLoanMut_pos.mpr hpos
    rw [h] at ht; cases ht

theorem Val.countLoanShr_eq_zero_of_containsLoanShr_false {v : Val} {ℓ : Loan}
    (h : v.containsLoanShr ℓ = Bool.false) : v.countLoanShr ℓ = 0 := by
  cases hc : v.countLoanShr ℓ with
  | zero => rfl
  | succ _ =>
    have hpos : 0 < v.countLoanShr ℓ := by omega
    have ht := Val.containsLoanShr_iff_countLoanShr_pos.mpr hpos
    rw [h] at ht; cases ht

theorem noLoanMut_BorrowMut_of_update_loanShr
    {Ω_l Ω_c Ω'₁ : State} {h_loan : Hole} {ℓ_b ℓ : Loan} {w_l : Val}
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hupd_c : Ω_l.update h_loan (.lit .unit) = some Ω_c)
    (hupd_1 : Ω_l.update h_loan (.loanShr ℓ_b w_l) = some Ω'₁)
    (hc_lm : ¬ Ω_c.containsLoanMut ℓ)
    (hc_bm : ¬ Ω_c.containsBorrowMut ℓ)
    (hw_lm : w_l.containsLoanMut ℓ = Bool.false)
    (hw_bm : w_l.containsBorrowMut ℓ = Bool.false) :
    ¬ Ω'₁.containsLoanMut ℓ ∧ ¬ Ω'₁.containsBorrowMut ℓ := by
  have hlook_c : Ω_c.lookup h_loan = some (.lit .unit) := State.lookup_of_update hupd_c
  have huniq_c : h_loan.UniqueAbsIn Ω_c := huniq.of_update hupd_c
  have hupd_c1 : Ω_c.update h_loan (.loanShr ℓ_b w_l) = some Ω'₁ := by
    rw [State.update_idem hupd_c, hupd_1]
  have hlm_iff := IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ).toHoleAdditive
    hlook_c hupd_c1 huniq_c (by simp [Val.countLoanMut, Val.countLoanMut_eq_zero_of_containsLoanMut_false hw_lm])
  have hbm_iff := IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ).toHoleAdditive
    hlook_c hupd_c1 huniq_c (by simp [Val.countBorrowMut, Val.countBorrowMut_eq_zero_of_containsBorrowMut_false hw_bm])
  rw [isZeroOf_countLoanMut_iff, isZeroOf_countLoanMut_iff] at hlm_iff
  rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at hbm_iff
  exact ⟨hlm_iff.mpr hc_lm, hbm_iff.mpr hc_bm⟩

theorem noLoanShr_of_update_loanShr
    {Ω_l Ω_c Ω'₁ : State} {h_loan : Hole} {ℓ_b ℓ : Loan} {w_l : Val}
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hupd_c : Ω_l.update h_loan (.lit .unit) = some Ω_c)
    (hupd_1 : Ω_l.update h_loan (.loanShr ℓ_b w_l) = some Ω'₁)
    (hne : ℓ ≠ ℓ_b)
    (hc_ls : ¬ Ω_c.containsLoanShr ℓ)
    (hw_ls : w_l.containsLoanShr ℓ = Bool.false) :
    ¬ Ω'₁.containsLoanShr ℓ := by
  have hlook_c : Ω_c.lookup h_loan = some (.lit .unit) := State.lookup_of_update hupd_c
  have huniq_c : h_loan.UniqueAbsIn Ω_c := huniq.of_update hupd_c
  have hupd_c1 : Ω_c.update h_loan (.loanShr ℓ_b w_l) = some Ω'₁ := by
    rw [State.update_idem hupd_c, hupd_1]
  have hls_iff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ)
    hlook_c hupd_c1 huniq_c (by simp [Val.countLoanShr, beq_false_of_ne hne, Val.countLoanShr_eq_zero_of_containsLoanShr_false hw_ls])
  rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hls_iff
  exact hls_iff.mpr hc_ls

theorem State.FreshLoan.pushAbs {Ω : State} {A : RegionAbs} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hA : A.containsLoan ℓ = Bool.false) :
    (Ω.pushAbs A).FreshLoan ℓ := by
  rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩)
  · exact hfresh (Or.inl ⟨id, v, hg, hc⟩)
  · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hfresh (Or.inr ⟨B, hB, hc⟩)
    · rw [hA] at hc; cases hc

theorem State.not_containsLoanMut_pushAbs {Ω : State} {A : RegionAbs} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) (hA : A.containsLoanMut ℓ = Bool.false) :
    ¬ (Ω.pushAbs A).containsLoanMut ℓ := by
  rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩)
  · exact hno (Or.inl ⟨id, v, hg, hc⟩)
  · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hno (Or.inr ⟨B, hB, hc⟩)
    · rw [hA] at hc; cases hc

theorem State.not_containsBorrowMut_pushAbs {Ω : State} {A : RegionAbs} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ) (hA : A.containsBorrowMut ℓ = Bool.false) :
    ¬ (Ω.pushAbs A).containsBorrowMut ℓ := by
  rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩)
  · exact hno (Or.inl ⟨id, v, hg, hc⟩)
  · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hno (Or.inr ⟨B, hB, hc⟩)
    · rw [hA] at hc; cases hc

theorem State.pushAbs_substLoan (Ω : State) (A : RegionAbs) (ℓ_new ℓ_old : Loan) :
    (Ω.pushAbs A).substLoan ℓ_new ℓ_old =
      (Ω.substLoan ℓ_new ℓ_old).pushAbs (A.substLoan ℓ_new ℓ_old) := by
  apply State.ext
  · intro _; rfl
  · simp [State.pushAbs, State.substLoan]

theorem endSharedLoan_not_insideAbs_comm_reborrowSharedBorrow
    {Ω_l Ω₁ Ω₂ Ω_r Ω'_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar}
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω_l, Or.inl rfl,
      StateRelM.reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq
        hfreshSplits hneSplits hnodupSplits hrewSplits⟩
  · have hlook_s0 : Ω_r.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_r.pushAbs A) (Ω₂ := Ω_r) rfl hnotAbs, hlook_s]
    obtain ⟨hupd_s0, habs_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_r.pushAbs A) (Ω₂ := Ω_r) rfl hnotAbs hupd_s
    have hnoBor_s0 : ¬ Ω_r.containsBorrowShrRes ℓ_s := fun hc => by
      rcases hc with ⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact hnoBor_s (Or.inl ⟨id, z, hg, hc⟩)
      · exact hnoBor_s (Or.inr ⟨B, by simp [State.pushAbs, hB], hc⟩)
    let Ω_r_mid : State := { Ω'_r with abs := Ω_r.abs }
    have hraw_r : IsRawEndSharedLoanStepOn ℓ_s Ω_r Ω_r_mid :=
      ⟨h_s, v_s, hnotAbs, hlook_s0, hupd_s0⟩
    have hnoBor_mid : ¬ Ω_r_mid.containsBorrowShrRes ℓ_s := by
      have hiff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countBorrowShrRes ℓ_s)
        hlook_s0 hupd_s0 (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) rfl
      rw [isZeroOf_countBorrowShrRes_iff, isZeroOf_countBorrowShrRes_iff] at hiff
      exact hiff.mpr hnoBor_s0
    have hA_no : A.containsBorrowShrRes ℓ_s = Bool.false := by
      cases hc : A.containsBorrowShrRes ℓ_s with
      | false => rfl
      | true => exact False.elim (hnoBor_s (Or.inr ⟨A, List.mem_append_right _ (List.mem_singleton_self A), hc⟩))
    have hne₀ : ℓ_s ≠ ℓ₀ := by
      intro heq; subst heq
      have : A.containsBorrowShrRes ℓ_s = Bool.true := by
        simp [A, RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
      rw [this] at hA_no; contradiction
    have hvf_no : v_fresh.containsBorrowShrRes ℓ_s = Bool.false := by
      have : A.containsBorrowShrRes ℓ_s = ((ℓ_s == ℓ₀) || v_fresh.containsBorrowShrRes ℓ_s) := by
        simp [A, RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
      rw [this] at hA_no
      simp only [beq_false_of_ne hne₀, Bool.false_or] at hA_no
      exact hA_no
    obtain ⟨Ω'₂, hraw₂, hrewSplits'⟩ := rawEndSharedLoan_comm_rewriteBorrowShrList hrewSplits hraw_r
    obtain ⟨Ω'₁, hraw₁, hrew'⟩ := rawEndSharedLoan_comm_rewriteBorrowShr hrew hraw₂
    obtain ⟨h_s', v_s', hnotAbs', hlook_s', hupd_s'⟩ := hraw₁
    have hupd_inv : Ω₁.update h_loan (.loanShr ℓ₀ v) = some Ω_l := by
      rw [State.update_idem hupd]
      exact State.update_self_of_lookup_uniqueAbsIn huniq hloan
    have hmem_fst_splits : ∀ p ∈ splits, p.1 ∈ v.allLoansShr := fun _ hp =>
      hpart.splits_fst_sublist_allLoansShr.subset (List.mem_map_of_mem hp)
    have hnoBor_of_ne : (∀ p ∈ splits, ℓ_s ≠ p.1) → ¬ Ω_l.containsBorrowShrRes ℓ_s := by
      intro hne_sp
      have hnoBor_2 : ¬ Ω₂.containsBorrowShrRes ℓ_s :=
        RewriteBorrowShrList.not_containsBorrowShrRes_of_ne hrewSplits hne_sp hnoBor_s0
      have hnoBor_1 : ¬ Ω₁.containsBorrowShrRes ℓ_s :=
        RewriteBorrowShr.not_containsBorrowShrRes_of_ne hrew hne₀ hnoBor_2
      have hlook_vk := State.lookup_of_update hupd
      have hvk_no : v_keep.containsBorrowShrRes ℓ_s = Bool.false := by
        have hc := Val.containsBorrowShrRes_false_of_lookup_not hlook_vk hnoBor_1
        simpa [Val.containsBorrowShrRes] using hc
      have hv_no : v.containsBorrowShrRes ℓ_s = Bool.false := by
        rw [SharedReborrowVal.containsBorrowShrRes_eq hpart ℓ_s, hvk_no, hvf_no]; rfl
      exact State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_1
        (by simp only [Val.containsBorrowShrRes]; exact hv_no)
    have hΩ'_eq : Ω'_r = Ω_r_mid.pushAbs A := by
      apply State.ext
      · intro _; rfl
      · simp only [State.pushAbs, A]; exact habs_u
    by_cases hp_s : h_s'.IsPrefixOf h_loan
    · obtain ⟨Ω'_l, h'_loan, v_sl, vh', hstep_l_fn, hlook'_loan, hupd'_loan, huniq'_loan,
        hlook_s_l, hupd_s_l, hloan_eq, h'_loan_eq, hv_look⟩ :=
        endSharedLoan_comm_prefix_loanShr hp_s hne₀ hnotAbs' hloan hupd hlook_s' hupd_s'
      have hne_all : ∀ ℓ' ∈ v.allLoansShr, ℓ' ≠ ℓ_s := fun ℓ' hmem =>
        ne_of_mem_allLoansShr_prefix_loanShr hlook_s_l hloan_eq hv_look hnotAbs'
          (fun Ω_c hc => (huniqInner Ω_c hc ℓ' hmem).1)
      have hstep_l : IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l :=
        hstep_l_fn (hnoBor_of_ne (fun p hp => (hne_all p.1 (hmem_fst_splits p hp)).symm))
      have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh splits :=
        hpart.mono_freshSym (fun _ hf => endSharedLoan_step_preserves_freshSym hstep_l hf)
      have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
        endSharedLoan_step_preserves_freshLoan hstep_l hfreshLoan
      have hfreshAbs' : Ω'_l.FreshAbsId absId :=
        endSharedLoan_step_preserves_freshAbsId hstep_l hfreshAbs
      have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 :=
        fun p hp => endSharedLoan_step_preserves_freshLoan hstep_l (hfreshSplits p hp)
      have huniqInner' : ∀ Ω'_c, Ω'_l.update h'_loan (.lit .unit) = some Ω'_c →
          ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
        intro Ω'_c hupd_c' ℓ' hmem
        exact endSharedLoan_preserve_noLoanShrMut_prefix
          hlook_s_l hupd_s_l hnotAbs' hloan_eq h'_loan_eq hv_look (hne_all ℓ' hmem)
          (fun Ω_c hc => huniqInner Ω_c hc ℓ' hmem) Ω'_c hupd_c'
      rw [hΩ'_eq]
      exact ⟨Ω'_l, hstep_l,
        StateRelM.reborrowSharedBorrow hlook'_loan hpart' hfreshLoan' hfreshAbs' hupd'_loan hrew'
          hnodupInner huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'⟩
    · by_cases hp_ls : h_loan.IsPrefixOf h_s'
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_ls
        have hlook_loan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ₀ v_keep) := State.lookup_of_update hupd
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_rest, rfl⟩
        · simp only [Hole.append] at hlook_s'
          rw [hlook_loan_1] at hlook_s'; injection hlook_s' with heq
          injection heq with heq_l
          exact False.elim (hne₀ heq_l.symm)
        · have hl := hlook_s'
          rw [State.lookup_append hlook_loan_1, Val.lookup_prepend] at hl
          cases δ <;> simp only [Val.lookup, Option.bind] at hl <;> try contradiction
          have hlook_keep : v_keep.lookup vh_rest = some (.loanShr ℓ_s v_s') := by simpa [Val.lookup] using hl
          obtain ⟨w_keep, hw_upd, hupd_loan_1⟩ :=
            State.update_append_inv hlook_loan_1 (Hole.ValHole.prepend .loanShr vh_rest) hupd_s'
          rw [Val.update_prepend] at hw_upd
          rcases Option.map_eq_some_iff.mp hw_upd with ⟨v_keep', hv_keep_upd, rfl⟩
          have hvk_ty_eq : v_keep'.ty = v_keep.ty :=
            Val.ty_eq_of_update_eq_ty hlook_keep hv_keep_upd rfl
          have hupd_l_1 : Ω_l.update h_loan (.loanShr ℓ₀ v_keep') = some Ω'₁ := by
            rw [← State.update_idem hupd (.loanShr ℓ₀ v_keep'), hupd_loan_1]
          rcases SharedReborrowVal.endSharedLoan_keep hpart hlook_keep hv_keep_upd with
            ⟨vh_v, w, v', hlook_v, hupd_v, hpart', hsub, hnotMem⟩ |
            ⟨ℓ_a, splits₁, splits₂, hsp, hpart'⟩ |
            ⟨ℓ_r', v_f_pre, splits₁, splits₂, hsp, hpart', hmem_v, hmem_pre, _hsym_pre, hnoShr_fn, hsubst_fn⟩
          · let h_s_l := h_loan.append (Hole.ValHole.prepend .loanShr vh_v)
            have hlook_s_l : Ω_l.lookup h_s_l = some (.loanShr ℓ_s w) := by
              rw [State.lookup_append hloan, Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
            have hw_upd_l : (Val.loanShr ℓ₀ v).update (Hole.ValHole.prepend .loanShr vh_v) w = some (.loanShr ℓ₀ v') := by
              rw [Val.update_prepend]; simp [hupd_v]
            have hupd_s_l_eq : Ω_l.update h_s_l w = Ω_l.update h_loan (.loanShr ℓ₀ v') :=
              State.update_append hloan _ hw_upd_l
            obtain ⟨Ω'_l, hupd_loan_l', hlook_loan'_l⟩ := State.update_lookup_self hloan (.loanShr ℓ₀ v')
            have hupd_s_l : Ω_l.update h_s_l w = some Ω'_l := by rw [hupd_s_l_eq, hupd_loan_l']
            have hnotAbs_loan : h_loan.insideAbs = Bool.false := by
              have hnot := hnotAbs'
              rwa [Hole.insideAbs_append] at hnot
            have hnotAbs_s_l : h_s_l.insideAbs = Bool.false := by
              rw [Hole.insideAbs_append]; exact hnotAbs_loan
            have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s :=
              hnoBor_of_ne (fun _ hp heq =>
                hnotMem hnodupInner (heq ▸ hpart'.splits_fst_sublist_allLoansShr.subset (List.mem_map_of_mem hp)))
            have hstep_l : IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l :=
              Or.inr ⟨h_s_l, ℓ_s, w, hnotAbs_s_l, hlook_s_l, hnoBor_l, hupd_s_l⟩
            have hupd'_loan : Ω'_l.update h_loan (.loanShr ℓ₀ v_keep') = some Ω'₁ := by
              rw [State.update_idem hupd_loan_l' _, hupd_l_1]
            have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := huniq.of_update hupd_loan_l'
            have hpart'' : SharedReborrowVal Ω'_l v' v_keep' v_fresh splits :=
              hpart'.mono_freshSym (fun _ hf => endSharedLoan_step_preserves_freshSym hstep_l hf)
            have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
              endSharedLoan_step_preserves_freshLoan hstep_l hfreshLoan
            have hfreshAbs' : Ω'_l.FreshAbsId absId :=
              endSharedLoan_step_preserves_freshAbsId hstep_l hfreshAbs
            have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 :=
              fun p hp => endSharedLoan_step_preserves_freshLoan hstep_l (hfreshSplits p hp)
            have hnodupInner' : v'.allLoansShr.Nodup := hsub.nodup hnodupInner
            have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
                ∀ ℓ' ∈ v'.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
              intro Ω'_c hupd_c' ℓ' hmem
              have hupd_c : Ω_l.update h_loan (.lit .unit) = some Ω'_c := by
                rw [← State.update_idem hupd_loan_l' (.lit .unit), hupd_c']
              exact huniqInner Ω'_c hupd_c ℓ' (hsub.subset hmem)
            rw [hΩ'_eq]; dsimp only [A]; rw [← hvk_ty_eq]
            exact ⟨Ω'_l, hstep_l,
              StateRelM.reborrowSharedBorrow hlook_loan'_l hpart'' hfreshLoan' hfreshAbs' hupd'_loan hrew'
                hnodupInner' huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'⟩
          · have hsub_sp := sublist_append_of_eq_append_cons hsp
            have hmem_as : (ℓ_a, ℓ_s) ∈ splits := by
              rw [hsp]; exact List.mem_append_right _ List.mem_cons_self
            have hfresh_s : Ω_l.FreshLoan ℓ_s := hfreshSplits (ℓ_a, ℓ_s) hmem_as
            have hrewSplits_sp : RewriteBorrowShrList (splits₁ ++ (ℓ_a, ℓ_s) :: splits₂) Ω'₂ Ω_r_mid :=
              hsp ▸ hrewSplits'
            obtain ⟨Ω_mid_r, hrewSplits_sub, hrew_last⟩ :=
              RewriteBorrowShrList.extract_split hrewSplits_sp (fun p hp =>
                ne_of_mem_allLoansShr_of_freshLoan hloan
                  (hmem_fst_splits p (by rw [hsp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)))
                  hfresh_s)
            have heq_mid : Ω_mid_r = Ω_r_mid :=
              RewriteBorrowShr.eq_of_not_containsBorrowShrRes hrew_last hnoBor_mid
            subst heq_mid
            rw [hΩ'_eq]; dsimp only [A]; rw [← hvk_ty_eq]
            exact ⟨Ω_l, Or.inl rfl,
              StateRelM.reborrowSharedBorrow hloan hpart' hfreshLoan hfreshAbs hupd_l_1 hrew'
                hnodupInner huniqInner huniq
                (fun p hp => hfreshSplits p (hsub_sp.subset hp))
                (fun p hp => hneSplits p (hsub_sp.subset hp))
                ((hsub_sp.map Prod.snd).nodup hnodupSplits)
                hrewSplits_sub⟩
          · have hsub_sp := sublist_append_of_eq_append_cons hsp
            have hmem_sr : (ℓ_s, ℓ_r') ∈ splits := by
              rw [hsp]; exact List.mem_append_right _ List.mem_cons_self
            have hfresh_r' : Ω_l.FreshLoan ℓ_r' := hfreshSplits (ℓ_s, ℓ_r') hmem_sr
            have hne_r'_1 : ℓ_r' ≠ ℓ₁ := hneSplits (ℓ_s, ℓ_r') hmem_sr
            have hne_r'_sub : ∀ p ∈ splits₁ ++ splits₂, ℓ_r' ≠ p.2 :=
              ne_snd_of_nodup_map_snd_append_cons hsp hnodupSplits
            have hrewSplits_sp : RewriteBorrowShrList (splits₁ ++ (ℓ_s, ℓ_r') :: splits₂) Ω'₂ Ω_r_mid :=
              hsp ▸ hrewSplits'
            obtain ⟨Ω_mid_r, hrewSplits_sub, hrew_last⟩ :=
              RewriteBorrowShrList.extract_split hrewSplits_sp (fun p hp =>
                ne_of_mem_allLoansShr_of_freshLoan hloan
                  (hmem_fst_splits p (by rw [hsp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)))
                  hfresh_r')
            let A_pre : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep'.ty, .loanShr ℓ₁ v_f_pre] }
            have hrel₁ : StateRelM 0 Ω_l (Ω_mid_r.pushAbs A_pre) :=
              StateRelM.reborrowSharedBorrow hloan hpart' hfreshLoan hfreshAbs hupd_l_1 hrew'
                hnodupInner huniqInner huniq
                (fun p hp => hfreshSplits p (hsub_sp.subset hp))
                (fun p hp => hneSplits p (hsub_sp.subset hp))
                ((hsub_sp.map Prod.snd).nodup hnodupSplits)
                hrewSplits_sub
            have hloan_no_r' := hfresh_r'.containsLoan_false_of_lookup hloan
            simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hloan_no_r'
            obtain ⟨hne_0_r', hv_no_r'⟩ := hloan_no_r'
            obtain ⟨hvk'_no_r', hvfp_no_r'⟩ :=
              hpart'.containsLoan_false_of_ne hv_no_r' (fun p hp => (hne_r'_sub p hp).symm)
            have hfresh_r'_1 : Ω'₁.FreshLoan ℓ_r' :=
              State.FreshLoan.of_update hfresh_r' hupd_l_1
                (by simp [Val.containsLoan, hne_0_r', hvk'_no_r'])
            have hfresh_r'_2 : Ω'₂.FreshLoan ℓ_r' :=
              RewriteBorrowShr.preserves_freshLoan_of_ne hne_r'_1 hrew' hfresh_r'_1
            have hfresh_r'_mid : Ω_mid_r.FreshLoan ℓ_r' :=
              RewriteBorrowShrList.preserves_freshLoan_of_ne hne_r'_sub hrewSplits_sub hfresh_r'_2
            have hfresh_r'_push : (Ω_mid_r.pushAbs A_pre).FreshLoan ℓ_r' :=
              hfresh_r'_mid.pushAbs (by
                simp [A_pre, RegionAbs.containsLoan, Val.containsLoan,
                  hne_0_r', hne_r'_1, hvfp_no_r'])
            obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
            obtain ⟨hc_ls, hc_lm, hc_bm⟩ := huniqInner Ω_c hupd_c ℓ_s hmem_v
            obtain ⟨hvk'_lm, hvk'_bm, hvfp_lm, hvfp_bm⟩ := hpart'.containsLoanMut_BorrowMut_false ℓ_s
            obtain ⟨h1_lm, h1_bm⟩ :=
              noLoanMut_BorrowMut_of_update_loanShr huniq hupd_c hupd_l_1 hc_lm hc_bm hvk'_lm hvk'_bm
            have hmid_lm : ¬ Ω_mid_r.containsLoanMut ℓ_s :=
              RewriteBorrowShrList.preserves_noLoanMut hrewSplits_sub (RewriteBorrowShr.preserves_noLoanMut hrew' h1_lm)
            have hmid_bm : ¬ Ω_mid_r.containsBorrowMut ℓ_s :=
              RewriteBorrowShrList.preserves_noBorrowMut hrewSplits_sub (RewriteBorrowShr.preserves_noBorrowMut hrew' h1_bm)
            have hpush_lm : ¬ (Ω_mid_r.pushAbs A_pre).containsLoanMut ℓ_s :=
              State.not_containsLoanMut_pushAbs hmid_lm
                (by simp [A_pre, RegionAbs.containsLoanMut, Val.containsLoanMut, hvfp_lm])
            have hpush_bm : ¬ (Ω_mid_r.pushAbs A_pre).containsBorrowMut ℓ_s :=
              State.not_containsBorrowMut_pushAbs hmid_bm
                (by simp [A_pre, RegionAbs.containsBorrowMut, Val.containsBorrowMut, hvfp_bm])
            have hpush_ls : (Ω_mid_r.pushAbs A_pre).containsLoanShr ℓ_s :=
              Or.inr ⟨A_pre, by simp [State.pushAbs], by
                simp [A_pre, RegionAbs.containsLoanShr, Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hmem_pre]⟩
            have hvalid_s_push : (Ω_mid_r.pushAbs A_pre).ValidSubstLoan ℓ_s :=
              Or.inr ⟨hpush_ls, hpush_lm, hpush_bm⟩
            have hne_sp_s : ∀ p ∈ splits, p.2 ≠ ℓ_s :=
              fun p hp => (ne_of_mem_allLoansShr_of_freshLoan hloan hmem_v (hfreshSplits p hp)).symm
            obtain ⟨hvk'_ls, hvf_ls⟩ := hnoShr_fn hnodupInner hne_sp_s
            have h1_ls : ¬ Ω'₁.containsLoanShr ℓ_s :=
              noLoanShr_of_update_loanShr huniq hupd_c hupd_l_1 hne₀ hc_ls hvk'_ls
            have hrmid_ls : ¬ Ω_r_mid.containsLoanShr ℓ_s :=
              RewriteBorrowShrList.preserves_noLoanShr hrewSplits' (RewriteBorrowShr.preserves_noLoanShr hrew' h1_ls)
            have hrmid_lm : ¬ Ω_r_mid.containsLoanMut ℓ_s :=
              RewriteBorrowShr.preserves_noLoanMut hrew_last hmid_lm
            have hrmid_bm : ¬ Ω_r_mid.containsBorrowMut ℓ_s :=
              RewriteBorrowShr.preserves_noBorrowMut hrew_last hmid_bm
            have hfresh_s_rmid : Ω_r_mid.FreshLoan ℓ_s :=
              State.freshLoan_of_not_parts hrmid_lm hrmid_bm hrmid_ls hnoBor_mid
            have hne_r'_s : ℓ_r' ≠ ℓ_s := hne_sp_s (ℓ_s, ℓ_r') hmem_sr
            have hmid_subst : Ω_mid_r.substLoan ℓ_r' ℓ_s = Ω_r_mid := by
              rw [← RewriteBorrowShr.substLoan_eq hne_r'_s hrew_last,
                  State.substLoan_eq_self_of_freshLoan hfresh_s_rmid]
            obtain ⟨_, _, hvf_lm, hvf_bm⟩ := hpart.containsLoanMut_BorrowMut_false ℓ_s
            have hvf_no_loan : v_fresh.containsLoan ℓ_s = Bool.false :=
              Val.containsLoan_false_of_parts hvf_lm hvf_bm hvf_ls hvf_no
            have hne_1_s : ℓ₁ ≠ ℓ_s :=
              (ne_of_mem_allLoansShr_of_freshLoan hloan hmem_v hfreshLoan).symm
            have hA_subst : A_pre.substLoan ℓ_r' ℓ_s = A := by
              simp [A_pre, A, hvk_ty_eq, RegionAbs.substLoan, Val.substLoan,
                beq_false_of_ne hne₀.symm, beq_false_of_ne hne_1_s, hsubst_fn hvf_no_loan]
            have hsubst_eq : (Ω_mid_r.pushAbs A_pre).substLoan ℓ_r' ℓ_s = Ω'_r := by
              rw [State.pushAbs_substLoan, hmid_subst, hA_subst, ← hΩ'_eq]
            have hrel₂ : StateRelM 0 (Ω_mid_r.pushAbs A_pre) Ω'_r := by
              rw [← hsubst_eq]
              exact StateRelM.substLoan hfresh_r'_push hvalid_s_push
            exact ⟨Ω_l, Or.inl rfl, .trans hrel₁ hrel₂⟩
      · have hdisj : h_loan.Disjoint h_s' := ⟨hp_ls, hp_s⟩
        obtain ⟨Ω'_l, hstep_l_fn, hlook'_loan, hupd'_loan, huniq'_loan, hlook_s_l, hupd_s_l⟩ :=
          endSharedLoan_comm_disjoint_loanShr hdisj hnotAbs' hloan hupd huniq hlook_s' hupd_s'
        have hne_all : ∀ ℓ' ∈ v.allLoansShr, ℓ' ≠ ℓ_s := fun ℓ' hmem =>
          ne_of_mem_allLoansShr_disjoint_loanShr hloan hlook_s_l hdisj hnotAbs'
            (fun Ω_c hc ℓ' hm => (huniqInner Ω_c hc ℓ' hm).1) hmem
        have hstep_l : IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l :=
          hstep_l_fn (hnoBor_of_ne (fun p hp => (hne_all p.1 (hmem_fst_splits p hp)).symm))
        have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh splits :=
          hpart.mono_freshSym (fun _ hf => endSharedLoan_step_preserves_freshSym hstep_l hf)
        have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
          endSharedLoan_step_preserves_freshLoan hstep_l hfreshLoan
        have hfreshAbs' : Ω'_l.FreshAbsId absId :=
          endSharedLoan_step_preserves_freshAbsId hstep_l hfreshAbs
        have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 :=
          fun p hp => endSharedLoan_step_preserves_freshLoan hstep_l (hfreshSplits p hp)
        have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
            ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
          intro Ω'_c hupd_c' ℓ' hmem
          exact endSharedLoan_preserve_noLoanShrMut_disjoint
            hdisj hnotAbs' hloan hlook_s_l hupd_s_l (hne_all ℓ' hmem)
            (fun Ω_c hc => huniqInner Ω_c hc ℓ' hmem) Ω'_c hupd_c'
        rw [hΩ'_eq]
        exact ⟨Ω'_l, hstep_l,
          StateRelM.reborrowSharedBorrow hlook'_loan hpart' hfreshLoan' hfreshAbs' hupd'_loan hrew'
            hnodupInner huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'⟩

theorem endSharedLoan_not_insideAbs_comm_reborrowSharedLoan
    {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar}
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
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω_l, Or.inl rfl,
      StateRelM.reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits⟩
  · have hlook_s0 : Ω₃.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω₃.pushAbs A) (Ω₂ := Ω₃) rfl hnotAbs, hlook_s]
    obtain ⟨hupd_s0, habs_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₃.pushAbs A) (Ω₂ := Ω₃) rfl hnotAbs hupd_s
    have hnoBor_s0 : ¬ Ω₃.containsBorrowShrRes ℓ_s := fun hc => by
      rcases hc with ⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact hnoBor_s (Or.inl ⟨id, z, hg, hc⟩)
      · exact hnoBor_s (Or.inr ⟨B, by simp [State.pushAbs, hB], hc⟩)
    let Ω_r_mid : State := { Ω'_r with abs := Ω₃.abs }
    have hraw_r : IsRawEndSharedLoanStepOn ℓ_s Ω₃ Ω_r_mid :=
      ⟨h_s, v_s, hnotAbs, hlook_s0, hupd_s0⟩
    have hnoBor_mid : ¬ Ω_r_mid.containsBorrowShrRes ℓ_s := by
      have hiff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countBorrowShrRes ℓ_s)
        hlook_s0 hupd_s0 (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) rfl
      rw [isZeroOf_countBorrowShrRes_iff, isZeroOf_countBorrowShrRes_iff] at hiff
      exact hiff.mpr hnoBor_s0
    have hA_no : A.containsBorrowShrRes ℓ_s = Bool.false := by
      cases hc : A.containsBorrowShrRes ℓ_s with
      | false => rfl
      | true => exact False.elim (hnoBor_s (Or.inr ⟨A, List.mem_append_right _ (List.mem_singleton_self A), hc⟩))
    have hne₁ : ℓ_s ≠ ℓ₁ := by
      intro heq; subst heq
      have : A.containsBorrowShrRes ℓ_s = Bool.true := by
        simp [A, RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
      rw [this] at hA_no; contradiction
    have hnoLoanShr₃ :=
      RewriteBorrowShrList.preserves_noLoanShr hrewSplits
        (RewriteBorrowShrRes.preserves_noLoanShr hrew hnoLoanShr)
    have hne₀ : ℓ_s ≠ ℓ₀ := by
      intro heq; subst heq
      have hpos : (Val.loanShr ℓ_s v_s).countLoanShr ℓ_s > 0 := by simp [Val.countLoanShr]; omega
      exact IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ_s)
        hlook_s0 (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) hpos
        (isZeroOf_countLoanShr_iff.mpr hnoLoanShr₃)
    have hvk_no : v_keep.containsBorrowShrRes ℓ_s = Bool.false := by
      have : A.containsBorrowShrRes ℓ_s = ((ℓ_s == ℓ₁) || v_keep.containsBorrowShrRes ℓ_s) := by
        simp [A, RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
      rw [this] at hA_no
      simp only [beq_false_of_ne hne₁, Bool.false_or] at hA_no
      exact hA_no
    obtain ⟨Ω'₂, hraw₂, hrewSplits'⟩ := rawEndSharedLoan_comm_rewriteBorrowShrList hrewSplits hraw_r
    have hex₁ : ∃ Ω'₁, IsRawEndSharedLoanStepOn ℓ_s Ω₁ Ω'₁ ∧
        RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω'₂ ∧
        (Ω'₁ = Ω'₂ ∨
          (¬ Ω'₂.containsBorrowShrRes ℓ₀ → Ω'₂.FreshLoan ℓ₀)) := by
      rcases hnoMut with rfl | hfresh_imp
      · exact ⟨Ω'₂, hraw₂, .refl _, Or.inl rfl⟩
      · obtain ⟨Ω'₁, hraw₁, hrew'⟩ := rawEndSharedLoan_comm_rewriteBorrowShrRes hrew hraw₂
        refine ⟨Ω'₁, hraw₁, hrew', Or.inr fun hn' => ?_⟩
        obtain ⟨h_s2, v_s2, hnotAbs2, hlook_s2, hupd_s2⟩ := hraw₂
        have hbs_iff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countBorrowShrRes ℓ₀) hlook_s2 hupd_s2
          (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs2) (by simp [Val.countBorrowShrRes])
        rw [isZeroOf_countBorrowShrRes_iff, isZeroOf_countBorrowShrRes_iff] at hbs_iff
        have hfresh₂ : Ω₂.FreshLoan ℓ₀ := hfresh_imp (hbs_iff.mp hn')
        have hc := hfresh₂.containsLoan_false_of_lookup hlook_s2
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc
        exact State.FreshLoan.of_update hfresh₂ hupd_s2 hc.2
    obtain ⟨Ω'₁, hraw₁, hrew', hnoMut'⟩ := hex₁
    obtain ⟨h_s', v_s', hnotAbs', hlook_s', hupd_s'⟩ := hraw₁
    have hnoLoanShr' : ¬ Ω'₁.containsLoanShr ℓ₀ := by
      have hls_iff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ₀) hlook_s' hupd_s'
        (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs') (by simp [Val.countLoanShr, beq_false_of_ne hne₀.symm])
      rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hls_iff
      exact hls_iff.mpr hnoLoanShr
    have hupd_inv : Ω₁.update h_loan (.loanShr ℓ₀ v) = some Ω_l := by
      rw [State.update_idem hupd]
      exact State.update_self_of_lookup_uniqueAbsIn huniq hlook
    have hmem_fst_splits : ∀ p ∈ splits, p.1 ∈ v.allLoansShr := fun _ hp =>
      hpart.splits_fst_sublist_allLoansShr.subset (List.mem_map_of_mem hp)
    have hnoBor_of_ne : (∀ p ∈ splits, ℓ_s ≠ p.1) → ¬ Ω_l.containsBorrowShrRes ℓ_s := by
      intro hne_sp
      have hnoBor_2 : ¬ Ω₂.containsBorrowShrRes ℓ_s :=
        RewriteBorrowShrList.not_containsBorrowShrRes_of_ne hrewSplits hne_sp hnoBor_s0
      have hnoBor_1 : ¬ Ω₁.containsBorrowShrRes ℓ_s :=
        RewriteBorrowShrRes.not_containsBorrowShrRes_of_ne hrew hne₀ hnoBor_2
      have hlook_vf := State.lookup_of_update hupd
      have hvf_no : v_fresh.containsBorrowShrRes ℓ_s = Bool.false := by
        have hc := Val.containsBorrowShrRes_false_of_lookup_not hlook_vf hnoBor_1
        simpa [Val.containsBorrowShrRes] using hc
      have hv_no : v.containsBorrowShrRes ℓ_s = Bool.false := by
        rw [SharedReborrowVal.containsBorrowShrRes_eq hpart ℓ_s, hvk_no, hvf_no]; rfl
      exact State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_1
        (by simp only [Val.containsBorrowShrRes]; exact hv_no)
    have hΩ'_eq : Ω'_r = Ω_r_mid.pushAbs A := by
      apply State.ext
      · intro _; rfl
      · simp only [State.pushAbs, A]; exact habs_u
    by_cases hp_s : h_s'.IsPrefixOf h_loan
    · obtain ⟨Ω'_l, h'_loan, v_sl, vh', hstep_l_fn, hlook'_loan, hupd'_loan, huniq'_loan,
        hlook_s_l, hupd_s_l, hloan_eq, h'_loan_eq, hv_look⟩ :=
        endSharedLoan_comm_prefix_loanShr hp_s hne₁ hnotAbs' hlook hupd hlook_s' hupd_s'
      have hne_all : ∀ ℓ' ∈ v.allLoansShr, ℓ' ≠ ℓ_s := fun ℓ' hmem =>
        ne_of_mem_allLoansShr_prefix_loanShr hlook_s_l hloan_eq hv_look hnotAbs'
          (fun Ω_c hc => (huniqInner Ω_c hc ℓ' hmem).1)
      have hstep_l : IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l :=
        hstep_l_fn (hnoBor_of_ne (fun p hp => (hne_all p.1 (hmem_fst_splits p hp)).symm))
      have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh splits :=
        hpart.mono_freshSym (fun _ hf => endSharedLoan_step_preserves_freshSym hstep_l hf)
      have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
        endSharedLoan_step_preserves_freshLoan hstep_l hfreshLoan
      have hfreshAbs' : Ω'_l.FreshAbsId absId :=
        endSharedLoan_step_preserves_freshAbsId hstep_l hfreshAbs
      have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 :=
        fun p hp => endSharedLoan_step_preserves_freshLoan hstep_l (hfreshSplits p hp)
      have huniqInner' : ∀ Ω'_c, Ω'_l.update h'_loan (.lit .unit) = some Ω'_c →
          ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
        intro Ω'_c hupd_c' ℓ' hmem
        exact endSharedLoan_preserve_noLoanShrMut_prefix
          hlook_s_l hupd_s_l hnotAbs' hloan_eq h'_loan_eq hv_look (hne_all ℓ' hmem)
          (fun Ω_c hc => huniqInner Ω_c hc ℓ' hmem) Ω'_c hupd_c'
      rw [hΩ'_eq]
      exact ⟨Ω'_l, hstep_l,
        StateRelM.reborrowSharedLoan hlook'_loan hpart' hfreshLoan' hfreshAbs' hupd'_loan hnoLoanShr' hrew' hnoMut'
          hnodupInner huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'⟩
    · by_cases hp_ls : h_loan.IsPrefixOf h_s'
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_ls
        have hlook_loan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_rest, rfl⟩
        · simp only [Hole.append] at hlook_s'
          rw [hlook_loan_1] at hlook_s'; injection hlook_s' with heq
          injection heq with heq_l
          exact False.elim (hne₁ heq_l.symm)
        · have hl := hlook_s'
          rw [State.lookup_append hlook_loan_1, Val.lookup_prepend] at hl
          cases δ <;> simp only [Val.lookup, Option.bind] at hl <;> try contradiction
          have hlook_fresh : v_fresh.lookup vh_rest = some (.loanShr ℓ_s v_s') := by simpa [Val.lookup] using hl
          obtain ⟨w_fresh, hw_upd, hupd_loan_1⟩ :=
            State.update_append_inv hlook_loan_1 (Hole.ValHole.prepend .loanShr vh_rest) hupd_s'
          rw [Val.update_prepend] at hw_upd
          rcases Option.map_eq_some_iff.mp hw_upd with ⟨v_fresh', hv_fresh_upd, rfl⟩
          have hvf_ty_eq : v_fresh'.ty = v_fresh.ty :=
            Val.ty_eq_of_update_eq_ty hlook_fresh hv_fresh_upd rfl
          have hupd_l_1 : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh') = some Ω'₁ := by
            rw [← State.update_idem hupd (.loanShr ℓ₁ v_fresh'), hupd_loan_1]
          obtain ⟨_hsym_f, hcases⟩ := SharedReborrowVal.endSharedLoan_fresh hpart hlook_fresh hv_fresh_upd
          rcases hcases with
            ⟨vh_v, w, v', hlook_v, hupd_v, hpart', hsub, hnotMem⟩ |
            ⟨ℓ_a, splits₁, splits₂, hsp, hpart'⟩ |
            ⟨ℓ_r', v_k_pre, splits₁, splits₂, hsp, hpart', hmem_v, hmem_pre, hnoShr_fn, hsubst_fn⟩
          · let h_s_l := h_loan.append (Hole.ValHole.prepend .loanShr vh_v)
            have hlook_s_l : Ω_l.lookup h_s_l = some (.loanShr ℓ_s w) := by
              rw [State.lookup_append hlook, Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
            have hw_upd_l : (Val.loanShr ℓ₀ v).update (Hole.ValHole.prepend .loanShr vh_v) w = some (.loanShr ℓ₀ v') := by
              rw [Val.update_prepend]; simp [hupd_v]
            have hupd_s_l_eq : Ω_l.update h_s_l w = Ω_l.update h_loan (.loanShr ℓ₀ v') :=
              State.update_append hlook _ hw_upd_l
            obtain ⟨Ω'_l, hupd_loan_l', hlook_loan'_l⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v')
            have hupd_s_l : Ω_l.update h_s_l w = some Ω'_l := by rw [hupd_s_l_eq, hupd_loan_l']
            have hnotAbs_loan : h_loan.insideAbs = Bool.false := by
              have hnot := hnotAbs'
              rwa [Hole.insideAbs_append] at hnot
            have hnotAbs_s_l : h_s_l.insideAbs = Bool.false := by
              rw [Hole.insideAbs_append]; exact hnotAbs_loan
            have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s :=
              hnoBor_of_ne (fun _ hp heq =>
                hnotMem hnodupInner (heq ▸ hpart'.splits_fst_sublist_allLoansShr.subset (List.mem_map_of_mem hp)))
            have hstep_l : IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l :=
              Or.inr ⟨h_s_l, ℓ_s, w, hnotAbs_s_l, hlook_s_l, hnoBor_l, hupd_s_l⟩
            have hupd'_loan : Ω'_l.update h_loan (.loanShr ℓ₁ v_fresh') = some Ω'₁ := by
              rw [State.update_idem hupd_loan_l' _, hupd_l_1]
            have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := huniq.of_update hupd_loan_l'
            have hpart'' : SharedReborrowVal Ω'_l v' v_keep v_fresh' splits :=
              hpart'.mono_freshSym (fun _ hf => endSharedLoan_step_preserves_freshSym hstep_l hf)
            have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
              endSharedLoan_step_preserves_freshLoan hstep_l hfreshLoan
            have hfreshAbs' : Ω'_l.FreshAbsId absId :=
              endSharedLoan_step_preserves_freshAbsId hstep_l hfreshAbs
            have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 :=
              fun p hp => endSharedLoan_step_preserves_freshLoan hstep_l (hfreshSplits p hp)
            have hnodupInner' : v'.allLoansShr.Nodup := hsub.nodup hnodupInner
            have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
                ∀ ℓ' ∈ v'.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
              intro Ω'_c hupd_c' ℓ' hmem
              have hupd_c : Ω_l.update h_loan (.lit .unit) = some Ω'_c := by
                rw [← State.update_idem hupd_loan_l' (.lit .unit), hupd_c']
              exact huniqInner Ω'_c hupd_c ℓ' (hsub.subset hmem)
            rw [hΩ'_eq]; dsimp only [A]; rw [← hvf_ty_eq]
            exact ⟨Ω'_l, hstep_l,
              StateRelM.reborrowSharedLoan hlook_loan'_l hpart'' hfreshLoan' hfreshAbs' hupd'_loan hnoLoanShr' hrew' hnoMut'
                hnodupInner' huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'⟩
          · have hsub_sp := sublist_append_of_eq_append_cons hsp
            have hmem_as : (ℓ_a, ℓ_s) ∈ splits := by
              rw [hsp]; exact List.mem_append_right _ List.mem_cons_self
            have hfresh_s : Ω_l.FreshLoan ℓ_s := hfreshSplits (ℓ_a, ℓ_s) hmem_as
            have hrewSplits_sp : RewriteBorrowShrList (splits₁ ++ (ℓ_a, ℓ_s) :: splits₂) Ω'₂ Ω_r_mid :=
              hsp ▸ hrewSplits'
            obtain ⟨Ω_mid_r, hrewSplits_sub, hrew_last⟩ :=
              RewriteBorrowShrList.extract_split hrewSplits_sp (fun p hp =>
                ne_of_mem_allLoansShr_of_freshLoan hlook
                  (hmem_fst_splits p (by rw [hsp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)))
                  hfresh_s)
            have heq_mid : Ω_mid_r = Ω_r_mid :=
              RewriteBorrowShr.eq_of_not_containsBorrowShrRes hrew_last hnoBor_mid
            subst heq_mid
            rw [hΩ'_eq]; dsimp only [A]; rw [← hvf_ty_eq]
            exact ⟨Ω_l, Or.inl rfl,
              StateRelM.reborrowSharedLoan hlook hpart' hfreshLoan hfreshAbs hupd_l_1 hnoLoanShr' hrew' hnoMut'
                hnodupInner huniqInner huniq
                (fun p hp => hfreshSplits p (hsub_sp.subset hp))
                (fun p hp => hneSplits p (hsub_sp.subset hp))
                ((hsub_sp.map Prod.snd).nodup hnodupSplits)
                hrewSplits_sub⟩
          · have hsub_sp := sublist_append_of_eq_append_cons hsp
            have hmem_sr : (ℓ_s, ℓ_r') ∈ splits := by
              rw [hsp]; exact List.mem_append_right _ List.mem_cons_self
            have hfresh_r' : Ω_l.FreshLoan ℓ_r' := hfreshSplits (ℓ_s, ℓ_r') hmem_sr
            have hne_r'_1 : ℓ_r' ≠ ℓ₁ := hneSplits (ℓ_s, ℓ_r') hmem_sr
            have hne_r'_sub : ∀ p ∈ splits₁ ++ splits₂, ℓ_r' ≠ p.2 :=
              ne_snd_of_nodup_map_snd_append_cons hsp hnodupSplits
            have hrewSplits_sp : RewriteBorrowShrList (splits₁ ++ (ℓ_s, ℓ_r') :: splits₂) Ω'₂ Ω_r_mid :=
              hsp ▸ hrewSplits'
            obtain ⟨Ω_mid_r, hrewSplits_sub, hrew_last⟩ :=
              RewriteBorrowShrList.extract_split hrewSplits_sp (fun p hp =>
                ne_of_mem_allLoansShr_of_freshLoan hlook
                  (hmem_fst_splits p (by rw [hsp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)))
                  hfresh_r')
            let A_pre : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh'.ty, .loanShr ℓ₀ v_k_pre] }
            have hrel₁ : StateRelM 0 Ω_l (Ω_mid_r.pushAbs A_pre) :=
              StateRelM.reborrowSharedLoan hlook hpart' hfreshLoan hfreshAbs hupd_l_1 hnoLoanShr' hrew' hnoMut'
                hnodupInner huniqInner huniq
                (fun p hp => hfreshSplits p (hsub_sp.subset hp))
                (fun p hp => hneSplits p (hsub_sp.subset hp))
                ((hsub_sp.map Prod.snd).nodup hnodupSplits)
                hrewSplits_sub
            have hloan_no_r' := hfresh_r'.containsLoan_false_of_lookup hlook
            simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hloan_no_r'
            obtain ⟨hne_0_r', hv_no_r'⟩ := hloan_no_r'
            obtain ⟨hvkp_no_r', hvf'_no_r'⟩ :=
              hpart'.containsLoan_false_of_ne hv_no_r' (fun p hp => (hne_r'_sub p hp).symm)
            have hfresh_r'_1 : Ω'₁.FreshLoan ℓ_r' :=
              State.FreshLoan.of_update hfresh_r' hupd_l_1
                (by simp [Val.containsLoan, hne_r'_1, hvf'_no_r'])
            have hfresh_r'_2 : Ω'₂.FreshLoan ℓ_r' :=
              RewriteBorrowShrRes.preserves_freshLoan_of_ne hne_r'_1 hrew' hfresh_r'_1
            have hfresh_r'_mid : Ω_mid_r.FreshLoan ℓ_r' :=
              RewriteBorrowShrList.preserves_freshLoan_of_ne hne_r'_sub hrewSplits_sub hfresh_r'_2
            have hfresh_r'_push : (Ω_mid_r.pushAbs A_pre).FreshLoan ℓ_r' :=
              hfresh_r'_mid.pushAbs (by
                simp [A_pre, RegionAbs.containsLoan, Val.containsLoan,
                  hne_r'_1, hne_0_r', hvkp_no_r'])
            obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
            obtain ⟨hc_ls, hc_lm, hc_bm⟩ := huniqInner Ω_c hupd_c ℓ_s hmem_v
            obtain ⟨hvkp_lm, hvkp_bm, hvf'_lm, hvf'_bm⟩ := hpart'.containsLoanMut_BorrowMut_false ℓ_s
            obtain ⟨h1_lm, h1_bm⟩ :=
              noLoanMut_BorrowMut_of_update_loanShr huniq hupd_c hupd_l_1 hc_lm hc_bm hvf'_lm hvf'_bm
            have hmid_lm : ¬ Ω_mid_r.containsLoanMut ℓ_s :=
              RewriteBorrowShrList.preserves_noLoanMut hrewSplits_sub (RewriteBorrowShrRes.preserves_noLoanMut hrew' h1_lm)
            have hmid_bm : ¬ Ω_mid_r.containsBorrowMut ℓ_s :=
              RewriteBorrowShrList.preserves_noBorrowMut hrewSplits_sub (RewriteBorrowShrRes.preserves_noBorrowMut hrew' h1_bm)
            have hpush_lm : ¬ (Ω_mid_r.pushAbs A_pre).containsLoanMut ℓ_s :=
              State.not_containsLoanMut_pushAbs hmid_lm
                (by simp [A_pre, RegionAbs.containsLoanMut, Val.containsLoanMut, hvkp_lm])
            have hpush_bm : ¬ (Ω_mid_r.pushAbs A_pre).containsBorrowMut ℓ_s :=
              State.not_containsBorrowMut_pushAbs hmid_bm
                (by simp [A_pre, RegionAbs.containsBorrowMut, Val.containsBorrowMut, hvkp_bm])
            have hpush_ls : (Ω_mid_r.pushAbs A_pre).containsLoanShr ℓ_s :=
              Or.inr ⟨A_pre, by simp [State.pushAbs], by
                simp [A_pre, RegionAbs.containsLoanShr, Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hmem_pre]⟩
            have hvalid_s_push : (Ω_mid_r.pushAbs A_pre).ValidSubstLoan ℓ_s :=
              Or.inr ⟨hpush_ls, hpush_lm, hpush_bm⟩
            have hne_sp_s : ∀ p ∈ splits, p.2 ≠ ℓ_s :=
              fun p hp => (ne_of_mem_allLoansShr_of_freshLoan hlook hmem_v (hfreshSplits p hp)).symm
            obtain ⟨hvk_ls, hvf'_ls⟩ := hnoShr_fn hnodupInner hne_sp_s
            have h1_ls : ¬ Ω'₁.containsLoanShr ℓ_s :=
              noLoanShr_of_update_loanShr huniq hupd_c hupd_l_1 hne₁ hc_ls hvf'_ls
            have hrmid_ls : ¬ Ω_r_mid.containsLoanShr ℓ_s :=
              RewriteBorrowShrList.preserves_noLoanShr hrewSplits' (RewriteBorrowShrRes.preserves_noLoanShr hrew' h1_ls)
            have hrmid_lm : ¬ Ω_r_mid.containsLoanMut ℓ_s :=
              RewriteBorrowShr.preserves_noLoanMut hrew_last hmid_lm
            have hrmid_bm : ¬ Ω_r_mid.containsBorrowMut ℓ_s :=
              RewriteBorrowShr.preserves_noBorrowMut hrew_last hmid_bm
            have hfresh_s_rmid : Ω_r_mid.FreshLoan ℓ_s :=
              State.freshLoan_of_not_parts hrmid_lm hrmid_bm hrmid_ls hnoBor_mid
            have hne_r'_s : ℓ_r' ≠ ℓ_s := hne_sp_s (ℓ_s, ℓ_r') hmem_sr
            have hmid_subst : Ω_mid_r.substLoan ℓ_r' ℓ_s = Ω_r_mid := by
              rw [← RewriteBorrowShr.substLoan_eq hne_r'_s hrew_last,
                  State.substLoan_eq_self_of_freshLoan hfresh_s_rmid]
            obtain ⟨hvk_lm, hvk_bm, _, _⟩ := hpart.containsLoanMut_BorrowMut_false ℓ_s
            have hvk_no_loan : v_keep.containsLoan ℓ_s = Bool.false :=
              Val.containsLoan_false_of_parts hvk_lm hvk_bm hvk_ls hvk_no
            have hA_subst : A_pre.substLoan ℓ_r' ℓ_s = A := by
              simp [A_pre, A, hvf_ty_eq, RegionAbs.substLoan, Val.substLoan,
                beq_false_of_ne hne₁.symm, beq_false_of_ne hne₀.symm, hsubst_fn hvk_no_loan]
            have hsubst_eq : (Ω_mid_r.pushAbs A_pre).substLoan ℓ_r' ℓ_s = Ω'_r := by
              rw [State.pushAbs_substLoan, hmid_subst, hA_subst, ← hΩ'_eq]
            have hrel₂ : StateRelM 0 (Ω_mid_r.pushAbs A_pre) Ω'_r := by
              rw [← hsubst_eq]
              exact StateRelM.substLoan hfresh_r'_push hvalid_s_push
            exact ⟨Ω_l, Or.inl rfl, .trans hrel₁ hrel₂⟩
      · have hdisj : h_loan.Disjoint h_s' := ⟨hp_ls, hp_s⟩
        obtain ⟨Ω'_l, hstep_l_fn, hlook'_loan, hupd'_loan, huniq'_loan, hlook_s_l, hupd_s_l⟩ :=
          endSharedLoan_comm_disjoint_loanShr hdisj hnotAbs' hlook hupd huniq hlook_s' hupd_s'
        have hne_all : ∀ ℓ' ∈ v.allLoansShr, ℓ' ≠ ℓ_s := fun ℓ' hmem =>
          ne_of_mem_allLoansShr_disjoint_loanShr hlook hlook_s_l hdisj hnotAbs'
            (fun Ω_c hc ℓ' hm => (huniqInner Ω_c hc ℓ' hm).1) hmem
        have hstep_l : IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l :=
          hstep_l_fn (hnoBor_of_ne (fun p hp => (hne_all p.1 (hmem_fst_splits p hp)).symm))
        have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh splits :=
          hpart.mono_freshSym (fun _ hf => endSharedLoan_step_preserves_freshSym hstep_l hf)
        have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
          endSharedLoan_step_preserves_freshLoan hstep_l hfreshLoan
        have hfreshAbs' : Ω'_l.FreshAbsId absId :=
          endSharedLoan_step_preserves_freshAbsId hstep_l hfreshAbs
        have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 :=
          fun p hp => endSharedLoan_step_preserves_freshLoan hstep_l (hfreshSplits p hp)
        have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
            ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
          intro Ω'_c hupd_c' ℓ' hmem
          exact endSharedLoan_preserve_noLoanShrMut_disjoint
            hdisj hnotAbs' hlook hlook_s_l hupd_s_l (hne_all ℓ' hmem)
            (fun Ω_c hc => huniqInner Ω_c hc ℓ' hmem) Ω'_c hupd_c'
        rw [hΩ'_eq]
        exact ⟨Ω'_l, hstep_l,
          StateRelM.reborrowSharedLoan hlook'_loan hpart' hfreshLoan' hfreshAbs' hupd'_loan hnoLoanShr' hrew' hnoMut'
            hnodupInner huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'⟩

theorem RewriteBorrowShr.absSumCnt_countLoanShr_eq {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) :
    absSumCnt (Val.countLoanShr ℓ) Ω₂.abs = absSumCnt (Val.countLoanShr ℓ) Ω₁.abs := by
  induction hrew with
  | refl => rfl
  | @step Ω_prev Ω_curr h _ hprev hlook hupd huniq ih =>
    obtain ⟨hf, ht⟩ := state_update_hole_balance (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq
    cases hin : h.insideAbs with
    | false =>
      have habs := State.update_abs_eq_of_not_insideAbs hin hupd
      rw [habs, ih]
    | true =>
      have hbal := (ht hin).2.2
      simp only [Val.countLoanShr] at hbal
      omega

theorem endSharedLoan_not_insideAbs_comm_reborrowMutBorrow
    {Ω_l Ω₁ Ω'_r : State} {h_m : Hole} {ℓ₀ ℓ₁ : Loan} {v_m : Val} {τ_m : Ty} {u : Unnamed}
    (hlook_m : Ω_l.lookup h_m = some (.borrowMut ℓ₀ v_m))
    (hfresh₁ : Ω_l.FreshLoan ℓ₁)
    (hupd_m : Ω_l.update h_m (.borrowMut ℓ₁ v_m) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (hsize_m : v_m.sizeof = τ_m.sizeof)
    (huniq_m : h_m.UniqueAbsIn Ω_l)
    (hty_m : EqUpToRegions (stateValTy Ω_l v_m) τ_m)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ_m))) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  let w_u : Val := .borrowMut ℓ₀ (.loanMut ℓ₁ τ_m)
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.reborrowMutBorrow hlook_m hfresh₁ hupd_m hfreshAnon hsize_m huniq_m hty_m⟩
  · have hlook_wu : (Ω₁.set (.unnamed u) w_u).lookup (.id (.unnamed u)) = some w_u :=
      State.set_self Ω₁ (.unnamed u) w_u
    have hroot_s : h_s.root ≠ .id (.unnamed u) := by
      intro hr
      obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_s
      rw [hr, Hole.ofRoot] at h_eq
      have hl := hlook_s
      rw [h_eq, State.lookup_append hlook_wu] at hl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Val.lookup, w_u] at hl
      · rw [Val.lookup_prepend] at hl
        cases δ <;> simp [Val.lookup, w_u] at hl
        rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ', _, rfl⟩
        · simp [Val.lookup] at hl
        · rw [Val.lookup_prepend] at hl; cases δ' <;> simp [Val.lookup] at hl
    have hlook_s1 : Ω₁.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rwa [State.lookup_set_ne_root Ω₁ w_u hroot_s] at hlook_s
    rw [State.update_set_ne_root Ω₁ w_u v_s hroot_s] at hupd_s
    rcases Option.map_eq_some_iff.mp hupd_s with ⟨Ω'₁, hupd_s1, rfl⟩
    have hfreshAnon' : Ω'₁ (.unnamed u) = Option.none := by
      rw [State.update_apply_ne_root hupd_s1 hroot_s, hfreshAnon]
    have hnoBor_1 : ¬ Ω₁.containsBorrowShrRes ℓ_s := by
      rintro (⟨id', z, hg, hc⟩ | hA)
      · by_cases hid : id' = .unnamed u
        · subst hid; rw [hfreshAnon] at hg; cases hg
        · exact hnoBor_s (Or.inl ⟨id', z, by rw [State.set_ne Ω₁ w_u hid, hg], hc⟩)
      · exact hnoBor_s (Or.inr hA)
    have hupd_inv : Ω₁.update h_m (.borrowMut ℓ₀ v_m) = some Ω_l := by
      rw [State.update_idem hupd_m]
      exact State.update_self_of_lookup_uniqueAbsIn huniq_m hlook_m
    have hc_bm : (Val.borrowMut ℓ₁ v_m).containsBorrowShrRes ℓ_s = Bool.false :=
      Val.containsBorrowShrRes_false_of_lookup_not (State.lookup_of_update hupd_m) hnoBor_1
    have hc_bm0 : (Val.borrowMut ℓ₀ v_m).containsBorrowShrRes ℓ_s = Bool.false := by
      simpa [Val.containsBorrowShrRes] using hc_bm
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s :=
      State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_1 hc_bm0
    have hty_m_val : EqUpToRegions v_m.ty τ_m := eqUpToRegions_stateValTy_iff.mp hty_m
    have hm : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω_l Ω₁ :=
      ⟨huniq_m, hfresh₁, v_m, hlook_m, hupd_m, hsize_m, hty_m_val⟩
    by_cases hp_m : h_s.IsPrefixOf h_m
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_m
      cases hloan_l_opt : Ω_l.lookup h_s with
      | none => rw [State.lookup_append_none hloan_l_opt] at hlook_m; contradiction
      | some w_l =>
        have hw_look : w_l.lookup vh = some (.borrowMut ℓ₀ v_m) := by
          rwa [State.lookup_append hloan_l_opt] at hlook_m
        obtain ⟨w_r, hw_upd, hupd_loan_1⟩ := State.update_append_inv hloan_l_opt vh hupd_m
        have hw_r_eq : w_r = .loanShr ℓ_s v_s :=
          Option.some.inj ((State.lookup_of_update hupd_loan_1).symm.trans hlook_s1)
        subst hw_r_eq
        obtain ⟨v_sl, vh', rfl, rfl, hv_look, hv_upd⟩ :=
          Val.loanShr_of_update_ne_loanShr hw_look hw_upd (by rintro ⟨⟩)
        obtain ⟨Ω'_l, hupd_l, hlook_l'_s⟩ := State.update_lookup_self hloan_l_opt v_sl
        have hlook_new : Ω'_l.lookup (h_s.append vh') = some (.borrowMut ℓ₀ v_m) := by
          rw [State.lookup_append hlook_l'_s]; exact hv_look
        have hupd_new : Ω'_l.update (h_s.append vh') (.borrowMut ℓ₁ v_m) = some Ω'₁ := by
          have h1 := State.update_append hlook_l'_s vh' hv_upd
          have h2 := State.update_idem hupd_l v_s
          have h3 := State.update_idem hupd_loan_1 v_s
          rw [h1, h2, ← h3, hupd_s1]
        have hnotAbs_new : (h_s.append vh').insideAbs = Bool.false := by
          rw [Hole.insideAbs_append]; exact hnotAbs
        have huniq_new : (h_s.append vh').UniqueAbsIn Ω'_l :=
          Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_new
        have hvs_no : v_sl.containsLoan ℓ₁ = Bool.false := by
          have hc := hfresh₁.containsLoan_false_of_lookup hloan_l_opt
          simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
        have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
          State.FreshLoan.of_update hfresh₁ hupd_l hvs_no
        exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_s, v_sl, hnotAbs, hloan_l_opt, hnoBor_l, hupd_l⟩,
          StateRelM.reborrowMutBorrow hlook_new hfreshLoan' hupd_new hfreshAnon' hsize_m huniq_new
            (eqUpToRegions_stateValTy_iff.mpr hty_m_val)⟩
    · have hvs_no_1 : v_s.containsLoan ℓ₁ = Bool.false := by
        by_cases hp : h_m.IsPrefixOf h_s
        · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
          rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
          · exact False.elim (hp_m (Hole.isPrefixOf_refl h_m))
          · have hl := hlook_s1
            rw [State.lookup_append (State.lookup_of_update hupd_m), Val.lookup_prepend] at hl
            cases δ <;> simp [Val.lookup] at hl
            have hl' : Ω_l.lookup (h_m.append (Hole.ValHole.prepend .borrowMut vh')) = some (.loanShr ℓ_s v_s) := by
              rw [State.lookup_append hlook_m, Val.lookup_prepend]; simpa [Val.lookup] using hl
            have hc := hfresh₁.containsLoan_false_of_lookup hl'
            simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
        · have hdisj : h_m.Disjoint h_s := ⟨hp, hp_m⟩
          have hlook_sl : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
            rwa [State.lookup_of_update_disjoint hdisj hupd_m] at hlook_s1
          have hc := hfresh₁.containsLoan_false_of_lookup hlook_sl
          simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
      obtain ⟨Ω'_l, hlook_l, hupd_l, hm'⟩ :=
        hm.step_pullback hlook_s1 hupd_s1 hp_m rfl hvs_no_1
      obtain ⟨huniq'_m, hfresh'₁, v'_m, hlook'_m, hupd'_m, hsize'_m, hty'_m⟩ := hm'
      exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
        StateRelM.reborrowMutBorrow hlook'_m hfresh'₁ hupd'_m hfreshAnon' hsize'_m huniq'_m
          (eqUpToRegions_stateValTy_iff.mpr hty'_m)⟩

theorem Val.containsBorrowShrRes_false_of_hasNoBorrows {v : Val}
    (hv : v.hasNoBorrows = Bool.true) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v <;> simp_all [Val.hasNoBorrows, Val.containsBorrowShrRes]

theorem endSharedLoan_not_insideAbs_comm_abs_only_m
    {m : Nat} {Ω_l Ω_r Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_r.lookup h = some (.loanShr ℓ v))
    (hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ)
    (hupd : Ω_r.update h v = some Ω'_r)
    (henv : Ω_r.env = Ω_l.env)
    (hstep : ∀ x : State, StateRelM m { x with abs := Ω_l.abs } { x with abs := Ω_r.abs }) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM m Ω'_l Ω'_r := by
  have hlook_l : Ω_l.lookup h = some (.loanShr ℓ v) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotAbs, hlook]
  obtain ⟨hupd_l, habs_eq⟩ := State.update_of_env_eq_not_insideAbs henv hnotAbs hupd
  have hrel_step := hstep Ω'_r
  rw [State.with_abs_eq_self habs_eq.symm] at hrel_step
  exact ⟨{ Ω'_r with abs := Ω_l.abs },
    Or.inr ⟨h, ℓ, v, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
    hrel_step⟩

theorem endSharedLoan_not_insideAbs_comm_toSymbolic_m
    {Ω_l Ω_r Ω'_r : State} {h_sym h : Hole} {v_sym : Val} {σ : SymId} {τ : Ty}
    {ℓ : Loan} {v_r : Val}
    (hlook_sym : Ω_l.lookup h_sym = some v_sym)
    (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : Ω_l.FreshSym σ)
    (hupd_sym : Ω_l.update h_sym (.sym σ τ) = some Ω_r)
    (hsize_sym : v_sym.sizeof = τ.sizeof)
    (hty_sym : v_sym.ty = τ)
    (huniq_sym : ∀ absId, h_sym.root.absId? = some absId → Ω_l.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_r.lookup h = some (.loanShr ℓ v_r))
    (hnoBor : ¬ Ω_r.containsBorrowShrRes ℓ)
    (hupd : Ω_r.update h v_r = some Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have huniq_in : h_sym.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_iff_countP.mpr huniq_sym
  have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ τ) := State.lookup_of_update hupd_sym
  have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ :=
    State.not_containsBorrowShrRes_of_lookup_false_update hlook_sym hupd_sym
      (Val.containsBorrowShrRes_false_of_isPlainVal hplain_sym ℓ) huniq_sym hnoBor
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ) hlook with
    ⟨vh, rfl⟩ | hdisj
  · cases hlook_l : Ω_l.lookup h with
    | none =>
      rw [State.lookup_append_none hlook_l] at hlook_sym
      contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some v_sym := by
        rwa [State.lookup_append hlook_l] at hlook_sym
      obtain ⟨w_r, hw_upd, hupd_h_r⟩ := State.update_append_inv hlook_l vh hupd_sym
      have hw_r_eq : w_r = .loanShr ℓ v_r := by
        have hlr := State.lookup_of_update hupd_h_r
        rw [hlook] at hlr
        exact (Option.some.inj hlr).symm
      subst hw_r_eq
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_eq_loanShr hw_look hw_upd
      obtain ⟨Ω'_l, hupd_l, hlook'_l⟩ := State.update_lookup_self hlook_l v_l
      have hlook_vl : Ω_l.lookup (.step h .loanShr) = some v_l := by simp [State.lookup, hlook_l]
      have hfresh'_l : Ω'_l.FreshSym σ :=
        State.FreshSym.of_update hfresh_sym hupd_l
          (hfresh_sym.containsSym_false_of_lookup hlook_vl)
      have hlook'_vh : Ω'_l.lookup (h.append vh') = some v_sym := by
        rw [State.lookup_append hlook'_l]
        exact hv_look
      have hupd'_vh : Ω'_l.update (h.append vh') (.sym σ τ) = some Ω'_r := by
        rw [State.update_append hlook'_l vh' hv_upd]
        exact (State.update_idem hupd_l v_r).trans ((State.update_idem hupd_h_r v_r).symm.trans hupd)
      exact ⟨Ω'_l,
        Or.inr ⟨h, ℓ, v_l, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
        StateRelM.toSymbolic hlook'_vh hplain_sym hfresh'_l hupd'_vh hsize_sym hty_sym
          (Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; exact hnotAbs))⟩
  · have hlook_l : Ω_l.lookup h = some (.loanShr ℓ v_r) := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_sym] at hlook
    obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l v_r
    obtain ⟨Ω_end, hcomm₁, hcomm₂⟩ := State.update_comm_of_disjoint hdisj hupd_sym hupd_l
    rw [hupd] at hcomm₁
    injection hcomm₁ with hEq; subst hEq
    have hlook'_sym : Ω'_l.lookup h_sym = some v_sym := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd_l, hlook_sym]
    have hlook_vr : Ω_l.lookup (.step h .loanShr) = some v_r := by simp [State.lookup, hlook_l]
    have hfresh'_l : Ω'_l.FreshSym σ :=
      State.FreshSym.of_update hfresh_sym hupd_l
        (hfresh_sym.containsSym_false_of_lookup hlook_vr)
    exact ⟨Ω'_l,
      Or.inr ⟨h, ℓ, v_r, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
      StateRelM.toSymbolic hlook'_sym hplain_sym hfresh'_l hcomm₂ hsize_sym hty_sym
        (huniq_in.of_update hupd_l)⟩

theorem endSharedLoan_not_insideAbs_comm_toAbs_m
    {Ω_l Ω'_r : State} {u : Unnamed} {v_u : Val} {As : List RegionAbs}
    (hlook_u : Ω_l (.unnamed u) = some v_u)
    (htoAbs : ToAbs v_u As)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfreshAbs : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs ((Ω_l.erase (.unnamed u)).pushAbsList As) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  let Ω_e := Ω_l.erase (.unnamed u)
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook, hnoBor, hupd⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.toAbs hlook_u htoAbs hnodup hfreshAbs⟩
  · have hlook_e : Ω_e.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotAbs, hlook]
    have hne_s : h_s.root ≠ .id (.unnamed u) := by
      intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_s
      rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup, Ω_e])] at hlook_e
      cases hlook_e
    have hlook_l : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rwa [State.lookup_erase_ne_root Ω_l hne_s] at hlook_e
    obtain ⟨hupd_e, habs_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotAbs hupd
    rw [State.update_erase_ne_root Ω_l v_s hne_s, Option.map_eq_some_iff] at hupd_e
    obtain ⟨Ω'_l, hupd_l, h'_eq⟩ := hupd_e
    have hvu_no : v_u.containsBorrowShrRes ℓ_s = Bool.false := by
      cases hc : v_u.containsBorrowShrRes ℓ_s with
      | false => rfl
      | true =>
        have ⟨A, hA, hAc⟩ := (ToAbs.containsBorrowShrRes_iff htoAbs ℓ_s).mpr hc
        exact False.elim (hnoBor (Or.inr ⟨A, by simp [State.pushAbsList, hA], hAc⟩))
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
      rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases hid : id = .unnamed u
        · subst hid
          rw [hg] at hlook_u; injection hlook_u with e; subst e
          rw [hvu_no] at hc; cases hc
        · have hg' : Ω_e.get? id = some z := by
            change (Ω_l.erase (.unnamed u)) id = some z
            rw [State.erase_apply]
            simp [hid, hg]
          exact hnoBor (Or.inl ⟨id, z, hg', hc⟩)
      · exact hnoBor (Or.inr ⟨B, by simp [State.pushAbsList, hB], hc⟩)
    have hlook'_u : Ω'_l (.unnamed u) = some v_u := by
      rw [State.update_apply_ne_root hupd_l hne_s, hlook_u]
    have habs'_l : Ω'_l.abs = Ω_l.abs := (State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_l) rfl hnotAbs hupd_l).2
    have hfreshAbs' : ∀ A ∈ As, Ω'_l.FreshAbsId A.absId := fun A hA ⟨B, hB, hid⟩ =>
      hfreshAbs A hA ⟨B, habs'_l ▸ hB, hid⟩
    have hΩ'_r_eq : Ω'_r = (Ω'_l.erase (.unnamed u)).pushAbsList As := by
      apply State.ext
      · intro id
        exact (congrArg (fun s : State => s id) h'_eq).symm
      · simp only [State.pushAbsList, State.erase_abs, habs'_l]; exact habs_u
    rw [hΩ'_r_eq]
    exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩, StateRelM.toAbs hlook'_u htoAbs hnodup hfreshAbs'⟩

theorem endSharedLoan_not_insideAbs_comm_moveValue_m
    {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r Ω'_r : State}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook, hnoBor, hupd⟩
  · exact ⟨Ω_l, Or.inl rfl, hm.toStateRelM⟩
  · have hbot : ∀ vh, (Val.loanShr ℓ_s v_s).lookup vh = some (.bot τ_mv) →
        ∃ δ vh', vh = Hole.ValHole.prepend δ vh' ∧ δ.isBorrowed = Bool.true := by
      intro vh hl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · nomatch hl
      · rw [Val.lookup_prepend] at hl
        cases δ <;> simp [Val.lookup] at hl
        exact ⟨.loanShr, vh', rfl, rfl⟩
    obtain ⟨Ω'_l, hlook_l, hupd_l, hm'⟩ := hm.step_pullback hlook hupd hbot rfl (Or.inr rfl)
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := hm.not_containsBorrowShrRes hnoBor
    have hnotAbs_l : (h_s.replaceIdRoot (.unnamed u) h_mv).insideAbs = Bool.false := by
      obtain ⟨_, h_notAbs, _⟩ := hm
      rw [Hole.insideAbs_replaceIdRoot h_notAbs, hnotAbs]
    exact ⟨Ω'_l, Or.inr ⟨h_s.replaceIdRoot (.unnamed u) h_mv, ℓ_s, v_s, hnotAbs_l, hlook_l, hnoBor_l, hupd_l⟩, hm'.toStateRelM⟩

theorem endSharedLoan_not_insideAbs_comm_freshMutLoan_m
    {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r Ω'_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook, hnoBor, hupd⟩
  · exact ⟨Ω_l, Or.inl rfl, hm.toStateRelM⟩
  · have hne_u : h_s ≠ .id (.unnamed u) := by
      intro hEq; subst hEq; obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hm
      simp [State.lookup] at hlook
    have hlm_guard : ∀ vh, (Val.loanShr ℓ_s v_s).lookup vh = some (.loanMut ℓ_m τ_m) →
        vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh' := by
      intro vh hl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · nomatch hl
      · rw [Val.lookup_prepend] at hl
        cases δ <;> simp [Val.lookup] at hl
        exact And.intro (by cases vh' <;> intro contra <;> injection contra) ⟨vh', rfl⟩
    have hno_lm : v_s.containsLoan ℓ_m = Bool.false := by
      obtain ⟨hnotSV, _, hfreshL, v_m, Ω₁, hlook_m, hupd_m, _, _, _, hEq⟩ := hm
      by_cases hroot : h_s.root = .id (.unnamed u)
      · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_s
        rw [hroot, Hole.ofRoot] at h_eq
        have hl := hlook
        have hset : (Ω₁.set (.unnamed u) (Val.borrowMut ℓ_m v_m)).lookup (.id (.unnamed u)) = some (Val.borrowMut ℓ_m v_m) :=
          State.set_self Ω₁ (.unnamed u) (Val.borrowMut ℓ_m v_m)
        rw [h_eq, hEq, State.lookup_append hset] at hl
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · exact False.elim (hne_u h_eq)
        · rw [Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hc := hfreshL.containsLoan_false_of_lookup (h := h_m.append vh') (by rw [State.lookup_append hlook_m vh']; exact hl)
          simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
      · have hl := hlook
        rw [hEq, State.lookup_set_ne_root Ω₁ (Val.borrowMut ℓ_m v_m) hroot] at hl
        rcases Hole.trichotomy_of_lookup_isAtomic (State.lookup_of_update hupd_m) (Val.isAtomic_loanMut ℓ_m) hl with ⟨vh, heq⟩ | hd
        · exfalso
          have hlook_m' := State.lookup_of_update hupd_m
          have hl' : Ω₁.lookup (h_s.append vh) = (Val.loanShr ℓ_s v_s).lookup vh := State.lookup_append hl vh
          rw [← heq] at hl'
          rw [hlook_m'] at hl'
          have hl'' : (Val.loanShr ℓ_s v_s).lookup vh = some (.loanMut ℓ_m τ_m) := hl'.symm
          obtain ⟨_, ⟨vh', rfl⟩⟩ := hlm_guard vh hl''
          rw [heq, Hole.append_prepend, Hole.insideSharedValue_step_loanShr_append] at hnotSV
          cases hnotSV
        · have hlook_l : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
            rw [State.lookup_of_update_disjoint hd hupd_m] at hl
            exact hl
          have hc := hfreshL.containsLoan_false_of_lookup hlook_l
          simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
    obtain ⟨Ω'_l, hlook_l, hupd_l, hm'⟩ := hm.step_pullback hlook hupd hne_u hlm_guard rfl hno_lm
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := hm.not_containsBorrowShrRes hnoBor
    have hnotAbs_l : (h_s.unwrapIdBorrowMut (.unnamed u) h_m).insideAbs = Bool.false := by
      obtain ⟨_, h_notAbs, _⟩ := hm
      rw [Hole.insideAbs_unwrapIdBorrowMut h_notAbs, hnotAbs]
    exact ⟨Ω'_l, Or.inr ⟨h_s.unwrapIdBorrowMut (.unnamed u) h_m, ℓ_s, v_s, hnotAbs_l, hlook_l, hnoBor_l, hupd_l⟩, hm'.toStateRelM⟩

theorem endSharedLoan_not_insideAbs_comm_anonValue_m
    {Ω_l Ω'_r : State} {u : Unnamed} {v_anon : Val}
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hclear : v_anon.isAnonClearable = true)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs (Ω_l.set (.unnamed u) v_anon) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  let Ω_r := Ω_l.set (.unnamed u) v_anon
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook, hnoBor, hupd⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.anonValue hfreshAnon hclear⟩
  · have hne_root : h_s.root ≠ .id (.unnamed u) :=
      State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ_s hlook (by simp [Val.containsLoan])
    rw [State.update_set_ne_root Ω_l v_anon v_s hne_root, Option.map_eq_some_iff] at hupd
    obtain ⟨Ω'_l, hupd_l, h'_eq⟩ := hupd
    have hlook_l : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rwa [State.lookup_set_ne_root _ _ hne_root] at hlook
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
      rintro (⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases heq : id = .unnamed u
        · subst heq
          rw [hg] at hfreshAnon; cases hfreshAnon
        · exact hnoBor (Or.inl ⟨id, w, by rw [State.set_ne Ω_l v_anon heq, hg], hc⟩)
      · exact hnoBor (Or.inr ⟨B, hB, hc⟩)
    exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩, by
      rw [← h'_eq]
      exact StateRelM.anonValue (by rw [State.update_apply_ne_root hupd_l hne_root, hfreshAnon]) hclear⟩

theorem endSharedLoan_not_insideAbs_comm_freshSharedBorrow_m
    {Ω_l Ω'_r : State} {h₀ : Hole} {ℓ₀ : Loan} {v₀ : Val} {u : Unnamed} {τ_b : Ty}
    (hlook₀ : Ω_l.lookup h₀ = some (.loanShr ℓ₀ v₀))
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hty_b : EqUpToRegions v₀.ty τ_b)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs (Ω_l.set (.unnamed u) (.borrowShr ℓ₀ τ_b)) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  let Ω_r := Ω_l.set (.unnamed u) (.borrowShr ℓ₀ τ_b)
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook, hnoBor, hupd⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.freshSharedBorrow hlook₀ hfreshAnon hty_b⟩
  · have hne_ℓ : ℓ_s ≠ ℓ₀ := by
      intro heq
      subst heq
      exact hnoBor (Or.inl ⟨.unnamed u, .borrowShr ℓ_s τ_b, State.set_self Ω_l (.unnamed u) (.borrowShr ℓ_s τ_b), by simp [Val.containsBorrowShrRes]⟩)
    have hne_root : h_s.root ≠ .id (.unnamed u) := by
      intro h_eq
      obtain ⟨vh, heq⟩ := Hole.exists_root_append h_s
      have hset_look : Ω_r.lookup (.id (.unnamed u)) = some (.borrowShr ℓ₀ τ_b) := State.set_self Ω_l (.unnamed u) (.borrowShr ℓ₀ τ_b)
      rw [heq, h_eq, Hole.ofRoot, State.lookup_append hset_look] at hlook
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · cases hlook
      · rw [Val.lookup_prepend] at hlook
        cases δ <;> simp [Val.lookup] at hlook
    rw [State.update_set_ne_root Ω_l (.borrowShr ℓ₀ τ_b) v_s hne_root, Option.map_eq_some_iff] at hupd
    obtain ⟨Ω'_l, hupd_l, h'_eq⟩ := hupd
    have hlook_l : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rwa [State.lookup_set_ne_root _ _ hne_root] at hlook
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
      rintro (⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases heq : id = .unnamed u
        · subst heq
          rw [hg] at hfreshAnon; cases hfreshAnon
        · exact hnoBor (Or.inl ⟨id, w, by rw [State.set_ne Ω_l (.borrowShr ℓ₀ τ_b) heq, hg], hc⟩)
      · exact hnoBor (Or.inr ⟨B, hB, hc⟩)
    have hlook'_₀ : ∃ h'₀ v'₀, Ω'_l.lookup h'₀ = some (.loanShr ℓ₀ v'₀) ∧ v'₀.ty = v₀.ty := by
      by_cases hp : h₀.IsPrefixOf h_s
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp only [Hole.append] at hlook_l; rw [hlook_l] at hlook₀; injection hlook₀ with heq; injection heq with heq2; cases heq2; cases hne_ℓ rfl
        · obtain ⟨w_l, hw_upd, hupd_hl⟩ := State.update_append_inv hlook₀ (Hole.ValHole.prepend δ vh') hupd_l
          have hl := hlook_l
          rw [State.lookup_append hlook₀, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          rw [Val.update_prepend] at hw_upd
          simp at hw_upd
          rcases hw_upd with ⟨v'₀, hv₀_upd, rfl⟩
          exact ⟨h₀, v'₀, State.lookup_of_update hupd_hl, Val.update_ty_eq hl hv₀_upd rfl⟩
      · by_cases hp_s : h_s.IsPrefixOf h₀
        · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_s
          rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
          · simp only [Hole.append] at hlook₀; rw [hlook₀] at hlook_l; injection hlook_l with heq; injection heq with heq2; cases heq2; cases hne_ℓ rfl
          · have hl := hlook₀
            rw [State.lookup_append hlook_l, Val.lookup_prepend] at hl
            cases δ <;> simp [Val.lookup] at hl
            have hlook'_₀ : Ω'_l.lookup (h_s.append vh') = some (.loanShr ℓ₀ v₀) := by
              rw [State.lookup_append (State.lookup_of_update hupd_l)]; exact hl
            exact ⟨h_s.append vh', v₀, hlook'_₀, rfl⟩
        · have hdisj : h₀.Disjoint h_s := ⟨hp, hp_s⟩
          exact ⟨h₀, v₀, by rw [State.lookup_of_update_disjoint hdisj.symm hupd_l, hlook₀], rfl⟩
    obtain ⟨h'₀, v'₀, hlook'₀_eq, hty_v'₀⟩ := hlook'_₀
    exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩, by
      rw [← h'_eq]
      exact StateRelM.freshSharedBorrow hlook'₀_eq
        (by rw [State.update_apply_ne_root hupd_l hne_root, hfreshAnon])
        (hty_v'₀ ▸ hty_b)⟩

theorem endSharedLoan_not_insideAbs_comm_substLoan_m
    {Ω_l Ω'_r : State} {ℓ_new ℓ_old : Loan}
    (hfresh_new : Ω_l.FreshLoan ℓ_new)
    (hvalid_old : Ω_l.ValidSubstLoan ℓ_old)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs (Ω_l.substLoan ℓ_new ℓ_old) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook, hnoBor, hupd⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.substLoan hfresh_new hvalid_old⟩
  · rw [State.lookup_substLoan, Option.map_eq_some_iff] at hlook
    obtain ⟨u_s, hlook_l, hu_s_eq⟩ := hlook
    cases u_s <;> simp [Val.substLoan] at hu_s_eq
    rename_i ℓ_l v_l
    rcases hu_s_eq with ⟨hℓ_l, rfl⟩
    have hℓ_l_beq : (if ℓ_l == ℓ_old then ℓ_new else ℓ_l) = ℓ_s := by
      by_cases h : ℓ_l = ℓ_old <;> simp_all
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_l := fun hc => by
      have hsub := State.containsBorrowShrRes_substLoan ℓ_new ℓ_old ℓ_l Ω_l hc
      rw [hℓ_l_beq] at hsub
      exact hnoBor hsub
    obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l v_l
    have hu_eq : Ω'_r = Ω'_l.substLoan ℓ_new ℓ_old := by
      have h := State.update_substLoan Ω_l h_s v_l ℓ_new ℓ_old
      simp only [hupd, hupd_l, Option.map_some, Option.some.injEq] at h
      exact h
    subst hu_eq
    have hvl_no_new : v_l.containsLoan ℓ_new = Bool.false := by
      have hc := hfresh_new.containsLoan_false_of_lookup hlook_l
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
    have hfresh_new' : Ω'_l.FreshLoan ℓ_new :=
      State.FreshLoan.of_update hfresh_new hupd_l hvl_no_new
    have huniq_s : h_s.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_insideAbs_false hnotAbs
    by_cases hEqOld : ℓ_l = ℓ_old
    · subst hEqOld
      have h1 := IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ_l).toHoleAdditive
        hlook_l hupd_l huniq_s rfl
      have h2 := IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ_l).toHoleAdditive
        hlook_l hupd_l huniq_s rfl
      have h4 := IsZeroOf.iff_of_update_eq (valHoleAdditive_countBorrowShrRes ℓ_l)
        hlook_l hupd_l huniq_s rfl
      rw [isZeroOf_countLoanMut_iff, isZeroOf_countLoanMut_iff] at h1
      rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at h2
      rw [isZeroOf_countBorrowShrRes_iff, isZeroOf_countBorrowShrRes_iff] at h4
      have hls_l : Ω_l.containsLoanShr ℓ_l := by
        apply Classical.byContradiction; intro hno
        exact IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ_l)
          hlook_l huniq_s (by simp [Val.countLoanShr])
          (isZeroOf_countLoanShr_iff.mpr hno)
      rcases hvalid_old with ⟨_, _, hn_ls, _⟩ | ⟨_, hn_lm, hn_bm⟩
      · exact False.elim (hn_ls hls_l)
      · have hn_lm' : ¬ Ω'_l.containsLoanMut ℓ_l := h1.mpr hn_lm
        have hn_bm' : ¬ Ω'_l.containsBorrowMut ℓ_l := h2.mpr hn_bm
        have hn_bs' : ¬ Ω'_l.containsBorrowShrRes ℓ_l := h4.mpr hnoBor_l
        by_cases hls' : Ω'_l.containsLoanShr ℓ_l
        · exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_l, v_l, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
            StateRelM.substLoan hfresh_new' (Or.inr ⟨hls', hn_lm', hn_bm'⟩)⟩
        · have hf_old : Ω'_l.FreshLoan ℓ_l :=
            State.freshLoan_of_not_parts hn_lm' hn_bm' hls' hn_bs'
          rw [State.substLoan_eq_self_of_freshLoan hf_old]
          exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_l, v_l, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
            StateRelM.refl Ω'_l⟩
    · have hvalid_old' : Ω'_l.ValidSubstLoan ℓ_old :=
        hvalid_old.of_update_eq hlook_l hupd_l huniq_s rfl rfl
          (by simp [Val.countLoanShr, beq_false_of_ne (Ne.symm hEqOld)]) rfl
      exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_l, v_l, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
        StateRelM.substLoan hfresh_new' hvalid_old'⟩

theorem Hole.not_step_loanShr_of_append_prepend_loanShr {h_s h h' : Hole} {vh' : ValHole}
    (h_eq : h = h_s.append (Hole.ValHole.prepend .loanShr vh'))
    (hnot : ∀ h'', h ≠ .step h'' .loanShr) :
    h_s.append vh' ≠ .step h' .loanShr := by
  intro heq
  cases vh' with
  | here =>
    simp [Hole.append, Hole.ValHole.prepend] at h_eq
    exact hnot h_s h_eq
  | step vh'' δ_last =>
    simp only [Hole.ValHole.prepend, Hole.append] at h_eq heq
    injection heq with _ hδ
    subst hδ
    exact hnot _ h_eq

theorem endSharedLoan_not_insideAbs_comm_freshSharedLoan_inner_m
    {Ω_l Ω_r Ω'_r : State} {h h_s : Hole} {v v_s : Val} {ℓ ℓ_s : Loan}
    (hlook : Ω_l.lookup h = some v)
    (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
    (hnotStepShr : ∀ h', h ≠ .step h' .loanShr)
    (huniq : h.UniqueAbsIn Ω_l)
    (hcan : v.canTakeImmBor = Bool.true)
    (hnotAbs_s : h_s.insideAbs = Bool.false)
    (hlook_s : Ω_r.lookup h_s = some (.loanShr ℓ_s v_s))
    (hnoBor_s : ¬ Ω_r.containsBorrowShrRes ℓ_s)
    (hupd_s : Ω_r.update h_s v_s = some Ω'_r)
    (heq : h_s ≠ h)
    (hp' : h.IsPrefixOf h_s) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  obtain ⟨vh, h_eq⟩ := Hole.isPrefixOf_iff_append.mp hp'
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp [Hole.append] at h_eq; exact False.elim (heq h_eq)
  · have hl_s := hlook_s
    rw [h_eq, State.lookup_append (State.lookup_of_update hupd), Val.lookup_prepend] at hl_s
    cases δ <;> simp [Val.lookup] at hl_s
    obtain ⟨v'_s, hv_upd, hv_look⟩ := Val.update_lookup_self v vh' hl_s v_s
    have hupd_l_eq : Ω_l.update (h.append vh') v_s = Ω_l.update h v'_s :=
      State.update_append hlook vh' hv_upd
    have hupd_r_eq : Ω_r.update h_s v_s = Ω_r.update h (.loanShr ℓ v'_s) := by
      rw [h_eq]
      have hv_upd_r : (Val.loanShr ℓ v).update (Hole.ValHole.prepend .loanShr vh') v_s = some (.loanShr ℓ v'_s) := by
        rw [Val.update_prepend]
        simp [hv_upd]
      exact State.update_append (State.lookup_of_update hupd) _ hv_upd_r
    obtain ⟨Ω'_l, hupd_l, hlook_l'⟩ := State.update_lookup_self hlook v'_s
    have hupd_l_full : Ω_l.update (h.append vh') v_s = some Ω'_l := by
      rw [hupd_l_eq, hupd_l]
    have hnotAbs_l : (h.append vh').insideAbs = Bool.false := by
      have hc : ∀ vh, (h.append vh).insideAbs = h.insideAbs := by
        intro vh
        clear hupd_l hlook_l' hl_s hlook_s hupd_s hlook hupd_l_full
        induction vh with
        | here => rfl
        | step vh'' δ' ih => exact ih
      rw [hc, ← hc (Hole.ValHole.prepend ValStep.loanShr vh'), ← h_eq]
      exact hnotAbs_s
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
      have hupd_inv : Ω_r.update h v = some Ω_l := by
        rw [State.update_idem hupd]
        exact State.update_self_of_lookup_uniqueAbsIn huniq hlook
      have hc : (Val.loanShr ℓ v).containsBorrowShrRes ℓ_s = Bool.false :=
        Val.containsBorrowShrRes_false_of_lookup_not (State.lookup_of_update hupd) hnoBor_s
      have hc' : v.containsBorrowShrRes ℓ_s = Bool.false := by
        simp [Val.containsBorrowShrRes] at hc; exact hc
      exact State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_s hc'
    have hlook_l_s' : Ω'_l.lookup (h.append vh') = some v_s := by
      rw [State.lookup_append hlook_l' vh']
      exact hv_look
    have hfreshLoan' : Ω'_l.FreshLoan ℓ := by
      have hvs_no : v_s.containsLoan ℓ = Bool.false := by
        have hl_s' : Ω_l.lookup (h.append vh') = some (Val.loanShr ℓ_s v_s) := by
          rw [State.lookup_append hlook vh']; exact hl_s
        have hc := hfreshLoan.containsLoan_false_of_lookup hl_s'
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
      exact State.FreshLoan.of_update hfreshLoan hupd_l_full hvs_no
    have hnotLoanShr' : ∀ ℓ₀ w, v'_s ≠ .loanShr ℓ₀ w := by
      intro ℓ₀ w heq
      rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ_inner, vh'', rfl⟩
      · simp only [Val.update, Option.some.injEq] at hv_upd; subst hv_upd
        simp only [Val.lookup, Option.some.injEq] at hl_s; subst hl_s
        exact hnotLoanShr _ _ rfl
      · rw [Val.update_prepend] at hv_upd
        have map_eq_some : ∀ {α β} {f : α → β} {o : Option α} {y}, Option.map f o = some y → ∃ x, o = some x ∧ f x = y := by
          intro _ _ _ o _ h
          cases o
          · contradiction
          · exact ⟨_, rfl, Option.some.inj h⟩
        cases δ_inner <;> cases v <;> dsimp only [Val.update, Option.bind] at hv_upd
        all_goals {
          try cases hv_upd
          try obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hv_upd
          try subst hv_upd
          try cases heq
          try {
            rcases map_eq_some hv_upd with ⟨v₀', h_upd_v, h_upd_eq⟩
            cases h_upd_eq
          }
          try exact hnotLoanShr _ _ rfl
        }
    have hupd'_s : Ω'_l.update h (.loanShr ℓ v'_s) = some Ω'_r := by
      rw [State.update_idem hupd] at hupd_r_eq
      have hc : Ω'_l.update h (.loanShr ℓ v'_s) = Ω_l.update h (.loanShr ℓ v'_s) :=
        State.update_idem hupd_l _
      rw [hc, ← hupd_r_eq, hupd_s]
    have huniq' : h.UniqueAbsIn Ω'_l := huniq.of_update hupd_l_full
    have hlook_l_hs' : Ω_l.lookup (h.append vh') = some (.loanShr ℓ_s v_s) := by
      rw [State.lookup_append hlook vh']; exact hl_s
    exact ⟨Ω'_l, Or.inr ⟨h.append vh', ℓ_s, v_s, hnotAbs_l, hlook_l_hs', hnoBor_l, hupd_l_full⟩,
      StateRelM.freshSharedLoan hlook_l' hfreshLoan' hupd'_s hnotLoanShr' huniq' hnotStepShr
        (Val.canTakeImmBor_of_update_priv hcan (by simpa [Val.canTakeImmBor] using Val.canTakeImmBor_of_lookup hcan hl_s) hv_upd)⟩

theorem endSharedLoan_not_insideAbs_comm_freshSharedLoan_m
    {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω_l.lookup h = some v)
    (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
    (huniq : h.UniqueAbsIn Ω_l)
    (hnotStepShr : ∀ h', h ≠ .step h' .loanShr)
    (hcan : v.canTakeImmBor = Bool.true)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs_s, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan⟩
  · by_cases heq : h_s = h
    · cases heq
      have hlook_s' := State.lookup_of_update hupd
      rw [hlook_s'] at hlook_s; injection hlook_s with heq'; injection heq' with _ hvs_eq; subst hvs_eq
      have hupd'_s : Ω_r.update h v = some Ω_l := by
        rw [State.update_idem hupd]; exact State.update_self_of_lookup_uniqueAbsIn huniq hlook
      rw [hupd'_s] at hupd_s; injection hupd_s with heq_O; subst heq_O
      exact ⟨Ω_l, Or.inl rfl, StateRelM.refl Ω_l⟩
    · by_cases hp : h_s.IsPrefixOf h
      · obtain ⟨vh, h_eq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at h_eq; exact False.elim (heq h_eq.symm)
        · have hl := State.lookup_of_update hupd
          rw [h_eq, State.lookup_append hlook_s, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          obtain ⟨v'_s, hv_upd, hv_look⟩ := Val.update_lookup_self v_s vh' hl v
          have hw_upd : (Val.loanShr ℓ_s v_s).update (Hole.ValHole.prepend .loanShr vh') v = some (.loanShr ℓ_s v'_s) := by
            rw [Val.update_prepend]; simp [hv_upd]
          have hupd'_l_eq : Ω_r.update h v = Ω_r.update h_s (.loanShr ℓ_s v'_s) := by
            rw [h_eq]; exact State.update_append hlook_s _ hw_upd
          have hupd'_l : Ω_r.update h v = some Ω_l := by
            rw [State.update_idem hupd]; exact State.update_self_of_lookup_uniqueAbsIn huniq hlook
          have hupd_l_hs : Ω_r.update h_s (.loanShr ℓ_s v'_s) = some Ω_l := hupd'_l_eq ▸ hupd'_l
          have hlook_l_hs : Ω_l.lookup h_s = some (.loanShr ℓ_s v'_s) := State.lookup_of_update hupd_l_hs
          obtain ⟨Ω'_l, hupd_l, hlook_l_s⟩ := State.update_lookup_self hlook_l_hs v'_s
          have hupd_l_full : Ω'_l.update (h_s.append vh') (.loanShr ℓ v) = some Ω'_r := by
            have hv_upd2 : v'_s.update vh' (.loanShr ℓ v) = some v_s := by
              rw [Val.update_idem hv_upd, Val.update_self_of_lookup hl]
            rw [State.update_append hlook_l_s vh' hv_upd2, State.update_idem hupd_l v_s,
                State.update_idem hupd_l_hs v_s, hupd_s]
          have hnotAbs_l : (h_s.append vh').insideAbs = Bool.false := by
            rw [Hole.insideAbs_append]; exact hnotAbs_s
          have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
            have hc : (Val.loanShr ℓ v).containsBorrowShrRes ℓ_s = Bool.false :=
              Val.containsBorrowShrRes_false_of_lookup_not (State.lookup_of_update hupd) hnoBor_s
            exact State.not_containsBorrowShrRes_of_update_any hupd'_l hnoBor_s (by simp [Val.containsBorrowShrRes] at hc; exact hc)
          have hlook_l_s' : Ω'_l.lookup (h_s.append vh') = some v := by
            rw [State.lookup_append hlook_l_s vh']; exact hv_look
          have hfreshLoan' : Ω'_l.FreshLoan ℓ := by
            have hc := hfreshLoan.containsLoan_false_of_lookup (h := h_s) hlook_l_hs
            simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc
            exact State.FreshLoan.of_update hfreshLoan hupd_l hc.2
          have huniq' : (h_s.append vh').UniqueAbsIn Ω'_l :=
            Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_l
          have hnotStepShr' : ∀ h', h_s.append vh' ≠ .step h' .loanShr :=
            fun h' => Hole.not_step_loanShr_of_append_prepend_loanShr h_eq hnotStepShr
          exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_s, v'_s, hnotAbs_s, hlook_l_hs, hnoBor_l, hupd_l⟩,
            StateRelM.freshSharedLoan hlook_l_s' hfreshLoan' hupd_l_full hnotLoanShr huniq' hnotStepShr' hcan⟩
      · by_cases hp' : h.IsPrefixOf h_s
        · exact endSharedLoan_not_insideAbs_comm_freshSharedLoan_inner_m
            hlook hfreshLoan hupd hnotLoanShr hnotStepShr huniq hcan hnotAbs_s hlook_s hnoBor_s hupd_s heq hp'
        · have hdisj : h_s.Disjoint h := ⟨hp, hp'⟩
          have hlook_l : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
            rwa [State.lookup_of_update_disjoint hdisj.symm hupd] at hlook_s
          obtain ⟨Ω_mid, hupd_s_l, _⟩ := State.update_lookup_self hlook_l v_s
          obtain ⟨Ω'_r_eq, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj.symm hupd hupd_s_l
          have heq_r : Ω'_r_eq = Ω'_r := by rw [hupd_s] at hc₁; injection hc₁ with h_eq; exact h_eq.symm
          subst heq_r
          have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
            have hupd_inv : Ω_r.update h v = some Ω_l := by
              rw [State.update_idem hupd]; exact State.update_self_of_lookup_uniqueAbsIn huniq hlook
            have hc : (Val.loanShr ℓ v).containsBorrowShrRes ℓ_s = Bool.false :=
              Val.containsBorrowShrRes_false_of_lookup_not (State.lookup_of_update hupd) hnoBor_s
            exact State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_s (by simp [Val.containsBorrowShrRes] at hc; exact hc)
          have hfreshLoan_mid : Ω_mid.FreshLoan ℓ := by
            have hc := hfreshLoan.containsLoan_false_of_lookup hlook_l
            simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc
            exact State.FreshLoan.of_update hfreshLoan hupd_s_l hc.2
          have hlook_m : Ω_mid.lookup h = some v := by
            rw [State.lookup_of_update_disjoint hdisj hupd_s_l, hlook]
          exact ⟨Ω_mid, Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs_s, hlook_l, hnoBor_l, hupd_s_l⟩,
            StateRelM.freshSharedLoan hlook_m hfreshLoan_mid hc₂ hnotLoanShr (huniq.of_update hupd_s_l) hnotStepShr hcan⟩

private theorem endSharedLoan_not_insideAbs_comm_atomicCongr_m
    {Ω_l Ω_r Ω'_r : State} {h_c : Hole} {u_c w_c : Val}
    (hlook_c : Ω_l.lookup h_c = some u_c)
    (hupd_c : Ω_l.update h_c w_c = some Ω_r)
    (huniq_c : h_c.UniqueAbsIn Ω_l)
    (hatom_w : w_c.IsAtomic)
    (hne_ls : ∀ ℓ' v', w_c ≠ .loanShr ℓ' v')
    (hcon_eq : ∀ ℓ, u_c.containsBorrowShrRes ℓ = w_c.containsBorrowShrRes ℓ)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs Ω_r Ω'_r) :
    ∃ Ω'_l h'_c, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧
      Ω'_l.lookup h'_c = some u_c ∧
      Ω'_l.update h'_c w_c = some Ω'_r ∧
      h'_c.UniqueAbsIn Ω'_l := by
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω_l, h_c, Or.inl rfl, hlook_c, hupd_c, huniq_c⟩
  · have hlook_c_r : Ω_r.lookup h_c = some w_c := State.lookup_of_update hupd_c
    have hupd_inv : Ω_r.update h_c u_c = some Ω_l := by
      rw [State.update_idem hupd_c]
      exact State.update_self_of_lookup_uniqueAbsIn huniq_c hlook_c
    have hwc_no : w_c.containsBorrowShrRes ℓ_s = Bool.false :=
      Val.containsBorrowShrRes_false_of_lookup_not hlook_c_r hnoBor_s
    have huc_no : u_c.containsBorrowShrRes ℓ_s = Bool.false := by rw [hcon_eq, hwc_no]
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s :=
      State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_s huc_no
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_c_r hatom_w hlook_s with ⟨vh, rfl⟩ | hdisj
    · cases hlook_sl_opt : Ω_l.lookup h_s with
      | none => rw [State.lookup_append_none hlook_sl_opt] at hlook_c; contradiction
      | some w_l =>
        have hw_look : w_l.lookup vh = some u_c := by
          rwa [State.lookup_append hlook_sl_opt] at hlook_c
        obtain ⟨w_r, hw_upd, hupd_loan_r⟩ := State.update_append_inv hlook_sl_opt vh hupd_c
        have hw_r_eq : w_r = .loanShr ℓ_s v_s :=
          Option.some.inj ((State.lookup_of_update hupd_loan_r).symm.trans hlook_s)
        subst hw_r_eq
        obtain ⟨v_sl, vh', rfl, rfl, hv_look, hv_upd⟩ :=
          Val.loanShr_of_update_ne_loanShr hw_look hw_upd (hne_ls _ _)
        obtain ⟨Ω'_l, hupd_sl, hlook_l'_s⟩ := State.update_lookup_self hlook_sl_opt v_sl
        have hlook_new : Ω'_l.lookup (h_s.append vh') = some u_c := by
          rw [State.lookup_append hlook_l'_s]; exact hv_look
        have hupd_new : Ω'_l.update (h_s.append vh') w_c = some Ω'_r := by
          rw [State.update_append hlook_l'_s vh' hv_upd, State.update_idem hupd_sl v_s,
              ← State.update_idem hupd_loan_r v_s, hupd_s]
        have huniq_new : (h_s.append vh').UniqueAbsIn Ω'_l :=
          Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; exact hnotAbs)
        exact ⟨Ω'_l, h_s.append vh', Or.inr ⟨h_s, ℓ_s, v_sl, hnotAbs, hlook_sl_opt, hnoBor_l, hupd_sl⟩,
          hlook_new, hupd_new, huniq_new⟩
    · have hlook_sl : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
        rwa [State.lookup_of_update_disjoint hdisj hupd_c] at hlook_s
      obtain ⟨Ω'_l, hupd_sl, _⟩ := State.update_lookup_self hlook_sl v_s
      obtain ⟨Ω'_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_c hupd_sl
      rw [hupd_s] at hc₁; injection hc₁ with heq; subst heq
      have hlook_c' : Ω'_l.lookup h_c = some u_c := by
        rw [State.lookup_of_update_disjoint hdisj.symm hupd_sl, hlook_c]
      exact ⟨Ω'_l, h_c, Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_sl, hnoBor_l, hupd_sl⟩,
        hlook_c', hc₂, huniq_c.of_update hupd_sl⟩

theorem endSharedLoan_not_insideAbs_step_m_eq {m : Nat} {Ω_l Ω_r Ω'_r : State}
    (hrel : StateRelM m Ω_l Ω_r)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM m Ω'_l Ω'_r := by
  induction hrel generalizing Ω'_r with
  | refl _ => exact ⟨Ω'_r, hstep, .refl Ω'_r⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨Ω'_mid, hs_mid, hr₂⟩ := ih₂ hstep
    obtain ⟨Ω'_l, hs_l, hr₁⟩ := ih₁ hs_mid
    exact ⟨Ω'_l, hs_l, .trans hr₁ hr₂⟩
  | toSymbolic hlook hplain hfresh hupd hsize hty huniq =>
    rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor, hupd_s⟩
    · exact ⟨_, Or.inl rfl, StateRelM.toSymbolic hlook hplain hfresh hupd hsize hty huniq⟩
    · exact endSharedLoan_not_insideAbs_comm_toSymbolic_m
        hlook hplain hfresh hupd hsize hty (Hole.uniqueAbsIn_iff_countP.mp huniq) hnotAbs hlook_s hnoBor hupd_s
  | moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize _ hty =>
    exact endSharedLoan_not_insideAbs_comm_moveValue_m
      ⟨hnotInBor, hnotInAbs, _, _, hlook, hnoOuter, hupd, hfresh, hsize,
        eqUpToRegions_stateValTy_iff.mp hty, rfl⟩ hstep
  | toAbs hlook htoAbs hnodup hfresh =>
    exact endSharedLoan_not_insideAbs_comm_toAbs_m hlook htoAbs hnodup hfresh hstep
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact endSharedLoan_not_insideAbs_comm_mergeAbs
      hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hstep
  | @clearAbs Ω_l A hA hempty huniq =>
    rcases hstep with rfl | ⟨h, ℓ, v, hnotAbs, hlook, hnoBor, hupd⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelM.clearAbs hA hempty huniq⟩
    · have hnoBor_l := not_containsBorrowShrRes_of_removeAbs_empty hA hempty huniq hnoBor
      exact endSharedLoan_not_insideAbs_comm_abs_only_m
        hnotAbs hlook hnoBor_l hupd rfl (fun x => StateRelM.clearAbs hA hempty huniq)
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty =>
    exact endSharedLoan_not_insideAbs_comm_freshMutLoan_m
      ⟨hnotInShr, hnotInAbs, hfreshLoan, _, _, hlook, hupd, hfreshAnon, hsize,
        eqUpToRegions_stateValTy_iff.mp hty, rfl⟩ hstep
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    exact endSharedLoan_not_insideAbs_comm_freshSharedLoan_m hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan hstep
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hty =>
    exact endSharedLoan_not_insideAbs_comm_reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hty hstep
  | freshSharedBorrow hlook hfreshAnon hty =>
    exact endSharedLoan_not_insideAbs_comm_freshSharedBorrow_m hlook hfreshAnon hty hstep
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact endSharedLoan_not_insideAbs_comm_reborrowSharedLoan
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hstep
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact endSharedLoan_not_insideAbs_comm_absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq hstep
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    exact endSharedLoan_not_insideAbs_comm_absEndDupSharedBorrow hA hvals hloan huniq hstep
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact endSharedLoan_not_insideAbs_comm_reborrowSharedBorrow
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hstep
  | @absClearValue Ω_l A v pre suf hA hplain hvals huniq =>
    rcases hstep with rfl | ⟨h, ℓ, w, hnotAbs, hlook, hnoBor, hupd⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelM.absClearValue hA hplain hvals huniq⟩
    · have hnoBor_l := not_containsBorrowShrRes_of_updateAbsVals hA huniq hnoBor
        (fun z hz hzc => by
          rw [hvals] at hz; simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with (hp | rfl) | hs
          · exact ⟨z, List.mem_append_left _ hp, hzc⟩
          · rw [Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows hplain ℓ] at hzc; cases hzc
          · exact ⟨z, List.mem_append_right _ hs, hzc⟩)
      exact endSharedLoan_not_insideAbs_comm_abs_only_m
        hnotAbs hlook hnoBor_l hupd rfl (fun x => StateRelM.absClearValue hA hplain hvals huniq)
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    rcases hstep with rfl | ⟨h, ℓ, w, hnotAbs, hlook, hnoBor, hupd⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelM.absDeconstructPair hA hvals hplain₀ hplain₁ huniq⟩
    · have hnoBor_l := not_containsBorrowShrRes_of_updateAbsVals hA huniq hnoBor
        (fun z hz hzc => by
          rw [hvals] at hz; simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with (hp | rfl) | hs
          · exact ⟨z, by simp [hp], hzc⟩
          · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hzc
            rcases hzc with h0 | h1
            · rw [Val.containsBorrowShrRes_false_of_hasNoBorrows hplain₀ ℓ] at h0; cases h0
            · rw [Val.containsBorrowShrRes_false_of_hasNoBorrows hplain₁ ℓ] at h1; cases h1
          · exact ⟨z, by simp [hs], hzc⟩)
      exact endSharedLoan_not_insideAbs_comm_abs_only_m
        hnotAbs hlook hnoBor_l hupd rfl (fun x => StateRelM.absDeconstructPair hA hvals hplain₀ hplain₁ huniq)
  | @absDeconstructSum Ω_l A w v τ_s pre suf hA hw hvals hplain huniq =>
    rcases hstep with rfl | ⟨h, ℓ, w', hnotAbs, hlook, hnoBor, hupd⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelM.absDeconstructSum hA hw hvals hplain huniq⟩
    · have hnoBor_l := not_containsBorrowShrRes_of_updateAbsVals hA huniq hnoBor
        (fun z hz hzc => by
          rw [hvals] at hz; simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with (hp | rfl) | hs
          · exact ⟨z, by simp [hp], hzc⟩
          · rcases hw with rfl | rfl <;> simp only [Val.containsBorrowShrRes] at hzc <;>
            rw [Val.containsBorrowShrRes_false_of_hasNoBorrows hplain ℓ] at hzc <;> cases hzc
          · exact ⟨z, by simp [hs], hzc⟩)
      exact endSharedLoan_not_insideAbs_comm_abs_only_m
        hnotAbs hlook hnoBor_l hupd rfl (fun x => StateRelM.absDeconstructSum hA hw hvals hplain huniq)
  | anonValue hfreshAnon hclear =>
    exact endSharedLoan_not_insideAbs_comm_anonValue_m hfreshAnon hclear hstep
  | @absPerm Ω_l A vals' hA hperm huniq =>
    rcases hstep with rfl | ⟨h, ℓ, w, hnotAbs, hlook, hnoBor, hupd⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelM.absPerm hA hperm huniq⟩
    · have hnoBor_l := not_containsBorrowShrRes_of_updateAbsVals hA huniq hnoBor
        (fun z hz hzc => ⟨z, hperm.subset hz, hzc⟩)
      exact endSharedLoan_not_insideAbs_comm_abs_only_m
        hnotAbs hlook hnoBor_l hupd rfl (fun x => StateRelM.absPerm hA hperm huniq)
  | substLoan hfresh hvalid =>
    exact endSharedLoan_not_insideAbs_comm_substLoan_m hfresh hvalid hstep
  | botCongr hlook hupd hty huniq =>
    obtain ⟨Ω'_l, h'_c, hs_l, hlook', hupd', huniq'⟩ :=
      endSharedLoan_not_insideAbs_comm_atomicCongr_m hlook hupd huniq Val.isAtomic_bot
        (fun _ _ => by rintro ⟨⟩) (fun _ => rfl) hstep
    exact ⟨Ω'_l, hs_l, StateRelM.botCongr hlook' hupd' hty huniq'⟩
  | @borrowCongr _ _ _ ℓ_c _ _ _ _ hv hlook hupd hty huniq =>
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨Ω'_l, h'_c, hs_l, hlook', hupd', huniq'⟩ :=
        endSharedLoan_not_insideAbs_comm_atomicCongr_m hlook hupd huniq (Val.isAtomic_borrowShr ℓ_c)
          (fun _ _ => by rintro ⟨⟩) (fun _ => rfl) hstep
      exact ⟨Ω'_l, hs_l, StateRelM.borrowCongr (Or.inl ⟨rfl, rfl⟩) hlook' hupd' hty huniq'⟩
    · obtain ⟨Ω'_l, h'_c, hs_l, hlook', hupd', huniq'⟩ :=
        endSharedLoan_not_insideAbs_comm_atomicCongr_m hlook hupd huniq (Val.isAtomic_borrowRes ℓ_c)
          (fun _ _ => by rintro ⟨⟩) (fun _ => rfl) hstep
      exact ⟨Ω'_l, hs_l, StateRelM.borrowCongr (Or.inr ⟨rfl, rfl⟩) hlook' hupd' hty huniq'⟩

theorem endSharedLoan_not_insideAbs_step_m {m : Nat} {Ω_l Ω_r Ω'_r : State}
    (hrel : StateRelM m Ω_l Ω_r)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs Ω_r Ω'_r) :
    ∃ m' Ω'_l, m' ≤ m ∧ IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRelM m' Ω'_l Ω'_r := by
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endSharedLoan_not_insideAbs_step_m_eq hrel hstep
  exact ⟨m, Ω'_l, Nat.le_refl m, hs_l, hrel'⟩

theorem endSharedLoan_not_insideAbs_step {Ω_l Ω_r Ω'_r : State}
    (hrel : StateRel Ω_l Ω_r)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨m, hrel_m⟩ := hrel.to_stateRelM
  obtain ⟨Ω'_l, hs_l, hrel'_m⟩ := endSharedLoan_not_insideAbs_step_m_eq hrel_m hstep
  exact ⟨Ω'_l, hs_l, hrel'_m.to_stateRel⟩

theorem Reorg.endSharedLoan_not_insideAbs_r2l_m
    {m : Nat} {Ω_l Ω_r Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hrel : StateRelM m Ω_l Ω_r)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_r.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_r.containsBorrowShrRes ℓ)
    (hupd : Ω_r.update h v = some Ω'_r) :
    ∃ m' Ω'_l, m' ≤ m ∧ Reorg .llbcPlus Ω_l Ω'_l ∧ StateRelM m' Ω'_l Ω'_r := by
  obtain ⟨Ω'_l, hstep_l, hrel'⟩ := endSharedLoan_not_insideAbs_step_m_eq hrel
    (Or.inr ⟨h, ℓ, v, hnotAbs, hlook, hnoBor, hupd⟩)
  exact ⟨m, Ω'_l, Nat.le_refl m, hstep_l.toReorg, hrel'⟩

/-- Preservation of `StateRel` across `Reorg.endSharedLoan` (outside abstractions). -/
theorem Reorg.endSharedLoan_not_insideAbs_r2l
    {Ω_l Ω_r Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hrel : StateRel Ω_l Ω_r)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_r.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_r.containsBorrowShrRes ℓ)
    (hupd : Ω_r.update h v = some Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨Ω'_l, hstep_l, hrel'⟩ := endSharedLoan_not_insideAbs_step hrel
    (Or.inr ⟨h, ℓ, v, hnotAbs, hlook, hnoBor, hupd⟩)
  exact ⟨Ω'_l, hstep_l.toReorg, hrel'⟩

end LeanDev.LLBCSharp
