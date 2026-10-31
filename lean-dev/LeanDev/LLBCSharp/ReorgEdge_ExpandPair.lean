import LeanDev.LLBCSharp.ReorgPreservation
import LeanDev.LLBCSharp.ReorgEdge_EndShrResBorrow

namespace LeanDev.LLBCSharp

theorem expandPair_comm_moveValue
    {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r Ω'_r : State}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r)
    (hstep : IsZeroOrOneExpandPair Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook, hfresh₀, hfresh₁, hne, hupd, huniq⟩
  · exact ⟨Ω_l, Or.inl rfl, hm.toStateRel⟩
  · have hbot_guard : ∀ vh, (Val.sym σ (.pair τ₀ τ₁)).lookup vh = some (.bot τ_mv) →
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
    have hfresh₀_l : Ω_l.FreshSym σ₀ := hm.freshSym hfresh₀
    have hfresh₁_l : Ω_l.FreshSym σ₁ := hm.freshSym hfresh₁
    have huniq_l : (h.replaceIdRoot (.unnamed u) h_mv).UniqueAbsIn Ω_l := hm.uniqueAbsIn huniq
    exact ⟨Ω'_l,
      Or.inr ⟨h.replaceIdRoot (.unnamed u) h_mv, σ, σ₀, σ₁, τ₀, τ₁,
        hlook_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
      hm'.toStateRel⟩

theorem expandPair_comm_freshMutLoan
    {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r Ω'_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r)
    (hstep : IsZeroOrOneExpandPair Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook, hfresh₀, hfresh₁, hne, hupd, huniq⟩
  · exact ⟨Ω_l, Or.inl rfl, hm.toStateRel⟩
  · have hne_u : h ≠ .id (.unnamed u) := by
      intro heq
      subst heq
      obtain ⟨_, _, _, v_m, Ω₁, _, _, _, _, rfl⟩ := hm
      have hlook_u : (Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)).lookup (.id (.unnamed u)) =
          some (.borrowMut ℓ_m v_m) :=
        State.set_self Ω₁ (.unnamed u) (.borrowMut ℓ_m v_m)
      rw [hlook_u] at hlook
      cases hlook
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
    have hfresh₀_l : Ω_l.FreshSym σ₀ := hm.freshSym hfresh₀
    have hfresh₁_l : Ω_l.FreshSym σ₁ := hm.freshSym hfresh₁
    have huniq_l : (h.unwrapIdBorrowMut (.unnamed u) h_m).UniqueAbsIn Ω_l := hm.uniqueAbsIn huniq
    exact ⟨Ω'_l,
      Or.inr ⟨h.unwrapIdBorrowMut (.unnamed u) h_m, σ, σ₀, σ₁, τ₀, τ₁,
        hlook_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
      hm'.toStateRel⟩

theorem Hole.uniqueAbsIn_iff_of_update {Ω Ω' : State} {h h' : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    h'.UniqueAbsIn Ω ↔ h'.UniqueAbsIn Ω' := by
  unfold UniqueAbsIn State.UniqueAbsAt
  cases habs : h'.absId? with
  | none => simp
  | some a =>
    simp only []
    rw [State.countP_absId_eq_of_update a hupd]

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
    {h_m : Hole} {ℓ₀ ℓ₁ : Loan} {τ : Ty} {u : Unnamed} {Ω_l Ω₁ Ω'_r : State}
    (hm : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ Ω_l Ω₁)
    (hfresh_u : Ω₁ (.unnamed u) = Option.none)
    (hstep : IsZeroOrOneExpandPair (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let v_bor := Val.borrowMut ℓ₀ (.loanMut ℓ₁ τ)
  rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook, hfresh₀, hfresh₁, hne, hupd, huniq⟩
  · obtain ⟨huniq_m, hfresh₁, v_m, hlook_m, hupd_m, hsize_m⟩ := hm
    exact ⟨Ω_l, Or.inl rfl,
      StateRel.reborrowMutBorrow hlook_m hfresh₁ hupd_m hfresh_u hsize_m huniq_m⟩
  · have hroot : h.root ≠ .id (.unnamed u) := by
      intro hr
      obtain ⟨vh, heq⟩ := Hole.exists_root_append h
      rw [hr, Hole.ofRoot] at heq
      have hl_u : (Ω₁.set (.unnamed u) v_bor).lookup (.id (.unnamed u)) = some v_bor :=
        State.set_self Ω₁ (.unnamed u) v_bor
      have hl : v_bor.lookup vh = some (.sym σ (.pair τ₀ τ₁)) := by
        have := hlook
        rw [heq, State.lookup_append hl_u] at this
        exact this
      have hcon : v_bor.containsSym σ = Bool.true :=
        Val.containsSym_of_lookup hl (by simp [Val.containsSym])
      revert hcon
      simp [v_bor, Val.containsSym]
    have hlook₁ : Ω₁.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
      rwa [State.lookup_set_ne_root Ω₁ v_bor hroot] at hlook
    rw [State.update_set_ne_root Ω₁ v_bor _ hroot] at hupd
    obtain ⟨Ω'₁, hupd₁, rfl⟩ := Option.map_eq_some_iff.mp hupd
    have hnot_pref : ¬ h.IsPrefixOf h_m := by
      intro hp
      obtain ⟨vh, heq_m⟩ := Hole.isPrefixOf_iff_append.mp hp
      obtain ⟨_, _, v_m, hlook_m, hupd_m, _⟩ := hm
      have hlook_m₁ : Ω₁.lookup h_m = some (.borrowMut ℓ₁ v_m) := State.lookup_of_update hupd_m
      rw [heq_m, State.lookup_append hlook₁ vh] at hlook_m₁
      obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ (.pair τ₀ τ₁)) hlook_m₁
      cases heq
    have hsize_w : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).sizeof = (Val.sym σ (.pair τ₀ τ₁)).sizeof := by
      simp [Val.sizeof, Ty.sizeof]
    have hw_noLoan : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoan ℓ₁ = Bool.false := by
      simp [Val.containsLoan]
    obtain ⟨Ω'_l, hlook_l, hupd_l, hm'⟩ :=
      hm.step_pullback hlook₁ hupd₁ hnot_pref hsize_w hw_noLoan
    have hfresh_u' : Ω'₁ (.unnamed u) = Option.none := by
      rw [State.update_apply_ne_root hupd₁ hroot, hfresh_u]
    have hf₁_₀ : Ω₁.FreshSym σ₀ := State.FreshSym.of_set_none hfresh_u hfresh₀
    have hf₁_₁ : Ω₁.FreshSym σ₁ := State.FreshSym.of_set_none hfresh_u hfresh₁
    have hfresh₀_l : Ω_l.FreshSym σ₀ := hm.freshSym hf₁_₀
    have hfresh₁_l : Ω_l.FreshSym σ₁ := hm.freshSym hf₁_₁
    have hu₁ : h.UniqueAbsIn Ω₁ := (Hole.uniqueAbsIn_set h Ω₁ (.unnamed u) v_bor).mp huniq
    obtain ⟨_, _, _, _, hupd_m, _⟩ := hm
    have huniq_l : h.UniqueAbsIn Ω_l := (Hole.uniqueAbsIn_iff_of_update hupd_m).mpr hu₁
    obtain ⟨huniq_m', hfresh₁', v'_m, hlook_m', hupd_m', hsize_m'⟩ := hm'
    exact ⟨Ω'_l,
      Or.inr ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
      StateRel.reborrowMutBorrow hlook_m' hfresh₁' hupd_m' hfresh_u' hsize_m' huniq_m'⟩

theorem Val.substLoan_eq_sym {v : Val} {ℓ_new ℓ_old : Loan} {σ : SymId} {τ : Ty}
    (h : v.substLoan ℓ_new ℓ_old = .sym σ τ) : v = .sym σ τ := by
  cases v <;> simp [Val.substLoan] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem expandPair_comm_freshSharedBorrow
    {Ω_l : State} {h_s : Hole} {ℓ : Loan} {v : Val} {u : Unnamed} {Ω'_r : State}
    (hlook_s : Ω_l.lookup h_s = some (.loanShr ℓ v))
    (hfreshAnon : Ω_l (.unnamed u) = none)
    (hstep : IsZeroOrOneExpandPair (Ω_l.set (.unnamed u) (.borrowShr ℓ)) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let v_bor : Val := .borrowShr ℓ
  rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook, hfresh₀, hfresh₁, hne, hupd, huniq⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.freshSharedBorrow hlook_s hfreshAnon⟩
  · have hroot : h.root ≠ .id (.unnamed u) := by
      intro hr
      obtain ⟨vh, heq⟩ := Hole.exists_root_append h
      rw [hr, Hole.ofRoot] at heq
      have hl_u : (Ω_l.set (.unnamed u) v_bor).lookup (.id (.unnamed u)) = some v_bor :=
        State.set_self Ω_l (.unnamed u) v_bor
      have hl : v_bor.lookup vh = some (.sym σ (.pair τ₀ τ₁)) := by
        have := hlook
        rw [heq, State.lookup_append hl_u] at this
        exact this
      obtain ⟨_, heq_at⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hl
      cases heq_at
    have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
      rwa [State.lookup_set_ne_root Ω_l v_bor hroot] at hlook
    rw [State.update_set_ne_root Ω_l v_bor _ hroot] at hupd
    obtain ⟨Ω'_l, hupd_l, rfl⟩ := Option.map_eq_some_iff.mp hupd
    have hfresh₀_l : Ω_l.FreshSym σ₀ := State.FreshSym.of_set_none hfreshAnon hfresh₀
    have hfresh₁_l : Ω_l.FreshSym σ₁ := State.FreshSym.of_set_none hfreshAnon hfresh₁
    have huniq_l : h.UniqueAbsIn Ω_l := (Hole.uniqueAbsIn_set h Ω_l (.unnamed u) v_bor).mp huniq
    have hfreshAnon' : Ω'_l (.unnamed u) = none := by
      rw [State.update_apply_ne_root hupd_l hroot, hfreshAnon]
    have hno_ls : ∀ vh w, (Val.sym σ (.pair τ₀ τ₁)).lookup vh ≠ some (.loanShr ℓ w) := by
      intro vh w hl
      obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ (.pair τ₀ τ₁)) hl
      cases heq
    obtain ⟨v'_l, hl'⟩ := State.exists_loanShr_after_update hlook_s hlook_l hupd_l hno_ls
    exact ⟨Ω'_l,
      Or.inr ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
      StateRel.freshSharedBorrow hl' hfreshAnon'⟩

theorem expandPair_comm_substLoan
    {Ω_l Ω'_r : State} {ℓ_new ℓ_old : Loan}
    (hfresh : Ω_l.FreshLoan ℓ_new)
    (hvalid : Ω_l.ValidSubstLoan ℓ_old)
    (hstep : IsZeroOrOneExpandPair (Ω_l.substLoan ℓ_new ℓ_old) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook, hfresh₀, hfresh₁, hne, hupd, huniq⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.substLoan hfresh hvalid⟩
  · have hlook_sub := hlook
    rw [State.lookup_substLoan] at hlook_sub
    obtain ⟨v, hlook_l, heq_v⟩ := Option.map_eq_some_iff.mp hlook_sub
    have heq_sym := Val.substLoan_eq_sym heq_v
    subst heq_sym
    have hw_subst : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).substLoan ℓ_new ℓ_old =
        Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁) := by rfl
    have hupd_sub := hupd
    rw [← hw_subst, State.update_substLoan] at hupd_sub
    obtain ⟨Ω'_l, hupd_l, rfl⟩ := Option.map_eq_some_iff.mp hupd_sub
    have hfresh₀_l : Ω_l.FreshSym σ₀ := State.FreshSym.substLoan_iff.mp hfresh₀
    have hfresh₁_l : Ω_l.FreshSym σ₁ := State.FreshSym.substLoan_iff.mp hfresh₁
    have huniq_l : h.UniqueAbsIn Ω_l := (Hole.uniqueAbsIn_substLoan ℓ_new ℓ_old).mp huniq
    have hw_noLoan : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoan ℓ_new = Bool.false := by
      simp [Val.containsLoan]
    have hfresh' : Ω'_l.FreshLoan ℓ_new := State.FreshLoan.of_update hfresh hupd_l hw_noLoan
    have hvalid' : Ω'_l.ValidSubstLoan ℓ_old :=
      State.ValidSubstLoan.of_update_eq hvalid hlook_l hupd_l huniq_l rfl rfl rfl rfl
    exact ⟨Ω'_l,
      Or.inr ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
      StateRel.substLoan hfresh' hvalid'⟩

theorem Hole.root_absId?_ne_of_lookup_removeAbs {Ω : State} {h : Hole} {w : Val} {absId : AbsId}
    (hl : (Ω.removeAbs absId).lookup h = some w) :
    h.root.absId? ≠ some absId := by
  intro heq
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i => rw [hr] at heq; simp [HoleRoot.absId?] at heq
  | abs a idx =>
    rw [hr] at heq h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at heq
    subst heq
    rw [h_eq, Hole.ofRoot] at hl
    cases hlook₀ : (Ω.removeAbs a).lookup (.abs a idx) with
    | none => rw [State.lookup_append_none hlook₀] at hl; cases hl
    | some w₀ =>
      simp only [State.lookup, State.findAbs?_removeAbs_self] at hlook₀
      cases hlook₀

theorem State.UniqueAbsAt.eq_of_findAbs? {Ω : State} {absId : AbsId} {A : RegionAbs}
    (huniq : Ω.UniqueAbsAt absId) (hf : Ω.findAbs? absId = some A) :
    ∀ B ∈ Ω.abs, (B.absId == absId) = Bool.true → B = A := by
  simp only [State.UniqueAbsAt, State.findAbs?] at huniq hf
  generalize Ω.abs = As at huniq hf
  induction As with
  | nil => simp at hf
  | cons C As ih =>
    simp only [List.find?] at hf
    cases hc : C.absId == absId
    · rw [hc] at hf
      have huniq' : As.countP (fun B => B.absId == absId) ≤ 1 := by
        simpa [List.countP_cons, hc] using huniq
      intro B hB hBeq
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · rw [hc] at hBeq; cases hBeq
      · exact ih huniq' hf B hB_tl hBeq
    · rw [hc] at hf; simp only [Option.some.injEq] at hf; subst hf
      have hzero : As.countP (fun B => B.absId == absId) = 0 := by
        simp only [List.countP_cons, hc, ↓reduceIte] at huniq; omega
      intro B hB hBeq
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · rfl
      · exfalso
        have hnone := List.countP_eq_zero.mp hzero B hB_tl
        exact hnone hBeq

theorem State.updateAbsVals_self_of_findAbs? {Ω : State} {A : RegionAbs}
    (hA : Ω.findAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId) :
    Ω.updateAbsVals A.absId A.vals = Ω := by
  apply State.ext
  · intro _; rfl
  · simp only [State.updateAbsVals]
    have hBeq := State.UniqueAbsAt.eq_of_findAbs? huniq hA
    generalize Ω.abs = As at hBeq
    induction As with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.cons.injEq]
      have hB_mem : B ∈ B :: Bs := by simp
      have ih' := ih (fun C hC => hBeq C (List.mem_cons_of_mem _ hC))
      refine ⟨?_, ih'⟩
      cases hc : B.absId == A.absId
      · rfl
      · have hB_eq : B = A := hBeq B hB_mem hc
        rw [hB_eq]
        simp

theorem expandPair_comm_absPerm
    {Ω_l Ω'_r : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hperm : A.vals.Perm vals')
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hstep : IsZeroOrOneExpandPair (Ω_l.updateAbsVals A.absId vals') Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook, hfresh₀, hfresh₁, hne, hupd, huniq_h⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.absPerm hA hperm huniq⟩
  · let Ω_r := Ω_l.updateAbsVals A.absId vals'
    have hA_r : Ω_r.findAbs? A.absId = some { A with vals := vals' } :=
      State.findAbs?_updateAbsVals_self hA vals'
    have hperm' : ({ A with vals := vals' } : RegionAbs).vals.Perm A.vals := hperm.symm
    obtain ⟨h_l, habs_eq, hin_eq, _, _, _, hlook_l_r, hupd_rel⟩ :=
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
    have hrel_step : StateRel Ω'_l Ω'_r := by
      have hfind_upd : Ω'_l.findAbs? A.absId = some { A₁ with vals := vals₁' } :=
        State.findAbs?_updateAbsVals_self hA₁_upd vals₁'
      have huniq_upd : Ω'_l.UniqueAbsAt A.absId :=
        (State.uniqueAbsAt_updateAbsVals Ω'_r A.absId vals₁' A.absId).mpr huniq_r
      have hfind_upd' : Ω'_l.findAbs? { A₁ with vals := vals₁' }.absId = some { A₁ with vals := vals₁' } := by
        have h := hfind_upd
        rw [← hA₁_id] at h
        exact h
      have huniq_upd' : Ω'_l.UniqueAbsAt { A₁ with vals := vals₁' }.absId := by
        change Ω'_l.UniqueAbsAt A₁.absId
        rw [hA₁_id]; exact huniq_upd
      have hperm_step := StateRel.absPerm hfind_upd' hperm₁.symm huniq_upd'
      have hupd_eq : Ω'_l.updateAbsVals { A₁ with vals := vals₁' }.absId A₁.vals = Ω'_r := by
        change (Ω'_r.updateAbsVals A.absId vals₁').updateAbsVals A₁.absId A₁.vals = Ω'_r
        rw [hA₁_id, State.updateAbsVals_updateAbsVals]
        have hA₁_upd' : Ω'_r.findAbs? A₁.absId = some A₁ := by rw [hA₁_id]; exact hA₁_upd
        have huniq_r' : Ω'_r.UniqueAbsAt A₁.absId := by rw [hA₁_id]; exact huniq_r
        have h_self := State.updateAbsVals_self_of_findAbs? hA₁_upd' huniq_r'
        rwa [hA₁_id] at h_self
      rwa [hupd_eq] at hperm_step
    exact ⟨Ω'_l,
      Or.inr ⟨h_l, σ, σ₀, σ₁, τ₀, τ₁, hlook_l_r, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
      hrel_step⟩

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
    {Ω_l Ω'_r : State} {A : RegionAbs}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hempty : A.vals = [])
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hstep : IsZeroOrOneExpandPair (Ω_l.removeAbs A.absId) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook, hfresh₀, hfresh₁, hne, hupd, huniq_h⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.clearAbs hA hempty huniq⟩
  · have hne_A : h.root.absId? ≠ some A.absId :=
      Hole.root_absId?_ne_of_lookup_removeAbs hlook
    have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
      rw [← State.lookup_removeAbs_ne_root Ω_l hne_A]; exact hlook
    obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
    have hupd_rem := State.update_removeAbs_ne_root hne_A hupd_l
    rw [hupd] at hupd_rem
    injection hupd_rem with hΩ'_eq
    subst hΩ'_eq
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
          intro heq; subst heq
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
            have : (B.absId != A.absId) = Bool.true := by
              rw [hEq_b]
              exact bne_iff_ne.mpr hne_a
            simp [this]
          · simp [hB]
        rw [hcnt] at huniq_h
        exact huniq_h
    have hA' : Ω'_l.findAbs? A.absId = some A := by
      rw [State.findAbs?_of_update_ne_root_absId hne_A hupd_l, hA]
    have huniq' : Ω'_l.UniqueAbsAt A.absId := by
      unfold State.UniqueAbsAt
      rw [State.countP_absId_eq_of_update A.absId hupd_l]
      exact huniq
    exact ⟨Ω'_l,
      Or.inr ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
      StateRel.clearAbs hA' hempty huniq'⟩

theorem expandPair_comm_freshSharedLoan
    {Ω_l Ω_r Ω'_r : State} {h_s : Hole} {v_s : Val} {ℓ : Loan}
    (hlook_s : Ω_l.lookup h_s = some v_s)
    (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd_s : Ω_l.update h_s (.loanShr ℓ v_s) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v_s ≠ .loanShr ℓ₀ w)
    (huniq_s : h_s.UniqueAbsIn Ω_l)
    (hstep : IsZeroOrOneExpandPair Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook, hfresh₀, hfresh₁, hne, hupd, huniq⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.freshSharedLoan hlook_s hfreshLoan hupd_s hnotLoanShr huniq_s⟩
  · have hlook_s_r : Ω_r.lookup h_s = some (.loanShr ℓ v_s) := State.lookup_of_update hupd_s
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
        exact ⟨Ω'_l,
          Or.inr ⟨h_s.append vh', σ, σ₀, σ₁, τ₀, τ₁, hlook_l_in, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
          StateRel.freshSharedLoan hlook'_s hfreshLoan' hupd'_s hnotLoanShr' huniq'_s⟩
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
      exact ⟨Ω'_l,
        Or.inr ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
        StateRel.freshSharedLoan hlook'_s hfreshLoan' hc₂ hnotLoanShr huniq'_s⟩

theorem expandPair_comm_absEndSharedLoan
    {Ω_l Ω_r Ω'_r : State} {h_a : Hole} {ℓ : Loan} {v : Val}
    (hinAbs : h_a.insideAbs = Bool.true)
    (hlook_a : Ω_l.lookup h_a = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ)
    (hupd_a : Ω_l.update h_a v = some Ω_r)
    (hfreshLoan : Ω_r.FreshLoan ℓ)
    (huniq_a : h_a.UniqueAbsIn Ω_l)
    (hstep : IsZeroOrOneExpandPair Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook, hfresh₀, hfresh₁, hne, hupd, huniq⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.absEndSharedLoan hinAbs hlook_a hnoBor hupd_a hfreshLoan huniq_a⟩
  · have hlook_a_r : Ω_r.lookup h_a = some v := State.lookup_of_update hupd_a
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
      exact ⟨Ω'_l,
        Or.inr ⟨h_a.append (Hole.ValHole.prepend .loanShr vh), σ, σ₀, σ₁, τ₀, τ₁,
          hlook_l_in, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
        StateRel.absEndSharedLoan hinAbs hlook'_a hnoBor' hupd'_a hfreshLoan' huniq'_a⟩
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
      exact ⟨Ω'_l,
        Or.inr ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
        StateRel.absEndSharedLoan hinAbs hlook'_a hnoBor' hc₂ hfreshLoan' huniq'_a⟩

theorem RewriteBorrowShr.comm_expandPair
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {Ω'_₂ : State}
    (hlook : Ω₂.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω₂.FreshSym σ₀)
    (hfresh₁ : Ω₂.FreshSym σ₁)
    (_hne : σ₀ ≠ σ₁)
    (hupd : Ω₂.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_₂)
    (huniq : h.UniqueAbsIn Ω₂) :
    ∃ Ω'_₁, Ω₁.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_₁ ∧
      RewriteBorrowShr ℓ₀ ℓ₁ Ω'_₁ Ω'_₂ ∧
      Ω₁.lookup h = some (.sym σ (.pair τ₀ τ₁)) ∧
      Ω₁.FreshSym σ₀ ∧ Ω₁.FreshSym σ₁ ∧ h.UniqueAbsIn Ω₁ := by
  induction hrew generalizing Ω'_₂ with
  | refl =>
    exact ⟨Ω'_₂, hupd, .refl _, hlook, hfresh₀, hfresh₁, huniq⟩
  | @step Ω_a Ω_b h_b hprev hlook_b hupd_b huniq_b ih =>
    have hatom_sym : (Val.sym σ (.pair τ₀ τ₁)).IsAtomic := Val.isAtomic_sym σ (.pair τ₀ τ₁)
    have hlook_b₂ : Ω_b.lookup h_b = some (.borrowShr ℓ₁) := State.lookup_of_update hupd_b
    rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom_sym hlook_b₂ with ⟨vh, heq⟩ | hdisj
    · have hl : (Val.borrowShr ℓ₁).lookup vh = some (.sym σ (.pair τ₀ τ₁)) := by
        have hl' := hlook; rw [heq, State.lookup_append hlook_b₂ vh] at hl'; exact hl'
      obtain ⟨_, heq'⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₁) hl
      cases heq'
    · have hdisj' : h_b.Disjoint h := hdisj.symm
      have hlook_a : Ω_a.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_of_update_disjoint hdisj' hupd_b, hlook]
      obtain ⟨Ω'_a, hupd_a, _⟩ := State.update_lookup_self hlook_a (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
      obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj' hupd_b hupd_a
      rw [hupd] at hc₁; injection hc₁ with heq; subst heq
      have hfresh₀_a : Ω_a.FreshSym σ₀ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₀
      have hfresh₁_a : Ω_a.FreshSym σ₁ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₁
      have huniq_a : h.UniqueAbsIn Ω_a := (Hole.uniqueAbsIn_iff_of_update hupd_b).mpr huniq
      obtain ⟨Ω'_₁, hupd_₁, hrew', hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩ :=
        ih hlook_a hfresh₀_a hfresh₁_a hupd_a huniq_a
      refine ⟨Ω'_₁, hupd_₁, .step hrew' ?_ hc₂ (huniq_b.of_update hupd_a), hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩
      rw [State.lookup_of_update_disjoint hdisj hupd_a, hlook_b]

theorem RewriteBorrowShrRes.comm_expandPair
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {Ω'_₂ : State}
    (hlook : Ω₂.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω₂.FreshSym σ₀)
    (hfresh₁ : Ω₂.FreshSym σ₁)
    (_hne : σ₀ ≠ σ₁)
    (hupd : Ω₂.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_₂)
    (huniq : h.UniqueAbsIn Ω₂) :
    ∃ Ω'_₁, Ω₁.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_₁ ∧
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'_₁ Ω'_₂ ∧
      Ω₁.lookup h = some (.sym σ (.pair τ₀ τ₁)) ∧
      Ω₁.FreshSym σ₀ ∧ Ω₁.FreshSym σ₁ ∧ h.UniqueAbsIn Ω₁ := by
  induction hrew generalizing Ω'_₂ with
  | refl =>
    exact ⟨Ω'_₂, hupd, .refl _, hlook, hfresh₀, hfresh₁, huniq⟩
  | @stepShr Ω_a Ω_b h_b hprev hlook_b hupd_b huniq_b ih =>
    have hatom_sym : (Val.sym σ (.pair τ₀ τ₁)).IsAtomic := Val.isAtomic_sym σ (.pair τ₀ τ₁)
    have hlook_b₂ : Ω_b.lookup h_b = some (.borrowShr ℓ₁) := State.lookup_of_update hupd_b
    rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom_sym hlook_b₂ with ⟨vh, heq⟩ | hdisj
    · have hl : (Val.borrowShr ℓ₁).lookup vh = some (.sym σ (.pair τ₀ τ₁)) := by
        have hl' := hlook; rw [heq, State.lookup_append hlook_b₂ vh] at hl'; exact hl'
      obtain ⟨_, heq'⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₁) hl
      cases heq'
    · have hdisj' : h_b.Disjoint h := hdisj.symm
      have hlook_a : Ω_a.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_of_update_disjoint hdisj' hupd_b, hlook]
      obtain ⟨Ω'_a, hupd_a, _⟩ := State.update_lookup_self hlook_a (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
      obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj' hupd_b hupd_a
      rw [hupd] at hc₁; injection hc₁ with heq; subst heq
      have hfresh₀_a : Ω_a.FreshSym σ₀ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₀
      have hfresh₁_a : Ω_a.FreshSym σ₁ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₁
      have huniq_a : h.UniqueAbsIn Ω_a := (Hole.uniqueAbsIn_iff_of_update hupd_b).mpr huniq
      obtain ⟨Ω'_₁, hupd_₁, hrew', hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩ :=
        ih hlook_a hfresh₀_a hfresh₁_a hupd_a huniq_a
      refine ⟨Ω'_₁, hupd_₁, .stepShr hrew' ?_ hc₂ (huniq_b.of_update hupd_a), hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩
      rw [State.lookup_of_update_disjoint hdisj hupd_a, hlook_b]
  | @stepRes Ω_a Ω_b h_b hprev hlook_b hupd_b huniq_b ih =>
    have hatom_sym : (Val.sym σ (.pair τ₀ τ₁)).IsAtomic := Val.isAtomic_sym σ (.pair τ₀ τ₁)
    have hlook_b₂ : Ω_b.lookup h_b = some (.borrowRes ℓ₁) := State.lookup_of_update hupd_b
    rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom_sym hlook_b₂ with ⟨vh, heq⟩ | hdisj
    · have hl : (Val.borrowRes ℓ₁).lookup vh = some (.sym σ (.pair τ₀ τ₁)) := by
        have hl' := hlook; rw [heq, State.lookup_append hlook_b₂ vh] at hl'; exact hl'
      obtain ⟨_, heq'⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ₁) hl
      cases heq'
    · have hdisj' : h_b.Disjoint h := hdisj.symm
      have hlook_a : Ω_a.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_of_update_disjoint hdisj' hupd_b, hlook]
      obtain ⟨Ω'_a, hupd_a, _⟩ := State.update_lookup_self hlook_a (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
      obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj' hupd_b hupd_a
      rw [hupd] at hc₁; injection hc₁ with heq; subst heq
      have hfresh₀_a : Ω_a.FreshSym σ₀ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₀
      have hfresh₁_a : Ω_a.FreshSym σ₁ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₁
      have huniq_a : h.UniqueAbsIn Ω_a := (Hole.uniqueAbsIn_iff_of_update hupd_b).mpr huniq
      obtain ⟨Ω'_₁, hupd_₁, hrew', hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩ :=
        ih hlook_a hfresh₀_a hfresh₁_a hupd_a huniq_a
      refine ⟨Ω'_₁, hupd_₁, .stepRes hrew' ?_ hc₂ (huniq_b.of_update hupd_a), hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩
      rw [State.lookup_of_update_disjoint hdisj hupd_a, hlook_b]

theorem State.lookup_updateAbsVals_append {Ω : State} {A : RegionAbs} {L : List Val} {v : Val}
    (hA : Ω.findAbs? A.absId = some A)
    {h : Hole} {w : Val}
    (hlook : (Ω.updateAbsVals A.absId L).lookup h = some w) :
    (Ω.updateAbsVals A.absId (L ++ [v])).lookup h = some w := by
  induction h generalizing w with
  | id i =>
    simp only [State.lookup, State.updateAbsVals] at hlook ⊢
    exact hlook
  | abs absId' idx =>
    simp only [State.lookup] at hlook ⊢
    by_cases heq : absId' = A.absId
    · subst heq
      have hfind_L := State.findAbs?_updateAbsVals_self hA L
      have hfind_Lv := State.findAbs?_updateAbsVals_self hA (L ++ [v])
      rw [hfind_L] at hlook
      rw [hfind_Lv]
      dsimp only at hlook ⊢
      have hlen : idx < L.length := (List.getElem?_eq_some_iff.mp hlook).1
      have hget : (L ++ [v])[idx]? = L[idx]? := List.getElem?_append_left hlen
      rw [hget, hlook]
    · rw [State.findAbs?_updateAbsVals_ne _ heq] at hlook ⊢
      exact hlook
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook ⊢
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      have ih' := ih hpair
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      have ih' := ih hpair
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      cases hlook
      have ih' := ih hleft
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      cases hlook
      have ih' := ih hright
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      cases hlook
      have ih' := ih hbor
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      cases hlook
      have ih' := ih hloan
      rw [ih']

theorem State.update_updateAbsVals_append {Ω : State} {A : RegionAbs} {L : List Val} {v : Val}
    (hA : Ω.findAbs? A.absId = some A)
    {h : Hole} {w : Val} {Ω'_r : State}
    (hupd : (Ω.updateAbsVals A.absId L).update h w = some Ω'_r) :
    ∃ A' : RegionAbs, Ω'_r.findAbs? A.absId = some A' ∧
      (Ω.updateAbsVals A.absId (L ++ [v])).update h w =
        some (Ω'_r.updateAbsVals A.absId (A'.vals ++ [v])) := by
  induction h generalizing w Ω'_r with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    have hfind := State.findAbs?_updateAbsVals_self hA L
    refine ⟨{ A with vals := L }, hfind, ?_⟩
    simp only [State.update, State.set_updateAbsVals, Option.some.injEq]
    rw [State.updateAbsVals_updateAbsVals]
  | abs absId' idx =>
    simp only [State.update] at hupd ⊢
    by_cases heq : absId' = A.absId
    · subst heq
      have hfind_L := State.findAbs?_updateAbsVals_self hA L
      have hfind_Lv := State.findAbs?_updateAbsVals_self hA (L ++ [v])
      rw [hfind_L] at hupd
      rw [hfind_Lv]
      dsimp only at hupd ⊢
      split at hupd <;> try contradiction
      rename_i hlen
      injection hupd with heq_r
      subst heq_r
      have hlen_v : idx < (L ++ [v]).length := Nat.lt_trans hlen (by simp)
      simp only [hlen_v, ↓reduceIte, Option.some.injEq]
      have hfind_upd : ((Ω.updateAbsVals A.absId L).updateAbsVals A.absId (L.set idx w)).findAbs? A.absId = some { A with vals := L.set idx w } := by
        rw [State.updateAbsVals_updateAbsVals]
        exact State.findAbs?_updateAbsVals_self hA (L.set idx w)
      refine ⟨{ A with vals := L.set idx w }, hfind_upd, ?_⟩
      dsimp only
      rw [List.set_append_left idx w hlen, State.updateAbsVals_updateAbsVals, State.updateAbsVals_updateAbsVals, State.updateAbsVals_updateAbsVals]
    · have hfind_ne := State.findAbs?_updateAbsVals_ne Ω heq L
      have hfind_ne_v := State.findAbs?_updateAbsVals_ne Ω heq (L ++ [v])
      rw [hfind_ne] at hupd
      rw [hfind_ne_v]
      cases hfind : Ω.findAbs? absId' with
      | none => rw [hfind] at hupd; contradiction
      | some B =>
        rw [hfind] at hupd
        dsimp only at hupd ⊢
        split at hupd <;> try contradiction
        rename_i hlen
        injection hupd with heq_r
        subst heq_r
        simp only [hlen, ↓reduceIte, Option.some.injEq]
        have hfind_upd : ((Ω.updateAbsVals A.absId L).updateAbsVals absId' (B.vals.set idx w)).findAbs? A.absId = some { A with vals := L } := by
          rw [State.findAbs?_updateAbsVals_ne (Ω.updateAbsVals A.absId L) (Ne.symm heq) (B.vals.set idx w), State.findAbs?_updateAbsVals_self hA L]
        refine ⟨{ A with vals := L }, hfind_upd, ?_⟩
        have hcomm := State.updateAbsVals_comm Ω (Ne.symm heq) (L ++ [v]) (B.vals.set idx w)
        rw [hcomm]
        have hcomm_r := State.updateAbsVals_comm Ω (Ne.symm heq) L (B.vals.set idx w)
        dsimp only
        rw [hcomm_r, State.updateAbsVals_updateAbsVals]
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd ⊢
    · cases hlook : (Ω.updateAbsVals A.absId L).lookup h₀ with
      | none => rw [hlook] at hupd; contradiction
      | some v_h =>
        rw [hlook] at hupd
        have hlook_v := State.lookup_updateAbsVals_append hA hlook (v := v)
        rw [hlook_v]
        cases v_h <;> try contradiction
        rename_i v₁ v₂
        exact ih hupd
    · cases hlook : (Ω.updateAbsVals A.absId L).lookup h₀ with
      | none => rw [hlook] at hupd; contradiction
      | some v_h =>
        rw [hlook] at hupd
        have hlook_v := State.lookup_updateAbsVals_append hA hlook (v := v)
        rw [hlook_v]
        cases v_h <;> try contradiction
        rename_i v₁ v₂
        exact ih hupd
    · cases hlook : (Ω.updateAbsVals A.absId L).lookup h₀ with
      | none => rw [hlook] at hupd; contradiction
      | some v_h =>
        rw [hlook] at hupd
        have hlook_v := State.lookup_updateAbsVals_append hA hlook (v := v)
        rw [hlook_v]
        cases v_h <;> try contradiction
        rename_i v₁ τ
        exact ih hupd
    · cases hlook : (Ω.updateAbsVals A.absId L).lookup h₀ with
      | none => rw [hlook] at hupd; contradiction
      | some v_h =>
        rw [hlook] at hupd
        have hlook_v := State.lookup_updateAbsVals_append hA hlook (v := v)
        rw [hlook_v]
        cases v_h <;> try contradiction
        rename_i v₁ τ
        exact ih hupd
    · cases hlook : (Ω.updateAbsVals A.absId L).lookup h₀ with
      | none => rw [hlook] at hupd; contradiction
      | some v_h =>
        rw [hlook] at hupd
        have hlook_v := State.lookup_updateAbsVals_append hA hlook (v := v)
        rw [hlook_v]
        cases v_h <;> try contradiction
        rename_i ℓ v₁
        exact ih hupd
    · cases hlook : (Ω.updateAbsVals A.absId L).lookup h₀ with
      | none => rw [hlook] at hupd; contradiction
      | some v_h =>
        rw [hlook] at hupd
        have hlook_v := State.lookup_updateAbsVals_append hA hlook (v := v)
        rw [hlook_v]
        cases v_h <;> try contradiction
        rename_i ℓ v₁
        exact ih hupd

theorem Val.containsLoanShr_false_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hno : v.containsLoanShr ℓ = Bool.false) :
    u.containsLoanShr ℓ = Bool.false := by
  induction vh generalizing v u with
  | here =>
    simp only [lookup, Option.some.injEq] at hlook; subst hlook; exact hno
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [containsLoanShr, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [containsLoanShr, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      have hp := ih hleft hno
      simp only [containsLoanShr] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      have hp := ih hright hno
      simp only [containsLoanShr] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hp := ih hbor hno
      simp only [containsLoanShr] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := ih hloan hno
      simp only [containsLoanShr, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2

theorem Val.not_containsLoanShr_of_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hno : v.containsLoanShr ℓ = Bool.false)
    (hupd : v.update vh w = some v')
    (hw : w.containsLoanShr ℓ = Bool.false) :
    v'.containsLoanShr ℓ = Bool.false := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanShr_false_of_lookup hpair hno
      simp only [containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [containsLoanShr, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanShr_false_of_lookup hpair hno
      simp only [containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [containsLoanShr, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsLoanShr, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsLoanShr, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsLoanShr, hw])
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := Val.containsLoanShr_false_of_lookup hloan hno
      simp only [containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [containsLoanShr, hp.1, hw])

theorem Val.containsLoanMut_false_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hno : v.containsLoanMut ℓ = Bool.false) :
    u.containsLoanMut ℓ = Bool.false := by
  induction vh generalizing v u with
  | here =>
    simp only [lookup, Option.some.injEq] at hlook; subst hlook; exact hno
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [containsLoanMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [containsLoanMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      have hp := ih hleft hno
      simp only [containsLoanMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      have hp := ih hright hno
      simp only [containsLoanMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hp := ih hbor hno
      simp only [containsLoanMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := ih hloan hno
      simp only [containsLoanMut] at hp
      cases hlook; exact hp

theorem Val.not_containsLoanMut_of_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hno : v.containsLoanMut ℓ = Bool.false)
    (hupd : v.update vh w = some v')
    (hw : w.containsLoanMut ℓ = Bool.false) :
    v'.containsLoanMut ℓ = Bool.false := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanMut_false_of_lookup hpair hno
      simp only [containsLoanMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [containsLoanMut, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanMut_false_of_lookup hpair hno
      simp only [containsLoanMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [containsLoanMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsLoanMut, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsLoanMut, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsLoanMut, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsLoanMut, hw])

theorem Val.containsBorrowMut_false_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hno : v.containsBorrowMut ℓ = Bool.false) :
    u.containsBorrowMut ℓ = Bool.false := by
  induction vh generalizing v u with
  | here =>
    simp only [lookup, Option.some.injEq] at hlook; subst hlook; exact hno
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [containsBorrowMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [containsBorrowMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      have hp := ih hleft hno
      simp only [containsBorrowMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      have hp := ih hright hno
      simp only [containsBorrowMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hp := ih hbor hno
      simp only [containsBorrowMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := ih hloan hno
      simp only [containsBorrowMut] at hp
      cases hlook; exact hp

theorem Val.not_containsBorrowMut_of_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hno : v.containsBorrowMut ℓ = Bool.false)
    (hupd : v.update vh w = some v')
    (hw : w.containsBorrowMut ℓ = Bool.false) :
    v'.containsBorrowMut ℓ = Bool.false := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowMut_false_of_lookup hpair hno
      simp only [containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [containsBorrowMut, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowMut_false_of_lookup hpair hno
      simp only [containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [containsBorrowMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsBorrowMut, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsBorrowMut, hw])
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hp := Val.containsBorrowMut_false_of_lookup hbor hno
      simp only [containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [containsBorrowMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsBorrowMut, hw])

theorem expandPair_comm_splitSharedLoan
    {Ω_l Ω₁ Ω_r Ω'_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val}
    (hinShr : True)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ (.loanShr ℓ₁ v)) = some Ω₁)
    (hnoInner : v.containsLoanShr ℓ₀ = Bool.false ∧ v.containsLoanMut ℓ₀ = Bool.false ∧ v.containsBorrowMut ℓ₀ = Bool.false)
    (hnoOuter : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ¬ Ω_c.containsLoanShr ℓ₀ ∧ ¬ Ω_c.containsLoanMut ℓ₀ ∧ ¬ Ω_c.containsBorrowMut ℓ₀)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω_r)
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hstep : IsZeroOrOneExpandPair Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook_r, hfresh₀_r, hfresh₁_r, hne, hupd_r, huniq_r⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.splitSharedLoan hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq⟩
  · obtain ⟨Ω'₁, hupd_₁, hrew', hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩ :=
      RewriteBorrowShr.comm_expandPair hrew hlook_r hfresh₀_r hfresh₁_r hne hupd_r huniq_r
    have hlook_loan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ₀ (.loanShr ℓ₁ v)) := State.lookup_of_update hupd
    have hatom : (Val.sym σ (.pair τ₀ τ₁)).IsAtomic := Val.isAtomic_sym σ (.pair τ₀ τ₁)
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_₁ hatom hlook_loan_1 with ⟨vh, heq⟩ | hdisj
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · rw [Hole.append] at heq; subst heq
        rw [hlook_loan_1] at hlook_₁; cases hlook_₁
      · rw [heq, State.lookup_append hlook_loan_1, Val.lookup_prepend] at hlook_₁
        cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook_₁ <;> try contradiction
        rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₁, vh'', rfl⟩
        · cases hlook_₁
        · rw [Val.lookup_prepend] at hlook_₁
          cases δ₁ <;> simp only [Val.lookup, Option.bind] at hlook_₁ <;> try contradiction
          obtain ⟨v', hv_upd, hv_look⟩ :=
            Val.update_lookup_self v vh'' hlook_₁ (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
          have hw_l_upd : (Val.loanShr ℓ₀ v).update (Hole.ValHole.prepend .loanShr vh'') (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
              some (.loanShr ℓ₀ v') := by
            rw [Val.update_prepend]; simp [hv_upd]
          have hlook_l_in : Ω_l.lookup (h_loan.append (Hole.ValHole.prepend .loanShr vh'')) = some (.sym σ (.pair τ₀ τ₁)) := by
            rw [State.lookup_append hlook, Val.lookup_prepend]; simp [Val.lookup, hlook_₁]
          obtain ⟨Ω'_l, hupd_l_v', _⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v')
          have hupd_l : Ω_l.update (h_loan.append (Hole.ValHole.prepend .loanShr vh'')) (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_l := by
            rw [State.update_append hlook (Hole.ValHole.prepend .loanShr vh'') hw_l_upd, hupd_l_v']
          have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v') := State.lookup_of_update hupd_l_v'
          obtain ⟨Ω'_target, hupd'_loan, _⟩ := State.update_lookup_self hlook'_loan (.loanShr ℓ₀ (.loanShr ℓ₁ v'))
          have hw_upd : (Val.loanShr ℓ₀ (.loanShr ℓ₁ v)).update (Hole.ValHole.prepend .loanShr (Hole.ValHole.prepend .loanShr vh'')) (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
              some (.loanShr ℓ₀ (.loanShr ℓ₁ v')) := by
            rw [Val.update_prepend]
            dsimp only []
            rw [Val.update_prepend]
            simp [hv_upd]
          have hupd_1_eq : Ω₁.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = Ω₁.update h_loan (.loanShr ℓ₀ (.loanShr ℓ₁ v')) := by
            rw [heq]
            exact State.update_append hlook_loan_1 (Hole.ValHole.prepend .loanShr (Hole.ValHole.prepend .loanShr vh'')) hw_upd
          rw [hupd_1_eq] at hupd_₁
          have hupd_1_idem := State.update_idem hupd (.loanShr ℓ₀ (.loanShr ℓ₁ v'))
          have hupd'_l_idem := State.update_idem hupd_l_v' (.loanShr ℓ₀ (.loanShr ℓ₁ v'))
          have hΩ'_eq : Ω'_target = Ω'₁ := by
            rw [hupd'_l_idem, ← hupd_1_idem, hupd_₁] at hupd'_loan
            cases hupd'_loan; rfl
          subst hΩ'_eq
          have hw_noLoan : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoan ℓ₁ = Bool.false := by
            simp [Val.containsLoan]
          have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
            State.FreshLoan.of_update hfreshLoan hupd_l hw_noLoan
          have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := huniq.of_update hupd_l
          have huniq_l : (h_loan.append (Hole.ValHole.prepend .loanShr vh'')).UniqueAbsIn Ω_l := by
            have hroot_eq : (h_loan.append (Hole.ValHole.prepend .loanShr vh'')).root = h.root := by
              rw [Hole.root_append, heq, Hole.root_append]
            have habs_eq : (h_loan.append (Hole.ValHole.prepend .loanShr vh'')).absId? = h.absId? := by
              simp only [Hole.absId?_eq_root_absId?, hroot_eq]
            have hu := (Hole.uniqueAbsIn_iff_of_update hupd).mpr huniq_₁
            unfold Hole.UniqueAbsIn at hu ⊢; rw [habs_eq]; exact hu
          have hfresh₀_l : Ω_l.FreshSym σ₀ :=
            State.FreshSym.of_lookup_false_update hlook hupd
              (by simpa [Val.containsSym] using hfresh₀_₁.containsSym_false_of_lookup hlook_loan_1)
              (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₀_₁
          have hfresh₁_l : Ω_l.FreshSym σ₁ :=
            State.FreshSym.of_lookup_false_update hlook hupd
              (by simpa [Val.containsSym] using hfresh₁_₁.containsSym_false_of_lookup hlook_loan_1)
              (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₁_₁
          have hnoInner' : v'.containsLoanShr ℓ₀ = Bool.false ∧ v'.containsLoanMut ℓ₀ = Bool.false ∧ v'.containsBorrowMut ℓ₀ = Bool.false := by
            have hw_no_ls : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoanShr ℓ₀ = Bool.false := by simp [Val.containsLoanShr]
            have hw_no_lm : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoanMut ℓ₀ = Bool.false := by simp [Val.containsLoanMut]
            have hw_no_bm : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsBorrowMut ℓ₀ = Bool.false := by simp [Val.containsBorrowMut]
            refine ⟨Val.not_containsLoanShr_of_update hnoInner.1 hv_upd hw_no_ls,
                    Val.not_containsLoanMut_of_update hnoInner.2.1 hv_upd hw_no_lm,
                    Val.not_containsBorrowMut_of_update hnoInner.2.2 hv_upd hw_no_bm⟩
          have hnoOuter' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
              ¬ Ω'_c.containsLoanShr ℓ₀ ∧ ¬ Ω'_c.containsLoanMut ℓ₀ ∧ ¬ Ω'_c.containsBorrowMut ℓ₀ := by
            intro Ω'_c hupd_c'
            have hsame : Ω'_l.update h_loan (.lit .unit) = Ω_l.update h_loan (.lit .unit) := by
              rw [State.update_idem hupd_l_v']
            rw [hsame] at hupd_c'
            exact hnoOuter Ω'_c hupd_c'
          exact ⟨Ω'_l,
            Or.inr ⟨h_loan.append (Hole.ValHole.prepend .loanShr vh''), σ, σ₀, σ₁, τ₀, τ₁,
              hlook_l_in, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
            StateRel.splitSharedLoan hinShr hlook'_loan hfreshLoan' hupd'_loan hnoInner' hnoOuter' hrew' huniq'_loan⟩
    · have hdisj' : h_loan.Disjoint h := hdisj.symm
      have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_of_update_disjoint hdisj' hupd, hlook_₁]
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
      obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj' hupd hupd_l
      rw [hupd_₁] at hc₁; injection hc₁ with heq; subst heq
      have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v) := by
        rw [State.lookup_of_update_disjoint hdisj hupd_l, hlook]
      have hw_noLoan : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoan ℓ₁ = Bool.false := by
        simp [Val.containsLoan]
      have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
        State.FreshLoan.of_update hfreshLoan hupd_l hw_noLoan
      have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := huniq.of_update hupd_l
      have huniq_l : h.UniqueAbsIn Ω_l := (Hole.uniqueAbsIn_iff_of_update hupd).mpr huniq_₁
      have hfresh₀_l : Ω_l.FreshSym σ₀ :=
        State.FreshSym.of_lookup_false_update hlook hupd
          (by simpa [Val.containsSym] using hfresh₀_₁.containsSym_false_of_lookup hlook_loan_1)
          (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₀_₁
      have hfresh₁_l : Ω_l.FreshSym σ₁ :=
        State.FreshSym.of_lookup_false_update hlook hupd
          (by simpa [Val.containsSym] using hfresh₁_₁.containsSym_false_of_lookup hlook_loan_1)
          (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₁_₁
      have hnoOuter' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
          ¬ Ω'_c.containsLoanShr ℓ₀ ∧ ¬ Ω'_c.containsLoanMut ℓ₀ ∧ ¬ Ω'_c.containsBorrowMut ℓ₀ := by
        intro Ω'_c hupd_c'
        obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
        obtain ⟨Ω_m, hc1, hc2⟩ := State.update_comm_of_disjoint hdisj hupd_l hupd_c
        rw [hupd_c'] at hc1; injection hc1 with e; subst e
        have hno := hnoOuter Ω_c hupd_c
        have hw_no_ls : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoanShr ℓ₀ = Bool.false := by simp [Val.containsLoanShr]
        have hw_no_lm : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoanMut ℓ₀ = Bool.false := by simp [Val.containsLoanMut]
        have hw_no_bm : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsBorrowMut ℓ₀ = Bool.false := by simp [Val.containsBorrowMut]
        refine ⟨State.not_containsLoanShr_of_update_any hc2 hno.1 hw_no_ls,
                State.not_containsLoanMut_of_update_any hc2 hno.2.1 hw_no_lm,
                State.not_containsBorrowMut_of_update_any hc2 hno.2.2 hw_no_bm⟩
      exact ⟨Ω'_l,
        Or.inr ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
        StateRel.splitSharedLoan hinShr hlook'_loan hfreshLoan' hc₂ hnoInner hnoOuter' hrew' huniq'_loan⟩

theorem StateRel.expandPair_refine
    {Ω_r Ω'_r_prime Ω'_r : State} {h : Hole} {σ σ₀ σ₁ σ₀' σ₁' : SymId} {τ₀ τ₁ : Ty}
    (hlook : Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hupd' : Ω_r.update h (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some Ω'_r_prime)
    (hfresh₀ : Ω_r.FreshSym σ₀)
    (hfresh₁ : Ω_r.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r)
    (huniq : h.UniqueAbsIn Ω_r) :
    StateRel Ω'_r_prime Ω'_r := by
  obtain ⟨Ω_ref, hupd_self, _⟩ := State.update_lookup_self hlook (.sym σ (.pair τ₀ τ₁))
  have hfresh₀_ref : Ω_ref.FreshSym σ₀ :=
    State.FreshSym.of_update hfresh₀ hupd_self (hfresh₀.containsSym_false_of_lookup hlook)
  have hfresh₁_ref : Ω_ref.FreshSym σ₁ :=
    State.FreshSym.of_update hfresh₁ hupd_self (hfresh₁.containsSym_false_of_lookup hlook)
  have hlook' : Ω'_r_prime.lookup h = some (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) :=
    State.lookup_of_update hupd'
  have hupd_ref : Ω'_r_prime.update h (.sym σ (.pair τ₀ τ₁)) = some Ω_ref :=
    (State.update_idem hupd' _).trans hupd_self
  have hupd_r : Ω'_r_prime.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r :=
    (State.update_idem hupd' _).trans hupd
  have huniq' : ∀ absId, h.root.absId? = some absId → Ω'_r_prime.abs.countP (fun B => B.absId == absId) ≤ 1 :=
    fun a ha => by
      rw [State.countP_absId_eq_of_update a hupd']
      exact Hole.uniqueAbsIn_iff_countP.mp huniq a ha
  exact StateRel.toSymbolic_pair_of_update_fresh
    hlook' rfl rfl rfl rfl huniq' hupd_ref hfresh₀_ref hfresh₁_ref hne hupd_r

theorem expandPair_edge_step {Ω_l Ω_r Ω'_r : State}
    (hrel : StateRel Ω_l Ω_r)
    (hstep : IsZeroOrOneExpandPair Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction hrel generalizing Ω'_r with
  | refl _ =>
    exact ⟨Ω'_r, hstep, .refl Ω'_r⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨Ω'_mid, hs_mid, hr₂⟩ := ih₂ hstep
    obtain ⟨Ω'_l, hs_l, hr₁⟩ := ih₁ hs_mid
    exact ⟨Ω'_l, hs_l, .trans hr₁ hr₂⟩
  | @toSymbolic Ω_l Ω_r h_sym v_sym σ_s τ_s hlook_sym hplain_sym hfresh_sym hupd_sym hsize_sym hty_sym huniq_sym =>
    rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook, hfresh₀, hfresh₁, hne, hupd, huniq⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.toSymbolic hlook_sym hplain_sym hfresh_sym hupd_sym hsize_sym hty_sym huniq_sym⟩
    · have huniq_cnt := Hole.uniqueAbsIn_iff_countP.mp huniq_sym
      have hu_l : h.UniqueAbsIn Ω_l := (Hole.uniqueAbsIn_iff_of_update hupd_sym).mpr huniq
      have huniq_h_cnt := Hole.uniqueAbsIn_iff_countP.mp hu_l
      exact Reorg.expandPair_comm_toSymbolic
        hlook_sym hplain_sym hfresh_sym hupd_sym hsize_sym hty_sym huniq_cnt huniq_h_cnt
        hlook hfresh₀ hfresh₁ hne hupd
  | @moveValue Ω_l Ω₁ h_mv v_mv u τ_mv hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize =>
    exact expandPair_comm_moveValue
      ⟨hnotInBor, hnotInAbs, v_mv, Ω₁, hlook, hnoOuter, hupd, hfresh, hsize, rfl⟩ hstep
  | @freshMutLoan Ω_l Ω₁ h_m v_m ℓ_m τ_m u hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    exact expandPair_comm_freshMutLoan
      ⟨hnotInShr, hnotInAbs, hfreshLoan, v_m, Ω₁, hlook, hupd, hfreshAnon, hsize, rfl⟩ hstep
  | @reborrowMutBorrow Ω_l Ω₁ h_m ℓ₀ ℓ₁ v_m τ_m u hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    exact expandPair_comm_reborrowMutBorrow
      ⟨huniq, hfreshLoan, v_m, hlook, hupd, hsize⟩ hfreshAnon hstep
  | @freshSharedBorrow Ω_l h_s ℓ v u hlook_s hfreshAnon =>
    exact expandPair_comm_freshSharedBorrow hlook_s hfreshAnon hstep
  | @anonValue Ω_l u v_anon hfreshAnon hclear =>
    rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook, hfresh₀, hfresh₁, hne, hupd, huniq⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.anonValue hfreshAnon hclear⟩
    · exact Reorg.expandPair_comm_anonValue hfreshAnon hclear hlook hfresh₀ hfresh₁ hne hupd huniq
  | @substLoan Ω_l ℓ_new ℓ_old hfresh hvalid =>
    exact expandPair_comm_substLoan hfresh hvalid hstep
  | @clearAbs Ω_l A hA hempty huniq =>
    exact expandPair_comm_clearAbs hA hempty huniq hstep
  | @absClearValue Ω_l A v pre suf hA hplain hvals huniq =>
    rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook, hfresh₀, hfresh₁, hne, hupd, huniq_h⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.absClearValue hA hplain hvals huniq⟩
    · by_cases hnotAbs : h.insideAbs = Bool.false
      · exact Reorg.expandPair_comm_abs_only hnotAbs hlook hfresh₀ hfresh₁ hne hupd rfl
          (fun x => StateRel.absClearValue hA hplain hvals huniq)
      · let vals' := (pre ++ suf) ++ [v]
        have hperm : A.vals.Perm vals' := by
          rw [hvals]
          have h1 : (pre ++ [v] ++ suf).Perm ([v] ++ (pre ++ suf)) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
            exact List.perm_middle (l₁ := pre) (a := v) (l₂ := suf)
          have h2 : ([v] ++ (pre ++ suf)).Perm ((pre ++ suf) ++ [v]) := List.perm_append_comm
          exact h1.trans h2
        let Ω_perm := Ω_l.updateAbsVals A.absId vals'
        obtain ⟨σ₀', hgt₀', hfresh₀'⟩ := Ω_perm.exists_fresh_sym_gt 0
        obtain ⟨σ₁', hgt₁', hfresh₁'⟩ := Ω_perm.exists_fresh_sym_gt σ₀'
        have hne' : σ₀' ≠ σ₁' := Nat.ne_of_lt hgt₁'
        obtain ⟨Ω'_r_prime, hupd', _⟩ := State.update_lookup_self hlook (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁))
        have hlook_app : Ω_perm.lookup h = some (.sym σ (.pair τ₀ τ₁)) :=
          State.lookup_updateAbsVals_append hA hlook
        obtain ⟨A', hA'_upd, hupd_perm⟩ := State.update_updateAbsVals_append hA hupd'
        have huniq_perm : h.UniqueAbsIn Ω_perm := by
          unfold Hole.UniqueAbsIn at huniq_h ⊢
          cases habs : h.absId? with
          | none => trivial
          | some a =>
            rw [habs] at huniq_h
            dsimp only at huniq_h ⊢
            rw [State.uniqueAbsAt_updateAbsVals]
            rw [State.uniqueAbsAt_updateAbsVals] at huniq_h
            exact huniq_h
        have hstep_perm : IsZeroOrOneExpandPair Ω_perm (Ω'_r_prime.updateAbsVals A.absId (A'.vals ++ [v])) :=
          Or.inr ⟨h, σ, σ₀', σ₁', τ₀, τ₁, hlook_app, hfresh₀', hfresh₁', hne', hupd_perm, huniq_perm⟩
        obtain ⟨Ω'_l, hs_l, hrel_l⟩ := expandPair_comm_absPerm hA hperm huniq hstep_perm
        have hA'_id : A'.absId = A.absId := (State.mem_abs_of_findAbs? hA'_upd).2
        let A_perm : RegionAbs := { A' with vals := A'.vals ++ [v] }
        have hA_perm_id : A_perm.absId = A.absId := hA'_id
        have hA'_perm : (Ω'_r_prime.updateAbsVals A.absId (A'.vals ++ [v])).findAbs? A_perm.absId =
            some A_perm := by
          rw [hA_perm_id]
          exact State.findAbs?_updateAbsVals_self hA'_upd (A'.vals ++ [v])
        have huniq_r' : Ω'_r_prime.UniqueAbsAt A.absId := by
          unfold State.UniqueAbsAt
          rw [State.countP_absId_eq_of_update A.absId hupd']
          exact (State.uniqueAbsAt_updateAbsVals Ω_l A.absId (pre ++ suf) A.absId).mpr huniq
        have huniq_perm_A : (Ω'_r_prime.updateAbsVals A.absId (A'.vals ++ [v])).UniqueAbsAt A_perm.absId := by
          rw [hA_perm_id]
          exact (State.uniqueAbsAt_updateAbsVals Ω'_r_prime A.absId (A'.vals ++ [v]) A.absId).mpr huniq_r'
        have hrel_clear := StateRel.absClearValue hA'_perm hplain (pre := A'.vals) (suf := []) (v := v) (by simp [A_perm]) huniq_perm_A
        simp only [List.append_nil] at hrel_clear
        have hupd_self : (Ω'_r_prime.updateAbsVals A.absId (A'.vals ++ [v])).updateAbsVals A_perm.absId A'.vals = Ω'_r_prime := by
          rw [hA_perm_id, State.updateAbsVals_updateAbsVals]
          have hA'_find : Ω'_r_prime.findAbs? A'.absId = some A' := by rw [hA'_id]; exact hA'_upd
          have huniq_A' : Ω'_r_prime.UniqueAbsAt A'.absId := by rw [hA'_id]; exact huniq_r'
          rw [← hA'_id]
          exact State.updateAbsVals_self_of_findAbs? hA'_find huniq_A'
        rw [hupd_self] at hrel_clear
        have hrel_refine : StateRel Ω'_r_prime Ω'_r :=
          StateRel.expandPair_refine hlook hupd' hfresh₀ hfresh₁ hne hupd huniq_h
        exact ⟨Ω'_l, hs_l, StateRel.trans hrel_l (StateRel.trans hrel_clear hrel_refine)⟩
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook, hfresh₀, hfresh₁, hne, hupd, huniq_h⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.absDeconstructPair hA hvals hplain₀ hplain₁ huniq⟩
    · by_cases hnotAbs : h.insideAbs = Bool.false
      · exact Reorg.expandPair_comm_abs_only hnotAbs hlook hfresh₀ hfresh₁ hne hupd rfl
          (fun x => StateRel.absDeconstructPair hA hvals hplain₀ hplain₁ huniq)
      · sorry
  | @absDeconstructSum Ω_l A w v τ_s pre suf hA hw hvals hplain huniq =>
    rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook, hfresh₀, hfresh₁, hne, hupd, huniq_h⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.absDeconstructSum hA hw hvals hplain huniq⟩
    · by_cases hnotAbs : h.insideAbs = Bool.false
      · exact Reorg.expandPair_comm_abs_only hnotAbs hlook hfresh₀ hfresh₁ hne hupd rfl
          (fun x => StateRel.absDeconstructSum hA hw hvals hplain huniq)
      · sorry
  | @absPerm Ω_l A vals' hA hperm huniq =>
    exact expandPair_comm_absPerm hA hperm huniq hstep
  | @freshSharedLoan Ω_l Ω_r h_s v_s ℓ hlook_s hfreshLoan hupd_s hnotLoanShr huniq_s =>
    exact expandPair_comm_freshSharedLoan hlook_s hfreshLoan hupd_s hnotLoanShr huniq_s hstep
  | @absEndSharedLoan Ω_l Ω_r h_a ℓ v hinAbs hlook_a hnoBor hupd_a hfreshLoan huniq_a =>
    exact expandPair_comm_absEndSharedLoan hinAbs hlook_a hnoBor hupd_a hfreshLoan huniq_a hstep
  | @splitSharedLoan Ω_l Ω₁ Ω_r h_loan ℓ₀ ℓ₁ v hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq =>
    exact expandPair_comm_splitSharedLoan hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq hstep
  | _ => sorry

theorem Reorg.expandPair_edge_holds
    {Ω_l Ω_r Ω'_r : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (_hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hlook : Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω_r.FreshSym σ₀)
    (hfresh₁ : Ω_r.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r)
    (huniq : h.UniqueAbsIn Ω_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hstep : IsZeroOrOneExpandPair Ω_r Ω'_r :=
    Or.inr ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook, hfresh₀, hfresh₁, hne, hupd, huniq⟩
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := expandPair_edge_step hrel hstep
  exact ⟨Ω'_l, hs_l.toReorg, hrel'⟩

end LeanDev.LLBCSharp

