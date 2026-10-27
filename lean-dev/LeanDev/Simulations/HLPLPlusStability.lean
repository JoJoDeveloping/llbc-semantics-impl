/-
  Simulation and Stability Theorems Relating HLPL, HLPL+, and LLBC Executions
  (Section 3.3 and Appendix A of arXiv:2404.02680).
-/
import LeanDev.LLBC.Semantics

namespace LeanDev.LLBC

/-! ## Pure `HLPL` Value and State Preservation Lemmas -/

namespace Val

theorem canMove_hlplPlus_eq_hlpl_of_isHLPL {v : Val} (h : v.isHLPL = Bool.true) :
    v.canMoveHLPLPlus = v.canMoveHLPL := by
  induction v with
  | lit _ | bot _ | ptr _ => rfl
  | left v _ ih | right v _ ih =>
    simp [isHLPL] at h
    simpa [canMoveHLPLPlus, canMoveHLPL] using ih h
  | loc _ _ => rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [isHLPL] at h
    simp [canMoveHLPLPlus, canMoveHLPL, ih₀ h.1, ih₁ h.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ =>
    simp [isHLPL] at h

theorem hasOuterLoan_false_of_isHLPL {v : Val} (h : v.isHLPL = Bool.true) :
    v.hasOuterLoan = Bool.false := by
  induction v with
  | lit _ | bot _ | ptr _ => rfl
  | left v _ ih | right v _ ih | loc _ v ih =>
    simp [isHLPL] at h
    simpa [hasOuterLoan] using ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [isHLPL] at h
    simp [hasOuterLoan, ih₀ h.1, ih₁ h.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ =>
    simp [isHLPL] at h

theorem hasOuterLoc_eq_containsLoc_of_isHLPL {v : Val} (h : v.isHLPL = Bool.true) :
    v.hasOuterLoc = v.containsLoc := by
  induction v with
  | lit _ | bot _ | ptr _ | loc _ _ => rfl
  | left v _ ih | right v _ ih =>
    simp [isHLPL] at h
    simp [hasOuterLoc, containsLoc, ih h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [isHLPL] at h
    simp [hasOuterLoc, containsLoc, ih₀ h.1, ih₁ h.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ =>
    simp [isHLPL] at h

theorem canOverwriteInAssign_hlplPlus_eq_hlpl_of_isHLPL {v : Val} (h : v.isHLPL = Bool.true) :
    v.canOverwriteInAssign .hlplPlus = v.canOverwriteInAssign .hlpl := by
  simp [canOverwriteInAssign, hasOuterLoan_false_of_isHLPL h, hasOuterLoc_eq_containsLoc_of_isHLPL h]

end Val

namespace State

theorem set_isHLPL {Ω : State} (hΩ : Ω.isHLPL) (id : Ident) {w : Val} (hw : w.isHLPL = Bool.true) :
    (Ω.set id w).isHLPL := by
  intro id' v h
  simp only [set_apply] at h
  split at h
  · cases h; exact hw
  · exact hΩ id' v h

theorem erase_isHLPL {Ω : State} (hΩ : Ω.isHLPL) (id : Ident) :
    (Ω.erase id).isHLPL := by
  intro id' v h
  simp only [erase_apply] at h
  split at h
  · cases h
  · exact hΩ id' v h

/-- Looking up a hole in a pure HLPL state returns a pure HLPL value. -/
theorem lookup_isHLPL {Ω : State} (hΩ : Ω.isHLPL) {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) : v.isHLPL = Bool.true := by
  induction h generalizing v with
  | id i => exact hΩ i v hlook
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      have hp := ih hpair
      simp [Val.isHLPL] at hp
      exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      have hp := ih hpair
      simp [Val.isHLPL] at hp
      exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ hleft
      cases hlook
      have hl := ih hleft
      simpa [Val.isHLPL] using hl
    · split at hlook <;> try contradiction
      rename_i v₀ hright
      cases hlook
      have hr := ih hright
      simpa [Val.isHLPL] using hr
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      have hb := ih hbor
      simp [Val.isHLPL] at hb
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      have hl := ih hloan
      simp [Val.isHLPL] at hl
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloc
      cases hlook
      have hl := ih hloc
      simpa [Val.isHLPL] using hl

/-- Updating a hole in a pure HLPL state with a pure HLPL value yields a pure HLPL state. -/
theorem update_isHLPL {Ω Ω' : State} (hΩ : Ω.isHLPL) {h : Hole} {w : Val}
    (hw : w.isHLPL = Bool.true) (hupd : Ω.update h w = some Ω') : Ω'.isHLPL := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd
    subst hupd
    exact Ω.set_isHLPL hΩ i hw
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Ω.lookup_isHLPL hΩ hpair
      simp [Val.isHLPL] at hp
      exact ih (by simp [Val.isHLPL, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Ω.lookup_isHLPL hΩ hpair
      simp [Val.isHLPL] at hp
      exact ih (by simp [Val.isHLPL, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.isHLPL, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.isHLPL, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hbor
      have hb := Ω.lookup_isHLPL hΩ hbor
      simp [Val.isHLPL] at hb
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloan
      have hl := Ω.lookup_isHLPL hΩ hloan
      simp [Val.isHLPL] at hl
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.isHLPL, hw]) hupd

end State

theorem CopyVal.isHLPL {v v' : Val} (hv : v.isHLPL = Bool.true) (hcopy : CopyVal v v') :
    v'.isHLPL = Bool.true := by
  induction hcopy with
  | scalar _ | ptr _ => rfl
  | sharedBorrow _ | sharedLoan _ _ => simp [Val.isHLPL] at hv
  | loc _ ih =>
    simp [Val.isHLPL] at hv
    exact ih hv
  | sumLeft _ ih | sumRight _ ih =>
    simp [Val.isHLPL] at hv
    simpa [Val.isHLPL] using ih hv
  | pair _ _ ih₀ ih₁ =>
    simp [Val.isHLPL] at hv
    simp [Val.isHLPL, ih₀ hv.1, ih₁ hv.2]

/-! ## Equivalence of Place Resolution between `HLPL` and `HLPL+` on Pure HLPL States -/

theorem ResolvePlace.to_hlplPlus {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace .hlpl Ω k p h) : ResolvePlace .hlplPlus Ω k p h := by
  refine @ResolvePlace.rec .hlpl Ω
    (fun k p h _ => ResolvePlace .hlplPlus Ω k p h)
    (fun k p h _ => ResolvePlaceIn .hlplPlus Ω k p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom; exact .base hdom
  · intro k p h v₀ v₁ _ hlook ih; exact .projPairFst ih hlook
  · intro k p h v₀ v₁ _ hlook hfst ih; exact .projPairSnd ih hlook hfst
  · intro k p h v τ₁ _ hlook ih; exact .projSumLeft ih hlook
  · intro k p h v τ₀ _ hlook ih; exact .projSumRight ih hlook
  · intro k p h ℓ v hm; simp at hm
  · intro p h h_loan ℓ v hm; simp at hm
  · intro k p h h_loc ℓ v _ hk _ hlook hloc ih
    exact .derefPtrLocVal (Or.inr rfl) hk ih hlook hloc
  · intro k p h h_loc ℓ v _ hk _ hlook hloc ih
    exact .derefPtrLoc (Or.inr rfl) hk ih hlook hloc
  · intro p h h_loan ℓ v hm; simp at hm
  · intro k p h _ ih; exact .sub ih
  · intro p h ℓ v hm; simp at hm
  · intro p h ℓ v _ _ hlook ih; exact .loc (Or.inr rfl) ih hlook

theorem ResolvePlace.of_hlplPlus_isHLPL {Ω : State} (hΩ : Ω.isHLPL) {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace .hlplPlus Ω k p h) : ResolvePlace .hlpl Ω k p h := by
  refine @ResolvePlace.rec .hlplPlus Ω
    (fun k p h _ => ResolvePlace .hlpl Ω k p h)
    (fun k p h _ => ResolvePlaceIn .hlpl Ω k p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom; exact .base hdom
  · intro k p h v₀ v₁ _ hlook ih; exact .projPairFst ih hlook
  · intro k p h v₀ v₁ _ hlook hfst ih; exact .projPairSnd ih hlook hfst
  · intro k p h v τ₁ _ hlook ih; exact .projSumLeft ih hlook
  · intro k p h v τ₀ _ hlook ih; exact .projSumRight ih hlook
  · intro k p h ℓ v _ _ _ hlook _
    have hv := Ω.lookup_isHLPL hΩ hlook
    simp [Val.isHLPL] at hv
  · intro p h h_loan ℓ v _ _ hlook _ _
    have hv := Ω.lookup_isHLPL hΩ hlook
    simp [Val.isHLPL] at hv
  · intro k p h h_loc ℓ v _ hk _ hlook hloc ih
    exact .derefPtrLocVal (Or.inl rfl) hk ih hlook hloc
  · intro k p h h_loc ℓ v _ hk _ hlook hloc ih
    exact .derefPtrLoc (Or.inl rfl) hk ih hlook hloc
  · intro p h h_loan ℓ v _ _ _ hloan _
    have hv := Ω.lookup_isHLPL hΩ hloan
    simp [Val.isHLPL] at hv
  · intro k p h _ ih; exact .sub ih
  · intro p h ℓ v _ _ hlook _
    have hv := Ω.lookup_isHLPL hΩ hlook
    simp [Val.isHLPL] at hv
  · intro p h ℓ v _ _ hlook ih
    exact .loc (Or.inl rfl) ih hlook

theorem resolvePlace_hlplPlus_iff_hlpl {Ω : State} (hΩ : Ω.isHLPL) {k : Cap} {p : Place} {h : Hole} :
    ResolvePlace .hlplPlus Ω k p h ↔ ResolvePlace .hlpl Ω k p h :=
  ⟨ResolvePlace.of_hlplPlus_isHLPL hΩ, ResolvePlace.to_hlplPlus⟩

theorem readPlace_hlplPlus_iff_hlpl {Ω : State} (hΩ : Ω.isHLPL) {k : Cap} {p : Place} {v : Val} :
    ReadPlace .hlplPlus Ω k p v ↔ ReadPlace .hlpl Ω k p v := by
  constructor
  · rintro ⟨hres, hlook, hsize⟩
    exact ⟨hres.of_hlplPlus_isHLPL hΩ, hlook, hsize⟩
  · rintro ⟨hres, hlook, hsize⟩
    exact ⟨hres.to_hlplPlus, hlook, hsize⟩

/-! ## Stability of `HLPL` inside `HLPL+` (Section 3.3 & Appendix A of arXiv:2404.02680) -/

theorem pointerLocStep_hlplPlus_iff_hlpl {Ω : State} {v v' : Val} {ℓ : Loan}
    (hv : v.isHLPL = Bool.true) :
    PointerLocStep .hlplPlus Ω v v' ℓ ↔ PointerLocStep .hlpl Ω v v' ℓ := by
  have hnoLoan : ∀ ℓ₀ v'', v ≠ .loanShr ℓ₀ v'' := by
    intro ℓ₀ v'' hEq
    subst hEq
    simp [Val.isHLPL] at hv
  have hnoLoanMut : ∀ ℓ₀ τ₀, v ≠ .loanMut ℓ₀ τ₀ := by
    intro ℓ₀ τ₀ hEq
    subst hEq
    simp [Val.isHLPL] at hv
  simp only [PointerLocStep]
  constructor
  · rintro (⟨v'', (hloc | hloan), hv'⟩ | ⟨hne, _, hfresh, hv'⟩)
    · exact Or.inl ⟨v'', hloc, hv'⟩
    · exact False.elim (hnoLoan ℓ v'' hloan)
    · exact Or.inr ⟨fun ℓ₀ v'' => (hne ℓ₀ v'').1, hfresh, hv'⟩
  · rintro (⟨v'', hloc, hv'⟩ | ⟨hne, hfresh, hv'⟩)
    · exact Or.inl ⟨v'', Or.inl hloc, hv'⟩
    · exact Or.inr ⟨fun ℓ₀ v'' => ⟨hne ℓ₀ v'', hnoLoan ℓ₀ v''⟩, hnoLoanMut, hfresh, hv'⟩

theorem EvalOp.hlplPlus_stable {Ω Ω' : State} {op : Operand} {v : Val}
    (hΩ : Ω.isHLPL) (heval : EvalOp .hlplPlus Ω op v Ω') :
    v.isHLPL = Bool.true ∧ Ω'.isHLPL ∧ EvalOp .hlpl Ω op v Ω' := by
  induction heval with
  | @move _ _ _ _ v₀ hres hlook hvalid hupd hsize =>
    have hv := State.lookup_isHLPL hΩ hlook
    have hΩ' := State.update_isHLPL hΩ rfl hupd
    have hres' := hres.of_hlplPlus_isHLPL hΩ
    have hvalid' : v₀.canMove .hlpl = Bool.true := by
      simpa [Val.canMove, Val.canMove_hlplPlus_eq_hlpl_of_isHLPL hv] using hvalid
    exact ⟨hv, hΩ', .move hres' hlook hvalid' hupd hsize⟩
  | copy hread hcopy =>
    rcases hread with ⟨hres, hlook, hsize⟩
    have hv := State.lookup_isHLPL hΩ hlook
    have hv' := hcopy.isHLPL hv
    exact ⟨hv', hΩ, .copy ⟨hres.of_hlplPlus_isHLPL hΩ, hlook, hsize⟩ hcopy⟩
  | const l =>
    exact ⟨rfl, hΩ, .const l⟩
  | sumLeft _ ih =>
    obtain ⟨hv, hΩ', heval'⟩ := ih hΩ
    exact ⟨hv, hΩ', .sumLeft heval'⟩
  | sumRight _ ih =>
    obtain ⟨hv, hΩ', heval'⟩ := ih hΩ
    exact ⟨hv, hΩ', .sumRight heval'⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨hv₀, hΩ₁, heval₀⟩ := ih₀ hΩ
    obtain ⟨hv₁, hΩ₂, heval₁⟩ := ih₁ hΩ₁
    exact ⟨by simp [Val.isHLPL, hv₀, hv₁], hΩ₂, .pair heval₀ heval₁⟩

theorem EvalOp.to_hlplPlus {Ω Ω' : State} {op : Operand} {v : Val}
    (hΩ : Ω.isHLPL) (heval : EvalOp .hlpl Ω op v Ω') :
     v.isHLPL = Bool.true ∧ Ω'.isHLPL ∧ EvalOp .hlplPlus Ω op v Ω' := by
  induction heval with
  | @move _ _ _ _ v₀ hres hlook hvalid hupd hsize =>
    have hv := State.lookup_isHLPL hΩ hlook
    have hΩ' := State.update_isHLPL hΩ rfl hupd
    have hvalid' : v₀.canMove .hlplPlus = Bool.true := by
      simpa [Val.canMove, Val.canMove_hlplPlus_eq_hlpl_of_isHLPL hv] using hvalid
    exact ⟨hv, hΩ', .move hres.to_hlplPlus hlook hvalid' hupd hsize⟩
  | copy hread hcopy =>
    rcases hread with ⟨hres, hlook, hsize⟩
    have hv := State.lookup_isHLPL hΩ hlook
    have hv' := hcopy.isHLPL hv
    exact ⟨hv', hΩ, .copy ⟨hres.to_hlplPlus, hlook, hsize⟩ hcopy⟩
  | const l =>
    exact ⟨rfl, hΩ, .const l⟩
  | sumLeft _ ih =>
    obtain ⟨hv, hΩ', heval'⟩ := ih hΩ
    exact ⟨hv, hΩ', .sumLeft heval'⟩
  | sumRight _ ih =>
    obtain ⟨hv, hΩ', heval'⟩ := ih hΩ
    exact ⟨hv, hΩ', .sumRight heval'⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨hv₀, hΩ₁, heval₀⟩ := ih₀ hΩ
    obtain ⟨hv₁, hΩ₂, heval₁⟩ := ih₁ hΩ₁
    exact ⟨by simp [Val.isHLPL, hv₀, hv₁], hΩ₂, .pair heval₀ heval₁⟩

theorem EvalRval.hlplPlus_stable {Ω Ω' : State} {rv : Rval} {v : Val}
    (hΩ : Ω.isHLPL) (heval : EvalRval .hlplPlus Ω rv v Ω') :
    v.isHLPL = Bool.true ∧ Ω'.isHLPL ∧ EvalRval .hlpl Ω rv v Ω' := by
  cases heval with
  | op hop =>
    obtain ⟨hv, hΩ', hop'⟩ := hop.hlplPlus_stable hΩ
    exact ⟨hv, hΩ', .op hop'⟩
  | mutBorrow hm | sharedBorrow hm | reservedBorrow hm =>
    simp at hm
  | @pointer _ _ _ _ v₀ v' ℓ _ hk hres hlook hstep hupd =>
    have hv := State.lookup_isHLPL hΩ hlook
    have hstep' : PointerLocStep .hlpl Ω v₀ v' ℓ :=
      (pointerLocStep_hlplPlus_iff_hlpl hv).mp hstep
    have hv' : v'.isHLPL = Bool.true := by
      rcases hstep' with ⟨v'', _, rfl⟩ | ⟨_, _, rfl⟩
      · exact hv
      · simpa [Val.isHLPL] using hv
    have hΩ' := State.update_isHLPL hΩ hv' hupd
    exact ⟨rfl, hΩ', .pointer (Or.inl rfl) hk (hres.of_hlplPlus_isHLPL hΩ) hlook hstep' hupd⟩
  | unOpNeg hop =>
    obtain ⟨_, hΩ', hop'⟩ := hop.hlplPlus_stable hΩ
    exact ⟨rfl, hΩ', .unOpNeg hop'⟩
  | unOpNot hop =>
    obtain ⟨_, hΩ', hop'⟩ := hop.hlplPlus_stable hΩ
    exact ⟨rfl, hΩ', .unOpNot hop'⟩
  | binOpAdd hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.hlplPlus_stable hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.hlplPlus_stable hΩ₁
    exact ⟨rfl, hΩ₂, .binOpAdd hop₀' hop₁'⟩
  | binOpSub hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.hlplPlus_stable hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.hlplPlus_stable hΩ₁
    exact ⟨rfl, hΩ₂, .binOpSub hop₀' hop₁'⟩
  | binOpMul hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.hlplPlus_stable hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.hlplPlus_stable hΩ₁
    exact ⟨rfl, hΩ₂, .binOpMul hop₀' hop₁'⟩
  | binOpLe hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.hlplPlus_stable hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.hlplPlus_stable hΩ₁
    exact ⟨rfl, hΩ₂, .binOpLe hop₀' hop₁'⟩
  | binOpEq hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.hlplPlus_stable hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.hlplPlus_stable hΩ₁
    exact ⟨rfl, hΩ₂, .binOpEq hop₀' hop₁'⟩

theorem EvalRval.to_hlplPlus {Ω Ω' : State} {rv : Rval} {v : Val}
    (hΩ : Ω.isHLPL) (heval : EvalRval .hlpl Ω rv v Ω') :
    v.isHLPL = Bool.true ∧ Ω'.isHLPL ∧ EvalRval .hlplPlus Ω rv v Ω' := by
  cases heval with
  | op hop =>
    obtain ⟨hv, hΩ', hop'⟩ := hop.to_hlplPlus hΩ
    exact ⟨hv, hΩ', .op hop'⟩
  | mutBorrow hm | sharedBorrow hm | reservedBorrow hm =>
    simp at hm
  | @pointer _ _ _ _ v₀ v' ℓ _ hk hres hlook hstep hupd =>
    have hv := State.lookup_isHLPL hΩ hlook
    have hstep' : PointerLocStep .hlplPlus Ω v₀ v' ℓ :=
      (pointerLocStep_hlplPlus_iff_hlpl hv).mpr hstep
    have hv' : v'.isHLPL = Bool.true := by
      rcases hstep with ⟨v'', _, rfl⟩ | ⟨_, _, rfl⟩
      · exact hv
      · simpa [Val.isHLPL] using hv
    have hΩ' := State.update_isHLPL hΩ hv' hupd
    exact ⟨rfl, hΩ', .pointer (Or.inr rfl) hk hres.to_hlplPlus hlook hstep' hupd⟩
  | unOpNeg hop =>
    obtain ⟨_, hΩ', hop'⟩ := hop.to_hlplPlus hΩ
    exact ⟨rfl, hΩ', .unOpNeg hop'⟩
  | unOpNot hop =>
    obtain ⟨_, hΩ', hop'⟩ := hop.to_hlplPlus hΩ
    exact ⟨rfl, hΩ', .unOpNot hop'⟩
  | binOpAdd hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.to_hlplPlus hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.to_hlplPlus hΩ₁
    exact ⟨rfl, hΩ₂, .binOpAdd hop₀' hop₁'⟩
  | binOpSub hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.to_hlplPlus hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.to_hlplPlus hΩ₁
    exact ⟨rfl, hΩ₂, .binOpSub hop₀' hop₁'⟩
  | binOpMul hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.to_hlplPlus hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.to_hlplPlus hΩ₁
    exact ⟨rfl, hΩ₂, .binOpMul hop₀' hop₁'⟩
  | binOpLe hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.to_hlplPlus hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.to_hlplPlus hΩ₁
    exact ⟨rfl, hΩ₂, .binOpLe hop₀' hop₁'⟩
  | binOpEq hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.to_hlplPlus hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.to_hlplPlus hΩ₁
    exact ⟨rfl, hΩ₂, .binOpEq hop₀' hop₁'⟩

theorem Reorg.hlplPlus_stable {Ω Ω' : State}
    (hΩ : Ω.isHLPL) (hreorg : Reorg .hlplPlus Ω Ω') :
    Ω'.isHLPL ∧ Reorg .hlpl Ω Ω' := by
  induction hreorg with
  | endMutBorrow _ hloan =>
    have hv := State.lookup_isHLPL hΩ hloan
    simp [Val.isHLPL] at hv
  | endSharedReservedBorrow _ _ _ _ hloan =>
    have hv := State.lookup_isHLPL hΩ hloan
    simp [Val.isHLPL] at hv
  | endSharedLoan _ hlook =>
    have hv := State.lookup_isHLPL hΩ hlook
    simp [Val.isHLPL] at hv
  | activateReserved _ hloan =>
    have hv := State.lookup_isHLPL hΩ hloan
    simp [Val.isHLPL] at hv
  | endPointer _ hlook hupd =>
    exact ⟨State.update_isHLPL hΩ rfl hupd, .endPointer (Or.inl rfl) hlook hupd⟩
  | endLoc _ hlook hnoPtr _ hupd =>
    have hloc := State.lookup_isHLPL hΩ hlook
    simp [Val.isHLPL] at hloc
    exact ⟨State.update_isHLPL hΩ hloc hupd,
      .endLoc (Or.inl rfl) hlook hnoPtr (by intro h; simp at h) hupd⟩
  | sharedLoanToLoc _ hlook =>
    have hv := State.lookup_isHLPL hΩ hlook
    simp [Val.isHLPL] at hv
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨hΩ₁, hr₁⟩ := ih₁ hΩ
    obtain ⟨hΩ₂, hr₂⟩ := ih₂ hΩ₁
    exact ⟨hΩ₂, .seq hr₁ hr₂⟩
  | none Ω₀ =>
    exact ⟨hΩ, .none Ω₀⟩

theorem Val.not_containsBorrowShrRes_of_isHLPL {v : Val} {ℓ : Loan}
    (hv : v.isHLPL = Bool.true) : v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | ptr _ => rfl
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ =>
    simp [Val.isHLPL] at hv
  | left v _ ih | right v _ ih | loc _ v ih =>
    simp only [Val.isHLPL] at hv
    simpa [Val.containsBorrowShrRes] using ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isHLPL, Bool.and_eq_true] at hv
    simp [Val.containsBorrowShrRes, ih₀ hv.1, ih₁ hv.2]

theorem State.not_containsBorrowShrRes_of_isHLPL {Ω : State} {ℓ : Loan}
    (hΩ : Ω.isHLPL) : ¬ Ω.containsBorrowShrRes ℓ := by
  rintro ⟨id, v, hlook, hcon⟩
  rw [Val.not_containsBorrowShrRes_of_isHLPL (hΩ id v hlook)] at hcon
  contradiction

theorem Reorg.to_hlplPlus {Ω Ω' : State} (hΩ : Ω.isHLPL) (hreorg : Reorg .hlpl Ω Ω') :
    Ω'.isHLPL ∧ Reorg .hlplPlus Ω Ω' := by
  induction hreorg with
  | endMutBorrow hm | endSharedReservedBorrow hm | endSharedLoan hm | activateReserved hm
  | sharedLoanToLoc hm =>
    simp at hm
  | endPointer _ hlook hupd =>
    exact ⟨State.update_isHLPL hΩ rfl hupd, .endPointer (Or.inr rfl) hlook hupd⟩
  | endLoc _ hlook hnoPtr _ hupd =>
    have hloc := State.lookup_isHLPL hΩ hlook
    simp [Val.isHLPL] at hloc
    exact ⟨State.update_isHLPL hΩ hloc hupd,
      .endLoc (Or.inr rfl) hlook hnoPtr (fun _ => State.not_containsBorrowShrRes_of_isHLPL hΩ) hupd⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨hΩ₁, hr₁⟩ := ih₁ hΩ
    obtain ⟨hΩ₂, hr₂⟩ := ih₂ hΩ₁
    exact ⟨hΩ₂, .seq hr₁ hr₂⟩
  | none Ω₀ =>
    exact ⟨hΩ, .none Ω₀⟩

theorem InitVars.isHLPL {Ω Ω' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.isHLPL) (hinit : InitVars Ω xs Ω') :
    Ω'.isHLPL := by
  induction hinit with
  | nil => exact hΩ
  | @cons _ _ x _ _ _ _ ih => exact ih (State.set_isHLPL hΩ (.var x) rfl)

theorem PassArgs.hlplPlus_to_hlpl {Ω Ω' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hΩ : Ω.isHLPL) (hargs : PassArgs .hlplPlus Ω xs ops Ω') :
    Ω'.isHLPL ∧ PassArgs .hlpl Ω xs ops Ω' := by
  induction hargs with
  | nil Ω₀ => exact ⟨hΩ, .nil Ω₀⟩
  | @cons _ _ _ x _ _ _ _ _ hop hfresh _ hsize ih =>
    obtain ⟨hv, hΩ₁, hop'⟩ := hop.hlplPlus_stable hΩ
    obtain ⟨hΩ₂, hrest'⟩ := ih (State.set_isHLPL hΩ₁ (.var x) hv)
    exact ⟨hΩ₂, .cons hop' hfresh hrest' hsize⟩

alias PassArgs.hlplPlus_stable := PassArgs.hlplPlus_to_hlpl

theorem PassArgs.hlpl_to_hlplPlus {Ω Ω' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hΩ : Ω.isHLPL) (hargs : PassArgs .hlpl Ω xs ops Ω') :
    Ω'.isHLPL ∧ PassArgs .hlplPlus Ω xs ops Ω' := by
  induction hargs with
  | nil Ω₀ => exact ⟨hΩ, .nil Ω₀⟩
  | @cons _ _ _ x _ _ _ _ _ hop hfresh _ hsize ih =>
    obtain ⟨hv, hΩ₁, hop'⟩ := hop.to_hlplPlus hΩ
    obtain ⟨hΩ₂, hrest'⟩ := ih (State.set_isHLPL hΩ₁ (.var x) hv)
    exact ⟨hΩ₂, .cons hop' hfresh hrest' hsize⟩

alias PassArgs.to_hlplPlus := PassArgs.hlpl_to_hlplPlus

theorem DropVars.hlplPlus_to_hlpl {Ω Ω' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.isHLPL) (hdrop : DropVars .hlplPlus Ω xs Ω') :
    Ω'.isHLPL ∧ DropVars .hlpl Ω xs Ω' := by
  induction hdrop with
  | nil Ω₀ => exact ⟨hΩ, .nil Ω₀⟩
  | @cons _ Ω₁ _ x _ _ _ v_p u hres hlook hoverwrite hupd hfresh _ hsize ih =>
    have hres' := hres.of_hlplPlus_isHLPL hΩ
    have hvp := State.lookup_isHLPL hΩ hlook
    have hoverwrite' : v_p.canOverwriteInAssign .hlpl = Bool.true := by
      simpa [Val.canOverwriteInAssign_hlplPlus_eq_hlpl_of_isHLPL hvp] using hoverwrite
    have hΩ₁ := State.update_isHLPL hΩ rfl hupd
    have hΩ₁' := State.erase_isHLPL (State.set_isHLPL hΩ₁ (.unnamed u) hvp) (.var x)
    obtain ⟨hΩ₂, hrest'⟩ := ih hΩ₁'
    exact ⟨hΩ₂, .cons hres' hlook hoverwrite' hupd hfresh hrest' hsize⟩

alias DropVars.hlplPlus_stable := DropVars.hlplPlus_to_hlpl

theorem DropVars.hlpl_to_hlplPlus {Ω Ω' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.isHLPL) (hdrop : DropVars .hlpl Ω xs Ω') :
    Ω'.isHLPL ∧ DropVars .hlplPlus Ω xs Ω' := by
  induction hdrop with
  | nil Ω₀ => exact ⟨hΩ, .nil Ω₀⟩
  | @cons _ Ω₁ _ x _ _ _ v_p u hres hlook hoverwrite hupd hfresh _ hsize ih =>
    have hres' := hres.to_hlplPlus
    have hvp := State.lookup_isHLPL hΩ hlook
    have hoverwrite' : v_p.canOverwriteInAssign .hlplPlus = Bool.true := by
      simpa [Val.canOverwriteInAssign_hlplPlus_eq_hlpl_of_isHLPL hvp] using hoverwrite
    have hΩ₁ := State.update_isHLPL hΩ rfl hupd
    have hΩ₁' := State.erase_isHLPL (State.set_isHLPL hΩ₁ (.unnamed u) hvp) (.var x)
    obtain ⟨hΩ₂, hrest'⟩ := ih hΩ₁'
    exact ⟨hΩ₂, .cons hres' hlook hoverwrite' hupd hfresh hrest' hsize⟩

alias DropVars.to_hlplPlus := DropVars.hlpl_to_hlplPlus

theorem PopReturn.hlplPlus_to_hlpl {Ω Ω' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hΩ : Ω.isHLPL) (hpop : PopReturn .hlplPlus Ω retVar retTy dest Ω') :
    Ω'.isHLPL ∧ PopReturn .hlpl Ω retVar retTy dest Ω' := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    obtain ⟨hv, hΩ₁, hmove'⟩ := hmove.hlplPlus_stable hΩ
    have hΩ₁' := State.erase_isHLPL hΩ₁ (.var retVar)
    have hres' := hres.of_hlplPlus_isHLPL hΩ₁'
    have hvp := State.lookup_isHLPL hΩ₁' hlook
    have hΩ₂ := State.update_isHLPL hΩ₁' hv hupd
    exact ⟨State.set_isHLPL hΩ₂ _ hvp, .mk hmove' hres' hlook
      (by simpa [Val.canOverwriteInAssign_hlplPlus_eq_hlpl_of_isHLPL hvp] using hoverwrite) hupd hfresh hsize_p hsize_v⟩

alias PopReturn.hlplPlus_stable := PopReturn.hlplPlus_to_hlpl

theorem PopReturn.hlpl_to_hlplPlus {Ω Ω' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hΩ : Ω.isHLPL) (hpop : PopReturn .hlpl Ω retVar retTy dest Ω') :
    Ω'.isHLPL ∧ PopReturn .hlplPlus Ω retVar retTy dest Ω' := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    obtain ⟨hv, hΩ₁, hmove'⟩ := hmove.to_hlplPlus hΩ
    have hΩ₁' := State.erase_isHLPL hΩ₁ (.var retVar)
    have hres' := hres.to_hlplPlus
    have hvp := State.lookup_isHLPL hΩ₁' hlook
    have hΩ₂ := State.update_isHLPL hΩ₁' hv hupd
    exact ⟨State.set_isHLPL hΩ₂ _ hvp, .mk hmove' hres' hlook
      (by simpa [Val.canOverwriteInAssign_hlplPlus_eq_hlpl_of_isHLPL hvp] using hoverwrite) hupd hfresh hsize_p hsize_v⟩

alias PopReturn.to_hlplPlus := PopReturn.hlpl_to_hlplPlus

/-- `HLPL` is a stable subset of `HLPL+` (`HLPL-HLPL+-Coincide` in Section 3.3 of arXiv:2404.02680):
    any `HLPL+` evaluation starting from a pure `HLPL` state stays in `HLPL` and is a valid `HLPL` evaluation. -/
theorem StepEvalStmt.hlplPlus_stable {prog : Prog} {n : Nat} {Ω : State} {s : Stmt} {res : StepResult}
    (hΩ : Ω.isHLPL) (heval : StepEvalStmt .hlplPlus prog n Ω s res) :
    StepEvalStmt .hlpl prog n Ω s res ∧ (∀ r Ω', res = .done r Ω' → Ω'.isHLPL) := by
  induction heval with
  | zero Ω₀ s =>
    exact ⟨.zero Ω₀ s, by intro _ _ h; cases h⟩
  | reorg hreorg _ ih =>
    obtain ⟨hΩ₁, hreorg'⟩ := hreorg.hlplPlus_stable hΩ
    obtain ⟨heval', hdone⟩ := ih hΩ₁
    exact ⟨.reorg hreorg' heval', hdone⟩
  | skip n Ω₀ =>
    refine ⟨.skip n Ω₀, ?_⟩
    intro _ _ h; cases h; exact hΩ
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨heval₀', hdone₀⟩ := ih₀ hΩ
    have hΩ₁ := hdone₀ .unit _ rfl
    obtain ⟨heval₁', hdone₁⟩ := ih₁ hΩ₁
    exact ⟨.seqUnit heval₀' heval₁', hdone₁⟩
  | seqPropagate hr _ ih₀ =>
    obtain ⟨heval₀', hdone₀⟩ := ih₀ hΩ
    exact ⟨.seqPropagate hr heval₀', hdone₀⟩
  | seqDiv _ ih₀ =>
    obtain ⟨heval₀', _⟩ := ih₀ hΩ
    exact ⟨.seqDiv heval₀', by intro _ _ h; cases h⟩
  | ifTrue hcond _ ih =>
    obtain ⟨_, hΩ', hcond'⟩ := hcond.hlplPlus_stable hΩ
    obtain ⟨heval', hdone⟩ := ih hΩ'
    exact ⟨.ifTrue hcond' heval', hdone⟩
  | ifFalse hcond _ ih =>
    obtain ⟨_, hΩ', hcond'⟩ := hcond.hlplPlus_stable hΩ
    obtain ⟨heval', hdone⟩ := ih hΩ'
    exact ⟨.ifFalse hcond' heval', hdone⟩
  | matchSum hread hbranch _ ih =>
    have hread' := (readPlace_hlplPlus_iff_hlpl hΩ).mp hread
    obtain ⟨heval', hdone⟩ := ih hΩ
    exact ⟨.matchSum hread' hbranch heval', hdone⟩
  | output hread hcopy =>
    have hread' := (readPlace_hlplPlus_iff_hlpl hΩ).mp hread
    refine ⟨.output hread' hcopy, ?_⟩
    intro _ _ h; cases h; exact hΩ
  | @assign _ _ Ω' Ω'' _ _ _ _ v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    obtain ⟨hv, hΩ', hrv'⟩ := hrv.hlplPlus_stable hΩ
    have hres' := hres.of_hlplPlus_isHLPL hΩ'
    have hvp := State.lookup_isHLPL hΩ' hlook
    have hoverwrite' : v_p.canOverwriteInAssign .hlpl = Bool.true := by
      simpa [Val.canOverwriteInAssign_hlplPlus_eq_hlpl_of_isHLPL hvp] using hoverwrite
    have hΩ'' := State.update_isHLPL hΩ' hv hupd
    have hΩ''' := State.set_isHLPL hΩ'' (.unnamed u) hvp
    refine ⟨.assign hrv' hres' hlook hoverwrite' hupd hfresh hsize_p hsize_v, ?_⟩
    intro _ _ h; cases h; exact hΩ'''
  | ret n Ω₀ =>
    refine ⟨.ret n Ω₀, ?_⟩
    intro _ _ h; cases h; exact hΩ
  | panic n Ω₀ =>
    refine ⟨.panic n Ω₀, ?_⟩
    intro _ _ h; cases h; exact hΩ
  | brk n Ω₀ i =>
    refine ⟨.brk n Ω₀ i, ?_⟩
    intro _ _ h; cases h; exact hΩ
  | cont n Ω₀ i =>
    refine ⟨.cont n Ω₀ i, ?_⟩
    intro _ _ h; cases h; exact hΩ
  | loopBreakInner _ ih =>
    obtain ⟨heval', hdone⟩ := ih hΩ
    refine ⟨.loopBreakInner heval', ?_⟩
    intro _ _ h; cases h; exact hdone (.brk 0) _ rfl
  | loopBreakOuter _ ih =>
    obtain ⟨heval', hdone⟩ := ih hΩ
    refine ⟨.loopBreakOuter heval', ?_⟩
    intro _ _ h; cases h; exact hdone (.brk _) _ rfl
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨heval₁', hdone₁⟩ := ih₁ hΩ
    have hΩ' := hdone₁ (.cont 0) _ rfl
    obtain ⟨heval₂', hdone₂⟩ := ih₂ hΩ'
    exact ⟨.loopContinueInner heval₁' heval₂', hdone₂⟩
  | loopContinueOuter _ ih =>
    obtain ⟨heval', hdone⟩ := ih hΩ
    refine ⟨.loopContinueOuter heval', ?_⟩
    intro _ _ h; cases h; exact hdone (.cont _) _ rfl
  | loopPanic _ ih =>
    obtain ⟨heval', hdone⟩ := ih hΩ
    refine ⟨.loopPanic heval', ?_⟩
    intro _ _ h; cases h; exact hdone .panic _ rfl
  | loopReturn _ ih =>
    obtain ⟨heval', hdone⟩ := ih hΩ
    refine ⟨.loopReturn heval', ?_⟩
    intro _ _ h; cases h; exact hdone .ret _ rfl
  | loopDiv _ ih =>
    obtain ⟨heval', _⟩ := ih hΩ
    exact ⟨.loopDiv heval', by intro _ _ h; cases h⟩
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    obtain ⟨hΩ₁, hargs'⟩ := hargs.hlplPlus_to_hlpl hΩ
    have hΩ₂ := hinit.isHLPL hΩ₁
    obtain ⟨hbody', hdone⟩ := ih hΩ₂
    have hΩ₃ := hdone .ret _ rfl
    obtain ⟨hΩ₄, hdrop'⟩ := hdrop.hlplPlus_to_hlpl hΩ₃
    obtain ⟨hΩ₅, hpop'⟩ := hpop.hlplPlus_to_hlpl hΩ₄
    refine ⟨.callRet hfd hargs' hinit hbody' hdrop' hpop', ?_⟩
    intro _ _ h; cases h; exact hΩ₅
  | callPanic hfd hargs hinit _ ih =>
    obtain ⟨hΩ₁, hargs'⟩ := hargs.hlplPlus_to_hlpl hΩ
    have hΩ₂ := hinit.isHLPL hΩ₁
    obtain ⟨hbody', hdone⟩ := ih hΩ₂
    refine ⟨.callPanic hfd hargs' hinit hbody', ?_⟩
    intro _ _ h; cases h; exact hdone .panic _ rfl
  | callDiv hfd hargs hinit _ ih =>
    obtain ⟨hΩ₁, hargs'⟩ := hargs.hlplPlus_to_hlpl hΩ
    have hΩ₂ := hinit.isHLPL hΩ₁
    obtain ⟨hbody', _⟩ := ih hΩ₂
    exact ⟨.callDiv hfd hargs' hinit hbody', by intro _ _ h; cases h⟩

alias StepEvalStmt.hlplPlus_to_hlpl := StepEvalStmt.hlplPlus_stable

/-- Any `HLPL` evaluation starting from a pure `HLPL` state is also a valid `HLPL+` evaluation
    and stays in `HLPL`. -/
theorem StepEvalStmt.to_hlplPlus {prog : Prog} {n : Nat} {Ω : State} {s : Stmt} {res : StepResult}
    (hΩ : Ω.isHLPL) (heval : StepEvalStmt .hlpl prog n Ω s res) :
    StepEvalStmt .hlplPlus prog n Ω s res ∧ (∀ r Ω', res = .done r Ω' → Ω'.isHLPL) := by
  induction heval with
  | zero Ω₀ s =>
    exact ⟨.zero Ω₀ s, by intro _ _ h; cases h⟩
  | reorg hreorg _ ih =>
    obtain ⟨hΩ₁, hreorg'⟩ := hreorg.to_hlplPlus hΩ
    obtain ⟨heval', hdone⟩ := ih hΩ₁
    exact ⟨.reorg hreorg' heval', hdone⟩
  | skip n Ω₀ =>
    refine ⟨.skip n Ω₀, ?_⟩
    intro _ _ h; cases h; exact hΩ
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨heval₀', hdone₀⟩ := ih₀ hΩ
    have hΩ₁ := hdone₀ .unit _ rfl
    obtain ⟨heval₁', hdone₁⟩ := ih₁ hΩ₁
    exact ⟨.seqUnit heval₀' heval₁', hdone₁⟩
  | seqPropagate hr _ ih₀ =>
    obtain ⟨heval₀', hdone₀⟩ := ih₀ hΩ
    exact ⟨.seqPropagate hr heval₀', hdone₀⟩
  | seqDiv _ ih₀ =>
    obtain ⟨heval₀', _⟩ := ih₀ hΩ
    exact ⟨.seqDiv heval₀', by intro _ _ h; cases h⟩
  | ifTrue hcond _ ih =>
    obtain ⟨_, hΩ', hcond'⟩ := hcond.to_hlplPlus hΩ
    obtain ⟨heval', hdone⟩ := ih hΩ'
    exact ⟨.ifTrue hcond' heval', hdone⟩
  | ifFalse hcond _ ih =>
    obtain ⟨_, hΩ', hcond'⟩ := hcond.to_hlplPlus hΩ
    obtain ⟨heval', hdone⟩ := ih hΩ'
    exact ⟨.ifFalse hcond' heval', hdone⟩
  | matchSum hread hbranch _ ih =>
    have hread' := (readPlace_hlplPlus_iff_hlpl hΩ).mpr hread
    obtain ⟨heval', hdone⟩ := ih hΩ
    exact ⟨.matchSum hread' hbranch heval', hdone⟩
  | output hread hcopy =>
    have hread' := (readPlace_hlplPlus_iff_hlpl hΩ).mpr hread
    refine ⟨.output hread' hcopy, ?_⟩
    intro _ _ h; cases h; exact hΩ
  | @assign _ _ Ω' Ω'' _ _ _ _ v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    obtain ⟨hv, hΩ', hrv'⟩ := hrv.to_hlplPlus hΩ
    have hres' := hres.to_hlplPlus
    have hvp := State.lookup_isHLPL hΩ' hlook
    have hoverwrite' : v_p.canOverwriteInAssign .hlplPlus = Bool.true := by
      simpa [Val.canOverwriteInAssign_hlplPlus_eq_hlpl_of_isHLPL hvp] using hoverwrite
    have hΩ'' := State.update_isHLPL hΩ' hv hupd
    have hΩ''' := State.set_isHLPL hΩ'' (.unnamed u) hvp
    refine ⟨.assign hrv' hres' hlook hoverwrite' hupd hfresh hsize_p hsize_v, ?_⟩
    intro _ _ h; cases h; exact hΩ'''
  | ret n Ω₀ =>
    refine ⟨.ret n Ω₀, ?_⟩
    intro _ _ h; cases h; exact hΩ
  | panic n Ω₀ =>
    refine ⟨.panic n Ω₀, ?_⟩
    intro _ _ h; cases h; exact hΩ
  | brk n Ω₀ i =>
    refine ⟨.brk n Ω₀ i, ?_⟩
    intro _ _ h; cases h; exact hΩ
  | cont n Ω₀ i =>
    refine ⟨.cont n Ω₀ i, ?_⟩
    intro _ _ h; cases h; exact hΩ
  | loopBreakInner _ ih =>
    obtain ⟨heval', hdone⟩ := ih hΩ
    refine ⟨.loopBreakInner heval', ?_⟩
    intro _ _ h; cases h; exact hdone (.brk 0) _ rfl
  | loopBreakOuter _ ih =>
    obtain ⟨heval', hdone⟩ := ih hΩ
    refine ⟨.loopBreakOuter heval', ?_⟩
    intro _ _ h; cases h; exact hdone (.brk _) _ rfl
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨heval₁', hdone₁⟩ := ih₁ hΩ
    have hΩ' := hdone₁ (.cont 0) _ rfl
    obtain ⟨heval₂', hdone₂⟩ := ih₂ hΩ'
    exact ⟨.loopContinueInner heval₁' heval₂', hdone₂⟩
  | loopContinueOuter _ ih =>
    obtain ⟨heval', hdone⟩ := ih hΩ
    refine ⟨.loopContinueOuter heval', ?_⟩
    intro _ _ h; cases h; exact hdone (.cont _) _ rfl
  | loopPanic _ ih =>
    obtain ⟨heval', hdone⟩ := ih hΩ
    refine ⟨.loopPanic heval', ?_⟩
    intro _ _ h; cases h; exact hdone .panic _ rfl
  | loopReturn _ ih =>
    obtain ⟨heval', hdone⟩ := ih hΩ
    refine ⟨.loopReturn heval', ?_⟩
    intro _ _ h; cases h; exact hdone .ret _ rfl
  | loopDiv _ ih =>
    obtain ⟨heval', _⟩ := ih hΩ
    exact ⟨.loopDiv heval', by intro _ _ h; cases h⟩
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    obtain ⟨hΩ₁, hargs'⟩ := hargs.hlpl_to_hlplPlus hΩ
    have hΩ₂ := hinit.isHLPL hΩ₁
    obtain ⟨hbody', hdone⟩ := ih hΩ₂
    have hΩ₃ := hdone .ret _ rfl
    obtain ⟨hΩ₄, hdrop'⟩ := hdrop.hlpl_to_hlplPlus hΩ₃
    obtain ⟨hΩ₅, hpop'⟩ := hpop.hlpl_to_hlplPlus hΩ₄
    refine ⟨.callRet hfd hargs' hinit hbody' hdrop' hpop', ?_⟩
    intro _ _ h; cases h; exact hΩ₅
  | callPanic hfd hargs hinit _ ih =>
    obtain ⟨hΩ₁, hargs'⟩ := hargs.hlpl_to_hlplPlus hΩ
    have hΩ₂ := hinit.isHLPL hΩ₁
    obtain ⟨hbody', hdone⟩ := ih hΩ₂
    refine ⟨.callPanic hfd hargs' hinit hbody', ?_⟩
    intro _ _ h; cases h; exact hdone .panic _ rfl
  | callDiv hfd hargs hinit _ ih =>
    obtain ⟨hΩ₁, hargs'⟩ := hargs.hlpl_to_hlplPlus hΩ
    have hΩ₂ := hinit.isHLPL hΩ₁
    obtain ⟨hbody', _⟩ := ih hΩ₂
    exact ⟨.callDiv hfd hargs' hinit hbody', by intro _ _ h; cases h⟩

alias StepEvalStmt.hlpl_to_hlplPlus := StepEvalStmt.to_hlplPlus

theorem stepEvalStmt_hlplPlus_iff_hlpl {prog : Prog} {n : Nat} {Ω : State} (hΩ : Ω.isHLPL) {s : Stmt} {res : StepResult} :
    StepEvalStmt .hlplPlus prog n Ω s res ↔ StepEvalStmt .hlpl prog n Ω s res :=
  ⟨fun h => (h.hlplPlus_stable hΩ).1, fun h => (h.to_hlplPlus hΩ).1⟩

/-- Consequence of `HLPL` stability: any `HLPL+` forward simulation step from `Ω_l ≤ Ω_r`
    where `Ω_l` is a pure `HLPL` state immediately yields a pure `HLPL` evaluation
    (`Forward Relation for HLPL+ and HLPL` in Section 3.3 of arXiv:2404.02680). -/
theorem forward_rel_hlplPlus_to_hlpl
    {prog : Prog} {Ω_l Ω'_l Ω'_r : State} {n : Nat} {s : Stmt} {r : Outcome}
    (hHLPL : Ω_l.isHLPL)
    (heval_l : StepEvalStmt .hlplPlus prog n Ω_l s (.done r Ω'_l))
    (hrel' : StateRel Ω'_l Ω'_r) :
    StepEvalStmt .hlpl prog n Ω_l s (.done r Ω'_l) ∧ Ω'_l.isHLPL ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨heval_hlpl, hdone⟩ := heval_l.hlplPlus_stable hHLPL
  exact ⟨heval_hlpl, hdone r Ω'_l rfl, hrel'⟩

end LeanDev.LLBC
