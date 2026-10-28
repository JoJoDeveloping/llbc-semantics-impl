/-
  Stage 1 of the Forward Simulation (`From LLBC to HLPL+`, Section 3.3 of arXiv:2404.02680):
  - Pure LLBC (`isLLBC`) preservation lemmas
  - Lifting LLBC place resolution, reads, operand evaluations, and reorganizations to `HLPL+`
  - Simulating LLBC rvalue evaluation (`EvalRval .llbc`) in `HLPL+` (`EvalRval .hlplPlus`)
    with `ValStateRel` (`≤`)
  - Composing Stage 1 (`LLBC → HLPL+`), Stage 2 (`HLPL+` preserves `≤`), and Stage 3 (`HLPL+ → HLPL`)
    to obtain the end-to-end forward simulation `LLBC → HLPL`.
-/
import LeanDev.LLBC.Compilation
import LeanDev.Simulations.HoleLemmas
import LeanDev.Simulations.HLPLPlusStability

namespace LeanDev.LLBC

/-! ## Pure `LLBC` Value and State Preservation Lemmas -/

namespace Val

theorem canMove_hlplPlus_eq_llbc_of_isLLBC {v : Val} (h : v.isLLBC = Bool.true) :
    v.canMoveHLPLPlus = v.canTakeMutBor := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ => rfl
  | left v _ ih | right v _ ih | borrowMut _ v ih =>
    simp [isLLBC] at h
    simpa [canMoveHLPLPlus, canTakeMutBor] using ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [isLLBC] at h
    simp [canMoveHLPLPlus, canTakeMutBor, ih₀ h.1, ih₁ h.2]
  | loc _ _ | ptr _ =>
    simp [isLLBC] at h

theorem containsLoc_false_of_isLLBC {v : Val} (h : v.isLLBC = Bool.true) :
    v.containsLoc = Bool.false := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ => rfl
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [isLLBC] at h
    simpa [containsLoc] using ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [isLLBC] at h
    simp [containsLoc, ih₀ h.1, ih₁ h.2]
  | loc _ _ | ptr _ =>
    simp [isLLBC] at h

theorem hasOuterLoc_false_of_isLLBC {v : Val} (h : v.isLLBC = Bool.true) :
    v.hasOuterLoc = Bool.false := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ | borrowRes _ => rfl
  | left v _ ih | right v _ ih | loanShr _ v ih =>
    simp [isLLBC] at h
    simpa [hasOuterLoc] using ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [isLLBC] at h
    simp [hasOuterLoc, ih₀ h.1, ih₁ h.2]
  | loc _ _ | ptr _ =>
    simp [isLLBC] at h

theorem canOverwriteInAssign_hlplPlus_eq_llbc_of_isLLBC {v : Val} (h : v.isLLBC = Bool.true) :
    v.canOverwriteInAssign .hlplPlus = v.canOverwriteInAssign .llbc := by
  simp [canOverwriteInAssign, hasOuterLoc_false_of_isLLBC h]

theorem containsPtr_false_of_isLLBC {v : Val} (h : v.isLLBC = Bool.true) (ℓ : Loan) :
    v.containsPtr ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ => rfl
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [isLLBC] at h
    simpa [containsPtr] using ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [isLLBC] at h
    simp [containsPtr, ih₀ h.1, ih₁ h.2]
  | loc _ _ | ptr _ =>
    simp [isLLBC] at h

end Val

namespace State

theorem set_isLLBC {Ω : State} (hΩ : Ω.isLLBC) (id : Ident) {w : Val} (hw : w.isLLBC = Bool.true) :
    (Ω.set id w).isLLBC := by
  intro id' v h
  simp only [set_apply] at h
  split at h
  · cases h; exact hw
  · exact hΩ id' v h

theorem erase_isLLBC {Ω : State} (hΩ : Ω.isLLBC) (id : Ident) :
    (Ω.erase id).isLLBC := by
  intro id' v h
  simp only [erase_apply] at h
  split at h
  · cases h
  · exact hΩ id' v h

theorem lookup_isLLBC {Ω : State} (hΩ : Ω.isLLBC) {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) : v.isLLBC = Bool.true := by
  induction h generalizing v with
  | id i => exact hΩ i v hlook
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.isLLBC] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.isLLBC] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ _ hleft; cases hlook
      simpa [Val.isLLBC] using ih hleft
    · split at hlook <;> try contradiction
      rename_i v₀ _ hright; cases hlook
      simpa [Val.isLLBC] using ih hright
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      simpa [Val.isLLBC] using ih hbor
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      simpa [Val.isLLBC] using ih hloan
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloc
      have hl := ih hloc
      simp [Val.isLLBC] at hl

theorem update_isLLBC {Ω Ω' : State} (hΩ : Ω.isLLBC) {h : Hole} {w : Val}
    (hw : w.isLLBC = Bool.true) (hupd : Ω.update h w = some Ω') : Ω'.isLLBC := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd
    subst hupd
    exact Ω.set_isLLBC hΩ i hw
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Ω.lookup_isLLBC hΩ hpair
      simp [Val.isLLBC] at hp
      exact ih (by simp [Val.isLLBC, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Ω.lookup_isLLBC hΩ hpair
      simp [Val.isLLBC] at hp
      exact ih (by simp [Val.isLLBC, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.isLLBC, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.isLLBC, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.isLLBC, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.isLLBC, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloc
      have hl := Ω.lookup_isLLBC hΩ hloc
      simp [Val.isLLBC] at hl

theorem not_containsPtr_of_isLLBC {Ω : State} (hΩ : Ω.isLLBC) (ℓ : Loan) :
    ¬ Ω.containsPtr ℓ := by
  rintro ⟨id, v, hlook, hptr⟩
  have hv := hΩ id v hlook
  rw [Val.containsPtr_false_of_isLLBC hv ℓ] at hptr
  contradiction

end State

/-- Whether `v` contains any `loan^m`, `loan^s`, or `loc` subvalue.
    Every value produced by `EvalOp` or `EvalRval` in `HLPL+` (or in `LLBC` from a pure `LLBC` state)
    satisfies `v.hasLoanOrLoc = Bool.false`. -/
def Val.hasLoanOrLoc : Val → Bool
  | .loanMut _ _ | .loanShr _ _ | .loc _ _ => Bool.true
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _ | .ptr _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v => v.hasLoanOrLoc
  | .pair v₀ v₁ => v₀.hasLoanOrLoc || v₁.hasLoanOrLoc

theorem Val.hasLoanOrLoc_false_of_canMoveHLPLPlus {v : Val}
    (h : v.canMoveHLPLPlus = Bool.true) : v.hasLoanOrLoc = Bool.false := by
  induction v <;> simp [Val.canMoveHLPLPlus, Val.hasLoanOrLoc] at h ⊢
  case left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih h
  case pair _ _ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩

theorem Val.hasLoanOrLoc_false_of_isLLBC_canTakeMutBor {v : Val}
    (hllbc : v.isLLBC = Bool.true) (hvalid : v.canTakeMutBor = Bool.true) :
    v.hasLoanOrLoc = Bool.false := by
  apply Val.hasLoanOrLoc_false_of_canMoveHLPLPlus
  rwa [Val.canMove_hlplPlus_eq_llbc_of_isLLBC hllbc]

theorem CopyVal.hasLoanOrLoc_false {v v' : Val} (hcopy : CopyVal v v') :
    v'.hasLoanOrLoc = Bool.false := by
  induction hcopy with
  | scalar _ | sharedBorrow _ | ptr _ => rfl
  | loc _ ih | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.hasLoanOrLoc] using ih
  | pair _ _ ih₀ ih₁ =>
    simp [Val.hasLoanOrLoc, ih₀, ih₁]

theorem CopyVal.isLLBC {v v' : Val} (hv : v.isLLBC = Bool.true) (hcopy : CopyVal v v') :
    v'.isLLBC = Bool.true := by
  induction hcopy with
  | scalar _ | sharedBorrow _ => rfl
  | ptr _ | loc _ _ => simp [Val.isLLBC] at hv
  | sharedLoan _ ih =>
    simp [Val.isLLBC] at hv
    exact ih hv
  | sumLeft _ ih | sumRight _ ih =>
    simp [Val.isLLBC] at hv
    simpa [Val.isLLBC] using ih hv
  | pair _ _ ih₀ ih₁ =>
    simp [Val.isLLBC] at hv
    simp [Val.isLLBC, ih₀ hv.1, ih₁ hv.2]

/-! ## Lifting `LLBC` Place Resolution, Operand Evaluation, and Reorganization to `HLPL+` -/

theorem ResolvePlace.llbc_to_hlplPlus {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace .llbc Ω k p h) : ResolvePlace .hlplPlus Ω k p h := by
  refine @ResolvePlace.rec .llbc Ω
    (fun k p h _ => ResolvePlace .hlplPlus Ω k p h)
    (fun k p h _ => ResolvePlaceIn .hlplPlus Ω k p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom; exact .base hdom
  · intro k p h v₀ v₁ _ hlook ih; exact .projPairFst ih hlook
  · intro k p h v₀ v₁ _ hlook hfst ih; exact .projPairSnd ih hlook hfst
  · intro k p h v _ _ hlook ih; exact .projSumLeft ih hlook
  · intro k p h v _ _ hlook ih; exact .projSumRight ih hlook
  · intro k p h ℓ v _ hk _ hlook ih
    exact .derefMutBorrow (Or.inr rfl) hk ih hlook
  · intro p h h_loan ℓ v _ _ hlook hloan ih
    exact .derefSharedBorrow (Or.inr rfl) ih hlook hloan
  · intro k p h h_loc ℓ v hm; simp at hm
  · intro k p h h_loc ℓ v hm; simp at hm
  · intro p h h_loan ℓ v hm; simp at hm
  · intro k p h _ ih; exact .sub ih
  · intro p h ℓ v _ _ hlook ih; exact .sharedLoan (Or.inr rfl) ih hlook
  · intro p h ℓ v hm; simp at hm

theorem ReadPlace.llbc_to_hlplPlus {Ω : State} {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace .llbc Ω k p v) : ReadPlace .hlplPlus Ω k p v := by
  rcases hread with ⟨hres, hlook, hsize⟩
  exact ⟨hres.llbc_to_hlplPlus, hlook, hsize⟩

theorem EvalOp.llbc_to_hlplPlus {Ω Ω' : State} {op : Operand} {v : Val}
    (hΩ : Ω.isLLBC) (heval : EvalOp .llbc Ω op v Ω') :
    v.isLLBC = Bool.true ∧ Ω'.isLLBC ∧ EvalOp .hlplPlus Ω op v Ω' := by
  induction heval with
  | @move _ _ _ _ v₀ hres hlook hvalid hupd hsize =>
    have hv := State.lookup_isLLBC hΩ hlook
    have hΩ' := State.update_isLLBC hΩ rfl hupd
    have hvalid' : v₀.canMove .hlplPlus = Bool.true := by
      simpa [Val.canMove, Val.canMove_hlplPlus_eq_llbc_of_isLLBC hv] using hvalid
    exact ⟨hv, hΩ', .move hres.llbc_to_hlplPlus hlook hvalid' hupd hsize⟩
  | copy hread hcopy =>
    rcases hread with ⟨hres, hlook, hsize⟩
    have hv := State.lookup_isLLBC hΩ hlook
    have hv' := hcopy.isLLBC hv
    exact ⟨hv', hΩ, .copy ⟨hres.llbc_to_hlplPlus, hlook, hsize⟩ hcopy⟩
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
    exact ⟨by simp [Val.isLLBC, hv₀, hv₁], hΩ₂, .pair heval₀ heval₁⟩

theorem EvalOp.hasLoanOrLoc_false {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp .hlplPlus Ω op v Ω') : v.hasLoanOrLoc = Bool.false := by
  induction heval with
  | move _ _ hvalid _ _ => exact Val.hasLoanOrLoc_false_of_canMoveHLPLPlus hvalid
  | copy _ hcopy => exact hcopy.hasLoanOrLoc_false
  | const _ => rfl
  | sumLeft _ ih | sumRight _ ih => simpa [Val.hasLoanOrLoc] using ih
  | pair _ _ ih₀ ih₁ => simp [Val.hasLoanOrLoc, ih₀, ih₁]

theorem Reorg.llbc_to_hlplPlus {Ω Ω' : State}
    (hΩ : Ω.isLLBC) (hreorg : Reorg .llbc Ω Ω') :
    Ω'.isLLBC ∧ Reorg .hlplPlus Ω Ω' := by
  induction hreorg with
  | endMutBorrow _ hloan hbor hnotInBor hvalid hupd₁ hupd₂ hsize =>
    have hbor_llbc := State.lookup_isLLBC hΩ hbor
    simp [Val.isLLBC] at hbor_llbc
    have hΩ₁ := State.update_isLLBC hΩ rfl hupd₁
    have hΩ' := State.update_isLLBC hΩ₁ hbor_llbc hupd₂
    exact ⟨hΩ', .endMutBorrow (Or.inr rfl) hloan hbor hnotInBor hvalid hupd₁ hupd₂ hsize⟩
  | endSharedReservedBorrow _ hlook hv hnotInBor hloan hupd =>
    have hΩ' := State.update_isLLBC hΩ rfl hupd
    exact ⟨hΩ', .endSharedReservedBorrow (Or.inr rfl) hlook hv hnotInBor hloan hupd⟩
  | @endSharedLoan _ _ _ ℓ _ _ hlook hnoBor _ hupd =>
    have hloan_llbc := State.lookup_isLLBC hΩ hlook
    simp [Val.isLLBC] at hloan_llbc
    have hΩ' := State.update_isLLBC hΩ hloan_llbc hupd
    have hnoPtr : LangMode.hlplPlus = .hlplPlus → ¬ State.containsPtr _ ℓ :=
      fun _ => State.not_containsPtr_of_isLLBC hΩ ℓ
    exact ⟨hΩ', .endSharedLoan (Or.inr rfl) hlook hnoBor hnoPtr hupd⟩
  | activateReserved _ hloan hbor hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    have hloan_llbc := State.lookup_isLLBC hΩ hloan
    simp [Val.isLLBC] at hloan_llbc
    have hΩ₃ := State.update_isLLBC hΩ (by simpa [Val.isLLBC] using hloan_llbc) hupd₁
    have hΩ' := State.update_isLLBC hΩ₃ rfl hupd₂
    exact ⟨hΩ', .activateReserved (Or.inr rfl) hloan hbor hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize⟩
  | endPointer hm | endLoc hm | sharedLoanToLoc hm =>
    simp at hm
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨hΩ₁, hr₁⟩ := ih₁ hΩ
    obtain ⟨hΩ₂, hr₂⟩ := ih₂ hΩ₁
    exact ⟨hΩ₂, .seq hr₁ hr₂⟩
  | none Ω₀ =>
    exact ⟨hΩ, .none Ω₀⟩

/-! ## Simulating `LLBC` Rvalue Evaluation in `HLPL+` via `ValStateRel` -/

theorem ValStateRel.refl (v : Val) (Ω : State) : ValStateRel v Ω v Ω :=
  ⟨fun _ hu => hu, fun u _ _ => StateRel.refl (Ω.set (.unnamed u) v)⟩

/-- Key bridge for `E-MutBorrow`:
    updating hole `h` in `Ω` with `loc ℓ v` (plus `ptr ℓ`) in `HLPL+` refines
    updating `h` with `loan^m ℓ` (plus `borrow^m ℓ v`) in `LLBC` via `Le-MutBorrow-To-Ptr`. -/
theorem valStateRel_of_mutBorrow {Ω Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hlook : Ω.lookup h = some v)
    (hnotInShr : h.insideSharedValue = Bool.false)
    (hfresh : Ω.FreshLoan ℓ)
    (hupd_l : Ω.update h (.loc ℓ v) = some Ω_l)
    (hupd_r : Ω.update h (.loanMut ℓ τ) = some Ω_r)
    (hsize : v.sizeof = τ.sizeof) :
    ValStateRel (.ptr ℓ) Ω_l (.borrowMut ℓ v) Ω_r := by
  refine ⟨fun u hu_r => (Ω.update_eq_none_iff hlook hupd_l (.unnamed u)).mpr
      ((Ω.update_eq_none_iff hlook hupd_r (.unnamed u)).mp hu_r), fun u _ hu_r => ?_⟩
  have hu : Ω (.unnamed u) = none := (Ω.update_eq_none_iff hlook hupd_r (.unnamed u)).mp hu_r
  have hne : h.base ≠ .unnamed u := by
    intro heq
    obtain ⟨v₀, hv₀⟩ := Ω.lookup_base_isSome hlook
    rw [heq, hu] at hv₀
    contradiction
  obtain ⟨Ω_clear, hupd_clear, _⟩ := Ω.update_lookup_self hlook .bot
  have hloan_look : (Ω_r.set (.unnamed u) (.borrowMut ℓ v)).lookup h = some (.loanMut ℓ τ) := by
    rw [Ω_r.lookup_set_ne_base _ hne]
    exact Ω.lookup_of_update hupd_r
  have hbor_look : (Ω_r.set (.unnamed u) (.borrowMut ℓ v)).lookup (.id (.unnamed u)) =
      some (.borrowMut ℓ v) := by
    simp [State.lookup]
  have hclear₁ : (Ω_r.set (.unnamed u) (.borrowMut ℓ v)).update (.id (.unnamed u)) .bot =
      some (Ω_r.set (.unnamed u) .bot) := by
    simp [State.update, State.set_set_self]
  have hclear₂ : (Ω_r.set (.unnamed u) .bot).update h .bot =
      some (Ω_clear.set (.unnamed u) .bot) := by
    rw [Ω_r.update_set_ne_base .bot .bot hne, Ω.update_idem hupd_r .bot, hupd_clear]
    rfl
  have hfresh_clear : (Ω_clear.set (.unnamed u) .bot).FreshLoan ℓ := by
    have hf₁ := Ω.update_freshLoan hfresh rfl hupd_clear
    exact Ω_clear.set_freshLoan hf₁ (.unnamed u) rfl
  have hnoLoanVal : v.containsLoan ℓ = Bool.false :=
    Ω.lookup_not_containsLoan hfresh hlook
  have hupd₁ : (Ω_r.set (.unnamed u) (.borrowMut ℓ v)).update (.id (.unnamed u)) (.ptr ℓ) =
      some (Ω_r.set (.unnamed u) (.ptr ℓ)) := by
    simp [State.update, State.set_set_self]
  have hupd₂ : (Ω_r.set (.unnamed u) (.ptr ℓ)).update h (.loc ℓ v) =
      some (Ω_l.set (.unnamed u) (.ptr ℓ)) := by
    rw [Ω_r.update_set_ne_base (.ptr ℓ) (.loc ℓ v) hne, Ω.update_idem hupd_r (.loc ℓ v), hupd_l]
    rfl
  exact StateRel.mutBorrowToPtr hloan_look hbor_look hnotInShr hclear₁ hclear₂ hfresh_clear hnoLoanVal hupd₁ hupd₂ hsize

/-- Key bridge for `E-SharedBorrow` and `E-ReservedBorrow` when reusing an existing `loan^s ℓ`:
    `ptr ℓ` refines `borrow^{s,r} ℓ` via `Le-SharedReserved-To-Ptr`. -/
theorem valStateRel_of_sharedReserved_reuse {Ω : State} {ℓ : Loan} {v_bor : Val}
    (hbor : v_bor = .borrowShr ℓ ∨ v_bor = .borrowRes ℓ) :
    ValStateRel (.ptr ℓ) Ω v_bor Ω := by
  refine ⟨fun _ hu => hu, fun u _ _ => ?_⟩
  have hlook : (Ω.set (.unnamed u) v_bor).lookup (.id (.unnamed u)) = some v_bor := by
    simp [State.lookup]
  have hupd : (Ω.set (.unnamed u) v_bor).update (.id (.unnamed u)) (.ptr ℓ) =
      some (Ω.set (.unnamed u) (.ptr ℓ)) := by
    simp [State.update, State.set_set_self]
  exact StateRel.sharedReservedToPtr hlook hbor hupd

/-- Key bridge for `E-SharedBorrow` and `E-ReservedBorrow` when creating a fresh `loan^s ℓ v`:
    `(ptr ℓ, Ω[loc ℓ v])` refines `(borrow^{s,r} ℓ, Ω[loan^s ℓ v])` by composing
    `Le-SharedReserved-To-Ptr` and `Le-SharedLoan-To-Loc`. -/
theorem valStateRel_of_sharedReserved_fresh {Ω Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {v v_bor : Val}
    (hlook : Ω.lookup h = some v)
    (hfresh : Ω.FreshLoan ℓ)
    (hbor : v_bor = .borrowShr ℓ ∨ v_bor = .borrowRes ℓ)
    (hupd_l : Ω.update h (.loc ℓ v) = some Ω_l)
    (hupd_r : Ω.update h (.loanShr ℓ v) = some Ω_r) :
    ValStateRel (.ptr ℓ) Ω_l v_bor Ω_r := by
  refine ⟨fun u hu_r => (Ω.update_eq_none_iff hlook hupd_l (.unnamed u)).mpr
      ((Ω.update_eq_none_iff hlook hupd_r (.unnamed u)).mp hu_r), fun u _ hu_r => ?_⟩
  have hu : Ω (.unnamed u) = none := (Ω.update_eq_none_iff hlook hupd_r (.unnamed u)).mp hu_r
  have hne : h.base ≠ .unnamed u := by
    intro heq
    obtain ⟨v₀, hv₀⟩ := Ω.lookup_base_isSome hlook
    rw [heq, hu] at hv₀
    contradiction
  -- Step 1: `Ω_r[_u ↦ ptr ℓ] ≤ Ω_r[_u ↦ borrow^{s,r} ℓ]` via `Le-SharedReserved-To-Ptr`
  have hstep₂ : StateRel (Ω_r.set (.unnamed u) (.ptr ℓ)) (Ω_r.set (.unnamed u) v_bor) :=
    (valStateRel_of_sharedReserved_reuse hbor).2 u hu_r hu_r
  -- Step 2: `Ω_l[_u ↦ ptr ℓ] ≤ Ω_r[_u ↦ ptr ℓ]` via `Le-SharedLoan-To-Loc`
  have hloan_look : (Ω_r.set (.unnamed u) (.ptr ℓ)).lookup h = some (.loanShr ℓ v) := by
    rw [Ω_r.lookup_set_ne_base _ hne]
    exact Ω.lookup_of_update hupd_r
  have hupd_loc : (Ω_r.set (.unnamed u) (.ptr ℓ)).update h (.loc ℓ v) =
      some (Ω_l.set (.unnamed u) (.ptr ℓ)) := by
    rw [Ω_r.update_set_ne_base (.ptr ℓ) (.loc ℓ v) hne, Ω.update_idem hupd_r (.loc ℓ v), hupd_l]
    rfl
  have hnoBor_Ω : ¬ Ω.containsBorrowShrRes ℓ :=
    State.not_containsBorrowShrRes_of_freshLoan hfresh
  have hnoBor_v : v.containsBorrowShrRes ℓ = Bool.false :=
    Ω.lookup_not_containsBorrowShrRes hnoBor_Ω hlook
  have hnoBor_loc : (Val.loc ℓ v).containsBorrowShrRes ℓ = Bool.false := by
    simpa [Val.containsBorrowShrRes] using hnoBor_v
  have hnoBor_Ω_l : ¬ Ω_l.containsBorrowShrRes ℓ :=
    Ω.update_not_containsBorrowShrRes hnoBor_Ω hnoBor_loc hupd_l
  have hnoBor_final : ¬ (Ω_l.set (.unnamed u) (.ptr ℓ)).containsBorrowShrRes ℓ :=
    Ω_l.set_not_containsBorrowShrRes hnoBor_Ω_l (.unnamed u) rfl
  have hstep₁ : StateRel (Ω_l.set (.unnamed u) (.ptr ℓ)) (Ω_r.set (.unnamed u) (.ptr ℓ)) :=
    StateRel.sharedLoanToLoc hloan_look hupd_loc hnoBor_final
  exact StateRel.trans hstep₁ hstep₂

theorem EvalRval.hasLoanOrLoc_false {Ω Ω' : State} {rv : Rval} {v : Val}
    (heval : EvalRval .hlplPlus Ω rv v Ω') : v.hasLoanOrLoc = Bool.false := by
  cases heval with
  | op hop => exact hop.hasLoanOrLoc_false
  | mutBorrow hm | sharedBorrow hm | reservedBorrow hm => simp at hm
  | pointer _ _ _ _ _ _ | unOpNeg _ | unOpNot _
  | binOpAdd _ _ | binOpSub _ _ | binOpMul _ _ | binOpLe _ _ | binOpEq _ _ => rfl

/-- Any LLBC rvalue evaluation from a pure LLBC state `Ω` can be simulated in `HLPL+`
    on the compiled rvalue `compileToHLPLRval rv`, producing related `(v_l, Ω_l) ≤ (v_r, Ω_r)`. -/
theorem EvalRval.llbc_to_hlplPlus_rel {Ω Ω_r : State} {rv : Rval} {v_r : Val}
    (hΩ : Ω.isLLBC) (heval : EvalRval .llbc Ω rv v_r Ω_r) :
    v_r.isLLBC = Bool.true ∧ v_r.hasLoanOrLoc = Bool.false ∧ Ω_r.isLLBC ∧
      ∃ v_l Ω_l, EvalRval .hlplPlus Ω (compileToHLPLRval rv) v_l Ω_l ∧ ValStateRel v_l Ω_l v_r Ω_r := by
  cases heval with
  | op hop =>
    obtain ⟨hv, hΩ_r, hop'⟩ := hop.llbc_to_hlplPlus hΩ
    exact ⟨hv, hop'.hasLoanOrLoc_false, hΩ_r, v_r, Ω_r, .op hop', ValStateRel.refl v_r Ω_r⟩
  | @mutBorrow _ p h v ℓ _ _ hres hlook hvalid hfresh hupd_r hsize =>
    have hv := State.lookup_isLLBC hΩ hlook
    have hv_noLoanLoc := Val.hasLoanOrLoc_false_of_isLLBC_canTakeMutBor hv hvalid
    have hΩ_r := State.update_isLLBC hΩ rfl hupd_r
    obtain ⟨Ω_l, hupd_l, _⟩ := Ω.update_lookup_self hlook (.loc ℓ v)
    have hne_loc : ∀ ℓ₀ v'', v ≠ .loc ℓ₀ v'' := by
      intro ℓ₀ v'' heq; subst heq; simp [Val.isLLBC] at hv
    have hne_loan : ∀ ℓ₀ v'', v ≠ .loanShr ℓ₀ v'' := by
      intro ℓ₀ v'' heq; subst heq; simp [Val.canTakeMutBor] at hvalid
    have hne_loanMut : ∀ ℓ₀ τ₀, v ≠ .loanMut ℓ₀ τ₀ := by
      intro ℓ₀ τ₀ heq; subst heq; simp [Val.canTakeMutBor] at hvalid
    have hstep : PointerLocStep .hlplPlus Ω v (.loc ℓ v) ℓ :=
      Or.inr ⟨fun ℓ₀ v'' => ⟨hne_loc ℓ₀ v'', hne_loan ℓ₀ v''⟩, hne_loanMut, hfresh, rfl⟩
    have heval_l : EvalRval .hlplPlus Ω (.rawPtr p) (.ptr ℓ) Ω_l :=
      .pointer (Or.inr rfl) (Or.inr rfl) hres.llbc_to_hlplPlus hlook hstep hupd_l
    have hrel := valStateRel_of_mutBorrow hlook hres.llbc_mut_not_insideSharedValue hfresh hupd_l hupd_r hsize
    exact ⟨hv, hv_noLoanLoc, hΩ_r, .ptr ℓ, Ω_l, heval_l, hrel⟩
  | @sharedBorrow _ p h v v' ℓ _ hres hlook hvalid hloan hupd_r =>
    have hv := State.lookup_isLLBC hΩ hlook
    rcases hloan with ⟨v'', hveq, rfl⟩ | ⟨hne_loan, hfresh, rfl⟩
    · have hΩ_r : Ω_r = Ω := by
        have hself := Ω.update_self_of_lookup hlook
        rw [hself] at hupd_r
        exact Option.some.inj hupd_r.symm
      subst Ω_r
      have hstep : PointerLocStep .hlplPlus Ω v' v' ℓ :=
        Or.inl ⟨v'', Or.inr hveq, rfl⟩
      have heval_l : EvalRval .hlplPlus Ω (.rawPtr p) (.ptr ℓ) Ω :=
        .pointer (Or.inr rfl) (Or.inl rfl) hres.llbc_to_hlplPlus hlook hstep hupd_r
      have hrel := valStateRel_of_sharedReserved_reuse (Ω := Ω) (ℓ := ℓ) (Or.inl rfl)
      exact ⟨rfl, rfl, hΩ, .ptr ℓ, Ω, heval_l, hrel⟩
    · have hΩ_r := State.update_isLLBC hΩ (by simpa [Val.isLLBC] using hv) hupd_r
      obtain ⟨Ω_l, hupd_l, _⟩ := Ω.update_lookup_self hlook (.loc ℓ v)
      have hne_loc : ∀ ℓ₀ v'', v ≠ .loc ℓ₀ v'' := by
        intro ℓ₀ v'' heq; subst heq; simp [Val.isLLBC] at hv
      have hne_loanMut : ∀ ℓ₀ τ₀, v ≠ .loanMut ℓ₀ τ₀ := by
        intro ℓ₀ τ₀ heq; subst heq; simp [Val.canTakeImmBor] at hvalid
      have hstep : PointerLocStep .hlplPlus Ω v (.loc ℓ v) ℓ :=
        Or.inr ⟨fun ℓ₀ v'' => ⟨hne_loc ℓ₀ v'', hne_loan ℓ₀ v''⟩, hne_loanMut, hfresh, rfl⟩
      have heval_l : EvalRval .hlplPlus Ω (.rawPtr p) (.ptr ℓ) Ω_l :=
        .pointer (Or.inr rfl) (Or.inl rfl) hres.llbc_to_hlplPlus hlook hstep hupd_l
      have hrel := valStateRel_of_sharedReserved_fresh hlook hfresh (Or.inl rfl) hupd_l hupd_r
      exact ⟨rfl, rfl, hΩ_r, .ptr ℓ, Ω_l, heval_l, hrel⟩
  | @reservedBorrow _ p h v v' ℓ _ hres hlook hvalid hloan hupd_r =>
    have hv := State.lookup_isLLBC hΩ hlook
    rcases hloan with ⟨v'', hveq, rfl⟩ | ⟨hne_loan, hfresh, rfl⟩
    · have hΩ_r : Ω_r = Ω := by
        have hself := Ω.update_self_of_lookup hlook
        rw [hself] at hupd_r
        exact Option.some.inj hupd_r.symm
      subst Ω_r
      have hstep : PointerLocStep .hlplPlus Ω v' v' ℓ :=
        Or.inl ⟨v'', Or.inr hveq, rfl⟩
      have heval_l : EvalRval .hlplPlus Ω (.rawPtr p) (.ptr ℓ) Ω :=
        .pointer (Or.inr rfl) (Or.inr rfl) hres.llbc_to_hlplPlus hlook hstep hupd_r
      have hrel := valStateRel_of_sharedReserved_reuse (Ω := Ω) (ℓ := ℓ) (Or.inr rfl)
      exact ⟨rfl, rfl, hΩ, .ptr ℓ, Ω, heval_l, hrel⟩
    · have hΩ_r := State.update_isLLBC hΩ (by simpa [Val.isLLBC] using hv) hupd_r
      obtain ⟨Ω_l, hupd_l, _⟩ := Ω.update_lookup_self hlook (.loc ℓ v)
      have hne_loc : ∀ ℓ₀ v'', v ≠ .loc ℓ₀ v'' := by
        intro ℓ₀ v'' heq; subst heq; simp [Val.isLLBC] at hv
      have hne_loanMut : ∀ ℓ₀ τ₀, v ≠ .loanMut ℓ₀ τ₀ := by
        intro ℓ₀ τ₀ heq; subst heq; simp [Val.canTakeImmBor] at hvalid
      have hstep : PointerLocStep .hlplPlus Ω v (.loc ℓ v) ℓ :=
        Or.inr ⟨fun ℓ₀ v'' => ⟨hne_loc ℓ₀ v'', hne_loan ℓ₀ v''⟩, hne_loanMut, hfresh, rfl⟩
      have heval_l : EvalRval .hlplPlus Ω (.rawPtr p) (.ptr ℓ) Ω_l :=
        .pointer (Or.inr rfl) (Or.inr rfl) hres.llbc_to_hlplPlus hlook hstep hupd_l
      have hrel := valStateRel_of_sharedReserved_fresh hlook hfresh (Or.inr rfl) hupd_l hupd_r
      exact ⟨rfl, rfl, hΩ_r, .ptr ℓ, Ω_l, heval_l, hrel⟩
  | pointer hm =>
    simp at hm
  | unOpNeg hop =>
    obtain ⟨_, hΩ_r, hop'⟩ := hop.llbc_to_hlplPlus hΩ
    exact ⟨rfl, rfl, hΩ_r, _, Ω_r, .unOpNeg hop', ValStateRel.refl _ Ω_r⟩
  | unOpNot hop =>
    obtain ⟨_, hΩ_r, hop'⟩ := hop.llbc_to_hlplPlus hΩ
    exact ⟨rfl, rfl, hΩ_r, _, Ω_r, .unOpNot hop', ValStateRel.refl _ Ω_r⟩
  | binOpAdd hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.llbc_to_hlplPlus hΩ
    obtain ⟨_, hΩ_r, hop₁'⟩ := hop₁.llbc_to_hlplPlus hΩ₁
    exact ⟨rfl, rfl, hΩ_r, _, Ω_r, .binOpAdd hop₀' hop₁', ValStateRel.refl _ Ω_r⟩
  | binOpSub hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.llbc_to_hlplPlus hΩ
    obtain ⟨_, hΩ_r, hop₁'⟩ := hop₁.llbc_to_hlplPlus hΩ₁
    exact ⟨rfl, rfl, hΩ_r, _, Ω_r, .binOpSub hop₀' hop₁', ValStateRel.refl _ Ω_r⟩
  | binOpMul hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.llbc_to_hlplPlus hΩ
    obtain ⟨_, hΩ_r, hop₁'⟩ := hop₁.llbc_to_hlplPlus hΩ₁
    exact ⟨rfl, rfl, hΩ_r, _, Ω_r, .binOpMul hop₀' hop₁', ValStateRel.refl _ Ω_r⟩
  | binOpLe hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.llbc_to_hlplPlus hΩ
    obtain ⟨_, hΩ_r, hop₁'⟩ := hop₁.llbc_to_hlplPlus hΩ₁
    exact ⟨rfl, rfl, hΩ_r, _, Ω_r, .binOpLe hop₀' hop₁', ValStateRel.refl _ Ω_r⟩
  | binOpEq hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.llbc_to_hlplPlus hΩ
    obtain ⟨_, hΩ_r, hop₁'⟩ := hop₁.llbc_to_hlplPlus hΩ₁
    exact ⟨rfl, rfl, hΩ_r, _, Ω_r, .binOpEq hop₀' hop₁', ValStateRel.refl _ Ω_r⟩

/-! ## Assignment Write Step and Statement-Level Simulation (`LLBC → HLPL+`) -/

/-- The write phase of `E-Assign` after evaluating the rvalue `rv` to `(v, Ω₁)`:
    resolve `p` with `.mut` to hole `h`, check `canOverwriteInAssign m`, overwrite `h` with `v`,
    and save the overwritten value `v_p` in a fresh anonymous variable `_u`. -/
def AssignWrite (m : LangMode) (Ω₁ : State) (p : Place) (v : Val) (Ω₃ : State) : Prop :=
  ∃ h v_p Ω₂ u,
    ResolvePlace m Ω₁ .mut p h ∧
    Ω₁.lookup h = some v_p ∧
    v_p.canOverwriteInAssign m = Bool.true ∧
    Ω₁.update h v = some Ω₂ ∧
    Ω₂ (.unnamed u) = none ∧
    Ω₃ = Ω₂.set (.unnamed u) v_p ∧
    v_p.sizeof = p.ty.sizeof ∧
    v.sizeof = p.ty.sizeof

theorem AssignWrite.llbc_to_hlplPlus {Ω₁ Ω₃ : State} {p : Place} {v : Val}
    (hΩ₁ : Ω₁.isLLBC) (hv : v.isLLBC = Bool.true)
    (hwrite : AssignWrite .llbc Ω₁ p v Ω₃) :
    Ω₃.isLLBC ∧ AssignWrite .hlplPlus Ω₁ p v Ω₃ := by
  rcases hwrite with ⟨h, v_p, Ω₂, u, hres, hlook, hvalid, hupd, hfresh, rfl, hsize_p, hsize_v⟩
  have hv_p := State.lookup_isLLBC hΩ₁ hlook
  have hΩ₂ := State.update_isLLBC hΩ₁ hv hupd
  have hΩ₃ := State.set_isLLBC hΩ₂ (.unnamed u) hv_p
  have hvalid' : v_p.canOverwriteInAssign .hlplPlus = Bool.true := by
    simpa [Val.canOverwriteInAssign_hlplPlus_eq_llbc_of_isLLBC hv_p] using hvalid
  exact ⟨hΩ₃, h, v_p, Ω₂, u, hres.llbc_to_hlplPlus, hlook, hvalid', hupd, hfresh, rfl, hsize_p, hsize_v⟩

theorem InitVars.isLLBC {Ω Ω' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.isLLBC) (hinit : InitVars Ω xs Ω') :
    Ω'.isLLBC := by
  induction hinit with
  | nil => exact hΩ
  | @cons _ _ x _ _ _ _ ih => exact ih (State.set_isLLBC hΩ (.var x) rfl)

theorem PassArgs.llbc_to_hlplPlus {Ω Ω' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hΩ : Ω.isLLBC) (hargs : PassArgs .llbc Ω xs ops Ω') :
    Ω'.isLLBC ∧ PassArgs .hlplPlus Ω xs ops Ω' := by
  induction hargs with
  | nil Ω₀ => exact ⟨hΩ, .nil Ω₀⟩
  | @cons _ _ _ x _ _ _ _ _ hop hfresh _ hsize ih =>
    obtain ⟨hv, hΩ₁, hop'⟩ := hop.llbc_to_hlplPlus hΩ
    obtain ⟨hΩ₂, hrest'⟩ := ih (State.set_isLLBC hΩ₁ (.var x) hv)
    exact ⟨hΩ₂, .cons hop' hfresh hrest' hsize⟩

theorem DropVars.llbc_to_hlplPlus {Ω Ω' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.isLLBC) (hdrop : DropVars .llbc Ω xs Ω') :
    Ω'.isLLBC ∧ DropVars .hlplPlus Ω xs Ω' := by
  induction hdrop with
  | nil Ω₀ => exact ⟨hΩ, .nil Ω₀⟩
  | @cons _ Ω₁ _ x _ _ _ v_p u hres hlook hoverwrite hupd hfresh _ hsize ih =>
    have hv_p := State.lookup_isLLBC hΩ hlook
    have hΩ₁ := State.update_isLLBC hΩ rfl hupd
    have hΩ₁' := State.erase_isLLBC (State.set_isLLBC hΩ₁ (.unnamed u) hv_p) (.var x)
    have hoverwrite' : v_p.canOverwriteInAssign .hlplPlus = Bool.true := by
      simpa [Val.canOverwriteInAssign_hlplPlus_eq_llbc_of_isLLBC hv_p] using hoverwrite
    obtain ⟨hΩ₂, hrest'⟩ := ih hΩ₁'
    exact ⟨hΩ₂, .cons hres.llbc_to_hlplPlus hlook hoverwrite' hupd hfresh hrest' hsize⟩

theorem PopReturn.llbc_to_hlplPlus {Ω Ω' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hΩ : Ω.isLLBC) (hpop : PopReturn .llbc Ω retVar retTy dest Ω') :
    Ω'.isLLBC ∧ PopReturn .hlplPlus Ω retVar retTy dest Ω' := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    obtain ⟨hv, hΩ₁, hmove'⟩ := hmove.llbc_to_hlplPlus hΩ
    have hΩ₁' := State.erase_isLLBC hΩ₁ (.var retVar)
    have hv_p := State.lookup_isLLBC hΩ₁' hlook
    have hΩ₂ := State.update_isLLBC hΩ₁' hv hupd
    exact ⟨State.set_isLLBC hΩ₂ _ hv_p, .mk hmove' hres.llbc_to_hlplPlus hlook
      (by simpa [Val.canOverwriteInAssign_hlplPlus_eq_llbc_of_isLLBC hv_p] using hoverwrite) hupd hfresh hsize_p hsize_v⟩

/-- Lifting `StateRel` (`≤`) to `StepResult`:
    either both diverge (`.div`), or both terminate with the same outcome `r` and `Ω_l ≤ Ω_r`. -/
inductive StepResultRel : StepResult → StepResult → Prop where
  | div : StepResultRel .div .div
  | done {r : Outcome} {Ω_l Ω_r : State} :
      StateRel Ω_l Ω_r → StepResultRel (.done r Ω_l) (.done r Ω_r)

theorem StepResultRel.refl (res : StepResult) : StepResultRel res res := by
  cases res with
  | div => exact .div
  | done _ Ω => exact .done (StateRel.refl Ω)

theorem StepResultRel.trans {res₀ res₁ res₂ : StepResult}
    (h₁ : StepResultRel res₀ res₁) (h₂ : StepResultRel res₁ res₂) :
    StepResultRel res₀ res₂ := by
  cases h₁ with
  | div => cases h₂; exact .div
  | done hr₁ =>
    cases h₂ with
    | done hr₂ => exact .done (StateRel.trans hr₁ hr₂)

/-- Statement-level `Eval-LLBC-Preserve-Rel` (Theorem 3.3 of arXiv:2404.02680),
    parameterized by Stage 2's `AssignWrite`, `DropVars`, `PopReturn`, and `StepEvalStmt`
    preservation under `StateRel`. -/
theorem StepEvalStmt.llbc_to_hlplPlus_rel_of_stage2
    (hAssignRel : ∀ {v_l Ω₁_l v_r Ω₁_r p Ω₃_r},
      v_r.hasLoanOrLoc = Bool.false →
      ValStateRel v_l Ω₁_l v_r Ω₁_r →
      AssignWrite .hlplPlus Ω₁_r p v_r Ω₃_r →
      ∃ Ω₃_l, AssignWrite .hlplPlus Ω₁_l p v_l Ω₃_l ∧ StateRel Ω₃_l Ω₃_r)
    (hDropRel : ∀ {Ω_l Ω_r xs Ω'_r},
      StateRel Ω_l Ω_r →
      DropVars .hlplPlus Ω_r xs Ω'_r →
      ∃ Ω'_l, DropVars .hlplPlus Ω_l xs Ω'_l ∧ StateRel Ω'_l Ω'_r)
    (hPopRel : ∀ {Ω_l Ω_r retVar retTy dest Ω'_r},
      StateRel Ω_l Ω_r →
      PopReturn .hlplPlus Ω_r retVar retTy dest Ω'_r →
      ∃ Ω'_l, PopReturn .hlplPlus Ω_l retVar retTy dest Ω'_l ∧ StateRel Ω'_l Ω'_r)
    (hStmtRel : ∀ {prog n Ω_l Ω_r s res_r},
      StateRel Ω_l Ω_r →
      StepEvalStmt .hlplPlus prog n Ω_r s res_r →
      ∃ res_l, StepEvalStmt .hlplPlus prog n Ω_l s res_l ∧ StepResultRel res_l res_r)
    {prog : Prog} {n : Nat} {Ω : State} {s : Stmt} {res_r : StepResult}
    (hΩ : Ω.isLLBC) (heval : StepEvalStmt .llbc prog n Ω s res_r) :
    (∀ r Ω'_r, res_r = .done r Ω'_r → Ω'_r.isLLBC) ∧
      ∃ res_l, StepEvalStmt .hlplPlus (compileToHLPLProg prog) n Ω (compileToHLPLStmt s) res_l ∧ StepResultRel res_l res_r := by
  induction heval with
  | zero Ω₀ s₀ =>
    exact ⟨(by intro _ _ h; cases h), .div, .zero Ω₀ (compileToHLPLStmt s₀), .div⟩
  | reorg hreorg _ ih =>
    obtain ⟨hΩ₁, hreorg'⟩ := hreorg.llbc_to_hlplPlus hΩ
    obtain ⟨hdone, res_l, hstep_l, hrel⟩ := ih hΩ₁
    exact ⟨hdone, res_l, .reorg hreorg' hstep_l, hrel⟩
  | skip m Ω₀ =>
    exact ⟨(by intro _ _ h; cases h; exact hΩ), .done .unit Ω₀, .skip m Ω₀, .done (StateRel.refl Ω₀)⟩
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨hdone₀, res₀_l, hs₀_l, hrel₀⟩ := ih₀ hΩ
    cases hrel₀ with
    | done hrel₁ =>
      have hΩ₁ := hdone₀ .unit _ rfl
      obtain ⟨hdone₁, res₁_mid, hs₁_mid, hrel₁_mid⟩ := ih₁ hΩ₁
      obtain ⟨res₁_l, hs₁_l, hrel₁_l⟩ := hStmtRel hrel₁ hs₁_mid
      exact ⟨hdone₁, res₁_l, .seqUnit hs₀_l hs₁_l, hrel₁_l.trans hrel₁_mid⟩
  | seqPropagate hr _ ih₀ =>
    obtain ⟨hdone₀, res₀_l, hs₀_l, hrel₀⟩ := ih₀ hΩ
    cases hrel₀ with
    | done hrel₁ =>
      exact ⟨hdone₀, _, .seqPropagate hr hs₀_l, .done hrel₁⟩
  | seqDiv _ ih₀ =>
    obtain ⟨_, res₀_l, hs₀_l, hrel₀⟩ := ih₀ hΩ
    cases hrel₀ with
    | div =>
      exact ⟨(by intro _ _ h; cases h), .div, .seqDiv hs₀_l, .div⟩
  | ifTrue hcond _ ih =>
    obtain ⟨_, hΩ', hcond'⟩ := hcond.llbc_to_hlplPlus hΩ
    obtain ⟨hdone, res_l, hs_l, hrel⟩ := ih hΩ'
    exact ⟨hdone, res_l, .ifTrue hcond' hs_l, hrel⟩
  | ifFalse hcond _ ih =>
    obtain ⟨_, hΩ', hcond'⟩ := hcond.llbc_to_hlplPlus hΩ
    obtain ⟨hdone, res_l, hs_l, hrel⟩ := ih hΩ'
    exact ⟨hdone, res_l, .ifFalse hcond' hs_l, hrel⟩
  | matchSum hread hbranch _ ih =>
    obtain ⟨hdone, res_l, hs_l, hrel⟩ := ih hΩ
    rcases hbranch with ⟨v', τ₁, hv', rfl⟩ | ⟨v', τ₀, hv', rfl⟩
    · exact ⟨hdone, res_l, .matchSum hread.llbc_to_hlplPlus (Or.inl ⟨v', τ₁, hv', rfl⟩) hs_l, hrel⟩
    · exact ⟨hdone, res_l, .matchSum hread.llbc_to_hlplPlus (Or.inr ⟨v', τ₀, hv', rfl⟩) hs_l, hrel⟩
  | output hread hcopy =>
    exact ⟨by intro _ _ h; cases h; exact hΩ, .done .unit _, .output hread.llbc_to_hlplPlus hcopy, .done (StateRel.refl _)⟩
  | assign hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    obtain ⟨hv_r, hv_r_noLoanLoc, hΩ', v_l, Ω'_l, hrv_l, hrel₁⟩ := hrv.llbc_to_hlplPlus_rel hΩ
    have hwrite_llbc : AssignWrite .llbc _ _ _ _ :=
      ⟨_, _, _, _, hres, hlook, hoverwrite, hupd, hfresh, rfl, hsize_p, hsize_v⟩
    obtain ⟨hΩ''', hwrite_hlplPlus⟩ := hwrite_llbc.llbc_to_hlplPlus hΩ' hv_r
    obtain ⟨Ω'''_l, ⟨h_l, v_p_l, Ω''_l, u_l, hres_l, hlook_l, hvalid_l, hupd_l, hfresh_l, rfl, hsize_p_l, hsize_v_l⟩, hrel₃⟩ :=
      hAssignRel hv_r_noLoanLoc hrel₁ hwrite_hlplPlus
    refine ⟨by intro _ _ h; cases h; exact hΩ''', _, .assign hrv_l hres_l hlook_l hvalid_l hupd_l hfresh_l hsize_p_l hsize_v_l, .done hrel₃⟩
  | ret m Ω₀ =>
    exact ⟨by intro _ _ h; cases h; exact hΩ, .done .ret Ω₀, .ret m Ω₀, .done (StateRel.refl Ω₀)⟩
  | panic m Ω₀ =>
    exact ⟨by intro _ _ h; cases h; exact hΩ, .done .panic Ω₀, .panic m Ω₀, .done (StateRel.refl Ω₀)⟩
  | brk m Ω₀ i =>
    exact ⟨by intro _ _ h; cases h; exact hΩ, .done (.brk i) Ω₀, .brk m Ω₀ i, .done (StateRel.refl Ω₀)⟩
  | cont m Ω₀ i =>
    exact ⟨by intro _ _ h; cases h; exact hΩ, .done (.cont i) Ω₀, .cont m Ω₀ i, .done (StateRel.refl Ω₀)⟩
  | loopBreakInner _ ih =>
    obtain ⟨hdone, res_l, hs_l, hrel⟩ := ih hΩ
    cases hrel with
    | done hrel' =>
      exact ⟨by intro _ _ h; cases h; exact hdone (.brk 0) _ rfl, _, .loopBreakInner hs_l, .done hrel'⟩
  | loopBreakOuter _ ih =>
    obtain ⟨hdone, res_l, hs_l, hrel⟩ := ih hΩ
    cases hrel with
    | done hrel' =>
      exact ⟨by intro _ _ h; cases h; exact hdone (.brk _) _ rfl, _, .loopBreakOuter hs_l, .done hrel'⟩
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨hdone₁, res₁_l, hs₁_l, hrel₁⟩ := ih₁ hΩ
    cases hrel₁ with
    | done hrel₁' =>
      have hΩ' := hdone₁ (.cont 0) _ rfl
      obtain ⟨hdone₂, res₂_mid, hs₂_mid, hrel₂_mid⟩ := ih₂ hΩ'
      obtain ⟨res₂_l, hs₂_l, hrel₂_l⟩ := hStmtRel hrel₁' hs₂_mid
      exact ⟨hdone₂, res₂_l, .loopContinueInner hs₁_l hs₂_l, hrel₂_l.trans hrel₂_mid⟩
  | loopContinueOuter _ ih =>
    obtain ⟨hdone, res_l, hs_l, hrel⟩ := ih hΩ
    cases hrel with
    | done hrel' =>
      exact ⟨by intro _ _ h; cases h; exact hdone (.cont _) _ rfl, _, .loopContinueOuter hs_l, .done hrel'⟩
  | loopPanic _ ih =>
    obtain ⟨hdone, res_l, hs_l, hrel⟩ := ih hΩ
    cases hrel with
    | done hrel' =>
      exact ⟨by intro _ _ h; cases h; exact hdone .panic _ rfl, _, .loopPanic hs_l, .done hrel'⟩
  | loopReturn _ ih =>
    obtain ⟨hdone, res_l, hs_l, hrel⟩ := ih hΩ
    cases hrel with
    | done hrel' =>
      exact ⟨by intro _ _ h; cases h; exact hdone .ret _ rfl, _, .loopReturn hs_l, .done hrel'⟩
  | loopDiv _ ih =>
    obtain ⟨_, res_l, hs_l, hrel⟩ := ih hΩ
    cases hrel with
    | div =>
      exact ⟨(by intro _ _ h; cases h), .div, .loopDiv hs_l, .div⟩
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    have hfd' := (compileToHLPLProg_findFun? prog _).trans (congrArg (Option.map compileToHLPLFunDecl) hfd)
    obtain ⟨hΩ₁, hargs'⟩ := hargs.llbc_to_hlplPlus hΩ
    have hΩ₂ := hinit.isLLBC hΩ₁
    obtain ⟨hdone, res₃_l, hbody_l, hrel₃⟩ := ih hΩ₂
    cases hrel₃ with
    | done hrel₃' =>
      have hΩ₃ := hdone .ret _ rfl
      obtain ⟨hΩ₄, hdrop'⟩ := hdrop.llbc_to_hlplPlus hΩ₃
      obtain ⟨hΩ₅, hpop'⟩ := hpop.llbc_to_hlplPlus hΩ₄
      obtain ⟨Ω₄_l, hdrop_l, hrel₄⟩ := hDropRel hrel₃' hdrop'
      obtain ⟨Ω₅_l, hpop_l, hrel₅⟩ := hPopRel hrel₄ hpop'
      exact ⟨by intro _ _ h; cases h; exact hΩ₅,
        _, .callRet hfd'
          (by rw [← compileToHLPLFunDecl_shiftVars]; exact hargs')
          (by rw [← compileToHLPLFunDecl_shiftVars]; exact hinit)
          (by rw [← compileToHLPLFunDecl_shiftVars]; exact hbody_l)
          (by rw [← compileToHLPLFunDecl_shiftVars]; exact hdrop_l)
          (by rw [← compileToHLPLFunDecl_shiftVars]; exact hpop_l),
        .done hrel₅⟩
  | callPanic hfd hargs hinit _ ih =>
    have hfd' := (compileToHLPLProg_findFun? prog _).trans (congrArg (Option.map compileToHLPLFunDecl) hfd)
    obtain ⟨hΩ₁, hargs'⟩ := hargs.llbc_to_hlplPlus hΩ
    have hΩ₂ := hinit.isLLBC hΩ₁
    obtain ⟨hdone, res₃_l, hbody_l, hrel₃⟩ := ih hΩ₂
    cases hrel₃ with
    | done hrel₃' =>
      exact ⟨by intro _ _ h; cases h; exact hdone .panic _ rfl,
        _, .callPanic hfd'
          (by rw [← compileToHLPLFunDecl_shiftVars]; exact hargs')
          (by rw [← compileToHLPLFunDecl_shiftVars]; exact hinit)
          (by rw [← compileToHLPLFunDecl_shiftVars]; exact hbody_l),
        .done hrel₃'⟩
  | callDiv hfd hargs hinit _ ih =>
    have hfd' := (compileToHLPLProg_findFun? prog _).trans (congrArg (Option.map compileToHLPLFunDecl) hfd)
    obtain ⟨hΩ₁, hargs'⟩ := hargs.llbc_to_hlplPlus hΩ
    have hΩ₂ := hinit.isLLBC hΩ₁
    obtain ⟨_, res₃_l, hbody_l, hrel₃⟩ := ih hΩ₂
    cases hrel₃ with
    | div =>
      exact ⟨(by intro _ _ h; cases h), .div,
        .callDiv hfd'
          (by rw [← compileToHLPLFunDecl_shiftVars]; exact hargs')
          (by rw [← compileToHLPLFunDecl_shiftVars]; exact hinit)
          (by rw [← compileToHLPLFunDecl_shiftVars]; exact hbody_l),
        .div⟩

/-- Unified step-indexed forward simulation from `LLBC` to `HLPL` (`stepEvalStmt_llbc_to_hlpl_of_stage2`),
    covering both terminating (`.done`) and diverging (`.div`) executions of `compileToHLPLStmt s`. -/
theorem stepEvalStmt_llbc_to_hlpl_of_stage2
    (hAssignRel : ∀ {v_l Ω₁_l v_r Ω₁_r p Ω₃_r},
      v_r.hasLoanOrLoc = Bool.false →
      ValStateRel v_l Ω₁_l v_r Ω₁_r →
      AssignWrite .hlplPlus Ω₁_r p v_r Ω₃_r →
      ∃ Ω₃_l, AssignWrite .hlplPlus Ω₁_l p v_l Ω₃_l ∧ StateRel Ω₃_l Ω₃_r)
    (hDropRel : ∀ {Ω_l Ω_r xs Ω'_r},
      StateRel Ω_l Ω_r →
      DropVars .hlplPlus Ω_r xs Ω'_r →
      ∃ Ω'_l, DropVars .hlplPlus Ω_l xs Ω'_l ∧ StateRel Ω'_l Ω'_r)
    (hPopRel : ∀ {Ω_l Ω_r retVar retTy dest Ω'_r},
      StateRel Ω_l Ω_r →
      PopReturn .hlplPlus Ω_r retVar retTy dest Ω'_r →
      ∃ Ω'_l, PopReturn .hlplPlus Ω_l retVar retTy dest Ω'_l ∧ StateRel Ω'_l Ω'_r)
    (hStmtRel : ∀ {prog n Ω_l Ω_r s res_r},
      StateRel Ω_l Ω_r →
      StepEvalStmt .hlplPlus prog n Ω_r s res_r →
      ∃ res_l, StepEvalStmt .hlplPlus prog n Ω_l s res_l ∧ StepResultRel res_l res_r)
    {prog : Prog} {n : Nat} {Ω_l Ω_r : State} {s : Stmt} {res_r : StepResult}
    (hHLPL : Ω_l.isHLPL) (hLLBC : Ω_r.isLLBC)
    (hrel : StateRel Ω_l Ω_r)
    (heval : StepEvalStmt .llbc prog n Ω_r s res_r) :
    (∀ r Ω'_r, res_r = .done r Ω'_r → Ω'_r.isLLBC) ∧
      ∃ res_l,
        (∀ r Ω'_l, res_l = .done r Ω'_l → Ω'_l.isHLPL) ∧
        StepEvalStmt .hlpl (compileToHLPLProg prog) n Ω_l (compileToHLPLStmt s) res_l ∧
        StepResultRel res_l res_r := by
  obtain ⟨hdone_r, res_mid, heval_mid, hrel_mid⟩ :=
    StepEvalStmt.llbc_to_hlplPlus_rel_of_stage2 hAssignRel hDropRel hPopRel hStmtRel hLLBC heval
  obtain ⟨res_l, heval_l_plus, hrel_l_mid⟩ := hStmtRel hrel heval_mid
  have hrel_final := hrel_l_mid.trans hrel_mid
  obtain ⟨heval_hlpl, hdone_l⟩ := heval_l_plus.hlplPlus_stable hHLPL
  exact ⟨hdone_r, res_l, hdone_l, heval_hlpl, hrel_final⟩

/-- End-to-end Forward Simulation from `LLBC` to `HLPL` (`Eval-Preserves-HLPL-LLBC-Rel`),
    composing Stage 1 (`LLBC → HLPL+`), Stage 2 (`HLPL+` preserves `StateRel`),
    and Stage 3 (`HLPL+ → HLPL` stability). -/
theorem forward_simulation_llbc_to_hlpl_of_stage2
    (hAssignRel : ∀ {v_l Ω₁_l v_r Ω₁_r p Ω₃_r},
      v_r.hasLoanOrLoc = Bool.false →
      ValStateRel v_l Ω₁_l v_r Ω₁_r →
      AssignWrite .hlplPlus Ω₁_r p v_r Ω₃_r →
      ∃ Ω₃_l, AssignWrite .hlplPlus Ω₁_l p v_l Ω₃_l ∧ StateRel Ω₃_l Ω₃_r)
    (hDropRel : ∀ {Ω_l Ω_r xs Ω'_r},
      StateRel Ω_l Ω_r →
      DropVars .hlplPlus Ω_r xs Ω'_r →
      ∃ Ω'_l, DropVars .hlplPlus Ω_l xs Ω'_l ∧ StateRel Ω'_l Ω'_r)
    (hPopRel : ∀ {Ω_l Ω_r retVar retTy dest Ω'_r},
      StateRel Ω_l Ω_r →
      PopReturn .hlplPlus Ω_r retVar retTy dest Ω'_r →
      ∃ Ω'_l, PopReturn .hlplPlus Ω_l retVar retTy dest Ω'_l ∧ StateRel Ω'_l Ω'_r)
    (hStmtRel : ∀ {prog n Ω_l Ω_r s res_r},
      StateRel Ω_l Ω_r →
      StepEvalStmt .hlplPlus prog n Ω_r s res_r →
      ∃ res_l, StepEvalStmt .hlplPlus prog n Ω_l s res_l ∧ StepResultRel res_l res_r)
    {prog : Prog} {n : Nat} {Ω_l Ω_r Ω'_r : State} {s : Stmt} {r : Outcome}
    (hHLPL : Ω_l.isHLPL) (hLLBC : Ω_r.isLLBC)
    (hrel : StateRel Ω_l Ω_r)
    (heval : StepEvalStmt .llbc prog n Ω_r s (.done r Ω'_r)) :
    ∃ Ω'_l, Ω'_l.isHLPL ∧ Ω'_r.isLLBC ∧
      StepEvalStmt .hlpl (compileToHLPLProg prog) n Ω_l (compileToHLPLStmt s) (.done r Ω'_l) ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨hdone_r, res_l, hdone_l, heval_hlpl, hrel_final⟩ :=
    stepEvalStmt_llbc_to_hlpl_of_stage2 hAssignRel hDropRel hPopRel hStmtRel hHLPL hLLBC hrel heval
  cases hrel_final with
  | @done _ Ω'_l _ hrel_l =>
    exact ⟨Ω'_l, hdone_l r Ω'_l rfl, hdone_r r Ω'_r rfl, heval_hlpl, hrel_l⟩

/-- Divergence preservation from `LLBC` to `HLPL`:
    if `Ω_l ≤ Ω_r` (with `Ω_l` pure `HLPL` and `Ω_r` pure `LLBC`) and `s` diverges from `Ω_r` in `HLPL`,
    then `compileToHLPLStmt s` also diverges from `Ω_l` in `HLPL`. -/
theorem diverges_llbc_to_hlpl_of_stage2
    (hAssignRel : ∀ {v_l Ω₁_l v_r Ω₁_r p Ω₃_r},
      v_r.hasLoanOrLoc = Bool.false →
      ValStateRel v_l Ω₁_l v_r Ω₁_r →
      AssignWrite .hlplPlus Ω₁_r p v_r Ω₃_r →
      ∃ Ω₃_l, AssignWrite .hlplPlus Ω₁_l p v_l Ω₃_l ∧ StateRel Ω₃_l Ω₃_r)
    (hDropRel : ∀ {Ω_l Ω_r xs Ω'_r},
      StateRel Ω_l Ω_r →
      DropVars .hlplPlus Ω_r xs Ω'_r →
      ∃ Ω'_l, DropVars .hlplPlus Ω_l xs Ω'_l ∧ StateRel Ω'_l Ω'_r)
    (hPopRel : ∀ {Ω_l Ω_r retVar retTy dest Ω'_r},
      StateRel Ω_l Ω_r →
      PopReturn .hlplPlus Ω_r retVar retTy dest Ω'_r →
      ∃ Ω'_l, PopReturn .hlplPlus Ω_l retVar retTy dest Ω'_l ∧ StateRel Ω'_l Ω'_r)
    (hStmtRel : ∀ {prog n Ω_l Ω_r s res_r},
      StateRel Ω_l Ω_r →
      StepEvalStmt .hlplPlus prog n Ω_r s res_r →
      ∃ res_l, StepEvalStmt .hlplPlus prog n Ω_l s res_l ∧ StepResultRel res_l res_r)
    {prog : Prog} {Ω_l Ω_r : State} {s : Stmt}
    (hHLPL : Ω_l.isHLPL) (hLLBC : Ω_r.isLLBC)
    (hrel : StateRel Ω_l Ω_r)
    (hdiv : Diverges .llbc prog Ω_r s) :
    Diverges .hlpl (compileToHLPLProg prog) Ω_l (compileToHLPLStmt s) := by
  intro n
  obtain ⟨_, res_l, _, heval_hlpl, hrel_final⟩ :=
    stepEvalStmt_llbc_to_hlpl_of_stage2 hAssignRel hDropRel hPopRel hStmtRel hHLPL hLLBC hrel (hdiv n)
  cases hrel_final with
  | div => exact heval_hlpl

end LeanDev.LLBC
