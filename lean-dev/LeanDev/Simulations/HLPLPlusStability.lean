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
  induction v <;> simp_all [isHLPL, canMoveHLPLPlus, canMoveHLPL]

theorem hasOuterLoan_false_of_isHLPL {v : Val} (h : v.isHLPL = Bool.true) :
    v.hasOuterLoan = Bool.false := by
  induction v <;> simp_all [isHLPL, hasOuterLoan]

theorem hasOuterLoc_eq_containsLoc_of_isHLPL {v : Val} (h : v.isHLPL = Bool.true) :
    v.hasOuterLoc = v.containsLoc := by
  induction v <;> simp_all [isHLPL, hasOuterLoc, containsLoc]

theorem canOverwriteInAssign_hlplPlus_eq_hlpl_of_isHLPL {v : Val} (h : v.isHLPL = Bool.true) :
    v.canOverwriteInAssign .hlplPlus = v.canOverwriteInAssign .hlpl := by
  simp [canOverwriteInAssign, hasOuterLoan_false_of_isHLPL h, hasOuterLoc_eq_containsLoc_of_isHLPL h]

theorem not_containsBorrowShrRes_of_isHLPL {v : Val} {ℓ : Loan}
    (hv : v.isHLPL = Bool.true) : v.containsBorrowShrRes ℓ = Bool.false := by
  induction v <;> simp_all [Val.isHLPL, Val.containsBorrowShrRes]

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
    cases δ <;> simp only [lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals cases hlook; have hp := ih ‹_›; simp_all [Val.isHLPL]

/-- Updating a hole in a pure HLPL state with a pure HLPL value yields a pure HLPL state. -/
theorem update_isHLPL {Ω Ω' : State} (hΩ : Ω.isHLPL) {h : Hole} {w : Val}
    (hw : w.isHLPL = Bool.true) (hupd : Ω.update h w = some Ω') : Ω'.isHLPL := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd; subst hupd; exact Ω.set_isHLPL hΩ i hw
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd <;> split at hupd <;> try contradiction
    all_goals
      rename_i hmatch
      have hp := Ω.lookup_isHLPL hΩ hmatch
      simp only [Val.isHLPL, Bool.and_eq_true] at hp
      first | contradiction | exact ih (by simp [Val.isHLPL, hw, hp]) hupd

theorem not_containsBorrowShrRes_of_isHLPL {Ω : State} {ℓ : Loan}
    (hΩ : Ω.isHLPL) : ¬ Ω.containsBorrowShrRes ℓ := by
  rintro ⟨id, v, hlook, hcon⟩
  rw [Val.not_containsBorrowShrRes_of_isHLPL (hΩ id v hlook)] at hcon
  contradiction

end State

theorem CopyVal.isHLPL {v v' : Val} (hv : v.isHLPL = Bool.true) (hcopy : CopyVal v v') :
    v'.isHLPL = Bool.true := by
  induction hcopy <;> simp_all [Val.isHLPL]

/-! ## Equivalence of Place Resolution between `HLPL` and `HLPL+` on Pure HLPL States -/

theorem ResolvePlace.to_hlplPlus {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace .hlpl Ω k p h) : ResolvePlace .hlplPlus Ω k p h := by
  refine @ResolvePlace.rec .hlpl Ω
    (fun k p h _ => ResolvePlace .hlplPlus Ω k p h)
    (fun k p h _ => ResolvePlaceIn .hlplPlus Ω k p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro _ _ _ hdom; exact .base hdom
  · intro _ _ _ _ _ _ hlook ih; exact .projPairFst ih hlook
  · intro _ _ _ _ _ _ hlook hfst ih; exact .projPairSnd ih hlook hfst
  · intro _ _ _ _ _ _ hlook ih; exact .projSumLeft ih hlook
  · intro _ _ _ _ _ _ hlook ih; exact .projSumRight ih hlook
  · intro _ _ _ _ _ hm; simp at hm
  · intro _ _ _ _ _ hm; simp at hm
  · intro _ _ _ _ _ _ _ hk _ hlook hloc ih; exact .derefPtrLocVal (Or.inr rfl) hk ih hlook hloc
  · intro _ _ _ _ _ _ _ hk _ hlook hloc ih; exact .derefPtrLoc (Or.inr rfl) hk ih hlook hloc
  · intro _ _ _ _ _ hm; simp at hm
  · intro _ _ _ _ ih; exact .sub ih
  · intro _ _ _ _ hm; simp at hm
  · intro _ _ _ _ _ _ hlook ih; exact .loc (Or.inr rfl) ih hlook

theorem ResolvePlace.of_hlplPlus_isHLPL {Ω : State} (hΩ : Ω.isHLPL) {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace .hlplPlus Ω k p h) : ResolvePlace .hlpl Ω k p h := by
  refine @ResolvePlace.rec .hlplPlus Ω
    (fun k p h _ => ResolvePlace .hlpl Ω k p h)
    (fun k p h _ => ResolvePlaceIn .hlpl Ω k p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro _ _ _ hdom; exact .base hdom
  · intro _ _ _ _ _ _ hlook ih; exact .projPairFst ih hlook
  · intro _ _ _ _ _ _ hlook hfst ih; exact .projPairSnd ih hlook hfst
  · intro _ _ _ _ _ _ hlook ih; exact .projSumLeft ih hlook
  · intro _ _ _ _ _ _ hlook ih; exact .projSumRight ih hlook
  · intro _ _ _ _ _ _ _ _ hlook _; have hv := Ω.lookup_isHLPL hΩ hlook; simp [Val.isHLPL] at hv
  · intro _ _ _ _ _ _ _ hlook _ _; have hv := Ω.lookup_isHLPL hΩ hlook; simp [Val.isHLPL] at hv
  · intro _ _ _ _ _ _ _ hk _ hlook hloc ih; exact .derefPtrLocVal (Or.inl rfl) hk ih hlook hloc
  · intro _ _ _ _ _ _ _ hk _ hlook hloc ih; exact .derefPtrLoc (Or.inl rfl) hk ih hlook hloc
  · intro _ _ _ _ _ _ _ _ hloan _; have hv := Ω.lookup_isHLPL hΩ hloan; simp [Val.isHLPL] at hv
  · intro _ _ _ _ ih; exact .sub ih
  · intro _ _ _ _ _ _ hlook _; have hv := Ω.lookup_isHLPL hΩ hlook; simp [Val.isHLPL] at hv
  · intro _ _ _ _ _ _ hlook ih; exact .loc (Or.inl rfl) ih hlook

theorem resolvePlace_hlplPlus_iff_hlpl {Ω : State} (hΩ : Ω.isHLPL) {k : Cap} {p : Place} {h : Hole} :
    ResolvePlace .hlplPlus Ω k p h ↔ ResolvePlace .hlpl Ω k p h :=
  ⟨ResolvePlace.of_hlplPlus_isHLPL hΩ, ResolvePlace.to_hlplPlus⟩

theorem readPlace_hlplPlus_iff_hlpl {Ω : State} (hΩ : Ω.isHLPL) {k : Cap} {p : Place} {v : Val} :
    ReadPlace .hlplPlus Ω k p v ↔ ReadPlace .hlpl Ω k p v :=
  ⟨fun ⟨hres, hlook, hsize⟩ => ⟨hres.of_hlplPlus_isHLPL hΩ, hlook, hsize⟩,
   fun ⟨hres, hlook, hsize⟩ => ⟨hres.to_hlplPlus, hlook, hsize⟩⟩

/-! ## Stability of `HLPL` inside `HLPL+` (Section 3.3 & Appendix A of arXiv:2404.02680) -/

theorem pointerLocStep_hlplPlus_iff_hlpl {Ω : State} {v v' : Val} {ℓ : Loan}
    (hv : v.isHLPL = Bool.true) :
    PointerLocStep .hlplPlus Ω v v' ℓ ↔ PointerLocStep .hlpl Ω v v' ℓ := by
  have hnoLoan : ∀ ℓ₀ v'', v ≠ .loanShr ℓ₀ v'' := by rintro ℓ₀ v'' rfl; simp [Val.isHLPL] at hv
  have hnoLoanMut : ∀ ℓ₀ τ₀, v ≠ .loanMut ℓ₀ τ₀ := by rintro ℓ₀ τ₀ rfl; simp [Val.isHLPL] at hv
  simp only [PointerLocStep]
  exact ⟨by rintro (⟨v'', (hloc | hloan), hv'⟩ | ⟨hne, _, hfresh, hv'⟩)
            · exact Or.inl ⟨v'', hloc, hv'⟩
            · exact False.elim (hnoLoan ℓ v'' hloan)
            · exact Or.inr ⟨fun ℓ₀ v'' => (hne ℓ₀ v'').1, hfresh, hv'⟩,
         by rintro (⟨v'', hloc, hv'⟩ | ⟨hne, hfresh, hv'⟩)
            · exact Or.inl ⟨v'', Or.inl hloc, hv'⟩
            · exact Or.inr ⟨fun ℓ₀ v'' => ⟨hne ℓ₀ v'', hnoLoan ℓ₀ v''⟩, hnoLoanMut, hfresh, hv'⟩⟩

private theorem ResolvePlace.transfer_hlpl {m₁ m₂ : LangMode}
    (hm₁ : m₁ = .hlpl ∨ m₁ = .hlplPlus) (hm₂ : m₂ = .hlpl ∨ m₂ = .hlplPlus)
    {Ω : State} (hΩ : Ω.isHLPL) {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace m₁ Ω k p h) : ResolvePlace m₂ Ω k p h := by
  rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
  · exact hres
  · exact hres.to_hlplPlus
  · exact hres.of_hlplPlus_isHLPL hΩ
  · exact hres

private theorem EvalOp.transfer_hlpl {m₁ m₂ : LangMode}
    (hm₁ : m₁ = .hlpl ∨ m₁ = .hlplPlus) (hm₂ : m₂ = .hlpl ∨ m₂ = .hlplPlus)
    {Ω Ω' : State} {op : Operand} {v : Val}
    (hΩ : Ω.isHLPL) (heval : EvalOp m₁ Ω op v Ω') :
    v.isHLPL = Bool.true ∧ Ω'.isHLPL ∧ EvalOp m₂ Ω op v Ω' := by
  induction heval with
  | @move _ _ _ _ v₀ hres hlook hvalid hupd hsize =>
    have hv := State.lookup_isHLPL hΩ hlook
    have hvalid' : v₀.canMove m₂ = Bool.true := by
      rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl <;>
        simpa [Val.canMove, Val.canMove_hlplPlus_eq_hlpl_of_isHLPL hv] using hvalid
    exact ⟨hv, State.update_isHLPL hΩ rfl hupd,
      .move (hres.transfer_hlpl hm₁ hm₂ hΩ) hlook hvalid' hupd hsize⟩
  | copy hread hcopy =>
    rcases hread with ⟨hres, hlook, hsize⟩
    have hv := State.lookup_isHLPL hΩ hlook
    exact ⟨hcopy.isHLPL hv, hΩ, .copy ⟨hres.transfer_hlpl hm₁ hm₂ hΩ, hlook, hsize⟩ hcopy⟩
  | const l => exact ⟨rfl, hΩ, .const l⟩
  | sumLeft _ ih =>
    obtain ⟨hv, hΩ', heval'⟩ := ih hΩ; exact ⟨hv, hΩ', .sumLeft heval'⟩
  | sumRight _ ih =>
    obtain ⟨hv, hΩ', heval'⟩ := ih hΩ; exact ⟨hv, hΩ', .sumRight heval'⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨hv₀, hΩ₁, heval₀⟩ := ih₀ hΩ
    obtain ⟨hv₁, hΩ₂, heval₁⟩ := ih₁ hΩ₁
    exact ⟨by simp [Val.isHLPL, hv₀, hv₁], hΩ₂, .pair heval₀ heval₁⟩

theorem EvalOp.hlplPlus_stable {Ω Ω' : State} {op : Operand} {v : Val}
    (hΩ : Ω.isHLPL) (heval : EvalOp .hlplPlus Ω op v Ω') :
    v.isHLPL = Bool.true ∧ Ω'.isHLPL ∧ EvalOp .hlpl Ω op v Ω' :=
  heval.transfer_hlpl (Or.inr rfl) (Or.inl rfl) hΩ

theorem EvalOp.to_hlplPlus {Ω Ω' : State} {op : Operand} {v : Val}
    (hΩ : Ω.isHLPL) (heval : EvalOp .hlpl Ω op v Ω') :
     v.isHLPL = Bool.true ∧ Ω'.isHLPL ∧ EvalOp .hlplPlus Ω op v Ω' :=
  heval.transfer_hlpl (Or.inl rfl) (Or.inr rfl) hΩ

private theorem EvalRval.transfer_hlpl {m₁ m₂ : LangMode}
    (hm₁ : m₁ = .hlpl ∨ m₁ = .hlplPlus) (hm₂ : m₂ = .hlpl ∨ m₂ = .hlplPlus)
    {Ω Ω' : State} {rv : Rval} {v : Val}
    (hΩ : Ω.isHLPL) (heval : EvalRval m₁ Ω rv v Ω') :
    v.isHLPL = Bool.true ∧ Ω'.isHLPL ∧ EvalRval m₂ Ω rv v Ω' := by
  cases heval with
  | op hop =>
    obtain ⟨hv, hΩ', hop'⟩ := hop.transfer_hlpl hm₁ hm₂ hΩ
    exact ⟨hv, hΩ', .op hop'⟩
  | mutBorrow hm | sharedBorrow hm | reservedBorrow hm =>
    rcases hm₁ with rfl | rfl <;> simp at hm
  | @pointer _ _ _ _ v₀ v' ℓ _ hk hres hlook hstep hupd =>
    have hv := State.lookup_isHLPL hΩ hlook
    have hstep_hlpl : PointerLocStep .hlpl Ω v₀ v' ℓ := by
      rcases hm₁ with rfl | rfl
      · exact hstep
      · exact (pointerLocStep_hlplPlus_iff_hlpl hv).mp hstep
    have hstep' : PointerLocStep m₂ Ω v₀ v' ℓ := by
      rcases hm₂ with rfl | rfl
      · exact hstep_hlpl
      · exact (pointerLocStep_hlplPlus_iff_hlpl hv).mpr hstep_hlpl
    have hv' : v'.isHLPL = Bool.true := by
      rcases hstep_hlpl with ⟨v'', _, rfl⟩ | ⟨_, _, rfl⟩ <;> simpa [Val.isHLPL] using hv
    exact ⟨rfl, State.update_isHLPL hΩ hv' hupd,
      .pointer hm₂ hk (hres.transfer_hlpl hm₁ hm₂ hΩ) hlook hstep' hupd⟩
  | unOpNeg hop =>
    obtain ⟨_, hΩ', hop'⟩ := hop.transfer_hlpl hm₁ hm₂ hΩ; exact ⟨rfl, hΩ', .unOpNeg hop'⟩
  | unOpNot hop =>
    obtain ⟨_, hΩ', hop'⟩ := hop.transfer_hlpl hm₁ hm₂ hΩ; exact ⟨rfl, hΩ', .unOpNot hop'⟩
  | binOpAdd hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.transfer_hlpl hm₁ hm₂ hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.transfer_hlpl hm₁ hm₂ hΩ₁
    exact ⟨rfl, hΩ₂, .binOpAdd hop₀' hop₁'⟩
  | binOpSub hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.transfer_hlpl hm₁ hm₂ hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.transfer_hlpl hm₁ hm₂ hΩ₁
    exact ⟨rfl, hΩ₂, .binOpSub hop₀' hop₁'⟩
  | binOpMul hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.transfer_hlpl hm₁ hm₂ hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.transfer_hlpl hm₁ hm₂ hΩ₁
    exact ⟨rfl, hΩ₂, .binOpMul hop₀' hop₁'⟩
  | binOpLe hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.transfer_hlpl hm₁ hm₂ hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.transfer_hlpl hm₁ hm₂ hΩ₁
    exact ⟨rfl, hΩ₂, .binOpLe hop₀' hop₁'⟩
  | binOpEq hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.transfer_hlpl hm₁ hm₂ hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.transfer_hlpl hm₁ hm₂ hΩ₁
    exact ⟨rfl, hΩ₂, .binOpEq hop₀' hop₁'⟩

theorem EvalRval.hlplPlus_stable {Ω Ω' : State} {rv : Rval} {v : Val}
    (hΩ : Ω.isHLPL) (heval : EvalRval .hlplPlus Ω rv v Ω') :
    v.isHLPL = Bool.true ∧ Ω'.isHLPL ∧ EvalRval .hlpl Ω rv v Ω' :=
  heval.transfer_hlpl (Or.inr rfl) (Or.inl rfl) hΩ

theorem EvalRval.to_hlplPlus {Ω Ω' : State} {rv : Rval} {v : Val}
    (hΩ : Ω.isHLPL) (heval : EvalRval .hlpl Ω rv v Ω') :
    v.isHLPL = Bool.true ∧ Ω'.isHLPL ∧ EvalRval .hlplPlus Ω rv v Ω' :=
  heval.transfer_hlpl (Or.inl rfl) (Or.inr rfl) hΩ

private theorem Reorg.transfer_hlpl {m₁ m₂ : LangMode}
    (hm₂ : m₂ = .hlpl ∨ m₂ = .hlplPlus) {Ω Ω' : State}
    (hΩ : Ω.isHLPL) (hreorg : Reorg m₁ Ω Ω') :
    Ω'.isHLPL ∧ Reorg m₂ Ω Ω' := by
  induction hreorg with
  | endMutBorrow _ hlook | endSharedReservedBorrow _ _ _ _ hlook
  | endSharedLoan _ hlook | activateReserved _ hlook | sharedLoanToLoc _ hlook =>
    have hv := State.lookup_isHLPL hΩ hlook; simp [Val.isHLPL] at hv
  | endPointer _ hlook hupd =>
    exact ⟨State.update_isHLPL hΩ rfl hupd, .endPointer hm₂ hlook hupd⟩
  | endLoc _ hlook hnoPtr _ hupd =>
    have hloc := State.lookup_isHLPL hΩ hlook
    simp [Val.isHLPL] at hloc
    exact ⟨State.update_isHLPL hΩ hloc hupd,
      .endLoc hm₂ hlook hnoPtr (fun _ => State.not_containsBorrowShrRes_of_isHLPL hΩ) hupd⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨hΩ₁, hr₁⟩ := ih₁ hΩ
    obtain ⟨hΩ₂, hr₂⟩ := ih₂ hΩ₁
    exact ⟨hΩ₂, .seq hr₁ hr₂⟩
  | none Ω₀ => exact ⟨hΩ, .none Ω₀⟩

theorem Reorg.hlplPlus_stable {Ω Ω' : State}
    (hΩ : Ω.isHLPL) (hreorg : Reorg .hlplPlus Ω Ω') :
    Ω'.isHLPL ∧ Reorg .hlpl Ω Ω' :=
  hreorg.transfer_hlpl (Or.inl rfl) hΩ

theorem Reorg.to_hlplPlus {Ω Ω' : State} (hΩ : Ω.isHLPL) (hreorg : Reorg .hlpl Ω Ω') :
    Ω'.isHLPL ∧ Reorg .hlplPlus Ω Ω' :=
  hreorg.transfer_hlpl (Or.inr rfl) hΩ

theorem InitVars.isHLPL {Ω Ω' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.isHLPL) (hinit : InitVars Ω xs Ω') :
    Ω'.isHLPL := by
  induction hinit with
  | nil => exact hΩ
  | @cons _ _ x _ _ _ _ ih => exact ih (State.set_isHLPL hΩ (.var x) rfl)

private theorem PassArgs.transfer_hlpl {m₁ m₂ : LangMode}
    (hm₁ : m₁ = .hlpl ∨ m₁ = .hlplPlus) (hm₂ : m₂ = .hlpl ∨ m₂ = .hlplPlus)
    {Ω Ω' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hΩ : Ω.isHLPL) (hargs : PassArgs m₁ Ω xs ops Ω') :
    Ω'.isHLPL ∧ PassArgs m₂ Ω xs ops Ω' := by
  induction hargs with
  | nil Ω₀ => exact ⟨hΩ, .nil Ω₀⟩
  | @cons _ _ _ x _ _ _ _ _ hop hfresh _ hsize ih =>
    obtain ⟨hv, hΩ₁, hop'⟩ := hop.transfer_hlpl hm₁ hm₂ hΩ
    obtain ⟨hΩ₂, hrest'⟩ := ih (State.set_isHLPL hΩ₁ (.calleeVar x) hv)
    exact ⟨hΩ₂, .cons hop' hfresh hrest' hsize⟩

theorem PassArgs.hlplPlus_to_hlpl {Ω Ω' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hΩ : Ω.isHLPL) (hargs : PassArgs .hlplPlus Ω xs ops Ω') :
    Ω'.isHLPL ∧ PassArgs .hlpl Ω xs ops Ω' :=
  hargs.transfer_hlpl (Or.inr rfl) (Or.inl rfl) hΩ

alias PassArgs.hlplPlus_stable := PassArgs.hlplPlus_to_hlpl

theorem PassArgs.hlpl_to_hlplPlus {Ω Ω' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hΩ : Ω.isHLPL) (hargs : PassArgs .hlpl Ω xs ops Ω') :
    Ω'.isHLPL ∧ PassArgs .hlplPlus Ω xs ops Ω' :=
  hargs.transfer_hlpl (Or.inl rfl) (Or.inr rfl) hΩ

alias PassArgs.to_hlplPlus := PassArgs.hlpl_to_hlplPlus

private theorem DropVars.transfer_hlpl {m₁ m₂ : LangMode}
    (hm₁ : m₁ = .hlpl ∨ m₁ = .hlplPlus) (hm₂ : m₂ = .hlpl ∨ m₂ = .hlplPlus)
    {Ω Ω' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.isHLPL) (hdrop : DropVars m₁ Ω xs Ω') :
    Ω'.isHLPL ∧ DropVars m₂ Ω xs Ω' := by
  induction hdrop with
  | nil Ω₀ => exact ⟨hΩ, .nil Ω₀⟩
  | @cons _ Ω₁ _ x _ _ _ v_p u hres hlook hoverwrite hupd hfresh _ hsize ih =>
    have hvp := State.lookup_isHLPL hΩ hlook
    have hoverwrite' : v_p.canOverwriteInAssign m₂ = Bool.true := by
      rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl <;>
        simpa [Val.canOverwriteInAssign_hlplPlus_eq_hlpl_of_isHLPL hvp] using hoverwrite
    have hΩ₁ := State.update_isHLPL hΩ rfl hupd
    obtain ⟨hΩ₂, hrest'⟩ := ih (State.erase_isHLPL (State.set_isHLPL hΩ₁ (.unnamed u) hvp) (.var x))
    exact ⟨hΩ₂, .cons (hres.transfer_hlpl hm₁ hm₂ hΩ) hlook hoverwrite' hupd hfresh hrest' hsize⟩

theorem DropVars.hlplPlus_to_hlpl {Ω Ω' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.isHLPL) (hdrop : DropVars .hlplPlus Ω xs Ω') :
    Ω'.isHLPL ∧ DropVars .hlpl Ω xs Ω' :=
  hdrop.transfer_hlpl (Or.inr rfl) (Or.inl rfl) hΩ

alias DropVars.hlplPlus_stable := DropVars.hlplPlus_to_hlpl

theorem DropVars.hlpl_to_hlplPlus {Ω Ω' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.isHLPL) (hdrop : DropVars .hlpl Ω xs Ω') :
    Ω'.isHLPL ∧ DropVars .hlplPlus Ω xs Ω' :=
  hdrop.transfer_hlpl (Or.inl rfl) (Or.inr rfl) hΩ

alias DropVars.to_hlplPlus := DropVars.hlpl_to_hlplPlus

private theorem PopReturn.transfer_hlpl {m₁ m₂ : LangMode}
    (hm₁ : m₁ = .hlpl ∨ m₁ = .hlplPlus) (hm₂ : m₂ = .hlpl ∨ m₂ = .hlplPlus)
    {Ω Ω' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hΩ : Ω.isHLPL) (hpop : PopReturn m₁ Ω retVar retTy dest Ω') :
    Ω'.isHLPL ∧ PopReturn m₂ Ω retVar retTy dest Ω' := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    obtain ⟨hv, hΩ₁, hmove'⟩ := hmove.transfer_hlpl hm₁ hm₂ hΩ
    have hΩ₁' := (State.erase_isHLPL hΩ₁ (.var retVar)).popFrame
    have hvp := State.lookup_isHLPL hΩ₁' hlook
    exact ⟨State.set_isHLPL (State.update_isHLPL hΩ₁' hv hupd) _ hvp,
      .mk hmove' (hres.transfer_hlpl hm₁ hm₂ hΩ₁') hlook
        (by rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl <;>
          simpa [Val.canOverwriteInAssign_hlplPlus_eq_hlpl_of_isHLPL hvp] using hoverwrite)
        hupd hfresh hsize_p hsize_v⟩

theorem PopReturn.hlplPlus_to_hlpl {Ω Ω' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hΩ : Ω.isHLPL) (hpop : PopReturn .hlplPlus Ω retVar retTy dest Ω') :
    Ω'.isHLPL ∧ PopReturn .hlpl Ω retVar retTy dest Ω' :=
  hpop.transfer_hlpl (Or.inr rfl) (Or.inl rfl) hΩ

alias PopReturn.hlplPlus_stable := PopReturn.hlplPlus_to_hlpl

theorem PopReturn.hlpl_to_hlplPlus {Ω Ω' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hΩ : Ω.isHLPL) (hpop : PopReturn .hlpl Ω retVar retTy dest Ω') :
    Ω'.isHLPL ∧ PopReturn .hlplPlus Ω retVar retTy dest Ω' :=
  hpop.transfer_hlpl (Or.inl rfl) (Or.inr rfl) hΩ

alias PopReturn.to_hlplPlus := PopReturn.hlpl_to_hlplPlus

private theorem StepEvalStmt.transfer_hlpl {m₁ m₂ : LangMode}
    (hm₁ : m₁ = .hlpl ∨ m₁ = .hlplPlus) (hm₂ : m₂ = .hlpl ∨ m₂ = .hlplPlus)
    {prog : Prog} {n : Nat} {Ω : State} {s : Stmt} {res : StepResult}
    (hΩ : Ω.isHLPL) (heval : StepEvalStmt m₁ prog n Ω s res) :
    StepEvalStmt m₂ prog n Ω s res ∧ (∀ r Ω', res = .done r Ω' → Ω'.isHLPL) := by
  induction heval with
  | zero Ω₀ s => exact ⟨.zero Ω₀ s, by intro _ _ h; cases h⟩
  | reorg hreorg _ ih =>
    obtain ⟨hΩ₁, hreorg'⟩ := hreorg.transfer_hlpl hm₂ hΩ
    obtain ⟨heval', hdone⟩ := ih hΩ₁
    exact ⟨.reorg hreorg' heval', hdone⟩
  | postReorg _ hreorg ih =>
    obtain ⟨heval', hdone⟩ := ih hΩ
    obtain ⟨hΩ₂, hreorg'⟩ := hreorg.transfer_hlpl hm₂ (hdone _ _ rfl)
    exact ⟨.postReorg heval' hreorg', by intro _ _ h; cases h; exact hΩ₂⟩
  | skip n Ω₀ => exact ⟨.skip n Ω₀, by intro _ _ h; cases h; exact hΩ⟩
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨heval₀', hdone₀⟩ := ih₀ hΩ
    obtain ⟨heval₁', hdone₁⟩ := ih₁ (hdone₀ .unit _ rfl)
    exact ⟨.seqUnit heval₀' heval₁', hdone₁⟩
  | seqPropagate hr _ ih₀ =>
    obtain ⟨heval₀', hdone₀⟩ := ih₀ hΩ
    exact ⟨.seqPropagate hr heval₀', hdone₀⟩
  | seqDiv _ ih₀ =>
    obtain ⟨heval₀', _⟩ := ih₀ hΩ
    exact ⟨.seqDiv heval₀', by intro _ _ h; cases h⟩
  | ifTrue hcond _ ih =>
    obtain ⟨_, hΩ', hcond'⟩ := hcond.transfer_hlpl hm₁ hm₂ hΩ
    obtain ⟨heval', hdone⟩ := ih hΩ'
    exact ⟨.ifTrue hcond' heval', hdone⟩
  | ifFalse hcond _ ih =>
    obtain ⟨_, hΩ', hcond'⟩ := hcond.transfer_hlpl hm₁ hm₂ hΩ
    obtain ⟨heval', hdone⟩ := ih hΩ'
    exact ⟨.ifFalse hcond' heval', hdone⟩
  | matchSum hread hbranch _ ih =>
    rcases hread with ⟨hres, hlook, hsize⟩
    obtain ⟨heval', hdone⟩ := ih hΩ
    exact ⟨.matchSum ⟨hres.transfer_hlpl hm₁ hm₂ hΩ, hlook, hsize⟩ hbranch heval', hdone⟩
  | output hread hcopy =>
    rcases hread with ⟨hres, hlook, hsize⟩
    exact ⟨.output ⟨hres.transfer_hlpl hm₁ hm₂ hΩ, hlook, hsize⟩ hcopy, by intro _ _ h; cases h; exact hΩ⟩
  | @assign _ _ Ω' Ω'' _ _ _ _ v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    obtain ⟨hv, hΩ', hrv'⟩ := hrv.transfer_hlpl hm₁ hm₂ hΩ
    have hvp := State.lookup_isHLPL hΩ' hlook
    have hoverwrite' : v_p.canOverwriteInAssign m₂ = Bool.true := by
      rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl <;>
        simpa [Val.canOverwriteInAssign_hlplPlus_eq_hlpl_of_isHLPL hvp] using hoverwrite
    have hΩ''' := State.set_isHLPL (State.update_isHLPL hΩ' hv hupd) (.unnamed u) hvp
    exact ⟨.assign hrv' (hres.transfer_hlpl hm₁ hm₂ hΩ') hlook hoverwrite' hupd hfresh hsize_p hsize_v,
      by intro _ _ h; cases h; exact hΩ'''⟩
  | ret n Ω₀ => exact ⟨.ret n Ω₀, by intro _ _ h; cases h; exact hΩ⟩
  | panic n Ω₀ => exact ⟨.panic n Ω₀, by intro _ _ h; cases h; exact hΩ⟩
  | brk n Ω₀ i => exact ⟨.brk n Ω₀ i, by intro _ _ h; cases h; exact hΩ⟩
  | cont n Ω₀ i => exact ⟨.cont n Ω₀ i, by intro _ _ h; cases h; exact hΩ⟩
  | loopBreakInner _ ih =>
    obtain ⟨heval', hdone⟩ := ih hΩ
    exact ⟨.loopBreakInner heval', by intro _ _ h; cases h; exact hdone (.brk 0) _ rfl⟩
  | loopBreakOuter _ ih =>
    obtain ⟨heval', hdone⟩ := ih hΩ
    exact ⟨.loopBreakOuter heval', by intro _ _ h; cases h; exact hdone (.brk _) _ rfl⟩
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨heval₁', hdone₁⟩ := ih₁ hΩ
    obtain ⟨heval₂', hdone₂⟩ := ih₂ (hdone₁ (.cont 0) _ rfl)
    exact ⟨.loopContinueInner heval₁' heval₂', hdone₂⟩
  | loopContinueOuter _ ih =>
    obtain ⟨heval', hdone⟩ := ih hΩ
    exact ⟨.loopContinueOuter heval', by intro _ _ h; cases h; exact hdone (.cont _) _ rfl⟩
  | loopPanic _ ih =>
    obtain ⟨heval', hdone⟩ := ih hΩ
    exact ⟨.loopPanic heval', by intro _ _ h; cases h; exact hdone .panic _ rfl⟩
  | loopReturn _ ih =>
    obtain ⟨heval', hdone⟩ := ih hΩ
    exact ⟨.loopReturn heval', by intro _ _ h; cases h; exact hdone .ret _ rfl⟩
  | loopDiv _ ih =>
    obtain ⟨heval', _⟩ := ih hΩ
    exact ⟨.loopDiv heval', by intro _ _ h; cases h⟩
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    obtain ⟨hΩ₁, hargs'⟩ := hargs.transfer_hlpl hm₁ hm₂ hΩ
    obtain ⟨hbody', hdone⟩ := ih (hinit.isHLPL hΩ₁.pushFrame)
    obtain ⟨hΩ₄, hdrop'⟩ := hdrop.transfer_hlpl hm₁ hm₂ (hdone .ret _ rfl)
    obtain ⟨hΩ₅, hpop'⟩ := hpop.transfer_hlpl hm₁ hm₂ hΩ₄
    exact ⟨.callRet hfd hargs' hinit hbody' hdrop' hpop', by intro _ _ h; cases h; exact hΩ₅⟩
  | callPanic hfd hargs hinit _ ih =>
    obtain ⟨hΩ₁, hargs'⟩ := hargs.transfer_hlpl hm₁ hm₂ hΩ
    obtain ⟨hbody', hdone⟩ := ih (hinit.isHLPL hΩ₁.pushFrame)
    exact ⟨.callPanic hfd hargs' hinit hbody', by intro _ _ h; cases h; exact hdone .panic _ rfl⟩
  | callDiv hfd hargs hinit _ ih =>
    obtain ⟨hΩ₁, hargs'⟩ := hargs.transfer_hlpl hm₁ hm₂ hΩ
    obtain ⟨hbody', _⟩ := ih (hinit.isHLPL hΩ₁.pushFrame)
    exact ⟨.callDiv hfd hargs' hinit hbody', by intro _ _ h; cases h⟩

/-- `HLPL` is a stable subset of `HLPL+` (`HLPL-HLPL+-Coincide` in Section 3.3 of arXiv:2404.02680):
    any `HLPL+` evaluation starting from a pure `HLPL` state stays in `HLPL` and is a valid `HLPL` evaluation. -/
theorem StepEvalStmt.hlplPlus_stable {prog : Prog} {n : Nat} {Ω : State} {s : Stmt} {res : StepResult}
    (hΩ : Ω.isHLPL) (heval : StepEvalStmt .hlplPlus prog n Ω s res) :
    StepEvalStmt .hlpl prog n Ω s res ∧ (∀ r Ω', res = .done r Ω' → Ω'.isHLPL) :=
  heval.transfer_hlpl (Or.inr rfl) (Or.inl rfl) hΩ

alias StepEvalStmt.hlplPlus_to_hlpl := StepEvalStmt.hlplPlus_stable

/-- Any `HLPL` evaluation starting from a pure `HLPL` state is also a valid `HLPL+` evaluation
    and stays in `HLPL`. -/
theorem StepEvalStmt.to_hlplPlus {prog : Prog} {n : Nat} {Ω : State} {s : Stmt} {res : StepResult}
    (hΩ : Ω.isHLPL) (heval : StepEvalStmt .hlpl prog n Ω s res) :
    StepEvalStmt .hlplPlus prog n Ω s res ∧ (∀ r Ω', res = .done r Ω' → Ω'.isHLPL) :=
  heval.transfer_hlpl (Or.inl rfl) (Or.inr rfl) hΩ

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
