/-
  Stage 2 of the Forward Simulation (`HLPL+` Preservation of `≤`, Section 3.3 & Appendix A of arXiv:2404.02680):
  - Inductive value refinement relations (`ValBorToPtr`, `ValLoanToLoc`, `ValMergeLocs`)
  - Preservation of `StateRel` (`≤`) under `Reorg .hlplPlus` (`Reorg-Preserves-HLPL+-Rel`)
  - Preservation of `StateRel` / `ValStateRel` under `ReadPlace`, `EvalOp`, and `EvalRval` (`Rvalue-Preserves-HLPL+-Rel`)
  - Preservation of `StateRel` under `AssignWrite` (`Assign-Preserves-HLPL+-Rel`)
  - Preservation of `StateRel` under `StepEvalStmt .hlplPlus` (`Eval-Preserves-HLPL+-Rel`)
  - Unconditional end-to-end forward simulation theorems connecting `LLBC` and `HLPL`.
-/
import LeanDev.Simulations.HoleLemmas
import LeanDev.Simulations.HLPLPlusStability
import LeanDev.Simulations.LLBCToHLPLPlus

namespace LeanDev.LLBC

/-! ## Basic Properties of `StateRel` and `ValStateRel` -/

theorem Val.lookup_not_containsLoan {v u : Val} {ℓ : Loan}
    (hv : v.containsLoan ℓ = Bool.false) {vh : ValHole} (hlook : v.lookup vh = some u) :
    u.containsLoan ℓ = Bool.false := by
  induction vh generalizing u with
  | here => simp [Val.lookup] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; have hp := ih hmatch; simp [Val.containsLoan] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; have hp := ih hmatch; simp [Val.containsLoan] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; simpa [Val.containsLoan] using ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; simpa [Val.containsLoan] using ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; have hp := ih hmatch; simp [Val.containsLoan] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; have hp := ih hmatch; simp [Val.containsLoan] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; have hp := ih hmatch; simp [Val.containsLoan] at hp; exact hp.2

/-- In `StateRel.mutBorrowToPtr`, the loan hole `h_loan` and borrow hole `h_bor` are always disjoint. -/
theorem Hole.disjoint_of_mutBorrowToPtr {Ω_r : State} {h_loan h_bor : Hole} {ℓ : Loan} {v₀ : Val} {τ : Ty}
    (hloan : Ω_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω_r.lookup h_bor = some (.borrowMut ℓ v₀))
    (hnoLoanVal : v₀.containsLoan ℓ = Bool.false) :
    h_loan.Disjoint h_bor := by
  rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hdisj
  · have hsub : (Val.borrowMut ℓ v₀).lookup vh = some (.loanMut ℓ τ) := by
      rw [← State.lookup_append hbor vh, hloan]
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      have hcon := Val.lookup_not_containsLoan hnoLoanVal hsub
      simp [Val.containsLoan] at hcon
  · exact hdisj

/-! ## Finite-Domain Fresh Loan Generation -/

/-- Maximum loan identifier occurring anywhere in a value `v` (or `0` if none). -/
def Val.maxLoan : Val → Nat
  | .lit _ | .bot _ => 0
  | .left v _ | .right v _ => v.maxLoan
  | .pair v₀ v₁ => max v₀.maxLoan v₁.maxLoan
  | .loanMut ℓ _ | .borrowShr ℓ | .borrowRes ℓ | .ptr ℓ => ℓ
  | .borrowMut ℓ v | .loanShr ℓ v | .loc ℓ v => max ℓ v.maxLoan

theorem Val.containsLoan_false_of_maxLoan_lt {v : Val} {ℓ₀ : Loan}
    (h : v.maxLoan < ℓ₀) :
    v.containsLoan ℓ₀ = Bool.false := by
  induction v with
  | lit _ | bot _ => rfl
  | left v _ ih | right v _ ih =>
    exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.maxLoan, Nat.max_lt] at h
    simp [Val.containsLoan, ih₀ h.1, ih₁ h.2]
  | loanMut ℓ _ | borrowShr ℓ | borrowRes ℓ | ptr ℓ =>
    simp only [Val.maxLoan] at h
    exact beq_false_of_ne (Nat.ne_of_gt h)
  | borrowMut ℓ v ih | loanShr ℓ v ih | loc ℓ v ih =>
    simp only [Val.maxLoan, Nat.max_lt] at h
    have hne : (ℓ₀ == ℓ) = Bool.false := beq_false_of_ne (Nat.ne_of_gt h.1)
    simp [Val.containsLoan, hne, ih h.2]

private def listMaxLoan : List (Ident × Val) → Nat
  | [] => 0
  | (_, v) :: xs => max v.maxLoan (listMaxLoan xs)

private theorem maxLoan_le_listMaxLoan {xs : List (Ident × Val)} {id : Ident} {v : Val}
    (hmem : (id, v) ∈ xs) :
    v.maxLoan ≤ listMaxLoan xs := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

/-- Because `State` is a finite map (`Std.ExtTreeMap`), for any `bound : Nat` there exists
    a loan `ℓ > bound` that is fresh in `Ω`. -/
theorem State.exists_fresh_loan_gt (Ω : State) (bound : Nat) :
    ∃ ℓ : Loan, bound < ℓ ∧ Ω.FreshLoan ℓ := by
  let xs := Iris.Std.FiniteMap.toList (M := StateF) Ω
  let ℓ : Loan := max bound (listMaxLoan xs) + 1
  refine ⟨ℓ, by omega, ?_⟩
  rintro ⟨id, v, hlook, hcon⟩
  have hmem : (id, v) ∈ xs :=
    (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω) (k := id) (v := v)).mpr hlook
  have hle : v.maxLoan ≤ listMaxLoan xs := maxLoan_le_listMaxLoan hmem
  have hlt : v.maxLoan < ℓ := by omega
  have hfalse := Val.containsLoan_false_of_maxLoan_lt hlt
  rw [hfalse] at hcon
  contradiction

private def listMaxUnnamed : List (Ident × Val) → Nat
  | [] => 0
  | (.unnamed u, _) :: xs => max u (listMaxUnnamed xs)
  | (.var _, _) :: xs => listMaxUnnamed xs

private theorem le_listMaxUnnamed {xs : List (Ident × Val)} {u : Unnamed} {v : Val}
    (hmem : (Ident.unnamed u, v) ∈ xs) :
    u ≤ listMaxUnnamed xs := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases hd with ⟨id, v'⟩
    cases id with
    | unnamed u' =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd; exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)
    | var x' =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · nomatch hhd
      · exact ih htl

/-- Because `State` is a finite map (`Std.ExtTreeMap`), there always exists a fresh
    anonymous variable `u : Unnamed` with `Ω (.unnamed u) = none`. -/
theorem State.exists_fresh_unnamed (Ω : State) :
    ∃ u : Unnamed, Ω (.unnamed u) = none := by
  let xs := Iris.Std.FiniteMap.toList (M := StateF) Ω
  refine ⟨listMaxUnnamed xs + 1, ?_⟩
  cases h : Ω (.unnamed (listMaxUnnamed xs + 1)) with
  | none => rfl
  | some v =>
    have hmem : (Ident.unnamed (listMaxUnnamed xs + 1), v) ∈ xs :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω)
        (k := .unnamed (listMaxUnnamed xs + 1)) (v := v)).mpr h
    have hle := le_listMaxUnnamed hmem
    exact False.elim (Nat.not_succ_le_self _ hle)

/-- `StateRel` preserves unbound identifiers backwards (`Ω_r id = none → Ω_l id = none`). -/
theorem StateRel.eq_none_of_eq_none {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {id : Ident} (hnone : Ω_r id = none) :
    Ω_l id = none := by
  induction hrel with
  | refl _ => exact hnone
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hnone)
  | sharedReservedToPtr hlook _ hupd =>
    exact (State.update_eq_none_iff hlook hupd id).mpr hnone
  | @mutBorrowToPtr _ _ _ _ Ω₃ h_loan _ ℓ τ _ hloan hbor _ _ _ _ hnoLoanVal hupd₁ hupd₂ _ =>
    have hnone₃ := (State.update_eq_none_iff hbor hupd₁ id).mpr hnone
    have hdisj := Hole.disjoint_of_mutBorrowToPtr hloan hbor hnoLoanVal
    have hloan₃ : Ω₃.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    exact (State.update_eq_none_iff hloan₃ hupd₂ id).mpr hnone₃
  | removeAnon _ _ _ =>
    simp only [State.erase_apply]
    split
    · rfl
    · exact hnone
  | mergeLocs hlook hupd _ _ _ =>
    have h₁ := (State.update_eq_none_iff hlook hupd id).mpr hnone
    exact (State.substLoan_eq_none_iff _ id _ _).mpr h₁
  | sharedLoanToLoc hlook hupd _ =>
    exact (State.update_eq_none_iff hlook hupd id).mpr hnone
  | subst _ =>
    exact (State.substLoan_eq_none_iff _ id _ _).mpr hnone

/-- `StateRel` preserves named variable domain membership (`Ω_l (.var x) = none ↔ Ω_r (.var x) = none`). -/
theorem StateRel.var_eq_none_iff {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r) (x : Var) :
    Ω_l (.var x) = none ↔ Ω_r (.var x) = none := by
  induction hrel with
  | refl _ => exact Iff.rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | sharedReservedToPtr hlook _ hupd =>
    exact State.update_eq_none_iff hlook hupd (.var x)
  | @mutBorrowToPtr _ _ _ _ Ω₃ h_loan _ ℓ τ _ hloan hbor _ _ _ _ hnoLoanVal hupd₁ hupd₂ _ =>
    have h₁ := State.update_eq_none_iff hbor hupd₁ (.var x)
    have hdisj := Hole.disjoint_of_mutBorrowToPtr hloan hbor hnoLoanVal
    have hloan₃ : Ω₃.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    exact (State.update_eq_none_iff hloan₃ hupd₂ (.var x)).trans h₁
  | removeAnon _ _ _ =>
    simp
  | mergeLocs hlook hupd _ _ _ =>
    exact (State.substLoan_eq_none_iff _ (.var x) _ _).trans
      (State.update_eq_none_iff hlook hupd (.var x))
  | sharedLoanToLoc hlook hupd _ =>
    exact State.update_eq_none_iff hlook hupd (.var x)
  | subst _ =>
    exact State.substLoan_eq_none_iff _ (.var x) _ _

/-- `StateRel` preserves variable domain membership (`Ω_r.inDom x → Ω_l.inDom x`). -/
theorem StateRel.inDom_of_inDom {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {x : Var} (hdom : Ω_r.inDom x) :
    Ω_l.inDom x := by
  simp only [State.inDom, Option.isSome_iff_ne_none, ne_eq, hrel.var_eq_none_iff x] at hdom ⊢
  exact hdom

/-- `StateRel` preserves `State.freshVarShift` since `Ω_l` and `Ω_r` have the same bound program variables. -/
theorem StateRel.freshVarShift_eq {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r) :
    Ω_l.freshVarShift = Ω_r.freshVarShift := by
  apply State.freshVarShift_eq_of_var_dom_iff
  intro x
  simp only [Option.isSome_iff_ne_none, ne_eq, hrel.var_eq_none_iff x]

private theorem Val.containsNonPtrLoan_false_of_containsLoan_false {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) :
    v.containsNonPtrLoan ℓ = Bool.false := by
  induction v <;> simp only [Val.containsLoan, Val.containsNonPtrLoan, Bool.or_eq_false_iff] at h ⊢
  all_goals try rfl
  all_goals try exact h
  case left ih | right ih => exact ih h
  case pair ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩
  case borrowMut ih | loanShr ih | loc ih => exact ⟨h.1, ih h.2⟩

private theorem Val.containsBorrowShrRes_false_of_containsLoan_false {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v <;> simp only [Val.containsLoan, Val.containsBorrowShrRes, Bool.or_eq_false_iff] at h ⊢
  all_goals try rfl
  all_goals try exact h
  case left ih | right ih => exact ih h
  case pair ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩
  case borrowMut ih | loanShr ih | loc ih => exact ih h.2

/-- Transitivity of `ValStateRel`. -/
theorem ValStateRel.trans {v₀ : Val} {Ω₀ : State} {v₁ : Val} {Ω₁ : State} {v₂ : Val} {Ω₂ : State}
    (h₁ : ValStateRel v₀ Ω₀ v₁ Ω₁) (h₂ : ValStateRel v₁ Ω₁ v₂ Ω₂) :
    ValStateRel v₀ Ω₀ v₂ Ω₂ := by
  refine ⟨fun u hu₂ => h₁.1 u (h₂.1 u hu₂), fun u hu₀ hu₂ => ?_⟩
  have hu₁ : Ω₁ (.unnamed u) = none := h₂.1 u hu₂
  exact StateRel.trans (h₁.2 u hu₀ hu₁) (h₂.2 u hu₁ hu₂)

/-- Setting a fresh identifier `id` to a loan-free value `v` preserves `StateRel`. -/
theorem StateRel.set_id_of_no_loans {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {id : Ident} (hid_r : Ω_r id = none)
    {v : Val} (hnoLoan : ∀ ℓ, v.containsLoan ℓ = Bool.false) :
    StateRel (Ω_l.set id v) (Ω_r.set id v) := by
  induction hrel with
  | refl Ω => exact StateRel.refl (Ω.set id v)
  | @trans Ω₀ Ω₁ Ω₂ h₁ h₂ ih₁ ih₂ =>
    have hid₁ : Ω₁ id = none := h₂.eq_none_of_eq_none hid_r
    exact StateRel.trans (ih₁ hid₁) (ih₂ hid_r)
  | @sharedReservedToPtr Ω_l Ω_r h ℓ v_bor hlook hv hupd =>
    have hne : h.base ≠ id := by
      intro heq
      obtain ⟨v₀, hv₀⟩ := Ω_r.lookup_base_isSome hlook
      rw [heq, hid_r] at hv₀; contradiction
    have hlook' : (Ω_r.set id v).lookup h = some v_bor := by
      rw [Ω_r.lookup_set_ne_base v hne, hlook]
    have hupd' : (Ω_r.set id v).update h (.ptr ℓ) = some (Ω_l.set id v) := by
      rw [Ω_r.update_set_ne_base v (.ptr ℓ) hne, hupd]; rfl
    exact StateRel.sharedReservedToPtr hlook' hv hupd'
  | @mutBorrowToPtr Ω_l Ω_r Ω₁ Ω₂ Ω₃ h_loan h_bor ℓ τ v₀ hloan hbor hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize =>
    have hne_loan : h_loan.base ≠ id := by
      intro heq
      obtain ⟨w, hw⟩ := Ω_r.lookup_base_isSome hloan
      rw [heq, hid_r] at hw; contradiction
    have hne_bor : h_bor.base ≠ id := by
      intro heq
      obtain ⟨w, hw⟩ := Ω_r.lookup_base_isSome hbor
      rw [heq, hid_r] at hw; contradiction
    have hloan' : (Ω_r.set id v).lookup h_loan = some (.loanMut ℓ τ) := by
      rw [Ω_r.lookup_set_ne_base v hne_loan, hloan]
    have hbor' : (Ω_r.set id v).lookup h_bor = some (.borrowMut ℓ v₀) := by
      rw [Ω_r.lookup_set_ne_base v hne_bor, hbor]
    have hclear₁' : (Ω_r.set id v).update h_bor .bot = some (Ω₁.set id v) := by
      rw [Ω_r.update_set_ne_base v .bot hne_bor, hclear₁]; rfl
    have hclear₂' : (Ω₁.set id v).update h_loan .bot = some (Ω₂.set id v) := by
      rw [Ω₁.update_set_ne_base v .bot hne_loan, hclear₂]; rfl
    have hnoLoanCtx' : (Ω₂.set id v).FreshLoan ℓ :=
      Ω₂.set_freshLoan hnoLoanCtx id (hnoLoan ℓ)
    have hupd₁' : (Ω_r.set id v).update h_bor (.ptr ℓ) = some (Ω₃.set id v) := by
      rw [Ω_r.update_set_ne_base v (.ptr ℓ) hne_bor, hupd₁]; rfl
    have hupd₂' : (Ω₃.set id v).update h_loan (.loc ℓ v₀) = some (Ω_l.set id v) := by
      rw [Ω₃.update_set_ne_base v (.loc ℓ v₀) hne_loan, hupd₂]; rfl
    exact StateRel.mutBorrowToPtr hloan' hbor' hnotInShr hclear₁' hclear₂' hnoLoanCtx' hnoLoanVal hupd₁' hupd₂' hsize
  | @removeAnon Ω_r u' v' hlook hv' hnoLoc =>
    have hne : Ident.unnamed u' ≠ id := by
      intro heq; rw [← heq, hlook] at hid_r; contradiction
    have hcomm : (Ω_r.erase (.unnamed u')).set id v =
        (Ω_r.set id v).erase (.unnamed u') := by
      ext id'
      simp only [State.set_apply, State.erase_apply]
      by_cases h₁ : id' == id <;> by_cases h₂ : id' == .unnamed u'
      · have e₁ : id' = id := LawfulBEq.eq_of_beq h₁
        have e₂ : id' = .unnamed u' := LawfulBEq.eq_of_beq h₂
        exact False.elim (hne (e₂.symm.trans e₁))
      · simp [h₁, h₂]
      · simp [h₁, h₂]
      · simp [h₁, h₂]
    rw [hcomm]
    have hlook' : (Ω_r.set id v) (.unnamed u') = some v' := by
      rw [Ω_r.set_ne v hne, hlook]
    exact StateRel.removeAnon hlook' hv' hnoLoc
  | @mergeLocs Ω_r Ω₁ Ω_clear h ℓ ℓ' v₀ hlook hupd hclear hno₁ hno₂ =>
    have hne : h.base ≠ id := by
      intro heq
      obtain ⟨w, hw⟩ := Ω_r.lookup_base_isSome hlook
      rw [heq, hid_r] at hw; contradiction
    have hlook' : (Ω_r.set id v).lookup h = some (.loc ℓ (.loc ℓ' v₀)) := by
      rw [Ω_r.lookup_set_ne_base v hne, hlook]
    have hupd' : (Ω_r.set id v).update h (.loc ℓ v₀) = some (Ω₁.set id v) := by
      rw [Ω_r.update_set_ne_base v (.loc ℓ v₀) hne, hupd]; rfl
    have hclear' : (Ω_r.set id v).update h v₀ = some (Ω_clear.set id v) := by
      rw [Ω_r.update_set_ne_base v v₀ hne, hclear]; rfl
    have hno₁' : ¬ (Ω_clear.set id v).containsNonPtrLoan ℓ :=
      Ω_clear.set_not_containsNonPtrLoan hno₁ id
        (Val.containsNonPtrLoan_false_of_containsLoan_false (hnoLoan ℓ))
    have hno₂' : ¬ (Ω_clear.set id v).containsNonPtrLoan ℓ' :=
      Ω_clear.set_not_containsNonPtrLoan hno₂ id
        (Val.containsNonPtrLoan_false_of_containsLoan_false (hnoLoan ℓ'))
    have hsubst_v : v.substLoan ℓ ℓ' = v :=
      Val.substLoan_eq_self_of_not_containsLoan (hnoLoan ℓ')
    have hset_subst : (Ω₁.substLoan ℓ ℓ').set id v =
        (Ω₁.set id v).substLoan ℓ ℓ' := by
      rw [State.set_substLoan, hsubst_v]
    rw [hset_subst]
    exact StateRel.mergeLocs hlook' hupd' hclear' hno₁' hno₂'
  | @sharedLoanToLoc Ω_l Ω_r h ℓ v₀ hlook hupd hnoBor =>
    have hne : h.base ≠ id := by
      intro heq
      obtain ⟨w, hw⟩ := Ω_r.lookup_base_isSome hlook
      rw [heq, hid_r] at hw; contradiction
    have hlook' : (Ω_r.set id v).lookup h = some (.loanShr ℓ v₀) := by
      rw [Ω_r.lookup_set_ne_base v hne, hlook]
    have hupd' : (Ω_r.set id v).update h (.loc ℓ v₀) = some (Ω_l.set id v) := by
      rw [Ω_r.update_set_ne_base v (.loc ℓ v₀) hne, hupd]; rfl
    have hnoBor' : ¬ (Ω_l.set id v).containsBorrowShrRes ℓ :=
      Ω_l.set_not_containsBorrowShrRes hnoBor id
        (Val.containsBorrowShrRes_false_of_containsLoan_false (hnoLoan ℓ))
    exact StateRel.sharedLoanToLoc hlook' hupd' hnoBor'
  | @subst Ω_r ℓ_new ℓ_old hfresh =>
    have hsubst_v : v.substLoan ℓ_new ℓ_old = v :=
      Val.substLoan_eq_self_of_not_containsLoan (hnoLoan ℓ_old)
    have hset_subst : (Ω_r.substLoan ℓ_new ℓ_old).set id v =
        (Ω_r.set id v).substLoan ℓ_new ℓ_old := by
      rw [State.set_substLoan, hsubst_v]
    rw [hset_subst]
    exact StateRel.subst (Ω_r.set_freshLoan hfresh id (hnoLoan ℓ_new))

/-- Setting a fresh anonymous variable `_u` to a loan-free value `v` preserves `StateRel`. -/
theorem StateRel.set_unnamed_of_no_loans {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {u : Unnamed} (hu_r : Ω_r (.unnamed u) = none)
    {v : Val} (hnoLoan : ∀ ℓ, v.containsLoan ℓ = Bool.false) :
    StateRel (Ω_l.set (.unnamed u) v) (Ω_r.set (.unnamed u) v) :=
  hrel.set_id_of_no_loans hu_r hnoLoan

/-- Setting a fresh named variable `x` to `.bot τ` preserves `StateRel`. -/
theorem StateRel.set_var_bot {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {x : Var} (hx_r : Ω_r (.var x) = none) {τ : Ty} :
    StateRel (Ω_l.set (.var x) (.bot τ)) (Ω_r.set (.var x) (.bot τ)) :=
  hrel.set_id_of_no_loans hx_r (fun _ => rfl)

/-- `InitVars` preserves `StateRel` (`≤`). -/
theorem InitVars.preserves_rel {Ω_l Ω_r Ω'_r : State} {xs : List (Var × Ty)}
    (hrel : StateRel Ω_l Ω_r)
    (hinit : InitVars Ω_r xs Ω'_r) :
    ∃ Ω'_l, InitVars Ω_l xs Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction hinit generalizing Ω_l with
  | nil _ =>
    exact ⟨Ω_l, .nil Ω_l, hrel⟩
  | @cons _ _ x _ _ hfresh _ ih =>
    have hfresh_l : Ω_l (.var x) = none := (hrel.var_eq_none_iff x).mpr hfresh
    obtain ⟨Ω'_l, hinit_l, hrel'⟩ := ih (hrel.set_var_bot hfresh)
    exact ⟨Ω'_l, .cons hfresh_l hinit_l, hrel'⟩

/-- Any loan-free value (such as `.lit l`) lifts `StateRel Ω_l Ω_r` to `ValStateRel v Ω_l v Ω_r`. -/
theorem ValStateRel.of_stateRel_no_loans {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {v : Val} (hnoLoan : ∀ ℓ, v.containsLoan ℓ = Bool.false) :
    ValStateRel v Ω_l v Ω_r :=
  ⟨fun _ hu_r => hrel.eq_none_of_eq_none hu_r,
   fun _ _ hu_r => hrel.set_unnamed_of_no_loans hu_r hnoLoan⟩

theorem ValStateRel.of_stateRel_lit {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r) (l : Lit) :
    ValStateRel (.lit l) Ω_l (.lit l) Ω_r :=
  ValStateRel.of_stateRel_no_loans hrel (fun _ => rfl)

theorem State.erase_comm (Ω : State) (id₁ id₂ : Ident) :
    (Ω.erase id₁).erase id₂ = (Ω.erase id₂).erase id₁ := by
  ext id'
  simp only [State.erase_apply]
  by_cases h₁ : id' == id₁ <;> by_cases h₂ : id' == id₂ <;> simp [h₁, h₂]

theorem State.erase_idem (Ω : State) (id : Ident) :
    (Ω.erase id).erase id = Ω.erase id := by
  ext id'
  simp only [State.erase_apply]
  split <;> rfl

theorem State.erase_substLoan (Ω : State) (id : Ident) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).erase id = (Ω.erase id).substLoan ℓ_new ℓ_old := by
  ext id'
  simp only [State.erase_apply, State.substLoan_apply]
  split <;> rfl

theorem State.base_ne_of_bot_or_none {Ω : State} {h : Hole} {v : Val} {id : Ident} {τ : Ty}
    (hlook : Ω.lookup h = some v) (hv : v ≠ .bot τ)
    (hid : Ω id = some (.bot τ) ∨ Ω id = none) :
    h.base ≠ id := by
  intro heq
  obtain ⟨vh, h_eq⟩ := Hole.exists_id_append h
  rw [h_eq, heq] at hlook
  rcases hid with hbot | hnone
  · have hbot' : Ω.lookup (.id id) = some (.bot τ) := hbot
    rw [State.lookup_append hbot' vh] at hlook
    obtain ⟨_, rfl⟩ := Val.lookup_eq_of_isAtomic Val.isAtomic_bot hlook
    exact hv rfl
  · have hnone' : Ω.lookup (.id id) = none := hnone
    rw [State.lookup_append_none hnone' vh] at hlook
    contradiction

theorem StateRel.bot_or_none_of_bot_or_none {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {id : Ident} {τ : Ty} (hid_r : Ω_r id = some (.bot τ) ∨ Ω_r id = none) :
    Ω_l id = some (.bot τ) ∨ Ω_l id = none := by
  induction hrel with
  | refl _ => exact hid_r
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hid_r)
  | @sharedReservedToPtr _ _ h _ v_bor hlook hv hupd =>
    have hne : h.base ≠ id :=
      State.base_ne_of_bot_or_none hlook (by rcases hv with rfl | rfl <;> nofun) hid_r
    rw [State.update_apply_ne_base hupd hne.symm]
    exact hid_r
  | @mutBorrowToPtr _ _ _ _ _ h_loan h_bor _ _ _ hloan hbor _ _ _ _ _ hupd₁ hupd₂ _ =>
    have hne_loan : h_loan.base ≠ id :=
      State.base_ne_of_bot_or_none hloan nofun hid_r
    have hne_bor : h_bor.base ≠ id :=
      State.base_ne_of_bot_or_none hbor nofun hid_r
    rw [State.update_apply_ne_base hupd₂ hne_loan.symm,
        State.update_apply_ne_base hupd₁ hne_bor.symm]
    exact hid_r
  | removeAnon _ _ _ =>
    simp only [State.erase_apply]
    split
    · exact Or.inr rfl
    · exact hid_r
  | @mergeLocs _ _ _ h _ _ _ hlook hupd _ _ _ =>
    have hne : h.base ≠ id :=
      State.base_ne_of_bot_or_none hlook nofun hid_r
    simp only [State.substLoan_apply, State.update_apply_ne_base hupd hne.symm]
    rcases hid_r with hbot | hnone
    · simp [hbot, Val.substLoan]
    · simp [hnone]
  | @sharedLoanToLoc _ _ h _ _ hlook hupd _ =>
    have hne : h.base ≠ id :=
      State.base_ne_of_bot_or_none hlook nofun hid_r
    rw [State.update_apply_ne_base hupd hne.symm]
    exact hid_r
  | subst _ =>
    simp only [State.substLoan_apply]
    rcases hid_r with hbot | hnone
    · simp [hbot, Val.substLoan]
    · simp [hnone]

/-- Erasing an identifier `id` that holds `.bot τ` (or is already unbound) in `Ω_r` preserves `StateRel`. -/
theorem StateRel.erase_of_bot_or_none {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {id : Ident} {τ : Ty} (hid_r : Ω_r id = some (.bot τ) ∨ Ω_r id = none) :
    StateRel (Ω_l.erase id) (Ω_r.erase id) := by
  induction hrel with
  | refl Ω => exact StateRel.refl (Ω.erase id)
  | @trans Ω₀ Ω₁ Ω₂ h₁ h₂ ih₁ ih₂ =>
    exact StateRel.trans (ih₁ (h₂.bot_or_none_of_bot_or_none hid_r)) (ih₂ hid_r)
  | @sharedReservedToPtr Ω_l Ω_r h ℓ v_bor hlook hv hupd =>
    have hne : h.base ≠ id :=
      State.base_ne_of_bot_or_none hlook (by rcases hv with rfl | rfl <;> nofun) hid_r
    have hlook' : (Ω_r.erase id).lookup h = some v_bor := by
      rw [Ω_r.lookup_erase_ne_base hne, hlook]
    have hupd' : (Ω_r.erase id).update h (.ptr ℓ) = some (Ω_l.erase id) := by
      rw [Ω_r.update_erase_ne_base (.ptr ℓ) hne, hupd]; rfl
    exact StateRel.sharedReservedToPtr hlook' hv hupd'
  | @mutBorrowToPtr Ω_l Ω_r Ω₁ Ω₂ Ω₃ h_loan h_bor ℓ τ_l v₀ hloan hbor hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize =>
    have hne_loan : h_loan.base ≠ id :=
      State.base_ne_of_bot_or_none hloan nofun hid_r
    have hne_bor : h_bor.base ≠ id :=
      State.base_ne_of_bot_or_none hbor nofun hid_r
    have hloan' : (Ω_r.erase id).lookup h_loan = some (.loanMut ℓ τ_l) := by
      rw [Ω_r.lookup_erase_ne_base hne_loan, hloan]
    have hbor' : (Ω_r.erase id).lookup h_bor = some (.borrowMut ℓ v₀) := by
      rw [Ω_r.lookup_erase_ne_base hne_bor, hbor]
    have hclear₁' : (Ω_r.erase id).update h_bor .bot = some (Ω₁.erase id) := by
      rw [Ω_r.update_erase_ne_base .bot hne_bor, hclear₁]; rfl
    have hclear₂' : (Ω₁.erase id).update h_loan .bot = some (Ω₂.erase id) := by
      rw [Ω₁.update_erase_ne_base .bot hne_loan, hclear₂]; rfl
    have hnoLoanCtx' : (Ω₂.erase id).FreshLoan ℓ :=
      Ω₂.erase_freshLoan hnoLoanCtx id
    have hupd₁' : (Ω_r.erase id).update h_bor (.ptr ℓ) = some (Ω₃.erase id) := by
      rw [Ω_r.update_erase_ne_base (.ptr ℓ) hne_bor, hupd₁]; rfl
    have hupd₂' : (Ω₃.erase id).update h_loan (.loc ℓ v₀) = some (Ω_l.erase id) := by
      rw [Ω₃.update_erase_ne_base (.loc ℓ v₀) hne_loan, hupd₂]; rfl
    exact StateRel.mutBorrowToPtr hloan' hbor' hnotInShr hclear₁' hclear₂' hnoLoanCtx' hnoLoanVal hupd₁' hupd₂' hsize
  | @removeAnon Ω_r u' v' hlook hv' hnoLoc =>
    by_cases heq : Ident.unnamed u' = id
    · subst heq
      rw [State.erase_idem]
      exact StateRel.refl _
    · rw [State.erase_comm]
      have hlook' : (Ω_r.erase id) (.unnamed u') = some v' := by
        rw [Ω_r.erase_ne heq, hlook]
      exact StateRel.removeAnon hlook' hv' hnoLoc
  | @mergeLocs Ω_r Ω₁ Ω_clear h ℓ ℓ' v₀ hlook hupd hclear hno₁ hno₂ =>
    have hne : h.base ≠ id :=
      State.base_ne_of_bot_or_none hlook nofun hid_r
    have hlook' : (Ω_r.erase id).lookup h = some (.loc ℓ (.loc ℓ' v₀)) := by
      rw [Ω_r.lookup_erase_ne_base hne, hlook]
    have hupd' : (Ω_r.erase id).update h (.loc ℓ v₀) = some (Ω₁.erase id) := by
      rw [Ω_r.update_erase_ne_base (.loc ℓ v₀) hne, hupd]; rfl
    have hclear' : (Ω_r.erase id).update h v₀ = some (Ω_clear.erase id) := by
      rw [Ω_r.update_erase_ne_base v₀ hne, hclear]; rfl
    have hno₁' : ¬ (Ω_clear.erase id).containsNonPtrLoan ℓ :=
      Ω_clear.erase_not_containsNonPtrLoan hno₁ id
    have hno₂' : ¬ (Ω_clear.erase id).containsNonPtrLoan ℓ' :=
      Ω_clear.erase_not_containsNonPtrLoan hno₂ id
    rw [State.erase_substLoan]
    exact StateRel.mergeLocs hlook' hupd' hclear' hno₁' hno₂'
  | @sharedLoanToLoc Ω_l Ω_r h ℓ v₀ hlook hupd hnoBor =>
    have hne : h.base ≠ id :=
      State.base_ne_of_bot_or_none hlook nofun hid_r
    have hlook' : (Ω_r.erase id).lookup h = some (.loanShr ℓ v₀) := by
      rw [Ω_r.lookup_erase_ne_base hne, hlook]
    have hupd' : (Ω_r.erase id).update h (.loc ℓ v₀) = some (Ω_l.erase id) := by
      rw [Ω_r.update_erase_ne_base (.loc ℓ v₀) hne, hupd]; rfl
    have hnoBor' : ¬ (Ω_l.erase id).containsBorrowShrRes ℓ :=
      Ω_l.erase_not_containsBorrowShrRes hnoBor id
    exact StateRel.sharedLoanToLoc hlook' hupd' hnoBor'
  | @subst Ω_r ℓ_new ℓ_old hfresh =>
    rw [State.erase_substLoan]
    exact StateRel.subst (Ω_r.erase_freshLoan hfresh id)

theorem StateRel.erase_var_of_bot {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {x : Var} {τ : Ty} (hx_r : Ω_r (.var x) = some (.bot τ)) :
    StateRel (Ω_l.erase (.var x)) (Ω_r.erase (.var x)) :=
  hrel.erase_of_bot_or_none (Or.inl hx_r)

theorem ValStateRel.erase_var_of_bot {v_l : Val} {Ω_l : State} {v_r : Val} {Ω_r : State}
    (hrel : ValStateRel v_l Ω_l v_r Ω_r)
    {x : Var} {τ : Ty} (hx_r : Ω_r (.var x) = some (.bot τ)) :
    ValStateRel v_l (Ω_l.erase (.var x)) v_r (Ω_r.erase (.var x)) := by
  refine ⟨fun u hu_r => ?_, fun u hu_l hu_r => ?_⟩
  · have hne : Ident.unnamed u ≠ .var x := nofun
    rw [State.erase_ne _ hne] at hu_r ⊢
    exact hrel.1 u hu_r
  · have hne : Ident.unnamed u ≠ .var x := nofun
    rw [State.erase_ne _ hne] at hu_l hu_r
    have hrel_u := hrel.2 u hu_l hu_r
    have hx_u : (Ω_r.set (.unnamed u) v_r) (.var x) = some (.bot τ) := by
      rw [State.set_ne _ _ hne.symm, hx_r]
    have herase := hrel_u.erase_var_of_bot hx_u
    rwa [State.erase_set_ne _ _ hne, State.erase_set_ne _ _ hne] at herase

/-! ## Pointwise Value Refinement Relations (`ValBorToPtr`, `ValLoanToLoc`, `ValMergeLocs`) -/

/-- `ValBorToPtr ℓ₀ v_l v_r` states that `v_l` is obtained from `v_r` by replacing zero or more
    occurrences of `borrow^{s,r} ℓ₀` with `ptr ℓ₀`. -/
inductive ValBorToPtr (ℓ₀ : Loan) : Val → Val → Prop where
  | refl (v : Val) : ValBorToPtr ℓ₀ v v
  | borrowShr : ValBorToPtr ℓ₀ (.ptr ℓ₀) (.borrowShr ℓ₀)
  | borrowRes : ValBorToPtr ℓ₀ (.ptr ℓ₀) (.borrowRes ℓ₀)
  | left {v_l v_r : Val} {τ₁ : Ty} : ValBorToPtr ℓ₀ v_l v_r → ValBorToPtr ℓ₀ (.left v_l τ₁) (.left v_r τ₁)
  | right {v_l v_r : Val} {τ₀ : Ty} : ValBorToPtr ℓ₀ v_l v_r → ValBorToPtr ℓ₀ (.right v_l τ₀) (.right v_r τ₀)
  | pair {v₀_l v₀_r v₁_l v₁_r : Val} :
      ValBorToPtr ℓ₀ v₀_l v₀_r → ValBorToPtr ℓ₀ v₁_l v₁_r →
      ValBorToPtr ℓ₀ (.pair v₀_l v₁_l) (.pair v₀_r v₁_r)
  | borrowMut (ℓ : Loan) {v_l v_r : Val} :
      ValBorToPtr ℓ₀ v_l v_r → ValBorToPtr ℓ₀ (.borrowMut ℓ v_l) (.borrowMut ℓ v_r)
  | loanShr (ℓ : Loan) {v_l v_r : Val} :
      ValBorToPtr ℓ₀ v_l v_r → ValBorToPtr ℓ₀ (.loanShr ℓ v_l) (.loanShr ℓ v_r)
  | loc (ℓ : Loan) {v_l v_r : Val} :
      ValBorToPtr ℓ₀ v_l v_r → ValBorToPtr ℓ₀ (.loc ℓ v_l) (.loc ℓ v_r)

namespace ValBorToPtr

theorem sizeof_eq {ℓ₀ : Loan} {v_l v_r : Val} (hrel : ValBorToPtr ℓ₀ v_l v_r) :
    v_l.sizeof = v_r.sizeof := by
  induction hrel <;> simp_all [Val.sizeof]

theorem of_update_rel {ℓ₀ : Loan} {v_r v_l w_l w_r : Val} {vh : ValHole}
    (hlook : v_r.lookup vh = some w_r)
    (hupd : v_r.update vh w_l = some v_l)
    (hleaf : ValBorToPtr ℓ₀ w_l w_r) :
    ValBorToPtr ℓ₀ v_l v_r := by
  induction vh generalizing w_l w_r v_l with
  | here =>
    simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    exact hleaf
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair hleaf (.refl v₁))
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair (.refl v₀) hleaf)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.left hleaf)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.right hleaf)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.borrowMut ℓ hleaf)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.loanShr ℓ hleaf)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.loc ℓ hleaf)

theorem of_update {ℓ₀ : Loan} {v_r v_l v_bor : Val} {vh : ValHole}
    (hlook : v_r.lookup vh = some v_bor)
    (hbor : v_bor = .borrowShr ℓ₀ ∨ v_bor = .borrowRes ℓ₀)
    (hupd : v_r.update vh (.ptr ℓ₀) = some v_l) :
    ValBorToPtr ℓ₀ v_l v_r := by
  refine of_update_rel hlook hupd ?_
  rcases hbor with rfl | rfl
  · exact .borrowShr
  · exact .borrowRes

theorem copy {ℓ₀ : Loan} {v_l v_r v'_r : Val}
    (hrel : ValBorToPtr ℓ₀ v_l v_r) (hcopy : CopyVal v_r v'_r) :
    ∃ v'_l, CopyVal v_l v'_l ∧ ValBorToPtr ℓ₀ v'_l v'_r := by
  induction hcopy generalizing v_l with
  | scalar l =>
    cases hrel
    exact ⟨.lit l, .scalar l, .refl _⟩
  | sharedBorrow ℓ =>
    cases hrel with
    | refl _ => exact ⟨.borrowShr ℓ, .sharedBorrow ℓ, .refl _⟩
    | borrowShr => exact ⟨.ptr ℓ₀, .ptr ℓ₀, .borrowShr⟩
  | ptr ℓ =>
    cases hrel
    exact ⟨.ptr ℓ, .ptr ℓ, .refl _⟩
  | sharedLoan hsub_copy ih =>
    cases hrel with
    | refl _ => exact ⟨_, .sharedLoan hsub_copy, .refl _⟩
    | loanShr _ hsub =>
      obtain ⟨v'_l, hcopy_l, hrel_l⟩ := ih hsub
      exact ⟨v'_l, .sharedLoan hcopy_l, hrel_l⟩
  | loc hsub_copy ih =>
    cases hrel with
    | refl _ => exact ⟨_, .loc hsub_copy, .refl _⟩
    | loc _ hsub =>
      obtain ⟨v'_l, hcopy_l, hrel_l⟩ := ih hsub
      exact ⟨v'_l, .loc hcopy_l, hrel_l⟩
  | sumLeft hsub_copy ih =>
    cases hrel with
    | refl _ => exact ⟨_, .sumLeft hsub_copy, .refl _⟩
    | left hsub =>
      obtain ⟨v'_l, hcopy_l, hrel_l⟩ := ih hsub
      exact ⟨.left v'_l _, .sumLeft hcopy_l, .left hrel_l⟩
  | sumRight hsub_copy ih =>
    cases hrel with
    | refl _ => exact ⟨_, .sumRight hsub_copy, .refl _⟩
    | right hsub =>
      obtain ⟨v'_l, hcopy_l, hrel_l⟩ := ih hsub
      exact ⟨.right v'_l _, .sumRight hcopy_l, .right hrel_l⟩
  | pair hcopy₀ hcopy₁ ih₀ ih₁ =>
    cases hrel with
    | refl _ => exact ⟨_, .pair hcopy₀ hcopy₁, .refl _⟩
    | pair hsub₀ hsub₁ =>
      obtain ⟨v₀'_l, hcopy₀_l, hrel₀_l⟩ := ih₀ hsub₀
      obtain ⟨v₁'_l, hcopy₁_l, hrel₁_l⟩ := ih₁ hsub₁
      exact ⟨.pair v₀'_l v₁'_l, .pair hcopy₀_l hcopy₁_l, .pair hrel₀_l hrel₁_l⟩

theorem canMoveHLPLPlus {ℓ₀ : Loan} {v_l v_r : Val}
    (hrel : ValBorToPtr ℓ₀ v_l v_r) (hvalid : v_r.canMoveHLPLPlus = Bool.true) :
    v_l.canMoveHLPLPlus = Bool.true := by
  induction hrel with
  | refl _ => exact hvalid
  | borrowShr | borrowRes => rfl
  | left _ ih | right _ ih | borrowMut _ _ ih =>
    simpa [Val.canMoveHLPLPlus] using ih hvalid
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.canMoveHLPLPlus, Bool.and_eq_true] at hvalid ⊢
    exact ⟨ih₀ hvalid.1, ih₁ hvalid.2⟩
  | loanShr _ _ | loc _ _ =>
    simp [Val.canMoveHLPLPlus] at hvalid

theorem stripLoansAndLocs {ℓ₀ : Loan} {v_l v_r : Val}
    (hrel : ValBorToPtr ℓ₀ v_l v_r) :
    ValBorToPtr ℓ₀ v_l.stripLoansAndLocs v_r.stripLoansAndLocs := by
  induction hrel with
  | refl v => exact .refl v.stripLoansAndLocs
  | borrowShr => exact .borrowShr
  | borrowRes => exact .borrowRes
  | left h => exact .left h
  | right h => exact .right h
  | pair h₀ h₁ => exact .pair h₀ h₁
  | borrowMut ℓ h => exact .borrowMut ℓ h
  | loanShr _ _ ih => simpa [Val.stripLoansAndLocs] using ih
  | loc _ _ ih => simpa [Val.stripLoansAndLocs] using ih

theorem matchBranch {ℓ₀ : Loan} {v_l v_r : Val} {s₀ s₁ s : Stmt}
    (hrel : ValBorToPtr ℓ₀ v_l v_r) (hbranch : MatchBranch v_r s₀ s₁ s) :
    MatchBranch v_l s₀ s₁ s := by
  have hstrip := hrel.stripLoansAndLocs
  rcases hbranch with ⟨v', τ₁, hleft, rfl⟩ | ⟨v', τ₀, hright, rfl⟩
  · rw [hleft] at hstrip
    generalize h_l : v_l.stripLoansAndLocs = u_l at hstrip
    cases hstrip with
    | refl _ => exact Or.inl ⟨v', τ₁, h_l, rfl⟩
    | left _ => exact Or.inl ⟨_, τ₁, h_l, rfl⟩
  · rw [hright] at hstrip
    generalize h_l : v_l.stripLoansAndLocs = u_l at hstrip
    cases hstrip with
    | refl _ => exact Or.inr ⟨v', τ₀, h_l, rfl⟩
    | right _ => exact Or.inr ⟨_, τ₀, h_l, rfl⟩

/-- Updating hole `h` in `Ω_r` from `v_r` to `v_l` when `ValBorToPtr ℓ₀ v_l v_r` yields `StateRel Ω_l Ω_r`. -/
theorem stateRel_of_update {ℓ₀ : Loan} {v_l v_r : Val} (hrel : ValBorToPtr ℓ₀ v_l v_r)
    {Ω_l Ω_r : State} {h : Hole}
    (hlook : Ω_r.lookup h = some v_r) (hupd : Ω_r.update h v_l = some Ω_l) :
    StateRel Ω_l Ω_r := by
  induction hrel generalizing Ω_l Ω_r h with
  | refl v =>
    have hself := Ω_r.update_self_of_lookup hlook
    rw [hself] at hupd
    cases hupd
    exact StateRel.refl _
  | borrowShr =>
    exact StateRel.sharedReservedToPtr hlook (Or.inl rfl) hupd
  | borrowRes =>
    exact StateRel.sharedReservedToPtr hlook (Or.inr rfl) hupd
  | @left w_l w_r τ₁ _ ih =>
    have hlook' : Ω_r.lookup (.step h .left) = some w_r := by simp [State.lookup, hlook]
    have hupd' : Ω_r.update (.step h .left) w_l = some Ω_l := by simp [State.update, hlook, hupd]
    exact ih hlook' hupd'
  | @right w_l w_r τ₀ _ ih =>
    have hlook' : Ω_r.lookup (.step h .right) = some w_r := by simp [State.lookup, hlook]
    have hupd' : Ω_r.update (.step h .right) w_l = some Ω_l := by simp [State.update, hlook, hupd]
    exact ih hlook' hupd'
  | @borrowMut ℓ w_l w_r _ ih =>
    have hlook' : Ω_r.lookup (.step h .borrowMut) = some w_r := by simp [State.lookup, hlook]
    have hupd' : Ω_r.update (.step h .borrowMut) w_l = some Ω_l := by simp [State.update, hlook, hupd]
    exact ih hlook' hupd'
  | @loanShr ℓ w_l w_r _ ih =>
    have hlook' : Ω_r.lookup (.step h .loanShr) = some w_r := by simp [State.lookup, hlook]
    have hupd' : Ω_r.update (.step h .loanShr) w_l = some Ω_l := by simp [State.update, hlook, hupd]
    exact ih hlook' hupd'
  | @loc ℓ w_l w_r _ ih =>
    have hlook' : Ω_r.lookup (.step h .loc) = some w_r := by simp [State.lookup, hlook]
    have hupd' : Ω_r.update (.step h .loc) w_l = some Ω_l := by simp [State.update, hlook, hupd]
    exact ih hlook' hupd'
  | @pair v₀_l v₀_r v₁_l v₁_r _ _ ih₀ ih₁ =>
    obtain ⟨Ω_mid, hupd_mid, hlook_mid⟩ := Ω_r.update_lookup_self hlook (.pair v₀_l v₁_r)
    have hlook₀ : Ω_r.lookup (.step h .fst) = some v₀_r := by simp [State.lookup, hlook]
    have hupd₀ : Ω_r.update (.step h .fst) v₀_l = some Ω_mid := by
      simp [State.update, hlook, hupd_mid]
    have hlook₁ : Ω_mid.lookup (.step h .snd) = some v₁_r := by simp [State.lookup, hlook_mid]
    have hupd₁ : Ω_mid.update (.step h .snd) v₁_l = some Ω_l := by
      simp [State.update, hlook_mid, Ω_r.update_idem hupd_mid, hupd]
    exact StateRel.trans (ih₁ hlook₁ hupd₁) (ih₀ hlook₀ hupd₀)

end ValBorToPtr

/-- `ValLoanToLoc ℓ₀ v₀ v_l v_r` states that `v_l` is obtained from `v_r` by replacing zero or more
    occurrences of `loan^s ℓ₀ v₀` with `loc ℓ₀ v₀`. -/
inductive ValLoanToLoc (ℓ₀ : Loan) (v₀ : Val) : Val → Val → Prop where
  | refl (v : Val) : ValLoanToLoc ℓ₀ v₀ v v
  | loanToLoc : ValLoanToLoc ℓ₀ v₀ (.loc ℓ₀ v₀) (.loanShr ℓ₀ v₀)
  | left {v_l v_r : Val} {τ₁ : Ty} : ValLoanToLoc ℓ₀ v₀ v_l v_r → ValLoanToLoc ℓ₀ v₀ (.left v_l τ₁) (.left v_r τ₁)
  | right {v_l v_r : Val} {τ₀ : Ty} : ValLoanToLoc ℓ₀ v₀ v_l v_r → ValLoanToLoc ℓ₀ v₀ (.right v_l τ₀) (.right v_r τ₀)
  | pair {v₀_l v₀_r v₁_l v₁_r : Val} :
      ValLoanToLoc ℓ₀ v₀ v₀_l v₀_r → ValLoanToLoc ℓ₀ v₀ v₁_l v₁_r →
      ValLoanToLoc ℓ₀ v₀ (.pair v₀_l v₁_l) (.pair v₀_r v₁_r)
  | borrowMut (ℓ : Loan) {v_l v_r : Val} :
      ValLoanToLoc ℓ₀ v₀ v_l v_r → ValLoanToLoc ℓ₀ v₀ (.borrowMut ℓ v_l) (.borrowMut ℓ v_r)
  | loanShr (ℓ : Loan) {v_l v_r : Val} :
      ValLoanToLoc ℓ₀ v₀ v_l v_r → ValLoanToLoc ℓ₀ v₀ (.loanShr ℓ v_l) (.loanShr ℓ v_r)
  | loc (ℓ : Loan) {v_l v_r : Val} :
      ValLoanToLoc ℓ₀ v₀ v_l v_r → ValLoanToLoc ℓ₀ v₀ (.loc ℓ v_l) (.loc ℓ v_r)

namespace ValLoanToLoc

theorem sizeof_eq {ℓ₀ : Loan} {v₀ v_l v_r : Val} (hrel : ValLoanToLoc ℓ₀ v₀ v_l v_r) :
    v_l.sizeof = v_r.sizeof := by
  induction hrel <;> simp_all [Val.sizeof]

theorem of_update_rel {ℓ₀ : Loan} {v₀ v_r v_l w_l w_r : Val} {vh : ValHole}
    (hlook : v_r.lookup vh = some w_r)
    (hupd : v_r.update vh w_l = some v_l)
    (hleaf : ValLoanToLoc ℓ₀ v₀ w_l w_r) :
    ValLoanToLoc ℓ₀ v₀ v_l v_r := by
  induction vh generalizing w_r w_l v_l with
  | here =>
    simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    exact hleaf
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair hleaf (.refl u₁))
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair (.refl u₀) hleaf)
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.left hleaf)
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.right hleaf)
    · split at hlook <;> try contradiction
      rename_i ℓ u₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.borrowMut ℓ hleaf)
    · split at hlook <;> try contradiction
      rename_i ℓ u₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.loanShr ℓ hleaf)
    · split at hlook <;> try contradiction
      rename_i ℓ u₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.loc ℓ hleaf)

theorem of_update {ℓ₀ : Loan} {v₀ v_r v_l : Val} {vh : ValHole}
    (hlook : v_r.lookup vh = some (.loanShr ℓ₀ v₀))
    (hupd : v_r.update vh (.loc ℓ₀ v₀) = some v_l) :
    ValLoanToLoc ℓ₀ v₀ v_l v_r :=
  of_update_rel hlook hupd .loanToLoc

theorem copy {ℓ₀ : Loan} {v₀ v_l v_r v'_r : Val}
    (hrel : ValLoanToLoc ℓ₀ v₀ v_l v_r) (hcopy : CopyVal v_r v'_r) :
    CopyVal v_l v'_r := by
  induction hcopy generalizing v_l with
  | scalar l => cases hrel; exact .scalar l
  | sharedBorrow ℓ => cases hrel; exact .sharedBorrow ℓ
  | ptr ℓ => cases hrel; exact .ptr ℓ
  | sharedLoan hsub_copy ih =>
    cases hrel with
    | refl _ => exact .sharedLoan hsub_copy
    | loanToLoc => exact .loc hsub_copy
    | loanShr _ hsub => exact .sharedLoan (ih hsub)
  | loc hsub_copy ih =>
    cases hrel with
    | refl _ => exact .loc hsub_copy
    | loc _ hsub => exact .loc (ih hsub)
  | sumLeft hsub_copy ih =>
    cases hrel with
    | refl _ => exact .sumLeft hsub_copy
    | left hsub => exact .sumLeft (ih hsub)
  | sumRight hsub_copy ih =>
    cases hrel with
    | refl _ => exact .sumRight hsub_copy
    | right hsub => exact .sumRight (ih hsub)
  | pair hcopy₀ hcopy₁ ih₀ ih₁ =>
    cases hrel with
    | refl _ => exact .pair hcopy₀ hcopy₁
    | pair hsub₀ hsub₁ => exact .pair (ih₀ hsub₀) (ih₁ hsub₁)

theorem stripLoansAndLocs {ℓ₀ : Loan} {v₀ v_l v_r : Val}
    (hrel : ValLoanToLoc ℓ₀ v₀ v_l v_r) :
    ValLoanToLoc ℓ₀ v₀ v_l.stripLoansAndLocs v_r.stripLoansAndLocs := by
  induction hrel with
  | refl v => exact .refl v.stripLoansAndLocs
  | loanToLoc => simpa [Val.stripLoansAndLocs] using .refl v₀.stripLoansAndLocs
  | left h => exact .left h
  | right h => exact .right h
  | pair h₀ h₁ => exact .pair h₀ h₁
  | borrowMut ℓ h => exact .borrowMut ℓ h
  | loanShr _ _ ih => simpa [Val.stripLoansAndLocs] using ih
  | loc _ _ ih => simpa [Val.stripLoansAndLocs] using ih

theorem matchBranch {ℓ₀ : Loan} {v₀ v_l v_r : Val} {s₀ s₁ s : Stmt}
    (hrel : ValLoanToLoc ℓ₀ v₀ v_l v_r) (hbranch : MatchBranch v_r s₀ s₁ s) :
    MatchBranch v_l s₀ s₁ s := by
  have hstrip := hrel.stripLoansAndLocs
  rcases hbranch with ⟨v', τ₁, hleft, rfl⟩ | ⟨v', τ₀, hright, rfl⟩
  · rw [hleft] at hstrip
    generalize h_l : v_l.stripLoansAndLocs = u_l at hstrip
    cases hstrip with
    | refl _ => exact Or.inl ⟨v', τ₁, h_l, rfl⟩
    | left _ => exact Or.inl ⟨_, τ₁, h_l, rfl⟩
  · rw [hright] at hstrip
    generalize h_l : v_l.stripLoansAndLocs = u_l at hstrip
    cases hstrip with
    | refl _ => exact Or.inr ⟨v', τ₀, h_l, rfl⟩
    | right _ => exact Or.inr ⟨_, τ₀, h_l, rfl⟩

end ValLoanToLoc

/-- `ValMergeLocs ℓ ℓ' v₀ v_l v_r` states that `v_l` is `[ℓ / ℓ'] v_r` except that zero or more
    occurrences of `loc ℓ (loc ℓ' v₀)` in `v_r` are collapsed to `[ℓ / ℓ'](loc ℓ v₀)` in `v_l`. -/
inductive ValMergeLocs (ℓ ℓ' : Loan) (v₀ : Val) : Val → Val → Prop where
  | subst (v : Val) : ValMergeLocs ℓ ℓ' v₀ (v.substLoan ℓ ℓ') v
  | merge : ValMergeLocs ℓ ℓ' v₀ ((Val.loc ℓ v₀).substLoan ℓ ℓ') (.loc ℓ (.loc ℓ' v₀))
  | left {v_l v_r : Val} {τ₁ : Ty} : ValMergeLocs ℓ ℓ' v₀ v_l v_r → ValMergeLocs ℓ ℓ' v₀ (.left v_l τ₁) (.left v_r τ₁)
  | right {v_l v_r : Val} {τ₀ : Ty} : ValMergeLocs ℓ ℓ' v₀ v_l v_r → ValMergeLocs ℓ ℓ' v₀ (.right v_l τ₀) (.right v_r τ₀)
  | pair {v₀_l v₀_r v₁_l v₁_r : Val} :
      ValMergeLocs ℓ ℓ' v₀ v₀_l v₀_r → ValMergeLocs ℓ ℓ' v₀ v₁_l v₁_r →
      ValMergeLocs ℓ ℓ' v₀ (.pair v₀_l v₁_l) (.pair v₀_r v₁_r)
  | borrowMut (ℓ₁ : Loan) {v_l v_r : Val} :
      ValMergeLocs ℓ ℓ' v₀ v_l v_r →
      ValMergeLocs ℓ ℓ' v₀ (.borrowMut (if ℓ₁ == ℓ' then ℓ else ℓ₁) v_l) (.borrowMut ℓ₁ v_r)
  | loanShr (ℓ₁ : Loan) {v_l v_r : Val} :
      ValMergeLocs ℓ ℓ' v₀ v_l v_r →
      ValMergeLocs ℓ ℓ' v₀ (.loanShr (if ℓ₁ == ℓ' then ℓ else ℓ₁) v_l) (.loanShr ℓ₁ v_r)
  | loc (ℓ₁ : Loan) {v_l v_r : Val} :
      ValMergeLocs ℓ ℓ' v₀ v_l v_r →
      ValMergeLocs ℓ ℓ' v₀ (.loc (if ℓ₁ == ℓ' then ℓ else ℓ₁) v_l) (.loc ℓ₁ v_r)

namespace ValMergeLocs

theorem sizeof_eq {ℓ ℓ' : Loan} {v₀ v_l v_r : Val} (hrel : ValMergeLocs ℓ ℓ' v₀ v_l v_r) :
    v_l.sizeof = v_r.sizeof := by
  induction hrel <;> simp_all [Val.sizeof]

theorem of_update_rel {ℓ ℓ' : Loan} {v₀ v_r v₁ w_l w_r : Val} {vh : ValHole}
    (hlook : v_r.lookup vh = some w_r)
    (hupd : v_r.update vh w_l = some v₁)
    (hleaf : ValMergeLocs ℓ ℓ' v₀ (w_l.substLoan ℓ ℓ') w_r) :
    ValMergeLocs ℓ ℓ' v₀ (v₁.substLoan ℓ ℓ') v_r := by
  induction vh generalizing w_r w_l v₁ with
  | here =>
    simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    exact hleaf
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair hleaf (.subst u₁))
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair (.subst u₀) hleaf)
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.left hleaf)
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.right hleaf)
    · split at hlook <;> try contradiction
      rename_i ℓ₁ u₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.borrowMut ℓ₁ hleaf)
    · split at hlook <;> try contradiction
      rename_i ℓ₁ u₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.loanShr ℓ₁ hleaf)
    · split at hlook <;> try contradiction
      rename_i ℓ₁ u₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.loc ℓ₁ hleaf)

theorem of_update {ℓ ℓ' : Loan} {v₀ v_r v₁ : Val} {vh : ValHole}
    (hlook : v_r.lookup vh = some (.loc ℓ (.loc ℓ' v₀)))
    (hupd : v_r.update vh (.loc ℓ v₀) = some v₁) :
    ValMergeLocs ℓ ℓ' v₀ (v₁.substLoan ℓ ℓ') v_r :=
  of_update_rel hlook hupd .merge

theorem copy {ℓ ℓ' : Loan} {v₀ v_l v_r v'_r : Val}
    (hrel : ValMergeLocs ℓ ℓ' v₀ v_l v_r) (hcopy : CopyVal v_r v'_r) :
    CopyVal v_l (v'_r.substLoan ℓ ℓ') := by
  induction hcopy generalizing v_l with
  | scalar l => cases hrel; exact .scalar l
  | sharedBorrow ℓ₁ => cases hrel; exact .sharedBorrow _
  | ptr ℓ₁ => cases hrel; exact .ptr _
  | sharedLoan hsub_copy ih =>
    cases hrel with
    | subst _ => exact .sharedLoan (hsub_copy.substLoan ℓ ℓ')
    | loanShr _ hsub => exact .sharedLoan (ih hsub)
  | loc hsub_copy ih =>
    cases hrel with
    | subst _ => exact .loc (hsub_copy.substLoan ℓ ℓ')
    | merge =>
      cases hsub_copy with
      | loc hsub_copy' =>
        simpa [Val.substLoan] using CopyVal.loc (hsub_copy'.substLoan ℓ ℓ')
    | loc _ hsub => exact .loc (ih hsub)
  | sumLeft hsub_copy ih =>
    cases hrel with
    | subst _ => exact .sumLeft (hsub_copy.substLoan ℓ ℓ')
    | left hsub => exact .sumLeft (ih hsub)
  | sumRight hsub_copy ih =>
    cases hrel with
    | subst _ => exact .sumRight (hsub_copy.substLoan ℓ ℓ')
    | right hsub => exact .sumRight (ih hsub)
  | pair hcopy₀ hcopy₁ ih₀ ih₁ =>
    cases hrel with
    | subst _ => exact .pair (hcopy₀.substLoan ℓ ℓ') (hcopy₁.substLoan ℓ ℓ')
    | pair hsub₀ hsub₁ => exact .pair (ih₀ hsub₀) (ih₁ hsub₁)

theorem stripLoansAndLocs {ℓ ℓ' : Loan} {v₀ v_l v_r : Val}
    (hrel : ValMergeLocs ℓ ℓ' v₀ v_l v_r) :
    ValMergeLocs ℓ ℓ' v₀ v_l.stripLoansAndLocs v_r.stripLoansAndLocs := by
  induction hrel with
  | subst v =>
    rw [Val.stripLoansAndLocs_substLoan]
    exact .subst v.stripLoansAndLocs
  | merge =>
    simpa [Val.stripLoansAndLocs, Val.substLoan, Val.stripLoansAndLocs_substLoan] using
      ValMergeLocs.subst v₀.stripLoansAndLocs
  | left h => exact .left h
  | right h => exact .right h
  | pair h₀ h₁ => exact .pair h₀ h₁
  | borrowMut ℓ₁ h => exact .borrowMut ℓ₁ h
  | loanShr _ _ ih => simpa [Val.stripLoansAndLocs] using ih
  | loc _ _ ih => simpa [Val.stripLoansAndLocs] using ih

theorem matchBranch {ℓ ℓ' : Loan} {v₀ v_l v_r : Val} {s₀ s₁ s : Stmt}
    (hrel : ValMergeLocs ℓ ℓ' v₀ v_l v_r) (hbranch : MatchBranch v_r s₀ s₁ s) :
    MatchBranch v_l s₀ s₁ s := by
  have hstrip := hrel.stripLoansAndLocs
  rcases hbranch with ⟨v', τ₁, hleft, rfl⟩ | ⟨v', τ₀, hright, rfl⟩
  · rw [hleft] at hstrip
    generalize h_l : v_l.stripLoansAndLocs = u_l at hstrip
    cases hstrip with
    | subst _ => exact Or.inl ⟨v'.substLoan ℓ ℓ', τ₁, h_l, rfl⟩
    | left _ => exact Or.inl ⟨_, τ₁, h_l, rfl⟩
  · rw [hright] at hstrip
    generalize h_l : v_l.stripLoansAndLocs = u_l at hstrip
    cases hstrip with
    | subst _ => exact Or.inr ⟨v'.substLoan ℓ ℓ', τ₀, h_l, rfl⟩
    | right _ => exact Or.inr ⟨_, τ₀, h_l, rfl⟩

end ValMergeLocs

/-! ## Loan Substitution and Anonymous-Variable Erasure Preservation for `Reorg` -/

theorem Loan.subst_beq_eq {ℓ ℓ₁ ℓ_new ℓ_old : Loan}
    (hne₁ : (ℓ_new == ℓ₁) = Bool.false) (hne : (ℓ_new == ℓ) = Bool.false) :
    ((if ℓ == ℓ_old then ℓ_new else ℓ) == (if ℓ₁ == ℓ_old then ℓ_new else ℓ₁)) = (ℓ == ℓ₁) := by
  cases h₁ : ℓ == ℓ_old <;> cases h₂ : ℓ₁ == ℓ_old
  · simp
  · have e₂ : ℓ₁ = ℓ_old := LawfulBEq.eq_of_beq h₂
    have h12 : (ℓ == ℓ₁) = Bool.false := by rw [e₂, h₁]
    have hnew : (ℓ == ℓ_new) = Bool.false := by
      cases hbeq : ℓ == ℓ_new
      · rfl
      · have e : ℓ_new = ℓ := (LawfulBEq.eq_of_beq hbeq).symm
        rw [beq_iff_eq.mpr e] at hne; contradiction
    simp [hnew, h12]
  · have e₁ : ℓ = ℓ_old := LawfulBEq.eq_of_beq h₁
    have h12 : (ℓ == ℓ₁) = Bool.false := by
      cases hbeq : ℓ == ℓ₁
      · rfl
      · have e : ℓ₁ = ℓ_old := (LawfulBEq.eq_of_beq hbeq).symm.trans e₁
        rw [beq_iff_eq.mpr e] at h₂; contradiction
    simp [hne₁, h12]
  · have e₁ : ℓ = ℓ_old := LawfulBEq.eq_of_beq h₁
    have e₂ : ℓ₁ = ℓ_old := LawfulBEq.eq_of_beq h₂
    simp [e₁, e₂]

namespace Val

theorem containsLoan_substLoan_eq {v : Val} {ℓ ℓ_new ℓ_old : Loan}
    (hno : v.containsLoan ℓ_new = Bool.false) (hne : (ℓ_new == ℓ) = Bool.false) :
    (v.substLoan ℓ_new ℓ_old).containsLoan (if ℓ == ℓ_old then ℓ_new else ℓ) =
      v.containsLoan ℓ := by
  induction v with
  | lit _ | bot _ => rfl
  | loanMut ℓ₁ _ | borrowShr ℓ₁ | borrowRes ℓ₁ | ptr ℓ₁ =>
    simp only [containsLoan] at hno
    simp only [substLoan, containsLoan]
    exact Loan.subst_beq_eq hno hne
  | left v _ ih | right v _ ih =>
    simp only [containsLoan] at hno
    simp only [substLoan, containsLoan]
    exact ih hno
  | borrowMut ℓ₁ v ih | loanShr ℓ₁ v ih | loc ℓ₁ v ih =>
    simp only [containsLoan, Bool.or_eq_false_iff] at hno
    simp only [substLoan, containsLoan, Loan.subst_beq_eq hno.1 hne, ih hno.2]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [containsLoan, Bool.or_eq_false_iff] at hno
    simp only [substLoan, containsLoan, ih₀ hno.1, ih₁ hno.2]

theorem containsBorrowShrRes_substLoan_eq {v : Val} {ℓ ℓ_new ℓ_old : Loan}
    (hno : v.containsLoan ℓ_new = Bool.false) (hne : (ℓ_new == ℓ) = Bool.false) :
    (v.substLoan ℓ_new ℓ_old).containsBorrowShrRes (if ℓ == ℓ_old then ℓ_new else ℓ) =
      v.containsBorrowShrRes ℓ := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | ptr _ => rfl
  | borrowShr ℓ₁ | borrowRes ℓ₁ =>
    simp only [containsLoan] at hno
    simp only [substLoan, containsBorrowShrRes]
    exact Loan.subst_beq_eq hno hne
  | left v _ ih | right v _ ih =>
    simp only [containsLoan] at hno
    simp only [substLoan, containsBorrowShrRes]
    exact ih hno
  | borrowMut ℓ₁ v ih | loanShr ℓ₁ v ih | loc ℓ₁ v ih =>
    simp only [containsLoan, Bool.or_eq_false_iff] at hno
    simp only [substLoan, containsBorrowShrRes]
    exact ih hno.2
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [containsLoan, Bool.or_eq_false_iff] at hno
    simp only [substLoan, containsBorrowShrRes, ih₀ hno.1, ih₁ hno.2]

theorem containsPtr_substLoan_eq {v : Val} {ℓ ℓ_new ℓ_old : Loan}
    (hno : v.containsLoan ℓ_new = Bool.false) (hne : (ℓ_new == ℓ) = Bool.false) :
    (v.substLoan ℓ_new ℓ_old).containsPtr (if ℓ == ℓ_old then ℓ_new else ℓ) =
      v.containsPtr ℓ := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ => rfl
  | ptr ℓ₁ =>
    simp only [containsLoan] at hno
    simp only [substLoan, containsPtr]
    exact Loan.subst_beq_eq hno hne
  | left v _ ih | right v _ ih =>
    simp only [containsLoan] at hno
    simp only [substLoan, containsPtr]
    exact ih hno
  | borrowMut ℓ₁ v ih | loanShr ℓ₁ v ih | loc ℓ₁ v ih =>
    simp only [containsLoan, Bool.or_eq_false_iff] at hno
    simp only [substLoan, containsPtr]
    exact ih hno.2
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [containsLoan, Bool.or_eq_false_iff] at hno
    simp only [substLoan, containsPtr, ih₀ hno.1, ih₁ hno.2]

theorem containsNonPtrLoan_substLoan_eq {v : Val} {ℓ ℓ_new ℓ_old : Loan}
    (hno : v.containsLoan ℓ_new = Bool.false) (hne : (ℓ_new == ℓ) = Bool.false) :
    (v.substLoan ℓ_new ℓ_old).containsNonPtrLoan (if ℓ == ℓ_old then ℓ_new else ℓ) =
      v.containsNonPtrLoan ℓ := by
  induction v with
  | lit _ | bot _ | ptr _ => rfl
  | loanMut ℓ₁ _ | borrowShr ℓ₁ | borrowRes ℓ₁ =>
    simp only [containsLoan] at hno
    simp only [substLoan, containsNonPtrLoan]
    exact Loan.subst_beq_eq hno hne
  | left v _ ih | right v _ ih =>
    simp only [containsLoan] at hno
    simp only [substLoan, containsNonPtrLoan]
    exact ih hno
  | borrowMut ℓ₁ v ih | loanShr ℓ₁ v ih | loc ℓ₁ v ih =>
    simp only [containsLoan, Bool.or_eq_false_iff] at hno
    simp only [substLoan, containsNonPtrLoan, Loan.subst_beq_eq hno.1 hne, ih hno.2]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [containsLoan, Bool.or_eq_false_iff] at hno
    simp only [substLoan, containsNonPtrLoan, ih₀ hno.1, ih₁ hno.2]

end Val

namespace State

theorem freshLoan_substLoan_of_freshLoan {Ω : State} {ℓ ℓ_new : Loan} (ℓ_old : Loan)
    (hfresh_new : Ω.FreshLoan ℓ_new) (hne : (ℓ_new == ℓ) = Bool.false)
    (hfresh : Ω.FreshLoan ℓ) :
    (Ω.substLoan ℓ_new ℓ_old).FreshLoan (if ℓ == ℓ_old then ℓ_new else ℓ) := by
  rintro ⟨id, w, hlook, hcon⟩
  simp only [substLoan_apply, Option.map_eq_some_iff] at hlook
  rcases hlook with ⟨v, hv, rfl⟩
  have hno := Ω.lookup_not_containsLoan hfresh_new (h := .id id) hv
  rw [Val.containsLoan_substLoan_eq hno hne] at hcon
  exact hfresh ⟨id, v, hv, hcon⟩

theorem not_containsBorrowShrRes_substLoan_of_freshLoan {Ω : State} {ℓ ℓ_new : Loan} (ℓ_old : Loan)
    (hfresh_new : Ω.FreshLoan ℓ_new) (hne : (ℓ_new == ℓ) = Bool.false)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) :
    ¬ (Ω.substLoan ℓ_new ℓ_old).containsBorrowShrRes (if ℓ == ℓ_old then ℓ_new else ℓ) := by
  rintro ⟨id, w, hlook, hcon⟩
  simp only [substLoan_apply, Option.map_eq_some_iff] at hlook
  rcases hlook with ⟨v, hv, rfl⟩
  have hno := Ω.lookup_not_containsLoan hfresh_new (h := .id id) hv
  rw [Val.containsBorrowShrRes_substLoan_eq hno hne] at hcon
  exact hnoBor ⟨id, v, hv, hcon⟩

theorem not_containsPtr_substLoan_of_freshLoan {Ω : State} {ℓ ℓ_new : Loan} (ℓ_old : Loan)
    (hfresh_new : Ω.FreshLoan ℓ_new) (hne : (ℓ_new == ℓ) = Bool.false)
    (hnoPtr : ¬ Ω.containsPtr ℓ) :
    ¬ (Ω.substLoan ℓ_new ℓ_old).containsPtr (if ℓ == ℓ_old then ℓ_new else ℓ) := by
  rintro ⟨id, w, hlook, hcon⟩
  simp only [substLoan_apply, Option.map_eq_some_iff] at hlook
  rcases hlook with ⟨v, hv, rfl⟩
  have hno := Ω.lookup_not_containsLoan hfresh_new (h := .id id) hv
  rw [Val.containsPtr_substLoan_eq hno hne] at hcon
  exact hnoPtr ⟨id, v, hv, hcon⟩

end State

theorem Val.not_containsNonPtrLoan_of_isHLPL_not_containsLoc {v : Val}
    (hv : v.isHLPL = Bool.true) (hnoLoc : v.containsLoc = Bool.false) (ℓ : Loan) :
    v.containsNonPtrLoan ℓ = Bool.false := by
  induction v <;> simp_all [Val.isHLPL, Val.containsLoc, Val.containsNonPtrLoan]

theorem Val.lookup_not_containsNonPtrLoan {v u : Val} {ℓ₀ : Loan}
    (hv : v.containsNonPtrLoan ℓ₀ = Bool.false)
    {vh : ValHole} (hlook : v.lookup vh = some u) :
    u.containsNonPtrLoan ℓ₀ = Bool.false := by
  induction vh generalizing u with
  | here => simp [Val.lookup] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    all_goals
      split at hlook <;> try contradiction
      rename_i hprev
      have hp := ih hprev
      cases hlook
      simp [Val.containsNonPtrLoan] at hp
      try exact hp
      try exact hp.1
      try exact hp.2

theorem Val.lookup_not_containsLoc {v u : Val} (hv : v.containsLoc = Bool.false)
    {vh : ValHole} (hlook : v.lookup vh = some u) : u.containsLoc = Bool.false := by
  induction vh generalizing u with
  | here => simp [Val.lookup] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    all_goals
      split at hlook <;> try contradiction
      rename_i hprev
      have hp := ih hprev
      cases hlook
      simp [Val.containsLoc] at hp
      try exact hp
      try exact hp.1
      try exact hp.2

theorem Val.update_not_containsLoc {v v' w : Val} (hv : v.containsLoc = Bool.false)
    (hw : w.containsLoc = Bool.false) {vh : ValHole} (hupd : v.update vh w = some v') :
    v'.containsLoc = Bool.false := by
  induction vh generalizing w v' with
  | here => simp [Val.update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.lookup_not_containsLoc hv hpair
      simp [Val.containsLoc] at hp
      exact ih (by simp [Val.containsLoc, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.lookup_not_containsLoc hv hpair
      simp [Val.containsLoc] at hp
      exact ih (by simp [Val.containsLoc, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsLoc, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsLoc, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsLoc, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsLoc, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloc
      have hl := Val.lookup_not_containsLoc hv hloc
      simp [Val.containsLoc] at hl

theorem Hole.base_ne_of_lookup_containsNonPtrLoan {Ω : State} {id : Ident} {v_id : Val}
    (hid : Ω id = some v_id) (hnoLoan : ∀ ℓ, v_id.containsNonPtrLoan ℓ = Bool.false)
    {h : Hole} {w : Val} (ℓ : Loan)
    (hlook : Ω.lookup h = some w) (hw : w.containsNonPtrLoan ℓ = Bool.true) :
    h.base ≠ id := by
  intro heq
  obtain ⟨vh, h_eq⟩ := Hole.exists_id_append h
  rw [heq] at h_eq
  have hid' : Ω.lookup (.id id) = some v_id := hid
  rw [h_eq, State.lookup_append hid' vh] at hlook
  have hno := Val.lookup_not_containsNonPtrLoan (hnoLoan ℓ) hlook
  rw [hno] at hw
  contradiction

/-- Reorganization never introduces new loan identifiers. -/
theorem Reorg.preserves_freshLoan {m : LangMode} {Ω Ω' : State} {ℓ₀ : Loan}
    (hfresh : Ω.FreshLoan ℓ₀) (hreorg : Reorg m Ω Ω') :
    Ω'.FreshLoan ℓ₀ := by
  induction hreorg with
  | endMutBorrow _ _ hbor _ _ hupd₁ hupd₂ _ =>
    have hno := State.lookup_not_containsLoan hfresh hbor
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    have hf₁ := State.update_freshLoan hfresh rfl hupd₁
    exact State.update_freshLoan hf₁ hno.2 hupd₂
  | endSharedReservedBorrow _ _ _ _ _ hupd =>
    exact State.update_freshLoan hfresh rfl hupd
  | endSharedLoan _ hlook _ _ hupd =>
    have hno := State.lookup_not_containsLoan hfresh hlook
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact State.update_freshLoan hfresh hno.2 hupd
  | activateReserved _ hloan _ _ _ _ _ _ hupd₁ hupd₂ _ =>
    have hno := State.lookup_not_containsLoan hfresh hloan
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    have hf₁ := State.update_freshLoan hfresh (by simp [Val.containsLoan, hno.1, hno.2]) hupd₁
    exact State.update_freshLoan hf₁ (by simp [Val.containsLoan, hno.1]) hupd₂
  | endPointer _ _ hupd =>
    exact State.update_freshLoan hfresh rfl hupd
  | endLoc _ hlook _ _ hupd =>
    have hno := State.lookup_not_containsLoan hfresh hlook
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact State.update_freshLoan hfresh hno.2 hupd
  | sharedLoanToLoc _ hlook _ hupd =>
    have hno := State.lookup_not_containsLoan hfresh hlook
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact State.update_freshLoan hfresh (by simp [Val.containsLoan, hno.1, hno.2]) hupd
  | seq _ _ ih₁ ih₂ =>
    exact ih₂ (ih₁ hfresh)
  | none _ =>
    exact hfresh

/-- `Reorg .hlplPlus` commutes with `State.substLoan ℓ_new ℓ_old` when `ℓ_new` is fresh in `Ω`. -/
theorem Reorg.substLoan_of_freshLoan {Ω Ω' : State} {ℓ_new ℓ_old : Loan}
    (hfresh : Ω.FreshLoan ℓ_new) (hreorg : Reorg .hlplPlus Ω Ω') :
    Reorg .hlplPlus (Ω.substLoan ℓ_new ℓ_old) (Ω'.substLoan ℓ_new ℓ_old) := by
  induction hreorg with
  | @endMutBorrow Ω₀ _ _ h_loan h_bor ℓ τ v hm hloan hbor hnotInBor hvalid hupd₁ hupd₂ hsize =>
    have hloan' : (Ω₀.substLoan ℓ_new ℓ_old).lookup h_loan =
        some (.loanMut (if ℓ == ℓ_old then ℓ_new else ℓ) τ) := by
      rw [State.lookup_substLoan, hloan]; rfl
    have hbor' : (Ω₀.substLoan ℓ_new ℓ_old).lookup h_bor =
        some (.borrowMut (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)) := by
      rw [State.lookup_substLoan, hbor]; rfl
    have hvalid' := (Val.canEndMutBor_substLoan v ℓ_new ℓ_old).trans hvalid
    have hupd₁' := State.update_substLoan hupd₁ ℓ_new ℓ_old
    have hupd₂' := State.update_substLoan hupd₂ ℓ_new ℓ_old
    exact .endMutBorrow hm hloan' hbor' hnotInBor hvalid' hupd₁' hupd₂'
      (by rw [Val.sizeof_substLoan, hsize])
  | @endSharedReservedBorrow Ω₀ _ h_bor h_loan ℓ v v_loan hm hlook hv hnotInBor hloan hupd =>
    have hloan' : (Ω₀.substLoan ℓ_new ℓ_old).lookup h_loan =
        some (.loanShr (if ℓ == ℓ_old then ℓ_new else ℓ) (v_loan.substLoan ℓ_new ℓ_old)) := by
      rw [State.lookup_substLoan, hloan]; rfl
    have hupd' := State.update_substLoan hupd ℓ_new ℓ_old
    rcases hv with rfl | rfl
    · have hlook' : (Ω₀.substLoan ℓ_new ℓ_old).lookup h_bor =
          some (.borrowShr (if ℓ == ℓ_old then ℓ_new else ℓ)) := by
        rw [State.lookup_substLoan, hlook]; rfl
      exact .endSharedReservedBorrow hm hlook' (Or.inl rfl) hnotInBor hloan' hupd'
    · have hlook' : (Ω₀.substLoan ℓ_new ℓ_old).lookup h_bor =
          some (.borrowRes (if ℓ == ℓ_old then ℓ_new else ℓ)) := by
        rw [State.lookup_substLoan, hlook]; rfl
      exact .endSharedReservedBorrow hm hlook' (Or.inr rfl) hnotInBor hloan' hupd'
  | @endSharedLoan Ω₀ _ h_loan ℓ v hm hlook hnoBor hnoPtr hupd =>
    have hne : (ℓ_new == ℓ) = Bool.false := by
      have hno := Ω₀.lookup_not_containsLoan hfresh hlook
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
      exact hno.1
    have hlook' : (Ω₀.substLoan ℓ_new ℓ_old).lookup h_loan =
        some (.loanShr (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)) := by
      rw [State.lookup_substLoan, hlook]; rfl
    have hnoBor' := Ω₀.not_containsBorrowShrRes_substLoan_of_freshLoan ℓ_old hfresh hne hnoBor
    have hnoPtr' : LangMode.hlplPlus = .hlplPlus → _ :=
      fun h => Ω₀.not_containsPtr_substLoan_of_freshLoan ℓ_old hfresh hne (hnoPtr h)
    have hupd' := State.update_substLoan hupd ℓ_new ℓ_old
    exact .endSharedLoan hm hlook' hnoBor' hnoPtr' hupd'
  | @activateReserved Ω₀ Ω₁ Ω₂ Ω₃ _ h_loan h_bor ℓ τ v hm hloan hbor hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    have hno_loan := Ω₀.lookup_not_containsLoan hfresh hloan
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno_loan
    have hfresh₁ := Ω₀.update_freshLoan hfresh rfl hclear₁
    have hfresh₂ := Ω₁.update_freshLoan hfresh₁ hno_loan.2 hclear₂
    have hloan' : (Ω₀.substLoan ℓ_new ℓ_old).lookup h_loan =
        some (.loanShr (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)) := by
      rw [State.lookup_substLoan, hloan]; rfl
    have hbor' : (Ω₀.substLoan ℓ_new ℓ_old).lookup h_bor =
        some (.borrowRes (if ℓ == ℓ_old then ℓ_new else ℓ)) := by
      rw [State.lookup_substLoan, hbor]; rfl
    have hvalid' := (Val.canEndMutBor_substLoan v ℓ_new ℓ_old).trans hvalid
    have hclear₁' := State.update_substLoan hclear₁ ℓ_new ℓ_old
    have hclear₂' := State.update_substLoan hclear₂ ℓ_new ℓ_old
    have hnoLoan' := Ω₂.freshLoan_substLoan_of_freshLoan ℓ_old hfresh₂ hno_loan.1 hnoLoan
    have hupd₁' := State.update_substLoan hupd₁ ℓ_new ℓ_old
    have hupd₂' := State.update_substLoan hupd₂ ℓ_new ℓ_old
    exact .activateReserved hm hloan' hbor' hvalid' hnotInShr hclear₁' hclear₂' hnoLoan' hupd₁' hupd₂'
      (by rw [Val.sizeof_substLoan, hsize])
  | @endPointer Ω₀ _ h_ptr ℓ hm hlook hupd =>
    have hlook' : (Ω₀.substLoan ℓ_new ℓ_old).lookup h_ptr =
        some (.ptr (if ℓ == ℓ_old then ℓ_new else ℓ)) := by
      rw [State.lookup_substLoan, hlook]; rfl
    have hupd' := State.update_substLoan hupd ℓ_new ℓ_old
    exact .endPointer hm hlook' hupd'
  | @endLoc Ω₀ _ h_loc ℓ v hm hlook hnoPtr hnoBor hupd =>
    have hne : (ℓ_new == ℓ) = Bool.false := by
      have hno := Ω₀.lookup_not_containsLoan hfresh hlook
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
      exact hno.1
    have hlook' : (Ω₀.substLoan ℓ_new ℓ_old).lookup h_loc =
        some (.loc (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)) := by
      rw [State.lookup_substLoan, hlook]; rfl
    have hnoPtr' := Ω₀.not_containsPtr_substLoan_of_freshLoan ℓ_old hfresh hne hnoPtr
    have hnoBor' : LangMode.hlplPlus = .hlplPlus → _ :=
      fun h => Ω₀.not_containsBorrowShrRes_substLoan_of_freshLoan ℓ_old hfresh hne (hnoBor h)
    have hupd' := State.update_substLoan hupd ℓ_new ℓ_old
    exact .endLoc hm hlook' hnoPtr' hnoBor' hupd'
  | @sharedLoanToLoc Ω₀ _ h_loan ℓ v hm hlook hnoBor hupd =>
    have hne : (ℓ_new == ℓ) = Bool.false := by
      have hno := Ω₀.lookup_not_containsLoan hfresh hlook
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
      exact hno.1
    have hlook' : (Ω₀.substLoan ℓ_new ℓ_old).lookup h_loan =
        some (.loanShr (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)) := by
      rw [State.lookup_substLoan, hlook]; rfl
    have hnoBor' := Ω₀.not_containsBorrowShrRes_substLoan_of_freshLoan ℓ_old hfresh hne hnoBor
    have hupd' := State.update_substLoan hupd ℓ_new ℓ_old
    exact .sharedLoanToLoc hm hlook' hnoBor' hupd'
  | @seq Ω₀ Ω₁ _ h₁ _ ih₁ ih₂ =>
    have hfresh₁ := h₁.preserves_freshLoan hfresh
    exact .seq (ih₁ hfresh) (ih₂ hfresh₁)
  | none Ω₀ =>
    exact .none (Ω₀.substLoan ℓ_new ℓ_old)

/-- `Reorg .hlplPlus` commutes with erasing a loan-free and location-free anonymous variable. -/
theorem Reorg.preserves_removeAnon {Ω_r Ω'_r : State} {u : Unnamed} {v_u : Val}
    (hlook_u : Ω_r (.unnamed u) = some v_u)
    (hv_u : v_u.isHLPL = Bool.true)
    (hnoLoc_u : v_u.containsLoc = Bool.false)
    (hreorg : Reorg .hlplPlus Ω_r Ω'_r) :
    ∃ v_u', Ω'_r (.unnamed u) = some v_u' ∧
      v_u'.isHLPL = Bool.true ∧
      v_u'.containsLoc = Bool.false ∧
      Reorg .hlplPlus (Ω_r.erase (.unnamed u)) (Ω'_r.erase (.unnamed u)) := by
  induction hreorg generalizing v_u with
  | @endMutBorrow Ω₀ Ω₁ Ω' h_loan h_bor ℓ τ v hm hloan hbor hnotInBor hvalid hupd₁ hupd₂ hsize =>
    have hnoLoan_u := Val.not_containsNonPtrLoan_of_isHLPL_not_containsLoc hv_u hnoLoc_u
    have hne_loan := Hole.base_ne_of_lookup_containsNonPtrLoan hlook_u hnoLoan_u ℓ hloan
      (by simp [Val.containsNonPtrLoan])
    have hne_bor := Hole.base_ne_of_lookup_containsNonPtrLoan hlook_u hnoLoan_u ℓ hbor
      (by simp [Val.containsNonPtrLoan])
    have hu₁ : Ω₁ (.unnamed u) = some v_u := by
      rw [State.update_apply_ne_base hupd₁ hne_bor.symm, hlook_u]
    have hu' : Ω' (.unnamed u) = some v_u := by
      rw [State.update_apply_ne_base hupd₂ hne_loan.symm, hu₁]
    have hloan' : (Ω₀.erase (.unnamed u)).lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_erase_ne_base Ω₀ hne_loan, hloan]
    have hbor' : (Ω₀.erase (.unnamed u)).lookup h_bor = some (.borrowMut ℓ v) := by
      rw [State.lookup_erase_ne_base Ω₀ hne_bor, hbor]
    have hupd₁' : (Ω₀.erase (.unnamed u)).update h_bor .bot = some (Ω₁.erase (.unnamed u)) := by
      rw [State.update_erase_ne_base Ω₀ .bot hne_bor, hupd₁]; rfl
    have hupd₂' : (Ω₁.erase (.unnamed u)).update h_loan v = some (Ω'.erase (.unnamed u)) := by
      rw [State.update_erase_ne_base Ω₁ v hne_loan, hupd₂]; rfl
    exact ⟨v_u, hu', hv_u, hnoLoc_u, .endMutBorrow hm hloan' hbor' hnotInBor hvalid hupd₁' hupd₂' hsize⟩
  | @endSharedReservedBorrow Ω₀ Ω' h h_loan ℓ v v' hm hlook hv hnotInBor hloan hupd =>
    have hnoLoan_u := Val.not_containsNonPtrLoan_of_isHLPL_not_containsLoc hv_u hnoLoc_u
    have hw : v.containsNonPtrLoan ℓ = Bool.true := by
      rcases hv with rfl | rfl <;> simp [Val.containsNonPtrLoan]
    have hne_h := Hole.base_ne_of_lookup_containsNonPtrLoan hlook_u hnoLoan_u ℓ hlook hw
    have hne_loan := Hole.base_ne_of_lookup_containsNonPtrLoan hlook_u hnoLoan_u ℓ hloan
      (by simp [Val.containsNonPtrLoan])
    have hu' : Ω' (.unnamed u) = some v_u := by
      rw [State.update_apply_ne_base hupd hne_h.symm, hlook_u]
    have hlook' : (Ω₀.erase (.unnamed u)).lookup h = some v := by
      rw [State.lookup_erase_ne_base Ω₀ hne_h, hlook]
    have hloan' : (Ω₀.erase (.unnamed u)).lookup h_loan = some (.loanShr ℓ v') := by
      rw [State.lookup_erase_ne_base Ω₀ hne_loan, hloan]
    have hupd' : (Ω₀.erase (.unnamed u)).update h .bot = some (Ω'.erase (.unnamed u)) := by
      rw [State.update_erase_ne_base Ω₀ .bot hne_h, hupd]; rfl
    exact ⟨v_u, hu', hv_u, hnoLoc_u, .endSharedReservedBorrow hm hlook' hv hnotInBor hloan' hupd'⟩
  | @endSharedLoan Ω₀ Ω' h ℓ v hm hlook hnoBor hnoPtr hupd =>
    have hnoLoan_u := Val.not_containsNonPtrLoan_of_isHLPL_not_containsLoc hv_u hnoLoc_u
    have hne := Hole.base_ne_of_lookup_containsNonPtrLoan hlook_u hnoLoan_u ℓ hlook
      (by simp [Val.containsNonPtrLoan])
    have hu' : Ω' (.unnamed u) = some v_u := by
      rw [State.update_apply_ne_base hupd hne.symm, hlook_u]
    have hlook' : (Ω₀.erase (.unnamed u)).lookup h = some (.loanShr ℓ v) := by
      rw [State.lookup_erase_ne_base Ω₀ hne, hlook]
    have hnoBor' := Ω₀.erase_not_containsBorrowShrRes hnoBor (.unnamed u)
    have hnoPtr' : LangMode.hlplPlus = .hlplPlus → _ :=
      fun h => Ω₀.erase_not_containsPtr (hnoPtr h) (.unnamed u)
    have hupd' : (Ω₀.erase (.unnamed u)).update h v = some (Ω'.erase (.unnamed u)) := by
      rw [State.update_erase_ne_base Ω₀ v hne, hupd]; rfl
    exact ⟨v_u, hu', hv_u, hnoLoc_u, .endSharedLoan hm hlook' hnoBor' hnoPtr' hupd'⟩
  | @activateReserved Ω₀ Ω₁ Ω₂ Ω₃ Ω' h_loan h_bor ℓ τ v hm hloan hbor hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    have hnoLoan_u := Val.not_containsNonPtrLoan_of_isHLPL_not_containsLoc hv_u hnoLoc_u
    have hne_loan := Hole.base_ne_of_lookup_containsNonPtrLoan hlook_u hnoLoan_u ℓ hloan
      (by simp [Val.containsNonPtrLoan])
    have hne_bor := Hole.base_ne_of_lookup_containsNonPtrLoan hlook_u hnoLoan_u ℓ hbor
      (by simp [Val.containsNonPtrLoan])
    have hu₃ : Ω₃ (.unnamed u) = some v_u := by
      rw [State.update_apply_ne_base hupd₁ hne_bor.symm, hlook_u]
    have hu' : Ω' (.unnamed u) = some v_u := by
      rw [State.update_apply_ne_base hupd₂ hne_loan.symm, hu₃]
    have hloan' : (Ω₀.erase (.unnamed u)).lookup h_loan = some (.loanShr ℓ v) := by
      rw [State.lookup_erase_ne_base Ω₀ hne_loan, hloan]
    have hbor' : (Ω₀.erase (.unnamed u)).lookup h_bor = some (.borrowRes ℓ) := by
      rw [State.lookup_erase_ne_base Ω₀ hne_bor, hbor]
    have hclear₁' : (Ω₀.erase (.unnamed u)).update h_bor .bot = some (Ω₁.erase (.unnamed u)) := by
      rw [State.update_erase_ne_base Ω₀ .bot hne_bor, hclear₁]; rfl
    have hclear₂' : (Ω₁.erase (.unnamed u)).update h_loan v = some (Ω₂.erase (.unnamed u)) := by
      rw [State.update_erase_ne_base Ω₁ v hne_loan, hclear₂]; rfl
    have hnoLoan' := Ω₂.erase_freshLoan hnoLoan (.unnamed u)
    have hupd₁' : (Ω₀.erase (.unnamed u)).update h_bor (.borrowMut ℓ v) = some (Ω₃.erase (.unnamed u)) := by
      rw [State.update_erase_ne_base Ω₀ (.borrowMut ℓ v) hne_bor, hupd₁]; rfl
    have hupd₂' : (Ω₃.erase (.unnamed u)).update h_loan (.loanMut ℓ τ) = some (Ω'.erase (.unnamed u)) := by
      rw [State.update_erase_ne_base Ω₃ (.loanMut ℓ τ) hne_loan, hupd₂]; rfl
    exact ⟨v_u, hu', hv_u, hnoLoc_u, .activateReserved hm hloan' hbor' hvalid hnotInShr hclear₁' hclear₂' hnoLoan' hupd₁' hupd₂' hsize⟩
  | @endPointer Ω₀ Ω' h ℓ hm hlook hupd =>
    by_cases hne : h.base = .unnamed u
    · obtain ⟨vh, h_eq⟩ := Hole.exists_id_append h
      rw [hne] at h_eq
      have hlook_id : Ω₀.lookup (.id (.unnamed u)) = some v_u := hlook_u
      rw [h_eq] at hupd
      obtain ⟨v_u', hv_upd, hupd_id⟩ := State.update_append_inv hlook_id vh hupd
      simp only [State.update] at hupd_id
      injection hupd_id with hΩ'_eq
      subst hΩ'_eq
      have hu' : (Ω₀.set (.unnamed u) v_u') (.unnamed u) = some v_u' := State.set_self _ _ _
      have hv_u' := Val.update_isHLPL hv_u rfl hv_upd
      have hnoLoc_u' := Val.update_not_containsLoc hnoLoc_u rfl hv_upd
      have herase_eq : (Ω₀.set (.unnamed u) v_u').erase (.unnamed u) = Ω₀.erase (.unnamed u) := by
        ext id; simp only [State.erase_apply, State.set_apply]; split <;> rfl
      refine ⟨v_u', hu', hv_u', hnoLoc_u', ?_⟩
      rw [herase_eq]
      exact .none (Ω₀.erase (.unnamed u))
    · have hu' : Ω' (.unnamed u) = some v_u := by
        rw [State.update_apply_ne_base hupd (Ne.symm hne), hlook_u]
      have hlook' : (Ω₀.erase (.unnamed u)).lookup h = some (.ptr ℓ) := by
        rw [State.lookup_erase_ne_base Ω₀ hne, hlook]
      have hupd' : (Ω₀.erase (.unnamed u)).update h .bot = some (Ω'.erase (.unnamed u)) := by
        rw [State.update_erase_ne_base Ω₀ .bot hne, hupd]; rfl
      exact ⟨v_u, hu', hv_u, hnoLoc_u, .endPointer hm hlook' hupd'⟩
  | @endLoc Ω₀ Ω' h ℓ v hm hlook hnoPtr hnoBor hupd =>
    have hnoLoan_u := Val.not_containsNonPtrLoan_of_isHLPL_not_containsLoc hv_u hnoLoc_u
    have hne := Hole.base_ne_of_lookup_containsNonPtrLoan hlook_u hnoLoan_u ℓ hlook
      (by simp [Val.containsNonPtrLoan])
    have hu' : Ω' (.unnamed u) = some v_u := by
      rw [State.update_apply_ne_base hupd hne.symm, hlook_u]
    have hlook' : (Ω₀.erase (.unnamed u)).lookup h = some (.loc ℓ v) := by
      rw [State.lookup_erase_ne_base Ω₀ hne, hlook]
    have hnoPtr' := Ω₀.erase_not_containsPtr hnoPtr (.unnamed u)
    have hnoBor' : LangMode.hlplPlus = .hlplPlus → _ :=
      fun h => Ω₀.erase_not_containsBorrowShrRes (hnoBor h) (.unnamed u)
    have hupd' : (Ω₀.erase (.unnamed u)).update h v = some (Ω'.erase (.unnamed u)) := by
      rw [State.update_erase_ne_base Ω₀ v hne, hupd]; rfl
    exact ⟨v_u, hu', hv_u, hnoLoc_u, .endLoc hm hlook' hnoPtr' hnoBor' hupd'⟩
  | @sharedLoanToLoc Ω₀ Ω' h ℓ v hm hlook hnoBor hupd =>
    have hnoLoan_u := Val.not_containsNonPtrLoan_of_isHLPL_not_containsLoc hv_u hnoLoc_u
    have hne := Hole.base_ne_of_lookup_containsNonPtrLoan hlook_u hnoLoan_u ℓ hlook
      (by simp [Val.containsNonPtrLoan])
    have hu' : Ω' (.unnamed u) = some v_u := by
      rw [State.update_apply_ne_base hupd hne.symm, hlook_u]
    have hlook' : (Ω₀.erase (.unnamed u)).lookup h = some (.loanShr ℓ v) := by
      rw [State.lookup_erase_ne_base Ω₀ hne, hlook]
    have hnoBor' := Ω₀.erase_not_containsBorrowShrRes hnoBor (.unnamed u)
    have hupd' : (Ω₀.erase (.unnamed u)).update h (.loc ℓ v) = some (Ω'.erase (.unnamed u)) := by
      rw [State.update_erase_ne_base Ω₀ (.loc ℓ v) hne, hupd]; rfl
    exact ⟨v_u, hu', hv_u, hnoLoc_u, .sharedLoanToLoc hm hlook' hnoBor' hupd'⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨v_u₁, hu₁, hv₁, hnoLoc₁, hr₁⟩ := ih₁ hlook_u hv_u hnoLoc_u
    obtain ⟨v_u₂, hu₂, hv₂, hnoLoc₂, hr₂⟩ := ih₂ hu₁ hv₁ hnoLoc₁
    exact ⟨v_u₂, hu₂, hv₂, hnoLoc₂, .seq hr₁ hr₂⟩
  | none Ω₀ =>
    exact ⟨v_u, hlook_u, hv_u, hnoLoc_u, .none (Ω₀.erase (.unnamed u))⟩

/-! ## Unified Lookup and Update Commutation Lemmas for `StateRel` Base Rules -/

theorem Val.update_not_containsLoan {v v' w : Val} {ℓ : Loan}
    (hv : v.containsLoan ℓ = Bool.false) (hw : w.containsLoan ℓ = Bool.false)
    {vh : ValHole} (hupd : v.update vh w = some v') :
    v'.containsLoan ℓ = Bool.false := by
  induction vh generalizing w v' with
  | here =>
    simp [Val.update] at hupd
    subst hupd
    exact hw
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.lookup_not_containsLoan hv hpair
      simp [Val.containsLoan] at hp
      exact ih (by simp [Val.containsLoan, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.lookup_not_containsLoan hv hpair
      simp [Val.containsLoan] at hp
      exact ih (by simp [Val.containsLoan, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsLoan, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsLoan, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hb := Val.lookup_not_containsLoan hv hbor
      simp [Val.containsLoan] at hb
      exact ih (by simp [Val.containsLoan, hb.1, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hl := Val.lookup_not_containsLoan hv hloan
      simp [Val.containsLoan] at hl
      exact ih (by simp [Val.containsLoan, hl.1, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloc
      have hl := Val.lookup_not_containsLoan hv hloc
      simp [Val.containsLoan] at hl
      exact ih (by simp [Val.containsLoan, hl.1, hw]) hupd

/-- For `StateRel.sharedReservedToPtr`, any hole `h` with `¬ h.IsPrefixOf h_bor` is disjoint
    from `h_bor`, has the same lookup in `Ω_l`, and updates at `h` commute with `h_bor ↦ ptr ℓ₀`. -/
theorem StateRel.sharedReservedToPtr_of_not_isPrefixOf
    {Ω_l Ω_r : State} {h_bor h : Hole} {ℓ₀ : Loan} {v_bor u : Val}
    (hbor_rel : Ω_r.lookup h_bor = some v_bor)
    (hv_bor : v_bor = .borrowShr ℓ₀ ∨ v_bor = .borrowRes ℓ₀)
    (hupd_rel : Ω_r.update h_bor (.ptr ℓ₀) = some Ω_l)
    (hlook : Ω_r.lookup h = some u)
    (hnot_pref : ¬ h.IsPrefixOf h_bor) :
    h_bor.Disjoint h ∧ Ω_l.lookup h = some u ∧
      ∀ {w : Val} {Ω'_r : State}, Ω_r.update h w = some Ω'_r →
        ∃ Ω'_l, Ω_l.update h w = some Ω'_l ∧
          Ω'_r.lookup h_bor = some v_bor ∧
          Ω'_r.update h_bor (.ptr ℓ₀) = some Ω'_l ∧
          StateRel Ω'_l Ω'_r := by
  have hatom : v_bor.IsAtomic := by
    rcases hv_bor with rfl | rfl
    · exact Val.isAtomic_borrowShr ℓ₀
    · exact Val.isAtomic_borrowRes ℓ₀
  have hdisj : h_bor.Disjoint h := by
    rcases Hole.trichotomy_of_lookup_isAtomic hbor_rel hatom hlook with ⟨vh, h_eq⟩ | hdisj
    · exact False.elim (hnot_pref (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩))
    · exact hdisj
  have hlook_l : Ω_l.lookup h = some u := by
    rw [State.lookup_of_update_disjoint hdisj hupd_rel, hlook]
  refine ⟨hdisj, hlook_l, ?_⟩
  intro w Ω'_r hupd_r
  obtain ⟨Ω'_l, hupd_l, hupd'_rel⟩ := State.update_comm_of_disjoint hdisj hupd_rel hupd_r
  have hbor'_rel : Ω'_r.lookup h_bor = some v_bor := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd_r, hbor_rel]
  exact ⟨Ω'_l, hupd_l, hbor'_rel, hupd'_rel, .sharedReservedToPtr hbor'_rel hv_bor hupd'_rel⟩

/-- For `StateRel.sharedLoanToLoc`, any hole `h` with `¬ h.IsPrefixOf h_sloan` maps to
    `h.replaceStepAt h_sloan .loanShr .loc` in `Ω_l` with the same lookup, and updates commute. -/
theorem StateRel.sharedLoanToLoc_of_not_isPrefixOf
    {Ω_l Ω_r : State} {h_sloan h : Hole} {ℓ₀ : Loan} {v₀ u : Val}
    (hloan_rel : Ω_r.lookup h_sloan = some (.loanShr ℓ₀ v₀))
    (hupd_rel : Ω_r.update h_sloan (.loc ℓ₀ v₀) = some Ω_l)
    (hnoBor_rel : ¬ Ω_l.containsBorrowShrRes ℓ₀)
    (hlook : Ω_r.lookup h = some u)
    (hnot_pref : ¬ h.IsPrefixOf h_sloan) :
    Ω_l.lookup (h.replaceStepAt h_sloan .loanShr .loc) = some u ∧
      ∀ {w : Val} {Ω'_r : State},
        Ω_r.update h w = some Ω'_r →
        w.containsBorrowShrRes ℓ₀ = Bool.false →
        ∃ v₀' Ω'_l,
          Ω_l.update (h.replaceStepAt h_sloan .loanShr .loc) w = some Ω'_l ∧
          Ω'_r.lookup h_sloan = some (.loanShr ℓ₀ v₀') ∧
          Ω'_r.update h_sloan (.loc ℓ₀ v₀') = some Ω'_l ∧
          ¬ Ω'_l.containsBorrowShrRes ℓ₀ ∧
          StateRel Ω'_l Ω'_r := by
  have hunary : ∀ δ, δ ≠ .loanShr → (Val.loanShr ℓ₀ v₀).lookup (.step .here δ) = none := by
    intro δ hne; cases δ <;> try rfl
    exact False.elim (hne rfl)
  rcases Hole.trichotomy_of_lookup_unary hloan_rel hunary hlook with ⟨vh, h_eq⟩ | ⟨vh, rfl⟩ | hdisj
  · exact False.elim (hnot_pref (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩))
  · have hlook_step_r : Ω_r.lookup (h_sloan.step .loanShr) = some v₀ := by
      simp [State.lookup, hloan_rel]
    have hlook_s_l : Ω_l.lookup h_sloan = some (.loc ℓ₀ v₀) :=
      State.lookup_of_update hupd_rel
    have hlook_step_l : Ω_l.lookup (h_sloan.step .loc) = some v₀ := by
      simp [State.lookup, hlook_s_l]
    have hv₀_vh : v₀.lookup vh = some u := by
      rw [← State.lookup_append hlook_step_r vh]; exact hlook
    have hlook_l : Ω_l.lookup (((h_sloan.step .loanShr).append vh).replaceStepAt h_sloan .loanShr .loc) = some u := by
      rw [Hole.replaceStepAt_step_append, State.lookup_append hlook_step_l vh, hv₀_vh]
    refine ⟨hlook_l, ?_⟩
    intro w Ω'_r hupd_r hw
    obtain ⟨v₀', hv₀_upd, hupd_step_r⟩ := State.update_append_inv hlook_step_r vh hupd_r
    have hupd_sloan_r : Ω_r.update h_sloan (.loanShr ℓ₀ v₀') = some Ω'_r := by
      simpa [State.update, hloan_rel] using hupd_step_r
    obtain ⟨Ω'_l, hupd'_rel, _⟩ := State.update_lookup_self
      (State.lookup_of_update hupd_sloan_r) (.loc ℓ₀ v₀')
    have hupd_l : Ω_l.update (((h_sloan.step .loanShr).append vh).replaceStepAt h_sloan .loanShr .loc) w = some Ω'_l := by
      rw [Hole.replaceStepAt_step_append, State.update_append hlook_step_l vh hv₀_upd]
      simp only [State.update, hlook_s_l]
      rw [State.update_idem hupd_rel, ← State.update_idem hupd_sloan_r, hupd'_rel]
    have hnoBor' := State.update_not_containsBorrowShrRes hnoBor_rel hw hupd_l
    have hloan'_rel := State.lookup_of_update hupd_sloan_r
    exact ⟨v₀', Ω'_l, hupd_l, hloan'_rel, hupd'_rel, hnoBor',
      .sharedLoanToLoc hloan'_rel hupd'_rel hnoBor'⟩
  · have hrep : h.replaceStepAt h_sloan .loanShr .loc = h :=
      Hole.replaceStepAt_eq_self_of_not_step_isPrefixOf (Hole.not_step_isPrefixOf_of_disjoint .loanShr hdisj)
    have hlook_l : Ω_l.lookup (h.replaceStepAt h_sloan .loanShr .loc) = some u := by
      rw [hrep, State.lookup_of_update_disjoint hdisj hupd_rel, hlook]
    refine ⟨hlook_l, ?_⟩
    intro w Ω'_r hupd_r hw
    obtain ⟨Ω'_l, hupd_l, hupd'_rel⟩ := State.update_comm_of_disjoint hdisj hupd_rel hupd_r
    have hupd_l' : Ω_l.update (h.replaceStepAt h_sloan .loanShr .loc) w = some Ω'_l := by
      rw [hrep]; exact hupd_l
    have hloan'_rel : Ω'_r.lookup h_sloan = some (.loanShr ℓ₀ v₀) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd_r, hloan_rel]
    have hnoBor' := State.update_not_containsBorrowShrRes hnoBor_rel hw hupd_l
    exact ⟨v₀, Ω'_l, hupd_l', hloan'_rel, hupd'_rel, hnoBor',
      .sharedLoanToLoc hloan'_rel hupd'_rel hnoBor'⟩

/-- For `StateRel.mergeLocs`, any hole `h` with `¬ h.IsPrefixOf (h_merge.step .loc)` maps to
    `h.unwrapStepAt h_merge .loc` in `Ω₁` with the same lookup `u` (and `u.substLoan ℓ₀ ℓ₀'` in `Ω_l`),
    and updates commute. -/
theorem StateRel.mergeLocs_of_not_isPrefixOf
    {Ω_r Ω₁ Ω_clear : State} {h_merge h : Hole} {ℓ₀ ℓ₀' : Loan} {v₀ u : Val}
    (hlook_rel : Ω_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)))
    (hupd_rel : Ω_r.update h_merge (.loc ℓ₀ v₀) = some Ω₁)
    (hclear_rel : Ω_r.update h_merge v₀ = some Ω_clear)
    (hnoLoan : ¬ Ω_clear.containsNonPtrLoan ℓ₀)
    (hnoLoan' : ¬ Ω_clear.containsNonPtrLoan ℓ₀')
    (hlook : Ω_r.lookup h = some u)
    (hnot_pref : ¬ h.IsPrefixOf (h_merge.step .loc)) :
    Ω₁.lookup (h.unwrapStepAt h_merge .loc) = some u ∧
    (Ω₁.substLoan ℓ₀ ℓ₀').lookup (h.unwrapStepAt h_merge .loc) = some (u.substLoan ℓ₀ ℓ₀') ∧
      ∀ {w : Val} {Ω'_r : State},
        Ω_r.update h w = some Ω'_r →
        w.containsNonPtrLoan ℓ₀ = Bool.false →
        w.containsNonPtrLoan ℓ₀' = Bool.false →
        ∃ v₀' Ω'₁ Ω'_clear,
          Ω₁.update (h.unwrapStepAt h_merge .loc) w = some Ω'₁ ∧
          (Ω₁.substLoan ℓ₀ ℓ₀').update (h.unwrapStepAt h_merge .loc) (w.substLoan ℓ₀ ℓ₀') =
            some (Ω'₁.substLoan ℓ₀ ℓ₀') ∧
          Ω'_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀')) ∧
          Ω'_r.update h_merge (.loc ℓ₀ v₀') = some Ω'₁ ∧
          Ω'_r.update h_merge v₀' = some Ω'_clear ∧
          ¬ Ω'_clear.containsNonPtrLoan ℓ₀ ∧
          ¬ Ω'_clear.containsNonPtrLoan ℓ₀' ∧
          StateRel (Ω'₁.substLoan ℓ₀ ℓ₀') Ω'_r := by
  have hunary₁ : ∀ δ, δ ≠ .loc → (Val.loc ℓ₀ (.loc ℓ₀' v₀)).lookup (.step .here δ) = none := by
    intro δ hne; cases δ <;> try rfl
    exact False.elim (hne rfl)
  have hnot_pref_outer : ¬ h.IsPrefixOf h_merge := fun hp => hnot_pref (Or.inr hp)
  rcases Hole.trichotomy_of_lookup_unary hlook_rel hunary₁ hlook with ⟨vh, h_eq⟩ | ⟨vh, rfl⟩ | hdisj
  · exact False.elim (hnot_pref_outer (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩))
  · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hnot_pref (Hole.isPrefixOf_refl _))
    · have hlook_inner : Ω_r.lookup (h_merge.step .loc) = some (.loc ℓ₀' v₀) := by
        simp [State.lookup, hlook_rel]
      have hδ : δ = .loc := by
        cases δ <;> try rfl
        all_goals
          rw [State.lookup_append hlook_inner, Val.lookup_prepend] at hlook
          simp [Val.lookup] at hlook
      subst hδ
      rw [Hole.append_prepend] at hlook ⊢
      have hlook_step₂ : Ω_r.lookup ((h_merge.step .loc).step .loc) = some v₀ := by
        simp [State.lookup, hlook_rel]
      have hv₀_vh : v₀.lookup vh' = some u := by
        rw [← State.lookup_append hlook_step₂ vh']; exact hlook
      have hlook₁_m : Ω₁.lookup h_merge = some (.loc ℓ₀ v₀) :=
        State.lookup_of_update hupd_rel
      have hlook₁_step : Ω₁.lookup (h_merge.step .loc) = some v₀ := by
        simp [State.lookup, hlook₁_m]
      have hunwrap_eq :
          (((h_merge.step .loc).step .loc).append vh').unwrapStepAt h_merge .loc =
            (h_merge.step .loc).append vh' := by
        rw [← Hole.append_prepend, Hole.unwrapStepAt_step_append]
        exact Hole.append_prepend h_merge .loc vh'
      have hlook₁ : Ω₁.lookup ((((h_merge.step .loc).step .loc).append vh').unwrapStepAt h_merge .loc) = some u := by
        rw [hunwrap_eq, State.lookup_append hlook₁_step vh', hv₀_vh]
      have hlook_l : (Ω₁.substLoan ℓ₀ ℓ₀').lookup ((((h_merge.step .loc).step .loc).append vh').unwrapStepAt h_merge .loc) =
          some (u.substLoan ℓ₀ ℓ₀') := by
        rw [State.lookup_substLoan, hlook₁]; rfl
      refine ⟨hlook₁, hlook_l, ?_⟩
      intro w Ω'_r hupd_r hw hw'
      obtain ⟨v₀', hv₀_upd, hupd_step₂⟩ := State.update_append_inv hlook_step₂ vh' hupd_r
      have hupd_m_r : Ω_r.update h_merge (.loc ℓ₀ (.loc ℓ₀' v₀')) = some Ω'_r := by
        simpa [State.update, hlook_rel, hlook_inner] using hupd_step₂
      have hlook'_rel := State.lookup_of_update hupd_m_r
      obtain ⟨Ω'₁, hupd'_rel, _⟩ := State.update_lookup_self hlook'_rel (.loc ℓ₀ v₀')
      obtain ⟨Ω'_clear, hclear'_rel, _⟩ := State.update_lookup_self hlook'_rel v₀'
      have hupd₁ : Ω₁.update ((((h_merge.step .loc).step .loc).append vh').unwrapStepAt h_merge .loc) w = some Ω'₁ := by
        rw [hunwrap_eq, State.update_append hlook₁_step vh' hv₀_upd]
        simp only [State.update, hlook₁_m]
        rw [State.update_idem hupd_rel, ← State.update_idem hupd_m_r, hupd'_rel]
      have hlook_clear_m : Ω_clear.lookup h_merge = some v₀ :=
        State.lookup_of_update hclear_rel
      have hupd_clear : Ω_clear.update (h_merge.append vh') w = some Ω'_clear := by
        rw [State.update_append hlook_clear_m vh' hv₀_upd, State.update_idem hclear_rel,
            ← State.update_idem hupd_m_r, hclear'_rel]
      have hnoLoan₁ := State.update_not_containsNonPtrLoan hnoLoan hw hupd_clear
      have hnoLoan'₁ := State.update_not_containsNonPtrLoan hnoLoan' hw' hupd_clear
      exact ⟨v₀', Ω'₁, Ω'_clear, hupd₁, State.update_substLoan hupd₁ ℓ₀ ℓ₀',
        hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁,
        .mergeLocs hlook'_rel hupd'_rel hclear'_rel hnoLoan₁ hnoLoan'₁⟩
  · have hunwrap : h.unwrapStepAt h_merge .loc = h :=
      Hole.unwrapStepAt_eq_self_of_not_step_isPrefixOf (Hole.not_step_isPrefixOf_of_disjoint .loc hdisj)
    have hlook₁ : Ω₁.lookup (h.unwrapStepAt h_merge .loc) = some u := by
      rw [hunwrap, State.lookup_of_update_disjoint hdisj hupd_rel, hlook]
    have hlook_l : (Ω₁.substLoan ℓ₀ ℓ₀').lookup (h.unwrapStepAt h_merge .loc) = some (u.substLoan ℓ₀ ℓ₀') := by
      rw [State.lookup_substLoan, hlook₁]; rfl
    refine ⟨hlook₁, hlook_l, ?_⟩
    intro w Ω'_r hupd_r hw hw'
    obtain ⟨Ω'₁, hupd₁, hupd'_rel⟩ := State.update_comm_of_disjoint hdisj hupd_rel hupd_r
    obtain ⟨Ω'_clear, hupd_clear, hclear'_rel⟩ := State.update_comm_of_disjoint hdisj hclear_rel hupd_r
    have hupd₁' : Ω₁.update (h.unwrapStepAt h_merge .loc) w = some Ω'₁ := by
      rw [hunwrap]; exact hupd₁
    have hlook'_rel : Ω'_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd_r, hlook_rel]
    have hnoLoan₁ := State.update_not_containsNonPtrLoan hnoLoan hw hupd_clear
    have hnoLoan'₁ := State.update_not_containsNonPtrLoan hnoLoan' hw' hupd_clear
    exact ⟨v₀, Ω'₁, Ω'_clear, hupd₁', State.update_substLoan hupd₁' ℓ₀ ℓ₀',
      hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁,
      .mergeLocs hlook'_rel hupd'_rel hclear'_rel hnoLoan₁ hnoLoan'₁⟩

/-- For `StateRel.mutBorrowToPtr`, any hole `h` with `¬ h.IsPrefixOf h_bor` and `¬ h.IsPrefixOf h_loan`
    maps to `h.moveMutBorAt h_bor h_loan` in `Ω_l` with the same lookup `u`, and updates commute. -/
theorem StateRel.mutBorrowToPtr_of_not_isPrefixOf
    {Ω_l Ω_r Ω₁ Ω₂ Ω₃ : State} {h_loan h_bor h : Hole} {ℓ₀ : Loan} {v₀ u : Val} {τ₀ : Ty}
    (hloan_rel : Ω_r.lookup h_loan = some (.loanMut ℓ₀ τ₀))
    (hbor_rel : Ω_r.lookup h_bor = some (.borrowMut ℓ₀ v₀))
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω_r.update h_bor .bot = some Ω₁)
    (hclear₂ : Ω₁.update h_loan .bot = some Ω₂)
    (hnoLoanCtx : Ω₂.FreshLoan ℓ₀)
    (hnoLoanVal : v₀.containsLoan ℓ₀ = Bool.false)
    (hupd₁ : Ω_r.update h_bor (.ptr ℓ₀) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loc ℓ₀ v₀) = some Ω_l)
    (hlook : Ω_r.lookup h = some u)
    (hnot_pref_bor : ¬ h.IsPrefixOf h_bor)
    (hnot_pref_loan : ¬ h.IsPrefixOf h_loan) :
    Ω_l.lookup (h.moveMutBorAt h_bor h_loan) = some u ∧
      ∀ {w : Val} {Ω'_r : State},
        Ω_r.update h w = some Ω'_r →
        w.containsLoan ℓ₀ = Bool.false →
        ∃ v₀' Ω'₁ Ω'₂ Ω'₃ Ω'_l,
          Ω_l.update (h.moveMutBorAt h_bor h_loan) w = some Ω'_l ∧
          Ω'_r.lookup h_loan = some (.loanMut ℓ₀ τ₀) ∧
          Ω'_r.lookup h_bor = some (.borrowMut ℓ₀ v₀') ∧
          Ω'_r.update h_bor .bot = some Ω'₁ ∧
          Ω'₁.update h_loan .bot = some Ω'₂ ∧
          Ω'₂.FreshLoan ℓ₀ ∧
          v₀'.containsLoan ℓ₀ = Bool.false ∧
          Ω'_r.update h_bor (.ptr ℓ₀) = some Ω'₃ ∧
          Ω'₃.update h_loan (.loc ℓ₀ v₀') = some Ω'_l ∧
          (v₀.sizeof = τ₀.sizeof → w.sizeof = u.sizeof → v₀'.sizeof = τ₀.sizeof ∧ StateRel Ω'_l Ω'_r) := by
  have hdisj_lb := Hole.disjoint_of_mutBorrowToPtr hloan_rel hbor_rel hnoLoanVal
  have hdisj_loan : h_loan.Disjoint h := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan_rel (Val.isAtomic_loanMut ℓ₀) hlook with ⟨vh, h_eq⟩ | hdisj
    · exact False.elim (hnot_pref_loan (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩))
    · exact hdisj
  have hunary_bor : ∀ δ, δ ≠ .borrowMut → (Val.borrowMut ℓ₀ v₀).lookup (.step .here δ) = none := by
    intro δ hne; cases δ <;> try rfl
    exact False.elim (hne rfl)
  rcases Hole.trichotomy_of_lookup_unary hbor_rel hunary_bor hlook with ⟨vh, h_eq⟩ | ⟨vh, rfl⟩ | hdisj_bor
  · exact False.elim (hnot_pref_bor (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩))
  · have hlook_step_r : Ω_r.lookup (h_bor.step .borrowMut) = some v₀ := by
      simp [State.lookup, hbor_rel]
    have hlook_loan_l : Ω_l.lookup h_loan = some (.loc ℓ₀ v₀) :=
      State.lookup_of_update hupd₂
    have hlook_step_l : Ω_l.lookup (h_loan.step .loc) = some v₀ := by
      simp [State.lookup, hlook_loan_l]
    have hv₀_vh : v₀.lookup vh = some u := by
      rw [← State.lookup_append hlook_step_r vh]; exact hlook
    have hlook_l : Ω_l.lookup (((h_bor.step .borrowMut).append vh).moveMutBorAt h_bor h_loan) = some u := by
      rw [Hole.moveMutBorAt_step_append, State.lookup_append hlook_step_l vh, hv₀_vh]
    refine ⟨hlook_l, ?_⟩
    intro w Ω'_r hupd_r hw
    obtain ⟨v₀', hv₀_upd, hupd_step_r⟩ := State.update_append_inv hlook_step_r vh hupd_r
    have hupd_bor_r : Ω_r.update h_bor (.borrowMut ℓ₀ v₀') = some Ω'_r := by
      simpa [State.update, hbor_rel] using hupd_step_r
    have hbor'_rel := State.lookup_of_update hupd_bor_r
    have hloan'_rel : Ω'_r.lookup h_loan = some (.loanMut ℓ₀ τ₀) := by
      rw [State.lookup_of_update_disjoint hdisj_lb.symm hupd_bor_r, hloan_rel]
    have hclear'₁ : Ω'_r.update h_bor .bot = some Ω₁ := by
      rw [State.update_idem hupd_bor_r, hclear₁]
    have hupd'₁ : Ω'_r.update h_bor (.ptr ℓ₀) = some Ω₃ := by
      rw [State.update_idem hupd_bor_r, hupd₁]
    obtain ⟨Ω'_l, hupd'₂, _⟩ := State.update_lookup_self hlook_loan_l (.loc ℓ₀ v₀')
    rw [State.update_idem hupd₂] at hupd'₂
    have hupd_l : Ω_l.update (((h_bor.step .borrowMut).append vh).moveMutBorAt h_bor h_loan) w = some Ω'_l := by
      rw [Hole.moveMutBorAt_step_append, State.update_append hlook_step_l vh hv₀_upd]
      simp only [State.update, hlook_loan_l]
      rw [State.update_idem hupd₂, hupd'₂]
    have hnoLoanVal' := Val.update_not_containsLoan hnoLoanVal hw hv₀_upd
    refine ⟨v₀', Ω₁, Ω₂, Ω₃, Ω'_l, hupd_l, hloan'_rel, hbor'_rel, hclear'₁, hclear₂,
      hnoLoanCtx, hnoLoanVal', hupd'₁, hupd'₂, fun hsize hw_size => ?_⟩
    have hsize' : v₀'.sizeof = τ₀.sizeof :=
      (Val.update_sizeof_eq hv₀_vh hv₀_upd hw_size).trans hsize
    exact ⟨hsize', .mutBorrowToPtr hloan'_rel hbor'_rel hnotInShr hclear'₁ hclear₂ hnoLoanCtx hnoLoanVal' hupd'₁ hupd'₂ hsize'⟩
  · have hmove : h.moveMutBorAt h_bor h_loan = h :=
      Hole.moveMutBorAt_eq_self_of_not_step_isPrefixOf (Hole.not_step_isPrefixOf_of_disjoint .borrowMut hdisj_bor)
    have hlook_l : Ω_l.lookup (h.moveMutBorAt h_bor h_loan) = some u := by
      rw [hmove, State.lookup_of_update_disjoint hdisj_loan hupd₂,
          State.lookup_of_update_disjoint hdisj_bor hupd₁, hlook]
    refine ⟨hlook_l, ?_⟩
    intro w Ω'_r hupd_r hw
    obtain ⟨Ω'₁, hupd_c₁, hclear'₁⟩ := State.update_comm_of_disjoint hdisj_bor hclear₁ hupd_r
    obtain ⟨Ω'₂, hupd_c₂, hclear'₂⟩ := State.update_comm_of_disjoint hdisj_loan hclear₂ hupd_c₁
    obtain ⟨Ω'₃, hupd_u₁, hupd'₁⟩ := State.update_comm_of_disjoint hdisj_bor hupd₁ hupd_r
    obtain ⟨Ω'_l, hupd_l, hupd'₂⟩ := State.update_comm_of_disjoint hdisj_loan hupd₂ hupd_u₁
    have hupd_l' : Ω_l.update (h.moveMutBorAt h_bor h_loan) w = some Ω'_l := by
      rw [hmove]; exact hupd_l
    have hloan'_rel : Ω'_r.lookup h_loan = some (.loanMut ℓ₀ τ₀) := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd_r, hloan_rel]
    have hbor'_rel : Ω'_r.lookup h_bor = some (.borrowMut ℓ₀ v₀) := by
      rw [State.lookup_of_update_disjoint hdisj_bor.symm hupd_r, hbor_rel]
    have hnoLoanCtx' := State.update_freshLoan hnoLoanCtx hw hupd_c₂
    exact ⟨v₀, Ω'₁, Ω'₂, Ω'₃, Ω'_l, hupd_l', hloan'_rel, hbor'_rel, hclear'₁, hclear'₂,
      hnoLoanCtx', hnoLoanVal, hupd'₁, hupd'₂,
      fun hsize _ => ⟨hsize, .mutBorrowToPtr hloan'_rel hbor'_rel hnotInShr hclear'₁ hclear'₂ hnoLoanCtx' hnoLoanVal hupd'₁ hupd'₂ hsize⟩⟩

theorem Hole.not_isPrefixOf_of_isPrefixOf_ne {h₁ h₂ : Hole}
    (h₁₂ : h₁.IsPrefixOf h₂) (hne : h₁ ≠ h₂) :
    ¬ h₂.IsPrefixOf h₁ :=
  fun h₂₁ => hne (Hole.isPrefixOf_antisymm h₁₂ h₂₁)

theorem Hole.not_isPrefixOf_of_lookup_isAtomic_ne {Ω : State} {h h' : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u) (hatom : u.IsAtomic)
    (hlook' : Ω.lookup h' = some w) (hne : h ≠ h') :
    ¬ h.IsPrefixOf h' := by
  intro hp
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  rw [State.lookup_append hlook vh] at hlook'
  obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic hatom hlook'
  exact hne rfl

/-- Unwrapping `.loc ℓ v ↦ v` at hole `h` commutes with lookups and updates at any hole `h'`
    satisfying `¬ h'.IsPrefixOf h`. -/
theorem State.unwrap_loc_comm_of_not_isPrefixOf
    {Ω Ω' : State} {h h' : Hole} {ℓ : Loan} {v u : Val}
    (hlook_h : Ω.lookup h = some (.loc ℓ v))
    (hunwrap : Ω.update h v = some Ω')
    (hlook' : Ω.lookup h' = some u)
    (hnot_pref : ¬ h'.IsPrefixOf h) :
    Ω'.lookup (h'.unwrapStepAt h .loc) = some u ∧
      ∀ {w : Val} {Ω₁ : State},
        Ω.update h' w = some Ω₁ →
        ∃ v₁ Ω'₁,
          (v₁ = v ∨ ∃ vh, v.lookup vh = some u ∧ v.update vh w = some v₁) ∧
          Ω₁.lookup h = some (.loc ℓ v₁) ∧
          Ω₁.update h v₁ = some Ω'₁ ∧
          Ω'.update (h'.unwrapStepAt h .loc) w = some Ω'₁ := by
  have hunary : ∀ δ, δ ≠ .loc → (Val.loc ℓ v).lookup (.step .here δ) = none := by
    intro δ hne; cases δ <;> try rfl
    exact False.elim (hne rfl)
  rcases Hole.trichotomy_of_lookup_unary hlook_h hunary hlook' with ⟨vh, h_eq⟩ | ⟨vh, rfl⟩ | hdisj
  · exact False.elim (hnot_pref (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩))
  · have hlook_step : Ω.lookup (h.step .loc) = some v := by
      simp [State.lookup, hlook_h]
    have hlook'_h : Ω'.lookup h = some v :=
      State.lookup_of_update hunwrap
    have hv_vh : v.lookup vh = some u := by
      rw [← State.lookup_append hlook_step vh]; exact hlook'
    have hlook_unw : Ω'.lookup (((h.step .loc).append vh).unwrapStepAt h .loc) = some u := by
      rw [Hole.unwrapStepAt_step_append, State.lookup_append hlook'_h vh, hv_vh]
    refine ⟨hlook_unw, ?_⟩
    intro w Ω₁ hupd'
    obtain ⟨v₁, hv_upd, hupd_step⟩ := State.update_append_inv hlook_step vh hupd'
    have hupd_h₁ : Ω.update h (.loc ℓ v₁) = some Ω₁ := by
      simpa [State.update, hlook_h] using hupd_step
    have hlook₁_h := State.lookup_of_update hupd_h₁
    obtain ⟨Ω'₁, hunwrap₁, _⟩ := State.update_lookup_self hlook₁_h v₁
    have hupd_unw : Ω'.update (((h.step .loc).append vh).unwrapStepAt h .loc) w = some Ω'₁ := by
      rw [Hole.unwrapStepAt_step_append, State.update_append hlook'_h vh hv_upd,
          State.update_idem hunwrap, ← State.update_idem hupd_h₁, hunwrap₁]
    exact ⟨v₁, Ω'₁, Or.inr ⟨vh, hv_vh, hv_upd⟩, hlook₁_h, hunwrap₁, hupd_unw⟩
  · have hunw : h'.unwrapStepAt h .loc = h' :=
      Hole.unwrapStepAt_eq_self_of_not_step_isPrefixOf (Hole.not_step_isPrefixOf_of_disjoint .loc hdisj)
    have hlook_unw : Ω'.lookup (h'.unwrapStepAt h .loc) = some u := by
      rw [hunw, State.lookup_of_update_disjoint hdisj hunwrap, hlook']
    refine ⟨hlook_unw, ?_⟩
    intro w Ω₁ hupd'
    obtain ⟨Ω'₁, hupd_unw, hunwrap₁⟩ := State.update_comm_of_disjoint hdisj hunwrap hupd'
    have hlook₁_h : Ω₁.lookup h = some (.loc ℓ v) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd', hlook_h]
    have hupd_unw' : Ω'.update (h'.unwrapStepAt h .loc) w = some Ω'₁ := by
      rw [hunw]; exact hupd_unw
    exact ⟨v, Ω'₁, Or.inl rfl, hlook₁_h, hunwrap₁, hupd_unw'⟩

/-- Unwrapping `.loanShr ℓ v ↦ v` at hole `h` commutes with lookups and updates at any hole `h'`
    satisfying `¬ h'.IsPrefixOf h`. -/
theorem State.unwrap_loanShr_comm_of_not_isPrefixOf
    {Ω Ω' : State} {h h' : Hole} {ℓ : Loan} {v u : Val}
    (hlook_h : Ω.lookup h = some (.loanShr ℓ v))
    (hunwrap : Ω.update h v = some Ω')
    (hlook' : Ω.lookup h' = some u)
    (hnot_pref : ¬ h'.IsPrefixOf h) :
    Ω'.lookup (h'.unwrapStepAt h .loanShr) = some u ∧
      ∀ {w : Val} {Ω₁ : State},
        Ω.update h' w = some Ω₁ →
        ∃ v₁ Ω'₁,
          (v₁ = v ∨ ∃ vh, v.lookup vh = some u ∧ v.update vh w = some v₁) ∧
          Ω₁.lookup h = some (.loanShr ℓ v₁) ∧
          Ω₁.update h v₁ = some Ω'₁ ∧
          Ω'.update (h'.unwrapStepAt h .loanShr) w = some Ω'₁ := by
  have hunary : ∀ δ, δ ≠ .loanShr → (Val.loanShr ℓ v).lookup (.step .here δ) = none := by
    intro δ hne; cases δ <;> try rfl
    exact False.elim (hne rfl)
  rcases Hole.trichotomy_of_lookup_unary hlook_h hunary hlook' with ⟨vh, h_eq⟩ | ⟨vh, rfl⟩ | hdisj
  · exact False.elim (hnot_pref (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩))
  · have hlook_step : Ω.lookup (h.step .loanShr) = some v := by
      simp [State.lookup, hlook_h]
    have hlook'_h : Ω'.lookup h = some v :=
      State.lookup_of_update hunwrap
    have hv_vh : v.lookup vh = some u := by
      rw [← State.lookup_append hlook_step vh]; exact hlook'
    have hlook_unw : Ω'.lookup (((h.step .loanShr).append vh).unwrapStepAt h .loanShr) = some u := by
      rw [Hole.unwrapStepAt_step_append, State.lookup_append hlook'_h vh, hv_vh]
    refine ⟨hlook_unw, ?_⟩
    intro w Ω₁ hupd'
    obtain ⟨v₁, hv_upd, hupd_step⟩ := State.update_append_inv hlook_step vh hupd'
    have hupd_h₁ : Ω.update h (.loanShr ℓ v₁) = some Ω₁ := by
      simpa [State.update, hlook_h] using hupd_step
    have hlook₁_h := State.lookup_of_update hupd_h₁
    obtain ⟨Ω'₁, hunwrap₁, _⟩ := State.update_lookup_self hlook₁_h v₁
    have hupd_unw : Ω'.update (((h.step .loanShr).append vh).unwrapStepAt h .loanShr) w = some Ω'₁ := by
      rw [Hole.unwrapStepAt_step_append, State.update_append hlook'_h vh hv_upd,
          State.update_idem hunwrap, ← State.update_idem hupd_h₁, hunwrap₁]
    exact ⟨v₁, Ω'₁, Or.inr ⟨vh, hv_vh, hv_upd⟩, hlook₁_h, hunwrap₁, hupd_unw⟩
  · have hunw : h'.unwrapStepAt h .loanShr = h' :=
      Hole.unwrapStepAt_eq_self_of_not_step_isPrefixOf (Hole.not_step_isPrefixOf_of_disjoint .loanShr hdisj)
    have hlook_unw : Ω'.lookup (h'.unwrapStepAt h .loanShr) = some u := by
      rw [hunw, State.lookup_of_update_disjoint hdisj hunwrap, hlook']
    refine ⟨hlook_unw, ?_⟩
    intro w Ω₁ hupd'
    obtain ⟨Ω'₁, hupd_unw, hunwrap₁⟩ := State.update_comm_of_disjoint hdisj hunwrap hupd'
    have hlook₁_h : Ω₁.lookup h = some (.loanShr ℓ v) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd', hlook_h]
    have hupd_unw' : Ω'.update (h'.unwrapStepAt h .loanShr) w = some Ω'₁ := by
      rw [hunw]; exact hupd_unw
    exact ⟨v, Ω'₁, Or.inl rfl, hlook₁_h, hunwrap₁, hupd_unw'⟩

/-! ## Top-Level Loan Extraction (`topLoan`, `topNonPtrLoan`) and Loan Uniqueness -/

/-- The loan identifier at the root constructor of `v`, if any. -/
def Val.topLoan : Val → Option Loan
  | .loanMut ℓ _ | .borrowMut ℓ _ | .loanShr ℓ _ | .borrowShr ℓ | .borrowRes ℓ | .loc ℓ _ | .ptr ℓ => some ℓ
  | _ => none

/-- The non-pointer loan identifier at the root constructor of `v`, if any. -/
def Val.topNonPtrLoan : Val → Option Loan
  | .loanMut ℓ _ | .borrowMut ℓ _ | .loanShr ℓ _ | .borrowShr ℓ | .borrowRes ℓ | .loc ℓ _ => some ℓ
  | _ => none

theorem Val.containsLoan_of_topLoan {v : Val} {ℓ : Loan} (h : v.topLoan = some ℓ) :
    v.containsLoan ℓ = Bool.true := by
  cases v <;> simp [Val.topLoan, Val.containsLoan] at h ⊢ <;> simp [h]

theorem Val.containsNonPtrLoan_of_topNonPtrLoan {v : Val} {ℓ : Loan} (h : v.topNonPtrLoan = some ℓ) :
    v.containsNonPtrLoan ℓ = Bool.true := by
  cases v <;> simp [Val.topNonPtrLoan, Val.containsNonPtrLoan] at h ⊢ <;> simp [h]

theorem Val.topLoan_update_prepend {u u' w : Val} {δ : ValStep} {vh : ValHole}
    (hupd : u.update (Hole.ValHole.prepend δ vh) w = some u') :
    u'.topLoan = u.topLoan := by
  induction vh generalizing w u' with
  | here =>
    cases δ <;> cases u <;> simp [Hole.ValHole.prepend, Val.update, Val.lookup, Val.topLoan] at hupd ⊢
    all_goals (subst hupd; rfl)
  | step vh δ' ih =>
    cases δ' <;> simp only [Hole.ValHole.prepend, Val.update] at hupd
    all_goals
      split at hupd <;> try contradiction
      exact ih hupd

theorem Val.topNonPtrLoan_update_prepend {u u' w : Val} {δ : ValStep} {vh : ValHole}
    (hupd : u.update (Hole.ValHole.prepend δ vh) w = some u') :
    u'.topNonPtrLoan = u.topNonPtrLoan := by
  induction vh generalizing w u' with
  | here =>
    cases δ <;> cases u <;> simp [Hole.ValHole.prepend, Val.update, Val.lookup, Val.topNonPtrLoan] at hupd ⊢
    all_goals (subst hupd; rfl)
  | step vh δ' ih =>
    cases δ' <;> simp only [Hole.ValHole.prepend, Val.update] at hupd
    all_goals
      split at hupd <;> try contradiction
      exact ih hupd

theorem State.topLoan_of_update_not_isPrefixOf {Ω Ω' : State} {h h' : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h' w = some Ω')
    (hnot_pref : ¬ h'.IsPrefixOf h) :
    ∃ u', Ω'.lookup h = some u' ∧ u'.topLoan = u.topLoan := by
  by_cases hp : h.IsPrefixOf h'
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hnot_pref (Hole.isPrefixOf_refl h))
    · obtain ⟨u', hu_upd, hupd_h⟩ := State.update_append_inv hlook (Hole.ValHole.prepend δ vh') hupd
      exact ⟨u', State.lookup_of_update hupd_h, Val.topLoan_update_prepend hu_upd⟩
  · have hdisj : h'.Disjoint h := ⟨hnot_pref, hp⟩
    refine ⟨u, ?_, rfl⟩
    rw [State.lookup_of_update_disjoint hdisj hupd, hlook]

theorem State.topNonPtrLoan_of_update_not_isPrefixOf {Ω Ω' : State} {h h' : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h' w = some Ω')
    (hnot_pref : ¬ h'.IsPrefixOf h) :
    ∃ u', Ω'.lookup h = some u' ∧ u'.topNonPtrLoan = u.topNonPtrLoan := by
  by_cases hp : h.IsPrefixOf h'
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hnot_pref (Hole.isPrefixOf_refl h))
    · obtain ⟨u', hu_upd, hupd_h⟩ := State.update_append_inv hlook (Hole.ValHole.prepend δ vh') hupd
      exact ⟨u', State.lookup_of_update hupd_h, Val.topNonPtrLoan_update_prepend hu_upd⟩
  · have hdisj : h'.Disjoint h := ⟨hnot_pref, hp⟩
    refine ⟨u, ?_, rfl⟩
    rw [State.lookup_of_update_disjoint hdisj hupd, hlook]

/-- In `StateRel.mutBorrowToPtr`, no hole `h` other than `h_loan` and `h_bor` has root loan `ℓ₀`. -/
theorem StateRel.mutBorrowToPtr_topLoan_ne
    {Ω_r Ω₁ Ω₂ : State} {h_loan h_bor h : Hole} {ℓ₀ ℓ : Loan} {v₀ u : Val} {τ₀ : Ty}
    (hloan_rel : Ω_r.lookup h_loan = some (.loanMut ℓ₀ τ₀))
    (hbor_rel : Ω_r.lookup h_bor = some (.borrowMut ℓ₀ v₀))
    (hclear₁ : Ω_r.update h_bor .bot = some Ω₁)
    (hclear₂ : Ω₁.update h_loan .bot = some Ω₂)
    (hnoLoanCtx : Ω₂.FreshLoan ℓ₀)
    (hnoLoanVal : v₀.containsLoan ℓ₀ = Bool.false)
    (hlook : Ω_r.lookup h = some u)
    (htop : u.topLoan = some ℓ)
    (hne_loan : h ≠ h_loan)
    (hne_bor : h ≠ h_bor) :
    ℓ ≠ ℓ₀ := by
  rintro rfl
  have hunary_bor : ∀ δ, δ ≠ .borrowMut → (Val.borrowMut ℓ v₀).lookup (.step .here δ) = none := by
    intro δ hne; cases δ <;> try rfl
    exact False.elim (hne rfl)
  rcases Hole.trichotomy_of_lookup_unary hbor_rel hunary_bor hlook with ⟨vh, h_eq⟩ | ⟨vh, rfl⟩ | hdisj_bor
  · have hnot_pref_bor : ¬ h_bor.IsPrefixOf h :=
      Hole.not_isPrefixOf_of_isPrefixOf_ne (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩) hne_bor
    have hnot_pref_loan : ¬ h_loan.IsPrefixOf h :=
      Hole.not_isPrefixOf_of_lookup_isAtomic_ne hloan_rel (Val.isAtomic_loanMut ℓ) hlook hne_loan.symm
    obtain ⟨u₁, hlook₁, htop₁⟩ := State.topLoan_of_update_not_isPrefixOf hlook hclear₁ hnot_pref_bor
    obtain ⟨u₂, hlook₂, htop₂⟩ := State.topLoan_of_update_not_isPrefixOf hlook₁ hclear₂ hnot_pref_loan
    have hcon := Val.containsLoan_of_topLoan (htop₂.trans (htop₁.trans htop))
    have hno := State.lookup_not_containsLoan hnoLoanCtx hlook₂
    rw [hno] at hcon; contradiction
  · have hlook_step : Ω_r.lookup (h_bor.step .borrowMut) = some v₀ := by
      simp [State.lookup, hbor_rel]
    have hv₀_u : v₀.lookup vh = some u := by
      rw [← State.lookup_append hlook_step vh]; exact hlook
    have hno := Val.lookup_not_containsLoan hnoLoanVal hv₀_u
    have hcon := Val.containsLoan_of_topLoan htop
    rw [hno] at hcon; contradiction
  · have hnot_pref_bor : ¬ h_bor.IsPrefixOf h := hdisj_bor.1
    have hnot_pref_loan : ¬ h_loan.IsPrefixOf h :=
      Hole.not_isPrefixOf_of_lookup_isAtomic_ne hloan_rel (Val.isAtomic_loanMut ℓ) hlook hne_loan.symm
    obtain ⟨u₁, hlook₁, htop₁⟩ := State.topLoan_of_update_not_isPrefixOf hlook hclear₁ hnot_pref_bor
    obtain ⟨u₂, hlook₂, htop₂⟩ := State.topLoan_of_update_not_isPrefixOf hlook₁ hclear₂ hnot_pref_loan
    have hcon := Val.containsLoan_of_topLoan (htop₂.trans (htop₁.trans htop))
    have hno := State.lookup_not_containsLoan hnoLoanCtx hlook₂
    rw [hno] at hcon; contradiction

/-- In `StateRel.mergeLocs`, no hole `h` other than `h_merge` and `h_merge.step .loc` has non-pointer
    root loan `ℓ₀` or `ℓ₀'`. -/
theorem StateRel.mergeLocs_topNonPtrLoan_ne
    {Ω_r Ω_clear : State} {h_merge h : Hole} {ℓ₀ ℓ₀' ℓ : Loan} {v₀ u : Val}
    (hlook_rel : Ω_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)))
    (hclear_rel : Ω_r.update h_merge v₀ = some Ω_clear)
    (hnoLoan : ¬ Ω_clear.containsNonPtrLoan ℓ₀)
    (hnoLoan' : ¬ Ω_clear.containsNonPtrLoan ℓ₀')
    (hlook : Ω_r.lookup h = some u)
    (htop : u.topNonPtrLoan = some ℓ)
    (hne_m : h ≠ h_merge)
    (hne_s : h ≠ h_merge.step .loc) :
    ℓ ≠ ℓ₀ ∧ ℓ ≠ ℓ₀' := by
  have hunary₁ : ∀ δ, δ ≠ .loc → (Val.loc ℓ₀ (.loc ℓ₀' v₀)).lookup (.step .here δ) = none := by
    intro δ hne; cases δ <;> try rfl
    exact False.elim (hne rfl)
  rcases Hole.trichotomy_of_lookup_unary hlook_rel hunary₁ hlook with ⟨vh, h_eq⟩ | ⟨vh, rfl⟩ | hdisj
  · have hnot_pref : ¬ h_merge.IsPrefixOf h :=
      Hole.not_isPrefixOf_of_isPrefixOf_ne (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩) hne_m
    obtain ⟨u', hlook', htop'⟩ := State.topNonPtrLoan_of_update_not_isPrefixOf hlook hclear_rel hnot_pref
    have hcon := Val.containsNonPtrLoan_of_topNonPtrLoan (htop'.trans htop)
    refine ⟨?_, ?_⟩ <;> rintro rfl
    · have hno := State.lookup_not_containsNonPtrLoan hnoLoan hlook'
      rw [hno] at hcon; contradiction
    · have hno := State.lookup_not_containsNonPtrLoan hnoLoan' hlook'
      rw [hno] at hcon; contradiction
  · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hne_s rfl)
    · have hlook_inner : Ω_r.lookup (h_merge.step .loc) = some (.loc ℓ₀' v₀) := by
        simp [State.lookup, hlook_rel]
      have hδ : δ = .loc := by
        cases δ <;> try rfl
        all_goals
          rw [State.lookup_append hlook_inner, Val.lookup_prepend] at hlook
          simp [Val.lookup] at hlook
      subst hδ
      rw [Hole.append_prepend] at hlook
      have hlook_step₂ : Ω_r.lookup ((h_merge.step .loc).step .loc) = some v₀ := by
        simp [State.lookup, hlook_rel]
      have hv₀_u : v₀.lookup vh' = some u := by
        rw [← State.lookup_append hlook_step₂ vh']; exact hlook
      have hlook_clear_m : Ω_clear.lookup h_merge = some v₀ :=
        State.lookup_of_update hclear_rel
      have hlook_clear : Ω_clear.lookup (h_merge.append vh') = some u := by
        rw [State.lookup_append hlook_clear_m vh', hv₀_u]
      have hcon := Val.containsNonPtrLoan_of_topNonPtrLoan htop
      refine ⟨?_, ?_⟩ <;> rintro rfl
      · have hno := State.lookup_not_containsNonPtrLoan hnoLoan hlook_clear
        rw [hno] at hcon; contradiction
      · have hno := State.lookup_not_containsNonPtrLoan hnoLoan' hlook_clear
        rw [hno] at hcon; contradiction
  · obtain ⟨u', hlook', htop'⟩ := State.topNonPtrLoan_of_update_not_isPrefixOf hlook hclear_rel hdisj.1
    have hcon := Val.containsNonPtrLoan_of_topNonPtrLoan (htop'.trans htop)
    refine ⟨?_, ?_⟩ <;> rintro rfl
    · have hno := State.lookup_not_containsNonPtrLoan hnoLoan hlook'
      rw [hno] at hcon; contradiction
    · have hno := State.lookup_not_containsNonPtrLoan hnoLoan' hlook'
      rw [hno] at hcon; contradiction

/-! ## `substLoan` Invariance for Loans `ℓ ∉ {ℓ_new, ℓ_old}` -/

theorem Loan.subst_beq_of_ne {ℓ₁ ℓ ℓ_new ℓ_old : Loan}
    (hne_new : ℓ ≠ ℓ_new) (hne_old : ℓ ≠ ℓ_old) :
    (ℓ == (if ℓ₁ == ℓ_old then ℓ_new else ℓ₁)) = (ℓ == ℓ₁) := by
  by_cases h₁ : ℓ₁ == ℓ_old
  · have e₁ : ℓ₁ = ℓ_old := LawfulBEq.eq_of_beq h₁
    subst e₁
    simp [beq_false_of_ne hne_new, beq_false_of_ne hne_old]
  · simp [h₁]

theorem Val.containsLoan_substLoan_of_ne (v : Val) {ℓ ℓ_new ℓ_old : Loan}
    (hne_new : ℓ ≠ ℓ_new) (hne_old : ℓ ≠ ℓ_old) :
    (v.substLoan ℓ_new ℓ_old).containsLoan ℓ = v.containsLoan ℓ := by
  induction v <;> simp only [Val.substLoan, Val.containsLoan]
  all_goals try rfl
  all_goals try exact Loan.subst_beq_of_ne hne_new hne_old
  case left ih | right ih => exact ih
  case pair ih₀ ih₁ => rw [ih₀, ih₁]
  case borrowMut ih | loanShr ih | loc ih =>
    rw [Loan.subst_beq_of_ne hne_new hne_old, ih]

theorem Val.containsBorrowShrRes_substLoan_of_ne (v : Val) {ℓ ℓ_new ℓ_old : Loan}
    (hne_new : ℓ ≠ ℓ_new) (hne_old : ℓ ≠ ℓ_old) :
    (v.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  induction v <;> simp only [Val.substLoan, Val.containsBorrowShrRes]
  all_goals try rfl
  all_goals try exact Loan.subst_beq_of_ne hne_new hne_old
  case left ih | right ih | borrowMut ih | loanShr ih | loc ih => exact ih
  case pair ih₀ ih₁ => rw [ih₀, ih₁]

theorem Val.containsPtr_substLoan_of_ne (v : Val) {ℓ ℓ_new ℓ_old : Loan}
    (hne_new : ℓ ≠ ℓ_new) (hne_old : ℓ ≠ ℓ_old) :
    (v.substLoan ℓ_new ℓ_old).containsPtr ℓ = v.containsPtr ℓ := by
  induction v <;> simp only [Val.substLoan, Val.containsPtr]
  all_goals try rfl
  all_goals try exact Loan.subst_beq_of_ne hne_new hne_old
  case left ih | right ih | borrowMut ih | loanShr ih | loc ih => exact ih
  case pair ih₀ ih₁ => rw [ih₀, ih₁]

theorem State.not_containsBorrowShrRes_substLoan_of_ne {Ω : State} {ℓ ℓ_new ℓ_old : Loan}
    (hne_new : ℓ ≠ ℓ_new) (hne_old : ℓ ≠ ℓ_old)
    (hno : ¬ Ω.containsBorrowShrRes ℓ) :
    ¬ (Ω.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ := by
  rintro ⟨id, w, hlook, hcon⟩
  simp only [State.substLoan_apply, Option.map_eq_some_iff] at hlook
  rcases hlook with ⟨v, hv, rfl⟩
  rw [Val.containsBorrowShrRes_substLoan_of_ne v hne_new hne_old] at hcon
  exact hno ⟨id, v, hv, hcon⟩

theorem State.not_containsPtr_substLoan_of_ne {Ω : State} {ℓ ℓ_new ℓ_old : Loan}
    (hne_new : ℓ ≠ ℓ_new) (hne_old : ℓ ≠ ℓ_old)
    (hno : ¬ Ω.containsPtr ℓ) :
    ¬ (Ω.substLoan ℓ_new ℓ_old).containsPtr ℓ := by
  rintro ⟨id, w, hlook, hcon⟩
  simp only [State.substLoan_apply, Option.map_eq_some_iff] at hlook
  rcases hlook with ⟨v, hv, rfl⟩
  rw [Val.containsPtr_substLoan_of_ne v hne_new hne_old] at hcon
  exact hno ⟨id, v, hv, hcon⟩

theorem State.freshLoan_substLoan_of_ne {Ω : State} {ℓ ℓ_new ℓ_old : Loan}
    (hne_new : ℓ ≠ ℓ_new) (hne_old : ℓ ≠ ℓ_old)
    (hfresh : Ω.FreshLoan ℓ) :
    (Ω.substLoan ℓ_new ℓ_old).FreshLoan ℓ := by
  rintro ⟨id, w, hlook, hcon⟩
  simp only [State.substLoan_apply, Option.map_eq_some_iff] at hlook
  rcases hlook with ⟨v, hv, rfl⟩
  rw [Val.containsLoan_substLoan_of_ne v hne_new hne_old] at hcon
  exact hfresh ⟨id, v, hv, hcon⟩

/-! ## Helper Lemmas for `Reorg` Preservation Across `StateRel` Base Constructors -/

theorem Hole.ne_of_lookup_ne {Ω : State} {h₁ h₂ : Hole} {u₁ u₂ : Val}
    (hlook₁ : Ω.lookup h₁ = some u₁) (hlook₂ : Ω.lookup h₂ = some u₂) (hne : u₁ ≠ u₂) :
    h₁ ≠ h₂ := by
  rintro rfl; rw [hlook₁] at hlook₂; exact hne (Option.some.inj hlook₂)

theorem State.containsBorrowShrRes_of_lookup {Ω : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hlook : Ω.lookup h = some v) (hv : v = .borrowShr ℓ ∨ v = .borrowRes ℓ) :
    Ω.containsBorrowShrRes ℓ := by
  apply Classical.byContradiction
  intro hno
  have hcon := State.lookup_not_containsBorrowShrRes hno hlook
  rcases hv with rfl | rfl <;> simp [Val.containsBorrowShrRes] at hcon

theorem State.containsPtr_of_lookup {Ω : State} {h : Hole} {ℓ : Loan}
    (hlook : Ω.lookup h = some (.ptr ℓ)) :
    Ω.containsPtr ℓ := by
  apply Classical.byContradiction
  intro hno
  have hcon := State.lookup_not_containsPtr hno hlook
  simp [Val.containsPtr] at hcon

theorem Hole.not_isPrefixOf_of_canEndMutBor {Ω : State} {h h' : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u) (hu : u.canEndMutBor = Bool.true)
    (hlook' : Ω.lookup h' = some w) (hw : w.canEndMutBor = Bool.false) :
    ¬ h.IsPrefixOf h' := by
  intro hp
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  rw [State.lookup_append hlook vh] at hlook'
  have hcon := Val.lookup_canEndMutBor hu hlook'
  rw [hcon] at hw; contradiction

theorem Hole.not_isPrefixOf_of_lookup_loanShr_insideSharedValue_false
    {Ω : State} {h h' : Hole} {ℓ : Loan} {v w : Val}
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hlook' : Ω.lookup h' = some w)
    (hnotInShr : h'.insideSharedValue = Bool.false)
    (hne : h ≠ h') :
    ¬ h.IsPrefixOf h' := by
  intro hp
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · exact hne rfl
  · have hδ : δ = .loanShr := by
      cases δ <;> try rfl
      all_goals
        rw [State.lookup_append hlook, Val.lookup_prepend] at hlook'
        simp [Val.lookup] at hlook'
    subst hδ
    rw [Hole.append_prepend, Hole.insideSharedValue_step_loanShr_append] at hnotInShr
    contradiction

theorem Hole.not_isPrefixOf_of_lookup_borrowMut_insideBorrowedValue_false
    {Ω : State} {h h' : Hole} {ℓ : Loan} {v w : Val}
    (hlook : Ω.lookup h = some (.borrowMut ℓ v))
    (hlook' : Ω.lookup h' = some w)
    (hnotInBor : h'.insideBorrowedValue = Bool.false)
    (hne : h ≠ h') :
    ¬ h.IsPrefixOf h' := by
  intro hp
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · exact hne rfl
  · have hδ : δ = .borrowMut := by
      cases δ <;> try rfl
      all_goals
        rw [State.lookup_append hlook, Val.lookup_prepend] at hlook'
        simp [Val.lookup] at hlook'
    subst hδ
    rw [Hole.append_prepend, Hole.insideBorrowedValue_step_borrowMut_append] at hnotInBor
    contradiction

theorem StateRel.sharedLoanToLoc_not_containsBorrowShrRes_iff
    {Ω_l Ω_r : State} {h_sloan : Hole} {ℓ₀ ℓ : Loan} {v₀ : Val}
    (hloan_rel : Ω_r.lookup h_sloan = some (.loanShr ℓ₀ v₀))
    (hupd_rel : Ω_r.update h_sloan (.loc ℓ₀ v₀) = some Ω_l) :
    ¬ Ω_r.containsBorrowShrRes ℓ ↔ ¬ Ω_l.containsBorrowShrRes ℓ := by
  constructor
  · intro hno
    have hv := State.lookup_not_containsBorrowShrRes hno hloan_rel
    exact State.update_not_containsBorrowShrRes (w := .loc ℓ₀ v₀) hno hv hupd_rel
  · intro hno
    have hlook_l := State.lookup_of_update hupd_rel
    have hv := State.lookup_not_containsBorrowShrRes hno hlook_l
    have hupd_r : Ω_l.update h_sloan (.loanShr ℓ₀ v₀) = some Ω_r := by
      rw [State.update_idem hupd_rel, State.update_self_of_lookup hloan_rel]
    exact State.update_not_containsBorrowShrRes (w := .loanShr ℓ₀ v₀) hno hv hupd_r

theorem StateRel.sharedLoanToLoc_not_containsPtr
    {Ω_l Ω_r : State} {h_sloan : Hole} {ℓ₀ ℓ : Loan} {v₀ : Val}
    (hloan_rel : Ω_r.lookup h_sloan = some (.loanShr ℓ₀ v₀))
    (hupd_rel : Ω_r.update h_sloan (.loc ℓ₀ v₀) = some Ω_l)
    (hno : ¬ Ω_r.containsPtr ℓ) :
    ¬ Ω_l.containsPtr ℓ := by
  have hv := State.lookup_not_containsPtr hno hloan_rel
  exact State.update_not_containsPtr (w := .loc ℓ₀ v₀) hno hv hupd_rel

theorem StateRel.sharedLoanToLoc_freshLoan
    {Ω_l Ω_r : State} {h_sloan : Hole} {ℓ₀ ℓ : Loan} {v₀ : Val}
    (hloan_rel : Ω_r.lookup h_sloan = some (.loanShr ℓ₀ v₀))
    (hupd_rel : Ω_r.update h_sloan (.loc ℓ₀ v₀) = some Ω_l)
    (hfresh : Ω_r.FreshLoan ℓ) :
    Ω_l.FreshLoan ℓ := by
  have hv := State.lookup_not_containsLoan hfresh hloan_rel
  exact State.update_freshLoan (w := .loc ℓ₀ v₀) hfresh hv hupd_rel

theorem StateRel.sharedLoanToLoc_exists_loanShr
    {Ω_l Ω_r : State} {h_sloan h_loan : Hole} {ℓ₀ ℓ : Loan} {v₀ v' : Val}
    (hloan_rel : Ω_r.lookup h_sloan = some (.loanShr ℓ₀ v₀))
    (hupd_rel : Ω_r.update h_sloan (.loc ℓ₀ v₀) = some Ω_l)
    (hnoBor_rel : ¬ Ω_l.containsBorrowShrRes ℓ₀)
    (hloan : Ω_r.lookup h_loan = some (.loanShr ℓ v'))
    (hne : h_loan ≠ h_sloan) :
    ∃ h_loan_l v'_l, Ω_l.lookup h_loan_l = some (.loanShr ℓ v'_l) := by
  by_cases hp : h_loan.IsPrefixOf h_sloan
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hne rfl)
    · have hδ : δ = .loanShr := by
        cases δ <;> try rfl
        all_goals
          rw [State.lookup_append hloan, Val.lookup_prepend] at hloan_rel
          simp [Val.lookup] at hloan_rel
      subst hδ
      rw [Hole.append_prepend] at hupd_rel
      have hlook_step : Ω_r.lookup (h_loan.step .loanShr) = some v' := by
        simp [State.lookup, hloan]
      obtain ⟨v'_l, _, hupd_step⟩ := State.update_append_inv hlook_step vh' hupd_rel
      have hupd_h : Ω_r.update h_loan (.loanShr ℓ v'_l) = some Ω_l := by
        simpa [State.update, hloan] using hupd_step
      exact ⟨h_loan, v'_l, State.lookup_of_update hupd_h⟩
  · obtain ⟨hlook_l, _⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan_rel hupd_rel hnoBor_rel hloan hp
    exact ⟨h_loan.replaceStepAt h_sloan .loanShr .loc, v', hlook_l⟩

/-- `Reorg .hlplPlus` preserves `StateRel.sharedLoanToLoc` (either collapsing to `=` or remaining
    a `sharedLoanToLoc` step). -/
theorem StateRel.sharedLoanToLoc_reorg
    {Ω_l Ω_r Ω'_r : State} {h_sloan : Hole} {ℓ₀ : Loan} {v₀ : Val}
    (hloan_rel : Ω_r.lookup h_sloan = some (.loanShr ℓ₀ v₀))
    (hupd_rel : Ω_r.update h_sloan (.loc ℓ₀ v₀) = some Ω_l)
    (hnoBor_rel : ¬ Ω_l.containsBorrowShrRes ℓ₀)
    (hreorg : Reorg .hlplPlus Ω_r Ω'_r) :
    ∃ Ω'_l, Reorg .hlplPlus Ω_l Ω'_l ∧
      (Ω'_l = Ω'_r ∨
        ∃ h_sloan' v₀',
          Ω'_r.lookup h_sloan' = some (.loanShr ℓ₀ v₀') ∧
          Ω'_r.update h_sloan' (.loc ℓ₀ v₀') = some Ω'_l ∧
          ¬ Ω'_l.containsBorrowShrRes ℓ₀) := by
  induction hreorg generalizing Ω_l h_sloan v₀ with
  | @endPointer Ω₀ Ω' h ℓ hm hlook hupd =>
    have hne := Hole.ne_of_lookup_ne hlook hloan_rel nofun
    have hnot_pref := Hole.not_isPrefixOf_of_lookup_isAtomic_ne hlook (Val.isAtomic_ptr ℓ) hloan_rel hne
    obtain ⟨hlook_l, hcomm⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan_rel hupd_rel hnoBor_rel hlook hnot_pref
    obtain ⟨v₀', Ω'_l, hupd_l, hloan'_rel, hupd'_rel, hnoBor', _⟩ := hcomm hupd rfl
    exact ⟨Ω'_l, .endPointer hm hlook_l hupd_l, Or.inr ⟨h_sloan, v₀', hloan'_rel, hupd'_rel, hnoBor'⟩⟩
  | @endSharedReservedBorrow Ω₀ Ω' h h_loan ℓ v v' hm hlook hv hnotInBor hloan hupd =>
    have hnoBor₀_r : ¬ Ω₀.containsBorrowShrRes ℓ₀ :=
      (StateRel.sharedLoanToLoc_not_containsBorrowShrRes_iff hloan_rel hupd_rel).mpr hnoBor_rel
    have hbor_r : Ω₀.containsBorrowShrRes ℓ := State.containsBorrowShrRes_of_lookup hlook hv
    have hne_loan : h_loan ≠ h_sloan := by
      rintro rfl
      rw [hloan] at hloan_rel
      injection hloan_rel with h_eq
      injection h_eq with hℓ_eq _
      subst hℓ_eq
      exact hnoBor₀_r hbor_r
    obtain ⟨h_loan_l, v'_l, hloan_l⟩ := StateRel.sharedLoanToLoc_exists_loanShr hloan_rel hupd_rel hnoBor_rel hloan hne_loan
    have hatom : v.IsAtomic := by
      rcases hv with rfl | rfl
      · exact Val.isAtomic_borrowShr ℓ
      · exact Val.isAtomic_borrowRes ℓ
    have hne_h : h ≠ h_sloan := by
      rcases hv with rfl | rfl <;> exact Hole.ne_of_lookup_ne hlook hloan_rel nofun
    have hnot_pref := Hole.not_isPrefixOf_of_lookup_isAtomic_ne hlook hatom hloan_rel hne_h
    obtain ⟨hlook_l, hcomm⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan_rel hupd_rel hnoBor_rel hlook hnot_pref
    obtain ⟨v₀', Ω'_l, hupd_l, hloan'_rel, hupd'_rel, hnoBor', _⟩ := hcomm hupd rfl
    have hnotInBor_l : (h.replaceStepAt h_sloan .loanShr .loc).insideBorrowedValue = Bool.false := by
      rw [Hole.replaceStepAt_eq_self_of_not_step_isPrefixOf
            (Hole.not_step_loanShr_isPrefixOf_of_not_insideBorrowedValue hnotInBor), hnotInBor]
    exact ⟨Ω'_l, .endSharedReservedBorrow hm hlook_l hv hnotInBor_l hloan_l hupd_l,
      Or.inr ⟨h_sloan, v₀', hloan'_rel, hupd'_rel, hnoBor'⟩⟩
  | @sharedLoanToLoc Ω₀ Ω' h ℓ v hm hlook hnoBor hupd =>
    have hnoBor₀_r : ¬ Ω₀.containsBorrowShrRes ℓ₀ :=
      (StateRel.sharedLoanToLoc_not_containsBorrowShrRes_iff hloan_rel hupd_rel).mpr hnoBor_rel
    by_cases heq : h = h_sloan
    · subst heq
      rw [hlook] at hloan_rel
      injection hloan_rel with h_eq
      injection h_eq with hℓ_eq hv_eq
      subst hℓ_eq hv_eq
      rw [hupd] at hupd_rel
      injection hupd_rel with hΩ_eq
      subst hΩ_eq
      exact ⟨Ω', .none Ω', Or.inl rfl⟩
    · by_cases hp : h.IsPrefixOf h_sloan
      · have hnot_pref := Hole.not_isPrefixOf_of_isPrefixOf_ne hp heq
        have hnoBor'_r : ¬ Ω'.containsBorrowShrRes ℓ :=
          (StateRel.sharedLoanToLoc_not_containsBorrowShrRes_iff hlook hupd).mp hnoBor
        obtain ⟨hlook'_s, hcomm⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hlook hupd hnoBor'_r hloan_rel hnot_pref
        have hw := State.lookup_not_containsBorrowShrRes hnoBor hloan_rel
        obtain ⟨v', Ω'_l, hupd'_s, hlook_l, hupd_l, _, _⟩ := hcomm hupd_rel hw
        have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ :=
          (StateRel.sharedLoanToLoc_not_containsBorrowShrRes_iff hloan_rel hupd_rel).mp hnoBor
        have hnoBor'_l : ¬ Ω'_l.containsBorrowShrRes ℓ₀ :=
          (StateRel.sharedLoanToLoc_not_containsBorrowShrRes_iff hlook_l hupd_l).mp hnoBor_rel
        exact ⟨Ω'_l, .sharedLoanToLoc hm hlook_l hnoBor_l hupd_l,
          Or.inr ⟨h_sloan.replaceStepAt h .loanShr .loc, v₀, hlook'_s, hupd'_s, hnoBor'_l⟩⟩
      · obtain ⟨hlook_l, hcomm⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan_rel hupd_rel hnoBor_rel hlook hp
        have hw := State.lookup_not_containsBorrowShrRes hnoBor₀_r hlook
        obtain ⟨v₀', Ω'_l, hupd_l, hloan'_rel, hupd'_rel, hnoBor', _⟩ := hcomm hupd hw
        have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ :=
          (StateRel.sharedLoanToLoc_not_containsBorrowShrRes_iff hloan_rel hupd_rel).mp hnoBor
        exact ⟨Ω'_l, .sharedLoanToLoc hm hlook_l hnoBor_l hupd_l,
          Or.inr ⟨h_sloan, v₀', hloan'_rel, hupd'_rel, hnoBor'⟩⟩
  | @endSharedLoan Ω₀ Ω' h ℓ v hm hlook hnoBor hnoPtr hupd =>
    have hnoBor₀_r : ¬ Ω₀.containsBorrowShrRes ℓ₀ :=
      (StateRel.sharedLoanToLoc_not_containsBorrowShrRes_iff hloan_rel hupd_rel).mpr hnoBor_rel
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ :=
      (StateRel.sharedLoanToLoc_not_containsBorrowShrRes_iff hloan_rel hupd_rel).mp hnoBor
    have hnoPtr_l : ¬ Ω_l.containsPtr ℓ :=
      StateRel.sharedLoanToLoc_not_containsPtr hloan_rel hupd_rel (hnoPtr rfl)
    by_cases heq : h = h_sloan
    · subst heq
      rw [hlook] at hloan_rel
      injection hloan_rel with h_eq
      injection h_eq with hℓ_eq hv_eq
      subst hℓ_eq hv_eq
      have hlook_l := State.lookup_of_update hupd_rel
      have hupd_l : Ω_l.update h v = some Ω' := by
        rw [State.update_idem hupd_rel, hupd]
      exact ⟨Ω', .endLoc (Or.inr rfl) hlook_l hnoPtr_l (fun _ => hnoBor_l) hupd_l, Or.inl rfl⟩
    · by_cases hp : h.IsPrefixOf h_sloan
      · have hnot_pref := Hole.not_isPrefixOf_of_isPrefixOf_ne hp heq
        obtain ⟨hlook'_s, hcomm⟩ := State.unwrap_loanShr_comm_of_not_isPrefixOf hlook hupd hloan_rel hnot_pref
        obtain ⟨v_l, Ω'_l, _, hlook_l, hupd_l, hupd'_s⟩ := hcomm hupd_rel
        have hnoBor'_l : ¬ Ω'_l.containsBorrowShrRes ℓ₀ := by
          have hv_l := State.lookup_not_containsBorrowShrRes hnoBor_rel hlook_l
          exact State.update_not_containsBorrowShrRes (w := v_l) hnoBor_rel hv_l hupd_l
        exact ⟨Ω'_l, .endSharedLoan hm hlook_l hnoBor_l (fun _ => hnoPtr_l) hupd_l,
          Or.inr ⟨h_sloan.unwrapStepAt h .loanShr, v₀, hlook'_s, hupd'_s, hnoBor'_l⟩⟩
      · obtain ⟨hlook_l, hcomm⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan_rel hupd_rel hnoBor_rel hlook hp
        have hw := State.lookup_not_containsBorrowShrRes hnoBor₀_r hlook
        obtain ⟨v₀', Ω'_l, hupd_l, hloan'_rel, hupd'_rel, hnoBor', _⟩ := hcomm hupd hw
        exact ⟨Ω'_l, .endSharedLoan hm hlook_l hnoBor_l (fun _ => hnoPtr_l) hupd_l,
          Or.inr ⟨h_sloan, v₀', hloan'_rel, hupd'_rel, hnoBor'⟩⟩
  | @endLoc Ω₀ Ω' h ℓ v hm hlook hnoPtr hnoBor hupd =>
    have hnoBor₀_r : ¬ Ω₀.containsBorrowShrRes ℓ₀ :=
      (StateRel.sharedLoanToLoc_not_containsBorrowShrRes_iff hloan_rel hupd_rel).mpr hnoBor_rel
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ :=
      (StateRel.sharedLoanToLoc_not_containsBorrowShrRes_iff hloan_rel hupd_rel).mp (hnoBor rfl)
    have hnoPtr_l : ¬ Ω_l.containsPtr ℓ :=
      StateRel.sharedLoanToLoc_not_containsPtr hloan_rel hupd_rel hnoPtr
    have hne := Hole.ne_of_lookup_ne hlook hloan_rel nofun
    by_cases hp : h.IsPrefixOf h_sloan
    · have hnot_pref := Hole.not_isPrefixOf_of_isPrefixOf_ne hp hne
      obtain ⟨hlook'_s, hcomm⟩ := State.unwrap_loc_comm_of_not_isPrefixOf hlook hupd hloan_rel hnot_pref
      obtain ⟨v_l, Ω'_l, _, hlook_l, hupd_l, hupd'_s⟩ := hcomm hupd_rel
      have hnoBor'_l : ¬ Ω'_l.containsBorrowShrRes ℓ₀ := by
        have hv_l := State.lookup_not_containsBorrowShrRes hnoBor_rel hlook_l
        exact State.update_not_containsBorrowShrRes (w := v_l) hnoBor_rel hv_l hupd_l
      exact ⟨Ω'_l, .endLoc hm hlook_l hnoPtr_l (fun _ => hnoBor_l) hupd_l,
        Or.inr ⟨h_sloan.unwrapStepAt h .loc, v₀, hlook'_s, hupd'_s, hnoBor'_l⟩⟩
    · obtain ⟨hlook_l, hcomm⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan_rel hupd_rel hnoBor_rel hlook hp
      have hw := State.lookup_not_containsBorrowShrRes hnoBor₀_r hlook
      obtain ⟨v₀', Ω'_l, hupd_l, hloan'_rel, hupd'_rel, hnoBor', _⟩ := hcomm hupd hw
      exact ⟨Ω'_l, .endLoc hm hlook_l hnoPtr_l (fun _ => hnoBor_l) hupd_l,
        Or.inr ⟨h_sloan, v₀', hloan'_rel, hupd'_rel, hnoBor'⟩⟩
  | @endMutBorrow Ω₀ Ω₁ Ω' h_loan h_bor ℓ τ v hm hloan hbor hnotInBor hvalid hupd₁ hupd₂ hsize =>
    have hnoBor₀_r : ¬ Ω₀.containsBorrowShrRes ℓ₀ :=
      (StateRel.sharedLoanToLoc_not_containsBorrowShrRes_iff hloan_rel hupd_rel).mpr hnoBor_rel
    have hne_loan := Hole.ne_of_lookup_ne hloan hloan_rel nofun
    have hnot_pref_loan := Hole.not_isPrefixOf_of_lookup_isAtomic_ne hloan (Val.isAtomic_loanMut ℓ) hloan_rel hne_loan
    have hnot_pref_bor : ¬ h_bor.IsPrefixOf h_sloan :=
      Hole.not_isPrefixOf_of_canEndMutBor hbor hvalid hloan_rel rfl
    obtain ⟨hbor_l, hcomm₁⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan_rel hupd_rel hnoBor_rel hbor hnot_pref_bor
    obtain ⟨v₀₁, Ω₁_l, hupd₁_l, hloan₁_rel, hupd₁_rel, hnoBor₁_rel, _⟩ := hcomm₁ hupd₁ rfl
    have hdisj_lb : h_loan.Disjoint h_bor :=
      ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne hloan (Val.isAtomic_loanMut ℓ) hbor
        (Hole.ne_of_lookup_ne hloan hbor nofun),
       Hole.not_isPrefixOf_of_canEndMutBor hbor hvalid hloan rfl⟩
    have hloan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_lb.symm hupd₁, hloan]
    obtain ⟨hloan₁_l, hcomm₂⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan₁_rel hupd₁_rel hnoBor₁_rel hloan₁ hnot_pref_loan
    have hloan_l : Ω_l.lookup (h_loan.replaceStepAt h_sloan .loanShr .loc) = some (.loanMut ℓ τ) :=
      (StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan_rel hupd_rel hnoBor_rel hloan hnot_pref_loan).1
    have hw := State.lookup_not_containsBorrowShrRes hnoBor₀_r hbor
    obtain ⟨v₀', Ω'_l, hupd₂_l, hloan'_rel, hupd'_rel, hnoBor', _⟩ := hcomm₂ hupd₂ hw
    have hnotInBor_l : (h_bor.replaceStepAt h_sloan .loanShr .loc).insideBorrowedValue = Bool.false := by
      rw [Hole.replaceStepAt_eq_self_of_not_step_isPrefixOf
            (Hole.not_step_loanShr_isPrefixOf_of_not_insideBorrowedValue hnotInBor), hnotInBor]
    exact ⟨Ω'_l, .endMutBorrow hm hloan_l hbor_l hnotInBor_l hvalid hupd₁_l hupd₂_l hsize,
      Or.inr ⟨h_sloan, v₀', hloan'_rel, hupd'_rel, hnoBor'⟩⟩
  | @activateReserved Ω₀ Ω₁ Ω₂ Ω₃ Ω' h_loan h_bor ℓ τ v hm hloan hbor hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    have hnoBor₀_r : ¬ Ω₀.containsBorrowShrRes ℓ₀ :=
      (StateRel.sharedLoanToLoc_not_containsBorrowShrRes_iff hloan_rel hupd_rel).mpr hnoBor_rel
    have hbor_r : Ω₀.containsBorrowShrRes ℓ := State.containsBorrowShrRes_of_lookup hbor (Or.inr rfl)
    have hne_loan : h_loan ≠ h_sloan := by
      rintro rfl
      rw [hloan] at hloan_rel
      injection hloan_rel with h_eq
      injection h_eq with hℓ_eq _
      subst hℓ_eq
      exact hnoBor₀_r hbor_r
    have hnot_pref_loan : ¬ h_loan.IsPrefixOf h_sloan := by
      intro hp
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · exact hne_loan rfl
      · have hδ : δ = .loanShr := by
          cases δ <;> try rfl
          all_goals
            rw [State.lookup_append hloan, Val.lookup_prepend] at hloan_rel
            simp [Val.lookup] at hloan_rel
        subst hδ
        rw [Hole.append_prepend] at hloan_rel
        have hstep : Ω₀.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
        rw [State.lookup_append hstep vh'] at hloan_rel
        have hcon := Val.lookup_canEndMutBor hvalid hloan_rel
        simp [Val.canEndMutBor] at hcon
    have hne_bor := Hole.ne_of_lookup_ne hbor hloan_rel nofun
    have hnot_pref_bor := Hole.not_isPrefixOf_of_lookup_isAtomic_ne hbor (Val.isAtomic_borrowRes ℓ) hloan_rel hne_bor
    have hne_bl := Hole.ne_of_lookup_ne hbor hloan nofun
    have hdisj_bl : h_bor.Disjoint h_loan :=
      ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne hbor (Val.isAtomic_borrowRes ℓ) hloan hne_bl,
       fun hp => by
         obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
         rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
         · exact hne_bl.symm rfl
         · have hδ : δ = .loanShr := by
             cases δ <;> try rfl
             all_goals
               rw [State.lookup_append hloan, Val.lookup_prepend] at hbor
               simp [Val.lookup] at hbor
           subst hδ
           rw [Hole.append_prepend] at hbor
           have hstep : Ω₀.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
           rw [State.lookup_append hstep vh'] at hbor
           have hcon := Val.lookup_canEndMutBor hvalid hbor
           simp [Val.canEndMutBor] at hcon⟩
    have hloan₁ : Ω₁.lookup h_loan = some (.loanShr ℓ v) := by
      rw [State.lookup_of_update_disjoint hdisj_bl hclear₁, hloan]
    have hloan₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v) := by
      rw [State.lookup_of_update_disjoint hdisj_bl hupd₁, hloan]
    have hw := State.lookup_not_containsBorrowShrRes hnoBor₀_r hloan
    have hw_bor : (Val.borrowMut ℓ v).containsBorrowShrRes ℓ₀ = Bool.false := hw
    obtain ⟨hbor_l, hcomm_c₁⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan_rel hupd_rel hnoBor_rel hbor hnot_pref_bor
    obtain ⟨v₀_c₁, Ω₁_l, hclear₁_l, hloan_c₁, hupd_c₁, hnoBor_c₁, _⟩ := hcomm_c₁ hclear₁ rfl
    obtain ⟨_, hcomm_c₂⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan_c₁ hupd_c₁ hnoBor_c₁ hloan₁ hnot_pref_loan
    obtain ⟨v₀_c₂, Ω₂_l, hclear₂_l, hloan_c₂, hupd_c₂, _, _⟩ := hcomm_c₂ hclear₂ hw
    have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
      StateRel.sharedLoanToLoc_freshLoan hloan_c₂ hupd_c₂ hnoLoan
    obtain ⟨hloan_l, _⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan_rel hupd_rel hnoBor_rel hloan hnot_pref_loan
    obtain ⟨_, hcomm_u₁⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan_rel hupd_rel hnoBor_rel hbor hnot_pref_bor
    obtain ⟨v₀_u₁, Ω₃_l, hupd₁_l, hloan_u₁, hupd_u₁, hnoBor_u₁, _⟩ := hcomm_u₁ hupd₁ hw_bor
    obtain ⟨_, hcomm_u₂⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan_u₁ hupd_u₁ hnoBor_u₁ hloan₃ hnot_pref_loan
    obtain ⟨v₀', Ω'_l, hupd₂_l, hloan'_rel, hupd'_rel, hnoBor', _⟩ := hcomm_u₂ hupd₂ rfl
    have hnotInShr_l : (h_loan.replaceStepAt h_sloan .loanShr .loc).insideSharedValue = Bool.false := by
      rw [Hole.replaceStepAt_eq_self_of_not_step_isPrefixOf
            (Hole.not_step_loanShr_isPrefixOf_of_not_insideSharedValue hnotInShr), hnotInShr]
    exact ⟨Ω'_l, .activateReserved hm hloan_l hbor_l hvalid hnotInShr_l hclear₁_l hclear₂_l hnoLoan_l hupd₁_l hupd₂_l hsize,
      Or.inr ⟨h_sloan, v₀', hloan'_rel, hupd'_rel, hnoBor'⟩⟩
  | @seq Ω₀ Ω₁ Ω₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨Ω₁_l, hr₁, hrel₁⟩ := ih₁ hloan_rel hupd_rel hnoBor_rel
    rcases hrel₁ with rfl | ⟨h_sloan', v₀', hloan', hupd', hnoBor'⟩
    · exact ⟨Ω₂, .seq hr₁ h₂, Or.inl rfl⟩
    · obtain ⟨Ω₂_l, hr₂, hrel₂⟩ := ih₂ hloan' hupd' hnoBor'
      exact ⟨Ω₂_l, .seq hr₁ hr₂, hrel₂⟩
  | none Ω₀ =>
    exact ⟨Ω_l, .none Ω_l, Or.inr ⟨h_sloan, v₀, hloan_rel, hupd_rel, hnoBor_rel⟩⟩

/-! ## Commutation of `endMutBorrow` and `activateReserved` with Subholes -/

theorem State.endMutBorrow_comm_of_isPrefixOf
    {Ω₀ Ω₁ Ω' : State} {h_loan h_bor h' : Hole} {ℓ : Loan} {v u : Val} {τ : Ty}
    (hloan : Ω₀.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω₀.lookup h_bor = some (.borrowMut ℓ v))
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω₀.update h_bor .bot = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hlook' : Ω₀.lookup h' = some u)
    (hp : h_bor.IsPrefixOf h')
    (hne : h' ≠ h_bor) :
    ∃ vh : ValHole,
      h' = (h_bor.step .borrowMut).append vh ∧
      v.lookup vh = some u ∧
      Ω'.lookup (h_loan.append vh) = some u ∧
      ∀ {w : Val} {Ω₀_l : State},
        Ω₀.update h' w = some Ω₀_l →
        ∃ v_l Ω'_l,
          v.update vh w = some v_l ∧
          Ω₀_l.lookup h_loan = some (.loanMut ℓ τ) ∧
          Ω₀_l.lookup h_bor = some (.borrowMut ℓ v_l) ∧
          Ω₀_l.update h_bor .bot = some Ω₁ ∧
          Ω₁.update h_loan v_l = some Ω'_l ∧
          Ω'.update (h_loan.append vh) w = some Ω'_l := by
  obtain ⟨vh₀, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ, vh, rfl⟩
  · exact False.elim (hne rfl)
  · have hδ : δ = .borrowMut := by
      cases δ <;> try rfl
      all_goals
        rw [State.lookup_append hbor, Val.lookup_prepend] at hlook'
        simp [Val.lookup] at hlook'
    subst hδ
    rw [Hole.append_prepend] at hlook' ⊢
    have hlook_step : Ω₀.lookup (h_bor.step .borrowMut) = some v := by
      simp [State.lookup, hbor]
    have hv_u : v.lookup vh = some u := by
      rw [← State.lookup_append hlook_step vh]; exact hlook'
    have hlook'_loan : Ω'.lookup h_loan = some v :=
      State.lookup_of_update hupd₂
    have hlook'_vh : Ω'.lookup (h_loan.append vh) = some u := by
      rw [State.lookup_append hlook'_loan vh, hv_u]
    have hdisj_lb : h_loan.Disjoint h_bor :=
      ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne hloan (Val.isAtomic_loanMut ℓ) hbor
        (Hole.ne_of_lookup_ne hloan hbor nofun),
       Hole.not_isPrefixOf_of_canEndMutBor hbor hvalid hloan rfl⟩
    refine ⟨vh, rfl, hv_u, hlook'_vh, ?_⟩
    intro w Ω₀_l hupd_h'
    obtain ⟨v_l, hv_upd, hupd_step⟩ := State.update_append_inv hlook_step vh hupd_h'
    have hupd_bor_l : Ω₀.update h_bor (.borrowMut ℓ v_l) = some Ω₀_l := by
      simpa [State.update, hbor] using hupd_step
    have hbor_l := State.lookup_of_update hupd_bor_l
    have hloan_l : Ω₀_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_lb.symm hupd_bor_l, hloan]
    have hupd₁_l : Ω₀_l.update h_bor .bot = some Ω₁ := by
      rw [State.update_idem hupd_bor_l, hupd₁]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hlook'_loan v_l
    rw [State.update_idem hupd₂] at hupd₂_l
    have hupd'_vh : Ω'.update (h_loan.append vh) w = some Ω'_l := by
      rw [State.update_append hlook'_loan vh hv_upd, State.update_idem hupd₂, hupd₂_l]
    exact ⟨v_l, Ω'_l, hv_upd, hloan_l, hbor_l, hupd₁_l, hupd₂_l, hupd'_vh⟩

theorem State.activateReserved_comm_of_isPrefixOf
    {Ω₀ Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_bor h' : Hole} {ℓ : Loan} {v u : Val} {τ : Ty}
    (hloan : Ω₀.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω₀.lookup h_bor = some (.borrowRes ℓ))
    (hvalid : v.canEndMutBor = Bool.true)
    (hclear₁ : Ω₀.update h_bor .bot = some Ω₁)
    (hclear₂ : Ω₁.update h_loan v = some Ω₂)
    (hupd₁ : Ω₀.update h_bor (.borrowMut ℓ v) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hlook' : Ω₀.lookup h' = some u)
    (hp : h_loan.IsPrefixOf h')
    (hne : h' ≠ h_loan) :
    ∃ vh : ValHole,
      h' = (h_loan.step .loanShr).append vh ∧
      v.lookup vh = some u ∧
      Ω'.lookup ((h_bor.step .borrowMut).append vh) = some u ∧
      ∀ {w : Val} {Ω₀_l : State},
        Ω₀.update h' w = some Ω₀_l →
        ∃ v_l Ω₁_l Ω₂_l Ω₃_l Ω'_l,
          v.update vh w = some v_l ∧
          Ω₀_l.lookup h_loan = some (.loanShr ℓ v_l) ∧
          Ω₀_l.lookup h_bor = some (.borrowRes ℓ) ∧
          Ω₀_l.update h_bor .bot = some Ω₁_l ∧
          Ω₁_l.update h_loan v_l = some Ω₂_l ∧
          Ω₂.update (h_loan.append vh) w = some Ω₂_l ∧
          Ω₀_l.update h_bor (.borrowMut ℓ v_l) = some Ω₃_l ∧
          Ω₃_l.update h_loan (.loanMut ℓ τ) = some Ω'_l ∧
          Ω'.update ((h_bor.step .borrowMut).append vh) w = some Ω'_l := by
  obtain ⟨vh₀, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ, vh, rfl⟩
  · exact False.elim (hne rfl)
  · have hδ : δ = .loanShr := by
      cases δ <;> try rfl
      all_goals
        rw [State.lookup_append hloan, Val.lookup_prepend] at hlook'
        simp [Val.lookup] at hlook'
    subst hδ
    rw [Hole.append_prepend] at hlook' ⊢
    have hlook_step : Ω₀.lookup (h_loan.step .loanShr) = some v := by
      simp [State.lookup, hloan]
    have hv_u : v.lookup vh = some u := by
      rw [← State.lookup_append hlook_step vh]; exact hlook'
    have hne_bl := Hole.ne_of_lookup_ne hbor hloan nofun
    have hdisj_bl : h_bor.Disjoint h_loan :=
      ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne hbor (Val.isAtomic_borrowRes ℓ) hloan hne_bl,
       fun hp' => by
         obtain ⟨vh', rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
         rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ', vh'', rfl⟩
         · exact hne_bl.symm rfl
         · have hδ' : δ' = .loanShr := by
             cases δ' <;> try rfl
             all_goals
               rw [State.lookup_append hloan, Val.lookup_prepend] at hbor
               simp [Val.lookup] at hbor
           subst hδ'
           rw [Hole.append_prepend, State.lookup_append hlook_step vh''] at hbor
           have hcon := Val.lookup_canEndMutBor hvalid hbor
           simp [Val.canEndMutBor] at hcon⟩
    have hlook'_bor : Ω'.lookup h_bor = some (.borrowMut ℓ v) := by
      rw [State.lookup_of_update_disjoint hdisj_bl.symm hupd₂, State.lookup_of_update hupd₁]
    have hlook'_step : Ω'.lookup (h_bor.step .borrowMut) = some v := by
      simp [State.lookup, hlook'_bor]
    have hlook'_vh : Ω'.lookup ((h_bor.step .borrowMut).append vh) = some u := by
      rw [State.lookup_append hlook'_step vh, hv_u]
    refine ⟨vh, rfl, hv_u, hlook'_vh, ?_⟩
    intro w Ω₀_l hupd_h'
    obtain ⟨v_l, hv_upd, hupd_step⟩ := State.update_append_inv hlook_step vh hupd_h'
    have hupd_loan_l : Ω₀.update h_loan (.loanShr ℓ v_l) = some Ω₀_l := by
      simpa [State.update, hloan] using hupd_step
    have hloan_l := State.lookup_of_update hupd_loan_l
    have hbor_l : Ω₀_l.lookup h_bor = some (.borrowRes ℓ) := by
      rw [State.lookup_of_update_disjoint hdisj_bl.symm hupd_loan_l, hbor]
    obtain ⟨Ω₁_l, hupd_c₁_loan, hclear₁_l⟩ :=
      State.update_comm_of_disjoint hdisj_bl hclear₁ hupd_loan_l
    have hlook_c₂ : Ω₂.lookup h_loan = some v := State.lookup_of_update hclear₂
    obtain ⟨Ω₂_l, hclear₂_l, _⟩ := State.update_lookup_self hlook_c₂ v_l
    rw [State.update_idem hclear₂, ← State.update_idem hupd_c₁_loan] at hclear₂_l
    have hupd₂_vh : Ω₂.update (h_loan.append vh) w = some Ω₂_l := by
      rw [State.update_append hlook_c₂ vh hv_upd, State.update_idem hclear₂,
          ← State.update_idem hupd_c₁_loan, hclear₂_l]
    obtain ⟨Ω₃_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_l)
    have hloan_in_₃l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_l) := by
      rw [State.lookup_of_update_disjoint hdisj_bl hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_in_₃l (.loanMut ℓ τ)
    have hupd'_step : Ω'.update (h_bor.step .borrowMut) v_l = some Ω'_l := by
      simp only [State.update, hlook'_bor]
      obtain ⟨Ω_mid, h_mid₁, _⟩ := State.update_lookup_self hbor (.borrowMut ℓ v_l)
      obtain ⟨Ω₃_mid, hcomm_a, hcomm_b⟩ :=
        State.update_comm_of_disjoint hdisj_bl h_mid₁ hupd_loan_l
      rw [hupd₁_l] at hcomm_b
      injection hcomm_b with h_eq; subst h_eq
      have h_mid₃ : Ω_mid.update h_loan (.loanMut ℓ τ) = some Ω'_l := by
        rw [← State.update_idem hcomm_a, hupd₂_l]
      have h_mid₁' : Ω₃.update h_bor (.borrowMut ℓ v_l) = some Ω_mid := by
        rw [State.update_idem hupd₁, h_mid₁]
      obtain ⟨Ω_end, h_end₁, h_end₂⟩ :=
        State.update_comm_of_disjoint hdisj_bl.symm hupd₂ h_mid₁'
      rw [h_mid₃] at h_end₂
      injection h_end₂ with h_eq; subst h_eq
      exact h_end₁
    have hupd'_vh : Ω'.update ((h_bor.step .borrowMut).append vh) w = some Ω'_l := by
      rw [State.update_append hlook'_step vh hv_upd, hupd'_step]
    exact ⟨v_l, Ω₁_l, Ω₂_l, Ω₃_l, Ω'_l, hv_upd, hloan_l, hbor_l,
      hclear₁_l, hclear₂_l, hupd₂_vh, hupd₁_l, hupd₂_l, hupd'_vh⟩

/-! ## `StateRel.mergeLocs` Preservation Under `Reorg .hlplPlus` -/

@[simp]
theorem Val.substLoan_self (v : Val) (ℓ : Loan) : v.substLoan ℓ ℓ = v := by
  induction v <;> simp_all [Val.substLoan]

@[simp]
theorem State.substLoan_self (Ω : State) (ℓ : Loan) : Ω.substLoan ℓ ℓ = Ω := by
  apply State.ext; intro id
  simp only [State.substLoan_apply]
  cases Ω id <;> simp [Val.substLoan_self]

theorem StateRel.mergeLocs_not_containsBorrowShrRes
    {Ω_r Ω₁ : State} {h_merge : Hole} {ℓ₀ ℓ₀' ℓ : Loan} {v₀ : Val}
    (hlook_rel : Ω_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)))
    (hupd_rel : Ω_r.update h_merge (.loc ℓ₀ v₀) = some Ω₁)
    (hne₀ : ℓ ≠ ℓ₀) (hne₀' : ℓ ≠ ℓ₀')
    (hno : ¬ Ω_r.containsBorrowShrRes ℓ) :
    ¬ (Ω₁.substLoan ℓ₀ ℓ₀').containsBorrowShrRes ℓ := by
  have hv := State.lookup_not_containsBorrowShrRes hno hlook_rel
  have hno₁ := State.update_not_containsBorrowShrRes (w := .loc ℓ₀ v₀) hno hv hupd_rel
  exact State.not_containsBorrowShrRes_substLoan_of_ne hne₀ hne₀' hno₁

theorem StateRel.mergeLocs_not_containsPtr
    {Ω_r Ω₁ : State} {h_merge : Hole} {ℓ₀ ℓ₀' ℓ : Loan} {v₀ : Val}
    (hlook_rel : Ω_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)))
    (hupd_rel : Ω_r.update h_merge (.loc ℓ₀ v₀) = some Ω₁)
    (hne₀ : ℓ ≠ ℓ₀) (hne₀' : ℓ ≠ ℓ₀')
    (hno : ¬ Ω_r.containsPtr ℓ) :
    ¬ (Ω₁.substLoan ℓ₀ ℓ₀').containsPtr ℓ := by
  have hv := State.lookup_not_containsPtr hno hlook_rel
  have hno₁ := State.update_not_containsPtr (w := .loc ℓ₀ v₀) hno hv hupd_rel
  exact State.not_containsPtr_substLoan_of_ne hne₀ hne₀' hno₁

theorem StateRel.mergeLocs_freshLoan
    {Ω_r Ω₁ : State} {h_merge : Hole} {ℓ₀ ℓ₀' ℓ : Loan} {v₀ : Val}
    (hlook_rel : Ω_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)))
    (hupd_rel : Ω_r.update h_merge (.loc ℓ₀ v₀) = some Ω₁)
    (hne₀ : ℓ ≠ ℓ₀) (hne₀' : ℓ ≠ ℓ₀')
    (hfresh : Ω_r.FreshLoan ℓ) :
    (Ω₁.substLoan ℓ₀ ℓ₀').FreshLoan ℓ := by
  have hv := State.lookup_not_containsLoan hfresh hlook_rel
  simp only [Val.containsLoan, Bool.or_eq_false_iff] at hv
  have hw : (Val.loc ℓ₀ v₀).containsLoan ℓ = Bool.false := by
    simp [Val.containsLoan, hv.1, hv.2.2]
  have hfresh₁ := State.update_freshLoan hfresh hw hupd_rel
  exact State.freshLoan_substLoan_of_ne hne₀ hne₀' hfresh₁

theorem StateRel.mergeLocs_not_containsNonPtrLoan_r
    {Ω_r Ω_clear : State} {h_merge : Hole} {ℓ₀ ℓ₀' : Loan} {v₀ : Val}
    (hlook_rel : Ω_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)))
    (hclear_rel : Ω_r.update h_merge v₀ = some Ω_clear)
    (hnoLoan : ¬ Ω_clear.containsNonPtrLoan ℓ₀)
    (hnoLoan' : ¬ Ω_clear.containsNonPtrLoan ℓ₀')
    {h : Hole} {u : Val} (hlook : Ω_r.lookup h = some u)
    (hnot_pref : ¬ h.IsPrefixOf (h_merge.step .loc)) :
    u.containsNonPtrLoan ℓ₀ = Bool.false ∧ u.containsNonPtrLoan ℓ₀' = Bool.false := by
  have hunary₁ : ∀ δ, δ ≠ .loc → (Val.loc ℓ₀ (.loc ℓ₀' v₀)).lookup (.step .here δ) = none := by
    intro δ hne; cases δ <;> try rfl
    exact False.elim (hne rfl)
  have hnot_pref_outer : ¬ h.IsPrefixOf h_merge := fun hp => hnot_pref (Or.inr hp)
  rcases Hole.trichotomy_of_lookup_unary hlook_rel hunary₁ hlook with ⟨vh, h_eq⟩ | ⟨vh, rfl⟩ | hdisj
  · exact False.elim (hnot_pref_outer (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩))
  · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hnot_pref (Hole.isPrefixOf_refl _))
    · have hlook_inner : Ω_r.lookup (h_merge.step .loc) = some (.loc ℓ₀' v₀) := by
        simp [State.lookup, hlook_rel]
      have hδ : δ = .loc := by
        cases δ <;> try rfl
        all_goals
          rw [State.lookup_append hlook_inner, Val.lookup_prepend] at hlook
          simp [Val.lookup] at hlook
      subst hδ
      rw [Hole.append_prepend] at hlook
      have hlook_step₂ : Ω_r.lookup ((h_merge.step .loc).step .loc) = some v₀ := by
        simp [State.lookup, hlook_rel]
      have hv₀_u : v₀.lookup vh' = some u := by
        rw [← State.lookup_append hlook_step₂ vh']; exact hlook
      have hlook_clear_m : Ω_clear.lookup h_merge = some v₀ :=
        State.lookup_of_update hclear_rel
      have hlook_clear : Ω_clear.lookup (h_merge.append vh') = some u := by
        rw [State.lookup_append hlook_clear_m vh', hv₀_u]
      exact ⟨State.lookup_not_containsNonPtrLoan hnoLoan hlook_clear,
             State.lookup_not_containsNonPtrLoan hnoLoan' hlook_clear⟩
  · have hlook_clear : Ω_clear.lookup h = some u := by
      rw [State.lookup_of_update_disjoint hdisj hclear_rel, hlook]
    exact ⟨State.lookup_not_containsNonPtrLoan hnoLoan hlook_clear,
           State.lookup_not_containsNonPtrLoan hnoLoan' hlook_clear⟩

theorem StateRel.mergeLocs_exists_loanShr
    {Ω_r Ω₁ Ω_clear : State} {h_merge h_loan : Hole} {ℓ₀ ℓ₀' ℓ : Loan} {v₀ v' : Val}
    (hlook_rel : Ω_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)))
    (hupd_rel : Ω_r.update h_merge (.loc ℓ₀ v₀) = some Ω₁)
    (hclear_rel : Ω_r.update h_merge v₀ = some Ω_clear)
    (hnoLoan : ¬ Ω_clear.containsNonPtrLoan ℓ₀)
    (hnoLoan' : ¬ Ω_clear.containsNonPtrLoan ℓ₀')
    (hloan : Ω_r.lookup h_loan = some (.loanShr ℓ v')) :
    ∃ h_loan_l v'_l, (Ω₁.substLoan ℓ₀ ℓ₀').lookup h_loan_l = some (.loanShr ℓ v'_l) := by
  have hne_m := Hole.ne_of_lookup_ne hloan hlook_rel nofun
  have hlook_inner : Ω_r.lookup (h_merge.step .loc) = some (.loc ℓ₀' v₀) := by
    simp [State.lookup, hlook_rel]
  have hne_s := Hole.ne_of_lookup_ne hloan hlook_inner nofun
  obtain ⟨_, hne₀'⟩ := StateRel.mergeLocs_topNonPtrLoan_ne hlook_rel hclear_rel hnoLoan hnoLoan'
    hloan rfl hne_m hne_s
  have hbeq : (ℓ == ℓ₀') = Bool.false := beq_false_of_ne hne₀'
  by_cases hp : h_loan.IsPrefixOf (h_merge.step .loc)
  · have hp_m : h_loan.IsPrefixOf h_merge := by
      rcases hp with rfl | hp_m
      · exact False.elim (hne_s rfl)
      · exact hp_m
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_m
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hne_m rfl)
    · have hδ : δ = .loanShr := by
        cases δ <;> try rfl
        all_goals
          rw [State.lookup_append hloan, Val.lookup_prepend] at hlook_rel
          simp [Val.lookup] at hlook_rel
      subst hδ
      rw [Hole.append_prepend] at hupd_rel
      have hlook_step : Ω_r.lookup (h_loan.step .loanShr) = some v' := by
        simp [State.lookup, hloan]
      obtain ⟨v'₁, _, hupd_step⟩ := State.update_append_inv hlook_step vh' hupd_rel
      have hupd_h : Ω_r.update h_loan (.loanShr ℓ v'₁) = some Ω₁ := by
        simpa [State.update, hloan] using hupd_step
      have hlook₁ := State.lookup_of_update hupd_h
      refine ⟨h_loan, v'₁.substLoan ℓ₀ ℓ₀', ?_⟩
      rw [State.lookup_substLoan, hlook₁]
      simp [Val.substLoan, hbeq]
  · obtain ⟨_, hlook_l, _⟩ := StateRel.mergeLocs_of_not_isPrefixOf
      hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hloan hp
    refine ⟨h_loan.unwrapStepAt h_merge .loc, v'.substLoan ℓ₀ ℓ₀', ?_⟩
    simpa [Val.substLoan, hbeq] using hlook_l

theorem Val.substLoan_of_not_containsLoan {v : Val} {ℓ₁ ℓ₂ : Loan}
    (h : v.containsLoan ℓ₂ = Bool.false) : v.substLoan ℓ₁ ℓ₂ = v := by
  induction v <;> simp_all [Val.containsLoan, Val.substLoan] <;> grind

theorem State.substLoan_of_freshLoan {Ω : State} {ℓ₁ ℓ₂ : Loan}
    (h : Ω.FreshLoan ℓ₂) : Ω.substLoan ℓ₁ ℓ₂ = Ω := by
  apply State.ext; intro id
  simp only [State.substLoan_apply]
  cases h_id : Ω id with
  | none => rfl
  | some v =>
    have hv := State.lookup_not_containsLoan h (h := .id id) h_id
    simp [Val.substLoan_of_not_containsLoan hv]

theorem Val.containsLoan_eq_containsPtr_or_containsNonPtrLoan (v : Val) (ℓ : Loan) :
    v.containsLoan ℓ = (v.containsPtr ℓ || v.containsNonPtrLoan ℓ) := by
  induction v <;> simp_all [Val.containsLoan, Val.containsPtr, Val.containsNonPtrLoan] <;> grind

theorem State.freshLoan_of_not_containsPtr_not_containsNonPtrLoan
    {Ω : State} {ℓ : Loan}
    (hnoPtr : ¬ Ω.containsPtr ℓ)
    (hnoLoan : ¬ Ω.containsNonPtrLoan ℓ) :
    Ω.FreshLoan ℓ := by
  rintro ⟨id, v, hlook, hcon⟩
  rw [Val.containsLoan_eq_containsPtr_or_containsNonPtrLoan, Bool.or_eq_true] at hcon
  rcases hcon with hptr | hnon
  · exact hnoPtr ⟨id, v, hlook, hptr⟩
  · exact hnoLoan ⟨id, v, hlook, hnon⟩

theorem StateRel.mergeLocs_endLoc_outer
    {Ω_r Ω₁ Ω_clear Ω_r' : State} {h_merge : Hole} {ℓ₀ ℓ₀' : Loan} {v₀ : Val}
    (hlook_rel : Ω_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)))
    (hupd_rel : Ω_r.update h_merge (.loc ℓ₀ v₀) = some Ω₁)
    (hclear_rel : Ω_r.update h_merge v₀ = some Ω_clear)
    (hnoLoan : ¬ Ω_clear.containsNonPtrLoan ℓ₀)
    (hnoPtr : ¬ Ω_r.containsPtr ℓ₀)
    (hupd : Ω_r.update h_merge (.loc ℓ₀' v₀) = some Ω_r') :
    Ω₁.substLoan ℓ₀ ℓ₀' = Ω_r' ∨
      (Ω_r'.FreshLoan ℓ₀ ∧ Ω₁.substLoan ℓ₀ ℓ₀' = Ω_r'.substLoan ℓ₀ ℓ₀') := by
  have hsub₁ := State.update_substLoan hupd_rel ℓ₀ ℓ₀'
  have hsub₂ := State.update_substLoan hupd ℓ₀ ℓ₀'
  have hv_eq : (Val.loc ℓ₀ v₀).substLoan ℓ₀ ℓ₀' = (Val.loc ℓ₀' v₀).substLoan ℓ₀ ℓ₀' := by
    simp [Val.substLoan]
  rw [hv_eq, hsub₂] at hsub₁
  injection hsub₁ with h_eq_sub
  by_cases h_eq_l : ℓ₀ = ℓ₀'
  · subst h_eq_l
    rw [State.substLoan_self] at h_eq_sub
    exact Or.inl h_eq_sub.symm
  · right
    refine ⟨?_, h_eq_sub.symm⟩
    have hv_ptr := State.lookup_not_containsPtr hnoPtr hlook_rel
    simp only [Val.containsPtr] at hv_ptr
    have hnoPtr_clear := State.update_not_containsPtr (w := v₀) hnoPtr hv_ptr hclear_rel
    have hfresh_clear := State.freshLoan_of_not_containsPtr_not_containsNonPtrLoan hnoPtr_clear hnoLoan
    have hlook_clear := State.lookup_of_update hclear_rel
    have hv₀_loan := State.lookup_not_containsLoan hfresh_clear hlook_clear
    have hw_loan : (Val.loc ℓ₀' v₀).containsLoan ℓ₀ = Bool.false := by
      simp [Val.containsLoan, beq_false_of_ne h_eq_l, hv₀_loan]
    have hupd_from_clear : Ω_clear.update h_merge (.loc ℓ₀' v₀) = some Ω_r' := by
      rw [State.update_idem hclear_rel, hupd]
    exact State.update_freshLoan hfresh_clear hw_loan hupd_from_clear

theorem StateRel.mergeLocs_endLoc_inner
    {Ω_r Ω₁ Ω_clear Ω_r' : State} {h_merge : Hole} {ℓ₀ ℓ₀' : Loan} {v₀ : Val}
    (hlook_rel : Ω_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)))
    (hupd_rel : Ω_r.update h_merge (.loc ℓ₀ v₀) = some Ω₁)
    (hclear_rel : Ω_r.update h_merge v₀ = some Ω_clear)
    (hnoLoan' : ¬ Ω_clear.containsNonPtrLoan ℓ₀')
    (hnoPtr' : ¬ Ω_r.containsPtr ℓ₀')
    (hupd : Ω_r.update (h_merge.step .loc) v₀ = some Ω_r') :
    Ω₁.substLoan ℓ₀ ℓ₀' = Ω_r' := by
  have hupd' : Ω_r.update h_merge (.loc ℓ₀ v₀) = some Ω_r' := by
    simpa [State.update, hlook_rel] using hupd
  rw [hupd_rel] at hupd'
  injection hupd' with h_eq; subst h_eq
  by_cases h_eq_l : ℓ₀ = ℓ₀'
  · subst h_eq_l; exact State.substLoan_self Ω₁ ℓ₀
  · have hv_ptr := State.lookup_not_containsPtr hnoPtr' hlook_rel
    simp only [Val.containsPtr] at hv_ptr
    have hnoPtr_clear := State.update_not_containsPtr (w := v₀) hnoPtr' hv_ptr hclear_rel
    have hfresh_clear := State.freshLoan_of_not_containsPtr_not_containsNonPtrLoan hnoPtr_clear hnoLoan'
    have hlook_clear := State.lookup_of_update hclear_rel
    have hv₀_loan := State.lookup_not_containsLoan hfresh_clear hlook_clear
    have hw_loan : (Val.loc ℓ₀ v₀).containsLoan ℓ₀' = Bool.false := by
      simp [Val.containsLoan, beq_false_of_ne (Ne.symm h_eq_l), hv₀_loan]
    have hupd_from_clear : Ω_clear.update h_merge (.loc ℓ₀ v₀) = some Ω₁ := by
      rw [State.update_idem hclear_rel, hupd_rel]
    exact State.substLoan_of_freshLoan (State.update_freshLoan hfresh_clear hw_loan hupd_from_clear)

theorem StateRel.mergeLocs_reorg
    {Ω_r Ω_r' Ω₁ Ω_clear : State} {h_merge : Hole} {ℓ₀ ℓ₀' : Loan} {v₀ : Val}
    (hlook_rel : Ω_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)))
    (hupd_rel : Ω_r.update h_merge (.loc ℓ₀ v₀) = some Ω₁)
    (hclear_rel : Ω_r.update h_merge v₀ = some Ω_clear)
    (hnoLoan : ¬ Ω_clear.containsNonPtrLoan ℓ₀)
    (hnoLoan' : ¬ Ω_clear.containsNonPtrLoan ℓ₀')
    (hreorg : Reorg .hlplPlus Ω_r Ω_r') :
    ∃ Ω_l', Reorg .hlplPlus (Ω₁.substLoan ℓ₀ ℓ₀') Ω_l' ∧
      (Ω_l' = Ω_r' ∨
       (Ω_r'.FreshLoan ℓ₀ ∧ Ω_l' = Ω_r'.substLoan ℓ₀ ℓ₀') ∨
       ∃ h_merge' v₀' Ω₁' Ω_clear',
         Ω_r'.lookup h_merge' = some (.loc ℓ₀ (.loc ℓ₀' v₀')) ∧
         Ω_r'.update h_merge' (.loc ℓ₀ v₀') = some Ω₁' ∧
         Ω_r'.update h_merge' v₀' = some Ω_clear' ∧
         ¬ Ω_clear'.containsNonPtrLoan ℓ₀ ∧
         ¬ Ω_clear'.containsNonPtrLoan ℓ₀' ∧
         Ω_l' = Ω₁'.substLoan ℓ₀ ℓ₀') := by
  induction hreorg generalizing h_merge v₀ Ω₁ Ω_clear with
  | @endPointer Ω₀ Ω' h ℓ hm hlook hupd =>
    have hlook_inner : Ω₀.lookup (h_merge.step .loc) = some (.loc ℓ₀' v₀) := by
      simp [State.lookup, hlook_rel]
    have hne_s := Hole.ne_of_lookup_ne hlook hlook_inner nofun
    have hnot_pref := Hole.not_isPrefixOf_of_lookup_isAtomic_ne hlook (Val.isAtomic_ptr ℓ) hlook_inner hne_s
    obtain ⟨_, hlook_l, hcomm⟩ := StateRel.mergeLocs_of_not_isPrefixOf
      hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook hnot_pref
    obtain ⟨v₀', Ω₁', Ω_clear', _, hupd_l, hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, _⟩ :=
      hcomm hupd rfl rfl
    exact ⟨Ω₁'.substLoan ℓ₀ ℓ₀', .endPointer hm hlook_l hupd_l,
      Or.inr (Or.inr ⟨h_merge, v₀', Ω₁', Ω_clear', hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, rfl⟩)⟩
  | @endSharedReservedBorrow Ω₀ Ω' h_bor h_loan ℓ v v' hm hbor hborVal hnotInBor hloan hupd =>
    have hlook_inner : Ω₀.lookup (h_merge.step .loc) = some (.loc ℓ₀' v₀) := by
      simp [State.lookup, hlook_rel]
    have hne_s : h_bor ≠ h_merge.step .loc := by
      rcases hborVal with rfl | rfl <;> exact Hole.ne_of_lookup_ne hbor hlook_inner nofun
    have hnot_pref_bor : ¬ h_bor.IsPrefixOf (h_merge.step .loc) := by
      rcases hborVal with rfl | rfl
      · exact Hole.not_isPrefixOf_of_lookup_isAtomic_ne hbor (Val.isAtomic_borrowShr ℓ) hlook_inner hne_s
      · exact Hole.not_isPrefixOf_of_lookup_isAtomic_ne hbor (Val.isAtomic_borrowRes ℓ) hlook_inner hne_s
    have hne_loan_m := Hole.ne_of_lookup_ne hloan hlook_rel nofun
    have hne_loan_s := Hole.ne_of_lookup_ne hloan hlook_inner nofun
    obtain ⟨_, hne₀'⟩ := StateRel.mergeLocs_topNonPtrLoan_ne hlook_rel hclear_rel hnoLoan hnoLoan'
      hloan rfl hne_loan_m hne_loan_s
    have hbeq : (ℓ == ℓ₀') = Bool.false := beq_false_of_ne hne₀'
    obtain ⟨_, hbor_l, hcomm⟩ := StateRel.mergeLocs_of_not_isPrefixOf
      hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hbor hnot_pref_bor
    obtain ⟨v₀', Ω₁', Ω_clear', _, hupd_l, hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, _⟩ :=
      hcomm hupd rfl rfl
    obtain ⟨h_loan_l, v'_l, hloan_l⟩ := StateRel.mergeLocs_exists_loanShr
      hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hloan
    have hborVal_l : v.substLoan ℓ₀ ℓ₀' = .borrowShr ℓ ∨ v.substLoan ℓ₀ ℓ₀' = .borrowRes ℓ := by
      rcases hborVal with rfl | rfl <;> simp [Val.substLoan, hbeq]
    have hnotInBor_l : (h_bor.unwrapStepAt h_merge .loc).insideBorrowedValue = Bool.false := by
      rw [Hole.insideBorrowedValue_unwrapStepAt_loc, hnotInBor]
    exact ⟨Ω₁'.substLoan ℓ₀ ℓ₀', .endSharedReservedBorrow hm hbor_l hborVal_l hnotInBor_l hloan_l hupd_l,
      Or.inr (Or.inr ⟨h_merge, v₀', Ω₁', Ω_clear', hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, rfl⟩)⟩
  | @sharedLoanToLoc Ω₀ Ω' h ℓ v hm hlook hnoBor hupd =>
    have hlook_inner : Ω₀.lookup (h_merge.step .loc) = some (.loc ℓ₀' v₀) := by
      simp [State.lookup, hlook_rel]
    have hne_m := Hole.ne_of_lookup_ne hlook hlook_rel nofun
    have hne_s := Hole.ne_of_lookup_ne hlook hlook_inner nofun
    obtain ⟨hne₀, hne₀'⟩ := StateRel.mergeLocs_topNonPtrLoan_ne hlook_rel hclear_rel hnoLoan hnoLoan'
      hlook rfl hne_m hne_s
    have hbeq : (ℓ == ℓ₀') = Bool.false := beq_false_of_ne hne₀'
    have hnoBor_l := StateRel.mergeLocs_not_containsBorrowShrRes hlook_rel hupd_rel hne₀ hne₀' hnoBor
    by_cases hp : h.IsPrefixOf (h_merge.step .loc)
    · have hp_m : h.IsPrefixOf h_merge := by
        rcases hp with rfl | hp_m
        · exact False.elim (hne_s rfl)
        · exact hp_m
      have hnot_pref := Hole.not_isPrefixOf_of_isPrefixOf_ne hp_m hne_m
      have hnoBor'_r : ¬ Ω'.containsBorrowShrRes ℓ :=
        (StateRel.sharedLoanToLoc_not_containsBorrowShrRes_iff hlook hupd).mp hnoBor
      obtain ⟨hlook'_m, hcomm⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hlook hupd hnoBor'_r hlook_rel hnot_pref
      have hw_r := State.lookup_not_containsBorrowShrRes hnoBor hlook_rel
      simp only [Val.containsBorrowShrRes] at hw_r
      obtain ⟨v₁, Ω₁', hupd'_rel, hlook₁, hupd₁, _, _⟩ := hcomm hupd_rel hw_r
      obtain ⟨v_c, Ω_clear', hclear'_rel, hlook_c, hupd_c, _, _⟩ := hcomm hclear_rel hw_r
      have hlook_l : (Ω₁.substLoan ℓ₀ ℓ₀').lookup h = some (.loanShr ℓ (v₁.substLoan ℓ₀ ℓ₀')) := by
        rw [State.lookup_substLoan, hlook₁]; simp [Val.substLoan, hbeq]
      have hupd_l : (Ω₁.substLoan ℓ₀ ℓ₀').update h (.loc ℓ (v₁.substLoan ℓ₀ ℓ₀')) =
          some (Ω₁'.substLoan ℓ₀ ℓ₀') := by
        simpa [Val.substLoan, hbeq] using State.update_substLoan hupd₁ ℓ₀ ℓ₀'
      have hnoLoan₁ : ¬ Ω_clear'.containsNonPtrLoan ℓ₀ := by
        have hv_c := State.lookup_not_containsNonPtrLoan hnoLoan hlook_c
        exact State.update_not_containsNonPtrLoan (w := .loc ℓ v_c) hnoLoan hv_c hupd_c
      have hnoLoan'₁ : ¬ Ω_clear'.containsNonPtrLoan ℓ₀' := by
        have hv_c := State.lookup_not_containsNonPtrLoan hnoLoan' hlook_c
        exact State.update_not_containsNonPtrLoan (w := .loc ℓ v_c) hnoLoan' hv_c hupd_c
      exact ⟨Ω₁'.substLoan ℓ₀ ℓ₀', .sharedLoanToLoc hm hlook_l hnoBor_l hupd_l,
        Or.inr (Or.inr ⟨h_merge.replaceStepAt h .loanShr .loc, v₀, Ω₁', Ω_clear',
          hlook'_m, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, rfl⟩)⟩
    · obtain ⟨_, hlook_l, hcomm⟩ := StateRel.mergeLocs_of_not_isPrefixOf
        hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook hp
      have hlook_l' : (Ω₁.substLoan ℓ₀ ℓ₀').lookup (h.unwrapStepAt h_merge .loc) =
          some (.loanShr ℓ (v.substLoan ℓ₀ ℓ₀')) := by
        simpa [Val.substLoan, hbeq] using hlook_l
      obtain ⟨hw, hw'⟩ := StateRel.mergeLocs_not_containsNonPtrLoan_r
        hlook_rel hclear_rel hnoLoan hnoLoan' hlook hp
      obtain ⟨v₀', Ω₁', Ω_clear', _, hupd_l, hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, _⟩ :=
        hcomm hupd hw hw'
      have hupd_l' : (Ω₁.substLoan ℓ₀ ℓ₀').update (h.unwrapStepAt h_merge .loc)
          (.loc ℓ (v.substLoan ℓ₀ ℓ₀')) = some (Ω₁'.substLoan ℓ₀ ℓ₀') := by
        simpa [Val.substLoan, hbeq] using hupd_l
      exact ⟨Ω₁'.substLoan ℓ₀ ℓ₀', .sharedLoanToLoc hm hlook_l' hnoBor_l hupd_l',
        Or.inr (Or.inr ⟨h_merge, v₀', Ω₁', Ω_clear',
          hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, rfl⟩)⟩
  | @endSharedLoan Ω₀ Ω' h ℓ v hm hlook hnoBor hnoPtr hupd =>
    have hlook_inner : Ω₀.lookup (h_merge.step .loc) = some (.loc ℓ₀' v₀) := by
      simp [State.lookup, hlook_rel]
    have hne_m := Hole.ne_of_lookup_ne hlook hlook_rel nofun
    have hne_s := Hole.ne_of_lookup_ne hlook hlook_inner nofun
    obtain ⟨hne₀, hne₀'⟩ := StateRel.mergeLocs_topNonPtrLoan_ne hlook_rel hclear_rel hnoLoan hnoLoan'
      hlook rfl hne_m hne_s
    have hbeq : (ℓ == ℓ₀') = Bool.false := beq_false_of_ne hne₀'
    have hnoBor_l := StateRel.mergeLocs_not_containsBorrowShrRes hlook_rel hupd_rel hne₀ hne₀' hnoBor
    have hnoPtr_l := StateRel.mergeLocs_not_containsPtr hlook_rel hupd_rel hne₀ hne₀' (hnoPtr rfl)
    by_cases hp : h.IsPrefixOf (h_merge.step .loc)
    · have hp_m : h.IsPrefixOf h_merge := by
        rcases hp with rfl | hp_m
        · exact False.elim (hne_s rfl)
        · exact hp_m
      have hnot_pref := Hole.not_isPrefixOf_of_isPrefixOf_ne hp_m hne_m
      obtain ⟨hlook'_m, hcomm⟩ := State.unwrap_loanShr_comm_of_not_isPrefixOf hlook hupd hlook_rel hnot_pref
      obtain ⟨v₁, Ω₁', _, hlook₁, hupd₁, hupd'_rel⟩ := hcomm hupd_rel
      obtain ⟨v_c, Ω_clear', _, hlook_c, hupd_c, hclear'_rel⟩ := hcomm hclear_rel
      have hlook_l : (Ω₁.substLoan ℓ₀ ℓ₀').lookup h = some (.loanShr ℓ (v₁.substLoan ℓ₀ ℓ₀')) := by
        rw [State.lookup_substLoan, hlook₁]; simp [Val.substLoan, hbeq]
      have hupd_l := State.update_substLoan hupd₁ ℓ₀ ℓ₀'
      have hnoLoan₁ : ¬ Ω_clear'.containsNonPtrLoan ℓ₀ := by
        have hv_c := State.lookup_not_containsNonPtrLoan hnoLoan hlook_c
        simp only [Val.containsNonPtrLoan, Bool.or_eq_false_iff] at hv_c
        exact State.update_not_containsNonPtrLoan hnoLoan hv_c.2 hupd_c
      have hnoLoan'₁ : ¬ Ω_clear'.containsNonPtrLoan ℓ₀' := by
        have hv_c := State.lookup_not_containsNonPtrLoan hnoLoan' hlook_c
        simp only [Val.containsNonPtrLoan, Bool.or_eq_false_iff] at hv_c
        exact State.update_not_containsNonPtrLoan hnoLoan' hv_c.2 hupd_c
      exact ⟨Ω₁'.substLoan ℓ₀ ℓ₀', .endSharedLoan hm hlook_l hnoBor_l (fun _ => hnoPtr_l) hupd_l,
        Or.inr (Or.inr ⟨h_merge.unwrapStepAt h .loanShr, v₀, Ω₁', Ω_clear',
          hlook'_m, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, rfl⟩)⟩
    · obtain ⟨_, hlook_l, hcomm⟩ := StateRel.mergeLocs_of_not_isPrefixOf
        hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook hp
      have hlook_l' : (Ω₁.substLoan ℓ₀ ℓ₀').lookup (h.unwrapStepAt h_merge .loc) =
          some (.loanShr ℓ (v.substLoan ℓ₀ ℓ₀')) := by
        simpa [Val.substLoan, hbeq] using hlook_l
      obtain ⟨hw, hw'⟩ := StateRel.mergeLocs_not_containsNonPtrLoan_r
        hlook_rel hclear_rel hnoLoan hnoLoan' hlook hp
      simp only [Val.containsNonPtrLoan, Bool.or_eq_false_iff] at hw hw'
      obtain ⟨v₀', Ω₁', Ω_clear', _, hupd_l, hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, _⟩ :=
        hcomm hupd hw.2 hw'.2
      exact ⟨Ω₁'.substLoan ℓ₀ ℓ₀', .endSharedLoan hm hlook_l' hnoBor_l (fun _ => hnoPtr_l) hupd_l,
        Or.inr (Or.inr ⟨h_merge, v₀', Ω₁', Ω_clear',
          hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, rfl⟩)⟩
  | @endLoc Ω₀ Ω' h ℓ v hm hlook hnoPtr hnoBor hupd =>
    have hlook_inner : Ω₀.lookup (h_merge.step .loc) = some (.loc ℓ₀' v₀) := by
      simp [State.lookup, hlook_rel]
    by_cases h_eq_m : h = h_merge
    · subst h_eq_m
      rw [hlook_rel] at hlook
      injection hlook with h_eq
      injection h_eq with hℓ_eq hv_eq
      subst hℓ_eq hv_eq
      rcases StateRel.mergeLocs_endLoc_outer hlook_rel hupd_rel hclear_rel hnoLoan hnoPtr hupd with
        h_eq | ⟨hfresh, h_eq⟩
      · exact ⟨Ω₁.substLoan ℓ₀ ℓ₀', .none (Ω₁.substLoan ℓ₀ ℓ₀'), Or.inl h_eq⟩
      · exact ⟨Ω₁.substLoan ℓ₀ ℓ₀', .none (Ω₁.substLoan ℓ₀ ℓ₀'), Or.inr (Or.inl ⟨hfresh, h_eq⟩)⟩
    · by_cases h_eq_s : h = h_merge.step .loc
      · subst h_eq_s
        rw [hlook_inner] at hlook
        injection hlook with h_eq
        injection h_eq with hℓ_eq hv_eq
        subst hℓ_eq hv_eq
        have h_eq := StateRel.mergeLocs_endLoc_inner hlook_rel hupd_rel hclear_rel hnoLoan' hnoPtr hupd
        exact ⟨Ω₁.substLoan ℓ₀ ℓ₀', .none (Ω₁.substLoan ℓ₀ ℓ₀'), Or.inl h_eq⟩
      · obtain ⟨hne₀, hne₀'⟩ := StateRel.mergeLocs_topNonPtrLoan_ne hlook_rel hclear_rel hnoLoan hnoLoan'
          hlook rfl h_eq_m h_eq_s
        have hbeq : (ℓ == ℓ₀') = Bool.false := beq_false_of_ne hne₀'
        have hnoBor_l := StateRel.mergeLocs_not_containsBorrowShrRes hlook_rel hupd_rel hne₀ hne₀' (hnoBor rfl)
        have hnoPtr_l := StateRel.mergeLocs_not_containsPtr hlook_rel hupd_rel hne₀ hne₀' hnoPtr
        by_cases hp : h.IsPrefixOf (h_merge.step .loc)
        · have hp_m : h.IsPrefixOf h_merge := by
            rcases hp with rfl | hp_m
            · exact False.elim (h_eq_s rfl)
            · exact hp_m
          have hnot_pref := Hole.not_isPrefixOf_of_isPrefixOf_ne hp_m h_eq_m
          obtain ⟨hlook'_m, hcomm⟩ := State.unwrap_loc_comm_of_not_isPrefixOf hlook hupd hlook_rel hnot_pref
          obtain ⟨v₁, Ω₁', _, hlook₁, hupd₁, hupd'_rel⟩ := hcomm hupd_rel
          obtain ⟨v_c, Ω_clear', _, hlook_c, hupd_c, hclear'_rel⟩ := hcomm hclear_rel
          have hlook_l : (Ω₁.substLoan ℓ₀ ℓ₀').lookup h = some (.loc ℓ (v₁.substLoan ℓ₀ ℓ₀')) := by
            rw [State.lookup_substLoan, hlook₁]; simp [Val.substLoan, hbeq]
          have hupd_l := State.update_substLoan hupd₁ ℓ₀ ℓ₀'
          have hnoLoan₁ : ¬ Ω_clear'.containsNonPtrLoan ℓ₀ := by
            have hv_c := State.lookup_not_containsNonPtrLoan hnoLoan hlook_c
            simp only [Val.containsNonPtrLoan, Bool.or_eq_false_iff] at hv_c
            exact State.update_not_containsNonPtrLoan hnoLoan hv_c.2 hupd_c
          have hnoLoan'₁ : ¬ Ω_clear'.containsNonPtrLoan ℓ₀' := by
            have hv_c := State.lookup_not_containsNonPtrLoan hnoLoan' hlook_c
            simp only [Val.containsNonPtrLoan, Bool.or_eq_false_iff] at hv_c
            exact State.update_not_containsNonPtrLoan hnoLoan' hv_c.2 hupd_c
          exact ⟨Ω₁'.substLoan ℓ₀ ℓ₀', .endLoc hm hlook_l hnoPtr_l (fun _ => hnoBor_l) hupd_l,
            Or.inr (Or.inr ⟨h_merge.unwrapStepAt h .loc, v₀, Ω₁', Ω_clear',
              hlook'_m, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, rfl⟩)⟩
        · obtain ⟨_, hlook_l, hcomm⟩ := StateRel.mergeLocs_of_not_isPrefixOf
            hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook hp
          have hlook_l' : (Ω₁.substLoan ℓ₀ ℓ₀').lookup (h.unwrapStepAt h_merge .loc) =
              some (.loc ℓ (v.substLoan ℓ₀ ℓ₀')) := by
            simpa [Val.substLoan, hbeq] using hlook_l
          obtain ⟨hw, hw'⟩ := StateRel.mergeLocs_not_containsNonPtrLoan_r
            hlook_rel hclear_rel hnoLoan hnoLoan' hlook hp
          simp only [Val.containsNonPtrLoan, Bool.or_eq_false_iff] at hw hw'
          obtain ⟨v₀', Ω₁', Ω_clear', _, hupd_l, hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, _⟩ :=
            hcomm hupd hw.2 hw'.2
          exact ⟨Ω₁'.substLoan ℓ₀ ℓ₀', .endLoc hm hlook_l' hnoPtr_l (fun _ => hnoBor_l) hupd_l,
            Or.inr (Or.inr ⟨h_merge, v₀', Ω₁', Ω_clear',
              hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, rfl⟩)⟩
  | @endMutBorrow Ω₀ Ω_mid Ω' h_loan h_bor ℓ τ v hm hloan hbor hnotInBor hvalid hupd₁ hupd₂ hsize =>
    have hlook_inner : Ω₀.lookup (h_merge.step .loc) = some (.loc ℓ₀' v₀) := by
      simp [State.lookup, hlook_rel]
    have hne_loan_m := Hole.ne_of_lookup_ne hloan hlook_rel nofun
    have hne_loan_s := Hole.ne_of_lookup_ne hloan hlook_inner nofun
    have hne_bor_m := Hole.ne_of_lookup_ne hbor hlook_rel nofun
    have hne_bor_s := Hole.ne_of_lookup_ne hbor hlook_inner nofun
    obtain ⟨hne₀, hne₀'⟩ := StateRel.mergeLocs_topNonPtrLoan_ne hlook_rel hclear_rel hnoLoan hnoLoan'
      hloan rfl hne_loan_m hne_loan_s
    have hbeq : (ℓ == ℓ₀') = Bool.false := beq_false_of_ne hne₀'
    have hnot_pref_loan : ¬ h_loan.IsPrefixOf (h_merge.step .loc) :=
      Hole.not_isPrefixOf_of_lookup_isAtomic_ne hloan (Val.isAtomic_loanMut ℓ) hlook_inner hne_loan_s
    by_cases hp_bor : h_bor.IsPrefixOf (h_merge.step .loc)
    · have hp_bor_m : h_bor.IsPrefixOf h_merge := by
        rcases hp_bor with rfl | hp_m
        · exact False.elim (hne_bor_s rfl)
        · exact hp_m
      obtain ⟨vh, h_merge_eq, hv_vh, hlook'_rel, hcomm⟩ :=
        State.endMutBorrow_comm_of_isPrefixOf hloan hbor hvalid hupd₁ hupd₂ hlook_rel hp_bor_m hne_bor_m.symm
      obtain ⟨v_l, Ω₁', hv_upd, hloan₁, hbor₁, hupd₁_₁, hupd₂_₁, hupd'_rel⟩ := hcomm hupd_rel
      obtain ⟨v_c, Ω_clear', hv_c, hloan_c, hbor_c, hupd₁_c, hupd₂_c, hclear'_rel⟩ := hcomm hclear_rel
      have hloan_sub : (Ω₁.substLoan ℓ₀ ℓ₀').lookup h_loan = some (.loanMut ℓ τ) := by
        rw [State.lookup_substLoan, hloan₁]; simp [Val.substLoan, hbeq]
      have hbor_sub : (Ω₁.substLoan ℓ₀ ℓ₀').lookup h_bor = some (.borrowMut ℓ (v_l.substLoan ℓ₀ ℓ₀')) := by
        rw [State.lookup_substLoan, hbor₁]; simp [Val.substLoan, hbeq]
      have hv₀_valid : v₀.canEndMutBor = Bool.true := by
        have h := Val.lookup_canEndMutBor hvalid hv_vh
        simpa [Val.canEndMutBor] using h
      have hvalid_l : (v_l.substLoan ℓ₀ ℓ₀').canEndMutBor = Bool.true := by
        rw [Val.canEndMutBor_substLoan]
        exact Val.update_canEndMutBor hvalid (by simp [Val.canEndMutBor, hv₀_valid]) hv_upd
      have hupd₁_sub := State.update_substLoan hupd₁_₁ ℓ₀ ℓ₀'
      have hupd₂_sub := State.update_substLoan hupd₂_₁ ℓ₀ ℓ₀'
      have hnoLoan₁ : ¬ Ω_clear'.containsNonPtrLoan ℓ₀ := by
        have hv_c_no := State.lookup_not_containsNonPtrLoan hnoLoan hbor_c
        simp only [Val.containsNonPtrLoan, Bool.or_eq_false_iff] at hv_c_no
        have hmid_no := State.update_not_containsNonPtrLoan (w := .bot) hnoLoan rfl hupd₁_c
        exact State.update_not_containsNonPtrLoan hmid_no hv_c_no.2 hupd₂_c
      have hnoLoan'₁ : ¬ Ω_clear'.containsNonPtrLoan ℓ₀' := by
        have hv_c_no := State.lookup_not_containsNonPtrLoan hnoLoan' hbor_c
        simp only [Val.containsNonPtrLoan, Bool.or_eq_false_iff] at hv_c_no
        have hmid_no := State.update_not_containsNonPtrLoan (w := .bot) hnoLoan' rfl hupd₁_c
        exact State.update_not_containsNonPtrLoan hmid_no hv_c_no.2 hupd₂_c
      have hsize_l : (v_l.substLoan ℓ₀ ℓ₀').sizeof = τ.sizeof := by
        rw [Val.sizeof_substLoan, Val.update_sizeof_eq hv_vh hv_upd rfl, hsize]
      exact ⟨Ω₁'.substLoan ℓ₀ ℓ₀', .endMutBorrow hm hloan_sub hbor_sub hnotInBor hvalid_l hupd₁_sub hupd₂_sub hsize_l,
        Or.inr (Or.inr ⟨h_loan.append vh, v₀, Ω₁', Ω_clear',
          hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, rfl⟩)⟩
    · obtain ⟨_, hbor_l, hcomm₁⟩ := StateRel.mergeLocs_of_not_isPrefixOf
        hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hbor hp_bor
      have hbor_l' : (Ω₁.substLoan ℓ₀ ℓ₀').lookup (h_bor.unwrapStepAt h_merge .loc) =
          some (.borrowMut ℓ (v.substLoan ℓ₀ ℓ₀')) := by
        simpa [Val.substLoan, hbeq] using hbor_l
      obtain ⟨v₀_mid, Ω₁_mid, Ω_clear_mid, _, hupd₁_l, hlook_mid, hupd_mid, hclear_mid, hnoLoan_mid, hnoLoan'_mid, _⟩ :=
        hcomm₁ hupd₁ rfl rfl
      have hdisj_lb : h_loan.Disjoint h_bor :=
        ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne hloan (Val.isAtomic_loanMut ℓ) hbor
          (Hole.ne_of_lookup_ne hloan hbor nofun),
         Hole.not_isPrefixOf_of_canEndMutBor hbor hvalid hloan rfl⟩
      have hloan_mid : Ω_mid.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [State.lookup_of_update_disjoint hdisj_lb.symm hupd₁, hloan]
      obtain ⟨_, hloan_l, _⟩ := StateRel.mergeLocs_of_not_isPrefixOf
        hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hloan hnot_pref_loan
      have hloan_l' : (Ω₁.substLoan ℓ₀ ℓ₀').lookup (h_loan.unwrapStepAt h_merge .loc) =
          some (.loanMut ℓ τ) := by
        simpa [Val.substLoan, hbeq] using hloan_l
      obtain ⟨_, _, hcomm₂⟩ := StateRel.mergeLocs_of_not_isPrefixOf
        hlook_mid hupd_mid hclear_mid hnoLoan_mid hnoLoan'_mid hloan_mid hnot_pref_loan
      obtain ⟨hw, hw'⟩ := StateRel.mergeLocs_not_containsNonPtrLoan_r
        hlook_rel hclear_rel hnoLoan hnoLoan' hbor hp_bor
      simp only [Val.containsNonPtrLoan, Bool.or_eq_false_iff] at hw hw'
      obtain ⟨v₀', Ω₁', Ω_clear', _, hupd₂_l, hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, _⟩ :=
        hcomm₂ hupd₂ hw.2 hw'.2
      have hnotInBor_l : (h_bor.unwrapStepAt h_merge .loc).insideBorrowedValue = Bool.false := by
        rw [Hole.insideBorrowedValue_unwrapStepAt_loc, hnotInBor]
      have hvalid_l : (v.substLoan ℓ₀ ℓ₀').canEndMutBor = Bool.true := by
        rw [Val.canEndMutBor_substLoan, hvalid]
      have hsize_l : (v.substLoan ℓ₀ ℓ₀').sizeof = τ.sizeof := by
        rw [Val.sizeof_substLoan, hsize]
      exact ⟨Ω₁'.substLoan ℓ₀ ℓ₀', .endMutBorrow hm hloan_l' hbor_l' hnotInBor_l hvalid_l hupd₁_l hupd₂_l hsize_l,
        Or.inr (Or.inr ⟨h_merge, v₀', Ω₁', Ω_clear',
          hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, rfl⟩)⟩
  | @activateReserved Ω₀ Ω_c₁ Ω_c₂ Ω_u₁ Ω' h_loan h_bor ℓ τ v hm hloan hbor hvalid hnotInShr hclear₁ hclear₂ hnoLoan_act hupd₁ hupd₂ hsize =>
    have hlook_inner : Ω₀.lookup (h_merge.step .loc) = some (.loc ℓ₀' v₀) := by
      simp [State.lookup, hlook_rel]
    have hne_loan_m := Hole.ne_of_lookup_ne hloan hlook_rel nofun
    have hne_loan_s := Hole.ne_of_lookup_ne hloan hlook_inner nofun
    have hne_bor_m := Hole.ne_of_lookup_ne hbor hlook_rel nofun
    have hne_bor_s := Hole.ne_of_lookup_ne hbor hlook_inner nofun
    obtain ⟨hne₀, hne₀'⟩ := StateRel.mergeLocs_topNonPtrLoan_ne hlook_rel hclear_rel hnoLoan hnoLoan'
      hloan rfl hne_loan_m hne_loan_s
    have hbeq : (ℓ == ℓ₀') = Bool.false := beq_false_of_ne hne₀'
    have hnot_pref_bor : ¬ h_bor.IsPrefixOf (h_merge.step .loc) :=
      Hole.not_isPrefixOf_of_lookup_isAtomic_ne hbor (Val.isAtomic_borrowRes ℓ) hlook_inner hne_bor_s
    by_cases hp_loan : h_loan.IsPrefixOf (h_merge.step .loc)
    · have hp_loan_m : h_loan.IsPrefixOf h_merge := by
        rcases hp_loan with rfl | hp_m
        · exact False.elim (hne_loan_s rfl)
        · exact hp_m
      obtain ⟨vh, h_merge_eq, hv_vh, hlook'_rel, hcomm⟩ :=
        State.activateReserved_comm_of_isPrefixOf hloan hbor hvalid hclear₁ hclear₂ hupd₁ hupd₂
          hlook_rel hp_loan_m hne_loan_m.symm
      obtain ⟨v_l, Ω_c₁_l, Ω_c₂_l, Ω_u₁_l, Ω₁', hv_upd, hloan₁, hbor₁, hclear₁_₁, hclear₂_₁, hupd_c₂_vh, hupd₁_₁, hupd₂_₁, hupd'_rel⟩ :=
        hcomm hupd_rel
      obtain ⟨v_c, _, _, Ω_u₁_c, Ω_clear', hv_c, hloan_c, hbor_c, _, _, _, hupd₁_c, hupd₂_c, hclear'_rel⟩ :=
        hcomm hclear_rel
      have hloan_sub : (Ω₁.substLoan ℓ₀ ℓ₀').lookup h_loan = some (.loanShr ℓ (v_l.substLoan ℓ₀ ℓ₀')) := by
        rw [State.lookup_substLoan, hloan₁]; simp [Val.substLoan, hbeq]
      have hbor_sub : (Ω₁.substLoan ℓ₀ ℓ₀').lookup h_bor = some (.borrowRes ℓ) := by
        rw [State.lookup_substLoan, hbor₁]; simp [Val.substLoan, hbeq]
      have hv₀_valid : v₀.canEndMutBor = Bool.true := by
        have h := Val.lookup_canEndMutBor hvalid hv_vh
        simpa [Val.canEndMutBor] using h
      have hvalid_l : (v_l.substLoan ℓ₀ ℓ₀').canEndMutBor = Bool.true := by
        rw [Val.canEndMutBor_substLoan]
        exact Val.update_canEndMutBor hvalid (by simp [Val.canEndMutBor, hv₀_valid]) hv_upd
      have hclear₁_sub := State.update_substLoan hclear₁_₁ ℓ₀ ℓ₀'
      have hclear₂_sub := State.update_substLoan hclear₂_₁ ℓ₀ ℓ₀'
      have hupd₁_sub : (Ω₁.substLoan ℓ₀ ℓ₀').update h_bor (.borrowMut ℓ (v_l.substLoan ℓ₀ ℓ₀')) =
          some (Ω_u₁_l.substLoan ℓ₀ ℓ₀') := by
        simpa [Val.substLoan, hbeq] using State.update_substLoan hupd₁_₁ ℓ₀ ℓ₀'
      have hupd₂_sub : (Ω_u₁_l.substLoan ℓ₀ ℓ₀').update h_loan (.loanMut ℓ τ) =
          some (Ω₁'.substLoan ℓ₀ ℓ₀') := by
        simpa [Val.substLoan, hbeq] using State.update_substLoan hupd₂_₁ ℓ₀ ℓ₀'
      have hlook_c₂_loan : Ω_c₂.lookup h_loan = some v := State.lookup_of_update hclear₂
      have hlook_c₂_vh : Ω_c₂.lookup (h_loan.append vh) = some (.loc ℓ₀ (.loc ℓ₀' v₀)) := by
        rw [State.lookup_append hlook_c₂_loan vh, hv_vh]
      have hfresh_sub : (Ω_c₂_l.substLoan ℓ₀ ℓ₀').FreshLoan ℓ :=
        StateRel.mergeLocs_freshLoan hlook_c₂_vh hupd_c₂_vh hne₀ hne₀' hnoLoan_act
      have hnoLoan₁ : ¬ Ω_clear'.containsNonPtrLoan ℓ₀ := by
        have hv_c_no := State.lookup_not_containsNonPtrLoan hnoLoan hloan_c
        have h_u₁_no := State.update_not_containsNonPtrLoan (w := .borrowMut ℓ v_c) hnoLoan hv_c_no hupd₁_c
        simp only [Val.containsNonPtrLoan, Bool.or_eq_false_iff] at hv_c_no
        exact State.update_not_containsNonPtrLoan (w := .loanMut ℓ τ) h_u₁_no hv_c_no.1 hupd₂_c
      have hnoLoan'₁ : ¬ Ω_clear'.containsNonPtrLoan ℓ₀' := by
        have hv_c_no := State.lookup_not_containsNonPtrLoan hnoLoan' hloan_c
        have h_u₁_no := State.update_not_containsNonPtrLoan (w := .borrowMut ℓ v_c) hnoLoan' hv_c_no hupd₁_c
        simp only [Val.containsNonPtrLoan, Bool.or_eq_false_iff] at hv_c_no
        exact State.update_not_containsNonPtrLoan (w := .loanMut ℓ τ) h_u₁_no hv_c_no.1 hupd₂_c
      have hsize_l : (v_l.substLoan ℓ₀ ℓ₀').sizeof = τ.sizeof := by
        rw [Val.sizeof_substLoan, Val.update_sizeof_eq hv_vh hv_upd rfl, hsize]
      exact ⟨Ω₁'.substLoan ℓ₀ ℓ₀',
        .activateReserved hm hloan_sub hbor_sub hvalid_l hnotInShr hclear₁_sub hclear₂_sub hfresh_sub hupd₁_sub hupd₂_sub hsize_l,
        Or.inr (Or.inr ⟨(h_bor.step .borrowMut).append vh, v₀, Ω₁', Ω_clear',
          hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, rfl⟩)⟩
    · have hne_bl := Hole.ne_of_lookup_ne hbor hloan nofun
      have hdisj_bl : h_bor.Disjoint h_loan :=
        ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne hbor (Val.isAtomic_borrowRes ℓ) hloan hne_bl,
         fun hp => by
           obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
           rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
           · exact hne_bl.symm rfl
           · have hδ : δ = .loanShr := by
               cases δ <;> try rfl
               all_goals
                 rw [State.lookup_append hloan, Val.lookup_prepend] at hbor
                 simp [Val.lookup] at hbor
             subst hδ
             rw [Hole.append_prepend] at hbor
             have hstep : Ω₀.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
             rw [State.lookup_append hstep vh'] at hbor
             have hcon := Val.lookup_canEndMutBor hvalid hbor
             simp [Val.canEndMutBor] at hcon⟩
      have hloan_c₁ : Ω_c₁.lookup h_loan = some (.loanShr ℓ v) := by
        rw [State.lookup_of_update_disjoint hdisj_bl hclear₁, hloan]
      have hloan_u₁ : Ω_u₁.lookup h_loan = some (.loanShr ℓ v) := by
        rw [State.lookup_of_update_disjoint hdisj_bl hupd₁, hloan]
      obtain ⟨hw, hw'⟩ := StateRel.mergeLocs_not_containsNonPtrLoan_r
        hlook_rel hclear_rel hnoLoan hnoLoan' hloan hp_loan
      have hw_bor : (Val.borrowMut ℓ v).containsNonPtrLoan ℓ₀ = Bool.false := hw
      have hw'_bor : (Val.borrowMut ℓ v).containsNonPtrLoan ℓ₀' = Bool.false := hw'
      simp only [Val.containsNonPtrLoan, Bool.or_eq_false_iff] at hw hw'
      obtain ⟨_, hbor_l, hcomm_c₁⟩ := StateRel.mergeLocs_of_not_isPrefixOf
        hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hbor hnot_pref_bor
      have hbor_l' : (Ω₁.substLoan ℓ₀ ℓ₀').lookup (h_bor.unwrapStepAt h_merge .loc) =
          some (.borrowRes ℓ) := by
        simpa [Val.substLoan, hbeq] using hbor_l
      obtain ⟨_, hloan_l, _⟩ := StateRel.mergeLocs_of_not_isPrefixOf
        hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hloan hp_loan
      have hloan_l' : (Ω₁.substLoan ℓ₀ ℓ₀').lookup (h_loan.unwrapStepAt h_merge .loc) =
          some (.loanShr ℓ (v.substLoan ℓ₀ ℓ₀')) := by
        simpa [Val.substLoan, hbeq] using hloan_l
      obtain ⟨v₀_c₁, Ω₁_c₁, Ω_clear_c₁, _, hclear₁_l, hlook_c₁, hupd_c₁, hclear_c₁, hnoLoan_c₁, hnoLoan'_c₁, _⟩ :=
        hcomm_c₁ hclear₁ rfl rfl
      obtain ⟨_, _, hcomm_c₂⟩ := StateRel.mergeLocs_of_not_isPrefixOf
        hlook_c₁ hupd_c₁ hclear_c₁ hnoLoan_c₁ hnoLoan'_c₁ hloan_c₁ hp_loan
      obtain ⟨v₀_c₂, Ω₁_c₂, Ω_clear_c₂, _, hclear₂_l, hlook_c₂, hupd_c₂, _, _, _, _⟩ :=
        hcomm_c₂ hclear₂ hw.2 hw'.2
      have hfresh_sub : (Ω₁_c₂.substLoan ℓ₀ ℓ₀').FreshLoan ℓ :=
        StateRel.mergeLocs_freshLoan hlook_c₂ hupd_c₂ hne₀ hne₀' hnoLoan_act
      obtain ⟨v₀_u₁, Ω₁_u₁, Ω_clear_u₁, _, hupd₁_l, hlook_u₁, hupd_u₁, hclear_u₁, hnoLoan_u₁, hnoLoan'_u₁, _⟩ :=
        hcomm_c₁ hupd₁ hw_bor hw'_bor
      have hupd₁_l' : (Ω₁.substLoan ℓ₀ ℓ₀').update (h_bor.unwrapStepAt h_merge .loc)
          (.borrowMut ℓ (v.substLoan ℓ₀ ℓ₀')) = some (Ω₁_u₁.substLoan ℓ₀ ℓ₀') := by
        simpa [Val.substLoan, hbeq] using hupd₁_l
      obtain ⟨_, _, hcomm_u₂⟩ := StateRel.mergeLocs_of_not_isPrefixOf
        hlook_u₁ hupd_u₁ hclear_u₁ hnoLoan_u₁ hnoLoan'_u₁ hloan_u₁ hp_loan
      obtain ⟨v₀', Ω₁', Ω_clear', _, hupd₂_l, hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, _⟩ :=
        hcomm_u₂ hupd₂ hw.1 hw'.1
      have hupd₂_l' : (Ω₁_u₁.substLoan ℓ₀ ℓ₀').update (h_loan.unwrapStepAt h_merge .loc)
          (.loanMut ℓ τ) = some (Ω₁'.substLoan ℓ₀ ℓ₀') := by
        simpa [Val.substLoan, hbeq] using hupd₂_l
      have hnotInShr_l : (h_loan.unwrapStepAt h_merge .loc).insideSharedValue = Bool.false := by
        rw [Hole.insideSharedValue_unwrapStepAt_loc, hnotInShr]
      have hvalid_l : (v.substLoan ℓ₀ ℓ₀').canEndMutBor = Bool.true := by
        rw [Val.canEndMutBor_substLoan, hvalid]
      have hsize_l : (v.substLoan ℓ₀ ℓ₀').sizeof = τ.sizeof := by
        rw [Val.sizeof_substLoan, hsize]
      exact ⟨Ω₁'.substLoan ℓ₀ ℓ₀',
        .activateReserved hm hloan_l' hbor_l' hvalid_l hnotInShr_l hclear₁_l hclear₂_l hfresh_sub hupd₁_l' hupd₂_l' hsize_l,
        Or.inr (Or.inr ⟨h_merge, v₀', Ω₁', Ω_clear',
          hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁, hnoLoan'₁, rfl⟩)⟩
  | @seq Ω₀ Ω_mid Ω₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨Ω₁_l, hr₁, hrel₁⟩ := ih₁ hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan'
    rcases hrel₁ with rfl | ⟨hfresh, rfl⟩ | ⟨h_merge', v₀', Ω₁', Ω_clear', hlook', hupd', hclear', hno, hno', rfl⟩
    · exact ⟨Ω₂, .seq hr₁ h₂, Or.inl rfl⟩
    · exact ⟨Ω₂.substLoan ℓ₀ ℓ₀',
        .seq hr₁ (Reorg.substLoan_of_freshLoan hfresh h₂),
        Or.inr (Or.inl ⟨Reorg.preserves_freshLoan hfresh h₂, rfl⟩)⟩
    · obtain ⟨Ω₂_l, hr₂, hrel₂⟩ := ih₂ hlook' hupd' hclear' hno hno'
      exact ⟨Ω₂_l, .seq hr₁ hr₂, hrel₂⟩
  | none Ω₀ =>
    exact ⟨Ω₁.substLoan ℓ₀ ℓ₀', .none (Ω₁.substLoan ℓ₀ ℓ₀'),
      Or.inr (Or.inr ⟨h_merge, v₀, Ω₁, Ω_clear, hlook_rel, hupd_rel, hclear_rel, hnoLoan, hnoLoan', rfl⟩)⟩

/-! ## `StateRel.mutBorrowToPtr` Preservation Under `Reorg .hlplPlus` -/

theorem StateRel.mutBorrowToPtr_not_containsLoan_r
    {Ω_r Ω₁ Ω₂ : State} {h_loan h_bor h : Hole} {ℓ₀ : Loan} {v₀ u : Val} {τ₀ : Ty}
    (hloan_rel : Ω_r.lookup h_loan = some (.loanMut ℓ₀ τ₀))
    (hbor_rel : Ω_r.lookup h_bor = some (.borrowMut ℓ₀ v₀))
    (hclear₁ : Ω_r.update h_bor .bot = some Ω₁)
    (hclear₂ : Ω₁.update h_loan .bot = some Ω₂)
    (hnoLoanCtx : Ω₂.FreshLoan ℓ₀)
    (hnoLoanVal : v₀.containsLoan ℓ₀ = Bool.false)
    (hlook : Ω_r.lookup h = some u)
    (hnot_pref_bor : ¬ h.IsPrefixOf h_bor)
    (hnot_pref_loan : ¬ h.IsPrefixOf h_loan) :
    u.containsLoan ℓ₀ = Bool.false := by
  have hdisj_loan : h_loan.Disjoint h := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan_rel (Val.isAtomic_loanMut ℓ₀) hlook with ⟨vh, h_eq⟩ | hdisj
    · exact False.elim (hnot_pref_loan (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩))
    · exact hdisj
  have hunary_bor : ∀ δ, δ ≠ .borrowMut → (Val.borrowMut ℓ₀ v₀).lookup (.step .here δ) = none := by
    intro δ hne; cases δ <;> try rfl
    exact False.elim (hne rfl)
  rcases Hole.trichotomy_of_lookup_unary hbor_rel hunary_bor hlook with ⟨vh, h_eq⟩ | ⟨vh, rfl⟩ | hdisj_bor
  · exact False.elim (hnot_pref_bor (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩))
  · have hlook_step : Ω_r.lookup (h_bor.step .borrowMut) = some v₀ := by
      simp [State.lookup, hbor_rel]
    have hv₀_u : v₀.lookup vh = some u := by
      rw [← State.lookup_append hlook_step vh]; exact hlook
    exact Val.lookup_not_containsLoan hnoLoanVal hv₀_u
  · have hlook₂ : Ω₂.lookup h = some u := by
      rw [State.lookup_of_update_disjoint hdisj_loan hclear₂,
          State.lookup_of_update_disjoint hdisj_bor hclear₁, hlook]
    exact State.lookup_not_containsLoan hnoLoanCtx hlook₂

theorem StateRel.mutBorrowToPtr_not_containsBorrowShrRes
    {Ω_l Ω_r Ω₃ : State} {h_loan h_bor : Hole} {ℓ₀ ℓ : Loan} {v₀ : Val}
    (hbor_rel : Ω_r.lookup h_bor = some (.borrowMut ℓ₀ v₀))
    (hupd₁ : Ω_r.update h_bor (.ptr ℓ₀) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loc ℓ₀ v₀) = some Ω_l)
    (hno : ¬ Ω_r.containsBorrowShrRes ℓ) :
    ¬ Ω_l.containsBorrowShrRes ℓ := by
  have hv := State.lookup_not_containsBorrowShrRes hno hbor_rel
  simp only [Val.containsBorrowShrRes] at hv
  have hno₃ := State.update_not_containsBorrowShrRes (w := .ptr ℓ₀) hno rfl hupd₁
  exact State.update_not_containsBorrowShrRes (w := .loc ℓ₀ v₀) hno₃ hv hupd₂

theorem StateRel.mutBorrowToPtr_not_containsPtr
    {Ω_l Ω_r Ω₃ : State} {h_loan h_bor : Hole} {ℓ₀ ℓ : Loan} {v₀ : Val}
    (hbor_rel : Ω_r.lookup h_bor = some (.borrowMut ℓ₀ v₀))
    (hupd₁ : Ω_r.update h_bor (.ptr ℓ₀) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loc ℓ₀ v₀) = some Ω_l)
    (hne : ℓ ≠ ℓ₀)
    (hno : ¬ Ω_r.containsPtr ℓ) :
    ¬ Ω_l.containsPtr ℓ := by
  have hv := State.lookup_not_containsPtr hno hbor_rel
  simp only [Val.containsPtr] at hv
  have hptr : (Val.ptr ℓ₀).containsPtr ℓ = Bool.false := by
    simp [Val.containsPtr, beq_false_of_ne hne]
  have hno₃ := State.update_not_containsPtr (w := .ptr ℓ₀) hno hptr hupd₁
  exact State.update_not_containsPtr (w := .loc ℓ₀ v₀) hno₃ hv hupd₂

theorem StateRel.mutBorrowToPtr_freshLoan
    {Ω_l Ω_r Ω₃ : State} {h_loan h_bor : Hole} {ℓ₀ ℓ : Loan} {v₀ : Val}
    (hbor_rel : Ω_r.lookup h_bor = some (.borrowMut ℓ₀ v₀))
    (hupd₁ : Ω_r.update h_bor (.ptr ℓ₀) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loc ℓ₀ v₀) = some Ω_l)
    (hne : ℓ ≠ ℓ₀)
    (hfresh : Ω_r.FreshLoan ℓ) :
    Ω_l.FreshLoan ℓ := by
  have hv := State.lookup_not_containsLoan hfresh hbor_rel
  simp only [Val.containsLoan, Bool.or_eq_false_iff] at hv
  have hptr : (Val.ptr ℓ₀).containsLoan ℓ = Bool.false := by
    simp [Val.containsLoan, beq_false_of_ne hne]
  have hloc : (Val.loc ℓ₀ v₀).containsLoan ℓ = Bool.false := by
    simp [Val.containsLoan, hv.1, hv.2]
  have hfresh₃ := State.update_freshLoan hfresh hptr hupd₁
  exact State.update_freshLoan hfresh₃ hloc hupd₂

theorem StateRel.mutBorrowToPtr_exists_loanShr
    {Ω_l Ω_r Ω₁ Ω₂ Ω₃ : State} {h_loan h_bor h_sloan : Hole} {ℓ₀ ℓ : Loan} {v₀ v' : Val} {τ₀ : Ty}
    (hloan_rel : Ω_r.lookup h_loan = some (.loanMut ℓ₀ τ₀))
    (hbor_rel : Ω_r.lookup h_bor = some (.borrowMut ℓ₀ v₀))
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω_r.update h_bor .bot = some Ω₁)
    (hclear₂ : Ω₁.update h_loan .bot = some Ω₂)
    (hnoLoanCtx : Ω₂.FreshLoan ℓ₀)
    (hnoLoanVal : v₀.containsLoan ℓ₀ = Bool.false)
    (hupd₁ : Ω_r.update h_bor (.ptr ℓ₀) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loc ℓ₀ v₀) = some Ω_l)
    (hsloan : Ω_r.lookup h_sloan = some (.loanShr ℓ v')) :
    ∃ h_sloan_l v'_l, Ω_l.lookup h_sloan_l = some (.loanShr ℓ v'_l) := by
  have hne_loan := Hole.ne_of_lookup_ne hsloan hloan_rel nofun
  have hne_bor := Hole.ne_of_lookup_ne hsloan hbor_rel nofun
  have hnot_pref_loan : ¬ h_sloan.IsPrefixOf h_loan :=
    Hole.not_isPrefixOf_of_lookup_loanShr_insideSharedValue_false hsloan hloan_rel hnotInShr hne_loan
  by_cases hp_bor : h_sloan.IsPrefixOf h_bor
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_bor
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hne_bor rfl)
    · have hδ : δ = .loanShr := by
        cases δ <;> try rfl
        all_goals
          rw [State.lookup_append hsloan, Val.lookup_prepend] at hbor_rel
          simp [Val.lookup] at hbor_rel
      subst hδ
      rw [Hole.append_prepend] at hupd₁
      have hlook_step : Ω_r.lookup (h_sloan.step .loanShr) = some v' := by
        simp [State.lookup, hsloan]
      obtain ⟨v'₃, _, hupd_step⟩ := State.update_append_inv hlook_step vh' hupd₁
      have hupd_s : Ω_r.update h_sloan (.loanShr ℓ v'₃) = some Ω₃ := by
        simpa [State.update, hsloan] using hupd_step
      have hlook₃ := State.lookup_of_update hupd_s
      have hdisj_ls : h_loan.Disjoint h_sloan :=
        ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne hloan_rel (Val.isAtomic_loanMut ℓ₀) hsloan hne_loan.symm,
         hnot_pref_loan⟩
      refine ⟨h_sloan, v'₃, ?_⟩
      rw [State.lookup_of_update_disjoint hdisj_ls hupd₂, hlook₃]
  · exact ⟨h_sloan.moveMutBorAt h_bor h_loan, v',
      (StateRel.mutBorrowToPtr_of_not_isPrefixOf hloan_rel hbor_rel hnotInShr
        hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsloan hp_bor hnot_pref_loan).1⟩

theorem StateRel.mutBorrowToPtr_endMutBorrow_self
    {Ω_l Ω_r Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_bor : Hole} {ℓ₀ : Loan} {v₀ : Val} {τ₀ : Ty}
    (hloan_rel : Ω_r.lookup h_loan = some (.loanMut ℓ₀ τ₀))
    (hbor_rel : Ω_r.lookup h_bor = some (.borrowMut ℓ₀ v₀))
    (hclear₁ : Ω_r.update h_bor .bot = some Ω₁)
    (hclear₂ : Ω₁.update h_loan .bot = some Ω₂)
    (hnoLoanCtx : Ω₂.FreshLoan ℓ₀)
    (hnoLoanVal : v₀.containsLoan ℓ₀ = Bool.false)
    (hupd₁ : Ω_r.update h_bor (.ptr ℓ₀) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loc ℓ₀ v₀) = some Ω_l)
    (hupd_end : Ω₁.update h_loan v₀ = some Ω') :
    Reorg .hlplPlus Ω_l Ω' := by
  have hdisj_lb := Hole.disjoint_of_mutBorrowToPtr hloan_rel hbor_rel hnoLoanVal
  have hlook_bor_l : Ω_l.lookup h_bor = some (.ptr ℓ₀) := by
    rw [State.lookup_of_update_disjoint hdisj_lb hupd₂, State.lookup_of_update hupd₁]
  have hclear₁_from_₃ : Ω₃.update h_bor .bot = some Ω₁ := by
    rw [State.update_idem hupd₁, hclear₁]
  obtain ⟨Ω_mid_l, hupd_ptr_l, hupd_loc_₁⟩ :=
    State.update_comm_of_disjoint hdisj_lb hupd₂ hclear₁_from_₃
  have hlook_loan_mid : Ω_mid_l.lookup h_loan = some (.loc ℓ₀ v₀) :=
    State.lookup_of_update hupd_loc_₁
  have hupd_end_l : Ω_mid_l.update h_loan v₀ = some Ω' := by
    rw [State.update_idem hupd_loc_₁, hupd_end]
  have hupd_from_₂ : Ω₂.update h_loan (.loc ℓ₀ v₀) = some Ω_mid_l := by
    rw [State.update_idem hclear₂, hupd_loc_₁]
  have hnoPtr_₂ : ¬ Ω₂.containsPtr ℓ₀ := by
    rintro ⟨id, u, h_id, hptr⟩
    have hcon := State.lookup_not_containsLoan hnoLoanCtx (h := .id id) h_id
    rw [Val.containsLoan_eq_containsPtr_or_containsNonPtrLoan, hptr] at hcon
    contradiction
  have hnoBor_₂ : ¬ Ω₂.containsBorrowShrRes ℓ₀ :=
    State.not_containsBorrowShrRes_of_freshLoan hnoLoanCtx
  have hv₀_noPtr : v₀.containsPtr ℓ₀ = Bool.false := by
    rw [Val.containsLoan_eq_containsPtr_or_containsNonPtrLoan, Bool.or_eq_false_iff] at hnoLoanVal
    exact hnoLoanVal.1
  have hv₀_noBor : v₀.containsBorrowShrRes ℓ₀ = Bool.false :=
    Val.not_containsBorrowShrRes_of_not_containsLoan hnoLoanVal
  have hnoPtr_mid : ¬ Ω_mid_l.containsPtr ℓ₀ :=
    State.update_not_containsPtr (w := .loc ℓ₀ v₀) hnoPtr_₂ hv₀_noPtr hupd_from_₂
  have hnoBor_mid : ¬ Ω_mid_l.containsBorrowShrRes ℓ₀ :=
    State.update_not_containsBorrowShrRes (w := .loc ℓ₀ v₀) hnoBor_₂ hv₀_noBor hupd_from_₂
  exact .seq (.endPointer (Or.inr rfl) hlook_bor_l hupd_ptr_l)
    (.endLoc (Or.inr rfl) hlook_loan_mid hnoPtr_mid (fun _ => hnoBor_mid) hupd_end_l)

theorem StateRel.mutBorrowToPtr_two_updates_of_unwrap_loc
    {Ω₀ Ω' Ω_mid Ω_end : State} {h h_loan h_bor : Hole} {ℓ : Loan} {v u_loan u_bor w_bor w_loan : Val}
    (hlook : Ω₀.lookup h = some (.loc ℓ v))
    (hupd : Ω₀.update h v = some Ω')
    (hloan : Ω₀.lookup h_loan = some u_loan)
    (hbor : Ω₀.lookup h_bor = some u_bor)
    (hdisj_lb : h_loan.Disjoint h_bor)
    (hnot_pref_bor : ¬ h_bor.IsPrefixOf h)
    (hnot_pref_loan : ¬ h_loan.IsPrefixOf h)
    (hupd_bor : Ω₀.update h_bor w_bor = some Ω_mid)
    (hupd_loan : Ω_mid.update h_loan w_loan = some Ω_end)
    (hnoPtr_end : ¬ Ω_end.containsPtr ℓ)
    (hnoBor_end : ¬ Ω_end.containsBorrowShrRes ℓ) :
    ∃ Ω_mid' Ω_end',
      Ω'.lookup (h_loan.unwrapStepAt h .loc) = some u_loan ∧
      Ω'.lookup (h_bor.unwrapStepAt h .loc) = some u_bor ∧
      Ω'.update (h_bor.unwrapStepAt h .loc) w_bor = some Ω_mid' ∧
      Ω_mid'.update (h_loan.unwrapStepAt h .loc) w_loan = some Ω_end' ∧
      Reorg .hlplPlus Ω_end Ω_end' := by
  obtain ⟨hlook'_bor, hcomm_bor⟩ := State.unwrap_loc_comm_of_not_isPrefixOf hlook hupd hbor hnot_pref_bor
  obtain ⟨hlook'_loan, _⟩ := State.unwrap_loc_comm_of_not_isPrefixOf hlook hupd hloan hnot_pref_loan
  obtain ⟨v_mid, Ω_mid', _, hlook_mid, hupd_mid, hupd'_bor⟩ := hcomm_bor hupd_bor
  have hloan_mid : Ω_mid.lookup h_loan = some u_loan := by
    rw [State.lookup_of_update_disjoint hdisj_lb.symm hupd_bor, hloan]
  obtain ⟨_, hcomm_loan⟩ := State.unwrap_loc_comm_of_not_isPrefixOf hlook_mid hupd_mid hloan_mid hnot_pref_loan
  obtain ⟨v_end, Ω_end', _, hlook_end, hupd_end, hupd'_loan⟩ := hcomm_loan hupd_loan
  exact ⟨Ω_mid', Ω_end', hlook'_loan, hlook'_bor, hupd'_bor, hupd'_loan,
    .endLoc (Or.inr rfl) hlook_end hnoPtr_end (fun _ => hnoBor_end) hupd_end⟩

theorem StateRel.mutBorrowToPtr_two_updates_of_unwrap_loanShr
    {Ω₀ Ω' Ω_mid Ω_end : State} {h h_loan h_bor : Hole} {ℓ : Loan} {v u_loan u_bor w_bor w_loan : Val}
    (hlook : Ω₀.lookup h = some (.loanShr ℓ v))
    (hupd : Ω₀.update h v = some Ω')
    (hloan : Ω₀.lookup h_loan = some u_loan)
    (hbor : Ω₀.lookup h_bor = some u_bor)
    (hdisj_lh : h_loan.Disjoint h)
    (hnot_pref_bor : ¬ h_bor.IsPrefixOf h)
    (hupd_bor : Ω₀.update h_bor w_bor = some Ω_mid)
    (hupd_loan : Ω_mid.update h_loan w_loan = some Ω_end)
    (hnoBor_end : ¬ Ω_end.containsBorrowShrRes ℓ)
    (hnoPtr_end : ¬ Ω_end.containsPtr ℓ) :
    ∃ Ω_mid' Ω_end',
      Ω'.lookup h_loan = some u_loan ∧
      Ω'.lookup (h_bor.unwrapStepAt h .loanShr) = some u_bor ∧
      Ω'.update (h_bor.unwrapStepAt h .loanShr) w_bor = some Ω_mid' ∧
      Ω_mid'.update h_loan w_loan = some Ω_end' ∧
      Reorg .hlplPlus Ω_end Ω_end' := by
  obtain ⟨hlook'_bor, hcomm_bor⟩ := State.unwrap_loanShr_comm_of_not_isPrefixOf hlook hupd hbor hnot_pref_bor
  have hlook'_loan : Ω'.lookup h_loan = some u_loan := by
    rw [State.lookup_of_update_disjoint hdisj_lh.symm hupd, hloan]
  obtain ⟨v_mid, Ω_mid', _, hlook_mid, hupd_mid, hupd'_bor⟩ := hcomm_bor hupd_bor
  obtain ⟨Ω_end', hupd'_loan, hupd_end⟩ := State.update_comm_of_disjoint hdisj_lh.symm hupd_mid hupd_loan
  have hlook_end : Ω_end.lookup h = some (.loanShr ℓ v_mid) := by
    rw [State.lookup_of_update_disjoint hdisj_lh hupd_loan, hlook_mid]
  exact ⟨Ω_mid', Ω_end', hlook'_loan, hlook'_bor, hupd'_bor, hupd'_loan,
    .endSharedLoan (Or.inr rfl) hlook_end hnoBor_end (fun _ => hnoPtr_end) hupd_end⟩

theorem StateRel.mutBorrowToPtr_two_updates_of_sharedLoanToLoc
    {Ω₀ Ω' Ω_mid Ω_end : State} {h h_loan h_bor : Hole} {ℓ : Loan} {v u_loan u_bor w_bor w_loan : Val}
    (hlook : Ω₀.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω₀.containsBorrowShrRes ℓ)
    (hupd : Ω₀.update h (.loc ℓ v) = some Ω')
    (hloan : Ω₀.lookup h_loan = some u_loan)
    (hbor : Ω₀.lookup h_bor = some u_bor)
    (hdisj_lh : h_loan.Disjoint h)
    (hnot_pref_bor : ¬ h_bor.IsPrefixOf h)
    (hw_bor : w_bor.containsBorrowShrRes ℓ = Bool.false)
    (hupd_bor : Ω₀.update h_bor w_bor = some Ω_mid)
    (hupd_loan : Ω_mid.update h_loan w_loan = some Ω_end)
    (hnoBor_end : ¬ Ω_end.containsBorrowShrRes ℓ) :
    ∃ Ω_mid' Ω_end',
      Ω'.lookup h_loan = some u_loan ∧
      Ω'.lookup (h_bor.replaceStepAt h .loanShr .loc) = some u_bor ∧
      Ω'.update (h_bor.replaceStepAt h .loanShr .loc) w_bor = some Ω_mid' ∧
      Ω_mid'.update h_loan w_loan = some Ω_end' ∧
      Reorg .hlplPlus Ω_end Ω_end' := by
  have hnoBor' : ¬ Ω'.containsBorrowShrRes ℓ :=
    (StateRel.sharedLoanToLoc_not_containsBorrowShrRes_iff hlook hupd).mp hnoBor
  obtain ⟨hlook'_bor, hcomm_bor⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hlook hupd hnoBor' hbor hnot_pref_bor
  have hlook'_loan : Ω'.lookup h_loan = some u_loan := by
    rw [State.lookup_of_update_disjoint hdisj_lh.symm hupd, hloan]
  obtain ⟨v_mid, Ω_mid', hupd'_bor, hlook_mid, hupd_mid, _, _⟩ := hcomm_bor hupd_bor hw_bor
  obtain ⟨Ω_end', hupd'_loan, hupd_end⟩ := State.update_comm_of_disjoint hdisj_lh.symm hupd_mid hupd_loan
  have hlook_end : Ω_end.lookup h = some (.loanShr ℓ v_mid) := by
    rw [State.lookup_of_update_disjoint hdisj_lh hupd_loan, hlook_mid]
  exact ⟨Ω_mid', Ω_end', hlook'_loan, hlook'_bor, hupd'_bor, hupd'_loan,
    .sharedLoanToLoc rfl hlook_end hnoBor_end hupd_end⟩

theorem StateRel.mutBorrowToPtr_two_updates_of_endMutBorrow_prefix_bor
    {Ω₀ Ω₁_m Ω' Ω_mid Ω_end : State} {h_m_loan h_m_bor h_loan h_bor : Hole}
    {ℓ : Loan} {v u_loan u_bor w_bor w_loan : Val} {τ : Ty}
    (hm_loan : Ω₀.lookup h_m_loan = some (.loanMut ℓ τ))
    (hm_bor : Ω₀.lookup h_m_bor = some (.borrowMut ℓ v))
    (hnotInBor : h_m_bor.insideBorrowedValue = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁_m : Ω₀.update h_m_bor .bot = some Ω₁_m)
    (hupd₂_m : Ω₁_m.update h_m_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof)
    (hloan : Ω₀.lookup h_loan = some u_loan)
    (hbor : Ω₀.lookup h_bor = some u_bor)
    (hdisj_l_ml : h_loan.Disjoint h_m_loan)
    (hdisj_l_mb : h_loan.Disjoint h_m_bor)
    (hp_bor : h_m_bor.IsPrefixOf h_bor)
    (hne_bor : h_bor ≠ h_m_bor)
    (hw_bor_valid : w_bor.canEndMutBor = Bool.true)
    (hupd_bor : Ω₀.update h_bor w_bor = some Ω_mid)
    (hupd_loan : Ω_mid.update h_loan w_loan = some Ω_end)
    (hw_bor_size : w_bor.sizeof = u_bor.sizeof) :
    ∃ vh Ω_mid' Ω_end',
      h_bor = (h_m_bor.step .borrowMut).append vh ∧
      Ω'.lookup h_loan = some u_loan ∧
      Ω'.lookup (h_m_loan.append vh) = some u_bor ∧
      Ω'.update (h_m_loan.append vh) w_bor = some Ω_mid' ∧
      Ω_mid'.update h_loan w_loan = some Ω_end' ∧
      Reorg .hlplPlus Ω_end Ω_end' := by
  obtain ⟨vh, hbor_eq, hv_u, hlook'_bor, hcomm⟩ :=
    State.endMutBorrow_comm_of_isPrefixOf hm_loan hm_bor hvalid hupd₁_m hupd₂_m hbor hp_bor hne_bor
  have hlook'_loan : Ω'.lookup h_loan = some u_loan := by
    rw [State.lookup_of_update_disjoint hdisj_l_ml.symm hupd₂_m,
        State.lookup_of_update_disjoint hdisj_l_mb.symm hupd₁_m, hloan]
  obtain ⟨v_mid, Ω_mid', hv_upd, hm_loan_mid, hm_bor_mid, hupd₁_mid, hupd₂_mid, hupd'_bor⟩ :=
    hcomm hupd_bor
  obtain ⟨Ω₁_end, hupd_loan_₁, hupd₁_end⟩ :=
    State.update_comm_of_disjoint hdisj_l_mb.symm hupd₁_mid hupd_loan
  obtain ⟨Ω_end', hupd'_loan, hupd₂_end⟩ :=
    State.update_comm_of_disjoint hdisj_l_ml.symm hupd₂_mid hupd_loan_₁
  have hm_loan_end : Ω_end.lookup h_m_loan = some (.loanMut ℓ τ) := by
    rw [State.lookup_of_update_disjoint hdisj_l_ml hupd_loan, hm_loan_mid]
  have hm_bor_end : Ω_end.lookup h_m_bor = some (.borrowMut ℓ v_mid) := by
    rw [State.lookup_of_update_disjoint hdisj_l_mb hupd_loan, hm_bor_mid]
  have hvalid_mid : v_mid.canEndMutBor = Bool.true :=
    Val.update_canEndMutBor hvalid hw_bor_valid hv_upd
  have hsize_mid : v_mid.sizeof = τ.sizeof :=
    (Val.update_sizeof_eq hv_u hv_upd hw_bor_size).trans hsize
  exact ⟨vh, Ω_mid', Ω_end', hbor_eq, hlook'_loan, hlook'_bor, hupd'_bor, hupd'_loan,
    .endMutBorrow (Or.inr rfl) hm_loan_end hm_bor_end hnotInBor hvalid_mid hupd₁_end hupd₂_end hsize_mid⟩

theorem StateRel.mutBorrowToPtr_two_updates_of_activateReserved_prefix_bor
    {Ω₀ Ω₁_a Ω₂_a Ω₃_a Ω' Ω_mid Ω_end : State} {h_a_loan h_a_bor h_loan h_bor : Hole}
    {ℓ : Loan} {v u_loan u_bor w_bor w_loan : Val} {τ : Ty}
    (ha_loan : Ω₀.lookup h_a_loan = some (.loanShr ℓ v))
    (ha_bor : Ω₀.lookup h_a_bor = some (.borrowRes ℓ))
    (hvalid : v.canEndMutBor = Bool.true)
    (hnotInShr : h_a_loan.insideSharedValue = Bool.false)
    (hclear₁_a : Ω₀.update h_a_bor .bot = some Ω₁_a)
    (hclear₂_a : Ω₁_a.update h_a_loan v = some Ω₂_a)
    (hnoLoan_a : Ω₂_a.FreshLoan ℓ)
    (hupd₁_a : Ω₀.update h_a_bor (.borrowMut ℓ v) = some Ω₃_a)
    (hupd₂_a : Ω₃_a.update h_a_loan (.loanMut ℓ τ) = some Ω')
    (hsize : v.sizeof = τ.sizeof)
    (hloan : Ω₀.lookup h_loan = some u_loan)
    (hbor : Ω₀.lookup h_bor = some u_bor)
    (hdisj_l_al : h_loan.Disjoint h_a_loan)
    (hdisj_l_ab : h_loan.Disjoint h_a_bor)
    (hp_bor : h_a_loan.IsPrefixOf h_bor)
    (hne_bor : h_bor ≠ h_a_loan)
    (hw_bor_valid : w_bor.canEndMutBor = Bool.true)
    (hw_bor_loan : w_bor.containsLoan ℓ = Bool.false)
    (hw_loan_loan : w_loan.containsLoan ℓ = Bool.false)
    (hupd_bor : Ω₀.update h_bor w_bor = some Ω_mid)
    (hupd_loan : Ω_mid.update h_loan w_loan = some Ω_end)
    (hw_bor_size : w_bor.sizeof = u_bor.sizeof) :
    ∃ vh Ω_mid' Ω_end',
      h_bor = (h_a_loan.step .loanShr).append vh ∧
      Ω'.lookup h_loan = some u_loan ∧
      Ω'.lookup ((h_a_bor.step .borrowMut).append vh) = some u_bor ∧
      Ω'.update ((h_a_bor.step .borrowMut).append vh) w_bor = some Ω_mid' ∧
      Ω_mid'.update h_loan w_loan = some Ω_end' ∧
      Reorg .hlplPlus Ω_end Ω_end' := by
  obtain ⟨vh, hbor_eq, hv_u, hlook'_bor, hcomm⟩ :=
    State.activateReserved_comm_of_isPrefixOf ha_loan ha_bor hvalid hclear₁_a hclear₂_a hupd₁_a hupd₂_a hbor hp_bor hne_bor
  have hlook'_loan : Ω'.lookup h_loan = some u_loan := by
    rw [State.lookup_of_update_disjoint hdisj_l_al.symm hupd₂_a,
        State.lookup_of_update_disjoint hdisj_l_ab.symm hupd₁_a, hloan]
  obtain ⟨v_mid, Ω₁_m, Ω₂_m, Ω₃_m, Ω_mid', hv_upd, ha_loan_mid, ha_bor_mid, hclear₁_m, hclear₂_m, hupd₂_vh, hupd₁_m, hupd₂_m, hupd'_bor⟩ :=
    hcomm hupd_bor
  obtain ⟨Ω₁_end, hupd_loan_c₁, hclear₁_end⟩ :=
    State.update_comm_of_disjoint hdisj_l_ab.symm hclear₁_m hupd_loan
  obtain ⟨Ω₂_end, hupd_loan_c₂, hclear₂_end⟩ :=
    State.update_comm_of_disjoint hdisj_l_al.symm hclear₂_m hupd_loan_c₁
  obtain ⟨Ω₃_end, hupd_loan_u₁, hupd₁_end⟩ :=
    State.update_comm_of_disjoint hdisj_l_ab.symm hupd₁_m hupd_loan
  obtain ⟨Ω_end', hupd'_loan, hupd₂_end⟩ :=
    State.update_comm_of_disjoint hdisj_l_al.symm hupd₂_m hupd_loan_u₁
  have ha_loan_end : Ω_end.lookup h_a_loan = some (.loanShr ℓ v_mid) := by
    rw [State.lookup_of_update_disjoint hdisj_l_al hupd_loan, ha_loan_mid]
  have ha_bor_end : Ω_end.lookup h_a_bor = some (.borrowRes ℓ) := by
    rw [State.lookup_of_update_disjoint hdisj_l_ab hupd_loan, ha_bor_mid]
  have hvalid_mid : v_mid.canEndMutBor = Bool.true :=
    Val.update_canEndMutBor hvalid hw_bor_valid hv_upd
  have hnoLoan_m := State.update_freshLoan hnoLoan_a hw_bor_loan hupd₂_vh
  have hnoLoan_end := State.update_freshLoan hnoLoan_m hw_loan_loan hupd_loan_c₂
  have hsize_mid : v_mid.sizeof = τ.sizeof :=
    (Val.update_sizeof_eq hv_u hv_upd hw_bor_size).trans hsize
  exact ⟨vh, Ω_mid', Ω_end', hbor_eq, hlook'_loan, hlook'_bor, hupd'_bor, hupd'_loan,
    .activateReserved (Or.inr rfl) ha_loan_end ha_bor_end hvalid_mid hnotInShr
      hclear₁_end hclear₂_end hnoLoan_end hupd₁_end hupd₂_end hsize_mid⟩

theorem Hole.isPrefixOf_trans {h₁ h₂ h₃ : Hole}
    (hp₁ : h₁.IsPrefixOf h₂) (hp₂ : h₂.IsPrefixOf h₃) : h₁.IsPrefixOf h₃ := by
  induction h₃ with
  | id i =>
    simp only [Hole.IsPrefixOf] at hp₂
    subst hp₂
    exact hp₁
  | step h₃ δ ih =>
    rcases hp₂ with rfl | hp₂
    · exact hp₁
    · exact Or.inr (ih hp₂)

theorem Hole.append_right_inj {h : Hole} {vh₁ vh₂ : ValHole}
    (heq : h.append vh₁ = h.append vh₂) : vh₁ = vh₂ := by
  induction vh₁ generalizing vh₂ with
  | here =>
    cases vh₂ with
    | here => rfl
    | step vh₂' δ =>
      have hdep := congrArg Hole.depth heq
      simp [Hole.depth] at hdep
      omega
  | step vh₁' δ₁ ih =>
    cases vh₂ with
    | here =>
      have hdep := congrArg Hole.depth heq
      simp [Hole.depth] at hdep
      omega
    | step vh₂' δ₂ =>
      injection heq with h_eq hδ_eq
      subst hδ_eq
      rw [ih h_eq]

theorem Hole.not_isPrefixOf_of_loanShr_canEndMutBor
    {Ω : State} {h h' : Hole} {ℓ : Loan} {v w : Val}
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hvalid : v.canEndMutBor = Bool.true)
    (hlook' : Ω.lookup h' = some w)
    (hw : w.canEndMutBor = Bool.false)
    (hne : h ≠ h') :
    ¬ h.IsPrefixOf h' := by
  intro hp
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · exact hne rfl
  · have hδ : δ = .loanShr := by
      cases δ <;> try rfl
      all_goals
        rw [State.lookup_append hlook, Val.lookup_prepend] at hlook'
        simp [Val.lookup] at hlook'
    subst hδ
    rw [Hole.append_prepend] at hlook'
    have hstep : Ω.lookup (h.step .loanShr) = some v := by simp [State.lookup, hlook]
    rw [State.lookup_append hstep vh'] at hlook'
    have hcon := Val.lookup_canEndMutBor hvalid hlook'
    rw [hcon] at hw; contradiction

theorem StateRel.mutBorrowToPtr_reorg
    {Ω_l Ω_r Ω_r' Ω₁ Ω₂ Ω₃ : State} {h_loan h_bor : Hole} {ℓ₀ : Loan} {τ₀ : Ty} {v₀ : Val}
    (hloan_rel : Ω_r.lookup h_loan = some (.loanMut ℓ₀ τ₀))
    (hbor_rel : Ω_r.lookup h_bor = some (.borrowMut ℓ₀ v₀))
    (hsize_rel : v₀.sizeof = τ₀.sizeof)
    (hnotInShr_rel : h_loan.insideSharedValue = Bool.false)
    (hclear₁_rel : Ω_r.update h_bor .bot = some Ω₁)
    (hclear₂_rel : Ω₁.update h_loan .bot = some Ω₂)
    (hnoLoanCtx : Ω₂.FreshLoan ℓ₀)
    (hnoLoanVal : v₀.containsLoan ℓ₀ = Bool.false)
    (hupd₁_rel : Ω_r.update h_bor (.ptr ℓ₀) = some Ω₃)
    (hupd₂_rel : Ω₃.update h_loan (.loc ℓ₀ v₀) = some Ω_l)
    (hreorg : Reorg .hlplPlus Ω_r Ω_r') :
    ∃ Ω_l', Reorg .hlplPlus Ω_l Ω_l' ∧
      (Ω_l' = Ω_r' ∨
       ∃ h_loan' h_bor' v₀' Ω₁' Ω₂' Ω₃',
         Ω_r'.lookup h_loan' = some (.loanMut ℓ₀ τ₀) ∧
         Ω_r'.lookup h_bor' = some (.borrowMut ℓ₀ v₀') ∧
         v₀'.sizeof = τ₀.sizeof ∧
         h_loan'.insideSharedValue = Bool.false ∧
         Ω_r'.update h_bor' .bot = some Ω₁' ∧
         Ω₁'.update h_loan' .bot = some Ω₂' ∧
         Ω₂'.FreshLoan ℓ₀ ∧
         v₀'.containsLoan ℓ₀ = Bool.false ∧
         Ω_r'.update h_bor' (.ptr ℓ₀) = some Ω₃' ∧
         Ω₃'.update h_loan' (.loc ℓ₀ v₀') = some Ω_l') := by
  induction hreorg generalizing Ω_l Ω₁ Ω₂ Ω₃ h_loan h_bor v₀ with
  | @endPointer Ω₀ Ω' h ℓ hm hlook hupd =>
    have hne_loan := Hole.ne_of_lookup_ne hlook hloan_rel nofun
    have hne_bor := Hole.ne_of_lookup_ne hlook hbor_rel nofun
    have hnot_pref_loan := Hole.not_isPrefixOf_of_lookup_isAtomic_ne hlook (Val.isAtomic_ptr ℓ) hloan_rel hne_loan
    have hnot_pref_bor := Hole.not_isPrefixOf_of_lookup_isAtomic_ne hlook (Val.isAtomic_ptr ℓ) hbor_rel hne_bor
    obtain ⟨hlook_l, hcomm⟩ := StateRel.mutBorrowToPtr_of_not_isPrefixOf
      hloan_rel hbor_rel hnotInShr_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal
      hupd₁_rel hupd₂_rel hlook hnot_pref_bor hnot_pref_loan
    obtain ⟨v₀', Ω₁', Ω₂', Ω₃', Ω_l', hupd_l, hloan', hbor', hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂', hlast⟩ :=
      hcomm hupd rfl
    exact ⟨Ω_l', .endPointer hm hlook_l hupd_l,
      Or.inr ⟨h_loan, h_bor, v₀', Ω₁', Ω₂', Ω₃', hloan', hbor', (hlast hsize_rel rfl).1, hnotInShr_rel, hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂'⟩⟩
  | @endSharedReservedBorrow Ω₀ Ω' h h_sloan ℓ v v' hm hlook hv hnotInBor hsloan hupd =>
    have hatom : v.IsAtomic := by
      rcases hv with rfl | rfl
      · exact Val.isAtomic_borrowShr ℓ
      · exact Val.isAtomic_borrowRes ℓ
    have hne_loan : h ≠ h_loan := by
      rcases hv with rfl | rfl <;> exact Hole.ne_of_lookup_ne hlook hloan_rel nofun
    have hne_bor : h ≠ h_bor := by
      rcases hv with rfl | rfl <;> exact Hole.ne_of_lookup_ne hlook hbor_rel nofun
    have hnot_pref_loan := Hole.not_isPrefixOf_of_lookup_isAtomic_ne hlook hatom hloan_rel hne_loan
    have hnot_pref_bor := Hole.not_isPrefixOf_of_lookup_isAtomic_ne hlook hatom hbor_rel hne_bor
    obtain ⟨hlook_l, hcomm⟩ := StateRel.mutBorrowToPtr_of_not_isPrefixOf
      hloan_rel hbor_rel hnotInShr_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal
      hupd₁_rel hupd₂_rel hlook hnot_pref_bor hnot_pref_loan
    obtain ⟨v₀', Ω₁', Ω₂', Ω₃', Ω_l', hupd_l, hloan', hbor', hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂', hlast⟩ :=
      hcomm hupd rfl
    have hvw_size : (Val.bot .unit).sizeof = v.sizeof := by
      rcases hv with rfl | rfl <;> rfl
    obtain ⟨h_sloan_l, v'_l, hsloan_l⟩ := StateRel.mutBorrowToPtr_exists_loanShr
      hloan_rel hbor_rel hnotInShr_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal
      hupd₁_rel hupd₂_rel hsloan
    have hnotInBor_l : (h.moveMutBorAt h_bor h_loan).insideBorrowedValue = Bool.false := by
      rw [Hole.moveMutBorAt_eq_self_of_not_step_isPrefixOf
            (Hole.not_step_borrowMut_isPrefixOf_of_not_insideBorrowedValue hnotInBor), hnotInBor]
    exact ⟨Ω_l', .endSharedReservedBorrow hm hlook_l hv hnotInBor_l hsloan_l hupd_l,
      Or.inr ⟨h_loan, h_bor, v₀', Ω₁', Ω₂', Ω₃', hloan', hbor', (hlast hsize_rel hvw_size).1, hnotInShr_rel, hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂'⟩⟩
  | @sharedLoanToLoc Ω₀ Ω' h ℓ v hm hlook hnoBor hupd =>
    have hne_loan := Hole.ne_of_lookup_ne hlook hloan_rel nofun
    have hne_bor := Hole.ne_of_lookup_ne hlook hbor_rel nofun
    have hnot_pref_loan : ¬ h.IsPrefixOf h_loan :=
      Hole.not_isPrefixOf_of_lookup_loanShr_insideSharedValue_false hlook hloan_rel hnotInShr_rel hne_loan
    have hdisj_lh : h_loan.Disjoint h :=
      ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne hloan_rel (Val.isAtomic_loanMut ℓ₀) hlook hne_loan.symm,
       hnot_pref_loan⟩
    have hnoBor_l := StateRel.mutBorrowToPtr_not_containsBorrowShrRes hbor_rel hupd₁_rel hupd₂_rel hnoBor
    have hnoBor_₂ : ¬ Ω₂.containsBorrowShrRes ℓ :=
      State.update_not_containsBorrowShrRes (w := .bot)
        (State.update_not_containsBorrowShrRes (w := .bot) hnoBor rfl hclear₁_rel) rfl hclear₂_rel
    by_cases hp_bor : h.IsPrefixOf h_bor
    · have hnot_pref_bor_h := Hole.not_isPrefixOf_of_isPrefixOf_ne hp_bor hne_bor
      obtain ⟨Ω₁', Ω₂', _, _, hclear₁', hclear₂', hr₂⟩ :=
        StateRel.mutBorrowToPtr_two_updates_of_sharedLoanToLoc
          hlook hnoBor hupd hloan_rel hbor_rel hdisj_lh hnot_pref_bor_h rfl hclear₁_rel hclear₂_rel hnoBor_₂
      obtain ⟨Ω₃', Ω_l', hloan', hbor', hupd₁', hupd₂', hr_l⟩ :=
        StateRel.mutBorrowToPtr_two_updates_of_sharedLoanToLoc
          hlook hnoBor hupd hloan_rel hbor_rel hdisj_lh hnot_pref_bor_h rfl hupd₁_rel hupd₂_rel hnoBor_l
      exact ⟨Ω_l', hr_l,
        Or.inr ⟨h_loan, h_bor.replaceStepAt h .loanShr .loc, v₀, Ω₁', Ω₂', Ω₃',
          hloan', hbor', hsize_rel, hnotInShr_rel, hclear₁', hclear₂', Reorg.preserves_freshLoan hnoLoanCtx hr₂,
          hnoLoanVal, hupd₁', hupd₂'⟩⟩
    · obtain ⟨hlook_l, hcomm⟩ := StateRel.mutBorrowToPtr_of_not_isPrefixOf
        hloan_rel hbor_rel hnotInShr_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal
        hupd₁_rel hupd₂_rel hlook hp_bor hnot_pref_loan
      have hw : (Val.loc ℓ v).containsLoan ℓ₀ = Bool.false :=
        StateRel.mutBorrowToPtr_not_containsLoan_r (u := .loanShr ℓ v)
          hloan_rel hbor_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal hlook hp_bor hnot_pref_loan
      obtain ⟨v₀', Ω₁', Ω₂', Ω₃', Ω_l', hupd_l, hloan', hbor', hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂', hlast⟩ :=
        hcomm hupd hw
      exact ⟨Ω_l', .sharedLoanToLoc hm hlook_l hnoBor_l hupd_l,
        Or.inr ⟨h_loan, h_bor, v₀', Ω₁', Ω₂', Ω₃', hloan', hbor', (hlast hsize_rel rfl).1, hnotInShr_rel, hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂'⟩⟩
  | @endSharedLoan Ω₀ Ω' h ℓ v hm hlook hnoBor hnoPtr hupd =>
    have hne_loan := Hole.ne_of_lookup_ne hlook hloan_rel nofun
    have hne_bor := Hole.ne_of_lookup_ne hlook hbor_rel nofun
    have hℓ_ne := StateRel.mutBorrowToPtr_topLoan_ne
      hloan_rel hbor_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal hlook rfl hne_loan hne_bor
    have hnot_pref_loan : ¬ h.IsPrefixOf h_loan :=
      Hole.not_isPrefixOf_of_lookup_loanShr_insideSharedValue_false hlook hloan_rel hnotInShr_rel hne_loan
    have hdisj_lh : h_loan.Disjoint h :=
      ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne hloan_rel (Val.isAtomic_loanMut ℓ₀) hlook hne_loan.symm,
       hnot_pref_loan⟩
    have hnoBor_l := StateRel.mutBorrowToPtr_not_containsBorrowShrRes hbor_rel hupd₁_rel hupd₂_rel hnoBor
    have hnoPtr_l := StateRel.mutBorrowToPtr_not_containsPtr hbor_rel hupd₁_rel hupd₂_rel hℓ_ne (hnoPtr rfl)
    have hnoBor_₂ : ¬ Ω₂.containsBorrowShrRes ℓ :=
      State.update_not_containsBorrowShrRes (w := .bot)
        (State.update_not_containsBorrowShrRes (w := .bot) hnoBor rfl hclear₁_rel) rfl hclear₂_rel
    have hnoPtr_₂ : ¬ Ω₂.containsPtr ℓ := by
      have h₁ := State.update_not_containsPtr (w := .bot) (hnoPtr rfl) rfl hclear₁_rel
      exact State.update_not_containsPtr (w := .bot) h₁ rfl hclear₂_rel
    by_cases hp_bor : h.IsPrefixOf h_bor
    · have hnot_pref_bor_h := Hole.not_isPrefixOf_of_isPrefixOf_ne hp_bor hne_bor
      obtain ⟨Ω₁', Ω₂', _, _, hclear₁', hclear₂', hr₂⟩ :=
        StateRel.mutBorrowToPtr_two_updates_of_unwrap_loanShr
          hlook hupd hloan_rel hbor_rel hdisj_lh hnot_pref_bor_h hclear₁_rel hclear₂_rel hnoBor_₂ hnoPtr_₂
      obtain ⟨Ω₃', Ω_l', hloan', hbor', hupd₁', hupd₂', hr_l⟩ :=
        StateRel.mutBorrowToPtr_two_updates_of_unwrap_loanShr
          hlook hupd hloan_rel hbor_rel hdisj_lh hnot_pref_bor_h hupd₁_rel hupd₂_rel hnoBor_l hnoPtr_l
      exact ⟨Ω_l', hr_l,
        Or.inr ⟨h_loan, h_bor.unwrapStepAt h .loanShr, v₀, Ω₁', Ω₂', Ω₃',
          hloan', hbor', hsize_rel, hnotInShr_rel, hclear₁', hclear₂', Reorg.preserves_freshLoan hnoLoanCtx hr₂,
          hnoLoanVal, hupd₁', hupd₂'⟩⟩
    · obtain ⟨hlook_l, hcomm⟩ := StateRel.mutBorrowToPtr_of_not_isPrefixOf
        hloan_rel hbor_rel hnotInShr_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal
        hupd₁_rel hupd₂_rel hlook hp_bor hnot_pref_loan
      have hw : v.containsLoan ℓ₀ = Bool.false := by
        have h := StateRel.mutBorrowToPtr_not_containsLoan_r
          hloan_rel hbor_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal hlook hp_bor hnot_pref_loan
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
        exact h.2
      obtain ⟨v₀', Ω₁', Ω₂', Ω₃', Ω_l', hupd_l, hloan', hbor', hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂', hlast⟩ :=
        hcomm hupd hw
      exact ⟨Ω_l', .endSharedLoan hm hlook_l hnoBor_l (fun _ => hnoPtr_l) hupd_l,
        Or.inr ⟨h_loan, h_bor, v₀', Ω₁', Ω₂', Ω₃', hloan', hbor', (hlast hsize_rel rfl).1, hnotInShr_rel, hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂'⟩⟩
  | @endLoc Ω₀ Ω' h ℓ v hm hlook hnoPtr hnoBor hupd =>
    have hne_loan := Hole.ne_of_lookup_ne hlook hloan_rel nofun
    have hne_bor := Hole.ne_of_lookup_ne hlook hbor_rel nofun
    have hℓ_ne := StateRel.mutBorrowToPtr_topLoan_ne
      hloan_rel hbor_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal hlook rfl hne_loan hne_bor
    have hdisj_lb := Hole.disjoint_of_mutBorrowToPtr hloan_rel hbor_rel hnoLoanVal
    have hnoBor_l := StateRel.mutBorrowToPtr_not_containsBorrowShrRes hbor_rel hupd₁_rel hupd₂_rel (hnoBor rfl)
    have hnoPtr_l := StateRel.mutBorrowToPtr_not_containsPtr hbor_rel hupd₁_rel hupd₂_rel hℓ_ne hnoPtr
    have hnoBor_₂ : ¬ Ω₂.containsBorrowShrRes ℓ :=
      State.update_not_containsBorrowShrRes (w := .bot)
        (State.update_not_containsBorrowShrRes (w := .bot) (hnoBor rfl) rfl hclear₁_rel) rfl hclear₂_rel
    have hnoPtr_₂ : ¬ Ω₂.containsPtr ℓ := by
      have h₁ := State.update_not_containsPtr (w := .bot) hnoPtr rfl hclear₁_rel
      exact State.update_not_containsPtr (w := .bot) h₁ rfl hclear₂_rel
    by_cases hp : h.IsPrefixOf h_bor ∨ h.IsPrefixOf h_loan
    · have hnot_pref_loan_h : ¬ h_loan.IsPrefixOf h :=
        Hole.not_isPrefixOf_of_lookup_isAtomic_ne hloan_rel (Val.isAtomic_loanMut ℓ₀) hlook hne_loan.symm
      have hnot_pref_bor_h : ¬ h_bor.IsPrefixOf h := by
        intro hp_bh
        rcases hp with hp_hb | hp_hl
        · exact hne_bor (Hole.isPrefixOf_antisymm hp_hb hp_bh)
        · exact hdisj_lb.2 (Hole.isPrefixOf_trans hp_bh hp_hl)
      obtain ⟨Ω₁', Ω₂', _, _, hclear₁', hclear₂', hr₂⟩ :=
        StateRel.mutBorrowToPtr_two_updates_of_unwrap_loc
          hlook hupd hloan_rel hbor_rel hdisj_lb hnot_pref_bor_h hnot_pref_loan_h
          hclear₁_rel hclear₂_rel hnoPtr_₂ hnoBor_₂
      obtain ⟨Ω₃', Ω_l', hloan', hbor', hupd₁', hupd₂', hr_l⟩ :=
        StateRel.mutBorrowToPtr_two_updates_of_unwrap_loc
          hlook hupd hloan_rel hbor_rel hdisj_lb hnot_pref_bor_h hnot_pref_loan_h
          hupd₁_rel hupd₂_rel hnoPtr_l hnoBor_l
      have hnotInShr' : (h_loan.unwrapStepAt h .loc).insideSharedValue = Bool.false := by
        rw [Hole.insideSharedValue_unwrapStepAt_loc, hnotInShr_rel]
      exact ⟨Ω_l', hr_l,
        Or.inr ⟨h_loan.unwrapStepAt h .loc, h_bor.unwrapStepAt h .loc, v₀, Ω₁', Ω₂', Ω₃',
          hloan', hbor', hsize_rel, hnotInShr', hclear₁', hclear₂', Reorg.preserves_freshLoan hnoLoanCtx hr₂,
          hnoLoanVal, hupd₁', hupd₂'⟩⟩
    · rw [not_or] at hp
      obtain ⟨hlook_l, hcomm⟩ := StateRel.mutBorrowToPtr_of_not_isPrefixOf
        hloan_rel hbor_rel hnotInShr_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal
        hupd₁_rel hupd₂_rel hlook hp.1 hp.2
      have hw : v.containsLoan ℓ₀ = Bool.false := by
        have h := StateRel.mutBorrowToPtr_not_containsLoan_r
          hloan_rel hbor_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal hlook hp.1 hp.2
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
        exact h.2
      obtain ⟨v₀', Ω₁', Ω₂', Ω₃', Ω_l', hupd_l, hloan', hbor', hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂', hlast⟩ :=
        hcomm hupd hw
      exact ⟨Ω_l', .endLoc hm hlook_l hnoPtr_l (fun _ => hnoBor_l) hupd_l,
        Or.inr ⟨h_loan, h_bor, v₀', Ω₁', Ω₂', Ω₃', hloan', hbor', (hlast hsize_rel rfl).1, hnotInShr_rel, hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂'⟩⟩
  | @endMutBorrow Ω₀ Ω₁_m Ω' h_m_loan h_m_bor ℓ τ v hm hm_loan hm_bor hnotInBor hvalid hupd₁_m hupd₂_m hsize =>
    by_cases h_eq_loan : h_m_loan = h_loan
    · subst h_eq_loan
      rw [hloan_rel] at hm_loan
      injection hm_loan with h_eq
      injection h_eq with hℓ_eq hτ_eq
      subst hℓ_eq hτ_eq
      have h_eq_bor : h_m_bor = h_bor := by
        apply Classical.byContradiction
        intro hne_bor
        have hne_loan := Hole.ne_of_lookup_ne hm_bor hloan_rel nofun
        exact StateRel.mutBorrowToPtr_topLoan_ne
          hloan_rel hbor_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal hm_bor rfl hne_loan hne_bor rfl
      subst h_eq_bor
      rw [hbor_rel] at hm_bor
      injection hm_bor with h_eq
      injection h_eq with _ hv_eq
      subst hv_eq
      rw [hclear₁_rel] at hupd₁_m
      injection hupd₁_m with h₁_eq
      subst h₁_eq
      exact ⟨Ω', StateRel.mutBorrowToPtr_endMutBorrow_self
        hloan_rel hbor_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal hupd₁_rel hupd₂_rel hupd₂_m,
        Or.inl rfl⟩
    · have hne_ml_b := Hole.ne_of_lookup_ne hm_loan hbor_rel nofun
      have hℓ_ne := StateRel.mutBorrowToPtr_topLoan_ne
        hloan_rel hbor_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal hm_loan rfl h_eq_loan hne_ml_b
      have hne_mb_l := Hole.ne_of_lookup_ne hm_bor hloan_rel nofun
      have hne_mb_b : h_m_bor ≠ h_bor := by
        rintro rfl
        rw [hbor_rel] at hm_bor
        injection hm_bor with h_eq
        injection h_eq with hℓ_eq _
        exact hℓ_ne hℓ_eq.symm
      have hnot_pref_ml_l := Hole.not_isPrefixOf_of_lookup_isAtomic_ne hm_loan (Val.isAtomic_loanMut ℓ) hloan_rel h_eq_loan
      have hnot_pref_ml_b := Hole.not_isPrefixOf_of_lookup_isAtomic_ne hm_loan (Val.isAtomic_loanMut ℓ) hbor_rel hne_ml_b
      have hnot_pref_mb_l := Hole.not_isPrefixOf_of_canEndMutBor hm_bor hvalid hloan_rel rfl
      have hdisj_l_ml : h_loan.Disjoint h_m_loan :=
        ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne hloan_rel (Val.isAtomic_loanMut ℓ₀) hm_loan (Ne.symm h_eq_loan),
         hnot_pref_ml_l⟩
      have hdisj_l_mb : h_loan.Disjoint h_m_bor :=
        ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne hloan_rel (Val.isAtomic_loanMut ℓ₀) hm_bor hne_mb_l.symm,
         hnot_pref_mb_l⟩
      by_cases hp_bor : h_m_bor.IsPrefixOf h_bor
      · obtain ⟨vh, Ω₁', Ω₂', hbor_eq₁, _, _, hclear₁', hclear₂', hr₂⟩ :=
          StateRel.mutBorrowToPtr_two_updates_of_endMutBorrow_prefix_bor
            hm_loan hm_bor hnotInBor hvalid hupd₁_m hupd₂_m hsize hloan_rel hbor_rel
            hdisj_l_ml hdisj_l_mb hp_bor hne_mb_b.symm rfl hclear₁_rel hclear₂_rel rfl
        obtain ⟨vh', Ω₃', Ω_l', hbor_eq', hloan', hbor', hupd₁', hupd₂', hr_l⟩ :=
          StateRel.mutBorrowToPtr_two_updates_of_endMutBorrow_prefix_bor
            hm_loan hm_bor hnotInBor hvalid hupd₁_m hupd₂_m hsize hloan_rel hbor_rel
            hdisj_l_ml hdisj_l_mb hp_bor hne_mb_b.symm rfl hupd₁_rel hupd₂_rel rfl
        have hvh_eq : vh' = vh :=
          Hole.append_right_inj (hbor_eq'.symm.trans hbor_eq₁)
        rw [hvh_eq] at hbor' hupd₁'
        exact ⟨Ω_l', hr_l,
          Or.inr ⟨h_loan, h_m_loan.append vh, v₀, Ω₁', Ω₂', Ω₃',
            hloan', hbor', hsize_rel, hnotInShr_rel, hclear₁', hclear₂', Reorg.preserves_freshLoan hnoLoanCtx hr₂,
            hnoLoanVal, hupd₁', hupd₂'⟩⟩
      · obtain ⟨hm_bor_l, hcomm₁⟩ := StateRel.mutBorrowToPtr_of_not_isPrefixOf
          hloan_rel hbor_rel hnotInShr_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal
          hupd₁_rel hupd₂_rel hm_bor hp_bor hnot_pref_mb_l
        obtain ⟨hm_loan_l, _⟩ := StateRel.mutBorrowToPtr_of_not_isPrefixOf
          hloan_rel hbor_rel hnotInShr_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal
          hupd₁_rel hupd₂_rel hm_loan hnot_pref_ml_b hnot_pref_ml_l
        obtain ⟨v₀_m, Ω₁_m_rel, Ω₂_m_rel, Ω₃_m_rel, Ω₁_l, hupd₁_l, hloan_m, hbor_m, hclear₁_m, hclear₂_m, hnoCtx_m, hnoVal_m, hupd₁_m_rel, hupd₂_m_rel, hlast₁⟩ :=
          hcomm₁ hupd₁_m rfl
        have hdisj_m : h_m_loan.Disjoint h_m_bor :=
          ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne hm_loan (Val.isAtomic_loanMut ℓ) hm_bor
            (Hole.ne_of_lookup_ne hm_loan hm_bor nofun),
           Hole.not_isPrefixOf_of_canEndMutBor hm_bor hvalid hm_loan rfl⟩
        have hm_loan_₁ : Ω₁_m.lookup h_m_loan = some (.loanMut ℓ τ) := by
          rw [State.lookup_of_update_disjoint hdisj_m.symm hupd₁_m, hm_loan]
        obtain ⟨_, hcomm₂⟩ := StateRel.mutBorrowToPtr_of_not_isPrefixOf
          hloan_m hbor_m hnotInShr_rel hclear₁_m hclear₂_m hnoCtx_m hnoVal_m
          hupd₁_m_rel hupd₂_m_rel hm_loan_₁ hnot_pref_ml_b hnot_pref_ml_l
        have hw : v.containsLoan ℓ₀ = Bool.false := by
          have h := StateRel.mutBorrowToPtr_not_containsLoan_r
            hloan_rel hbor_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal hm_bor hp_bor hnot_pref_mb_l
          simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
          exact h.2
        obtain ⟨v₀', Ω₁', Ω₂', Ω₃', Ω_l', hupd₂_l, hloan', hbor', hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂', hlast₂⟩ :=
          hcomm₂ hupd₂_m hw
        have hnotInBor_l : (h_m_bor.moveMutBorAt h_bor h_loan).insideBorrowedValue = Bool.false := by
          rw [Hole.moveMutBorAt_eq_self_of_not_step_isPrefixOf
                (Hole.not_step_borrowMut_isPrefixOf_of_not_insideBorrowedValue hnotInBor), hnotInBor]
        exact ⟨Ω_l', .endMutBorrow hm hm_loan_l hm_bor_l hnotInBor_l hvalid hupd₁_l hupd₂_l hsize,
          Or.inr ⟨h_loan, h_bor, v₀', Ω₁', Ω₂', Ω₃', hloan', hbor', (hlast₂ (hlast₁ hsize_rel rfl).1 hsize).1, hnotInShr_rel, hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂'⟩⟩
  | @activateReserved Ω₀ Ω₁_a Ω₂_a Ω₃_a Ω' h_a_loan h_a_bor ℓ τ v hm ha_loan ha_bor hvalid hnotInShr hclear₁_a hclear₂_a hnoLoan_a hupd₁_a hupd₂_a hsize =>
    have hne_al_l := Hole.ne_of_lookup_ne ha_loan hloan_rel nofun
    have hne_al_b := Hole.ne_of_lookup_ne ha_loan hbor_rel nofun
    have hne_ab_l := Hole.ne_of_lookup_ne ha_bor hloan_rel nofun
    have hne_ab_b := Hole.ne_of_lookup_ne ha_bor hbor_rel nofun
    have hℓ_ne := StateRel.mutBorrowToPtr_topLoan_ne
      hloan_rel hbor_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal ha_loan rfl hne_al_l hne_al_b
    have hnot_pref_al_l := Hole.not_isPrefixOf_of_loanShr_canEndMutBor ha_loan hvalid hloan_rel rfl hne_al_l
    have hnot_pref_ab_l := Hole.not_isPrefixOf_of_lookup_isAtomic_ne ha_bor (Val.isAtomic_borrowRes ℓ) hloan_rel hne_ab_l
    have hnot_pref_ab_b := Hole.not_isPrefixOf_of_lookup_isAtomic_ne ha_bor (Val.isAtomic_borrowRes ℓ) hbor_rel hne_ab_b
    have hdisj_l_al : h_loan.Disjoint h_a_loan :=
      ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne hloan_rel (Val.isAtomic_loanMut ℓ₀) ha_loan hne_al_l.symm,
       hnot_pref_al_l⟩
    have hdisj_l_ab : h_loan.Disjoint h_a_bor :=
      ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne hloan_rel (Val.isAtomic_loanMut ℓ₀) ha_bor hne_ab_l.symm,
       hnot_pref_ab_l⟩
    by_cases hp_bor : h_a_loan.IsPrefixOf h_bor
    · obtain ⟨vh, hbor_eq, _, _, _⟩ :=
        State.activateReserved_comm_of_isPrefixOf ha_loan ha_bor hvalid hclear₁_a hclear₂_a hupd₁_a hupd₂_a
          hbor_rel hp_bor hne_al_b.symm
      have hlook_step : Ω₀.lookup (h_a_loan.step .loanShr) = some v := by simp [State.lookup, ha_loan]
      have hv_vh : v.lookup vh = some (.borrowMut ℓ₀ v₀) := by
        rw [← State.lookup_append hlook_step vh, ← hbor_eq]; exact hbor_rel
      have hlook_c₂ : Ω₂_a.lookup (h_a_loan.append vh) = some (.borrowMut ℓ₀ v₀) := by
        rw [State.lookup_append (State.lookup_of_update hclear₂_a) vh, hv_vh]
      have hv₀_no_ℓ : (Val.loc ℓ₀ v₀).containsLoan ℓ = Bool.false := by
        have h := State.lookup_not_containsLoan hnoLoan_a hlook_c₂
        simpa [Val.containsLoan] using h
      have hptr_no_ℓ : (Val.ptr ℓ₀).containsLoan ℓ = Bool.false := by
        simp [Val.containsLoan, beq_false_of_ne hℓ_ne]
      obtain ⟨vh₁, Ω₁', Ω₂', hbor_eq₁, _, _, hclear₁', hclear₂', hr₂⟩ :=
        StateRel.mutBorrowToPtr_two_updates_of_activateReserved_prefix_bor
          ha_loan ha_bor hvalid hnotInShr hclear₁_a hclear₂_a hnoLoan_a hupd₁_a hupd₂_a hsize
          hloan_rel hbor_rel hdisj_l_al hdisj_l_ab hp_bor hne_al_b.symm rfl rfl rfl hclear₁_rel hclear₂_rel rfl
      obtain ⟨vh₂, Ω₃', Ω_l', hbor_eq₂, hloan', hbor', hupd₁', hupd₂', hr_l⟩ :=
        StateRel.mutBorrowToPtr_two_updates_of_activateReserved_prefix_bor
          ha_loan ha_bor hvalid hnotInShr hclear₁_a hclear₂_a hnoLoan_a hupd₁_a hupd₂_a hsize
          hloan_rel hbor_rel hdisj_l_al hdisj_l_ab hp_bor hne_al_b.symm rfl hptr_no_ℓ hv₀_no_ℓ hupd₁_rel hupd₂_rel rfl
      have hvh_eq : vh₂ = vh₁ :=
        Hole.append_right_inj (hbor_eq₂.symm.trans hbor_eq₁)
      rw [hvh_eq] at hbor' hupd₁'
      exact ⟨Ω_l', hr_l,
        Or.inr ⟨h_loan, (h_a_bor.step .borrowMut).append vh₁, v₀, Ω₁', Ω₂', Ω₃',
          hloan', hbor', hsize_rel, hnotInShr_rel, hclear₁', hclear₂', Reorg.preserves_freshLoan hnoLoanCtx hr₂,
          hnoLoanVal, hupd₁', hupd₂'⟩⟩
    · have hne_ab_al := Hole.ne_of_lookup_ne ha_bor ha_loan nofun
      have hdisj_ab_al : h_a_bor.Disjoint h_a_loan :=
        ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne ha_bor (Val.isAtomic_borrowRes ℓ) ha_loan hne_ab_al,
         Hole.not_isPrefixOf_of_loanShr_canEndMutBor ha_loan hvalid ha_bor rfl hne_ab_al.symm⟩
      have ha_loan_c₁ : Ω₁_a.lookup h_a_loan = some (.loanShr ℓ v) := by
        rw [State.lookup_of_update_disjoint hdisj_ab_al hclear₁_a, ha_loan]
      have ha_loan_u₁ : Ω₃_a.lookup h_a_loan = some (.loanShr ℓ v) := by
        rw [State.lookup_of_update_disjoint hdisj_ab_al hupd₁_a, ha_loan]
      have hw : (Val.loanShr ℓ v).containsLoan ℓ₀ = Bool.false :=
        StateRel.mutBorrowToPtr_not_containsLoan_r
          hloan_rel hbor_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal ha_loan hp_bor hnot_pref_al_l
      have hw_bor : (Val.borrowMut ℓ v).containsLoan ℓ₀ = Bool.false := hw
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hw
      obtain ⟨ha_bor_l, hcomm_c₁⟩ := StateRel.mutBorrowToPtr_of_not_isPrefixOf
        hloan_rel hbor_rel hnotInShr_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal
        hupd₁_rel hupd₂_rel ha_bor hnot_pref_ab_b hnot_pref_ab_l
      obtain ⟨ha_loan_l, _⟩ := StateRel.mutBorrowToPtr_of_not_isPrefixOf
        hloan_rel hbor_rel hnotInShr_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal
        hupd₁_rel hupd₂_rel ha_loan hp_bor hnot_pref_al_l
      obtain ⟨v₀_c₁, Ω₁_c₁, Ω₂_c₁, Ω₃_c₁, Ω_l_c₁, hclear₁_l, hloan_c₁, hbor_c₁, hclear₁_c₁, hclear₂_c₁, hnoCtx_c₁, hnoVal_c₁, hupd₁_c₁, hupd₂_c₁, _⟩ :=
        hcomm_c₁ hclear₁_a rfl
      obtain ⟨_, hcomm_c₂⟩ := StateRel.mutBorrowToPtr_of_not_isPrefixOf
        hloan_c₁ hbor_c₁ hnotInShr_rel hclear₁_c₁ hclear₂_c₁ hnoCtx_c₁ hnoVal_c₁
        hupd₁_c₁ hupd₂_c₁ ha_loan_c₁ hp_bor hnot_pref_al_l
      obtain ⟨v₀_c₂, Ω₁_c₂, Ω₂_c₂, Ω₃_c₂, Ω_l_c₂, hclear₂_l, hloan_c₂, hbor_c₂, _, _, _, _, hupd₁_c₂, hupd₂_c₂, _⟩ :=
        hcomm_c₂ hclear₂_a hw.2
      have hnoLoan_l : Ω_l_c₂.FreshLoan ℓ :=
        StateRel.mutBorrowToPtr_freshLoan hbor_c₂ hupd₁_c₂ hupd₂_c₂ hℓ_ne hnoLoan_a
      obtain ⟨v₀_u₁, Ω₁_u₁, Ω₂_u₁, Ω₃_u₁, Ω_l_u₁, hupd₁_l, hloan_u₁, hbor_u₁, hclear₁_u₁, hclear₂_u₁, hnoCtx_u₁, hnoVal_u₁, hupd₁_u₁, hupd₂_u₁, hlast_u₁⟩ :=
        hcomm_c₁ hupd₁_a hw_bor
      obtain ⟨_, hcomm_u₂⟩ := StateRel.mutBorrowToPtr_of_not_isPrefixOf
        hloan_u₁ hbor_u₁ hnotInShr_rel hclear₁_u₁ hclear₂_u₁ hnoCtx_u₁ hnoVal_u₁
        hupd₁_u₁ hupd₂_u₁ ha_loan_u₁ hp_bor hnot_pref_al_l
      obtain ⟨v₀', Ω₁', Ω₂', Ω₃', Ω_l', hupd₂_l, hloan', hbor', hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂', hlast_u₂⟩ :=
        hcomm_u₂ hupd₂_a hw.1
      have hnotInShr_l : (h_a_loan.moveMutBorAt h_bor h_loan).insideSharedValue = Bool.false :=
        Hole.insideSharedValue_moveMutBorAt_eq_false hnotInShr_rel hnotInShr
      exact ⟨Ω_l', .activateReserved hm ha_loan_l ha_bor_l hvalid hnotInShr_l hclear₁_l hclear₂_l hnoLoan_l hupd₁_l hupd₂_l hsize,
        Or.inr ⟨h_loan, h_bor, v₀', Ω₁', Ω₂', Ω₃', hloan', hbor', (hlast_u₂ (hlast_u₁ hsize_rel rfl).1 hsize.symm).1, hnotInShr_rel, hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂'⟩⟩
  | @seq Ω₀ Ω_mid Ω_end h₁ h₂ ih₁ ih₂ =>
    obtain ⟨Ω₁_l, hr₁, hrel₁⟩ :=
      ih₁ hloan_rel hbor_rel hsize_rel hnotInShr_rel hclear₁_rel hclear₂_rel hnoLoanCtx hnoLoanVal hupd₁_rel hupd₂_rel
    rcases hrel₁ with rfl | ⟨h_loan', h_bor', v₀', Ω₁', Ω₂', Ω₃', hloan', hbor', hsize', hnotInShr', hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂'⟩
    · exact ⟨Ω_end, .seq hr₁ h₂, Or.inl rfl⟩
    · obtain ⟨Ω₂_l, hr₂, hrel₂⟩ :=
        ih₂ hloan' hbor' hsize' hnotInShr' hclear₁' hclear₂' hnoCtx' hnoVal' hupd₁' hupd₂'
      exact ⟨Ω₂_l, .seq hr₁ hr₂, hrel₂⟩
  | none Ω₀ =>
    exact ⟨Ω_l, .none Ω_l,
      Or.inr ⟨h_loan, h_bor, v₀, Ω₁, Ω₂, Ω₃, hloan_rel, hbor_rel, hsize_rel, hnotInShr_rel, hclear₁_rel, hclear₂_rel, hnoLoanCtx, hnoLoanVal, hupd₁_rel, hupd₂_rel⟩⟩

/-! ## `StateRel.sharedReservedToPtr` Preservation Under `Reorg .hlplPlus` -/

theorem StateRel.sharedReservedToPtr_not_containsBorrowShrRes
    {Ω_l Ω_r : State} {h_bor : Hole} {ℓ₀ ℓ : Loan}
    (hupd_rel : Ω_r.update h_bor (.ptr ℓ₀) = some Ω_l)
    (hno : ¬ Ω_r.containsBorrowShrRes ℓ) :
    ¬ Ω_l.containsBorrowShrRes ℓ :=
  State.update_not_containsBorrowShrRes (w := .ptr ℓ₀) hno rfl hupd_rel

theorem StateRel.sharedReservedToPtr_not_containsPtr
    {Ω_l Ω_r : State} {h_bor : Hole} {ℓ₀ ℓ : Loan}
    (hupd_rel : Ω_r.update h_bor (.ptr ℓ₀) = some Ω_l)
    (hne : ℓ ≠ ℓ₀)
    (hno : ¬ Ω_r.containsPtr ℓ) :
    ¬ Ω_l.containsPtr ℓ := by
  have hptr : (Val.ptr ℓ₀).containsPtr ℓ = Bool.false := by
    simp [Val.containsPtr, beq_false_of_ne hne]
  exact State.update_not_containsPtr (w := .ptr ℓ₀) hno hptr hupd_rel

theorem StateRel.sharedReservedToPtr_freshLoan
    {Ω_l Ω_r : State} {h_bor : Hole} {ℓ₀ ℓ : Loan}
    (hupd_rel : Ω_r.update h_bor (.ptr ℓ₀) = some Ω_l)
    (hne : ℓ ≠ ℓ₀)
    (hfresh : Ω_r.FreshLoan ℓ) :
    Ω_l.FreshLoan ℓ := by
  have hptr : (Val.ptr ℓ₀).containsLoan ℓ = Bool.false := by
    simp [Val.containsLoan, beq_false_of_ne hne]
  exact State.update_freshLoan hfresh hptr hupd_rel

theorem StateRel.sharedReservedToPtr_activateReserved_self
    {Ω_l Ω_r Ω₁_a Ω₂_a Ω₃_a Ω' : State} {h_a_loan h_bor : Hole} {ℓ₀ : Loan} {τ : Ty} {v : Val}
    (ha_loan : Ω_r.lookup h_a_loan = some (.loanShr ℓ₀ v))
    (ha_bor : Ω_r.lookup h_bor = some (.borrowRes ℓ₀))
    (hvalid : v.canEndMutBor = Bool.true)
    (hnotInShr : h_a_loan.insideSharedValue = Bool.false)
    (hclear₁_a : Ω_r.update h_bor .bot = some Ω₁_a)
    (hclear₂_a : Ω₁_a.update h_a_loan v = some Ω₂_a)
    (hnoLoan_a : Ω₂_a.FreshLoan ℓ₀)
    (hupd₁_a : Ω_r.update h_bor (.borrowMut ℓ₀ v) = some Ω₃_a)
    (hupd₂_a : Ω₃_a.update h_a_loan (.loanMut ℓ₀ τ) = some Ω')
    (hupd_rel : Ω_r.update h_bor (.ptr ℓ₀) = some Ω_l) :
    ∃ Ω_l' Ω₁' Ω₂' Ω₃',
      Reorg .hlplPlus Ω_l Ω_l' ∧
      Ω'.lookup h_a_loan = some (.loanMut ℓ₀ τ) ∧
      Ω'.lookup h_bor = some (.borrowMut ℓ₀ v) ∧
      h_a_loan.insideSharedValue = Bool.false ∧
      Ω'.update h_bor .bot = some Ω₁' ∧
      Ω₁'.update h_a_loan .bot = some Ω₂' ∧
      Ω₂'.FreshLoan ℓ₀ ∧
      v.containsLoan ℓ₀ = Bool.false ∧
      Ω'.update h_bor (.ptr ℓ₀) = some Ω₃' ∧
      Ω₃'.update h_a_loan (.loc ℓ₀ v) = some Ω_l' := by
  have hne_bl := Hole.ne_of_lookup_ne ha_bor ha_loan nofun
  have hdisj_bl : h_bor.Disjoint h_a_loan :=
    ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne ha_bor (Val.isAtomic_borrowRes ℓ₀) ha_loan hne_bl,
     Hole.not_isPrefixOf_of_loanShr_canEndMutBor ha_loan hvalid ha_bor rfl hne_bl.symm⟩
  have hlook_loan_l : Ω_l.lookup h_a_loan = some (.loanShr ℓ₀ v) := by
    rw [State.lookup_of_update_disjoint hdisj_bl hupd_rel, ha_loan]
  obtain ⟨Ω_l', hupd_l, _⟩ := State.update_lookup_self hlook_loan_l (.loc ℓ₀ v)
  have hlook_c₂_loan : Ω₂_a.lookup h_a_loan = some v := State.lookup_of_update hclear₂_a
  have hv_noLoan : v.containsLoan ℓ₀ = Bool.false :=
    State.lookup_not_containsLoan hnoLoan_a hlook_c₂_loan
  have hv_noBor : v.containsBorrowShrRes ℓ₀ = Bool.false :=
    Val.not_containsBorrowShrRes_of_not_containsLoan hv_noLoan
  have hnoBor_₂ : ¬ Ω₂_a.containsBorrowShrRes ℓ₀ :=
    State.not_containsBorrowShrRes_of_freshLoan hnoLoan_a
  have hupd_₁_from_₂ : Ω₂_a.update h_a_loan (.loanShr ℓ₀ v) = some Ω₁_a := by
    rw [State.update_idem hclear₂_a]
    have hlook_₁ : Ω₁_a.lookup h_a_loan = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_of_update_disjoint hdisj_bl hclear₁_a, ha_loan]
    exact State.update_self_of_lookup hlook_₁
  have hnoBor_₁ : ¬ Ω₁_a.containsBorrowShrRes ℓ₀ :=
    State.update_not_containsBorrowShrRes (w := .loanShr ℓ₀ v) hnoBor_₂ hv_noBor hupd_₁_from_₂
  have hupd_l_from_₁ : Ω₁_a.update h_bor (.ptr ℓ₀) = some Ω_l := by
    rw [State.update_idem hclear₁_a, hupd_rel]
  have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ₀ :=
    State.update_not_containsBorrowShrRes (w := .ptr ℓ₀) hnoBor_₁ rfl hupd_l_from_₁
  have hloan' : Ω'.lookup h_a_loan = some (.loanMut ℓ₀ τ) := State.lookup_of_update hupd₂_a
  have hbor' : Ω'.lookup h_bor = some (.borrowMut ℓ₀ v) := by
    rw [State.lookup_of_update_disjoint hdisj_bl.symm hupd₂_a, State.lookup_of_update hupd₁_a]
  have hclear₁_from_₃ : Ω₃_a.update h_bor .bot = some Ω₁_a := by
    rw [State.update_idem hupd₁_a, hclear₁_a]
  obtain ⟨Ω₁', hclear₁', hupd_loan_₁⟩ :=
    State.update_comm_of_disjoint hdisj_bl.symm hupd₂_a hclear₁_from_₃
  obtain ⟨Ω₂', hclear₂', _⟩ := State.update_lookup_self (State.lookup_of_update hupd_loan_₁) .bot
  have hupd_₂'_from_₂ : Ω₂_a.update h_a_loan .bot = some Ω₂' := by
    rw [State.update_idem hclear₂_a, ← State.update_idem hupd_loan_₁, hclear₂']
  have hnoLoan_₂' : Ω₂'.FreshLoan ℓ₀ :=
    State.update_freshLoan hnoLoan_a rfl hupd_₂'_from_₂
  have hupd_rel_from_₃ : Ω₃_a.update h_bor (.ptr ℓ₀) = some Ω_l := by
    rw [State.update_idem hupd₁_a, hupd_rel]
  obtain ⟨Ω₃', hupd₁', hupd_loan_₃⟩ :=
    State.update_comm_of_disjoint hdisj_bl.symm hupd₂_a hupd_rel_from_₃
  have hupd₂' : Ω₃'.update h_a_loan (.loc ℓ₀ v) = some Ω_l' := by
    rw [State.update_idem hupd_loan_₃, hupd_l]
  exact ⟨Ω_l', Ω₁', Ω₂', Ω₃',
    .sharedLoanToLoc rfl hlook_loan_l hnoBor_l hupd_l,
    hloan', hbor', hnotInShr, hclear₁', hclear₂', hnoLoan_₂', hv_noLoan, hupd₁', hupd₂'⟩

theorem StateRel.sharedReservedToPtr_exists_loanShr
    {Ω_l Ω_r : State} {h_bor h_sloan : Hole} {ℓ₀ ℓ : Loan} {v₀ v' : Val}
    (hlook_rel : Ω_r.lookup h_bor = some v₀)
    (hv₀ : v₀ = .borrowShr ℓ₀ ∨ v₀ = .borrowRes ℓ₀)
    (hupd_rel : Ω_r.update h_bor (.ptr ℓ₀) = some Ω_l)
    (hsloan : Ω_r.lookup h_sloan = some (.loanShr ℓ v')) :
    ∃ v'_l, Ω_l.lookup h_sloan = some (.loanShr ℓ v'_l) := by
  have hne : h_sloan ≠ h_bor := by
    rcases hv₀ with rfl | rfl <;> exact Hole.ne_of_lookup_ne hsloan hlook_rel nofun
  by_cases hp : h_sloan.IsPrefixOf h_bor
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hne rfl)
    · have hδ : δ = .loanShr := by
        cases δ <;> try rfl
        all_goals
          rw [State.lookup_append hsloan, Val.lookup_prepend] at hlook_rel
          simp [Val.lookup] at hlook_rel
      subst hδ
      rw [Hole.append_prepend] at hupd_rel
      have hlook_step : Ω_r.lookup (h_sloan.step .loanShr) = some v' := by
        simp [State.lookup, hsloan]
      obtain ⟨v'_l, _, hupd_step⟩ := State.update_append_inv hlook_step vh' hupd_rel
      have hupd_s : Ω_r.update h_sloan (.loanShr ℓ v'_l) = some Ω_l := by
        simpa [State.update, hsloan] using hupd_step
      exact ⟨v'_l, State.lookup_of_update hupd_s⟩
  · exact ⟨v', (StateRel.sharedReservedToPtr_of_not_isPrefixOf hlook_rel hv₀ hupd_rel hsloan hp).2.1⟩

theorem StateRel.sharedReservedToPtr_activateReserved_ne
    {Ω_r Ω₁ Ω₂ : State} {h_bor h_a_loan h_a_bor : Hole} {ℓ₀ ℓ : Loan} {v₀ v : Val}
    (hlook_rel : Ω_r.lookup h_bor = some v₀)
    (hv₀ : v₀ = .borrowShr ℓ₀ ∨ v₀ = .borrowRes ℓ₀)
    (ha_loan : Ω_r.lookup h_a_loan = some (.loanShr ℓ v))
    (ha_bor : Ω_r.lookup h_a_bor = some (.borrowRes ℓ))
    (hvalid : v.canEndMutBor = Bool.true)
    (hclear₁ : Ω_r.update h_a_bor .bot = some Ω₁)
    (hclear₂ : Ω₁.update h_a_loan v = some Ω₂)
    (hnoLoan : Ω₂.FreshLoan ℓ)
    (hne_bor : h_a_bor ≠ h_bor) :
    ℓ ≠ ℓ₀ := by
  rintro rfl
  have hatom₀ : v₀.IsAtomic := by
    rcases hv₀ with rfl | rfl
    · exact Val.isAtomic_borrowShr ℓ
    · exact Val.isAtomic_borrowRes ℓ
  have hdisj_ab_b : h_a_bor.Disjoint h_bor :=
    ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne ha_bor (Val.isAtomic_borrowRes ℓ) hlook_rel hne_bor,
     Hole.not_isPrefixOf_of_lookup_isAtomic_ne hlook_rel hatom₀ ha_bor hne_bor.symm⟩
  have hne_ab_al := Hole.ne_of_lookup_ne ha_bor ha_loan nofun
  have hdisj_ab_al : h_a_bor.Disjoint h_a_loan :=
    ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne ha_bor (Val.isAtomic_borrowRes ℓ) ha_loan hne_ab_al,
     Hole.not_isPrefixOf_of_loanShr_canEndMutBor ha_loan hvalid ha_bor rfl hne_ab_al.symm⟩
  have hlook₁_rel : Ω₁.lookup h_bor = some v₀ := by
    rw [State.lookup_of_update_disjoint hdisj_ab_b hclear₁, hlook_rel]
  have ha_loan₁ : Ω₁.lookup h_a_loan = some (.loanShr ℓ v) := by
    rw [State.lookup_of_update_disjoint hdisj_ab_al hclear₁, ha_loan]
  have hne_b_al : h_bor ≠ h_a_loan := by
    rcases hv₀ with rfl | rfl <;> exact Hole.ne_of_lookup_ne hlook_rel ha_loan nofun
  have hnot_pref : ¬ h_bor.IsPrefixOf h_a_loan :=
    Hole.not_isPrefixOf_of_lookup_isAtomic_ne hlook₁_rel hatom₀ ha_loan₁ hne_b_al
  obtain ⟨hlook₂, _⟩ := State.unwrap_loanShr_comm_of_not_isPrefixOf ha_loan₁ hclear₂ hlook₁_rel hnot_pref
  have hno := State.lookup_not_containsLoan hnoLoan hlook₂
  rcases hv₀ with rfl | rfl <;> simp [Val.containsLoan] at hno

theorem StateRel.sharedReservedToPtr_reorg
    {Ω_l Ω_r Ω_r' : State} {h_bor : Hole} {ℓ₀ : Loan} {v₀ : Val}
    (hlook_rel : Ω_r.lookup h_bor = some v₀)
    (hv₀ : v₀ = .borrowShr ℓ₀ ∨ v₀ = .borrowRes ℓ₀)
    (hupd_rel : Ω_r.update h_bor (.ptr ℓ₀) = some Ω_l)
    (hreorg : Reorg .hlplPlus Ω_r Ω_r') :
    ∃ Ω_l', Reorg .hlplPlus Ω_l Ω_l' ∧
      (Ω_l' = Ω_r' ∨
       (∃ h_loan' h_bor' τ₀ v₀' Ω₁' Ω₂' Ω₃',
          Ω_r'.lookup h_loan' = some (.loanMut ℓ₀ τ₀) ∧
          Ω_r'.lookup h_bor' = some (.borrowMut ℓ₀ v₀') ∧
          v₀'.sizeof = τ₀.sizeof ∧
          h_loan'.insideSharedValue = Bool.false ∧
          Ω_r'.update h_bor' .bot = some Ω₁' ∧
          Ω₁'.update h_loan' .bot = some Ω₂' ∧
          Ω₂'.FreshLoan ℓ₀ ∧
          v₀'.containsLoan ℓ₀ = Bool.false ∧
          Ω_r'.update h_bor' (.ptr ℓ₀) = some Ω₃' ∧
          Ω₃'.update h_loan' (.loc ℓ₀ v₀') = some Ω_l') ∨
       (∃ h_bor' v₀',
          Ω_r'.lookup h_bor' = some v₀' ∧
          (v₀' = .borrowShr ℓ₀ ∨ v₀' = .borrowRes ℓ₀) ∧
          Ω_r'.update h_bor' (.ptr ℓ₀) = some Ω_l')) := by
  induction hreorg generalizing Ω_l h_bor v₀ with
  | @endPointer Ω₀ Ω' h ℓ hm hlook hupd =>
    have hne : h ≠ h_bor := by
      rcases hv₀ with rfl | rfl <;> exact Hole.ne_of_lookup_ne hlook hlook_rel nofun
    have hnot_pref := Hole.not_isPrefixOf_of_lookup_isAtomic_ne hlook (Val.isAtomic_ptr ℓ) hlook_rel hne
    obtain ⟨_, hlook_l, hcomm⟩ := StateRel.sharedReservedToPtr_of_not_isPrefixOf hlook_rel hv₀ hupd_rel hlook hnot_pref
    obtain ⟨Ω_l', hupd_l, hlook'_rel, hupd'_rel, _⟩ := hcomm hupd
    exact ⟨Ω_l', .endPointer hm hlook_l hupd_l,
      Or.inr (Or.inr ⟨h_bor, v₀, hlook'_rel, hv₀, hupd'_rel⟩)⟩
  | @endSharedReservedBorrow Ω₀ Ω' h h_sloan ℓ v v' hm hlook hv hnotInBor hsloan hupd =>
    by_cases heq : h = h_bor
    · subst heq
      have hlook_l : Ω_l.lookup h = some (.ptr ℓ₀) := State.lookup_of_update hupd_rel
      have hupd_l : Ω_l.update h .bot = some Ω' := by
        rw [State.update_idem hupd_rel, hupd]
      exact ⟨Ω', .endPointer (Or.inr rfl) hlook_l hupd_l, Or.inl rfl⟩
    · have hatom : v.IsAtomic := by
        rcases hv with rfl | rfl
        · exact Val.isAtomic_borrowShr ℓ
        · exact Val.isAtomic_borrowRes ℓ
      have hnot_pref := Hole.not_isPrefixOf_of_lookup_isAtomic_ne hlook hatom hlook_rel heq
      obtain ⟨_, hlook_l, hcomm⟩ := StateRel.sharedReservedToPtr_of_not_isPrefixOf hlook_rel hv₀ hupd_rel hlook hnot_pref
      obtain ⟨Ω_l', hupd_l, hlook'_rel, hupd'_rel, _⟩ := hcomm hupd
      obtain ⟨v'_l, hsloan_l⟩ := StateRel.sharedReservedToPtr_exists_loanShr hlook_rel hv₀ hupd_rel hsloan
      exact ⟨Ω_l', .endSharedReservedBorrow hm hlook_l hv hnotInBor hsloan_l hupd_l,
        Or.inr (Or.inr ⟨h_bor, v₀, hlook'_rel, hv₀, hupd'_rel⟩)⟩
  | @sharedLoanToLoc Ω₀ Ω' h ℓ v hm hlook hnoBor hupd =>
    have hne : h ≠ h_bor := by
      rcases hv₀ with rfl | rfl <;> exact Hole.ne_of_lookup_ne hlook hlook_rel nofun
    have hnoBor_l := StateRel.sharedReservedToPtr_not_containsBorrowShrRes hupd_rel hnoBor
    by_cases hp : h.IsPrefixOf h_bor
    · have hnot_pref := Hole.not_isPrefixOf_of_isPrefixOf_ne hp hne
      have hnoBor' : ¬ Ω'.containsBorrowShrRes ℓ :=
        (StateRel.sharedLoanToLoc_not_containsBorrowShrRes_iff hlook hupd).mp hnoBor
      obtain ⟨hlook'_rel, hcomm⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hlook hupd hnoBor' hlook_rel hnot_pref
      obtain ⟨v_l, Ω_l', hupd'_rel, hlook_l, hupd_l, _, _⟩ := hcomm hupd_rel rfl
      exact ⟨Ω_l', .sharedLoanToLoc hm hlook_l hnoBor_l hupd_l,
        Or.inr (Or.inr ⟨h_bor.replaceStepAt h .loanShr .loc, v₀, hlook'_rel, hv₀, hupd'_rel⟩)⟩
    · obtain ⟨_, hlook_l, hcomm⟩ := StateRel.sharedReservedToPtr_of_not_isPrefixOf hlook_rel hv₀ hupd_rel hlook hp
      obtain ⟨Ω_l', hupd_l, hlook'_rel, hupd'_rel, _⟩ := hcomm hupd
      exact ⟨Ω_l', .sharedLoanToLoc hm hlook_l hnoBor_l hupd_l,
        Or.inr (Or.inr ⟨h_bor, v₀, hlook'_rel, hv₀, hupd'_rel⟩)⟩
  | @endSharedLoan Ω₀ Ω' h ℓ v hm hlook hnoBor hnoPtr hupd =>
    have hne : h ≠ h_bor := by
      rcases hv₀ with rfl | rfl <;> exact Hole.ne_of_lookup_ne hlook hlook_rel nofun
    have hbor_r := State.containsBorrowShrRes_of_lookup hlook_rel hv₀
    have hℓ_ne : ℓ ≠ ℓ₀ := by rintro rfl; exact hnoBor hbor_r
    have hnoBor_l := StateRel.sharedReservedToPtr_not_containsBorrowShrRes hupd_rel hnoBor
    have hnoPtr_l := StateRel.sharedReservedToPtr_not_containsPtr hupd_rel hℓ_ne (hnoPtr rfl)
    by_cases hp : h.IsPrefixOf h_bor
    · have hnot_pref := Hole.not_isPrefixOf_of_isPrefixOf_ne hp hne
      obtain ⟨hlook'_rel, hcomm⟩ := State.unwrap_loanShr_comm_of_not_isPrefixOf hlook hupd hlook_rel hnot_pref
      obtain ⟨v_l, Ω_l', _, hlook_l, hupd_l, hupd'_rel⟩ := hcomm hupd_rel
      exact ⟨Ω_l', .endSharedLoan hm hlook_l hnoBor_l (fun _ => hnoPtr_l) hupd_l,
        Or.inr (Or.inr ⟨h_bor.unwrapStepAt h .loanShr, v₀, hlook'_rel, hv₀, hupd'_rel⟩)⟩
    · obtain ⟨_, hlook_l, hcomm⟩ := StateRel.sharedReservedToPtr_of_not_isPrefixOf hlook_rel hv₀ hupd_rel hlook hp
      obtain ⟨Ω_l', hupd_l, hlook'_rel, hupd'_rel, _⟩ := hcomm hupd
      exact ⟨Ω_l', .endSharedLoan hm hlook_l hnoBor_l (fun _ => hnoPtr_l) hupd_l,
        Or.inr (Or.inr ⟨h_bor, v₀, hlook'_rel, hv₀, hupd'_rel⟩)⟩
  | @endLoc Ω₀ Ω' h ℓ v hm hlook hnoPtr hnoBor hupd =>
    have hne : h ≠ h_bor := by
      rcases hv₀ with rfl | rfl <;> exact Hole.ne_of_lookup_ne hlook hlook_rel nofun
    have hbor_r := State.containsBorrowShrRes_of_lookup hlook_rel hv₀
    have hℓ_ne : ℓ ≠ ℓ₀ := by rintro rfl; exact (hnoBor rfl) hbor_r
    have hnoBor_l := StateRel.sharedReservedToPtr_not_containsBorrowShrRes hupd_rel (hnoBor rfl)
    have hnoPtr_l := StateRel.sharedReservedToPtr_not_containsPtr hupd_rel hℓ_ne hnoPtr
    by_cases hp : h.IsPrefixOf h_bor
    · have hnot_pref := Hole.not_isPrefixOf_of_isPrefixOf_ne hp hne
      obtain ⟨hlook'_rel, hcomm⟩ := State.unwrap_loc_comm_of_not_isPrefixOf hlook hupd hlook_rel hnot_pref
      obtain ⟨v_l, Ω_l', _, hlook_l, hupd_l, hupd'_rel⟩ := hcomm hupd_rel
      exact ⟨Ω_l', .endLoc hm hlook_l hnoPtr_l (fun _ => hnoBor_l) hupd_l,
        Or.inr (Or.inr ⟨h_bor.unwrapStepAt h .loc, v₀, hlook'_rel, hv₀, hupd'_rel⟩)⟩
    · obtain ⟨_, hlook_l, hcomm⟩ := StateRel.sharedReservedToPtr_of_not_isPrefixOf hlook_rel hv₀ hupd_rel hlook hp
      obtain ⟨Ω_l', hupd_l, hlook'_rel, hupd'_rel, _⟩ := hcomm hupd
      exact ⟨Ω_l', .endLoc hm hlook_l hnoPtr_l (fun _ => hnoBor_l) hupd_l,
        Or.inr (Or.inr ⟨h_bor, v₀, hlook'_rel, hv₀, hupd'_rel⟩)⟩
  | @endMutBorrow Ω₀ Ω₁_m Ω' h_m_loan h_m_bor ℓ τ v hm hm_loan hm_bor hnotInBor hvalid hupd₁_m hupd₂_m hsize =>
    have hne_ml : h_m_loan ≠ h_bor := by
      rcases hv₀ with rfl | rfl <;> exact Hole.ne_of_lookup_ne hm_loan hlook_rel nofun
    have hne_mb : h_m_bor ≠ h_bor := by
      rcases hv₀ with rfl | rfl <;> exact Hole.ne_of_lookup_ne hm_bor hlook_rel nofun
    have hnot_pref_ml := Hole.not_isPrefixOf_of_lookup_isAtomic_ne hm_loan (Val.isAtomic_loanMut ℓ) hlook_rel hne_ml
    by_cases hp_mb : h_m_bor.IsPrefixOf h_bor
    · obtain ⟨vh, _, hv_u, hlook'_rel, hcomm⟩ :=
        State.endMutBorrow_comm_of_isPrefixOf hm_loan hm_bor hvalid hupd₁_m hupd₂_m hlook_rel hp_mb hne_mb.symm
      obtain ⟨v_l, Ω_l', hv_upd, hm_loan_l, hm_bor_l, hupd₁_l, hupd₂_l, hupd'_rel⟩ := hcomm hupd_rel
      have hvalid_l : v_l.canEndMutBor = Bool.true :=
        Val.update_canEndMutBor hvalid rfl hv_upd
      have hsize_l : v_l.sizeof = τ.sizeof :=
        (Val.update_sizeof_eq hv_u hv_upd (by rcases hv₀ with rfl | rfl <;> rfl)).trans hsize
      exact ⟨Ω_l', .endMutBorrow hm hm_loan_l hm_bor_l hnotInBor hvalid_l hupd₁_l hupd₂_l hsize_l,
        Or.inr (Or.inr ⟨h_m_loan.append vh, v₀, hlook'_rel, hv₀, hupd'_rel⟩)⟩
    · obtain ⟨_, hm_bor_l, hcomm₁⟩ := StateRel.sharedReservedToPtr_of_not_isPrefixOf hlook_rel hv₀ hupd_rel hm_bor hp_mb
      obtain ⟨_, hm_loan_l, _⟩ := StateRel.sharedReservedToPtr_of_not_isPrefixOf hlook_rel hv₀ hupd_rel hm_loan hnot_pref_ml
      obtain ⟨Ω₁_l, hupd₁_l, hlook₁_rel, hupd₁_rel, _⟩ := hcomm₁ hupd₁_m
      have hdisj_m : h_m_loan.Disjoint h_m_bor :=
        ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne hm_loan (Val.isAtomic_loanMut ℓ) hm_bor
          (Hole.ne_of_lookup_ne hm_loan hm_bor nofun),
         Hole.not_isPrefixOf_of_canEndMutBor hm_bor hvalid hm_loan rfl⟩
      have hm_loan₁ : Ω₁_m.lookup h_m_loan = some (.loanMut ℓ τ) := by
        rw [State.lookup_of_update_disjoint hdisj_m.symm hupd₁_m, hm_loan]
      obtain ⟨_, _, hcomm₂⟩ := StateRel.sharedReservedToPtr_of_not_isPrefixOf hlook₁_rel hv₀ hupd₁_rel hm_loan₁ hnot_pref_ml
      obtain ⟨Ω_l', hupd₂_l, hlook'_rel, hupd'_rel, _⟩ := hcomm₂ hupd₂_m
      exact ⟨Ω_l', .endMutBorrow hm hm_loan_l hm_bor_l hnotInBor hvalid hupd₁_l hupd₂_l hsize,
        Or.inr (Or.inr ⟨h_bor, v₀, hlook'_rel, hv₀, hupd'_rel⟩)⟩
  | @activateReserved Ω₀ Ω₁_a Ω₂_a Ω₃_a Ω' h_a_loan h_a_bor ℓ τ v hm ha_loan ha_bor hvalid hnotInShr hclear₁_a hclear₂_a hnoLoan_a hupd₁_a hupd₂_a hsize =>
    by_cases h_eq_bor : h_a_bor = h_bor
    · subst h_eq_bor
      rw [ha_bor] at hlook_rel
      injection hlook_rel with h_eq
      subst h_eq
      rcases hv₀ with hcon | hℓ_eq
      · contradiction
      · injection hℓ_eq with hℓ_eq'
        subst hℓ_eq'
        obtain ⟨Ω_l', Ω₁', Ω₂', Ω₃', hr_l, hloan', hbor', hnotInShr', hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂'⟩ :=
          StateRel.sharedReservedToPtr_activateReserved_self
            ha_loan ha_bor hvalid hnotInShr hclear₁_a hclear₂_a hnoLoan_a hupd₁_a hupd₂_a hupd_rel
        exact ⟨Ω_l', hr_l,
          Or.inr (Or.inl ⟨h_a_loan, h_a_bor, τ, v, Ω₁', Ω₂', Ω₃',
            hloan', hbor', hsize, hnotInShr', hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂'⟩)⟩
    · have hne_al : h_a_loan ≠ h_bor := by
        rcases hv₀ with rfl | rfl <;> exact Hole.ne_of_lookup_ne ha_loan hlook_rel nofun
      have hℓ_ne := StateRel.sharedReservedToPtr_activateReserved_ne
        hlook_rel hv₀ ha_loan ha_bor hvalid hclear₁_a hclear₂_a hnoLoan_a h_eq_bor
      have hnot_pref_ab := Hole.not_isPrefixOf_of_lookup_isAtomic_ne ha_bor (Val.isAtomic_borrowRes ℓ) hlook_rel h_eq_bor
      by_cases hp_al : h_a_loan.IsPrefixOf h_bor
      · obtain ⟨vh, _, hv_u, hlook'_rel, hcomm⟩ :=
          State.activateReserved_comm_of_isPrefixOf ha_loan ha_bor hvalid hclear₁_a hclear₂_a hupd₁_a hupd₂_a
            hlook_rel hp_al hne_al.symm
        obtain ⟨v_l, Ω₁_l, Ω₂_l, Ω₃_l, Ω_l', hv_upd, ha_loan_l, ha_bor_l, hclear₁_l, hclear₂_l, hupd_c₂_vh, hupd₁_l, hupd₂_l, hupd'_rel⟩ :=
          hcomm hupd_rel
        have hvalid_l : v_l.canEndMutBor = Bool.true :=
          Val.update_canEndMutBor hvalid rfl hv_upd
        have hsize_l : v_l.sizeof = τ.sizeof :=
          (Val.update_sizeof_eq hv_u hv_upd (by rcases hv₀ with rfl | rfl <;> rfl)).trans hsize
        have hptr_no_ℓ : (Val.ptr ℓ₀).containsLoan ℓ = Bool.false := by
          simp [Val.containsLoan, beq_false_of_ne hℓ_ne]
        have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
          State.update_freshLoan hnoLoan_a hptr_no_ℓ hupd_c₂_vh
        exact ⟨Ω_l', .activateReserved hm ha_loan_l ha_bor_l hvalid_l hnotInShr hclear₁_l hclear₂_l hnoLoan_l hupd₁_l hupd₂_l hsize_l,
          Or.inr (Or.inr ⟨(h_a_bor.step .borrowMut).append vh, v₀, hlook'_rel, hv₀, hupd'_rel⟩)⟩
      · have hne_ab_al := Hole.ne_of_lookup_ne ha_bor ha_loan nofun
        have hdisj_ab_al : h_a_bor.Disjoint h_a_loan :=
          ⟨Hole.not_isPrefixOf_of_lookup_isAtomic_ne ha_bor (Val.isAtomic_borrowRes ℓ) ha_loan hne_ab_al,
           Hole.not_isPrefixOf_of_loanShr_canEndMutBor ha_loan hvalid ha_bor rfl hne_ab_al.symm⟩
        have ha_loan_c₁ : Ω₁_a.lookup h_a_loan = some (.loanShr ℓ v) := by
          rw [State.lookup_of_update_disjoint hdisj_ab_al hclear₁_a, ha_loan]
        have ha_loan_u₁ : Ω₃_a.lookup h_a_loan = some (.loanShr ℓ v) := by
          rw [State.lookup_of_update_disjoint hdisj_ab_al hupd₁_a, ha_loan]
        obtain ⟨_, ha_bor_l, hcomm_c₁⟩ := StateRel.sharedReservedToPtr_of_not_isPrefixOf hlook_rel hv₀ hupd_rel ha_bor hnot_pref_ab
        obtain ⟨_, ha_loan_l, _⟩ := StateRel.sharedReservedToPtr_of_not_isPrefixOf hlook_rel hv₀ hupd_rel ha_loan hp_al
        obtain ⟨Ω₁_l, hclear₁_l, hlook_c₁, hupd_c₁, _⟩ := hcomm_c₁ hclear₁_a
        obtain ⟨_, _, hcomm_c₂⟩ := StateRel.sharedReservedToPtr_of_not_isPrefixOf hlook_c₁ hv₀ hupd_c₁ ha_loan_c₁ hp_al
        obtain ⟨Ω₂_l, hclear₂_l, _, hupd_c₂, _⟩ := hcomm_c₂ hclear₂_a
        have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
          StateRel.sharedReservedToPtr_freshLoan hupd_c₂ hℓ_ne hnoLoan_a
        obtain ⟨Ω₃_l, hupd₁_l, hlook_u₁, hupd_u₁, _⟩ := hcomm_c₁ hupd₁_a
        obtain ⟨_, _, hcomm_u₂⟩ := StateRel.sharedReservedToPtr_of_not_isPrefixOf hlook_u₁ hv₀ hupd_u₁ ha_loan_u₁ hp_al
        obtain ⟨Ω_l', hupd₂_l, hlook'_rel, hupd'_rel, _⟩ := hcomm_u₂ hupd₂_a
        exact ⟨Ω_l', .activateReserved hm ha_loan_l ha_bor_l hvalid hnotInShr hclear₁_l hclear₂_l hnoLoan_l hupd₁_l hupd₂_l hsize,
          Or.inr (Or.inr ⟨h_bor, v₀, hlook'_rel, hv₀, hupd'_rel⟩)⟩
  | @seq Ω₀ Ω_mid Ω_end h₁ h₂ ih₁ ih₂ =>
    obtain ⟨Ω₁_l, hr₁, hrel₁⟩ := ih₁ hlook_rel hv₀ hupd_rel
    rcases hrel₁ with rfl |
      ⟨h_loan', h_bor', τ₀, v₀', Ω₁', Ω₂', Ω₃', hloan', hbor', hsize', hnotInShr', hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂'⟩ |
      ⟨h_bor', v₀', hlook', hv₀', hupd'⟩
    · exact ⟨Ω_end, .seq hr₁ h₂, Or.inl rfl⟩
    · obtain ⟨Ω₂_l, hr₂, hrel₂⟩ := StateRel.mutBorrowToPtr_reorg
        hloan' hbor' hsize' hnotInShr' hclear₁' hclear₂' hnoCtx' hnoVal' hupd₁' hupd₂' h₂
      rcases hrel₂ with rfl | ⟨h_loan'', h_bor'', v₀'', Ω₁'', Ω₂'', Ω₃'', hloan'', hbor'', hsize'', hnotInShr'', hclear₁'', hclear₂'', hnoCtx'', hnoVal'', hupd₁'', hupd₂''⟩
      · exact ⟨Ω₂_l, .seq hr₁ hr₂, Or.inl rfl⟩
      · exact ⟨Ω₂_l, .seq hr₁ hr₂, Or.inr (Or.inl ⟨h_loan'', h_bor'', τ₀, v₀'', Ω₁'', Ω₂'', Ω₃'', hloan'', hbor'', hsize'', hnotInShr'', hclear₁'', hclear₂'', hnoCtx'', hnoVal'', hupd₁'', hupd₂''⟩)⟩
    · obtain ⟨Ω₂_l, hr₂, hrel₂⟩ := ih₂ hlook' hv₀' hupd'
      exact ⟨Ω₂_l, .seq hr₁ hr₂, hrel₂⟩
  | none Ω₀ =>
    exact ⟨Ω_l, .none Ω_l, Or.inr (Or.inr ⟨h_bor, v₀, hlook_rel, hv₀, hupd_rel⟩)⟩

/-! ## `Reorg.preserves_rel`: `HLPL+` Reorganization Preserves `StateRel` -/

theorem Reorg.preserves_rel {Ω_l Ω_r Ω_r' : State}
    (hrel : StateRel Ω_l Ω_r)
    (hreorg : Reorg .hlplPlus Ω_r Ω_r') :
    ∃ Ω_l', Reorg .hlplPlus Ω_l Ω_l' ∧ StateRel Ω_l' Ω_r' := by
  induction hrel generalizing Ω_r' with
  | refl Ω =>
    exact ⟨Ω_r', hreorg, .refl Ω_r'⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨Ω_mid', hr_mid, hrel_mid⟩ := ih₂ hreorg
    obtain ⟨Ω_l', hr_l, hrel_l⟩ := ih₁ hr_mid
    exact ⟨Ω_l', hr_l, .trans hrel_l hrel_mid⟩
  | sharedReservedToPtr hlook hv hupd =>
    obtain ⟨Ω_l', hr_l, hrel_l⟩ := StateRel.sharedReservedToPtr_reorg hlook hv hupd hreorg
    rcases hrel_l with rfl |
      ⟨h_loan', h_bor', τ₀, v₀', Ω₁', Ω₂', Ω₃', hloan', hbor', hsize', hnotInShr', hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂'⟩ |
      ⟨h_bor', v₀', hlook', hv', hupd'⟩
    · exact ⟨Ω_l', hr_l, .refl Ω_l'⟩
    · exact ⟨Ω_l', hr_l, .mutBorrowToPtr hloan' hbor' hnotInShr' hclear₁' hclear₂' hnoCtx' hnoVal' hupd₁' hupd₂' hsize'⟩
    · exact ⟨Ω_l', hr_l, .sharedReservedToPtr hlook' hv' hupd'⟩
  | mutBorrowToPtr hloan hbor hnotInShr hclear₁ hclear₂ hnoCtx hnoVal hupd₁ hupd₂ hsize =>
    obtain ⟨Ω_l', hr_l, hrel_l⟩ := StateRel.mutBorrowToPtr_reorg
      hloan hbor hsize hnotInShr hclear₁ hclear₂ hnoCtx hnoVal hupd₁ hupd₂ hreorg
    rcases hrel_l with rfl |
      ⟨h_loan', h_bor', v₀', Ω₁', Ω₂', Ω₃', hloan', hbor', hsize', hnotInShr', hclear₁', hclear₂', hnoCtx', hnoVal', hupd₁', hupd₂'⟩
    · exact ⟨Ω_l', hr_l, .refl Ω_l'⟩
    · exact ⟨Ω_l', hr_l, .mutBorrowToPtr hloan' hbor' hnotInShr' hclear₁' hclear₂' hnoCtx' hnoVal' hupd₁' hupd₂' hsize'⟩
  | sharedLoanToLoc hloan hupd hnoBor =>
    obtain ⟨Ω_l', hr_l, hrel_l⟩ := StateRel.sharedLoanToLoc_reorg hloan hupd hnoBor hreorg
    rcases hrel_l with rfl | ⟨h_sloan', v₀', hloan', hupd', hnoBor'⟩
    · exact ⟨Ω_l', hr_l, .refl Ω_l'⟩
    · exact ⟨Ω_l', hr_l, .sharedLoanToLoc hloan' hupd' hnoBor'⟩
  | mergeLocs hlook hupd hclear hnoLoan hnoLoan' =>
    obtain ⟨Ω_l', hr_l, hrel_l⟩ := StateRel.mergeLocs_reorg hlook hupd hclear hnoLoan hnoLoan' hreorg
    rcases hrel_l with rfl | ⟨hfresh, rfl⟩ | ⟨h_merge', v₀', Ω₁', Ω_clear', hlook', hupd', hclear', hno, hno', rfl⟩
    · exact ⟨Ω_l', hr_l, .refl Ω_l'⟩
    · exact ⟨Ω_r'.substLoan _ _, hr_l, .subst hfresh⟩
    · exact ⟨Ω₁'.substLoan _ _, hr_l, .mergeLocs hlook' hupd' hclear' hno hno'⟩
  | removeAnon hlook hv hnoLoc =>
    obtain ⟨v_u', hu', hv', hnoLoc', hr_erase⟩ := Reorg.preserves_removeAnon hlook hv hnoLoc hreorg
    exact ⟨Ω_r'.erase _, hr_erase, .removeAnon hu' hv' hnoLoc'⟩
  | subst hfresh =>
    exact ⟨Ω_r'.substLoan _ _, Reorg.substLoan_of_freshLoan hfresh hreorg,
      .subst (Reorg.preserves_freshLoan hfresh hreorg)⟩

/-! ## `ValMutBorToPtr`, General Lookup Lemmas, and `ResolvePlace` / `ReadPlace` Preservation -/

/-- `ValMutBorToPtr ℓ₀ v₀ v_l v_r` states that `v_l` is obtained from `v_r` by replacing
    zero or more occurrences of `borrow^m ℓ₀ v₀` with `ptr ℓ₀` and `loan^m ℓ₀` with `loc ℓ₀ v₀`. -/
inductive ValMutBorToPtr (ℓ₀ : Loan) (v₀ : Val) : Val → Val → Prop where
  | refl (v : Val) : ValMutBorToPtr ℓ₀ v₀ v v
  | borrowMutToPtr : ValMutBorToPtr ℓ₀ v₀ (.ptr ℓ₀) (.borrowMut ℓ₀ v₀)
  | loanMutToLoc {τ : Ty} (hsize : v₀.sizeof = τ.sizeof := by rfl) :
      ValMutBorToPtr ℓ₀ v₀ (.loc ℓ₀ v₀) (.loanMut ℓ₀ τ)
  | left {v_l v_r : Val} {τ₁ : Ty} :
      ValMutBorToPtr ℓ₀ v₀ v_l v_r → ValMutBorToPtr ℓ₀ v₀ (.left v_l τ₁) (.left v_r τ₁)
  | right {v_l v_r : Val} {τ₀ : Ty} :
      ValMutBorToPtr ℓ₀ v₀ v_l v_r → ValMutBorToPtr ℓ₀ v₀ (.right v_l τ₀) (.right v_r τ₀)
  | pair {v₀_l v₀_r v₁_l v₁_r : Val} :
      ValMutBorToPtr ℓ₀ v₀ v₀_l v₀_r → ValMutBorToPtr ℓ₀ v₀ v₁_l v₁_r →
      ValMutBorToPtr ℓ₀ v₀ (.pair v₀_l v₁_l) (.pair v₀_r v₁_r)
  | borrowMut (ℓ : Loan) {v_l v_r : Val} :
      ValMutBorToPtr ℓ₀ v₀ v_l v_r → ValMutBorToPtr ℓ₀ v₀ (.borrowMut ℓ v_l) (.borrowMut ℓ v_r)
  | loanShr (ℓ : Loan) {v_l v_r : Val} :
      ValMutBorToPtr ℓ₀ v₀ v_l v_r → ValMutBorToPtr ℓ₀ v₀ (.loanShr ℓ v_l) (.loanShr ℓ v_r)
  | loc (ℓ : Loan) {v_l v_r : Val} :
      ValMutBorToPtr ℓ₀ v₀ v_l v_r → ValMutBorToPtr ℓ₀ v₀ (.loc ℓ v_l) (.loc ℓ v_r)

namespace ValMutBorToPtr

theorem sizeof_eq {ℓ₀ : Loan} {v₀ v_l v_r : Val}
    (h : ValMutBorToPtr ℓ₀ v₀ v_l v_r) : v_l.sizeof = v_r.sizeof := by
  induction h with
  | refl _ | borrowMutToPtr | borrowMut _ _ => rfl
  | loanMutToLoc hsize => exact hsize
  | left _ ih | right _ ih => simp [Val.sizeof, ih]
  | pair _ _ ih₀ ih₁ => simp [Val.sizeof, ih₀, ih₁]
  | loanShr _ _ ih | loc _ _ ih => simpa [Val.sizeof] using ih

theorem trans {ℓ₀ : Loan} {v₀ : Val} {u₀ u₁ u₂ : Val}
    (h₁ : ValMutBorToPtr ℓ₀ v₀ u₀ u₁)
    (h₂ : ValMutBorToPtr ℓ₀ v₀ u₁ u₂)
    (hnoLoanVal : v₀.containsLoan ℓ₀ = Bool.false) :
    ValMutBorToPtr ℓ₀ v₀ u₀ u₂ := by
  induction h₂ generalizing u₀ with
  | refl _ => exact h₁
  | borrowMutToPtr =>
    cases h₁
    exact .borrowMutToPtr
  | loanMutToLoc hsize =>
    have hrefl : ∀ {w_l w_r : Val}, w_r.containsLoan ℓ₀ = Bool.false →
        ValMutBorToPtr ℓ₀ v₀ w_l w_r → w_l = w_r := by
      intro w_l w_r hno hrel
      induction hrel with
      | refl _ => rfl
      | borrowMutToPtr | loanMutToLoc _ => simp [Val.containsLoan] at hno
      | left _ ih | right _ ih =>
        simp only [Val.containsLoan] at hno; rw [ih hno]
      | borrowMut _ _ ih | loanShr _ _ ih | loc _ _ ih =>
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno; rw [ih hno.2]
      | pair _ _ ih₀ ih₁ =>
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno; rw [ih₀ hno.1, ih₁ hno.2]
    cases h₁ with
    | refl _ => exact .loanMutToLoc hsize
    | loc _ hsub =>
      rw [hrefl hnoLoanVal hsub]
      exact .loanMutToLoc hsize
  | left _ ih =>
    cases h₁ with
    | refl _ => exact .left ‹_›
    | left hsub => exact .left (ih hsub)
  | right _ ih =>
    cases h₁ with
    | refl _ => exact .right ‹_›
    | right hsub => exact .right (ih hsub)
  | pair _ _ ih₀ ih₁ =>
    cases h₁ with
    | refl _ => exact .pair ‹_› ‹_›
    | pair hsub₀ hsub₁ => exact .pair (ih₀ hsub₀) (ih₁ hsub₁)
  | borrowMut ℓ hsub_r ih =>
    cases h₁ with
    | refl _ => exact .borrowMut ℓ hsub_r
    | borrowMutToPtr =>
      have hrefl : ∀ {w_l w_r : Val}, w_l.containsLoan ℓ₀ = Bool.false →
          ValMutBorToPtr ℓ₀ v₀ w_l w_r → w_l = w_r := by
        intro w_l w_r hno hrel
        induction hrel with
        | refl _ => rfl
        | borrowMutToPtr | loanMutToLoc _ => simp [Val.containsLoan] at hno
        | left _ ih | right _ ih =>
          simp only [Val.containsLoan] at hno; rw [ih hno]
        | borrowMut _ _ ih | loanShr _ _ ih | loc _ _ ih =>
          simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno; rw [ih hno.2]
        | pair _ _ ih₀ ih₁ =>
          simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno; rw [ih₀ hno.1, ih₁ hno.2]
      rw [← hrefl hnoLoanVal hsub_r]
      exact .borrowMutToPtr
    | borrowMut _ hsub => exact .borrowMut ℓ (ih hsub)
  | loanShr ℓ _ ih =>
    cases h₁ with
    | refl _ => exact .loanShr ℓ ‹_›
    | loanShr _ hsub => exact .loanShr ℓ (ih hsub)
  | loc ℓ _ ih =>
    cases h₁ with
    | refl _ => exact .loc ℓ ‹_›
    | loc _ hsub => exact .loc ℓ (ih hsub)

theorem of_update_rel {ℓ₀ : Loan} {v₀ v_r v_l w_l w_r : Val} {vh : ValHole}
    (hlook : v_r.lookup vh = some w_r)
    (hupd : v_r.update vh w_l = some v_l)
    (hleaf : ValMutBorToPtr ℓ₀ v₀ w_l w_r) :
    ValMutBorToPtr ℓ₀ v₀ v_l v_r := by
  induction vh generalizing w_r w_l v_l with
  | here =>
    simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    exact hleaf
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair hleaf (.refl u₁))
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair (.refl u₀) hleaf)
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.left hleaf)
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.right hleaf)
    · split at hlook <;> try contradiction
      rename_i ℓ u₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.borrowMut ℓ hleaf)
    · split at hlook <;> try contradiction
      rename_i ℓ u₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.loanShr ℓ hleaf)
    · split at hlook <;> try contradiction
      rename_i ℓ u₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.loc ℓ hleaf)

theorem copy {ℓ₀ : Loan} {v₀ v_l v_r v'_r : Val}
    (hrel : ValMutBorToPtr ℓ₀ v₀ v_l v_r) (hcopy : CopyVal v_r v'_r) :
    CopyVal v_l v'_r := by
  induction hcopy generalizing v_l with
  | scalar l => cases hrel; exact .scalar l
  | sharedBorrow ℓ => cases hrel; exact .sharedBorrow ℓ
  | ptr ℓ => cases hrel; exact .ptr ℓ
  | sharedLoan hsub_copy ih =>
    cases hrel with
    | refl _ => exact .sharedLoan hsub_copy
    | loanShr _ hsub => exact .sharedLoan (ih hsub)
  | loc hsub_copy ih =>
    cases hrel with
    | refl _ => exact .loc hsub_copy
    | loc _ hsub => exact .loc (ih hsub)
  | sumLeft hsub_copy ih =>
    cases hrel with
    | refl _ => exact .sumLeft hsub_copy
    | left hsub => exact .sumLeft (ih hsub)
  | sumRight hsub_copy ih =>
    cases hrel with
    | refl _ => exact .sumRight hsub_copy
    | right hsub => exact .sumRight (ih hsub)
  | pair hcopy₀ hcopy₁ ih₀ ih₁ =>
    cases hrel with
    | refl _ => exact .pair hcopy₀ hcopy₁
    | pair hsub₀ hsub₁ => exact .pair (ih₀ hsub₀) (ih₁ hsub₁)

theorem matchBranch {ℓ₀ : Loan} {v₀ v_l v_r : Val} {s₀ s₁ s : Stmt}
    (hrel : ValMutBorToPtr ℓ₀ v₀ v_l v_r) (hbranch : MatchBranch v_r s₀ s₁ s) :
    MatchBranch v_l s₀ s₁ s := by
  induction hrel with
  | refl _ => exact hbranch
  | borrowMutToPtr | loanMutToLoc _ | pair _ _ | borrowMut _ _ =>
    rcases hbranch with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> simp [Val.stripLoansAndLocs] at h
  | left _ =>
    rcases hbranch with ⟨_, τ₁, h, rfl⟩ | ⟨_, _, h, _⟩
    · simp [Val.stripLoansAndLocs] at h
      rcases h with ⟨rfl, rfl⟩
      exact Or.inl ⟨_, _, rfl, rfl⟩
    · simp [Val.stripLoansAndLocs] at h
  | right _ =>
    rcases hbranch with ⟨_, _, h, _⟩ | ⟨_, τ₀, h, rfl⟩
    · simp [Val.stripLoansAndLocs] at h
    · simp [Val.stripLoansAndLocs] at h
      rcases h with ⟨rfl, rfl⟩
      exact Or.inr ⟨_, _, rfl, rfl⟩
  | loanShr _ _ ih | loc _ _ ih =>
    simp only [MatchBranch, Val.stripLoansAndLocs] at hbranch ⊢
    exact ih hbranch

end ValMutBorToPtr

theorem Hole.not_step_isPrefixOf_self (h : Hole) (δ : ValStep) :
    ¬ (h.step δ).IsPrefixOf h :=
  Hole.not_step_isPrefixOf_of_isPrefixOf δ (Hole.isPrefixOf_refl h)

@[simp]
theorem Hole.replaceStepAt_self (h : Hole) (δ_old δ_new : ValStep) :
    h.replaceStepAt h δ_old δ_new = h :=
  Hole.replaceStepAt_eq_self_of_not_step_isPrefixOf (Hole.not_step_isPrefixOf_self h δ_old)

@[simp]
theorem Hole.unwrapStepAt_self (h : Hole) (δ_old : ValStep) :
    h.unwrapStepAt h δ_old = h :=
  Hole.unwrapStepAt_eq_self_of_not_step_isPrefixOf (Hole.not_step_isPrefixOf_self h δ_old)

@[simp]
theorem Hole.moveMutBorAt_self (h_bor h_loan : Hole) :
    h_bor.moveMutBorAt h_bor h_loan = h_bor :=
  Hole.moveMutBorAt_eq_self_of_not_step_isPrefixOf (Hole.not_step_isPrefixOf_self h_bor .borrowMut)

@[simp]
theorem Hole.unwrapStepAt_step_self (h : Hole) (δ_old : ValStep) :
    (h.step δ_old).unwrapStepAt h δ_old = h := by
  simpa using Hole.unwrapStepAt_step_append h δ_old .here

@[simp]
theorem Hole.replaceStepAt_step_self (h : Hole) (δ_old δ_new : ValStep) :
    (h.step δ_old).replaceStepAt h δ_old δ_new = h.step δ_new := by
  simpa using Hole.replaceStepAt_step_append h δ_old δ_new .here

@[simp]
theorem Hole.moveMutBorAt_step_self (h_bor h_loan : Hole) :
    (h_bor.step .borrowMut).moveMutBorAt h_bor h_loan = h_loan.step .loc := by
  simpa using Hole.moveMutBorAt_step_append h_bor h_loan .here

/-- General lookup lemma for `StateRel.sharedReservedToPtr` at any hole `h`. -/
theorem StateRel.sharedReservedToPtr_lookup
    {Ω_l Ω_r : State} {h_bor h : Hole} {ℓ₀ : Loan} {v_bor u_r : Val}
    (hbor_rel : Ω_r.lookup h_bor = some v_bor)
    (hv_bor : v_bor = .borrowShr ℓ₀ ∨ v_bor = .borrowRes ℓ₀)
    (hupd_rel : Ω_r.update h_bor (.ptr ℓ₀) = some Ω_l)
    (hlook : Ω_r.lookup h = some u_r) :
    ∃ u_l, Ω_l.lookup h = some u_l ∧ ValBorToPtr ℓ₀ u_l u_r := by
  by_cases hp : h.IsPrefixOf h_bor
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hvh : u_r.lookup vh = some v_bor := by
      rw [← State.lookup_append hlook vh]; exact hbor_rel
    obtain ⟨u_l, hu_upd, hupd_h⟩ := State.update_append_inv hlook vh hupd_rel
    exact ⟨u_l, State.lookup_of_update hupd_h, ValBorToPtr.of_update hvh hv_bor hu_upd⟩
  · obtain ⟨_, hlook_l, _⟩ := StateRel.sharedReservedToPtr_of_not_isPrefixOf hbor_rel hv_bor hupd_rel hlook hp
    exact ⟨u_r, hlook_l, .refl u_r⟩

theorem State.lookup_loanShr_of_update_append_ne
    {Ω Ω' : State} {h : Hole} {vh : ValHole} {ℓ : Loan} {v w : Val}
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hupd : Ω.update (h.append vh) w = some Ω')
    (hne : vh ≠ .here) :
    ∃ v', Ω'.lookup h = some (.loanShr ℓ v') := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · exact False.elim (hne rfl)
  · rw [Hole.append_prepend] at hupd
    obtain ⟨u₀, hstep⟩ := State.lookup_step_isSome_of_update_append hupd
    have hδ : δ = .loanShr := by
      cases δ <;> try rfl
      all_goals simp [State.lookup, hlook] at hstep
    subst hδ
    have hlook_step : Ω.lookup (h.step .loanShr) = some v := by simp [State.lookup, hlook]
    obtain ⟨v', _, hupd_step⟩ := State.update_append_inv hlook_step vh' hupd
    have hupd_h : Ω.update h (.loanShr ℓ v') = some Ω' := by
      simpa [State.update, hlook] using hupd_step
    exact ⟨v', State.lookup_of_update hupd_h⟩

theorem State.lookup_borrowMut_of_update_append_ne
    {Ω Ω' : State} {h : Hole} {vh : ValHole} {ℓ : Loan} {v w : Val}
    (hlook : Ω.lookup h = some (.borrowMut ℓ v))
    (hupd : Ω.update (h.append vh) w = some Ω')
    (hne : vh ≠ .here) :
    ∃ v', Ω'.lookup h = some (.borrowMut ℓ v') := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · exact False.elim (hne rfl)
  · rw [Hole.append_prepend] at hupd
    obtain ⟨u₀, hstep⟩ := State.lookup_step_isSome_of_update_append hupd
    have hδ : δ = .borrowMut := by
      cases δ <;> try rfl
      all_goals simp [State.lookup, hlook] at hstep
    subst hδ
    have hlook_step : Ω.lookup (h.step .borrowMut) = some v := by simp [State.lookup, hlook]
    obtain ⟨v', _, hupd_step⟩ := State.update_append_inv hlook_step vh' hupd
    have hupd_h : Ω.update h (.borrowMut ℓ v') = some Ω' := by
      simpa [State.update, hlook] using hupd_step
    exact ⟨v', State.lookup_of_update hupd_h⟩

/-- General lookup lemma for `StateRel.sharedLoanToLoc` at any hole `h`. -/
theorem StateRel.sharedLoanToLoc_lookup
    {Ω_l Ω_r : State} {h_sloan h : Hole} {ℓ₀ : Loan} {v₀ u_r : Val}
    (hloan_rel : Ω_r.lookup h_sloan = some (.loanShr ℓ₀ v₀))
    (hupd_rel : Ω_r.update h_sloan (.loc ℓ₀ v₀) = some Ω_l)
    (hnoBor_rel : ¬ Ω_l.containsBorrowShrRes ℓ₀)
    (hlook : Ω_r.lookup h = some u_r) :
    ∃ u_l, Ω_l.lookup (h.replaceStepAt h_sloan .loanShr .loc) = some u_l ∧
      ValLoanToLoc ℓ₀ v₀ u_l u_r ∧
      (h ≠ h_sloan → ∀ ℓ v, u_r = .loanShr ℓ v → ∃ v_l, u_l = .loanShr ℓ v_l) := by
  by_cases hp : h.IsPrefixOf h_sloan
  · have hrep : h.replaceStepAt h_sloan .loanShr .loc = h :=
      Hole.replaceStepAt_eq_self_of_not_step_isPrefixOf
        (Hole.not_step_isPrefixOf_of_isPrefixOf .loanShr hp)
    rw [hrep]
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hvh : u_r.lookup vh = some (.loanShr ℓ₀ v₀) := by
      rw [← State.lookup_append hlook vh]; exact hloan_rel
    obtain ⟨u_l, hu_upd, hupd_h⟩ := State.update_append_inv hlook vh hupd_rel
    have hlook_l := State.lookup_of_update hupd_h
    refine ⟨u_l, hlook_l, ValLoanToLoc.of_update hvh hu_upd, ?_⟩
    intro hne ℓ v hu_r
    subst hu_r
    obtain ⟨v_l, hlook_l'⟩ := State.lookup_loanShr_of_update_append_ne hlook hupd_rel
      (by rintro rfl; exact hne rfl)
    rw [hlook_l] at hlook_l'
    exact ⟨v_l, Option.some.inj hlook_l'⟩
  · obtain ⟨hlook_l, _⟩ := StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan_rel hupd_rel hnoBor_rel hlook hp
    refine ⟨u_r, hlook_l, .refl u_r, ?_⟩
    intro _ ℓ v hu_r
    subst hu_r
    exact ⟨v, rfl⟩

/-- General lookup lemma for `StateRel.mergeLocs` at any hole `h`. -/
theorem StateRel.mergeLocs_lookup
    {Ω_r Ω₁ Ω_clear : State} {h_merge h : Hole} {ℓ₀ ℓ₀' : Loan} {v₀ u_r : Val}
    (hlook_rel : Ω_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)))
    (hupd_rel : Ω_r.update h_merge (.loc ℓ₀ v₀) = some Ω₁)
    (hclear_rel : Ω_r.update h_merge v₀ = some Ω_clear)
    (hnoLoan : ¬ Ω_clear.containsNonPtrLoan ℓ₀)
    (hnoLoan' : ¬ Ω_clear.containsNonPtrLoan ℓ₀')
    (hlook : Ω_r.lookup h = some u_r) :
    ∃ u_l, (Ω₁.substLoan ℓ₀ ℓ₀').lookup (h.unwrapStepAt h_merge .loc) = some u_l ∧
      ValMergeLocs ℓ₀ ℓ₀' v₀ u_l u_r := by
  by_cases hp : h.IsPrefixOf (h_merge.step .loc)
  · rcases hp with rfl | hp_merge
    · have hlook_inner : Ω_r.lookup (h_merge.step .loc) = some (.loc ℓ₀' v₀) := by
        simp [State.lookup, hlook_rel]
      rw [hlook_inner] at hlook
      injection hlook with hu_r
      subst hu_r
      rw [Hole.unwrapStepAt_step_self]
      have hlook₁ : Ω₁.lookup h_merge = some (.loc ℓ₀ v₀) := State.lookup_of_update hupd_rel
      have hlook_l : (Ω₁.substLoan ℓ₀ ℓ₀').lookup h_merge =
          some ((Val.loc ℓ₀' v₀).substLoan ℓ₀ ℓ₀') := by
        rw [State.lookup_substLoan, hlook₁]
        simp [Val.substLoan]
      exact ⟨(Val.loc ℓ₀' v₀).substLoan ℓ₀ ℓ₀', hlook_l, .subst (.loc ℓ₀' v₀)⟩
    · have hunw : h.unwrapStepAt h_merge .loc = h :=
        Hole.unwrapStepAt_eq_self_of_not_step_isPrefixOf
          (Hole.not_step_isPrefixOf_of_isPrefixOf .loc hp_merge)
      rw [hunw]
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_merge
      have hvh : u_r.lookup vh = some (.loc ℓ₀ (.loc ℓ₀' v₀)) := by
        rw [← State.lookup_append hlook vh]; exact hlook_rel
      obtain ⟨u₁, hu_upd, hupd_h⟩ := State.update_append_inv hlook vh hupd_rel
      have hlook₁ := State.lookup_of_update hupd_h
      have hlook_l : (Ω₁.substLoan ℓ₀ ℓ₀').lookup h = some (u₁.substLoan ℓ₀ ℓ₀') := by
        rw [State.lookup_substLoan, hlook₁]; rfl
      exact ⟨u₁.substLoan ℓ₀ ℓ₀', hlook_l, ValMergeLocs.of_update hvh hu_upd⟩
  · obtain ⟨_, hlook_l, _⟩ :=
      StateRel.mergeLocs_of_not_isPrefixOf hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook hp
    exact ⟨u_r.substLoan ℓ₀ ℓ₀', hlook_l, .subst u_r⟩

/-- General lookup lemma for `StateRel.mutBorrowToPtr` at any hole `h`. -/
theorem StateRel.mutBorrowToPtr_lookup
    {Ω_l Ω_r Ω₁ Ω₂ Ω₃ : State} {h_loan h_bor h : Hole} {ℓ₀ : Loan} {τ₀ : Ty} {v₀ u_r : Val}
    (hloan_rel : Ω_r.lookup h_loan = some (.loanMut ℓ₀ τ₀))
    (hbor_rel : Ω_r.lookup h_bor = some (.borrowMut ℓ₀ v₀))
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω_r.update h_bor .bot = some Ω₁)
    (hclear₂ : Ω₁.update h_loan .bot = some Ω₂)
    (hnoLoanCtx : Ω₂.FreshLoan ℓ₀)
    (hnoLoanVal : v₀.containsLoan ℓ₀ = Bool.false)
    (hupd₁ : Ω_r.update h_bor (.ptr ℓ₀) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loc ℓ₀ v₀) = some Ω_l)
    (hsize : v₀.sizeof = τ₀.sizeof)
    (hlook : Ω_r.lookup h = some u_r) :
    ∃ u_l, Ω_l.lookup (h.moveMutBorAt h_bor h_loan) = some u_l ∧
      ValMutBorToPtr ℓ₀ v₀ u_l u_r ∧
      (h ≠ h_bor → ∀ ℓ v, u_r = .borrowMut ℓ v → ∃ v_l, u_l = .borrowMut ℓ v_l) := by
  have hdisj_lb := Hole.disjoint_of_mutBorrowToPtr hloan_rel hbor_rel hnoLoanVal
  by_cases hp_bor : h.IsPrefixOf h_bor
  · have hmove : h.moveMutBorAt h_bor h_loan = h :=
      Hole.moveMutBorAt_eq_self_of_not_step_isPrefixOf
        (Hole.not_step_isPrefixOf_of_isPrefixOf .borrowMut hp_bor)
    rw [hmove]
    obtain ⟨vh_bor, h_bor_eq⟩ := Hole.isPrefixOf_iff_append.mp hp_bor
    have hvh_bor : u_r.lookup vh_bor = some (.borrowMut ℓ₀ v₀) := by
      rw [← State.lookup_append hlook vh_bor, ← h_bor_eq]; exact hbor_rel
    obtain ⟨u₃, hu₃_upd, hupd₃_h⟩ := State.update_append_inv hlook vh_bor (h_bor_eq ▸ hupd₁)
    have hlook₃ : Ω₃.lookup h = some u₃ := State.lookup_of_update hupd₃_h
    have hrel₃ : ValMutBorToPtr ℓ₀ v₀ u₃ u_r :=
      ValMutBorToPtr.of_update_rel hvh_bor hu₃_upd .borrowMutToPtr
    have hloan₃ : Ω₃.lookup h_loan = some (.loanMut ℓ₀ τ₀) := by
      rw [State.lookup_of_update_disjoint hdisj_lb.symm hupd₁, hloan_rel]
    by_cases hp_loan : h.IsPrefixOf h_loan
    · obtain ⟨vh_loan, h_loan_eq⟩ := Hole.isPrefixOf_iff_append.mp hp_loan
      have hvh_loan : u₃.lookup vh_loan = some (.loanMut ℓ₀ τ₀) := by
        rw [← State.lookup_append hlook₃ vh_loan, ← h_loan_eq]; exact hloan₃
      obtain ⟨u_l, hu_l_upd, hupd_l_h⟩ := State.update_append_inv hlook₃ vh_loan (h_loan_eq ▸ hupd₂)
      have hlook_l : Ω_l.lookup h = some u_l := State.lookup_of_update hupd_l_h
      have hrel_l : ValMutBorToPtr ℓ₀ v₀ u_l u₃ :=
        ValMutBorToPtr.of_update_rel hvh_loan hu_l_upd (.loanMutToLoc hsize)
      refine ⟨u_l, hlook_l, hrel_l.trans hrel₃ hnoLoanVal, ?_⟩
      intro hne ℓ v hu_r
      subst hu_r
      obtain ⟨v₃, hlook₃'⟩ := State.lookup_borrowMut_of_update_append_ne hlook (h_bor_eq ▸ hupd₁)
        (by rintro rfl; exact hne h_bor_eq.symm)
      obtain ⟨v_l, hlook_l'⟩ := State.lookup_borrowMut_of_update_append_ne hlook₃' (h_loan_eq ▸ hupd₂)
        (by rintro rfl; rw [h_loan_eq, Hole.append_here, hlook₃'] at hloan₃; cases hloan₃)
      rw [hlook_l] at hlook_l'
      exact ⟨v_l, Option.some.inj hlook_l'⟩
    · have hdisj_loan : h_loan.Disjoint h := by
        rcases Hole.trichotomy_of_lookup_isAtomic hloan₃ (Val.isAtomic_loanMut ℓ₀) hlook₃ with ⟨vh, h_eq⟩ | hdisj
        · exact False.elim (hp_loan (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩))
        · exact hdisj
      have hlook_l : Ω_l.lookup h = some u₃ := by
        rw [State.lookup_of_update_disjoint hdisj_loan hupd₂, hlook₃]
      refine ⟨u₃, hlook_l, hrel₃, ?_⟩
      intro hne ℓ v hu_r
      subst hu_r
      obtain ⟨v₃, hlook₃'⟩ := State.lookup_borrowMut_of_update_append_ne hlook (h_bor_eq ▸ hupd₁)
        (by rintro rfl; exact hne h_bor_eq.symm)
      rw [hlook₃] at hlook₃'
      exact ⟨v₃, Option.some.inj hlook₃'⟩
  · by_cases hp_loan : h.IsPrefixOf h_loan
    · have hstep_pref : h_bor.IsPrefixOf (h_bor.step .borrowMut) :=
        Or.inr (Hole.isPrefixOf_refl h_bor)
      have hnot_step_bor : ¬ (h_bor.step .borrowMut).IsPrefixOf h := by
        intro hp_step
        exact hdisj_lb.2 (Hole.isPrefixOf_trans hstep_pref (Hole.isPrefixOf_trans hp_step hp_loan))
      have hmove : h.moveMutBorAt h_bor h_loan = h :=
        Hole.moveMutBorAt_eq_self_of_not_step_isPrefixOf hnot_step_bor
      rw [hmove]
      have hdisj_bor : h_bor.Disjoint h := ⟨fun hp => hdisj_lb.2 (Hole.isPrefixOf_trans hp hp_loan), hp_bor⟩
      have hlook₃ : Ω₃.lookup h = some u_r := by
        rw [State.lookup_of_update_disjoint hdisj_bor hupd₁, hlook]
      have hloan₃ : Ω₃.lookup h_loan = some (.loanMut ℓ₀ τ₀) := by
        rw [State.lookup_of_update_disjoint hdisj_lb.symm hupd₁, hloan_rel]
      obtain ⟨vh_loan, h_loan_eq⟩ := Hole.isPrefixOf_iff_append.mp hp_loan
      have hvh_loan : u_r.lookup vh_loan = some (.loanMut ℓ₀ τ₀) := by
        rw [← State.lookup_append hlook₃ vh_loan, ← h_loan_eq]; exact hloan₃
      obtain ⟨u_l, hu_l_upd, hupd_l_h⟩ := State.update_append_inv hlook₃ vh_loan (h_loan_eq ▸ hupd₂)
      have hlook_l : Ω_l.lookup h = some u_l := State.lookup_of_update hupd_l_h
      have hrel_l : ValMutBorToPtr ℓ₀ v₀ u_l u_r :=
        ValMutBorToPtr.of_update_rel hvh_loan hu_l_upd (.loanMutToLoc hsize)
      refine ⟨u_l, hlook_l, hrel_l, ?_⟩
      intro _ ℓ v hu_r
      subst hu_r
      obtain ⟨v_l, hlook_l'⟩ := State.lookup_borrowMut_of_update_append_ne hlook₃ (h_loan_eq ▸ hupd₂)
        (by rintro rfl; rw [h_loan_eq, Hole.append_here, hlook₃] at hloan₃; cases hloan₃)
      rw [hlook_l] at hlook_l'
      exact ⟨v_l, Option.some.inj hlook_l'⟩
    · obtain ⟨hlook_l, _⟩ := StateRel.mutBorrowToPtr_of_not_isPrefixOf
        hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hlook hp_bor hp_loan
      refine ⟨u_r, hlook_l, .refl u_r, ?_⟩
      intro _ ℓ v hu_r
      subst hu_r
      exact ⟨v, rfl⟩

/-! ## `ResolvePlace` and `ReadPlace` Preservation under `StateRel` -/

theorem State.base_ne_of_lookup_not_isHLPL
    {Ω : State} {id : Ident} {v_id w : Val} {h : Hole}
    (hid : Ω id = some v_id) (hhlpl : v_id.isHLPL = Bool.true)
    (hlook : Ω.lookup h = some w) (hnot : w.isHLPL = Bool.false) :
    h.base ≠ id := by
  intro heq
  obtain ⟨vh, h_eq⟩ := Hole.exists_id_append h
  rw [heq] at h_eq
  have hlook' : Ω.lookup ((Hole.id id).append vh) = some w := h_eq ▸ hlook
  have hid_look : Ω.lookup (.id id) = some v_id := hid
  rw [State.lookup_append hid_look vh] at hlook'
  have hw := Val.lookup_isHLPL hhlpl hlook'
  rw [hw] at hnot
  contradiction

theorem State.base_ne_of_lookup_containsLoc
    {Ω : State} {id : Ident} {v_id w : Val} {h : Hole}
    (hid : Ω id = some v_id) (hnoloc : v_id.containsLoc = Bool.false)
    (hlook : Ω.lookup h = some w) (hloc : w.containsLoc = Bool.true) :
    h.base ≠ id := by
  intro heq
  obtain ⟨vh, h_eq⟩ := Hole.exists_id_append h
  rw [heq] at h_eq
  have hlook' : Ω.lookup ((Hole.id id).append vh) = some w := h_eq ▸ hlook
  have hid_look : Ω.lookup (.id id) = some v_id := hid
  rw [State.lookup_append hid_look vh] at hlook'
  have hw := Val.lookup_containsLoc_false hnoloc hlook'
  rw [hw] at hloc
  contradiction

theorem ResolvePlace.removeAnon {Ω : State} {u : Unnamed} {v_u : Val} {k : Cap} {p : Place} {h : Hole}
    (hu : Ω (.unnamed u) = some v_u)
    (hhlpl : v_u.isHLPL = Bool.true)
    (hnoloc : v_u.containsLoc = Bool.false)
    (hres : ResolvePlace .hlplPlus Ω k p h) :
    h.base ≠ .unnamed u ∧ ResolvePlace .hlplPlus (Ω.erase (.unnamed u)) k p h := by
  refine @ResolvePlace.rec .hlplPlus Ω
    (fun k p h _ => h.base ≠ .unnamed u ∧ ResolvePlace .hlplPlus (Ω.erase (.unnamed u)) k p h)
    (fun k p h _ => h.base ≠ .unnamed u ∧ ResolvePlaceIn .hlplPlus (Ω.erase (.unnamed u)) k p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom
    have hne : (Hole.id (.var x)).base ≠ .unnamed u := by simp [Hole.base]
    have hdom' : (Ω.erase (.unnamed u)).inDom x := by
      simp only [State.inDom, State.erase_ne _ (by nofun : Ident.var x ≠ Ident.unnamed u)]
      exact hdom
    exact ⟨hne, .base hdom'⟩
  · intro k p h v₀ v₁ _ hlook ih
    obtain ⟨hne, ih_res⟩ := ih
    have hlook' : (Ω.erase (.unnamed u)).lookup h = some (.pair v₀ v₁) := by
      rw [State.lookup_erase_ne_base Ω hne, hlook]
    exact ⟨hne, .projPairFst ih_res hlook'⟩
  · intro k p h v₀ v₁ _ hlook hfst ih
    obtain ⟨hne, ih_res⟩ := ih
    have hlook' : (Ω.erase (.unnamed u)).lookup h = some (.pair v₀ v₁) := by
      rw [State.lookup_erase_ne_base Ω hne, hlook]
    exact ⟨hne, .projPairSnd ih_res hlook' hfst⟩
  · intro k p h v τ₁ _ hlook ih
    obtain ⟨hne, ih_res⟩ := ih
    have hlook' : (Ω.erase (.unnamed u)).lookup h = some (.left v τ₁) := by
      rw [State.lookup_erase_ne_base Ω hne, hlook]
    exact ⟨hne, .projSumLeft ih_res hlook'⟩
  · intro k p h v τ₀ _ hlook ih
    obtain ⟨hne, ih_res⟩ := ih
    have hlook' : (Ω.erase (.unnamed u)).lookup h = some (.right v τ₀) := by
      rw [State.lookup_erase_ne_base Ω hne, hlook]
    exact ⟨hne, .projSumRight ih_res hlook'⟩
  · intro k p h ℓ v hm hk _ hlook ih
    obtain ⟨hne, ih_res⟩ := ih
    have hlook' : (Ω.erase (.unnamed u)).lookup h = some (.borrowMut ℓ v) := by
      rw [State.lookup_erase_ne_base Ω hne, hlook]
    exact ⟨hne, .derefMutBorrow hm hk ih_res hlook'⟩
  · intro p h h_loan ℓ v hm _ hlook hloan ih
    obtain ⟨hne, ih_res⟩ := ih
    have hne_loan : h_loan.base ≠ .unnamed u :=
      State.base_ne_of_lookup_not_isHLPL hu hhlpl hloan rfl
    have hlook' : (Ω.erase (.unnamed u)).lookup h = some (.borrowShr ℓ) := by
      rw [State.lookup_erase_ne_base Ω hne, hlook]
    have hloan' : (Ω.erase (.unnamed u)).lookup h_loan = some (.loanShr ℓ v) := by
      rw [State.lookup_erase_ne_base Ω hne_loan, hloan]
    exact ⟨hne_loan, .derefSharedBorrow hm ih_res hlook' hloan'⟩
  · intro k p h h_loc ℓ v hm hk _ hlook hloc ih
    obtain ⟨hne, ih_res⟩ := ih
    have hne_loc : h_loc.base ≠ .unnamed u :=
      State.base_ne_of_lookup_containsLoc hu hnoloc hloc (by simp [Val.containsLoc])
    have hlook' : (Ω.erase (.unnamed u)).lookup h = some (.ptr ℓ) := by
      rw [State.lookup_erase_ne_base Ω hne, hlook]
    have hloc' : (Ω.erase (.unnamed u)).lookup h_loc = some (.loc ℓ v) := by
      rw [State.lookup_erase_ne_base Ω hne_loc, hloc]
    exact ⟨hne_loc, .derefPtrLocVal hm hk ih_res hlook' hloc'⟩
  · intro k p h h_loc ℓ v hm hk _ hlook hloc ih
    obtain ⟨hne, ih_res⟩ := ih
    have hne_loc : h_loc.base ≠ .unnamed u :=
      State.base_ne_of_lookup_containsLoc hu hnoloc hloc (by simp [Val.containsLoc])
    have hlook' : (Ω.erase (.unnamed u)).lookup h = some (.ptr ℓ) := by
      rw [State.lookup_erase_ne_base Ω hne, hlook]
    have hloc' : (Ω.erase (.unnamed u)).lookup h_loc = some (.loc ℓ v) := by
      rw [State.lookup_erase_ne_base Ω hne_loc, hloc]
    exact ⟨hne_loc, .derefPtrLoc hm hk ih_res hlook' hloc'⟩
  · intro p h h_loan ℓ v hm _ hlook hloan ih
    obtain ⟨hne, ih_res⟩ := ih
    have hne_loan : h_loan.base ≠ .unnamed u :=
      State.base_ne_of_lookup_not_isHLPL hu hhlpl hloan rfl
    have hlook' : (Ω.erase (.unnamed u)).lookup h = some (.ptr ℓ) := by
      rw [State.lookup_erase_ne_base Ω hne, hlook]
    have hloan' : (Ω.erase (.unnamed u)).lookup h_loan = some (.loanShr ℓ v) := by
      rw [State.lookup_erase_ne_base Ω hne_loan, hloan]
    exact ⟨hne_loan, .derefPtrSharedLoan hm ih_res hlook' hloan'⟩
  · intro k p h _ ih
    obtain ⟨hne, ih_res⟩ := ih
    exact ⟨hne, .sub ih_res⟩
  · intro p h ℓ v hm _ hlook ih
    obtain ⟨hne, ih_res⟩ := ih
    have hlook' : (Ω.erase (.unnamed u)).lookup h = some (.loanShr ℓ v) := by
      rw [State.lookup_erase_ne_base Ω hne, hlook]
    exact ⟨hne, .sharedLoan hm ih_res hlook'⟩
  · intro p h ℓ v hm _ hlook ih
    obtain ⟨hne, ih_res⟩ := ih
    have hlook' : (Ω.erase (.unnamed u)).lookup h = some (.loc ℓ v) := by
      rw [State.lookup_erase_ne_base Ω hne, hlook]
    exact ⟨hne, .loc hm ih_res hlook'⟩

theorem ResolvePlace.sharedReservedToPtr
    {Ω_l Ω_r : State} {h_bor h : Hole} {ℓ₀ : Loan} {v_bor : Val} {k : Cap} {p : Place}
    (hbor_rel : Ω_r.lookup h_bor = some v_bor)
    (hv_bor : v_bor = .borrowShr ℓ₀ ∨ v_bor = .borrowRes ℓ₀)
    (hupd_rel : Ω_r.update h_bor (.ptr ℓ₀) = some Ω_l)
    (hres : ResolvePlace .hlplPlus Ω_r k p h) :
    ResolvePlace .hlplPlus Ω_l k p h := by
  refine @ResolvePlace.rec .hlplPlus Ω_r
    (fun k p h _ => ResolvePlace .hlplPlus Ω_l k p h)
    (fun k p h _ => ResolvePlaceIn .hlplPlus Ω_l k p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom
    obtain ⟨v_x, hv_x⟩ := Option.isSome_iff_exists.mp hdom
    have hv_x' : Ω_r.lookup (.id (.var x)) = some v_x := hv_x
    obtain ⟨u_l, hlook_l, _⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hv_x'
    exact .base (Option.isSome_iff_exists.mpr ⟨u_l, hlook_l⟩)
  · intro k p h v₀ v₁ _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hlook
    cases hrel_u with
    | refl _ => exact .projPairFst ih hlook_l
    | pair _ _ => exact .projPairFst ih hlook_l
  · intro k p h v₀ v₁ _ hlook hfst ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hlook
    cases hrel_u with
    | refl _ => exact .projPairSnd ih hlook_l hfst
    | pair hsub₀ _ => exact .projPairSnd ih hlook_l (by rw [hsub₀.sizeof_eq, hfst])
  · intro k p h v τ₁ _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hlook
    cases hrel_u with
    | refl _ => exact .projSumLeft ih hlook_l
    | left _ => exact .projSumLeft ih hlook_l
  · intro k p h v τ₀ _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hlook
    cases hrel_u with
    | refl _ => exact .projSumRight ih hlook_l
    | right _ => exact .projSumRight ih hlook_l
  · intro k p h ℓ v hm hk _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hlook
    cases hrel_u with
    | refl _ => exact .derefMutBorrow hm hk ih hlook_l
    | borrowMut _ _ => exact .derefMutBorrow hm hk ih hlook_l
  · intro p h h_loan ℓ v hm _ hlook hloan ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hlook
    obtain ⟨u_loan, hloan_l, hrel_loan⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hloan
    have hloan_l' : ∃ v_l, Ω_l.lookup h_loan = some (.loanShr ℓ v_l) := by
      cases hrel_loan with
      | refl _ => exact ⟨v, hloan_l⟩
      | loanShr _ _ => exact ⟨_, hloan_l⟩
    obtain ⟨v_l, hloan_l'⟩ := hloan_l'
    cases hrel_u with
    | refl _ => exact .derefSharedBorrow hm ih hlook_l hloan_l'
    | borrowShr => exact .derefPtrSharedLoan rfl ih hlook_l hloan_l'
  · intro k p h h_loc ℓ v hm hk _ hlook hloc ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hlook
    obtain ⟨u_loc, hloc_l, hrel_loc⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hloc
    cases hrel_u
    cases hrel_loc with
    | refl _ => exact .derefPtrLocVal hm hk ih hlook_l hloc_l
    | loc _ _ => exact .derefPtrLocVal hm hk ih hlook_l hloc_l
  · intro k p h h_loc ℓ v hm hk _ hlook hloc ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hlook
    obtain ⟨u_loc, hloc_l, hrel_loc⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hloc
    cases hrel_u
    cases hrel_loc with
    | refl _ => exact .derefPtrLoc hm hk ih hlook_l hloc_l
    | loc _ _ => exact .derefPtrLoc hm hk ih hlook_l hloc_l
  · intro p h h_loan ℓ v hm _ hlook hloan ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hlook
    obtain ⟨u_loan, hloan_l, hrel_loan⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hloan
    cases hrel_u
    cases hrel_loan with
    | refl _ => exact .derefPtrSharedLoan hm ih hlook_l hloan_l
    | loanShr _ _ => exact .derefPtrSharedLoan hm ih hlook_l hloan_l
  · intro k p h _ ih
    exact .sub ih
  · intro p h ℓ v hm _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hlook
    cases hrel_u with
    | refl _ => exact .sharedLoan hm ih hlook_l
    | loanShr _ _ => exact .sharedLoan hm ih hlook_l
  · intro p h ℓ v hm _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hlook
    cases hrel_u with
    | refl _ => exact .loc hm ih hlook_l
    | loc _ _ => exact .loc hm ih hlook_l

theorem ResolvePlace.sharedLoanToLoc
    {Ω_l Ω_r : State} {h_sloan h : Hole} {ℓ₀ : Loan} {v₀ : Val} {k : Cap} {p : Place}
    (hloan_rel : Ω_r.lookup h_sloan = some (.loanShr ℓ₀ v₀))
    (hupd_rel : Ω_r.update h_sloan (.loc ℓ₀ v₀) = some Ω_l)
    (hnoBor_rel : ¬ Ω_l.containsBorrowShrRes ℓ₀)
    (hres : ResolvePlace .hlplPlus Ω_r k p h) :
    ResolvePlace .hlplPlus Ω_l k p (h.replaceStepAt h_sloan .loanShr .loc) := by
  refine @ResolvePlace.rec .hlplPlus Ω_r
    (fun k p h _ => ResolvePlace .hlplPlus Ω_l k p (h.replaceStepAt h_sloan .loanShr .loc))
    (fun k p h _ => ResolvePlaceIn .hlplPlus Ω_l k p (h.replaceStepAt h_sloan .loanShr .loc))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom
    obtain ⟨v_x, hv_x⟩ := Option.isSome_iff_exists.mp hdom
    have hv_x' : Ω_r.lookup (.id (.var x)) = some v_x := hv_x
    obtain ⟨u_l, hlook_l, _, _⟩ := StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hv_x'
    exact .base (Option.isSome_iff_exists.mpr ⟨u_l, hlook_l⟩)
  · intro k p h v₁ v₂ _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hlook
    simp only [Hole.replaceStepAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | refl _ => exact .projPairFst ih hlook_l
    | pair _ _ => exact .projPairFst ih hlook_l
  · intro k p h v₁ v₂ _ hlook hfst ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hlook
    simp only [Hole.replaceStepAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | refl _ => exact .projPairSnd ih hlook_l hfst
    | pair hsub₀ _ => exact .projPairSnd ih hlook_l (by rw [hsub₀.sizeof_eq, hfst])
  · intro k p h v τ₁ _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hlook
    simp only [Hole.replaceStepAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | refl _ => exact .projSumLeft ih hlook_l
    | left _ => exact .projSumLeft ih hlook_l
  · intro k p h v τ₀ _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hlook
    simp only [Hole.replaceStepAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | refl _ => exact .projSumRight ih hlook_l
    | right _ => exact .projSumRight ih hlook_l
  · intro k p h ℓ v hm hk _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hlook
    simp only [Hole.replaceStepAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | refl _ => exact .derefMutBorrow hm hk ih hlook_l
    | borrowMut _ _ => exact .derefMutBorrow hm hk ih hlook_l
  · intro p h h_loan ℓ v hm _ hlook hloan ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hlook
    obtain ⟨u_loan, hloan_l, _, hloan_ne⟩ := StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hloan
    cases hrel_u
    have hne : h_loan ≠ h_sloan := by
      rintro rfl
      rw [hloan_rel] at hloan
      cases hloan
      have hno := State.lookup_not_containsBorrowShrRes hnoBor_rel hlook_l
      simp [Val.containsBorrowShrRes] at hno
    obtain ⟨v_l, rfl⟩ := hloan_ne hne ℓ v rfl
    exact .derefSharedBorrow hm ih hlook_l hloan_l
  · intro k p h h_loc ℓ v hm hk _ hlook hloc ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hlook
    obtain ⟨u_loc, hloc_l, hrel_loc, _⟩ := StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hloc
    simp only [Hole.replaceStepAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u
    cases hrel_loc with
    | refl _ => exact .derefPtrLocVal hm hk ih hlook_l hloc_l
    | loc _ _ => exact .derefPtrLocVal hm hk ih hlook_l hloc_l
  · intro k p h h_loc ℓ v hm hk _ hlook hloc ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hlook
    obtain ⟨u_loc, hloc_l, hrel_loc, _⟩ := StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hloc
    cases hrel_u
    cases hrel_loc with
    | refl _ => exact .derefPtrLoc hm hk ih hlook_l hloc_l
    | loc _ _ => exact .derefPtrLoc hm hk ih hlook_l hloc_l
  · intro p h h_loan ℓ v hm _ hlook hloan ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hlook
    cases hrel_u
    by_cases heq : h_loan = h_sloan
    · subst heq
      rw [hloan_rel] at hloan
      cases hloan
      have hrep : h_loan.replaceStepAt h_loan .loanShr .loc = h_loan :=
        Hole.replaceStepAt_eq_self_of_not_step_isPrefixOf
          (Hole.not_step_isPrefixOf_of_isPrefixOf .loanShr (Hole.isPrefixOf_refl h_loan))
      rw [hrep]
      exact .derefPtrLoc (Or.inr rfl) (Or.inl rfl) ih hlook_l (State.lookup_of_update hupd_rel)
    · obtain ⟨u_loan, hloan_l, _, hloan_ne⟩ := StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hloan
      obtain ⟨v_l, rfl⟩ := hloan_ne heq ℓ v rfl
      exact .derefPtrSharedLoan hm ih hlook_l hloan_l
  · intro k p h _ ih
    exact .sub ih
  · intro p h ℓ v hm _ hlook ih
    by_cases heq : h = h_sloan
    · subst heq
      have hrep : h.replaceStepAt h .loanShr .loc = h :=
        Hole.replaceStepAt_eq_self_of_not_step_isPrefixOf
          (Hole.not_step_isPrefixOf_of_isPrefixOf .loanShr (Hole.isPrefixOf_refl h))
      rw [hrep] at ih
      simp only [Hole.replaceStepAt, and_self, ↓reduceIte]
      exact .loc (Or.inr rfl) ih (State.lookup_of_update hupd_rel)
    · simp only [Hole.replaceStepAt, heq, false_and, ↓reduceIte]
      obtain ⟨u_l, hlook_l, _, h_ne⟩ := StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hlook
      obtain ⟨v_l, rfl⟩ := h_ne heq ℓ v rfl
      exact .sharedLoan hm ih hlook_l
  · intro p h ℓ v hm _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hlook
    simp only [Hole.replaceStepAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | refl _ => exact .loc hm ih hlook_l
    | loc _ _ => exact .loc hm ih hlook_l

theorem ValMergeLocs.loc_inv {ℓ₀ ℓ₀' ℓ : Loan} {v₀ u_l v : Val}
    (hrel : ValMergeLocs ℓ₀ ℓ₀' v₀ u_l (.loc ℓ v)) :
    ∃ v_l, u_l = .loc (if ℓ == ℓ₀' then ℓ₀ else ℓ) v_l := by
  cases hrel with
  | subst _ => exact ⟨v.substLoan ℓ₀ ℓ₀', rfl⟩
  | merge =>
    refine ⟨v₀.substLoan ℓ₀ ℓ₀', ?_⟩
    simp [Val.substLoan]
  | loc _ _ => exact ⟨_, rfl⟩

theorem ResolvePlace.mergeLocs
    {Ω_r Ω₁ Ω_clear : State} {h_merge h : Hole} {ℓ₀ ℓ₀' : Loan} {v₀ : Val} {k : Cap} {p : Place}
    (hlook_rel : Ω_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)))
    (hupd_rel : Ω_r.update h_merge (.loc ℓ₀ v₀) = some Ω₁)
    (hclear_rel : Ω_r.update h_merge v₀ = some Ω_clear)
    (hnoLoan : ¬ Ω_clear.containsNonPtrLoan ℓ₀)
    (hnoLoan' : ¬ Ω_clear.containsNonPtrLoan ℓ₀')
    (hres : ResolvePlace .hlplPlus Ω_r k p h) :
    ResolvePlace .hlplPlus (Ω₁.substLoan ℓ₀ ℓ₀') k p (h.unwrapStepAt h_merge .loc) := by
  refine @ResolvePlace.rec .hlplPlus Ω_r
    (fun k p h _ => ResolvePlace .hlplPlus (Ω₁.substLoan ℓ₀ ℓ₀') k p (h.unwrapStepAt h_merge .loc))
    (fun k p h _ => ResolvePlaceIn .hlplPlus (Ω₁.substLoan ℓ₀ ℓ₀') k p (h.unwrapStepAt h_merge .loc))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom
    obtain ⟨v_x, hv_x⟩ := Option.isSome_iff_exists.mp hdom
    have hv_x' : Ω_r.lookup (.id (.var x)) = some v_x := hv_x
    obtain ⟨u_l, hlook_l, _⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hv_x'
    exact .base (Option.isSome_iff_exists.mpr ⟨u_l, hlook_l⟩)
  · intro k p h v₁ v₂ _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook
    simp only [Hole.unwrapStepAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | subst _ => exact .projPairFst ih hlook_l
    | pair _ _ => exact .projPairFst ih hlook_l
  · intro k p h v₁ v₂ _ hlook hfst ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook
    simp only [Hole.unwrapStepAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | subst _ => exact .projPairSnd ih hlook_l (by rw [Val.sizeof_substLoan, hfst])
    | pair hsub₀ _ => exact .projPairSnd ih hlook_l (by rw [hsub₀.sizeof_eq, hfst])
  · intro k p h v τ₁ _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook
    simp only [Hole.unwrapStepAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | subst _ => exact .projSumLeft ih hlook_l
    | left _ => exact .projSumLeft ih hlook_l
  · intro k p h v τ₀ _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook
    simp only [Hole.unwrapStepAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | subst _ => exact .projSumRight ih hlook_l
    | right _ => exact .projSumRight ih hlook_l
  · intro k p h ℓ v hm hk _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook
    simp only [Hole.unwrapStepAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | subst _ => exact .derefMutBorrow hm hk ih hlook_l
    | borrowMut _ _ => exact .derefMutBorrow hm hk ih hlook_l
  · intro p h h_loan ℓ v hm _ hlook hloan ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook
    obtain ⟨u_loan, hloan_l, hrel_loan⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hloan
    cases hrel_u
    cases hrel_loan with
    | subst _ => exact .derefSharedBorrow hm ih hlook_l hloan_l
    | loanShr _ _ => exact .derefSharedBorrow hm ih hlook_l hloan_l
  · intro k p h h_loc ℓ v hm hk _ hlook hloc ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook
    obtain ⟨u_loc, hloc_l, hrel_loc⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hloc
    cases hrel_u
    obtain ⟨v_l, rfl⟩ := hrel_loc.loc_inv
    by_cases heq : h_loc = h_merge
    · subst heq
      have hunw : h_loc.unwrapStepAt h_loc .loc = h_loc :=
        Hole.unwrapStepAt_eq_self_of_not_step_isPrefixOf
          (Hole.not_step_isPrefixOf_of_isPrefixOf .loc (Hole.isPrefixOf_refl h_loc))
      rw [hunw] at hloc_l
      simp only [Hole.unwrapStepAt, and_self, ↓reduceIte]
      exact .derefPtrLoc hm hk ih hlook_l hloc_l
    · simp only [Hole.unwrapStepAt, heq, false_and, ↓reduceIte]
      exact .derefPtrLocVal hm hk ih hlook_l hloc_l
  · intro k p h h_loc ℓ v hm hk _ hlook hloc ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook
    obtain ⟨u_loc, hloc_l, hrel_loc⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hloc
    cases hrel_u
    obtain ⟨v_l, rfl⟩ := hrel_loc.loc_inv
    exact .derefPtrLoc hm hk ih hlook_l hloc_l
  · intro p h h_loan ℓ v hm _ hlook hloan ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook
    obtain ⟨u_loan, hloan_l, hrel_loan⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hloan
    cases hrel_u
    cases hrel_loan with
    | subst _ => exact .derefPtrSharedLoan hm ih hlook_l hloan_l
    | loanShr _ _ => exact .derefPtrSharedLoan hm ih hlook_l hloan_l
  · intro k p h _ ih
    exact .sub ih
  · intro p h ℓ v hm _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook
    simp only [Hole.unwrapStepAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | subst _ => exact .sharedLoan hm ih hlook_l
    | loanShr _ _ => exact .sharedLoan hm ih hlook_l
  · intro p h ℓ v hm _ hlook ih
    by_cases heq : h = h_merge
    · subst heq
      have hunw : h.unwrapStepAt h .loc = h :=
        Hole.unwrapStepAt_eq_self_of_not_step_isPrefixOf
          (Hole.not_step_isPrefixOf_of_isPrefixOf .loc (Hole.isPrefixOf_refl h))
      rw [hunw] at ih
      simp only [Hole.unwrapStepAt, and_self, ↓reduceIte]
      exact ih
    · simp only [Hole.unwrapStepAt, heq, false_and, ↓reduceIte]
      obtain ⟨u_l, hlook_l, hrel_u⟩ :=
        StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook
      obtain ⟨v_l, rfl⟩ := hrel_u.loc_inv
      exact .loc hm ih hlook_l

theorem ResolvePlace.mutBorrowToPtr
    {Ω_l Ω_r Ω₁ Ω₂ Ω₃ : State} {h_loan h_bor h : Hole} {ℓ₀ : Loan} {τ₀ : Ty} {v₀ : Val} {k : Cap} {p : Place}
    (hloan_rel : Ω_r.lookup h_loan = some (.loanMut ℓ₀ τ₀))
    (hbor_rel : Ω_r.lookup h_bor = some (.borrowMut ℓ₀ v₀))
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω_r.update h_bor .bot = some Ω₁)
    (hclear₂ : Ω₁.update h_loan .bot = some Ω₂)
    (hnoLoanCtx : Ω₂.FreshLoan ℓ₀)
    (hnoLoanVal : v₀.containsLoan ℓ₀ = Bool.false)
    (hupd₁ : Ω_r.update h_bor (.ptr ℓ₀) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loc ℓ₀ v₀) = some Ω_l)
    (hsize : v₀.sizeof = τ₀.sizeof)
    (hres : ResolvePlace .hlplPlus Ω_r k p h) :
    ResolvePlace .hlplPlus Ω_l k p (h.moveMutBorAt h_bor h_loan) := by
  have hdisj_lb := Hole.disjoint_of_mutBorrowToPtr hloan_rel hbor_rel hnoLoanVal
  have hbor_l : Ω_l.lookup h_bor = some (.ptr ℓ₀) := by
    rw [State.lookup_of_update_disjoint hdisj_lb hupd₂, State.lookup_of_update hupd₁]
  have hloan_l_self : Ω_l.lookup h_loan = some (.loc ℓ₀ v₀) := State.lookup_of_update hupd₂
  refine @ResolvePlace.rec .hlplPlus Ω_r
    (fun k p h _ => ResolvePlace .hlplPlus Ω_l k p (h.moveMutBorAt h_bor h_loan))
    (fun k p h _ => ResolvePlaceIn .hlplPlus Ω_l k p (h.moveMutBorAt h_bor h_loan))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom
    obtain ⟨v_x, hv_x⟩ := Option.isSome_iff_exists.mp hdom
    have hv_x' : Ω_r.lookup (.id (.var x)) = some v_x := hv_x
    obtain ⟨u_l, hlook_l, _, _⟩ := StateRel.mutBorrowToPtr_lookup
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize hv_x'
    exact .base (Option.isSome_iff_exists.mpr ⟨u_l, hlook_l⟩)
  · intro k p h v₁ v₂ _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.mutBorrowToPtr_lookup
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize hlook
    simp only [Hole.moveMutBorAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | refl _ => exact .projPairFst ih hlook_l
    | pair _ _ => exact .projPairFst ih hlook_l
  · intro k p h v₁ v₂ _ hlook hfst ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.mutBorrowToPtr_lookup
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize hlook
    simp only [Hole.moveMutBorAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | refl _ => exact .projPairSnd ih hlook_l hfst
    | pair hsub₀ _ => exact .projPairSnd ih hlook_l (by rw [hsub₀.sizeof_eq, hfst])
  · intro k p h v τ₁ _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.mutBorrowToPtr_lookup
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize hlook
    simp only [Hole.moveMutBorAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | refl _ => exact .projSumLeft ih hlook_l
    | left _ => exact .projSumLeft ih hlook_l
  · intro k p h v τ₀ _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.mutBorrowToPtr_lookup
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize hlook
    simp only [Hole.moveMutBorAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | refl _ => exact .projSumRight ih hlook_l
    | right _ => exact .projSumRight ih hlook_l
  · intro k p h ℓ v hm hk _ hlook ih
    by_cases heq : h = h_bor
    · subst heq
      have hmove : h.moveMutBorAt h h_loan = h :=
        Hole.moveMutBorAt_eq_self_of_not_step_isPrefixOf
          (Hole.not_step_isPrefixOf_of_isPrefixOf .borrowMut (Hole.isPrefixOf_refl h))
      rw [hmove] at ih
      simp only [Hole.moveMutBorAt, and_self, ↓reduceIte]
      exact .derefPtrLocVal (Or.inr rfl) hk ih hbor_l hloan_l_self
    · simp only [Hole.moveMutBorAt, heq, false_and, ↓reduceIte]
      obtain ⟨u_l, hlook_l, _, h_ne⟩ := StateRel.mutBorrowToPtr_lookup
        hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize hlook
      obtain ⟨v_l, rfl⟩ := h_ne heq ℓ v rfl
      exact .derefMutBorrow hm hk ih hlook_l
  · intro p h h_loan' ℓ v hm _ hlook hloan ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.mutBorrowToPtr_lookup
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize hlook
    obtain ⟨u_loan, hloan_l, hrel_loan, _⟩ := StateRel.mutBorrowToPtr_lookup
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize hloan
    cases hrel_u
    cases hrel_loan with
    | refl _ => exact .derefSharedBorrow hm ih hlook_l hloan_l
    | loanShr _ _ => exact .derefSharedBorrow hm ih hlook_l hloan_l
  · intro k p h h_loc ℓ v hm hk _ hlook hloc ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.mutBorrowToPtr_lookup
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize hlook
    obtain ⟨u_loc, hloc_l, hrel_loc, _⟩ := StateRel.mutBorrowToPtr_lookup
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize hloc
    simp only [Hole.moveMutBorAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u
    cases hrel_loc with
    | refl _ => exact .derefPtrLocVal hm hk ih hlook_l hloc_l
    | loc _ _ => exact .derefPtrLocVal hm hk ih hlook_l hloc_l
  · intro k p h h_loc ℓ v hm hk _ hlook hloc ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.mutBorrowToPtr_lookup
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize hlook
    obtain ⟨u_loc, hloc_l, hrel_loc, _⟩ := StateRel.mutBorrowToPtr_lookup
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize hloc
    cases hrel_u
    cases hrel_loc with
    | refl _ => exact .derefPtrLoc hm hk ih hlook_l hloc_l
    | loc _ _ => exact .derefPtrLoc hm hk ih hlook_l hloc_l
  · intro p h h_loan' ℓ v hm _ hlook hloan ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.mutBorrowToPtr_lookup
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize hlook
    obtain ⟨u_loan, hloan_l, hrel_loan, _⟩ := StateRel.mutBorrowToPtr_lookup
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize hloan
    cases hrel_u
    cases hrel_loan with
    | refl _ => exact .derefPtrSharedLoan hm ih hlook_l hloan_l
    | loanShr _ _ => exact .derefPtrSharedLoan hm ih hlook_l hloan_l
  · intro k p h _ ih
    exact .sub ih
  · intro p h ℓ v hm _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.mutBorrowToPtr_lookup
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize hlook
    simp only [Hole.moveMutBorAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | refl _ => exact .sharedLoan hm ih hlook_l
    | loanShr _ _ => exact .sharedLoan hm ih hlook_l
  · intro p h ℓ v hm _ hlook ih
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.mutBorrowToPtr_lookup
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize hlook
    simp only [Hole.moveMutBorAt, reduceCtorEq, and_false, ↓reduceIte]
    cases hrel_u with
    | refl _ => exact .loc hm ih hlook_l
    | loc _ _ => exact .loc hm ih hlook_l

theorem MatchBranch.substLoan {v : Val} {s₀ s₁ s : Stmt}
    (hbranch : MatchBranch v s₀ s₁ s) (ℓ_new ℓ_old : Loan) :
    MatchBranch (v.substLoan ℓ_new ℓ_old) s₀ s₁ s := by
  rcases hbranch with ⟨v', τ₁, hleft, rfl⟩ | ⟨v', τ₀, hright, rfl⟩
  · left
    refine ⟨v'.substLoan ℓ_new ℓ_old, τ₁, ?_, rfl⟩
    rw [Val.stripLoansAndLocs_substLoan, hleft]; rfl
  · right
    refine ⟨v'.substLoan ℓ_new ℓ_old, τ₀, ?_, rfl⟩
    rw [Val.stripLoansAndLocs_substLoan, hright]; rfl

theorem ReadPlace.matchBranch_preserves_rel
    {Ω_l Ω_r : State} {p : Place} {v_r : Val} {s₀ s₁ s : Stmt}
    (hrel : StateRel Ω_l Ω_r)
    (hread : ReadPlace .hlplPlus Ω_r .imm p v_r)
    (hbranch : MatchBranch v_r s₀ s₁ s) :
    ∃ v_l, ReadPlace .hlplPlus Ω_l .imm p v_l ∧ MatchBranch v_l s₀ s₁ s := by
  induction hrel generalizing v_r with
  | refl _ => exact ⟨v_r, hread, hbranch⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨v_m, hread_m, hbranch_m⟩ := ih₂ hread hbranch
    exact ih₁ hread_m hbranch_m
  | sharedReservedToPtr hbor_rel hv_bor hupd_rel =>
    cases hread with | @mk h hres hlook hsize =>
    have hres_l := ResolvePlace.sharedReservedToPtr hbor_rel hv_bor hupd_rel hres
    obtain ⟨u_l, hlook_l, hrel_u⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hlook
    exact ⟨u_l, ⟨hres_l, hlook_l, by rw [hrel_u.sizeof_eq, hsize]⟩, hrel_u.matchBranch hbranch⟩
  | mutBorrowToPtr hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize_rel =>
    cases hread with | @mk h hres hlook hsize =>
    have hres_l := ResolvePlace.mutBorrowToPtr
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize_rel hres
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ := StateRel.mutBorrowToPtr_lookup
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize_rel hlook
    exact ⟨u_l, ⟨hres_l, hlook_l, by rw [hrel_u.sizeof_eq, hsize]⟩, hrel_u.matchBranch hbranch⟩
  | @removeAnon Ω_r u v_u hu hhlpl hnoloc =>
    cases hread with | @mk h hres hlook hsize =>
    obtain ⟨hne, hres_l⟩ := ResolvePlace.removeAnon hu hhlpl hnoloc hres
    have hlook_l : (Ω_r.erase (.unnamed u)).lookup h = some v_r := by
      rw [State.lookup_erase_ne_base Ω_r hne, hlook]
    exact ⟨v_r, ⟨hres_l, hlook_l, hsize⟩, hbranch⟩
  | mergeLocs hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' =>
    cases hread with | @mk h hres hlook hsize =>
    have hres_l := ResolvePlace.mergeLocs hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hres
    obtain ⟨u_l, hlook_l, hrel_u⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook
    exact ⟨u_l, ⟨hres_l, hlook_l, by rw [hrel_u.sizeof_eq, hsize]⟩, hrel_u.matchBranch hbranch⟩
  | sharedLoanToLoc hloan_rel hupd_rel hnoBor_rel =>
    cases hread with | @mk h hres hlook hsize =>
    have hres_l := ResolvePlace.sharedLoanToLoc hloan_rel hupd_rel hnoBor_rel hres
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ :=
      StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hlook
    exact ⟨u_l, ⟨hres_l, hlook_l, by rw [hrel_u.sizeof_eq, hsize]⟩, hrel_u.matchBranch hbranch⟩
  | @subst Ω_r ℓ ℓ' _ =>
    cases hread with | @mk h hres hlook hsize =>
    have hres_l := hres.substLoan ℓ ℓ'
    have hlook_l : (Ω_r.substLoan ℓ ℓ').lookup h = some (v_r.substLoan ℓ ℓ') := by
      rw [State.lookup_substLoan, hlook]; rfl
    exact ⟨v_r.substLoan ℓ ℓ', ⟨hres_l, hlook_l, by rw [Val.sizeof_substLoan, hsize]⟩, hbranch.substLoan ℓ ℓ'⟩

/-! ## `CopyVal` Containment and Structural Lemmas -/

theorem CopyVal.containsLoan_false {u v' : Val} {ℓ : Loan}
    (hcopy : CopyVal u v') (hno : u.containsLoan ℓ = Bool.false) :
    v'.containsLoan ℓ = Bool.false := by
  induction hcopy with
  | scalar _ | sharedBorrow _ | ptr _ => exact hno
  | sharedLoan _ ih | loc _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact ih hno.2
  | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.containsLoan] using ih hno
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno ⊢
    exact ⟨ih₀ hno.1, ih₁ hno.2⟩

theorem CopyVal.containsBorrowShrRes_false {u v' : Val} {ℓ : Loan}
    (hcopy : CopyVal u v') (hno : u.containsBorrowShrRes ℓ = Bool.false) :
    v'.containsBorrowShrRes ℓ = Bool.false := by
  induction hcopy with
  | scalar _ | sharedBorrow _ | ptr _ => exact hno
  | sharedLoan _ ih | loc _ ih =>
    simpa [Val.containsBorrowShrRes] using ih hno
  | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.containsBorrowShrRes] using ih hno
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hno ⊢
    exact ⟨ih₀ hno.1, ih₁ hno.2⟩

theorem CopyVal.containsNonPtrLoan_false {u v' : Val} {ℓ : Loan}
    (hcopy : CopyVal u v') (hno : u.containsNonPtrLoan ℓ = Bool.false) :
    v'.containsNonPtrLoan ℓ = Bool.false := by
  induction hcopy with
  | scalar _ | sharedBorrow _ | ptr _ => exact hno
  | sharedLoan _ ih | loc _ ih =>
    simp only [Val.containsNonPtrLoan, Bool.or_eq_false_iff] at hno
    exact ih hno.2
  | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.containsNonPtrLoan] using ih hno
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsNonPtrLoan, Bool.or_eq_false_iff] at hno ⊢
    exact ⟨ih₀ hno.1, ih₁ hno.2⟩

theorem Val.copy_eq_of_update {v v' w w' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some w)
    (hupd : v.update vh w' = some v')
    (hcopy : w'.copy = w.copy) :
    v'.copy = v.copy := by
  induction vh generalizing w w' v' with
  | here =>
    simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    exact hcopy
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.copy, hcopy])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.copy, hcopy])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.copy, hcopy])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.copy, hcopy])
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.copy])
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.copy, hcopy])
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.copy, hcopy])

theorem Val.copy_eq_none_of_lookup {v w : Val} {vh : ValHole}
    (hlook : v.lookup vh = some w) (hnone : w.copy = none) :
    v.copy = none := by
  induction vh generalizing w with
  | here =>
    simp [Val.lookup] at hlook; subst hlook; exact hnone
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      exact ih hmatch (by simp [Val.copy, hnone])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      exact ih hmatch (by simp [Val.copy, hnone])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook
      exact ih hmatch (by simp [Val.copy, hnone])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook
      exact ih hmatch (by simp [Val.copy, hnone])
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      exact ih hmatch (by simp [Val.copy])
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      exact ih hmatch (by simp [Val.copy, hnone])
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      exact ih hmatch (by simp [Val.copy, hnone])

theorem CopyVal.of_update_loc {u_r u_clear v'_r v₀ : Val} {vh : ValHole} {ℓ₀ ℓ₀' : Loan}
    (hvh : u_r.lookup vh = some (.loc ℓ₀ (.loc ℓ₀' v₀)))
    (hupd : u_r.update vh v₀ = some u_clear)
    (hcopy : CopyVal u_r v'_r) :
    CopyVal u_clear v'_r := by
  rw [CopyVal.iff_copy] at hcopy ⊢
  rw [Val.copy_eq_of_update hvh hupd (by simp [Val.copy])]
  exact hcopy

/-! ## `EvalOp` Preservation under Base `StateRel` Constructors -/

theorem EvalOp.removeAnon_preserves
    {Ω_r Ω'_r : State} {u : Unnamed} {v_u v_r : Val} {op : Operand}
    (hu : Ω_r (.unnamed u) = some v_u)
    (hhlpl : v_u.isHLPL = Bool.true)
    (hnoloc : v_u.containsLoc = Bool.false)
    (heval : EvalOp .hlplPlus Ω_r op v_r Ω'_r) :
    Ω'_r (.unnamed u) = some v_u ∧
      EvalOp .hlplPlus (Ω_r.erase (.unnamed u)) op v_r (Ω'_r.erase (.unnamed u)) := by
  induction heval with
  | @move Ω₀ Ω₁ p h v hres hlook hvalid hupd hsize =>
    obtain ⟨hne, hres_l⟩ := ResolvePlace.removeAnon hu hhlpl hnoloc hres
    have hlook_l : (Ω₀.erase (.unnamed u)).lookup h = some v := by
      rw [State.lookup_erase_ne_base Ω₀ hne, hlook]
    have hupd_l : (Ω₀.erase (.unnamed u)).update h (.bot p.ty) = some (Ω₁.erase (.unnamed u)) := by
      rw [State.update_erase_ne_base Ω₀ (.bot p.ty) hne, hupd]; rfl
    obtain ⟨v_root, hset⟩ := State.update_eq_set_base hupd
    have hu₁ : Ω₁ (.unnamed u) = some v_u := by
      rw [hset, State.set_ne Ω₀ v_root hne.symm, hu]
    exact ⟨hu₁, .move hres_l hlook_l hvalid hupd_l hsize⟩
  | @copy Ω₀ p v v' hread hcopy =>
    cases hread with | @mk h hres hlook hsize =>
    obtain ⟨hne, hres_l⟩ := ResolvePlace.removeAnon hu hhlpl hnoloc hres
    have hlook_l : (Ω₀.erase (.unnamed u)).lookup h = some v := by
      rw [State.lookup_erase_ne_base Ω₀ hne, hlook]
    exact ⟨hu, .copy ⟨hres_l, hlook_l, hsize⟩ hcopy⟩
  | const l =>
    exact ⟨hu, .const l⟩
  | sumLeft _ ih =>
    obtain ⟨hu', heval_l⟩ := ih hu
    exact ⟨hu', .sumLeft heval_l⟩
  | sumRight _ ih =>
    obtain ⟨hu', heval_l⟩ := ih hu
    exact ⟨hu', .sumRight heval_l⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨hu₁, heval₀_l⟩ := ih₀ hu
    obtain ⟨hu₂, heval₁_l⟩ := ih₁ hu₁
    exact ⟨hu₂, .pair heval₀_l heval₁_l⟩

theorem EvalOp.substLoan_preserves
    {Ω_r Ω'_r : State} {op : Operand} {v_r : Val}
    (heval : EvalOp .hlplPlus Ω_r op v_r Ω'_r) (ℓ_new ℓ_old : Loan) :
    EvalOp .hlplPlus (Ω_r.substLoan ℓ_new ℓ_old) op (v_r.substLoan ℓ_new ℓ_old) (Ω'_r.substLoan ℓ_new ℓ_old) := by
  induction heval with
  | @move Ω₀ Ω₁ p h v hres hlook hvalid hupd hsize =>
    have hres_l := hres.substLoan ℓ_new ℓ_old
    have hlook_l : (Ω₀.substLoan ℓ_new ℓ_old).lookup h = some (v.substLoan ℓ_new ℓ_old) := by
      rw [State.lookup_substLoan, hlook]; rfl
    have hvalid_l : (v.substLoan ℓ_new ℓ_old).canMove .hlplPlus = Bool.true := by
      rw [Val.canMove_substLoan, hvalid]
    have hupd_l : (Ω₀.substLoan ℓ_new ℓ_old).update h (.bot p.ty) = some (Ω₁.substLoan ℓ_new ℓ_old) :=
      State.update_substLoan hupd ℓ_new ℓ_old
    exact .move hres_l hlook_l hvalid_l hupd_l (by rw [Val.sizeof_substLoan, hsize])
  | @copy Ω₀ p v v' hread hcopy =>
    cases hread with | @mk h hres hlook hsize =>
    have hres_l := hres.substLoan ℓ_new ℓ_old
    have hlook_l : (Ω₀.substLoan ℓ_new ℓ_old).lookup h = some (v.substLoan ℓ_new ℓ_old) := by
      rw [State.lookup_substLoan, hlook]; rfl
    exact .copy ⟨hres_l, hlook_l, by rw [Val.sizeof_substLoan, hsize]⟩ (hcopy.substLoan ℓ_new ℓ_old)
  | const l =>
    exact .const l
  | sumLeft _ ih =>
    exact .sumLeft ih
  | sumRight _ ih =>
    exact .sumRight ih
  | pair _ _ ih₀ ih₁ =>
    exact .pair ih₀ ih₁

theorem EvalOp.preserves_freshLoan
    {Ω_r Ω'_r : State} {op : Operand} {v_r : Val} {ℓ₀ : Loan}
    (hfresh : Ω_r.FreshLoan ℓ₀)
    (heval : EvalOp .hlplPlus Ω_r op v_r Ω'_r) :
    v_r.containsLoan ℓ₀ = Bool.false ∧ Ω'_r.FreshLoan ℓ₀ := by
  induction heval with
  | @move Ω₀ Ω₁ p h v _ hlook _ hupd _ =>
    exact ⟨State.lookup_not_containsLoan hfresh hlook,
      State.update_freshLoan (w := .bot p.ty) hfresh rfl hupd⟩
  | @copy Ω₀ p v v' hread hcopy =>
    cases hread with | @mk h _ hlook _ =>
    exact ⟨hcopy.containsLoan_false (State.lookup_not_containsLoan hfresh hlook), hfresh⟩
  | const _ =>
    exact ⟨rfl, hfresh⟩
  | sumLeft _ ih =>
    exact ih hfresh
  | sumRight _ ih =>
    exact ih hfresh
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨hv₀, hfresh₁⟩ := ih₀ hfresh
    obtain ⟨hv₁, hfresh₂⟩ := ih₁ hfresh₁
    exact ⟨by simp [Val.containsLoan, hv₀, hv₁], hfresh₂⟩

theorem EvalOp.sharedLoanToLoc_preserves
    {Ω_l Ω_r Ω'_r : State} {h_sloan : Hole} {ℓ₀ : Loan} {v₀ v_r : Val} {op : Operand}
    (hloan_rel : Ω_r.lookup h_sloan = some (.loanShr ℓ₀ v₀))
    (hupd_rel : Ω_r.update h_sloan (.loc ℓ₀ v₀) = some Ω_l)
    (hnoBor_rel : ¬ Ω_l.containsBorrowShrRes ℓ₀)
    (heval : EvalOp .hlplPlus Ω_r op v_r Ω'_r) :
    ∃ Ω'_l v₀',
      EvalOp .hlplPlus Ω_l op v_r Ω'_l ∧
      v_r.containsBorrowShrRes ℓ₀ = Bool.false ∧
      Ω'_r.lookup h_sloan = some (.loanShr ℓ₀ v₀') ∧
      Ω'_r.update h_sloan (.loc ℓ₀ v₀') = some Ω'_l ∧
      ¬ Ω'_l.containsBorrowShrRes ℓ₀ := by
  induction heval generalizing Ω_l v₀ with
  | @move Ω₀ Ω₁ p h v hres hlook hvalid hupd hsize =>
    have hnot_pref : ¬ h.IsPrefixOf h_sloan := by
      intro hp
      obtain ⟨vh, h_eq⟩ := Hole.isPrefixOf_iff_append.mp hp
      have hvh : v.lookup vh = some (.loanShr ℓ₀ v₀) := by
        rw [← State.lookup_append hlook vh, ← h_eq, hloan_rel]
      have hm := Val.lookup_canMoveHLPLPlus hvalid hvh
      simp [Val.canMoveHLPLPlus] at hm
    obtain ⟨hlook_l, hcomm⟩ :=
      StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan_rel hupd_rel hnoBor_rel hlook hnot_pref
    obtain ⟨v₀', Ω'_l, hupd_l, hloan'_rel, hupd'_rel, hnoBor'_rel, _⟩ := hcomm hupd rfl
    have hres_l := ResolvePlace.sharedLoanToLoc hloan_rel hupd_rel hnoBor_rel hres
    have hv_noBor := State.lookup_not_containsBorrowShrRes hnoBor_rel hlook_l
    exact ⟨Ω'_l, v₀', .move hres_l hlook_l hvalid hupd_l hsize, hv_noBor, hloan'_rel, hupd'_rel, hnoBor'_rel⟩
  | @copy Ω₀ p v v' hread hcopy =>
    cases hread with | @mk h hres hlook hsize =>
    have hres_l := ResolvePlace.sharedLoanToLoc hloan_rel hupd_rel hnoBor_rel hres
    obtain ⟨u_l, hlook_l, hrel_u, _⟩ :=
      StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hlook
    have hcopy_l := hrel_u.copy hcopy
    have hv'_noBor :=
      hcopy_l.containsBorrowShrRes_false (State.lookup_not_containsBorrowShrRes hnoBor_rel hlook_l)
    exact ⟨Ω_l, v₀, .copy ⟨hres_l, hlook_l, by rw [hrel_u.sizeof_eq, hsize]⟩ hcopy_l, hv'_noBor, hloan_rel, hupd_rel, hnoBor_rel⟩
  | const l =>
    exact ⟨Ω_l, v₀, .const l, rfl, hloan_rel, hupd_rel, hnoBor_rel⟩
  | sumLeft _ ih =>
    obtain ⟨Ω'_l, v₀', heval_l, hnoBor_v, hloan'_rel, hupd'_rel, hnoBor'_rel⟩ :=
      ih hloan_rel hupd_rel hnoBor_rel
    exact ⟨Ω'_l, v₀', .sumLeft heval_l, hnoBor_v, hloan'_rel, hupd'_rel, hnoBor'_rel⟩
  | sumRight _ ih =>
    obtain ⟨Ω'_l, v₀', heval_l, hnoBor_v, hloan'_rel, hupd'_rel, hnoBor'_rel⟩ :=
      ih hloan_rel hupd_rel hnoBor_rel
    exact ⟨Ω'_l, v₀', .sumRight heval_l, hnoBor_v, hloan'_rel, hupd'_rel, hnoBor'_rel⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨Ω₁_l, v₀₁, heval₀_l, hnoBor₀, hloan₁, hupd₁, hnoBor₁⟩ :=
      ih₀ hloan_rel hupd_rel hnoBor_rel
    obtain ⟨Ω₂_l, v₀₂, heval₁_l, hnoBor₁_v, hloan₂, hupd₂, hnoBor₂⟩ :=
      ih₁ hloan₁ hupd₁ hnoBor₁
    exact ⟨Ω₂_l, v₀₂, .pair heval₀_l heval₁_l,
      by simp [Val.containsBorrowShrRes, hnoBor₀, hnoBor₁_v], hloan₂, hupd₂, hnoBor₂⟩

theorem EvalOp.mergeLocs_preserves
    {Ω_r Ω'_r Ω₁ Ω_clear : State} {h_merge : Hole} {ℓ₀ ℓ₀' : Loan} {v₀ v_r : Val} {op : Operand}
    (hlook_rel : Ω_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)))
    (hupd_rel : Ω_r.update h_merge (.loc ℓ₀ v₀) = some Ω₁)
    (hclear_rel : Ω_r.update h_merge v₀ = some Ω_clear)
    (hnoLoan : ¬ Ω_clear.containsNonPtrLoan ℓ₀)
    (hnoLoan' : ¬ Ω_clear.containsNonPtrLoan ℓ₀')
    (heval : EvalOp .hlplPlus Ω_r op v_r Ω'_r) :
    ∃ Ω₁' Ω_clear' v₀',
      EvalOp .hlplPlus (Ω₁.substLoan ℓ₀ ℓ₀') op (v_r.substLoan ℓ₀ ℓ₀') (Ω₁'.substLoan ℓ₀ ℓ₀') ∧
      v_r.containsNonPtrLoan ℓ₀ = Bool.false ∧
      v_r.containsNonPtrLoan ℓ₀' = Bool.false ∧
      Ω'_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀')) ∧
      Ω'_r.update h_merge (.loc ℓ₀ v₀') = some Ω₁' ∧
      Ω'_r.update h_merge v₀' = some Ω_clear' ∧
      ¬ Ω_clear'.containsNonPtrLoan ℓ₀ ∧
      ¬ Ω_clear'.containsNonPtrLoan ℓ₀' := by
  induction heval generalizing Ω₁ Ω_clear v₀ with
  | @move Ω_a Ω_b p h v hres hlook hvalid hupd hsize =>
    have hnot_pref : ¬ h.IsPrefixOf (h_merge.step .loc) := by
      intro hp
      rcases hp with rfl | hp_merge
      · have hlook_inner : Ω_a.lookup (h_merge.step .loc) = some (.loc ℓ₀' v₀) := by
          simp [State.lookup, hlook_rel]
        rw [hlook_inner] at hlook; cases hlook
        simp [Val.canMove, Val.canMoveHLPLPlus] at hvalid
      · obtain ⟨vh, h_eq⟩ := Hole.isPrefixOf_iff_append.mp hp_merge
        have hvh : v.lookup vh = some (.loc ℓ₀ (.loc ℓ₀' v₀)) := by
          rw [← State.lookup_append hlook vh, ← h_eq, hlook_rel]
        have hm := Val.lookup_canMoveHLPLPlus hvalid hvh
        simp [Val.canMoveHLPLPlus] at hm
    obtain ⟨_, hlook_l, hcomm⟩ :=
      StateRel.mergeLocs_of_not_isPrefixOf hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook hnot_pref
    obtain ⟨v₀', Ω₁', Ω_clear', _, hupd_l, hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁', hnoLoan₂', _⟩ :=
      hcomm hupd rfl rfl
    have hres_l := ResolvePlace.mergeLocs hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hres
    have hvalid_l : (v.substLoan ℓ₀ ℓ₀').canMove .hlplPlus = Bool.true := by
      rw [Val.canMove_substLoan, hvalid]
    obtain ⟨hv_no₁, hv_no₂⟩ :=
      StateRel.mergeLocs_not_containsNonPtrLoan_r hlook_rel hclear_rel hnoLoan hnoLoan' hlook hnot_pref
    exact ⟨Ω₁', Ω_clear', v₀', .move hres_l hlook_l hvalid_l hupd_l (by rw [Val.sizeof_substLoan, hsize]),
      hv_no₁, hv_no₂, hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁', hnoLoan₂'⟩
  | @copy Ω_a p v v' hread hcopy =>
    cases hread with | @mk h hres hlook hsize =>
    have hres_l := ResolvePlace.mergeLocs hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hres
    obtain ⟨u_l, hlook_l, hrel_u⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook
    have hcopy_l := hrel_u.copy hcopy
    have hv'_no : v'.containsNonPtrLoan ℓ₀ = Bool.false ∧ v'.containsNonPtrLoan ℓ₀' = Bool.false := by
      by_cases hp : h.IsPrefixOf (h_merge.step .loc)
      · rcases hp with rfl | hp_merge
        · have hlook_inner : Ω_a.lookup (h_merge.step .loc) = some (.loc ℓ₀' v₀) := by
            simp [State.lookup, hlook_rel]
          rw [hlook_inner] at hlook; cases hlook
          cases hcopy with
          | loc hcopy₀ =>
            have hlook_v₀ : Ω_clear.lookup h_merge = some v₀ := State.lookup_of_update hclear_rel
            exact ⟨hcopy₀.containsNonPtrLoan_false (State.lookup_not_containsNonPtrLoan hnoLoan hlook_v₀),
              hcopy₀.containsNonPtrLoan_false (State.lookup_not_containsNonPtrLoan hnoLoan' hlook_v₀)⟩
        · obtain ⟨vh, h_eq⟩ := Hole.isPrefixOf_iff_append.mp hp_merge
          have hvh : v.lookup vh = some (.loc ℓ₀ (.loc ℓ₀' v₀)) := by
            rw [← State.lookup_append hlook vh, ← h_eq, hlook_rel]
          obtain ⟨u_clear, hu_upd, hupd_h⟩ := State.update_append_inv hlook vh (h_eq ▸ hclear_rel)
          have hlook_clear := State.lookup_of_update hupd_h
          have hcopy_clear := CopyVal.of_update_loc hvh hu_upd hcopy
          exact ⟨hcopy_clear.containsNonPtrLoan_false (State.lookup_not_containsNonPtrLoan hnoLoan hlook_clear),
            hcopy_clear.containsNonPtrLoan_false (State.lookup_not_containsNonPtrLoan hnoLoan' hlook_clear)⟩
      · obtain ⟨hv_no₁, hv_no₂⟩ :=
          StateRel.mergeLocs_not_containsNonPtrLoan_r hlook_rel hclear_rel hnoLoan hnoLoan' hlook hp
        exact ⟨hcopy.containsNonPtrLoan_false hv_no₁, hcopy.containsNonPtrLoan_false hv_no₂⟩
    exact ⟨Ω₁, Ω_clear, v₀, .copy ⟨hres_l, hlook_l, by rw [hrel_u.sizeof_eq, hsize]⟩ hcopy_l,
      hv'_no.1, hv'_no.2, hlook_rel, hupd_rel, hclear_rel, hnoLoan, hnoLoan'⟩
  | const l =>
    exact ⟨Ω₁, Ω_clear, v₀, .const l, rfl, rfl, hlook_rel, hupd_rel, hclear_rel, hnoLoan, hnoLoan'⟩
  | sumLeft _ ih =>
    obtain ⟨Ω₁', Ω_clear', v₀', heval_l, hno₁, hno₂, hlook', hupd', hclear', hnoLoan₁', hnoLoan₂'⟩ :=
      ih hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan'
    exact ⟨Ω₁', Ω_clear', v₀', .sumLeft heval_l, hno₁, hno₂, hlook', hupd', hclear', hnoLoan₁', hnoLoan₂'⟩
  | sumRight _ ih =>
    obtain ⟨Ω₁', Ω_clear', v₀', heval_l, hno₁, hno₂, hlook', hupd', hclear', hnoLoan₁', hnoLoan₂'⟩ :=
      ih hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan'
    exact ⟨Ω₁', Ω_clear', v₀', .sumRight heval_l, hno₁, hno₂, hlook', hupd', hclear', hnoLoan₁', hnoLoan₂'⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨Ω₁_m, Ω_clear_m, v₀_m, heval₀_l, hno₀_1, hno₀_2, hlook_m, hupd_m, hclear_m, hnoLoan_m1, hnoLoan_m2⟩ :=
      ih₀ hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan'
    obtain ⟨Ω₁', Ω_clear', v₀', heval₁_l, hno₁_1, hno₁_2, hlook', hupd', hclear', hnoLoan₁', hnoLoan₂'⟩ :=
      ih₁ hlook_m hupd_m hclear_m hnoLoan_m1 hnoLoan_m2
    exact ⟨Ω₁', Ω_clear', v₀', .pair heval₀_l heval₁_l,
      by simp [Val.containsNonPtrLoan, hno₀_1, hno₁_1],
      by simp [Val.containsNonPtrLoan, hno₀_2, hno₁_2],
      hlook', hupd', hclear', hnoLoan₁', hnoLoan₂'⟩

theorem EvalOp.sharedReservedToPtr_preserves
    {Ω_l Ω_r Ω'_r : State} {h_bor : Hole} {ℓ₀ : Loan} {v_r : Val} {op : Operand}
    (hstate : Ω_l = Ω_r ∨
      ∃ v_bor, Ω_r.lookup h_bor = some v_bor ∧
        (v_bor = .borrowShr ℓ₀ ∨ v_bor = .borrowRes ℓ₀) ∧
        Ω_r.update h_bor (.ptr ℓ₀) = some Ω_l)
    (heval : EvalOp .hlplPlus Ω_r op v_r Ω'_r) :
    ∃ v_l Ω'_l,
      EvalOp .hlplPlus Ω_l op v_l Ω'_l ∧
      ValBorToPtr ℓ₀ v_l v_r ∧
      (Ω'_l = Ω'_r ∨
        ∃ v_bor', Ω'_r.lookup h_bor = some v_bor' ∧
          (v_bor' = .borrowShr ℓ₀ ∨ v_bor' = .borrowRes ℓ₀) ∧
          Ω'_r.update h_bor (.ptr ℓ₀) = some Ω'_l) := by
  induction heval generalizing Ω_l with
  | @move Ω_a Ω_b p h v hres hlook hvalid hupd hsize =>
    rcases hstate with rfl | ⟨v_bor, hbor_rel, hv_bor, hupd_rel⟩
    · exact ⟨v, Ω_b, .move hres hlook hvalid hupd hsize, .refl v, Or.inl rfl⟩
    · have hres_l := ResolvePlace.sharedReservedToPtr hbor_rel hv_bor hupd_rel hres
      obtain ⟨v_l, hlook_l, hrel_v⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hlook
      by_cases hp : h.IsPrefixOf h_bor
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        obtain ⟨u_l, _, hupd_h⟩ := State.update_append_inv hlook vh hupd_rel
        have hupd_l : Ω_l.update h (.bot p.ty) = some Ω_b := by
          rw [State.update_idem hupd_h, hupd]
        exact ⟨v_l, Ω_b, .move hres_l hlook_l (hrel_v.canMoveHLPLPlus hvalid) hupd_l (by rw [hrel_v.sizeof_eq, hsize]),
          hrel_v, Or.inl rfl⟩
      · obtain ⟨_, hlook_l', hcomm⟩ :=
          StateRel.sharedReservedToPtr_of_not_isPrefixOf hbor_rel hv_bor hupd_rel hlook hp
        obtain ⟨Ω'_l, hupd_l, hbor'_rel, hupd'_rel, _⟩ := hcomm hupd
        exact ⟨v, Ω'_l, .move hres_l hlook_l' hvalid hupd_l hsize,
          .refl v, Or.inr ⟨v_bor, hbor'_rel, hv_bor, hupd'_rel⟩⟩
  | @copy Ω_a p v v' hread hcopy =>
    rcases hstate with rfl | ⟨v_bor, hbor_rel, hv_bor, hupd_rel⟩
    · exact ⟨v', Ω_l, .copy hread hcopy, .refl v', Or.inl rfl⟩
    · cases hread with | @mk h hres hlook hsize =>
      have hres_l := ResolvePlace.sharedReservedToPtr hbor_rel hv_bor hupd_rel hres
      obtain ⟨u_l, hlook_l, hrel_u⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hlook
      obtain ⟨v'_l, hcopy_l, hrel_v'⟩ := hrel_u.copy hcopy
      exact ⟨v'_l, Ω_l, .copy ⟨hres_l, hlook_l, by rw [hrel_u.sizeof_eq, hsize]⟩ hcopy_l,
        hrel_v', Or.inr ⟨v_bor, hbor_rel, hv_bor, hupd_rel⟩⟩
  | const l =>
    exact ⟨.lit l, Ω_l, .const l, .refl (.lit l), hstate⟩
  | sumLeft _ ih =>
    obtain ⟨v_l, Ω'_l, heval_l, hrel_v, hstate'⟩ := ih hstate
    exact ⟨.left v_l _, Ω'_l, .sumLeft heval_l, .left hrel_v, hstate'⟩
  | sumRight _ ih =>
    obtain ⟨v_l, Ω'_l, heval_l, hrel_v, hstate'⟩ := ih hstate
    exact ⟨.right v_l _, Ω'_l, .sumRight heval_l, .right hrel_v, hstate'⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hrel₀, hstate₁⟩ := ih₀ hstate
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hrel₁, hstate₂⟩ := ih₁ hstate₁
    exact ⟨.pair v₀_l v₁_l, Ω₂_l, .pair heval₀_l heval₁_l, .pair hrel₀ hrel₁, hstate₂⟩

theorem Val.update_prepend (u : Val) (δ : ValStep) (vh : ValHole) (w : Val) :
    u.update (Hole.ValHole.prepend δ vh) w =
      match u.lookup (.step .here δ) with
      | some u₀ =>
        match u₀.update vh w with
        | some u₀' => u.update (.step .here δ) u₀'
        | none => none
      | none => none := by
  induction vh generalizing w with
  | here =>
    cases δ <;> cases u <;> rfl
  | step vh δ' ih =>
    cases δ' <;> simp only [Hole.ValHole.prepend, Val.update, Val.lookup_prepend]
    all_goals
      cases h₀ : u.lookup (.step .here δ) <;> simp only [Option.bind]
      split <;> simp [ih, h₀]

/-- Helper lemma: updating an atomic `.loanMut ℓ₀ τ₀` at `h_loan` to `w₀` preserves the root constructor
    of any value looked up at `h ≠ h_loan`, and therefore preserves `ResolvePlace .hlplPlus` at the
    exact same hole `h`. -/
theorem Val.update_loanMut_shape {u_r u_l w₀ : Val} {vh : ValHole} {ℓ₀ : Loan} {τ₀ : Ty}
    (hlook : u_r.lookup vh = some (.loanMut ℓ₀ τ₀))
    (hupd : u_r.update vh w₀ = some u_l)
    (hw₀ : w₀.sizeof = τ₀.sizeof)
    (hne : vh ≠ .here) :
    (∀ v₁ v₂, u_r = .pair v₁ v₂ → ∃ v₁' v₂', u_l = .pair v₁' v₂' ∧ v₁'.sizeof = v₁.sizeof) ∧
    (∀ v τ₁, u_r = .left v τ₁ → ∃ v', u_l = .left v' τ₁) ∧
    (∀ v τ₀', u_r = .right v τ₀' → ∃ v', u_l = .right v' τ₀') ∧
    (∀ ℓ v, u_r = .borrowMut ℓ v → ∃ v', u_l = .borrowMut ℓ v') ∧
    (∀ ℓ, u_r = .borrowShr ℓ → u_l = .borrowShr ℓ) ∧
    (∀ ℓ, u_r = .ptr ℓ → u_l = .ptr ℓ) ∧
    (∀ ℓ v, u_r = .loanShr ℓ v → ∃ v', u_l = .loanShr ℓ v') ∧
    (∀ ℓ v, u_r = .loc ℓ v → ∃ v', u_l = .loc ℓ v') := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · exact False.elim (hne rfl)
  · rw [Val.lookup_prepend] at hlook
    rw [Val.update_prepend] at hupd
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro v₁ v₂ rfl
      cases δ <;> simp [Val.lookup, Val.update] at hlook hupd
      · cases h : v₁.update vh' w₀ <;> simp [h] at hupd
        exact ⟨_, v₂, hupd.symm, Val.update_sizeof_eq hlook h hw₀⟩
      · cases h : v₂.update vh' w₀ <;> simp [h] at hupd
        exact ⟨v₁, _, hupd.symm, rfl⟩
    · rintro v τ₁ rfl
      cases δ <;> simp [Val.lookup, Val.update] at hlook hupd
      cases h : v.update vh' w₀ <;> simp [h] at hupd; exact ⟨_, hupd.symm⟩
    · rintro v τ₀' rfl
      cases δ <;> simp [Val.lookup, Val.update] at hlook hupd
      cases h : v.update vh' w₀ <;> simp [h] at hupd; exact ⟨_, hupd.symm⟩
    · rintro ℓ v rfl
      cases δ <;> simp [Val.lookup, Val.update] at hlook hupd
      cases h : v.update vh' w₀ <;> simp [h] at hupd; exact ⟨_, hupd.symm⟩
    · rintro ℓ rfl
      cases δ <;> simp [Val.lookup] at hlook
    · rintro ℓ rfl
      cases δ <;> simp [Val.lookup] at hlook
    · rintro ℓ v rfl
      cases δ <;> simp [Val.lookup, Val.update] at hlook hupd
      cases h : v.update vh' w₀ <;> simp [h] at hupd; exact ⟨_, hupd.symm⟩
    · rintro ℓ v rfl
      cases δ <;> simp [Val.lookup, Val.update] at hlook hupd
      cases h : v.update vh' w₀ <;> simp [h] at hupd; exact ⟨_, hupd.symm⟩

theorem State.lookup_of_update_loanMut
    {Ω_r Ω_l : State} {h_loan h : Hole} {ℓ₀ : Loan} {τ₀ : Ty} {w₀ u_r : Val}
    (hloan : Ω_r.lookup h_loan = some (.loanMut ℓ₀ τ₀))
    (hupd : Ω_r.update h_loan w₀ = some Ω_l)
    (hw₀ : w₀.sizeof = τ₀.sizeof)
    (hlook : Ω_r.lookup h = some u_r) :
    ∃ u_l, Ω_l.lookup h = some u_l ∧
      (h ≠ h_loan →
        (∀ v₁ v₂, u_r = .pair v₁ v₂ → ∃ v₁' v₂', u_l = .pair v₁' v₂' ∧ v₁'.sizeof = v₁.sizeof) ∧
        (∀ v τ₁, u_r = .left v τ₁ → ∃ v', u_l = .left v' τ₁) ∧
        (∀ v τ₀', u_r = .right v τ₀' → ∃ v', u_l = .right v' τ₀') ∧
        (∀ ℓ v, u_r = .borrowMut ℓ v → ∃ v', u_l = .borrowMut ℓ v') ∧
        (∀ ℓ, u_r = .borrowShr ℓ → u_l = .borrowShr ℓ) ∧
        (∀ ℓ, u_r = .ptr ℓ → u_l = .ptr ℓ) ∧
        (∀ ℓ v, u_r = .loanShr ℓ v → ∃ v', u_l = .loanShr ℓ v') ∧
        (∀ ℓ v, u_r = .loc ℓ v → ∃ v', u_l = .loc ℓ v')) := by
  rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ₀) hlook with ⟨vh, h_eq⟩ | hdisj
  · have hvh : u_r.lookup vh = some (.loanMut ℓ₀ τ₀) := by
      rw [← State.lookup_append hlook vh, ← h_eq, hloan]
    obtain ⟨u_l, hu_upd, hupd_h⟩ := State.update_append_inv hlook vh (h_eq ▸ hupd)
    refine ⟨u_l, State.lookup_of_update hupd_h, fun hne => ?_⟩
    exact Val.update_loanMut_shape hvh hu_upd hw₀ (by rintro rfl; exact hne h_eq.symm)
  · refine ⟨u_r, ?_, fun _ => ?_⟩
    · rw [State.lookup_of_update_disjoint hdisj hupd, hlook]
    · exact ⟨fun v₁ v₂ h => ⟨v₁, v₂, h, rfl⟩, fun v _ h => ⟨v, h⟩, fun v _ h => ⟨v, h⟩,
        fun _ v h => ⟨v, h⟩, fun _ h => h, fun _ h => h, fun _ v h => ⟨v, h⟩, fun _ v h => ⟨v, h⟩⟩

theorem ResolvePlace.of_update_loanMut
    {Ω_r Ω_l : State} {h_loan h : Hole} {ℓ₀ : Loan} {τ₀ : Ty} {w₀ : Val} {k : Cap} {p : Place}
    (hloan_rel : Ω_r.lookup h_loan = some (.loanMut ℓ₀ τ₀))
    (hupd_rel : Ω_r.update h_loan w₀ = some Ω_l)
    (hw₀ : w₀.sizeof = τ₀.sizeof)
    (hres : ResolvePlace .hlplPlus Ω_r k p h) :
    ResolvePlace .hlplPlus Ω_l k p h := by
  refine @ResolvePlace.rec .hlplPlus Ω_r
    (fun k p h _ => ResolvePlace .hlplPlus Ω_l k p h)
    (fun k p h _ => ResolvePlaceIn .hlplPlus Ω_l k p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom
    obtain ⟨v_x, hv_x⟩ := Option.isSome_iff_exists.mp hdom
    have hv_x' : Ω_r.lookup (.id (.var x)) = some v_x := hv_x
    obtain ⟨u_l, hlook_l, _⟩ := State.lookup_of_update_loanMut hloan_rel hupd_rel hw₀ hv_x'
    exact .base (Option.isSome_iff_exists.mpr ⟨u_l, hlook_l⟩)
  · intro k p h v₁ v₂ _ hlook ih
    obtain ⟨u_l, hlook_l, hshape⟩ := State.lookup_of_update_loanMut hloan_rel hupd_rel hw₀ hlook
    have hne := Hole.ne_of_lookup_ne hlook hloan_rel (by nofun)
    obtain ⟨v₁', v₂', rfl, _⟩ := (hshape hne).1 v₁ v₂ rfl
    exact .projPairFst ih hlook_l
  · intro k p h v₁ v₂ _ hlook hfst ih
    obtain ⟨u_l, hlook_l, hshape⟩ := State.lookup_of_update_loanMut hloan_rel hupd_rel hw₀ hlook
    have hne := Hole.ne_of_lookup_ne hlook hloan_rel (by nofun)
    obtain ⟨v₁', v₂', rfl, hv₁_size⟩ := (hshape hne).1 v₁ v₂ rfl
    exact .projPairSnd ih hlook_l (hv₁_size.trans hfst)
  · intro k p h v τ₁ _ hlook ih
    obtain ⟨u_l, hlook_l, hshape⟩ := State.lookup_of_update_loanMut hloan_rel hupd_rel hw₀ hlook
    have hne := Hole.ne_of_lookup_ne hlook hloan_rel (by nofun)
    obtain ⟨v', rfl⟩ := (hshape hne).2.1 v τ₁ rfl
    exact .projSumLeft ih hlook_l
  · intro k p h v τ₀' _ hlook ih
    obtain ⟨u_l, hlook_l, hshape⟩ := State.lookup_of_update_loanMut hloan_rel hupd_rel hw₀ hlook
    have hne := Hole.ne_of_lookup_ne hlook hloan_rel (by nofun)
    obtain ⟨v', rfl⟩ := (hshape hne).2.2.1 v τ₀' rfl
    exact .projSumRight ih hlook_l
  · intro k p h ℓ v hm hk _ hlook ih
    obtain ⟨u_l, hlook_l, hshape⟩ := State.lookup_of_update_loanMut hloan_rel hupd_rel hw₀ hlook
    have hne := Hole.ne_of_lookup_ne hlook hloan_rel (by nofun)
    obtain ⟨v', rfl⟩ := (hshape hne).2.2.2.1 ℓ v rfl
    exact .derefMutBorrow hm hk ih hlook_l
  · intro p h h_loan' ℓ v hm _ hlook hloan ih
    obtain ⟨u_l, hlook_l, hshape⟩ := State.lookup_of_update_loanMut hloan_rel hupd_rel hw₀ hlook
    obtain ⟨u_loan, hloan_l, hshape_loan⟩ := State.lookup_of_update_loanMut hloan_rel hupd_rel hw₀ hloan
    have hne := Hole.ne_of_lookup_ne hlook hloan_rel (by nofun)
    have hne_loan := Hole.ne_of_lookup_ne hloan hloan_rel (by nofun)
    have hu_l := (hshape hne).2.2.2.2.1 ℓ rfl
    obtain ⟨v', hu_loan⟩ := (hshape_loan hne_loan).2.2.2.2.2.2.1 ℓ v rfl
    subst hu_l hu_loan
    exact .derefSharedBorrow hm ih hlook_l hloan_l
  · intro k p h h_loc ℓ v hm hk _ hlook hloc ih
    obtain ⟨u_l, hlook_l, hshape⟩ := State.lookup_of_update_loanMut hloan_rel hupd_rel hw₀ hlook
    obtain ⟨u_loc, hloc_l, hshape_loc⟩ := State.lookup_of_update_loanMut hloan_rel hupd_rel hw₀ hloc
    have hne := Hole.ne_of_lookup_ne hlook hloan_rel (by nofun)
    have hne_loc := Hole.ne_of_lookup_ne hloc hloan_rel (by nofun)
    have hu_l := (hshape hne).2.2.2.2.2.1 ℓ rfl
    obtain ⟨v', hu_loc⟩ := (hshape_loc hne_loc).2.2.2.2.2.2.2 ℓ v rfl
    subst hu_l hu_loc
    exact .derefPtrLocVal hm hk ih hlook_l hloc_l
  · intro k p h h_loc ℓ v hm hk _ hlook hloc ih
    obtain ⟨u_l, hlook_l, hshape⟩ := State.lookup_of_update_loanMut hloan_rel hupd_rel hw₀ hlook
    obtain ⟨u_loc, hloc_l, hshape_loc⟩ := State.lookup_of_update_loanMut hloan_rel hupd_rel hw₀ hloc
    have hne := Hole.ne_of_lookup_ne hlook hloan_rel (by nofun)
    have hne_loc := Hole.ne_of_lookup_ne hloc hloan_rel (by nofun)
    have hu_l := (hshape hne).2.2.2.2.2.1 ℓ rfl
    obtain ⟨v', hu_loc⟩ := (hshape_loc hne_loc).2.2.2.2.2.2.2 ℓ v rfl
    subst hu_l hu_loc
    exact .derefPtrLoc hm hk ih hlook_l hloc_l
  · intro p h h_loan' ℓ v hm _ hlook hloan ih
    obtain ⟨u_l, hlook_l, hshape⟩ := State.lookup_of_update_loanMut hloan_rel hupd_rel hw₀ hlook
    obtain ⟨u_loan, hloan_l, hshape_loan⟩ := State.lookup_of_update_loanMut hloan_rel hupd_rel hw₀ hloan
    have hne := Hole.ne_of_lookup_ne hlook hloan_rel (by nofun)
    have hne_loan := Hole.ne_of_lookup_ne hloan hloan_rel (by nofun)
    have hu_l := (hshape hne).2.2.2.2.2.1 ℓ rfl
    obtain ⟨v', hu_loan⟩ := (hshape_loan hne_loan).2.2.2.2.2.2.1 ℓ v rfl
    subst hu_l hu_loan
    exact .derefPtrSharedLoan hm ih hlook_l hloan_l
  · intro k p h _ ih
    exact .sub ih
  · intro p h ℓ v hm _ hlook ih
    obtain ⟨u_l, hlook_l, hshape⟩ := State.lookup_of_update_loanMut hloan_rel hupd_rel hw₀ hlook
    have hne := Hole.ne_of_lookup_ne hlook hloan_rel (by nofun)
    obtain ⟨v', rfl⟩ := (hshape hne).2.2.2.2.2.2.1 ℓ v rfl
    exact .sharedLoan hm ih hlook_l
  · intro p h ℓ v hm _ hlook ih
    obtain ⟨u_l, hlook_l, hshape⟩ := State.lookup_of_update_loanMut hloan_rel hupd_rel hw₀ hlook
    have hne := Hole.ne_of_lookup_ne hlook hloan_rel (by nofun)
    obtain ⟨v', rfl⟩ := (hshape hne).2.2.2.2.2.2.2 ℓ v rfl
    exact .loc hm ih hlook_l

/-- Intermediate state after `h_bor` (with `.borrowMut ℓ₀ v₀`) has been moved out of `Ω_r`:
    `h_loan` still holds `.loanMut ℓ₀ τ₀` in `Ω_r` and `.loc ℓ₀ v₀` in `Ω_l`, and `ℓ₀` is fresh
    everywhere else in `Ω_r`. -/
def LoanMutToLocState (ℓ₀ : Loan) (v₀ : Val) (h_loan : Hole) (Ω_l Ω_r : State) : Prop :=
  ∃ τ₀ Ω_clear,
    Ω_r.lookup h_loan = some (.loanMut ℓ₀ τ₀) ∧
    v₀.sizeof = τ₀.sizeof ∧
    h_loan.insideSharedValue = Bool.false ∧
    Ω_r.update h_loan .bot = some Ω_clear ∧
    Ω_clear.FreshLoan ℓ₀ ∧
    v₀.containsLoan ℓ₀ = Bool.false ∧
    Ω_r.update h_loan (.loc ℓ₀ v₀) = some Ω_l

theorem EvalOp.loanMutToLocState_preserves
    {Ω_l Ω_r Ω'_r : State} {h_loan : Hole} {ℓ₀ : Loan} {v₀ v_r : Val} {op : Operand}
    (hstate : LoanMutToLocState ℓ₀ v₀ h_loan Ω_l Ω_r)
    (heval : EvalOp .hlplPlus Ω_r op v_r Ω'_r) :
    ∃ Ω'_l,
      EvalOp .hlplPlus Ω_l op v_r Ω'_l ∧
      v_r.containsLoan ℓ₀ = Bool.false ∧
      LoanMutToLocState ℓ₀ v₀ h_loan Ω'_l Ω'_r := by
  induction heval generalizing Ω_l with
  | @move Ω_a Ω_b p h v hres hlook hvalid hupd hsize =>
    rcases hstate with ⟨τ₀, Ω_clear, hloan_rel, hsize_rel, hnotInShr, hclear_rel, hnoLoanCtx, hnoLoanVal, hupd_rel⟩
    have hres_l := ResolvePlace.of_update_loanMut hloan_rel hupd_rel hsize_rel hres
    have hdisj : h_loan.Disjoint h := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan_rel (Val.isAtomic_loanMut ℓ₀) hlook with ⟨vh, h_eq⟩ | hdisj
      · have hvh : v.lookup vh = some (.loanMut ℓ₀ τ₀) := by
          rw [← State.lookup_append hlook vh, ← h_eq, hloan_rel]
        have hm := Val.lookup_canMoveHLPLPlus hvalid hvh
        simp [Val.canMoveHLPLPlus] at hm
      · exact hdisj
    have hlook_l : Ω_l.lookup h = some v := by
      rw [State.lookup_of_update_disjoint hdisj hupd_rel, hlook]
    have hlook_clear : Ω_clear.lookup h = some v := by
      rw [State.lookup_of_update_disjoint hdisj hclear_rel, hlook]
    have hv_noLoan : v.containsLoan ℓ₀ = Bool.false :=
      State.lookup_not_containsLoan hnoLoanCtx hlook_clear
    obtain ⟨Ω'_l, hupd_l, hupd'_rel⟩ := State.update_comm_of_disjoint hdisj hupd_rel hupd
    obtain ⟨Ω'_clear, hupd_clear, hclear'_rel⟩ := State.update_comm_of_disjoint hdisj hclear_rel hupd
    have hloan'_rel : Ω_b.lookup h_loan = some (.loanMut ℓ₀ τ₀) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd, hloan_rel]
    have hnoLoanCtx' : Ω'_clear.FreshLoan ℓ₀ :=
      State.update_freshLoan hnoLoanCtx rfl hupd_clear
    exact ⟨Ω'_l, .move hres_l hlook_l hvalid hupd_l hsize, hv_noLoan,
      ⟨τ₀, Ω'_clear, hloan'_rel, hsize_rel, hnotInShr, hclear'_rel, hnoLoanCtx', hnoLoanVal, hupd'_rel⟩⟩
  | @copy Ω_a p v v' hread hcopy =>
    rcases hstate with ⟨τ₀, Ω_clear, hloan_rel, hsize_rel, hnotInShr, hclear_rel, hnoLoanCtx, hnoLoanVal, hupd_rel⟩
    cases hread with | @mk h hres hlook hsize =>
    have hres_l := ResolvePlace.of_update_loanMut hloan_rel hupd_rel hsize_rel hres
    have hdisj : h_loan.Disjoint h := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan_rel (Val.isAtomic_loanMut ℓ₀) hlook with ⟨vh, h_eq⟩ | hdisj
      · have hvh : v.lookup vh = some (.loanMut ℓ₀ τ₀) := by
          rw [← State.lookup_append hlook vh, ← h_eq, hloan_rel]
        have hnone := Val.copy_eq_none_of_lookup hvh rfl
        rw [CopyVal.iff_copy, hnone] at hcopy
        contradiction
      · exact hdisj
    have hlook_l : Ω_l.lookup h = some v := by
      rw [State.lookup_of_update_disjoint hdisj hupd_rel, hlook]
    have hlook_clear : Ω_clear.lookup h = some v := by
      rw [State.lookup_of_update_disjoint hdisj hclear_rel, hlook]
    have hv'_noLoan : v'.containsLoan ℓ₀ = Bool.false :=
      hcopy.containsLoan_false (State.lookup_not_containsLoan hnoLoanCtx hlook_clear)
    exact ⟨Ω_l, .copy ⟨hres_l, hlook_l, hsize⟩ hcopy, hv'_noLoan,
      ⟨τ₀, Ω_clear, hloan_rel, hsize_rel, hnotInShr, hclear_rel, hnoLoanCtx, hnoLoanVal, hupd_rel⟩⟩
  | const l =>
    exact ⟨Ω_l, .const l, rfl, hstate⟩
  | sumLeft _ ih =>
    obtain ⟨Ω'_l, heval_l, hnoLoan, hstate'⟩ := ih hstate
    exact ⟨Ω'_l, .sumLeft heval_l, hnoLoan, hstate'⟩
  | sumRight _ ih =>
    obtain ⟨Ω'_l, heval_l, hnoLoan, hstate'⟩ := ih hstate
    exact ⟨Ω'_l, .sumRight heval_l, hnoLoan, hstate'⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨Ω₁_l, heval₀_l, hnoLoan₀, hstate₁⟩ := ih₀ hstate
    obtain ⟨Ω₂_l, heval₁_l, hnoLoan₁, hstate₂⟩ := ih₁ hstate₁
    exact ⟨Ω₂_l, .pair heval₀_l heval₁_l, by simp [Val.containsLoan, hnoLoan₀, hnoLoan₁], hstate₂⟩

/-- Value refinement when the unique mutable borrow `.borrowMut ℓ₀ v₀` has been moved into `v_r`
    (and replaced by `.ptr ℓ₀` in `v_l`). -/
def InFlightMutBorVal (ℓ₀ : Loan) (v₀ v_l v_r : Val) : Prop :=
  ∃ vh_bor v_clear,
    v_r.lookup vh_bor = some (.borrowMut ℓ₀ v₀) ∧
    v_r.update vh_bor (.ptr ℓ₀) = some v_l ∧
    v_r.update vh_bor .bot = some v_clear ∧
    v_clear.containsLoan ℓ₀ = Bool.false

theorem State.set_idem (Ω : State) (id : Ident) (v₁ v₂ : Val) :
    (Ω.set id v₁).set id v₂ = Ω.set id v₂ := by
  ext id'
  simp only [State.set_apply]
  split <;> rfl

namespace InFlightMutBorVal

theorem left {ℓ₀ : Loan} {v₀ v_l v_r : Val} {τ₁ : Ty} (h : InFlightMutBorVal ℓ₀ v₀ v_l v_r) :
    InFlightMutBorVal ℓ₀ v₀ (.left v_l τ₁) (.left v_r τ₁) := by
  rcases h with ⟨vh_bor, v_clear, hlook, hupd_l, hupd_c, hno⟩
  refine ⟨Hole.ValHole.prepend .left vh_bor, .left v_clear τ₁, ?_, ?_, ?_, hno⟩
  · rw [Val.lookup_prepend]; exact hlook
  · rw [Val.update_prepend]; simp [Val.lookup, Val.update, hupd_l]
  · rw [Val.update_prepend]; simp [Val.lookup, Val.update, hupd_c]

theorem right {ℓ₀ : Loan} {v₀ v_l v_r : Val} {τ₀ : Ty} (h : InFlightMutBorVal ℓ₀ v₀ v_l v_r) :
    InFlightMutBorVal ℓ₀ v₀ (.right v_l τ₀) (.right v_r τ₀) := by
  rcases h with ⟨vh_bor, v_clear, hlook, hupd_l, hupd_c, hno⟩
  refine ⟨Hole.ValHole.prepend .right vh_bor, .right v_clear τ₀, ?_, ?_, ?_, hno⟩
  · rw [Val.lookup_prepend]; exact hlook
  · rw [Val.update_prepend]; simp [Val.lookup, Val.update, hupd_l]
  · rw [Val.update_prepend]; simp [Val.lookup, Val.update, hupd_c]

theorem pair_left {ℓ₀ : Loan} {v₀ v₀_l v₀_r v₁ : Val}
    (h₀ : InFlightMutBorVal ℓ₀ v₀ v₀_l v₀_r) (hno₁ : v₁.containsLoan ℓ₀ = Bool.false) :
    InFlightMutBorVal ℓ₀ v₀ (.pair v₀_l v₁) (.pair v₀_r v₁) := by
  rcases h₀ with ⟨vh_bor, v_clear, hlook, hupd_l, hupd_c, hno₀⟩
  refine ⟨Hole.ValHole.prepend .fst vh_bor, .pair v_clear v₁, ?_, ?_, ?_, ?_⟩
  · rw [Val.lookup_prepend]; exact hlook
  · rw [Val.update_prepend]; simp [Val.lookup, Val.update, hupd_l]
  · rw [Val.update_prepend]; simp [Val.lookup, Val.update, hupd_c]
  · simp [Val.containsLoan, hno₀, hno₁]

theorem pair_right {ℓ₀ : Loan} {v₀ v₀_r v₁_l v₁_r : Val}
    (hno₀ : v₀_r.containsLoan ℓ₀ = Bool.false) (h₁ : InFlightMutBorVal ℓ₀ v₀ v₁_l v₁_r) :
    InFlightMutBorVal ℓ₀ v₀ (.pair v₀_r v₁_l) (.pair v₀_r v₁_r) := by
  rcases h₁ with ⟨vh_bor, v_clear, hlook, hupd_l, hupd_c, hno₁⟩
  refine ⟨Hole.ValHole.prepend .snd vh_bor, .pair v₀_r v_clear, ?_, ?_, ?_, ?_⟩
  · rw [Val.lookup_prepend]; exact hlook
  · rw [Val.update_prepend]; simp [Val.lookup, Val.update, hupd_l]
  · rw [Val.update_prepend]; simp [Val.lookup, Val.update, hupd_c]
  · simp [Val.containsLoan, hno₀, hno₁]

theorem not_lit {ℓ₀ : Loan} {v₀ v_l : Val} {l : Lit} :
    ¬ InFlightMutBorVal ℓ₀ v₀ v_l (.lit l) := by
  rintro ⟨vh_bor, _, hlook, _, _, _⟩
  obtain ⟨rfl, h⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook
  cases h

theorem valStateRel_of_loanMutToLocState
    {ℓ₀ : Loan} {v₀ v_l v_r : Val} {h_loan : Hole} {Ω_l Ω_r : State}
    (hval : InFlightMutBorVal ℓ₀ v₀ v_l v_r)
    (hstate : LoanMutToLocState ℓ₀ v₀ h_loan Ω_l Ω_r) :
    ValStateRel v_l Ω_l v_r Ω_r := by
  rcases hval with ⟨vh_bor, v_clear, hvh_bor, hv_l_upd, hv_c_upd, hv_c_no⟩
  rcases hstate with ⟨τ₀, Ω_clear, hloan_rel, hsize_rel, hnotInShr, hclear_rel, hnoLoanCtx, hnoLoanVal, hupd_rel⟩
  refine ⟨fun u hu_r => (State.update_eq_none_iff hloan_rel hupd_rel (.unnamed u)).mpr hu_r,
    fun u _ hu_r => ?_⟩
  have hne_loan : h_loan.base ≠ .unnamed u := by
    intro heq
    obtain ⟨w, hw⟩ := Ω_r.lookup_base_isSome hloan_rel
    rw [heq, hu_r] at hw; contradiction
  let h_bor : Hole := (Hole.id (.unnamed u)).append vh_bor
  have hroot_r : (Ω_r.set (.unnamed u) v_r).lookup (.id (.unnamed u)) = some v_r := by
    change (Ω_r.set (.unnamed u) v_r) (.unnamed u) = some v_r
    exact Ω_r.set_self (.unnamed u) v_r
  have hbor' : (Ω_r.set (.unnamed u) v_r).lookup h_bor = some (.borrowMut ℓ₀ v₀) := by
    rw [State.lookup_append hroot_r vh_bor, hvh_bor]
  have hloan' : (Ω_r.set (.unnamed u) v_r).lookup h_loan = some (.loanMut ℓ₀ τ₀) := by
    rw [Ω_r.lookup_set_ne_base v_r hne_loan, hloan_rel]
  have hclear₁' : (Ω_r.set (.unnamed u) v_r).update h_bor .bot = some (Ω_r.set (.unnamed u) v_clear) := by
    rw [State.update_append hroot_r vh_bor hv_c_upd]
    change some ((Ω_r.set (.unnamed u) v_r).set (.unnamed u) v_clear) = some (Ω_r.set (.unnamed u) v_clear)
    rw [State.set_idem]
  have hclear₂' : (Ω_r.set (.unnamed u) v_clear).update h_loan .bot = some (Ω_clear.set (.unnamed u) v_clear) := by
    rw [Ω_r.update_set_ne_base v_clear .bot hne_loan, hclear_rel]; rfl
  have hnoLoanCtx' : (Ω_clear.set (.unnamed u) v_clear).FreshLoan ℓ₀ :=
    Ω_clear.set_freshLoan hnoLoanCtx (.unnamed u) hv_c_no
  have hupd₁' : (Ω_r.set (.unnamed u) v_r).update h_bor (.ptr ℓ₀) = some (Ω_r.set (.unnamed u) v_l) := by
    rw [State.update_append hroot_r vh_bor hv_l_upd]
    change some ((Ω_r.set (.unnamed u) v_r).set (.unnamed u) v_l) = some (Ω_r.set (.unnamed u) v_l)
    rw [State.set_idem]
  have hupd₂' : (Ω_r.set (.unnamed u) v_l).update h_loan (.loc ℓ₀ v₀) = some (Ω_l.set (.unnamed u) v_l) := by
    rw [Ω_r.update_set_ne_base v_l (.loc ℓ₀ v₀) hne_loan, hupd_rel]; rfl
  exact StateRel.mutBorrowToPtr hloan' hbor' hnotInShr hclear₁' hclear₂' hnoLoanCtx' hnoLoanVal hupd₁' hupd₂' hsize_rel

end InFlightMutBorVal

theorem ValMutBorToPtr.canMoveHLPLPlus {ℓ₀ : Loan} {v₀ v_l v_r : Val}
    (hrel : ValMutBorToPtr ℓ₀ v₀ v_l v_r) (hvalid : v_r.canMoveHLPLPlus = Bool.true) :
    v_l.canMoveHLPLPlus = Bool.true := by
  induction hrel with
  | refl _ => exact hvalid
  | borrowMutToPtr => rfl
  | loanMutToLoc _ | loanShr _ _ | loc _ _ =>
    simp [Val.canMoveHLPLPlus] at hvalid
  | left _ ih | right _ ih | borrowMut _ _ ih =>
    simpa [Val.canMoveHLPLPlus] using ih hvalid
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.canMoveHLPLPlus, Bool.and_eq_true] at hvalid ⊢
    exact ⟨ih₀ hvalid.1, ih₁ hvalid.2⟩

theorem StateRel.mutBorrowToPtr_not_containsLoan_of_not_isPrefixOf
    {Ω_r Ω₁ Ω₂ : State} {h_loan h_bor h : Hole} {ℓ₀ : Loan} {τ₀ : Ty} {v₀ u : Val}
    (hloan_rel : Ω_r.lookup h_loan = some (.loanMut ℓ₀ τ₀))
    (hbor_rel : Ω_r.lookup h_bor = some (.borrowMut ℓ₀ v₀))
    (hclear₁ : Ω_r.update h_bor .bot = some Ω₁)
    (hclear₂ : Ω₁.update h_loan .bot = some Ω₂)
    (hnoLoanCtx : Ω₂.FreshLoan ℓ₀)
    (hnoLoanVal : v₀.containsLoan ℓ₀ = Bool.false)
    (hlook : Ω_r.lookup h = some u)
    (hnot_pref_bor : ¬ h.IsPrefixOf h_bor)
    (hnot_pref_loan : ¬ h.IsPrefixOf h_loan) :
    u.containsLoan ℓ₀ = Bool.false := by
  have hdisj_loan : h_loan.Disjoint h := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan_rel (Val.isAtomic_loanMut ℓ₀) hlook with ⟨vh, h_eq⟩ | hdisj
    · exact False.elim (hnot_pref_loan (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩))
    · exact hdisj
  have hunary_bor : ∀ δ, δ ≠ .borrowMut → (Val.borrowMut ℓ₀ v₀).lookup (.step .here δ) = none := by
    intro δ hne; cases δ <;> try rfl
    exact False.elim (hne rfl)
  rcases Hole.trichotomy_of_lookup_unary hbor_rel hunary_bor hlook with ⟨vh, h_eq⟩ | ⟨vh, rfl⟩ | hdisj_bor
  · exact False.elim (hnot_pref_bor (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩))
  · have hlook_step : Ω_r.lookup (h_bor.step .borrowMut) = some v₀ := by
      simp [State.lookup, hbor_rel]
    have hv₀_u : v₀.lookup vh = some u := by
      rw [← State.lookup_append hlook_step vh]; exact hlook
    exact Val.lookup_not_containsLoan hnoLoanVal hv₀_u
  · have hlook₂ : Ω₂.lookup h = some u := by
      rw [State.lookup_of_update_disjoint hdisj_loan hclear₂,
          State.lookup_of_update_disjoint hdisj_bor hclear₁, hlook]
    exact State.lookup_not_containsLoan hnoLoanCtx hlook₂

/-- State relation predicate for `StateRel.mutBorrowToPtr`. -/
def MutBorrowToPtrState (ℓ₀ : Loan) (h_loan h_bor : Hole) (Ω_l Ω_r : State) : Prop :=
  ∃ τ₀ v₀ Ω₁ Ω₂ Ω₃,
    Ω_r.lookup h_loan = some (.loanMut ℓ₀ τ₀) ∧
    v₀.sizeof = τ₀.sizeof ∧
    Ω_r.lookup h_bor = some (.borrowMut ℓ₀ v₀) ∧
    h_loan.insideSharedValue = Bool.false ∧
    Ω_r.update h_bor .bot = some Ω₁ ∧
    Ω₁.update h_loan .bot = some Ω₂ ∧
    Ω₂.FreshLoan ℓ₀ ∧
    v₀.containsLoan ℓ₀ = Bool.false ∧
    Ω_r.update h_bor (.ptr ℓ₀) = some Ω₃ ∧
    Ω₃.update h_loan (.loc ℓ₀ v₀) = some Ω_l

theorem MutBorrowToPtrState.stateRel {ℓ₀ : Loan} {h_loan h_bor : Hole} {Ω_l Ω_r : State}
    (h : MutBorrowToPtrState ℓ₀ h_loan h_bor Ω_l Ω_r) :
    StateRel Ω_l Ω_r := by
  rcases h with ⟨τ₀, v₀, Ω₁, Ω₂, Ω₃, hloan, hsize, hbor, hnotInShr, hclear₁, hclear₂, hnoLoanCtx, hnoLoanVal, hupd₁, hupd₂⟩
  exact .mutBorrowToPtr hloan hbor hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize

theorem EvalOp.mutBorrowToPtr_preserves
    {Ω_l Ω_r Ω'_r : State} {h_loan h_bor : Hole} {ℓ₀ : Loan} {v_r : Val} {op : Operand}
    (hstate : MutBorrowToPtrState ℓ₀ h_loan h_bor Ω_l Ω_r)
    (heval : EvalOp .hlplPlus Ω_r op v_r Ω'_r) :
    ∃ v_l Ω'_l,
      EvalOp .hlplPlus Ω_l op v_l Ω'_l ∧
      ((v_l = v_r ∧ v_r.containsLoan ℓ₀ = Bool.false ∧
          MutBorrowToPtrState ℓ₀ h_loan h_bor Ω'_l Ω'_r) ∨
        ∃ v₀, InFlightMutBorVal ℓ₀ v₀ v_l v_r ∧
          LoanMutToLocState ℓ₀ v₀ h_loan Ω'_l Ω'_r) := by
  induction heval generalizing Ω_l with
  | @move Ω_a Ω_b p h v hres hlook hvalid hupd hsize =>
    rcases hstate with ⟨τ₀, v₀, Ω₁, Ω₂, Ω₃, hloan_rel, hsize_rel, hbor_rel, hnotInShr, hclear₁, hclear₂, hnoLoanCtx, hnoLoanVal, hupd₁, hupd₂⟩
    have hres_l := ResolvePlace.mutBorrowToPtr
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize_rel hres
    have hnot_pref_loan : ¬ h.IsPrefixOf h_loan := by
      intro hp
      obtain ⟨vh, h_eq⟩ := Hole.isPrefixOf_iff_append.mp hp
      have hvh : v.lookup vh = some (.loanMut ℓ₀ τ₀) := by
        rw [← State.lookup_append hlook vh, ← h_eq, hloan_rel]
      have hm := Val.lookup_canMoveHLPLPlus hvalid hvh
      simp [Val.canMoveHLPLPlus] at hm
    by_cases hp_bor : h.IsPrefixOf h_bor
    · have hdisj_loan : h_loan.Disjoint h := by
        rcases Hole.trichotomy_of_lookup_isAtomic hloan_rel (Val.isAtomic_loanMut ℓ₀) hlook with ⟨vh, h_eq⟩ | hdisj
        · exact False.elim (hnot_pref_loan (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩))
        · exact hdisj
      have hmove : h.moveMutBorAt h_bor h_loan = h :=
        Hole.moveMutBorAt_eq_self_of_not_step_isPrefixOf
          (Hole.not_step_isPrefixOf_of_isPrefixOf .borrowMut hp_bor)
      rw [hmove] at hres_l
      obtain ⟨vh_bor, h_bor_eq⟩ := Hole.isPrefixOf_iff_append.mp hp_bor
      have hvh_bor : v.lookup vh_bor = some (.borrowMut ℓ₀ v₀) := by
        rw [← State.lookup_append hlook vh_bor, ← h_bor_eq, hbor_rel]
      obtain ⟨v_l, hv_l_upd, hupd₃_h⟩ := State.update_append_inv hlook vh_bor (h_bor_eq ▸ hupd₁)
      obtain ⟨v_clear, hv_c_upd, hclear₁_h⟩ := State.update_append_inv hlook vh_bor (h_bor_eq ▸ hclear₁)
      have hlook_l : Ω_l.lookup h = some v_l := by
        rw [State.lookup_of_update_disjoint hdisj_loan hupd₂, State.lookup_of_update hupd₃_h]
      have hrel_v : ValMutBorToPtr ℓ₀ v₀ v_l v :=
        ValMutBorToPtr.of_update_rel hvh_bor hv_l_upd .borrowMutToPtr
      have hvalid_l : v_l.canMove .hlplPlus = Bool.true :=
        hrel_v.canMoveHLPLPlus hvalid
      have hsize_l : v_l.sizeof = p.ty.sizeof :=
        hrel_v.sizeof_eq.trans hsize
      have hupd₃_bot : Ω₃.update h (.bot p.ty) = some Ω_b := by
        rw [State.update_idem hupd₃_h, hupd]
      obtain ⟨Ω'_l, hupd_l, hupd'_rel⟩ := State.update_comm_of_disjoint hdisj_loan hupd₂ hupd₃_bot
      have hlook₂_h : Ω₂.lookup h = some v_clear := by
        rw [State.lookup_of_update_disjoint hdisj_loan hclear₂, State.lookup_of_update hclear₁_h]
      have hv_c_noLoan : v_clear.containsLoan ℓ₀ = Bool.false :=
        State.lookup_not_containsLoan hnoLoanCtx hlook₂_h
      have hclear₁_bot : Ω₁.update h (.bot p.ty) = some Ω_b := by
        rw [State.update_idem hclear₁_h, hupd]
      obtain ⟨Ω'_clear, hupd₂_bot, hclear'_rel⟩ := State.update_comm_of_disjoint hdisj_loan hclear₂ hclear₁_bot
      have hnoLoanCtx' : Ω'_clear.FreshLoan ℓ₀ :=
        State.update_freshLoan hnoLoanCtx rfl hupd₂_bot
      have hloan'_rel : Ω_b.lookup h_loan = some (.loanMut ℓ₀ τ₀) := by
        rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd, hloan_rel]
      exact ⟨v_l, Ω'_l, .move hres_l hlook_l hvalid_l hupd_l hsize_l,
        Or.inr ⟨v₀, ⟨vh_bor, v_clear, hvh_bor, hv_l_upd, hv_c_upd, hv_c_noLoan⟩,
          ⟨τ₀, Ω'_clear, hloan'_rel, hsize_rel, hnotInShr, hclear'_rel, hnoLoanCtx', hnoLoanVal, hupd'_rel⟩⟩⟩
    · obtain ⟨hlook_l, hcomm⟩ := StateRel.mutBorrowToPtr_of_not_isPrefixOf
        hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hlook hp_bor hnot_pref_loan
      obtain ⟨v₀', Ω'₁, Ω'₂, Ω'₃, Ω'_l, hupd_l, hloan'_rel, hbor'_rel, hclear'₁, hclear'₂, hnoLoanCtx', hnoLoanVal', hupd'₁, hupd'₂, hlast⟩ :=
        hcomm hupd rfl
      have hsize'_rel : v₀'.sizeof = τ₀.sizeof :=
        (hlast hsize_rel (by simp [Val.sizeof]; exact hsize.symm)).1
      have hv_noLoan := StateRel.mutBorrowToPtr_not_containsLoan_of_not_isPrefixOf
        hloan_rel hbor_rel hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hlook hp_bor hnot_pref_loan
      exact ⟨v, Ω'_l, .move hres_l hlook_l hvalid hupd_l hsize,
        Or.inl ⟨rfl, hv_noLoan, ⟨τ₀, v₀', Ω'₁, Ω'₂, Ω'₃, hloan'_rel, hsize'_rel, hbor'_rel, hnotInShr, hclear'₁, hclear'₂, hnoLoanCtx', hnoLoanVal', hupd'₁, hupd'₂⟩⟩⟩
  | @copy Ω_a p v v' hread hcopy =>
    rcases hstate with ⟨τ₀, v₀, Ω₁, Ω₂, Ω₃, hloan_rel, hsize_rel, hbor_rel, hnotInShr, hclear₁, hclear₂, hnoLoanCtx, hnoLoanVal, hupd₁, hupd₂⟩
    cases hread with | @mk h hres hlook hsize =>
    have hres_l := ResolvePlace.mutBorrowToPtr
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize_rel hres
    have hnot_pref_bor : ¬ h.IsPrefixOf h_bor := by
      intro hp
      obtain ⟨vh, h_eq⟩ := Hole.isPrefixOf_iff_append.mp hp
      have hvh : v.lookup vh = some (.borrowMut ℓ₀ v₀) := by
        rw [← State.lookup_append hlook vh, ← h_eq, hbor_rel]
      have hnone := Val.copy_eq_none_of_lookup hvh rfl
      rw [CopyVal.iff_copy, hnone] at hcopy
      contradiction
    have hnot_pref_loan : ¬ h.IsPrefixOf h_loan := by
      intro hp
      obtain ⟨vh, h_eq⟩ := Hole.isPrefixOf_iff_append.mp hp
      have hvh : v.lookup vh = some (.loanMut ℓ₀ τ₀) := by
        rw [← State.lookup_append hlook vh, ← h_eq, hloan_rel]
      have hnone := Val.copy_eq_none_of_lookup hvh rfl
      rw [CopyVal.iff_copy, hnone] at hcopy
      contradiction
    obtain ⟨hlook_l, _⟩ := StateRel.mutBorrowToPtr_of_not_isPrefixOf
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hlook hnot_pref_bor hnot_pref_loan
    have hv_noLoan := StateRel.mutBorrowToPtr_not_containsLoan_of_not_isPrefixOf
      hloan_rel hbor_rel hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hlook hnot_pref_bor hnot_pref_loan
    exact ⟨v', Ω_l, .copy ⟨hres_l, hlook_l, hsize⟩ hcopy,
      Or.inl ⟨rfl, hcopy.containsLoan_false hv_noLoan,
        ⟨τ₀, v₀, Ω₁, Ω₂, Ω₃, hloan_rel, hsize_rel, hbor_rel, hnotInShr, hclear₁, hclear₂, hnoLoanCtx, hnoLoanVal, hupd₁, hupd₂⟩⟩⟩
  | const l =>
    exact ⟨.lit l, Ω_l, .const l, Or.inl ⟨rfl, rfl, hstate⟩⟩
  | sumLeft _ ih =>
    obtain ⟨v_l, Ω'_l, heval_l, hbranch⟩ := ih hstate
    rcases hbranch with ⟨rfl, hnoLoan, hstate'⟩ | ⟨v₀, hinFlight, hstate'⟩
    · exact ⟨.left v_l _, Ω'_l, .sumLeft heval_l, Or.inl ⟨rfl, hnoLoan, hstate'⟩⟩
    · exact ⟨.left v_l _, Ω'_l, .sumLeft heval_l, Or.inr ⟨v₀, hinFlight.left, hstate'⟩⟩
  | sumRight _ ih =>
    obtain ⟨v_l, Ω'_l, heval_l, hbranch⟩ := ih hstate
    rcases hbranch with ⟨rfl, hnoLoan, hstate'⟩ | ⟨v₀, hinFlight, hstate'⟩
    · exact ⟨.right v_l _, Ω'_l, .sumRight heval_l, Or.inl ⟨rfl, hnoLoan, hstate'⟩⟩
    · exact ⟨.right v_l _, Ω'_l, .sumRight heval_l, Or.inr ⟨v₀, hinFlight.right, hstate'⟩⟩
  | pair h₀ h₁ ih₀ ih₁ =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hbranch₀⟩ := ih₀ hstate
    rcases hbranch₀ with ⟨rfl, hnoLoan₀, hstate₁⟩ | ⟨v₀, hinFlight₀, hstate₁⟩
    · obtain ⟨v₁_l, Ω₂_l, heval₁_l, hbranch₁⟩ := ih₁ hstate₁
      rcases hbranch₁ with ⟨rfl, hnoLoan₁, hstate₂⟩ | ⟨v₀, hinFlight₁, hstate₂⟩
      · exact ⟨.pair v₀_l v₁_l, Ω₂_l, .pair heval₀_l heval₁_l,
          Or.inl ⟨rfl, by simp [Val.containsLoan, hnoLoan₀, hnoLoan₁], hstate₂⟩⟩
      · exact ⟨.pair v₀_l v₁_l, Ω₂_l, .pair heval₀_l heval₁_l,
          Or.inr ⟨v₀, hinFlight₁.pair_right hnoLoan₀, hstate₂⟩⟩
    · obtain ⟨Ω₂_l, heval₁_l, hnoLoan₁, hstate₂⟩ := h₁.loanMutToLocState_preserves hstate₁
      exact ⟨.pair v₀_l _, Ω₂_l, .pair heval₀_l heval₁_l,
        Or.inr ⟨v₀, hinFlight₀.pair_left hnoLoan₁, hstate₂⟩⟩

/-! ## `EvalOp.preserves_rel`: `EvalOp` Preserves `StateRel` / `ValStateRel` -/

theorem EvalOp.preserves_rel
    {Ω_l Ω_r Ω'_r : State} {op : Operand} {v_r : Val}
    (hrel : StateRel Ω_l Ω_r)
    (heval : EvalOp .hlplPlus Ω_r op v_r Ω'_r) :
    ∃ v_l Ω'_l,
      EvalOp .hlplPlus Ω_l op v_l Ω'_l ∧
      ValStateRel v_l Ω'_l v_r Ω'_r ∧
      (∀ l : Lit, v_r = .lit l → v_l = .lit l ∧ StateRel Ω'_l Ω'_r) := by
  induction hrel generalizing v_r Ω'_r with
  | refl _ =>
    exact ⟨v_r, Ω'_r, heval, ⟨fun _ h => h, fun _ _ _ => .refl _⟩, fun _ h => ⟨h, .refl _⟩⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨v_m, Ω'_m, heval_m, hval_mr, hlit_mr⟩ := ih₂ heval
    obtain ⟨v_l, Ω'_l, heval_l, hval_lm, hlit_lm⟩ := ih₁ heval_m
    refine ⟨v_l, Ω'_l, heval_l, hval_lm.trans hval_mr, fun l hr => ?_⟩
    obtain ⟨hm, hrel_mr⟩ := hlit_mr l hr
    obtain ⟨hl, hrel_lm⟩ := hlit_lm l hm
    exact ⟨hl, .trans hrel_lm hrel_mr⟩
  | @sharedReservedToPtr _ _ h_bor ℓ₀ v_bor hbor_rel hv_bor hupd_rel =>
    obtain ⟨v_l, Ω'_l, heval_l, hrel_v, hstate'⟩ :=
      heval.sharedReservedToPtr_preserves (Or.inr ⟨v_bor, hbor_rel, hv_bor, hupd_rel⟩)
    have hstate'_rel : StateRel Ω'_l Ω'_r := by
      rcases hstate' with rfl | ⟨v_bor', hbor', hv', hupd'⟩
      · exact .refl _
      · exact .sharedReservedToPtr hbor' hv' hupd'
    refine ⟨v_l, Ω'_l, heval_l, ⟨fun _ hu_r => hstate'_rel.eq_none_of_eq_none hu_r, fun u _ hu_r => ?_⟩,
      fun l hr => ?_⟩
    · have hrel_set₁ : StateRel (Ω'_l.set (.unnamed u) v_l) (Ω'_r.set (.unnamed u) v_l) := by
        rcases hstate' with rfl | ⟨v_bor', hbor', hv', hupd'⟩
        · exact .refl _
        · have hne : h_bor.base ≠ .unnamed u := by
            intro heq
            obtain ⟨w, hw⟩ := Ω'_r.lookup_base_isSome hbor'
            rw [heq, hu_r] at hw; contradiction
          have hbor'' : (Ω'_r.set (.unnamed u) v_l).lookup h_bor = some v_bor' := by
            rw [Ω'_r.lookup_set_ne_base v_l hne, hbor']
          have hupd'' : (Ω'_r.set (.unnamed u) v_l).update h_bor (.ptr ℓ₀) = some (Ω'_l.set (.unnamed u) v_l) := by
            rw [Ω'_r.update_set_ne_base v_l (.ptr ℓ₀) hne, hupd']; rfl
          exact .sharedReservedToPtr hbor'' hv' hupd''
      have hlook_u : (Ω'_r.set (.unnamed u) v_r).lookup (.id (.unnamed u)) = some v_r := by
        change (Ω'_r.set (.unnamed u) v_r) (.unnamed u) = some v_r
        exact Ω'_r.set_self (.unnamed u) v_r
      have hupd_u : (Ω'_r.set (.unnamed u) v_r).update (.id (.unnamed u)) v_l =
          some (Ω'_r.set (.unnamed u) v_l) := by
        change some ((Ω'_r.set (.unnamed u) v_r).set (.unnamed u) v_l) = some (Ω'_r.set (.unnamed u) v_l)
        rw [State.set_idem]
      exact .trans hrel_set₁ (hrel_v.stateRel_of_update hlook_u hupd_u)
    · subst hr
      cases hrel_v
      exact ⟨rfl, hstate'_rel⟩
  | @mutBorrowToPtr _ _ Ω₁ Ω₂ Ω₃ h_loan h_bor ℓ₀ τ₀ v₀ hloan hbor hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize =>
    obtain ⟨v_l, Ω'_l, heval_l, hbranch⟩ :=
      heval.mutBorrowToPtr_preserves ⟨τ₀, v₀, Ω₁, Ω₂, Ω₃, hloan, hsize, hbor, hnotInShr, hclear₁, hclear₂, hnoLoanCtx, hnoLoanVal, hupd₁, hupd₂⟩
    rcases hbranch with ⟨rfl, hnoLoan_v, hstate'⟩ | ⟨v₀', hinFlight, hstate'⟩
    · have hstate'_rel := hstate'.stateRel
      refine ⟨v_l, Ω'_l, heval_l, ⟨fun _ hu_r => hstate'_rel.eq_none_of_eq_none hu_r, fun u _ hu_r => ?_⟩,
        fun l hr => ⟨hr, hstate'_rel⟩⟩
      rcases hstate' with ⟨τ₀', v₀', Ω'₁, Ω'₂, Ω'₃, hloan', hsize', hbor', hnotInShr', hclear'₁, hclear'₂, hnoLoanCtx', hnoLoanVal', hupd'₁, hupd'₂⟩
      have hne_loan : h_loan.base ≠ .unnamed u := by
        intro heq
        obtain ⟨w, hw⟩ := Ω'_r.lookup_base_isSome hloan'
        rw [heq, hu_r] at hw; contradiction
      have hne_bor : h_bor.base ≠ .unnamed u := by
        intro heq
        obtain ⟨w, hw⟩ := Ω'_r.lookup_base_isSome hbor'
        rw [heq, hu_r] at hw; contradiction
      have hloan'' : (Ω'_r.set (.unnamed u) v_l).lookup h_loan = some (.loanMut ℓ₀ τ₀') := by
        rw [Ω'_r.lookup_set_ne_base v_l hne_loan, hloan']
      have hbor'' : (Ω'_r.set (.unnamed u) v_l).lookup h_bor = some (.borrowMut ℓ₀ v₀') := by
        rw [Ω'_r.lookup_set_ne_base v_l hne_bor, hbor']
      have hclear₁'' : (Ω'_r.set (.unnamed u) v_l).update h_bor .bot = some (Ω'₁.set (.unnamed u) v_l) := by
        rw [Ω'_r.update_set_ne_base v_l .bot hne_bor, hclear'₁]; rfl
      have hclear₂'' : (Ω'₁.set (.unnamed u) v_l).update h_loan .bot = some (Ω'₂.set (.unnamed u) v_l) := by
        rw [Ω'₁.update_set_ne_base v_l .bot hne_loan, hclear'₂]; rfl
      have hnoLoanCtx'' : (Ω'₂.set (.unnamed u) v_l).FreshLoan ℓ₀ :=
        Ω'₂.set_freshLoan hnoLoanCtx' (.unnamed u) hnoLoan_v
      have hupd₁'' : (Ω'_r.set (.unnamed u) v_l).update h_bor (.ptr ℓ₀) = some (Ω'₃.set (.unnamed u) v_l) := by
        rw [Ω'_r.update_set_ne_base v_l (.ptr ℓ₀) hne_bor, hupd'₁]; rfl
      have hupd₂'' : (Ω'₃.set (.unnamed u) v_l).update h_loan (.loc ℓ₀ v₀') = some (Ω'_l.set (.unnamed u) v_l) := by
        rw [Ω'₃.update_set_ne_base v_l (.loc ℓ₀ v₀') hne_loan, hupd'₂]; rfl
      exact .mutBorrowToPtr hloan'' hbor'' hnotInShr' hclear₁'' hclear₂'' hnoLoanCtx'' hnoLoanVal' hupd₁'' hupd₂'' hsize'
    · refine ⟨v_l, Ω'_l, heval_l, hinFlight.valStateRel_of_loanMutToLocState hstate', fun l hr => ?_⟩
      subst hr
      exact False.elim (hinFlight.not_lit)
  | @removeAnon Ω_a u₀ v_u hu hhlpl hnoloc =>
    obtain ⟨hu', heval_l⟩ := heval.removeAnon_preserves hu hhlpl hnoloc
    have hstate'_rel : StateRel (Ω'_r.erase (.unnamed u₀)) Ω'_r :=
      .removeAnon hu' hhlpl hnoloc
    refine ⟨v_r, Ω'_r.erase (.unnamed u₀), heval_l,
      ⟨fun _ hu_r => hstate'_rel.eq_none_of_eq_none hu_r, fun u _ hu_r => ?_⟩,
      fun _ hr => ⟨hr, hstate'_rel⟩⟩
    have hne : u₀ ≠ u := by
      intro heq; subst heq; rw [hu_r] at hu'; contradiction
    have hcomm : (Ω'_r.erase (.unnamed u₀)).set (.unnamed u) v_r =
        (Ω'_r.set (.unnamed u) v_r).erase (.unnamed u₀) := by
      ext id
      simp only [State.set_apply, State.erase_apply]
      by_cases h₁ : id == .unnamed u <;> by_cases h₂ : id == .unnamed u₀
      · have e₁ : id = .unnamed u := LawfulBEq.eq_of_beq h₁
        have e₂ : id = .unnamed u₀ := LawfulBEq.eq_of_beq h₂
        exact False.elim (hne (Ident.unnamed.inj (e₂.symm.trans e₁)))
      · simp [h₁, h₂]
      · simp [h₁, h₂]
      · simp [h₁, h₂]
    rw [hcomm]
    have hlook' : (Ω'_r.set (.unnamed u) v_r) (.unnamed u₀) = some v_u := by
      rw [Ω'_r.set_ne v_r (fun h => hne (Ident.unnamed.inj h)), hu']
    exact .removeAnon hlook' hhlpl hnoloc
  | @mergeLocs Ω_a Ω₁ Ω_clear h_merge ℓ₀ ℓ₀' v₀ hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' =>
    obtain ⟨Ω₁', Ω_clear', v₀', heval_l, hv_no₁, hv_no₂, hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁', hnoLoan₂'⟩ :=
      heval.mergeLocs_preserves hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan'
    have hstate'_rel : StateRel (Ω₁'.substLoan ℓ₀ ℓ₀') Ω'_r :=
      .mergeLocs hlook'_rel hupd'_rel hclear'_rel hnoLoan₁' hnoLoan₂'
    refine ⟨v_r.substLoan ℓ₀ ℓ₀', Ω₁'.substLoan ℓ₀ ℓ₀', heval_l,
      ⟨fun _ hu_r => hstate'_rel.eq_none_of_eq_none hu_r, fun u _ hu_r => ?_⟩,
      fun l hr => ?_⟩
    · have hne : h_merge.base ≠ .unnamed u := by
        intro heq
        obtain ⟨w, hw⟩ := Ω'_r.lookup_base_isSome hlook'_rel
        rw [heq, hu_r] at hw; contradiction
      have hlook'' : (Ω'_r.set (.unnamed u) v_r).lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀')) := by
        rw [Ω'_r.lookup_set_ne_base v_r hne, hlook'_rel]
      have hupd'' : (Ω'_r.set (.unnamed u) v_r).update h_merge (.loc ℓ₀ v₀') = some (Ω₁'.set (.unnamed u) v_r) := by
        rw [Ω'_r.update_set_ne_base v_r (.loc ℓ₀ v₀') hne, hupd'_rel]; rfl
      have hclear'' : (Ω'_r.set (.unnamed u) v_r).update h_merge v₀' = some (Ω_clear'.set (.unnamed u) v_r) := by
        rw [Ω'_r.update_set_ne_base v_r v₀' hne, hclear'_rel]; rfl
      have hno₁'' : ¬ (Ω_clear'.set (.unnamed u) v_r).containsNonPtrLoan ℓ₀ :=
        Ω_clear'.set_not_containsNonPtrLoan hnoLoan₁' (.unnamed u) hv_no₁
      have hno₂'' : ¬ (Ω_clear'.set (.unnamed u) v_r).containsNonPtrLoan ℓ₀' :=
        Ω_clear'.set_not_containsNonPtrLoan hnoLoan₂' (.unnamed u) hv_no₂
      rw [← State.set_substLoan]
      exact .mergeLocs hlook'' hupd'' hclear'' hno₁'' hno₂''
    · subst hr
      exact ⟨rfl, hstate'_rel⟩
  | @sharedLoanToLoc Ω_l Ω_a h_sloan ℓ₀ v₀ hloan_rel hupd_rel hnoBor_rel =>
    obtain ⟨Ω'_l, v₀', heval_l, hv_noBor, hloan'_rel, hupd'_rel, hnoBor'_rel⟩ :=
      heval.sharedLoanToLoc_preserves hloan_rel hupd_rel hnoBor_rel
    have hstate'_rel : StateRel Ω'_l Ω'_r :=
      .sharedLoanToLoc hloan'_rel hupd'_rel hnoBor'_rel
    refine ⟨v_r, Ω'_l, heval_l,
      ⟨fun _ hu_r => hstate'_rel.eq_none_of_eq_none hu_r, fun u _ hu_r => ?_⟩,
      fun _ hr => ⟨hr, hstate'_rel⟩⟩
    have hne : h_sloan.base ≠ .unnamed u := by
      intro heq
      obtain ⟨w, hw⟩ := Ω'_r.lookup_base_isSome hloan'_rel
      rw [heq, hu_r] at hw; contradiction
    have hlook'' : (Ω'_r.set (.unnamed u) v_r).lookup h_sloan = some (.loanShr ℓ₀ v₀') := by
      rw [Ω'_r.lookup_set_ne_base v_r hne, hloan'_rel]
    have hupd'' : (Ω'_r.set (.unnamed u) v_r).update h_sloan (.loc ℓ₀ v₀') = some (Ω'_l.set (.unnamed u) v_r) := by
      rw [Ω'_r.update_set_ne_base v_r (.loc ℓ₀ v₀') hne, hupd'_rel]; rfl
    have hnoBor'' : ¬ (Ω'_l.set (.unnamed u) v_r).containsBorrowShrRes ℓ₀ :=
      Ω'_l.set_not_containsBorrowShrRes hnoBor'_rel (.unnamed u) hv_noBor
    exact .sharedLoanToLoc hlook'' hupd'' hnoBor''
  | @subst Ω_a ℓ_new ℓ_old hfresh =>
    have heval_l := heval.substLoan_preserves ℓ_new ℓ_old
    obtain ⟨hv_no_new, hfresh'⟩ := heval.preserves_freshLoan hfresh
    have hstate'_rel : StateRel (Ω'_r.substLoan ℓ_new ℓ_old) Ω'_r := .subst hfresh'
    refine ⟨v_r.substLoan ℓ_new ℓ_old, Ω'_r.substLoan ℓ_new ℓ_old, heval_l,
      ⟨fun _ hu_r => hstate'_rel.eq_none_of_eq_none hu_r, fun u _ _ => ?_⟩,
      fun l hr => ?_⟩
    · rw [← State.set_substLoan]
      exact .subst (Ω'_r.set_freshLoan hfresh' (.unnamed u) hv_no_new)
    · subst hr
      exact ⟨rfl, hstate'_rel⟩

/-! ## `Hole.wrapStepAt`, `State.wrap_loc_comm`, and `EvalRval.preserves_rel` -/

/-- Insert a step `δ_wrap` immediately after `h_target` along a hole path `h`
    (so `h_target.append vh` maps to `(h_target.step δ_wrap).append vh`,
    while holes for which `h_target` is not a prefix are unchanged). -/
def Hole.wrapStepAt (h h_target : Hole) (δ_wrap : ValStep) : Hole :=
  if h = h_target then
    .step h_target δ_wrap
  else
    match h with
    | .id i => .id i
    | .step h' δ => .step (wrapStepAt h' h_target δ_wrap) δ

@[simp]
theorem Hole.wrapStepAt_append (h_target : Hole) (δ_wrap : ValStep) (vh : ValHole) :
    (h_target.append vh).wrapStepAt h_target δ_wrap = (h_target.step δ_wrap).append vh := by
  induction vh with
  | here => unfold Hole.wrapStepAt; simp
  | step vh δ ih =>
    have hne : Hole.step (h_target.append vh) δ ≠ h_target := by
      intro heq
      have hdep := congrArg Hole.depth heq
      simp [Hole.depth] at hdep
      omega
    simp [Hole.append, Hole.wrapStepAt, hne, ih]

theorem Hole.wrapStepAt_eq_self_of_not_isPrefixOf {h h_target : Hole} {δ_wrap : ValStep}
    (hnot : ¬ h_target.IsPrefixOf h) :
    h.wrapStepAt h_target δ_wrap = h := by
  induction h with
  | id i =>
    have hne : Hole.id i ≠ h_target := fun heq => hnot (heq ▸ Hole.isPrefixOf_refl _)
    simp [Hole.wrapStepAt, hne]
  | step h' δ ih =>
    simp only [Hole.IsPrefixOf, not_or] at hnot
    have hne : Hole.step h' δ ≠ h_target := fun heq => hnot.1 heq.symm
    simp [Hole.wrapStepAt, hne, ih hnot.2]

@[simp]
theorem Hole.insideSharedValue_wrapStepAt_loc (h h_target : Hole) :
    (h.wrapStepAt h_target .loc).insideSharedValue = h.insideSharedValue := by
  induction h with
  | id i =>
    simp only [Hole.wrapStepAt]
    split
    · rename_i heq; subst heq; simp [Hole.insideSharedValue, ValStep.isShared]
    · rfl
  | step h' δ ih =>
    simp only [Hole.wrapStepAt]
    split
    · rename_i heq; subst heq; simp [Hole.insideSharedValue, ValStep.isShared]
    · simp [Hole.insideSharedValue, ih]

/-- Wrapping `v ↦ .loc ℓ v` at hole `h` commutes with lookups and updates at any hole `h_t`
    that is either an extension of `h` (`h.IsPrefixOf h_t`) or disjoint from `h` (`h.Disjoint h_t`),
    mapping `h_t` to `h_t.wrapStepAt h .loc`. -/
theorem State.wrap_loc_comm
    {Ω Ω' Ω₁ : State} {h h_t : Hole} {ℓ : Loan} {v u w : Val}
    (hlook : Ω.lookup h = some v)
    (hwrap : Ω.update h (.loc ℓ v) = some Ω')
    (hlook_t : Ω.lookup h_t = some u)
    (hupd_t : Ω.update h_t w = some Ω₁)
    (hrel_h : h.IsPrefixOf h_t ∨ h.Disjoint h_t) :
    Ω'.lookup (h_t.wrapStepAt h .loc) = some u ∧
    ∃ v₁,
      Ω₁.lookup h = some v₁ ∧
      (w.sizeof = u.sizeof → v₁.sizeof = v.sizeof) ∧
      ∀ {Ω'₁ : State},
        Ω₁.update h (.loc ℓ v₁) = some Ω'₁ →
        Ω'.update (h_t.wrapStepAt h .loc) w = some Ω'₁ := by
  rcases hrel_h with hp | hdisj
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [Hole.wrapStepAt_append]
    have hlook'_h : Ω'.lookup h = some (.loc ℓ v) := State.lookup_of_update hwrap
    have hlook'_step : Ω'.lookup (h.step .loc) = some v := by
      simp [State.lookup, hlook'_h]
    have hv_u : v.lookup vh = some u := by
      rw [← State.lookup_append hlook vh, hlook_t]
    have hlook'_t : Ω'.lookup ((h.step .loc).append vh) = some u := by
      rw [State.lookup_append hlook'_step vh, hv_u]
    obtain ⟨v₁, hv_upd, hupd_h⟩ := State.update_append_inv hlook vh hupd_t
    have hlook₁_h : Ω₁.lookup h = some v₁ := State.lookup_of_update hupd_h
    refine ⟨hlook'_t, v₁, hlook₁_h, fun hw_size => Val.update_sizeof_eq hv_u hv_upd hw_size, fun hwrap₁ => ?_⟩
    rw [State.update_append hlook'_step vh hv_upd]
    simp only [State.update, hlook'_h]
    rw [State.update_idem hwrap, ← State.update_idem hupd_h, hwrap₁]
  · rw [Hole.wrapStepAt_eq_self_of_not_isPrefixOf hdisj.1]
    have hlook'_t : Ω'.lookup h_t = some u := by
      rw [State.lookup_of_update_disjoint hdisj hwrap, hlook_t]
    have hlook₁_h : Ω₁.lookup h = some v := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd_t, hlook]
    refine ⟨hlook'_t, v, hlook₁_h, fun _ => rfl, fun hwrap₁ => ?_⟩
    obtain ⟨Ω'₁_comm, hupd'_t, hwrap₁_comm⟩ := State.update_comm_of_disjoint hdisj hwrap hupd_t
    rw [hwrap₁] at hwrap₁_comm
    cases hwrap₁_comm
    exact hupd'_t

theorem ValBorToPtr.pointer_reuse {ℓ₀ ℓ : Loan} {v_l v v'' : Val}
    (hrel : ValBorToPtr ℓ₀ v_l v) (hv : v = .loc ℓ v'' ∨ v = .loanShr ℓ v'') :
    ∃ v''_l, v_l = .loc ℓ v''_l ∨ v_l = .loanShr ℓ v''_l := by
  rcases hv with rfl | rfl <;> cases hrel
  · exact ⟨v'', Or.inl rfl⟩
  · exact ⟨_, Or.inl rfl⟩
  · exact ⟨v'', Or.inr rfl⟩
  · exact ⟨_, Or.inr rfl⟩

theorem ValBorToPtr.pointer_non_loc {ℓ₀ : Loan} {v_l v : Val}
    (hrel : ValBorToPtr ℓ₀ v_l v)
    (hno_loc_shr : ∀ ℓ₁ v'', v ≠ .loc ℓ₁ v'' ∧ v ≠ .loanShr ℓ₁ v'')
    (hno_mut : ∀ ℓ₁ τ₁, v ≠ .loanMut ℓ₁ τ₁) :
    (∀ ℓ₁ v'', v_l ≠ .loc ℓ₁ v'' ∧ v_l ≠ .loanShr ℓ₁ v'') ∧ (∀ ℓ₁ τ₁, v_l ≠ .loanMut ℓ₁ τ₁) := by
  cases hrel with
  | refl => exact ⟨hno_loc_shr, hno_mut⟩
  | borrowShr | borrowRes | left _ | right _ | pair _ _ | borrowMut _ _ =>
    exact ⟨fun _ _ => ⟨by nofun, by nofun⟩, fun _ _ => by nofun⟩
  | loanShr ℓ₁ _ =>
    exact False.elim ((hno_loc_shr ℓ₁ _).2 rfl)
  | loc ℓ₁ _ =>
    exact False.elim ((hno_loc_shr ℓ₁ _).1 rfl)

theorem ValLoanToLoc.pointer_reuse {ℓ₀ ℓ : Loan} {v₀ v_l v v'' : Val}
    (hrel : ValLoanToLoc ℓ₀ v₀ v_l v) (hv : v = .loc ℓ v'' ∨ v = .loanShr ℓ v'') :
    ∃ v''_l, v_l = .loc ℓ v''_l ∨ v_l = .loanShr ℓ v''_l := by
  rcases hv with rfl | rfl <;> cases hrel
  · exact ⟨v'', Or.inl rfl⟩
  · exact ⟨_, Or.inl rfl⟩
  · exact ⟨v'', Or.inr rfl⟩
  · exact ⟨_, Or.inl rfl⟩
  · exact ⟨_, Or.inr rfl⟩

theorem ValLoanToLoc.pointer_non_loc {ℓ₀ : Loan} {v₀ v_l v : Val}
    (hrel : ValLoanToLoc ℓ₀ v₀ v_l v)
    (hno_loc_shr : ∀ ℓ₁ v'', v ≠ .loc ℓ₁ v'' ∧ v ≠ .loanShr ℓ₁ v'')
    (hno_mut : ∀ ℓ₁ τ₁, v ≠ .loanMut ℓ₁ τ₁) :
    (∀ ℓ₁ v'', v_l ≠ .loc ℓ₁ v'' ∧ v_l ≠ .loanShr ℓ₁ v'') ∧ (∀ ℓ₁ τ₁, v_l ≠ .loanMut ℓ₁ τ₁) := by
  cases hrel with
  | refl => exact ⟨hno_loc_shr, hno_mut⟩
  | left _ | right _ | pair _ _ | borrowMut _ _ =>
    exact ⟨fun _ _ => ⟨by nofun, by nofun⟩, fun _ _ => by nofun⟩
  | loanToLoc =>
    exact False.elim ((hno_loc_shr ℓ₀ _).2 rfl)
  | loanShr ℓ₁ _ =>
    exact False.elim ((hno_loc_shr ℓ₁ _).2 rfl)
  | loc ℓ₁ _ =>
    exact False.elim ((hno_loc_shr ℓ₁ _).1 rfl)

theorem ValMergeLocs.pointer_reuse {ℓ₀ ℓ₀' ℓ : Loan} {v₀ v_l v v'' : Val}
    (hrel : ValMergeLocs ℓ₀ ℓ₀' v₀ v_l v) (hv : v = .loc ℓ v'' ∨ v = .loanShr ℓ v'') :
    ∃ v''_l,
      v_l = .loc (if ℓ == ℓ₀' then ℓ₀ else ℓ) v''_l ∨
      v_l = .loanShr (if ℓ == ℓ₀' then ℓ₀ else ℓ) v''_l := by
  rcases hv with rfl | rfl <;> cases hrel
  · exact ⟨v''.substLoan ℓ₀ ℓ₀', Or.inl rfl⟩
  · exact ⟨v₀.substLoan ℓ₀ ℓ₀', Or.inl rfl⟩
  · exact ⟨_, Or.inl rfl⟩
  · exact ⟨v''.substLoan ℓ₀ ℓ₀', Or.inr rfl⟩
  · exact ⟨_, Or.inr rfl⟩

theorem ValMergeLocs.pointer_non_loc {ℓ₀ ℓ₀' : Loan} {v₀ v_l v : Val}
    (hrel : ValMergeLocs ℓ₀ ℓ₀' v₀ v_l v)
    (hno_loc_shr : ∀ ℓ₁ v'', v ≠ .loc ℓ₁ v'' ∧ v ≠ .loanShr ℓ₁ v'')
    (hno_mut : ∀ ℓ₁ τ₁, v ≠ .loanMut ℓ₁ τ₁) :
    (∀ ℓ₁ v'', v_l ≠ .loc ℓ₁ v'' ∧ v_l ≠ .loanShr ℓ₁ v'') ∧ (∀ ℓ₁ τ₁, v_l ≠ .loanMut ℓ₁ τ₁) := by
  cases hrel with
  | subst v =>
    cases v with
    | lit _ | bot _ | left _ _ | right _ _ | pair _ _ | borrowShr _ | borrowRes _ | ptr _ | borrowMut _ _ =>
      exact ⟨fun _ _ => ⟨by nofun, by nofun⟩, fun _ _ => by nofun⟩
    | loanMut ℓ₁ τ₁ => exact False.elim (hno_mut ℓ₁ τ₁ rfl)
    | loanShr ℓ₁ v'' => exact False.elim ((hno_loc_shr ℓ₁ v'').2 rfl)
    | loc ℓ₁ v'' => exact False.elim ((hno_loc_shr ℓ₁ v'').1 rfl)
  | left _ | right _ | pair _ _ | borrowMut _ _ =>
    exact ⟨fun _ _ => ⟨by nofun, by nofun⟩, fun _ _ => by nofun⟩
  | merge =>
    exact False.elim ((hno_loc_shr ℓ₀ _).1 rfl)
  | loanShr ℓ₁ _ =>
    exact False.elim ((hno_loc_shr ℓ₁ _).2 rfl)
  | loc ℓ₁ _ =>
    exact False.elim ((hno_loc_shr ℓ₁ _).1 rfl)

theorem ValMutBorToPtr.pointer_reuse {ℓ₀ ℓ : Loan} {v₀ v_l v v'' : Val}
    (hrel : ValMutBorToPtr ℓ₀ v₀ v_l v) (hv : v = .loc ℓ v'' ∨ v = .loanShr ℓ v'') :
    ∃ v''_l, v_l = .loc ℓ v''_l ∨ v_l = .loanShr ℓ v''_l := by
  rcases hv with rfl | rfl <;> cases hrel
  · exact ⟨v'', Or.inl rfl⟩
  · exact ⟨_, Or.inl rfl⟩
  · exact ⟨v'', Or.inr rfl⟩
  · exact ⟨_, Or.inr rfl⟩

theorem ValMutBorToPtr.pointer_non_loc {ℓ₀ : Loan} {v₀ v_l v : Val}
    (hrel : ValMutBorToPtr ℓ₀ v₀ v_l v)
    (hno_loc_shr : ∀ ℓ₁ v'', v ≠ .loc ℓ₁ v'' ∧ v ≠ .loanShr ℓ₁ v'')
    (hno_mut : ∀ ℓ₁ τ₁, v ≠ .loanMut ℓ₁ τ₁) :
    (∀ ℓ₁ v'', v_l ≠ .loc ℓ₁ v'' ∧ v_l ≠ .loanShr ℓ₁ v'') ∧ (∀ ℓ₁ τ₁, v_l ≠ .loanMut ℓ₁ τ₁) := by
  cases hrel with
  | refl => exact ⟨hno_loc_shr, hno_mut⟩
  | borrowMutToPtr | left _ | right _ | pair _ _ | borrowMut _ _ =>
    exact ⟨fun _ _ => ⟨by nofun, by nofun⟩, fun _ _ => by nofun⟩
  | @loanMutToLoc τ₁ _ =>
    exact False.elim (hno_mut ℓ₀ τ₁ rfl)
  | loanShr ℓ₁ _ =>
    exact False.elim ((hno_loc_shr ℓ₁ _).2 rfl)
  | loc ℓ₁ _ =>
    exact False.elim ((hno_loc_shr ℓ₁ _).1 rfl)

theorem ValStateRel.of_sharedReservedToPtr_ptr
    {Ω_l Ω_r : State} {h_bor : Hole} {ℓ₀ ℓ : Loan} {v_bor : Val}
    (hbor : Ω_r.lookup h_bor = some v_bor)
    (hv_bor : v_bor = .borrowShr ℓ₀ ∨ v_bor = .borrowRes ℓ₀)
    (hupd : Ω_r.update h_bor (.ptr ℓ₀) = some Ω_l) :
    ValStateRel (.ptr ℓ) Ω_l (.ptr ℓ) Ω_r := by
  have hrel : StateRel Ω_l Ω_r := .sharedReservedToPtr hbor hv_bor hupd
  refine ⟨fun _ hu_r => hrel.eq_none_of_eq_none hu_r, fun u _ hu_r => ?_⟩
  have hne : h_bor.base ≠ .unnamed u := by
    intro heq
    obtain ⟨w, hw⟩ := Ω_r.lookup_base_isSome hbor
    rw [heq, hu_r] at hw; contradiction
  have hbor' : (Ω_r.set (.unnamed u) (.ptr ℓ)).lookup h_bor = some v_bor := by
    rw [Ω_r.lookup_set_ne_base (.ptr ℓ) hne, hbor]
  have hupd' : (Ω_r.set (.unnamed u) (.ptr ℓ)).update h_bor (.ptr ℓ₀) =
      some (Ω_l.set (.unnamed u) (.ptr ℓ)) := by
    rw [Ω_r.update_set_ne_base (.ptr ℓ) (.ptr ℓ₀) hne, hupd]; rfl
  exact .sharedReservedToPtr hbor' hv_bor hupd'

theorem ValStateRel.of_sharedLoanToLoc_ptr
    {Ω_l Ω_r : State} {h_sloan : Hole} {ℓ₀ ℓ : Loan} {v₀ : Val}
    (hloan : Ω_r.lookup h_sloan = some (.loanShr ℓ₀ v₀))
    (hupd : Ω_r.update h_sloan (.loc ℓ₀ v₀) = some Ω_l)
    (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ₀) :
    ValStateRel (.ptr ℓ) Ω_l (.ptr ℓ) Ω_r := by
  have hrel : StateRel Ω_l Ω_r := .sharedLoanToLoc hloan hupd hnoBor
  refine ⟨fun _ hu_r => hrel.eq_none_of_eq_none hu_r, fun u _ hu_r => ?_⟩
  have hne : h_sloan.base ≠ .unnamed u := by
    intro heq
    obtain ⟨w, hw⟩ := Ω_r.lookup_base_isSome hloan
    rw [heq, hu_r] at hw; contradiction
  have hloan' : (Ω_r.set (.unnamed u) (.ptr ℓ)).lookup h_sloan = some (.loanShr ℓ₀ v₀) := by
    rw [Ω_r.lookup_set_ne_base (.ptr ℓ) hne, hloan]
  have hupd' : (Ω_r.set (.unnamed u) (.ptr ℓ)).update h_sloan (.loc ℓ₀ v₀) =
      some (Ω_l.set (.unnamed u) (.ptr ℓ)) := by
    rw [Ω_r.update_set_ne_base (.ptr ℓ) (.loc ℓ₀ v₀) hne, hupd]; rfl
  have hnoBor' : ¬ (Ω_l.set (.unnamed u) (.ptr ℓ)).containsBorrowShrRes ℓ₀ :=
    Ω_l.set_not_containsBorrowShrRes hnoBor (.unnamed u) rfl
  exact .sharedLoanToLoc hloan' hupd' hnoBor'

theorem ValStateRel.of_mergeLocs_ptr
    {Ω_r Ω₁ Ω_clear : State} {h_merge : Hole} {ℓ₀ ℓ₀' ℓ : Loan} {v₀ : Val}
    (hlook : Ω_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)))
    (hupd : Ω_r.update h_merge (.loc ℓ₀ v₀) = some Ω₁)
    (hclear : Ω_r.update h_merge v₀ = some Ω_clear)
    (hno₁ : ¬ Ω_clear.containsNonPtrLoan ℓ₀)
    (hno₂ : ¬ Ω_clear.containsNonPtrLoan ℓ₀') :
    ValStateRel (.ptr (if ℓ == ℓ₀' then ℓ₀ else ℓ)) (Ω₁.substLoan ℓ₀ ℓ₀') (.ptr ℓ) Ω_r := by
  have hrel : StateRel (Ω₁.substLoan ℓ₀ ℓ₀') Ω_r := .mergeLocs hlook hupd hclear hno₁ hno₂
  refine ⟨fun _ hu_r => hrel.eq_none_of_eq_none hu_r, fun u _ hu_r => ?_⟩
  have hne : h_merge.base ≠ .unnamed u := by
    intro heq
    obtain ⟨w, hw⟩ := Ω_r.lookup_base_isSome hlook
    rw [heq, hu_r] at hw; contradiction
  have hlook' : (Ω_r.set (.unnamed u) (.ptr ℓ)).lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)) := by
    rw [Ω_r.lookup_set_ne_base (.ptr ℓ) hne, hlook]
  have hupd' : (Ω_r.set (.unnamed u) (.ptr ℓ)).update h_merge (.loc ℓ₀ v₀) =
      some (Ω₁.set (.unnamed u) (.ptr ℓ)) := by
    rw [Ω_r.update_set_ne_base (.ptr ℓ) (.loc ℓ₀ v₀) hne, hupd]; rfl
  have hclear' : (Ω_r.set (.unnamed u) (.ptr ℓ)).update h_merge v₀ =
      some (Ω_clear.set (.unnamed u) (.ptr ℓ)) := by
    rw [Ω_r.update_set_ne_base (.ptr ℓ) v₀ hne, hclear]; rfl
  have hno₁' : ¬ (Ω_clear.set (.unnamed u) (.ptr ℓ)).containsNonPtrLoan ℓ₀ :=
    Ω_clear.set_not_containsNonPtrLoan hno₁ (.unnamed u) rfl
  have hno₂' : ¬ (Ω_clear.set (.unnamed u) (.ptr ℓ)).containsNonPtrLoan ℓ₀' :=
    Ω_clear.set_not_containsNonPtrLoan hno₂ (.unnamed u) rfl
  change StateRel ((Ω₁.substLoan ℓ₀ ℓ₀').set (.unnamed u) ((Val.ptr ℓ).substLoan ℓ₀ ℓ₀'))
    (Ω_r.set (.unnamed u) (.ptr ℓ))
  rw [← State.set_substLoan]
  exact .mergeLocs hlook' hupd' hclear' hno₁' hno₂'

theorem ValStateRel.of_mutBorrowToPtr_ptr
    {Ω_l Ω_r Ω₁ Ω₂ Ω₃ : State} {h_loan h_bor : Hole} {ℓ₀ ℓ : Loan} {τ₀ : Ty} {v₀ : Val}
    (hloan : Ω_r.lookup h_loan = some (.loanMut ℓ₀ τ₀))
    (hbor : Ω_r.lookup h_bor = some (.borrowMut ℓ₀ v₀))
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω_r.update h_bor .bot = some Ω₁)
    (hclear₂ : Ω₁.update h_loan .bot = some Ω₂)
    (hnoLoanCtx : Ω₂.FreshLoan ℓ₀)
    (hnoLoanVal : v₀.containsLoan ℓ₀ = Bool.false)
    (hupd₁ : Ω_r.update h_bor (.ptr ℓ₀) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loc ℓ₀ v₀) = some Ω_l)
    (hsize : v₀.sizeof = τ₀.sizeof)
    (hne : ℓ ≠ ℓ₀) :
    ValStateRel (.ptr ℓ) Ω_l (.ptr ℓ) Ω_r := by
  have hrel : StateRel Ω_l Ω_r :=
    .mutBorrowToPtr hloan hbor hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize
  refine ⟨fun _ hu_r => hrel.eq_none_of_eq_none hu_r, fun u _ hu_r => ?_⟩
  have hne_loan : h_loan.base ≠ .unnamed u := by
    intro heq
    obtain ⟨w, hw⟩ := Ω_r.lookup_base_isSome hloan
    rw [heq, hu_r] at hw; contradiction
  have hne_bor : h_bor.base ≠ .unnamed u := by
    intro heq
    obtain ⟨w, hw⟩ := Ω_r.lookup_base_isSome hbor
    rw [heq, hu_r] at hw; contradiction
  have hloan' : (Ω_r.set (.unnamed u) (.ptr ℓ)).lookup h_loan = some (.loanMut ℓ₀ τ₀) := by
    rw [Ω_r.lookup_set_ne_base (.ptr ℓ) hne_loan, hloan]
  have hbor' : (Ω_r.set (.unnamed u) (.ptr ℓ)).lookup h_bor = some (.borrowMut ℓ₀ v₀) := by
    rw [Ω_r.lookup_set_ne_base (.ptr ℓ) hne_bor, hbor]
  have hclear₁' : (Ω_r.set (.unnamed u) (.ptr ℓ)).update h_bor .bot =
      some (Ω₁.set (.unnamed u) (.ptr ℓ)) := by
    rw [Ω_r.update_set_ne_base (.ptr ℓ) .bot hne_bor, hclear₁]; rfl
  have hclear₂' : (Ω₁.set (.unnamed u) (.ptr ℓ)).update h_loan .bot =
      some (Ω₂.set (.unnamed u) (.ptr ℓ)) := by
    rw [Ω₁.update_set_ne_base (.ptr ℓ) .bot hne_loan, hclear₂]; rfl
  have hptr_no : (Val.ptr ℓ).containsLoan ℓ₀ = Bool.false := by
    simp [Val.containsLoan, hne.symm]
  have hnoLoanCtx' : (Ω₂.set (.unnamed u) (.ptr ℓ)).FreshLoan ℓ₀ :=
    Ω₂.set_freshLoan hnoLoanCtx (.unnamed u) hptr_no
  have hupd₁' : (Ω_r.set (.unnamed u) (.ptr ℓ)).update h_bor (.ptr ℓ₀) =
      some (Ω₃.set (.unnamed u) (.ptr ℓ)) := by
    rw [Ω_r.update_set_ne_base (.ptr ℓ) (.ptr ℓ₀) hne_bor, hupd₁]; rfl
  have hupd₂' : (Ω₃.set (.unnamed u) (.ptr ℓ)).update h_loan (.loc ℓ₀ v₀) =
      some (Ω_l.set (.unnamed u) (.ptr ℓ)) := by
    rw [Ω₃.update_set_ne_base (.ptr ℓ) (.loc ℓ₀ v₀) hne_loan, hupd₂]; rfl
  exact .mutBorrowToPtr hloan' hbor' hnotInShr hclear₁' hclear₂' hnoLoanCtx' hnoLoanVal hupd₁' hupd₂' hsize

theorem Val.containsLoan_substLoan_false {u : Val} {ℓ ℓ₀ ℓ₀' : Loan}
    (hu : u.containsLoan ℓ = Bool.false) (hne : ℓ ≠ ℓ₀) :
    (u.substLoan ℓ₀ ℓ₀').containsLoan ℓ = Bool.false := by
  induction u with
  | lit _ | bot _ => rfl
  | left u _ ih | right u _ ih =>
    simp only [Val.containsLoan] at hu
    exact ih hu
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hu
    simp only [Val.substLoan, Val.containsLoan, Bool.or_eq_false_iff]
    exact ⟨ih₀ hu.1, ih₁ hu.2⟩
  | loanMut ℓ₁ _ | borrowShr ℓ₁ | borrowRes ℓ₁ | ptr ℓ₁ =>
    simp only [Val.containsLoan, beq_eq_false_iff_ne] at hu
    simp only [Val.substLoan, Val.containsLoan, beq_eq_false_iff_ne]
    split
    · exact hne
    · exact hu
  | borrowMut ℓ₁ u ih | loanShr ℓ₁ u ih | loc ℓ₁ u ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hu
    simp only [Val.substLoan, Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨?_, ih hu.2⟩
    split
    · exact hne
    · exact hu.1

theorem EvalRval.pointer_preserves_rel
    {Ω_l Ω_r Ω'_r : State} {k : Cap} {p : Place} {h : Hole} {v v' : Val} {ℓ : Loan}
    (hrel : StateRel Ω_l Ω_r)
    (hres : ResolvePlace .hlplPlus Ω_r k p h)
    (hlook : Ω_r.lookup h = some v)
    (hstep : PointerLocStep .hlplPlus Ω_r v v' ℓ)
    (hupd : Ω_r.update h v' = some Ω'_r) :
    ∃ ℓ_l Ω'_l,
      (∃ h_l v_l v'_l,
        ResolvePlace .hlplPlus Ω_l k p h_l ∧
        Ω_l.lookup h_l = some v_l ∧
        PointerLocStep .hlplPlus Ω_l v_l v'_l ℓ_l ∧
        Ω_l.update h_l v'_l = some Ω'_l) ∧
      ValStateRel (.ptr ℓ_l) Ω'_l (.ptr ℓ) Ω'_r := by
  induction hrel generalizing h v v' ℓ Ω'_r with
  | refl _ =>
    exact ⟨ℓ, Ω'_r, ⟨h, v, v', hres, hlook, hstep, hupd⟩, ValStateRel.refl (.ptr ℓ) Ω'_r⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨ℓ_m, Ω'_m, ⟨h_m, v_m, v'_m, hres_m, hlook_m, hstep_m, hupd_m⟩, hval_mr⟩ :=
      ih₂ hres hlook hstep hupd
    obtain ⟨ℓ_l, Ω'_l, hstep_l, hval_lm⟩ := ih₁ hres_m hlook_m hstep_m hupd_m
    exact ⟨ℓ_l, Ω'_l, hstep_l, hval_lm.trans hval_mr⟩
  | @sharedReservedToPtr Ω_l Ω_a h_bor ℓ₀ v_bor hbor_rel hv_bor hupd_rel =>
    have hres_l := ResolvePlace.sharedReservedToPtr hbor_rel hv_bor hupd_rel hres
    obtain ⟨v_l, hlook_l, hrel_v⟩ := StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hlook
    rcases hstep with ⟨v'', hv_eq, rfl⟩ | ⟨hno_loc_shr, hno_mut, hfresh, rfl⟩
    · rw [State.update_self_of_lookup hlook] at hupd; cases hupd
      obtain ⟨v''_l, hv_l_eq⟩ := hrel_v.pointer_reuse hv_eq
      exact ⟨ℓ, Ω_l, ⟨h, v_l, v_l, hres_l, hlook_l, Or.inl ⟨v''_l, hv_l_eq, rfl⟩, State.update_self_of_lookup hlook_l⟩,
        ValStateRel.of_sharedReservedToPtr_ptr hbor_rel hv_bor hupd_rel⟩
    · have hbor_no_ℓ := State.lookup_not_containsLoan hfresh hbor_rel
      have hptr_no_ℓ : (Val.ptr ℓ₀).containsLoan ℓ = Bool.false := by
        rcases hv_bor with rfl | rfl <;> exact hbor_no_ℓ
      have hfresh_l : Ω_l.FreshLoan ℓ := State.update_freshLoan hfresh hptr_no_ℓ hupd_rel
      obtain ⟨hno_loc_shr_l, hno_mut_l⟩ := hrel_v.pointer_non_loc hno_loc_shr hno_mut
      have hstep_l : PointerLocStep .hlplPlus Ω_l v_l (.loc ℓ v_l) ℓ :=
        Or.inr ⟨hno_loc_shr_l, hno_mut_l, hfresh_l, rfl⟩
      by_cases hp : h.IsPrefixOf h_bor
      · obtain ⟨hbor'_rel, v₁_l, hlook₁_h, _, hcomm⟩ :=
          State.wrap_loc_comm hlook hupd hbor_rel hupd_rel (Or.inl hp)
        have hv₁_eq : v_l = v₁_l := Option.some.inj (hlook_l.symm.trans hlook₁_h)
        subst hv₁_eq
        obtain ⟨Ω'_l, hwrap_l, _⟩ := State.update_lookup_self hlook_l (.loc ℓ v_l)
        have hupd'_rel := hcomm hwrap_l
        exact ⟨ℓ, Ω'_l, ⟨h, v_l, .loc ℓ v_l, hres_l, hlook_l, hstep_l, hwrap_l⟩,
          ValStateRel.of_sharedReservedToPtr_ptr hbor'_rel hv_bor hupd'_rel⟩
      · obtain ⟨_, hlook_l', hcomm⟩ :=
          StateRel.sharedReservedToPtr_of_not_isPrefixOf hbor_rel hv_bor hupd_rel hlook hp
        have hv_eq : v = v_l := Option.some.inj (hlook_l'.symm.trans hlook_l)
        subst hv_eq
        obtain ⟨Ω'_l, hwrap_l, hbor'_rel, hupd'_rel, _⟩ := hcomm hupd
        exact ⟨ℓ, Ω'_l, ⟨h, v, .loc ℓ v, hres_l, hlook_l, hstep_l, hwrap_l⟩,
          ValStateRel.of_sharedReservedToPtr_ptr hbor'_rel hv_bor hupd'_rel⟩
  | @mutBorrowToPtr Ω_l Ω_a Ω₁ Ω₂ Ω₃ h_loan h_bor ℓ₀ τ₀ v₀ hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize_rel =>
    have hres_l := ResolvePlace.mutBorrowToPtr
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize_rel hres
    obtain ⟨v_l, hlook_l, hrel_v, _⟩ := StateRel.mutBorrowToPtr_lookup
      hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize_rel hlook
    rcases hstep with ⟨v'', hv_eq, rfl⟩ | ⟨hno_loc_shr, hno_mut, hfresh, rfl⟩
    · rw [State.update_self_of_lookup hlook] at hupd; cases hupd
      have hne_ℓ₀ : ℓ ≠ ℓ₀ := by
        have hne_loan : h ≠ h_loan := Hole.ne_of_lookup_ne hlook hloan_rel (by rcases hv_eq with rfl | rfl <;> nofun)
        have hne_bor : h ≠ h_bor := Hole.ne_of_lookup_ne hlook hbor_rel (by rcases hv_eq with rfl | rfl <;> nofun)
        have htop : Val.topLoan v' = some ℓ := by rcases hv_eq with rfl | rfl <;> rfl
        exact StateRel.mutBorrowToPtr_topLoan_ne hloan_rel hbor_rel hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hlook htop hne_loan hne_bor
      obtain ⟨v''_l, hv_l_eq⟩ := hrel_v.pointer_reuse hv_eq
      exact ⟨ℓ, Ω_l, ⟨_, v_l, v_l, hres_l, hlook_l, Or.inl ⟨v''_l, hv_l_eq, rfl⟩, State.update_self_of_lookup hlook_l⟩,
        ValStateRel.of_mutBorrowToPtr_ptr hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize_rel hne_ℓ₀⟩
    · have hloan_no_ℓ := State.lookup_not_containsLoan hfresh hloan_rel
      have hbor_no_ℓ := State.lookup_not_containsLoan hfresh hbor_rel
      simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbor_no_ℓ
      have hne_ℓ₀ : ℓ ≠ ℓ₀ := hbor_no_ℓ.1
      have hptr_no_ℓ : (Val.ptr ℓ₀).containsLoan ℓ = Bool.false := hloan_no_ℓ
      have hloc_no_ℓ : (Val.loc ℓ₀ v₀).containsLoan ℓ = Bool.false := by
        simp [Val.containsLoan, hbor_no_ℓ.1, hbor_no_ℓ.2]
      have hfresh₃ : Ω₃.FreshLoan ℓ := State.update_freshLoan hfresh hptr_no_ℓ hupd₁
      have hfresh_l : Ω_l.FreshLoan ℓ := State.update_freshLoan hfresh₃ hloc_no_ℓ hupd₂
      obtain ⟨hno_loc_shr_l, hno_mut_l⟩ := hrel_v.pointer_non_loc hno_loc_shr hno_mut
      have hstep_l : PointerLocStep .hlplPlus Ω_l v_l (.loc ℓ v_l) ℓ :=
        Or.inr ⟨hno_loc_shr_l, hno_mut_l, hfresh_l, rfl⟩
      by_cases hp : h.IsPrefixOf h_bor ∨ h.IsPrefixOf h_loan
      · have hdisj_lb := Hole.disjoint_of_mutBorrowToPtr hloan_rel hbor_rel hnoLoanVal
        have hrel_bor : h.IsPrefixOf h_bor ∨ h.Disjoint h_bor := by
          by_cases hp_bor : h.IsPrefixOf h_bor
          · exact Or.inl hp_bor
          · have hp_loan : h.IsPrefixOf h_loan := hp.resolve_left hp_bor
            exact Or.inr ⟨hp_bor, fun hbp => hdisj_lb.2 (Hole.isPrefixOf_trans hbp hp_loan)⟩
        have hrel_loan : h.IsPrefixOf h_loan ∨ h.Disjoint h_loan := by
          rcases Hole.trichotomy_of_lookup_isAtomic hloan_rel (Val.isAtomic_loanMut ℓ₀) hlook with ⟨vh, h_eq⟩ | hdisj
          · exact Or.inl (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩)
          · exact Or.inr hdisj.symm
        have hnot_step_bor : ¬ (Hole.step h_bor .borrowMut).IsPrefixOf h := by
          rcases hrel_bor with hp_bor | hdisj_bor
          · exact Hole.not_step_isPrefixOf_of_isPrefixOf .borrowMut hp_bor
          · exact Hole.not_step_isPrefixOf_of_disjoint .borrowMut hdisj_bor.symm
        have hmove : h.moveMutBorAt h_bor h_loan = h :=
          Hole.moveMutBorAt_eq_self_of_not_step_isPrefixOf hnot_step_bor
        rw [hmove] at hres_l hlook_l
        obtain ⟨_, hupd_loan_bot, _⟩ := State.update_lookup_self hloan_rel .bot
        obtain ⟨hloan'_rel, _, _, _, _⟩ :=
          State.wrap_loc_comm hlook hupd hloan_rel hupd_loan_bot hrel_loan
        obtain ⟨hbor'_rel, v₁_c, hlook₁_h, _, hcomm_c₁⟩ :=
          State.wrap_loc_comm hlook hupd hbor_rel hclear₁ hrel_bor
        obtain ⟨Ω'₁, hwrap₁_c, _⟩ := State.update_lookup_self hlook₁_h (.loc ℓ v₁_c)
        have hclear'₁ := hcomm_c₁ hwrap₁_c
        have hloan₁_rel : Ω₁.lookup h_loan = some (.loanMut ℓ₀ τ₀) := by
          rw [State.lookup_of_update_disjoint hdisj_lb.symm hclear₁, hloan_rel]
        obtain ⟨_, v₂_c, hlook₂_h, _, hcomm_c₂⟩ :=
          State.wrap_loc_comm hlook₁_h hwrap₁_c hloan₁_rel hclear₂ hrel_loan
        obtain ⟨Ω'₂, hwrap₂_c, _⟩ := State.update_lookup_self hlook₂_h (.loc ℓ v₂_c)
        have hclear'₂ := hcomm_c₂ hwrap₂_c
        have hv₂_no : v₂_c.containsLoan ℓ₀ = Bool.false :=
          State.lookup_not_containsLoan hnoLoanCtx hlook₂_h
        have hloc₂_no : (Val.loc ℓ v₂_c).containsLoan ℓ₀ = Bool.false := by
          simp [Val.containsLoan, hne_ℓ₀.symm, hv₂_no]
        have hnoLoanCtx' : Ω'₂.FreshLoan ℓ₀ :=
          State.update_freshLoan hnoLoanCtx hloc₂_no hwrap₂_c
        obtain ⟨_, v₃, hlook₃_h, _, hcomm_u₁⟩ :=
          State.wrap_loc_comm hlook hupd hbor_rel hupd₁ hrel_bor
        obtain ⟨Ω'₃, hwrap₃, _⟩ := State.update_lookup_self hlook₃_h (.loc ℓ v₃)
        have hupd'₁ := hcomm_u₁ hwrap₃
        have hloan₃_rel : Ω₃.lookup h_loan = some (.loanMut ℓ₀ τ₀) := by
          rw [State.lookup_of_update_disjoint hdisj_lb.symm hupd₁, hloan_rel]
        obtain ⟨_, v_l', hlook_l_h, _, hcomm_u₂⟩ :=
          State.wrap_loc_comm hlook₃_h hwrap₃ hloan₃_rel hupd₂ hrel_loan
        have hv_l_eq : v_l = v_l' := Option.some.inj (hlook_l.symm.trans hlook_l_h)
        subst hv_l_eq
        obtain ⟨Ω'_l, hwrap_l, _⟩ := State.update_lookup_self hlook_l (.loc ℓ v_l)
        have hupd'₂ := hcomm_u₂ hwrap_l
        have hnotInShr' : (h_loan.wrapStepAt h .loc).insideSharedValue = Bool.false := by
          rw [Hole.insideSharedValue_wrapStepAt_loc, hnotInShr]
        exact ⟨ℓ, Ω'_l, ⟨h, v_l, .loc ℓ v_l, hres_l, hlook_l, hstep_l, hwrap_l⟩,
          ValStateRel.of_mutBorrowToPtr_ptr hloan'_rel hbor'_rel hnotInShr' hclear'₁ hclear'₂ hnoLoanCtx' hnoLoanVal hupd'₁ hupd'₂ hsize_rel hne_ℓ₀⟩
      · simp only [not_or] at hp
        obtain ⟨hlook_l', hcomm⟩ := StateRel.mutBorrowToPtr_of_not_isPrefixOf
          hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hlook hp.1 hp.2
        have hv_eq : v = v_l := Option.some.inj (hlook_l'.symm.trans hlook_l)
        subst hv_eq
        have hv_noLoan := StateRel.mutBorrowToPtr_not_containsLoan_of_not_isPrefixOf
          hloan_rel hbor_rel hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hlook hp.1 hp.2
        have hloc_noLoan : (Val.loc ℓ v).containsLoan ℓ₀ = Bool.false := by
          simp [Val.containsLoan, hne_ℓ₀.symm, hv_noLoan]
        obtain ⟨v₀', Ω'₁, Ω'₂, Ω'₃, Ω'_l, hwrap_l, hloan'_rel, hbor'_rel, hclear'₁, hclear'₂, hnoLoanCtx', hnoLoanVal', hupd'₁, hupd'₂, hlast⟩ :=
          hcomm hupd hloc_noLoan
        have hsize'_rel : v₀'.sizeof = τ₀.sizeof := (hlast hsize_rel rfl).1
        exact ⟨ℓ, Ω'_l, ⟨_, v, .loc ℓ v, hres_l, hlook_l, hstep_l, hwrap_l⟩,
          ValStateRel.of_mutBorrowToPtr_ptr hloan'_rel hbor'_rel hnotInShr hclear'₁ hclear'₂ hnoLoanCtx' hnoLoanVal' hupd'₁ hupd'₂ hsize'_rel hne_ℓ₀⟩
  | @removeAnon Ω_a u₀ v_u hu hhlpl hnoloc =>
    obtain ⟨hne, hres_l⟩ := ResolvePlace.removeAnon hu hhlpl hnoloc hres
    have hlook_l : (Ω_a.erase (.unnamed u₀)).lookup h = some v := by
      rw [State.lookup_erase_ne_base Ω_a hne, hlook]
    have hstep_l : PointerLocStep .hlplPlus (Ω_a.erase (.unnamed u₀)) v v' ℓ := by
      rcases hstep with ⟨v'', hv_eq, rfl⟩ | ⟨hno_loc_shr, hno_mut, hfresh, rfl⟩
      · exact Or.inl ⟨v'', hv_eq, rfl⟩
      · exact Or.inr ⟨hno_loc_shr, hno_mut, State.erase_freshLoan hfresh (.unnamed u₀), rfl⟩
    have hupd_l : (Ω_a.erase (.unnamed u₀)).update h v' = some (Ω'_r.erase (.unnamed u₀)) := by
      rw [State.update_erase_ne_base Ω_a v' hne, hupd]; rfl
    obtain ⟨v_root, hset⟩ := State.update_eq_set_base hupd
    have hu' : Ω'_r (.unnamed u₀) = some v_u := by
      rw [hset, State.set_ne Ω_a v_root hne.symm, hu]
    have hstate'_rel : StateRel (Ω'_r.erase (.unnamed u₀)) Ω'_r :=
      .removeAnon hu' hhlpl hnoloc
    refine ⟨ℓ, Ω'_r.erase (.unnamed u₀), ⟨h, v, v', hres_l, hlook_l, hstep_l, hupd_l⟩,
      ⟨fun _ hu_r => hstate'_rel.eq_none_of_eq_none hu_r, fun u _ hu_r => ?_⟩⟩
    have hne_u : u₀ ≠ u := by
      intro heq; subst heq; rw [hu_r] at hu'; contradiction
    have hcomm : (Ω'_r.erase (.unnamed u₀)).set (.unnamed u) (.ptr ℓ) =
        (Ω'_r.set (.unnamed u) (.ptr ℓ)).erase (.unnamed u₀) := by
      ext id
      simp only [State.set_apply, State.erase_apply]
      by_cases h₁ : id == .unnamed u <;> by_cases h₂ : id == .unnamed u₀
      · have e₁ : id = .unnamed u := LawfulBEq.eq_of_beq h₁
        have e₂ : id = .unnamed u₀ := LawfulBEq.eq_of_beq h₂
        exact False.elim (hne_u (Ident.unnamed.inj (e₂.symm.trans e₁)))
      · simp [h₁, h₂]
      · simp [h₁, h₂]
      · simp [h₁, h₂]
    rw [hcomm]
    have hlook' : (Ω'_r.set (.unnamed u) (.ptr ℓ)) (.unnamed u₀) = some v_u := by
      rw [Ω'_r.set_ne (.ptr ℓ) (fun h => hne_u (Ident.unnamed.inj h)), hu']
    exact .removeAnon hlook' hhlpl hnoloc
  | @mergeLocs Ω_a Ω₁ Ω_clear h_merge ℓ₀ ℓ₀' v₀ hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' =>
    have hres_l := ResolvePlace.mergeLocs hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hres
    obtain ⟨v_l, hlook_l, hrel_v⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook
    rcases hstep with ⟨v'', hv_eq, rfl⟩ | ⟨hno_loc_shr, hno_mut, hfresh, rfl⟩
    · rw [State.update_self_of_lookup hlook] at hupd; cases hupd
      obtain ⟨v''_l, hv_l_eq⟩ := hrel_v.pointer_reuse hv_eq
      exact ⟨if ℓ == ℓ₀' then ℓ₀ else ℓ, Ω₁.substLoan ℓ₀ ℓ₀',
        ⟨_, v_l, v_l, hres_l, hlook_l, Or.inl ⟨v''_l, hv_l_eq, rfl⟩, State.update_self_of_lookup hlook_l⟩,
        ValStateRel.of_mergeLocs_ptr hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan'⟩
    · have hmerge_no_ℓ := State.lookup_not_containsLoan hfresh hlook_rel
      simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hmerge_no_ℓ
      have hne_ℓ₀ : ℓ ≠ ℓ₀ := hmerge_no_ℓ.1
      have hne_ℓ₀' : ℓ ≠ ℓ₀' := hmerge_no_ℓ.2.1
      have hbeq_ℓ₀' : (ℓ == ℓ₀') = Bool.false := beq_false_of_ne hne_ℓ₀'
      have hsubst_ℓ : (if ℓ == ℓ₀' then ℓ₀ else ℓ) = ℓ := by
        simp [hbeq_ℓ₀']
      have hloc_no_ℓ : (Val.loc ℓ₀ v₀).containsLoan ℓ = Bool.false := by
        simp [Val.containsLoan, hmerge_no_ℓ.1, hmerge_no_ℓ.2.2]
      have hfresh₁ : Ω₁.FreshLoan ℓ := State.update_freshLoan hfresh hloc_no_ℓ hupd_rel
      have hfresh_l : (Ω₁.substLoan ℓ₀ ℓ₀').FreshLoan ℓ := by
        rintro ⟨id, w, hlook_id, hcon⟩
        simp only [State.substLoan_apply, Option.map_eq_some_iff] at hlook_id
        rcases hlook_id with ⟨u, hu, rfl⟩
        have hcon_u : u.containsLoan ℓ = Bool.false :=
          Ω₁.lookup_not_containsLoan hfresh₁ (h := .id id) hu
        have hcon_subst := Val.containsLoan_substLoan_false (ℓ₀' := ℓ₀') hcon_u hne_ℓ₀
        rw [hcon_subst] at hcon; contradiction
      obtain ⟨hno_loc_shr_l, hno_mut_l⟩ := hrel_v.pointer_non_loc hno_loc_shr hno_mut
      have hstep_l : PointerLocStep .hlplPlus (Ω₁.substLoan ℓ₀ ℓ₀') v_l (.loc ℓ v_l) ℓ :=
        Or.inr ⟨hno_loc_shr_l, hno_mut_l, hfresh_l, rfl⟩
      by_cases hp : h.IsPrefixOf (h_merge.step .loc)
      · have hp_merge : h.IsPrefixOf h_merge := by
          rcases hp with rfl | hp_m
          · have hlook_inner : Ω_a.lookup (h_merge.step .loc) = some (.loc ℓ₀' v₀) := by
              simp [State.lookup, hlook_rel]
            rw [hlook_inner] at hlook; cases hlook
            exact False.elim ((hno_loc_shr ℓ₀' v₀).1 rfl)
          · exact hp_m
        have hunwrap : h.unwrapStepAt h_merge .loc = h :=
          Hole.unwrapStepAt_eq_self_of_not_step_isPrefixOf
            (Hole.not_step_isPrefixOf_of_isPrefixOf .loc hp_merge)
        rw [hunwrap] at hres_l hlook_l
        obtain ⟨hlook'_rel, v₁, hlook₁_h, _, hcomm₁⟩ :=
          State.wrap_loc_comm hlook hupd hlook_rel hupd_rel (Or.inl hp_merge)
        obtain ⟨_, v_c, hlook_c_h, _, hcomm_c⟩ :=
          State.wrap_loc_comm hlook hupd hlook_rel hclear_rel (Or.inl hp_merge)
        have hv_l_eq : v_l = v₁.substLoan ℓ₀ ℓ₀' := by
          have hlook_l' : (Ω₁.substLoan ℓ₀ ℓ₀').lookup h = some (v₁.substLoan ℓ₀ ℓ₀') := by
            rw [State.lookup_substLoan, hlook₁_h]; rfl
          exact Option.some.inj (hlook_l.symm.trans hlook_l')
        obtain ⟨Ω'₁, hwrap₁, _⟩ := State.update_lookup_self hlook₁_h (.loc ℓ v₁)
        obtain ⟨Ω'_clear, hwrap_c, _⟩ := State.update_lookup_self hlook_c_h (.loc ℓ v_c)
        have hupd'_rel := hcomm₁ hwrap₁
        have hclear'_rel := hcomm_c hwrap_c
        have hv_c_no₁ := State.lookup_not_containsNonPtrLoan hnoLoan hlook_c_h
        have hv_c_no₂ := State.lookup_not_containsNonPtrLoan hnoLoan' hlook_c_h
        have hloc_c_no₁ : (Val.loc ℓ v_c).containsNonPtrLoan ℓ₀ = Bool.false := by
          simp [Val.containsNonPtrLoan, hne_ℓ₀.symm, hv_c_no₁]
        have hloc_c_no₂ : (Val.loc ℓ v_c).containsNonPtrLoan ℓ₀' = Bool.false := by
          simp [Val.containsNonPtrLoan, hne_ℓ₀'.symm, hv_c_no₂]
        have hnoLoan₁' := State.update_not_containsNonPtrLoan hnoLoan hloc_c_no₁ hwrap_c
        have hnoLoan₂' := State.update_not_containsNonPtrLoan hnoLoan' hloc_c_no₂ hwrap_c
        have hwrap_l : (Ω₁.substLoan ℓ₀ ℓ₀').update h (.loc ℓ v_l) = some (Ω'₁.substLoan ℓ₀ ℓ₀') := by
          have h := State.update_substLoan hwrap₁ ℓ₀ ℓ₀'
          simpa [Val.substLoan, hbeq_ℓ₀', hv_l_eq] using h
        have hval_rel := ValStateRel.of_mergeLocs_ptr (ℓ := ℓ) hlook'_rel hupd'_rel hclear'_rel hnoLoan₁' hnoLoan₂'
        rw [hsubst_ℓ] at hval_rel
        exact ⟨ℓ, Ω'₁.substLoan ℓ₀ ℓ₀', ⟨h, v_l, .loc ℓ v_l, hres_l, hlook_l, hstep_l, hwrap_l⟩, hval_rel⟩
      · obtain ⟨_, hlook_l', hcomm⟩ :=
          StateRel.mergeLocs_of_not_isPrefixOf hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook hp
        have hv_l_eq : v_l = v.substLoan ℓ₀ ℓ₀' := Option.some.inj (hlook_l.symm.trans hlook_l')
        obtain ⟨hv_no₁, hv_no₂⟩ :=
          StateRel.mergeLocs_not_containsNonPtrLoan_r hlook_rel hclear_rel hnoLoan hnoLoan' hlook hp
        have hloc_no₁ : (Val.loc ℓ v).containsNonPtrLoan ℓ₀ = Bool.false := by
          simp [Val.containsNonPtrLoan, hne_ℓ₀.symm, hv_no₁]
        have hloc_no₂ : (Val.loc ℓ v).containsNonPtrLoan ℓ₀' = Bool.false := by
          simp [Val.containsNonPtrLoan, hne_ℓ₀'.symm, hv_no₂]
        obtain ⟨v₀', Ω'₁, Ω'_clear, _, hwrap_l, hlook'_rel, hupd'_rel, hclear'_rel, hnoLoan₁', hnoLoan₂', _⟩ :=
          hcomm hupd hloc_no₁ hloc_no₂
        have hwrap_l' : (Ω₁.substLoan ℓ₀ ℓ₀').update (h.unwrapStepAt h_merge .loc) (.loc ℓ v_l) =
            some (Ω'₁.substLoan ℓ₀ ℓ₀') := by
          simpa [Val.substLoan, hbeq_ℓ₀', hv_l_eq] using hwrap_l
        have hval_rel := ValStateRel.of_mergeLocs_ptr (ℓ := ℓ) hlook'_rel hupd'_rel hclear'_rel hnoLoan₁' hnoLoan₂'
        rw [hsubst_ℓ] at hval_rel
        exact ⟨ℓ, Ω'₁.substLoan ℓ₀ ℓ₀', ⟨_, v_l, .loc ℓ v_l, hres_l, hlook_l, hstep_l, hwrap_l'⟩, hval_rel⟩
  | @sharedLoanToLoc Ω_l Ω_a h_sloan ℓ₀ v₀ hloan_rel hupd_rel hnoBor_rel =>
    have hres_l := ResolvePlace.sharedLoanToLoc hloan_rel hupd_rel hnoBor_rel hres
    obtain ⟨v_l, hlook_l, hrel_v, _⟩ := StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hlook
    rcases hstep with ⟨v'', hv_eq, rfl⟩ | ⟨hno_loc_shr, hno_mut, hfresh, rfl⟩
    · rw [State.update_self_of_lookup hlook] at hupd; cases hupd
      obtain ⟨v''_l, hv_l_eq⟩ := hrel_v.pointer_reuse hv_eq
      exact ⟨ℓ, Ω_l, ⟨_, v_l, v_l, hres_l, hlook_l, Or.inl ⟨v''_l, hv_l_eq, rfl⟩, State.update_self_of_lookup hlook_l⟩,
        ValStateRel.of_sharedLoanToLoc_ptr hloan_rel hupd_rel hnoBor_rel⟩
    · have hloan_no_ℓ := State.lookup_not_containsLoan hfresh hloan_rel
      have hloc_no_ℓ : (Val.loc ℓ₀ v₀).containsLoan ℓ = Bool.false := hloan_no_ℓ
      have hfresh_l : Ω_l.FreshLoan ℓ := State.update_freshLoan hfresh hloc_no_ℓ hupd_rel
      obtain ⟨hno_loc_shr_l, hno_mut_l⟩ := hrel_v.pointer_non_loc hno_loc_shr hno_mut
      have hstep_l : PointerLocStep .hlplPlus Ω_l v_l (.loc ℓ v_l) ℓ :=
        Or.inr ⟨hno_loc_shr_l, hno_mut_l, hfresh_l, rfl⟩
      by_cases hp : h.IsPrefixOf h_sloan
      · have hrep : h.replaceStepAt h_sloan .loanShr .loc = h :=
          Hole.replaceStepAt_eq_self_of_not_step_isPrefixOf
            (Hole.not_step_isPrefixOf_of_isPrefixOf .loanShr hp)
        rw [hrep] at hres_l hlook_l
        obtain ⟨hloan'_rel, v₁_l, hlook₁_h, _, hcomm⟩ :=
          State.wrap_loc_comm hlook hupd hloan_rel hupd_rel (Or.inl hp)
        have hv₁_eq : v_l = v₁_l := Option.some.inj (hlook_l.symm.trans hlook₁_h)
        subst hv₁_eq
        obtain ⟨Ω'_l, hwrap_l, _⟩ := State.update_lookup_self hlook_l (.loc ℓ v_l)
        have hupd'_rel := hcomm hwrap_l
        have hv_l_noBor := State.lookup_not_containsBorrowShrRes hnoBor_rel hlook_l
        have hnoBor'_rel : ¬ Ω'_l.containsBorrowShrRes ℓ₀ :=
          State.update_not_containsBorrowShrRes (w := .loc ℓ v_l) hnoBor_rel hv_l_noBor hwrap_l
        exact ⟨ℓ, Ω'_l, ⟨h, v_l, .loc ℓ v_l, hres_l, hlook_l, hstep_l, hwrap_l⟩,
          ValStateRel.of_sharedLoanToLoc_ptr hloan'_rel hupd'_rel hnoBor'_rel⟩
      · obtain ⟨hlook_l', hcomm⟩ :=
          StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan_rel hupd_rel hnoBor_rel hlook hp
        have hv_eq : v = v_l := Option.some.inj (hlook_l'.symm.trans hlook_l)
        subst hv_eq
        have hv_noBor := State.lookup_not_containsBorrowShrRes hnoBor_rel hlook_l
        obtain ⟨v₀', Ω'_l, hwrap_l, hloan'_rel, hupd'_rel, hnoBor'_rel, _⟩ := hcomm hupd hv_noBor
        exact ⟨ℓ, Ω'_l, ⟨_, v, .loc ℓ v, hres_l, hlook_l, hstep_l, hwrap_l⟩,
          ValStateRel.of_sharedLoanToLoc_ptr hloan'_rel hupd'_rel hnoBor'_rel⟩
  | @subst Ω_a ℓ_new ℓ_old hfresh_new =>
    have hres_l := hres.substLoan ℓ_new ℓ_old
    have hlook_l : (Ω_a.substLoan ℓ_new ℓ_old).lookup h = some (v.substLoan ℓ_new ℓ_old) := by
      rw [State.lookup_substLoan, hlook]; rfl
    rcases hstep with ⟨v'', hv_eq, rfl⟩ | ⟨hno_loc_shr, hno_mut, hfresh, rfl⟩
    · rw [State.update_self_of_lookup hlook] at hupd; cases hupd
      have hupd_l : (Ω_a.substLoan ℓ_new ℓ_old).update h (v'.substLoan ℓ_new ℓ_old) =
          some (Ω_a.substLoan ℓ_new ℓ_old) :=
        State.update_self_of_lookup hlook_l
      have hv_no_new : v'.containsLoan ℓ_new = Bool.false :=
        State.lookup_not_containsLoan hfresh_new hlook
      have hptr_no_new : (Val.ptr ℓ).containsLoan ℓ_new = Bool.false := by
        rcases hv_eq with rfl | rfl <;>
          (simp only [Val.containsLoan, Bool.or_eq_false_iff] at hv_no_new; exact hv_no_new.1)
      have hstep_l : PointerLocStep .hlplPlus (Ω_a.substLoan ℓ_new ℓ_old)
          (v'.substLoan ℓ_new ℓ_old) (v'.substLoan ℓ_new ℓ_old)
          (if ℓ == ℓ_old then ℓ_new else ℓ) := by
        refine Or.inl ⟨v''.substLoan ℓ_new ℓ_old, ?_, rfl⟩
        rcases hv_eq with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hstate'_rel : StateRel (Ω_a.substLoan ℓ_new ℓ_old) Ω_a := .subst hfresh_new
      refine ⟨if ℓ == ℓ_old then ℓ_new else ℓ, Ω_a.substLoan ℓ_new ℓ_old,
        ⟨h, v'.substLoan ℓ_new ℓ_old, v'.substLoan ℓ_new ℓ_old, hres_l, hlook_l, hstep_l, hupd_l⟩,
        ⟨fun _ hu_r => hstate'_rel.eq_none_of_eq_none hu_r, fun u _ _ => ?_⟩⟩
      change StateRel ((Ω_a.substLoan ℓ_new ℓ_old).set (.unnamed u) ((Val.ptr ℓ).substLoan ℓ_new ℓ_old))
        (Ω_a.set (.unnamed u) (.ptr ℓ))
      rw [← State.set_substLoan]
      exact .subst (Ω_a.set_freshLoan hfresh_new (.unnamed u) hptr_no_new)
    · obtain ⟨ℓ_l, hgt, hfresh_a_ℓ_l⟩ :=
        State.exists_fresh_loan_gt Ω_a (max ℓ (max ℓ_new ℓ_old))
      simp only [Nat.max_lt] at hgt
      have hne_ℓ_l_ℓ : ℓ_l ≠ ℓ := Nat.ne_of_gt hgt.1
      have hne_ℓ_l_new : ℓ_l ≠ ℓ_new := Nat.ne_of_gt hgt.2.1
      have hne_ℓ_l_old : ℓ_l ≠ ℓ_old := Nat.ne_of_gt hgt.2.2
      have hbeq_ℓ_l_old : (ℓ_l == ℓ_old) = Bool.false := beq_false_of_ne hne_ℓ_l_old
      have hfresh_l : (Ω_a.substLoan ℓ_new ℓ_old).FreshLoan ℓ_l := by
        rintro ⟨id, w, hlook_id, hcon⟩
        simp only [State.substLoan_apply, Option.map_eq_some_iff] at hlook_id
        rcases hlook_id with ⟨u, hu, rfl⟩
        have hcon_u : u.containsLoan ℓ_l = Bool.false :=
          Ω_a.lookup_not_containsLoan hfresh_a_ℓ_l (h := .id id) hu
        have hcon_subst := Val.containsLoan_substLoan_false (ℓ₀' := ℓ_old) hcon_u hne_ℓ_l_new
        rw [hcon_subst] at hcon; contradiction
      obtain ⟨hno_loc_shr_l, hno_mut_l⟩ :=
        (ValMergeLocs.subst (ℓ := ℓ_new) (ℓ' := ℓ_old) (v₀ := .bot .unit) v).pointer_non_loc hno_loc_shr hno_mut
      have hstep_l : PointerLocStep .hlplPlus (Ω_a.substLoan ℓ_new ℓ_old)
          (v.substLoan ℓ_new ℓ_old) (.loc ℓ_l (v.substLoan ℓ_new ℓ_old)) ℓ_l :=
        Or.inr ⟨hno_loc_shr_l, hno_mut_l, hfresh_l, rfl⟩
      have hv_no_ℓ : v.containsLoan ℓ = Bool.false :=
        State.lookup_not_containsLoan hfresh hlook
      have hv_no_ℓ_l : v.containsLoan ℓ_l = Bool.false :=
        State.lookup_not_containsLoan hfresh_a_ℓ_l hlook
      have hv_no_new : v.containsLoan ℓ_new = Bool.false :=
        State.lookup_not_containsLoan hfresh_new hlook
      have hupd_m : Ω_a.update h (.loc ℓ_l v) = some (Ω'_r.substLoan ℓ_l ℓ) := by
        have hsub := State.update_substLoan hupd ℓ_l ℓ
        rw [State.substLoan_eq_self_of_freshLoan hfresh] at hsub
        simpa [Val.substLoan, Val.substLoan_eq_self_of_not_containsLoan hv_no_ℓ] using hsub
      have hupd_l : (Ω_a.substLoan ℓ_new ℓ_old).update h (.loc ℓ_l (v.substLoan ℓ_new ℓ_old)) =
          some ((Ω'_r.substLoan ℓ_l ℓ).substLoan ℓ_new ℓ_old) := by
        have hsub := State.update_substLoan hupd_m ℓ_new ℓ_old
        simpa [Val.substLoan, hbeq_ℓ_l_old] using hsub
      have hloc_no_ℓ_l : (Val.loc ℓ v).containsLoan ℓ_l = Bool.false := by
        simp [Val.containsLoan, hne_ℓ_l_ℓ, hv_no_ℓ_l]
      have hfresh'_r_ℓ_l : Ω'_r.FreshLoan ℓ_l :=
        State.update_freshLoan hfresh_a_ℓ_l hloc_no_ℓ_l hupd
      have hloc_m_no_new : (Val.loc ℓ_l v).containsLoan ℓ_new = Bool.false := by
        simp [Val.containsLoan, hne_ℓ_l_new.symm, hv_no_new]
      have hfresh_m_new : (Ω'_r.substLoan ℓ_l ℓ).FreshLoan ℓ_new :=
        State.update_freshLoan hfresh_new hloc_m_no_new hupd_m
      have hstate'_rel : StateRel ((Ω'_r.substLoan ℓ_l ℓ).substLoan ℓ_new ℓ_old) Ω'_r :=
        .trans (.subst hfresh_m_new) (.subst hfresh'_r_ℓ_l)
      refine ⟨ℓ_l, (Ω'_r.substLoan ℓ_l ℓ).substLoan ℓ_new ℓ_old,
        ⟨h, v.substLoan ℓ_new ℓ_old, .loc ℓ_l (v.substLoan ℓ_new ℓ_old), hres_l, hlook_l, hstep_l, hupd_l⟩,
        ⟨fun _ hu_r => hstate'_rel.eq_none_of_eq_none hu_r, fun u _ _ => ?_⟩⟩
      have hptr_ℓ_no_ℓ_l : (Val.ptr ℓ).containsLoan ℓ_l = Bool.false := by
        simp [Val.containsLoan, hne_ℓ_l_ℓ]
      have hptr_ℓ_l_no_new : (Val.ptr ℓ_l).containsLoan ℓ_new = Bool.false := by
        simp [Val.containsLoan, hne_ℓ_l_new.symm]
      have hrel₁ : StateRel ((Ω'_r.substLoan ℓ_l ℓ).set (.unnamed u) (.ptr ℓ_l))
          (Ω'_r.set (.unnamed u) (.ptr ℓ)) := by
        have hptr₁_eq : (Val.ptr ℓ).substLoan ℓ_l ℓ = .ptr ℓ_l := by simp [Val.substLoan]
        rw [← hptr₁_eq, ← State.set_substLoan]
        exact .subst (Ω'_r.set_freshLoan hfresh'_r_ℓ_l (.unnamed u) hptr_ℓ_no_ℓ_l)
      have hrel₂ : StateRel (((Ω'_r.substLoan ℓ_l ℓ).substLoan ℓ_new ℓ_old).set (.unnamed u) (.ptr ℓ_l))
          ((Ω'_r.substLoan ℓ_l ℓ).set (.unnamed u) (.ptr ℓ_l)) := by
        have hptr_eq : (Val.ptr ℓ_l).substLoan ℓ_new ℓ_old = .ptr ℓ_l := by
          simp [Val.substLoan, hbeq_ℓ_l_old]
        rw [← hptr_eq, ← State.set_substLoan, hptr_eq]
        exact .subst ((Ω'_r.substLoan ℓ_l ℓ).set_freshLoan hfresh_m_new (.unnamed u) hptr_ℓ_l_no_new)
      exact .trans hrel₂ hrel₁

theorem EvalRval.preserves_rel
    {Ω_l Ω_r Ω'_r : State} {rv : Rval} {v_r : Val}
    (hrel : StateRel Ω_l Ω_r)
    (heval : EvalRval .hlplPlus Ω_r rv v_r Ω'_r) :
    ∃ v_l Ω'_l,
      EvalRval .hlplPlus Ω_l rv v_l Ω'_l ∧
      ValStateRel v_l Ω'_l v_r Ω'_r := by
  cases heval with
  | op hop =>
    obtain ⟨v_l, Ω'_l, hop_l, hval_rel, _⟩ := hop.preserves_rel hrel
    exact ⟨v_l, Ω'_l, .op hop_l, hval_rel⟩
  | mutBorrow hm => simp at hm
  | sharedBorrow hm => simp at hm
  | reservedBorrow hm => simp at hm
  | pointer hm hk hres hlook hstep hupd =>
    obtain ⟨ℓ_l, Ω'_l, ⟨h_l, v_l, v'_l, hres_l, hlook_l, hstep_l, hupd_l⟩, hval_rel⟩ :=
      EvalRval.pointer_preserves_rel hrel hres hlook hstep hupd
    exact ⟨.ptr ℓ_l, Ω'_l, .pointer hm hk hres_l hlook_l hstep_l hupd_l, hval_rel⟩
  | unOpNeg hop =>
    obtain ⟨v_l, Ω'_l, hop_l, _, hlit⟩ := hop.preserves_rel hrel
    obtain ⟨rfl, hrel'⟩ := hlit _ rfl
    exact ⟨_, Ω'_l, .unOpNeg hop_l, ValStateRel.of_stateRel_no_loans hrel' (fun _ => rfl)⟩
  | unOpNot hop =>
    obtain ⟨v_l, Ω'_l, hop_l, _, hlit⟩ := hop.preserves_rel hrel
    obtain ⟨rfl, hrel'⟩ := hlit _ rfl
    exact ⟨_, Ω'_l, .unOpNot hop_l, ValStateRel.of_stateRel_no_loans hrel' (fun _ => rfl)⟩
  | binOpAdd hop₀ hop₁ =>
    obtain ⟨v₀_l, Ω₁_l, hop₀_l, _, hlit₀⟩ := hop₀.preserves_rel hrel
    obtain ⟨rfl, hrel₁⟩ := hlit₀ _ rfl
    obtain ⟨v₁_l, Ω₂_l, hop₁_l, _, hlit₁⟩ := hop₁.preserves_rel hrel₁
    obtain ⟨rfl, hrel₂⟩ := hlit₁ _ rfl
    exact ⟨_, Ω₂_l, .binOpAdd hop₀_l hop₁_l, ValStateRel.of_stateRel_no_loans hrel₂ (fun _ => rfl)⟩
  | binOpSub hop₀ hop₁ =>
    obtain ⟨v₀_l, Ω₁_l, hop₀_l, _, hlit₀⟩ := hop₀.preserves_rel hrel
    obtain ⟨rfl, hrel₁⟩ := hlit₀ _ rfl
    obtain ⟨v₁_l, Ω₂_l, hop₁_l, _, hlit₁⟩ := hop₁.preserves_rel hrel₁
    obtain ⟨rfl, hrel₂⟩ := hlit₁ _ rfl
    exact ⟨_, Ω₂_l, .binOpSub hop₀_l hop₁_l, ValStateRel.of_stateRel_no_loans hrel₂ (fun _ => rfl)⟩
  | binOpMul hop₀ hop₁ =>
    obtain ⟨v₀_l, Ω₁_l, hop₀_l, _, hlit₀⟩ := hop₀.preserves_rel hrel
    obtain ⟨rfl, hrel₁⟩ := hlit₀ _ rfl
    obtain ⟨v₁_l, Ω₂_l, hop₁_l, _, hlit₁⟩ := hop₁.preserves_rel hrel₁
    obtain ⟨rfl, hrel₂⟩ := hlit₁ _ rfl
    exact ⟨_, Ω₂_l, .binOpMul hop₀_l hop₁_l, ValStateRel.of_stateRel_no_loans hrel₂ (fun _ => rfl)⟩
  | binOpLe hop₀ hop₁ =>
    obtain ⟨v₀_l, Ω₁_l, hop₀_l, _, hlit₀⟩ := hop₀.preserves_rel hrel
    obtain ⟨rfl, hrel₁⟩ := hlit₀ _ rfl
    obtain ⟨v₁_l, Ω₂_l, hop₁_l, _, hlit₁⟩ := hop₁.preserves_rel hrel₁
    obtain ⟨rfl, hrel₂⟩ := hlit₁ _ rfl
    exact ⟨_, Ω₂_l, .binOpLe hop₀_l hop₁_l, ValStateRel.of_stateRel_no_loans hrel₂ (fun _ => rfl)⟩
  | binOpEq hop₀ hop₁ =>
    obtain ⟨v₀_l, Ω₁_l, hop₀_l, _, hlit₀⟩ := hop₀.preserves_rel hrel
    obtain ⟨rfl, hrel₁⟩ := hlit₀ _ rfl
    obtain ⟨v₁_l, Ω₂_l, hop₁_l, _, hlit₁⟩ := hop₁.preserves_rel hrel₁
    obtain ⟨rfl, hrel₂⟩ := hlit₁ _ rfl
    exact ⟨_, Ω₂_l, .binOpEq hop₀_l hop₁_l, ValStateRel.of_stateRel_no_loans hrel₂ (fun _ => rfl)⟩

/-! ## `Hole.swapHole`, `State.swap_comm`, and `AssignWrite.preserves_rel` -/

theorem Val.lookup_hasLoanOrLoc_false {v u : Val} {vh : ValHole}
    (hv : v.hasLoanOrLoc = Bool.false) (hlook : v.lookup vh = some u) :
    u.hasLoanOrLoc = Bool.false := by
  induction vh generalizing u with
  | here =>
    simp [Val.lookup] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.hasLoanOrLoc] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.hasLoanOrLoc] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ hleft; cases hlook
      simpa [Val.hasLoanOrLoc] using ih hleft
    · split at hlook <;> try contradiction
      rename_i v₀ hright; cases hlook
      simpa [Val.hasLoanOrLoc] using ih hright
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      simpa [Val.hasLoanOrLoc] using ih hbor
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; have hl := ih hloan; simp [Val.hasLoanOrLoc] at hl
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloc; have hl := ih hloc; simp [Val.hasLoanOrLoc] at hl

theorem Val.update_hasLoanOrLoc_false {v w v' : Val} {vh : ValHole}
    (hv : v.hasLoanOrLoc = Bool.false) (hw : w.hasLoanOrLoc = Bool.false)
    (hupd : v.update vh w = some v') :
    v'.hasLoanOrLoc = Bool.false := by
  induction vh generalizing w v' with
  | here =>
    simp [Val.update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.lookup_hasLoanOrLoc_false hv hpair
      simp [Val.hasLoanOrLoc] at hp
      exact ih (by simp [Val.hasLoanOrLoc, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.lookup_hasLoanOrLoc_false hv hpair
      simp [Val.hasLoanOrLoc] at hp
      exact ih (by simp [Val.hasLoanOrLoc, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simpa [Val.hasLoanOrLoc] using hw) hupd
    · split at hupd <;> try contradiction
      exact ih (by simpa [Val.hasLoanOrLoc] using hw) hupd
    · split at hupd <;> try contradiction
      exact ih (by simpa [Val.hasLoanOrLoc] using hw) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloan
      have hl := Val.lookup_hasLoanOrLoc_false hv hloan
      simp [Val.hasLoanOrLoc] at hl
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloc
      have hl := Val.lookup_hasLoanOrLoc_false hv hloc
      simp [Val.hasLoanOrLoc] at hl

@[simp]
theorem Val.substLoan_hasLoanOrLoc (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).hasLoanOrLoc = v.hasLoanOrLoc := by
  induction v <;> simp [Val.substLoan, Val.hasLoanOrLoc, *]

theorem State.base_ne_of_lookup_hasLoanOrLoc
    {Ω : State} {id : Ident} {w : Val} {h : Hole}
    (hid : ∀ v, Ω id = some v → v.hasLoanOrLoc = Bool.false)
    (hlook : Ω.lookup h = some w) (hw : w.hasLoanOrLoc = Bool.true) :
    h.base ≠ id := by
  intro heq
  obtain ⟨vh, h_eq⟩ := Hole.exists_id_append h
  rw [heq] at h_eq
  obtain ⟨v_id, hv_id⟩ := Ω.lookup_base_isSome hlook
  rw [heq] at hv_id
  have hroot : Ω.lookup (.id id) = some v_id := hv_id
  have hlook' : Ω.lookup ((Hole.id id).append vh) = some w := h_eq ▸ hlook
  rw [State.lookup_append hroot vh] at hlook'
  have hfalse := Val.lookup_hasLoanOrLoc_false (hid v_id hv_id) hlook'
  rw [hfalse] at hw
  contradiction

theorem StateRel.hasLoanOrLoc_false {Ω_l Ω_r : State} {id : Ident}
    (hrel : StateRel Ω_l Ω_r)
    (hr : ∀ v_r, Ω_r id = some v_r → v_r.hasLoanOrLoc = Bool.false) :
    ∀ v_l, Ω_l id = some v_l → v_l.hasLoanOrLoc = Bool.false := by
  induction hrel with
  | refl _ => exact hr
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hr)
  | @sharedReservedToPtr Ω_l Ω_r h_bor ℓ₀ v_bor hbor_rel _ hupd_rel =>
    intro v_l hv_l
    by_cases hbase : h_bor.base = id
    · obtain ⟨vh, h_eq⟩ := Hole.exists_id_append h_bor
      rw [hbase] at h_eq
      obtain ⟨v_r, hv_r⟩ := Ω_r.lookup_base_isSome hbor_rel
      rw [hbase] at hv_r
      have hroot : Ω_r.lookup (.id id) = some v_r := hv_r
      obtain ⟨v'_l, hv_upd, hupd_id⟩ := State.update_append_inv hroot vh (h_eq ▸ hupd_rel)
      have hv_l_eq : Ω_l id = some v'_l := by
        simpa [State.update, State.set_self] using congrArg (· id) (Option.some.inj hupd_id.symm)
      rw [hv_l] at hv_l_eq
      cases hv_l_eq
      exact Val.update_hasLoanOrLoc_false (hr v_r hv_r) rfl hv_upd
    · rw [State.update_apply_ne_base hupd_rel (Ne.symm hbase)] at hv_l
      exact hr v_l hv_l
  | @mutBorrowToPtr Ω_l Ω_r Ω₁ Ω₂ Ω₃ h_loan h_bor ℓ₀ τ₀ v₀ hloan_rel hbor_rel _ _ _ _ _ hupd₁ hupd₂ _ =>
    have hne_loan : h_loan.base ≠ id :=
      State.base_ne_of_lookup_hasLoanOrLoc hr hloan_rel rfl
    intro v_l hv_l
    rw [State.update_apply_ne_base hupd₂ (Ne.symm hne_loan)] at hv_l
    by_cases hbase : h_bor.base = id
    · obtain ⟨vh, h_eq⟩ := Hole.exists_id_append h_bor
      rw [hbase] at h_eq
      obtain ⟨v_r, hv_r⟩ := Ω_r.lookup_base_isSome hbor_rel
      rw [hbase] at hv_r
      have hroot : Ω_r.lookup (.id id) = some v_r := hv_r
      obtain ⟨v'_l, hv_upd, hupd_id⟩ := State.update_append_inv hroot vh (h_eq ▸ hupd₁)
      have hv_l_eq : Ω₃ id = some v'_l := by
        simpa [State.update, State.set_self] using congrArg (· id) (Option.some.inj hupd_id.symm)
      rw [hv_l] at hv_l_eq
      cases hv_l_eq
      exact Val.update_hasLoanOrLoc_false (hr v_r hv_r) rfl hv_upd
    · rw [State.update_apply_ne_base hupd₁ (Ne.symm hbase)] at hv_l
      exact hr v_l hv_l
  | sharedLoanToLoc hloan_rel hupd_rel _ =>
    have hne := State.base_ne_of_lookup_hasLoanOrLoc hr hloan_rel rfl
    intro v_l hv_l
    rw [State.update_apply_ne_base hupd_rel (Ne.symm hne)] at hv_l
    exact hr v_l hv_l
  | @mergeLocs Ω_r Ω₁ _ h_merge ℓ₀ ℓ₀' _ hlook_rel hupd_rel _ _ _ =>
    have hne := State.base_ne_of_lookup_hasLoanOrLoc hr hlook_rel rfl
    intro v_l hv_l
    simp only [State.substLoan_apply, Option.map_eq_some_iff] at hv_l
    obtain ⟨v₁, hv₁, rfl⟩ := hv_l
    rw [State.update_apply_ne_base hupd_rel (Ne.symm hne)] at hv₁
    simpa using hr v₁ hv₁
  | @removeAnon Ω_r u₀ _ _ _ _ =>
    intro v_l hv_l
    by_cases heq : id = .unnamed u₀
    · subst heq; simp at hv_l
    · rw [State.erase_ne Ω_r heq] at hv_l
      exact hr v_l hv_l
  | @subst Ω_r ℓ ℓ' _ =>
    intro v_l hv_l
    simp only [State.substLoan_apply, Option.map_eq_some_iff] at hv_l
    obtain ⟨v_r, hv_r, rfl⟩ := hv_l
    simpa using hr v_r hv_r

theorem StateRel.lookup_id_sizeof_eq {Ω_l Ω_r : State} {id : Ident} {v_l v_r : Val}
    (hrel : StateRel Ω_l Ω_r)
    (hl : Ω_l id = some v_l) (hr : Ω_r id = some v_r) :
    v_l.sizeof = v_r.sizeof := by
  induction hrel generalizing v_l v_r with
  | refl _ =>
    rw [hr] at hl; exact congrArg Val.sizeof (Option.some.inj hl.symm)
  | @trans Ω_a Ω_mid Ω_b h₁ h₂ ih₁ ih₂ =>
    cases hmid : Ω_mid id with
    | none =>
      have hl' := h₁.eq_none_of_eq_none hmid
      rw [hl] at hl'; contradiction
    | some v_mid =>
      exact (ih₁ hl hmid).trans (ih₂ hmid hr)
  | @sharedReservedToPtr Ω_l Ω_r h_bor ℓ₀ v_bor hbor_rel hv_bor hupd_rel =>
    have hlook_r : Ω_r.lookup (.id id) = some v_r := hr
    obtain ⟨v'_l, hlook_l, hrel_v⟩ :=
      StateRel.sharedReservedToPtr_lookup hbor_rel hv_bor hupd_rel hlook_r
    change Ω_l id = some v'_l at hlook_l
    rw [hl] at hlook_l; cases hlook_l
    exact hrel_v.sizeof_eq
  | @mutBorrowToPtr Ω_l Ω_r Ω₁ Ω₂ Ω₃ h_loan h_bor ℓ₀ τ₀ v₀ hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize_rel =>
    have hlook_r : Ω_r.lookup (.id id) = some v_r := hr
    obtain ⟨v'_l, hlook_l, hrel_v, _⟩ :=
      StateRel.mutBorrowToPtr_lookup hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize_rel hlook_r
    have hmove : (Hole.id id).moveMutBorAt h_bor h_loan = .id id := by
      unfold Hole.moveMutBorAt; rfl
    rw [hmove] at hlook_l
    change Ω_l id = some v'_l at hlook_l
    rw [hl] at hlook_l; cases hlook_l
    exact hrel_v.sizeof_eq
  | @removeAnon Ω_r u₀ _ _ _ _ =>
    by_cases heq : id = .unnamed u₀
    · subst heq; simp at hl
    · rw [State.erase_ne Ω_r heq] at hl
      rw [hr] at hl; exact congrArg Val.sizeof (Option.some.inj hl.symm)
  | @mergeLocs Ω_r Ω₁ Ω_clear h_merge ℓ₀ ℓ₀' v₀ hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' =>
    have hlook_r : Ω_r.lookup (.id id) = some v_r := hr
    obtain ⟨v'_l, hlook_l, hrel_v⟩ :=
      StateRel.mergeLocs_lookup hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' hlook_r
    have hunwrap : (Hole.id id).unwrapStepAt h_merge .loc = .id id := by
      unfold Hole.unwrapStepAt; rfl
    rw [hunwrap] at hlook_l
    change (Ω₁.substLoan ℓ₀ ℓ₀') id = some v'_l at hlook_l
    rw [hl] at hlook_l; cases hlook_l
    exact hrel_v.sizeof_eq
  | @sharedLoanToLoc Ω_l Ω_r h_sloan ℓ₀ v₀ hloan_rel hupd_rel hnoBor_rel =>
    have hlook_r : Ω_r.lookup (.id id) = some v_r := hr
    obtain ⟨v'_l, hlook_l, hrel_v, _⟩ :=
      StateRel.sharedLoanToLoc_lookup hloan_rel hupd_rel hnoBor_rel hlook_r
    have hrep : (Hole.id id).replaceStepAt h_sloan .loanShr .loc = .id id := by
      unfold Hole.replaceStepAt; rfl
    rw [hrep] at hlook_l
    change Ω_l id = some v'_l at hlook_l
    rw [hl] at hlook_l; cases hlook_l
    exact hrel_v.sizeof_eq
  | @subst Ω_r ℓ ℓ' _ =>
    simp only [State.substLoan_apply, Option.map_eq_some_iff] at hl
    rcases hl with ⟨v'_r, hv'_r, rfl⟩
    rw [hr] at hv'_r; cases hv'_r
    exact Val.sizeof_substLoan ℓ ℓ' v_r

theorem ValStateRel.sizeof_eq {v_l : Val} {Ω_l : State} {v_r : Val} {Ω_r : State}
    (hrel : ValStateRel v_l Ω_l v_r Ω_r) :
    v_l.sizeof = v_r.sizeof := by
  obtain ⟨u, hu_r⟩ := Ω_r.exists_fresh_unnamed
  have hu_l : Ω_l (.unnamed u) = none := hrel.1 u hu_r
  have hrel_u := hrel.2 u hu_l hu_r
  exact hrel_u.lookup_id_sizeof_eq (State.set_self _ _ _) (State.set_self _ _ _)

@[simp]
theorem Val.substLoan_hasOuterLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).hasOuterLoan = v.hasOuterLoan := by
  induction v <;> simp [Val.substLoan, Val.hasOuterLoan, *]

@[simp]
theorem Val.substLoan_hasOuterLoc (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).hasOuterLoc = v.hasOuterLoc := by
  induction v <;> simp [Val.substLoan, Val.hasOuterLoc, *]

@[simp]
theorem Val.substLoan_canOverwriteInAssign_hlplPlus (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).canOverwriteInAssign .hlplPlus = v.canOverwriteInAssign .hlplPlus := by
  simp [Val.canOverwriteInAssign]

/-- Map a hole `h_t` across an `AssignSwap` that swaps hole `h` and `.id (.unnamed u)`:
    - a hole `h.append vh` inside `h` moves to `(Hole.id (.unnamed u)).append vh`,
    - a hole `(Hole.id (.unnamed u)).append vh` inside `.unnamed u` moves to `h.append vh`,
    - any other hole (disjoint from `h` and with base `≠ .unnamed u`) is unchanged. -/
def Hole.swapHole (h_t h : Hole) (u : Unnamed) : Hole :=
  if h_t = h then
    .id (.unnamed u)
  else
    match h_t with
    | .id i => if i = .unnamed u then h else .id i
    | .step h' δ => .step (swapHole h' h u) δ

@[simp]
theorem Hole.swapHole_self (h : Hole) (u : Unnamed) :
    h.swapHole h u = .id (.unnamed u) := by
  unfold Hole.swapHole
  simp

theorem Hole.swapHole_id_unnamed {h : Hole} {u : Unnamed} (hne : h.base ≠ .unnamed u) :
    (Hole.id (.unnamed u)).swapHole h u = h := by
  have hne_id : Hole.id (.unnamed u) ≠ h := by
    intro heq; apply hne; rw [← heq]; rfl
  unfold Hole.swapHole
  simp [hne_id]

theorem Hole.swapHole_append_left {h : Hole} {u : Unnamed} (_hne : h.base ≠ .unnamed u) (vh : ValHole) :
    (h.append vh).swapHole h u = (Hole.id (.unnamed u)).append vh := by
  induction vh with
  | here => exact Hole.swapHole_self h u
  | step vh δ ih =>
    have hne_step : (h.append vh).step δ ≠ h := by
      intro heq
      have hd := congrArg Hole.depth heq
      simp [Hole.depth] at hd
      omega
    simp only [Hole.append]
    unfold Hole.swapHole
    simp [hne_step, ih]

theorem Hole.swapHole_append_unnamed {h : Hole} {u : Unnamed} (hne : h.base ≠ .unnamed u) (vh : ValHole) :
    ((Hole.id (.unnamed u)).append vh).swapHole h u = h.append vh := by
  induction vh with
  | here => exact Hole.swapHole_id_unnamed hne
  | step vh δ ih =>
    have hne_step : ((Hole.id (.unnamed u)).append vh).step δ ≠ h := by
      intro heq
      apply hne
      rw [← heq, Hole.base, Hole.base_append]
      rfl
    simp only [Hole.append]
    unfold Hole.swapHole
    simp [hne_step, ih]

theorem Hole.swapHole_eq_self {h_t h : Hole} {u : Unnamed}
    (hnot_pref : ¬ h.IsPrefixOf h_t) (hbase : h_t.base ≠ .unnamed u) :
    h_t.swapHole h u = h_t := by
  induction h_t with
  | id i =>
    have hne_h : Hole.id i ≠ h := fun heq => hnot_pref (heq ▸ Hole.isPrefixOf_refl _)
    have hne_u : i ≠ .unnamed u := hbase
    unfold Hole.swapHole
    simp [hne_h, hne_u]
  | step h' δ ih =>
    have hne_h : h'.step δ ≠ h := fun heq => hnot_pref (heq ▸ Hole.isPrefixOf_refl _)
    have hnot_pref' : ¬ h.IsPrefixOf h' := fun hp => hnot_pref (Or.inr hp)
    have hbase' : h'.base ≠ .unnamed u := hbase
    unfold Hole.swapHole
    simp [hne_h, ih hnot_pref' hbase']

theorem Hole.insideSharedValue_swapHole {h_t h : Hole} {u : Unnamed}
    (hbase : h_t.base ≠ .unnamed u) (hnotInShr : h_t.insideSharedValue = Bool.false) :
    (h_t.swapHole h u).insideSharedValue = Bool.false := by
  induction h_t with
  | id i =>
    by_cases heq : Hole.id i = h
    · subst heq; simp [Hole.swapHole, Hole.insideSharedValue]
    · have hne_u : i ≠ .unnamed u := hbase
      unfold Hole.swapHole
      simp [heq, hne_u, Hole.insideSharedValue]
  | step h' δ ih =>
    by_cases heq : h'.step δ = h
    · subst heq; simp [Hole.swapHole, Hole.insideSharedValue]
    · unfold Hole.swapHole
      simp only [heq, ↓reduceIte, Hole.insideSharedValue, Bool.or_eq_false_iff] at hnotInShr ⊢
      exact ⟨hnotInShr.1, ih hbase hnotInShr.2⟩

theorem State.set_freshLoan_inv {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hfresh : (Ω.set id v).FreshLoan ℓ) (hid : Ω id = none) :
    Ω.FreshLoan ℓ ∧ v.containsLoan ℓ = Bool.false := by
  refine ⟨?_, ?_⟩
  · rintro ⟨id', w, hw, hcon⟩
    have hne : id' ≠ id := by rintro rfl; rw [hid] at hw; contradiction
    exact hfresh ⟨id', w, by rwa [Ω.set_ne v hne], hcon⟩
  · cases hcon : v.containsLoan ℓ with
    | false => rfl
    | true => exact False.elim (hfresh ⟨id, v, Ω.set_self id v, hcon⟩)

theorem State.set_not_containsBorrowShrRes_inv {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hno : ¬ (Ω.set id v).containsBorrowShrRes ℓ) (hid : Ω id = none) :
    ¬ Ω.containsBorrowShrRes ℓ ∧ v.containsBorrowShrRes ℓ = Bool.false := by
  refine ⟨?_, ?_⟩
  · rintro ⟨id', w, hw, hcon⟩
    have hne : id' ≠ id := by rintro rfl; rw [hid] at hw; contradiction
    exact hno ⟨id', w, by rwa [Ω.set_ne v hne], hcon⟩
  · cases hcon : v.containsBorrowShrRes ℓ with
    | false => rfl
    | true => exact False.elim (hno ⟨id, v, Ω.set_self id v, hcon⟩)

theorem State.set_not_containsNonPtrLoan_inv {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hno : ¬ (Ω.set id v).containsNonPtrLoan ℓ) (hid : Ω id = none) :
    ¬ Ω.containsNonPtrLoan ℓ ∧ v.containsNonPtrLoan ℓ = Bool.false := by
  refine ⟨?_, ?_⟩
  · rintro ⟨id', w, hw, hcon⟩
    have hne : id' ≠ id := by rintro rfl; rw [hid] at hw; contradiction
    exact hno ⟨id', w, by rwa [Ω.set_ne v hne], hcon⟩
  · cases hcon : v.containsNonPtrLoan ℓ with
    | false => rfl
    | true => exact False.elim (hno ⟨id, v, Ω.set_self id v, hcon⟩)

theorem State.swap_freshLoan {Ω₁ Ω₂ : State} {h : Hole} {u : Unnamed} {v v_p : Val} {ℓ : Loan}
    (hu : Ω₁ (.unnamed u) = none)
    (hlook : Ω₁.lookup h = some v_p)
    (hupd : Ω₁.update h v = some Ω₂)
    (hfresh : (Ω₁.set (.unnamed u) v).FreshLoan ℓ) :
    (Ω₂.set (.unnamed u) v_p).FreshLoan ℓ := by
  obtain ⟨hfresh₁, hv⟩ := State.set_freshLoan_inv hfresh hu
  have hv_p := State.lookup_not_containsLoan hfresh₁ hlook
  have hfresh₂ := State.update_freshLoan hfresh₁ hv hupd
  exact State.set_freshLoan hfresh₂ (.unnamed u) hv_p

theorem State.swap_not_containsBorrowShrRes {Ω₁ Ω₂ : State} {h : Hole} {u : Unnamed} {v v_p : Val} {ℓ : Loan}
    (hu : Ω₁ (.unnamed u) = none)
    (hlook : Ω₁.lookup h = some v_p)
    (hupd : Ω₁.update h v = some Ω₂)
    (hno : ¬ (Ω₁.set (.unnamed u) v).containsBorrowShrRes ℓ) :
    ¬ (Ω₂.set (.unnamed u) v_p).containsBorrowShrRes ℓ := by
  obtain ⟨hno₁, hv⟩ := State.set_not_containsBorrowShrRes_inv hno hu
  have hv_p := State.lookup_not_containsBorrowShrRes hno₁ hlook
  have hno₂ := State.update_not_containsBorrowShrRes hno₁ hv hupd
  exact State.set_not_containsBorrowShrRes hno₂ (.unnamed u) hv_p

theorem State.swap_not_containsNonPtrLoan {Ω₁ Ω₂ : State} {h : Hole} {u : Unnamed} {v v_p : Val} {ℓ : Loan}
    (hu : Ω₁ (.unnamed u) = none)
    (hlook : Ω₁.lookup h = some v_p)
    (hupd : Ω₁.update h v = some Ω₂)
    (hno : ¬ (Ω₁.set (.unnamed u) v).containsNonPtrLoan ℓ) :
    ¬ (Ω₂.set (.unnamed u) v_p).containsNonPtrLoan ℓ := by
  obtain ⟨hno₁, hv⟩ := State.set_not_containsNonPtrLoan_inv hno hu
  have hv_p := State.lookup_not_containsNonPtrLoan hno₁ hlook
  have hno₂ := State.update_not_containsNonPtrLoan hno₁ hv hupd
  exact State.set_not_containsNonPtrLoan hno₂ (.unnamed u) hv_p

/-- Single commutation lemma for `AssignSwap`: any lookup and update at a hole `h_t` in
    `Ω₁.set (.unnamed u) v` (with `h.IsPrefixOf h_t ∨ h.Disjoint h_t`) commutes across the swap
    with `h` to `h_t.swapHole h u` in `Ω₂.set (.unnamed u) v_p`. -/
theorem State.swap_comm
    {Ω₁ Ω₂ : State} {h h_t : Hole} {u : Unnamed} {v v_p u_t : Val}
    (hu : Ω₁ (.unnamed u) = none)
    (hlook_h : Ω₁.lookup h = some v_p)
    (hupd_h : Ω₁.update h v = some Ω₂)
    (hlook_t : (Ω₁.set (.unnamed u) v).lookup h_t = some u_t)
    (hrel_h : h.IsPrefixOf h_t ∨ h.Disjoint h_t) :
    (Ω₂.set (.unnamed u) v_p).lookup (h_t.swapHole h u) = some u_t ∧
      ∀ {w_t : Val} {Ω_in' : State},
        (Ω₁.set (.unnamed u) v).update h_t w_t = some Ω_in' →
        ∃ v' v_p' Ω₁' Ω₂',
          Ω_in' = Ω₁'.set (.unnamed u) v' ∧
          Ω₁' (.unnamed u) = none ∧
          ((h_t.base = .unnamed u ∧ Ω₁' = Ω₁ ∧ v_p' = v_p) ∨
            (h_t.base ≠ .unnamed u ∧ v' = v ∧ Ω₁.update h_t w_t = some Ω₁')) ∧
          (v' = v ∨ ∃ vh, v.lookup vh = some u_t ∧ v.update vh w_t = some v') ∧
          Ω₁'.lookup h = some v_p' ∧
          (v_p' = v_p ∨ ∃ vh, v_p.lookup vh = some u_t ∧ v_p.update vh w_t = some v_p') ∧
          Ω₁'.update h v' = some Ω₂' ∧
          (Ω₂.set (.unnamed u) v_p).update (h_t.swapHole h u) w_t =
            some (Ω₂'.set (.unnamed u) v_p') := by
  have hne_h : h.base ≠ .unnamed u := by
    intro heq
    obtain ⟨w, hw⟩ := Ω₁.lookup_base_isSome hlook_h
    rw [heq, hu] at hw; contradiction
  have hlook₂_h : Ω₂.lookup h = some v := State.lookup_of_update hupd_h
  by_cases hbase_t : h_t.base = .unnamed u
  · obtain ⟨vh, h_t_eq⟩ := Hole.exists_id_append h_t
    rw [hbase_t] at h_t_eq
    subst h_t_eq
    have hroot₁ : (Ω₁.set (.unnamed u) v).lookup (.id (.unnamed u)) = some v :=
      Ω₁.set_self (.unnamed u) v
    have hv_vh : v.lookup vh = some u_t := by
      rw [← State.lookup_append hroot₁ vh]; exact hlook_t
    have hsw : ((Hole.id (.unnamed u)).append vh).swapHole h u = h.append vh :=
      Hole.swapHole_append_unnamed hne_h vh
    have hne_app : (h.append vh).base ≠ .unnamed u := by
      rw [Hole.base_append]; exact hne_h
    have hlook_sw : (Ω₂.set (.unnamed u) v_p).lookup (((Hole.id (.unnamed u)).append vh).swapHole h u) = some u_t := by
      rw [hsw, Ω₂.lookup_set_ne_base v_p hne_app, State.lookup_append hlook₂_h vh, hv_vh]
    refine ⟨hlook_sw, ?_⟩
    intro w_t Ω_in' hupd_t
    obtain ⟨v', hv_upd, hupd_root⟩ := State.update_append_inv hroot₁ vh hupd_t
    have hΩ_in' : Ω_in' = Ω₁.set (.unnamed u) v' := by
      change some ((Ω₁.set (.unnamed u) v).set (.unnamed u) v') = some Ω_in' at hupd_root
      rw [State.set_set_self] at hupd_root
      exact Option.some.inj hupd_root.symm
    obtain ⟨Ω₂', hupd_h', _⟩ := State.update_lookup_self hlook_h v'
    have hupd_sw : (Ω₂.set (.unnamed u) v_p).update (((Hole.id (.unnamed u)).append vh).swapHole h u) w_t =
        some (Ω₂'.set (.unnamed u) v_p) := by
      rw [hsw, Ω₂.update_set_ne_base v_p w_t hne_app,
          State.update_append hlook₂_h vh hv_upd, State.update_idem hupd_h, hupd_h']
      rfl
    exact ⟨v', v_p, Ω₁, Ω₂', hΩ_in', hu, Or.inl ⟨hbase_t, rfl, rfl⟩,
      Or.inr ⟨vh, hv_vh, hv_upd⟩, hlook_h, Or.inl rfl, hupd_h', hupd_sw⟩
  · have hlook₁_t : Ω₁.lookup h_t = some u_t := by
      rwa [Ω₁.lookup_set_ne_base v hbase_t] at hlook_t
    rcases hrel_h with hp | hdisj
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      have hv_p_vh : v_p.lookup vh = some u_t := by
        rw [← State.lookup_append hlook_h vh]; exact hlook₁_t
      have hsw : (h.append vh).swapHole h u = (Hole.id (.unnamed u)).append vh :=
        Hole.swapHole_append_left hne_h vh
      have hroot₂ : (Ω₂.set (.unnamed u) v_p).lookup (.id (.unnamed u)) = some v_p :=
        Ω₂.set_self (.unnamed u) v_p
      have hlook_sw : (Ω₂.set (.unnamed u) v_p).lookup ((h.append vh).swapHole h u) = some u_t := by
        rw [hsw, State.lookup_append hroot₂ vh, hv_p_vh]
      refine ⟨hlook_sw, ?_⟩
      intro w_t Ω_in' hupd_t
      rw [Ω₁.update_set_ne_base v w_t hbase_t] at hupd_t
      obtain ⟨Ω₁', hupd₁_t, rfl⟩ := Option.map_eq_some_iff.mp hupd_t
      obtain ⟨v_p', hv_p_upd, hupd₁_h⟩ := State.update_append_inv hlook_h vh hupd₁_t
      have hu₁' : Ω₁' (.unnamed u) = none :=
        (Ω₁.update_eq_none_iff hlook_h hupd₁_h (.unnamed u)).mpr hu
      have hlook₁'_h : Ω₁'.lookup h = some v_p' := State.lookup_of_update hupd₁_h
      have hupd₁'_h : Ω₁'.update h v = some Ω₂ := by
        rw [State.update_idem hupd₁_h, hupd_h]
      have hupd_sw : (Ω₂.set (.unnamed u) v_p).update ((h.append vh).swapHole h u) w_t =
          some (Ω₂.set (.unnamed u) v_p') := by
        rw [hsw, State.update_append hroot₂ vh hv_p_upd]
        change some ((Ω₂.set (.unnamed u) v_p).set (.unnamed u) v_p') = some (Ω₂.set (.unnamed u) v_p')
        rw [State.set_set_self]
      exact ⟨v, v_p', Ω₁', Ω₂, rfl, hu₁', Or.inr ⟨hbase_t, rfl, hupd₁_t⟩,
        Or.inl rfl, hlook₁'_h, Or.inr ⟨vh, hv_p_vh, hv_p_upd⟩, hupd₁'_h, hupd_sw⟩
    · have hsw : h_t.swapHole h u = h_t := Hole.swapHole_eq_self hdisj.1 hbase_t
      have hlook₂_t : Ω₂.lookup h_t = some u_t := by
        rw [State.lookup_of_update_disjoint hdisj hupd_h, hlook₁_t]
      have hlook_sw : (Ω₂.set (.unnamed u) v_p).lookup (h_t.swapHole h u) = some u_t := by
        rw [hsw, Ω₂.lookup_set_ne_base v_p hbase_t, hlook₂_t]
      refine ⟨hlook_sw, ?_⟩
      intro w_t Ω_in' hupd_t
      rw [Ω₁.update_set_ne_base v w_t hbase_t] at hupd_t
      obtain ⟨Ω₁', hupd₁_t, rfl⟩ := Option.map_eq_some_iff.mp hupd_t
      have hu₁' : Ω₁' (.unnamed u) = none :=
        (Ω₁.update_eq_none_iff hlook₁_t hupd₁_t (.unnamed u)).mpr hu
      have hlook₁'_h : Ω₁'.lookup h = some v_p := by
        rw [State.lookup_of_update_disjoint hdisj.symm hupd₁_t, hlook_h]
      obtain ⟨Ω₂', hupd₂_t, hupd₁'_h⟩ := State.update_comm_of_disjoint hdisj hupd_h hupd₁_t
      have hupd_sw : (Ω₂.set (.unnamed u) v_p).update (h_t.swapHole h u) w_t =
          some (Ω₂'.set (.unnamed u) v_p) := by
        rw [hsw, Ω₂.update_set_ne_base v_p w_t hbase_t, hupd₂_t]
        rfl
      exact ⟨v, v_p, Ω₁', Ω₂', rfl, hu₁', Or.inr ⟨hbase_t, rfl, hupd₁_t⟩,
        Or.inl rfl, hlook₁'_h, Or.inl rfl, hupd₁'_h, hupd_sw⟩

theorem Hole.prefix_or_disjoint_of_lookup_isAtomic
    {Ω₁ : State} {h h_t : Hole} {u : Unnamed} {v v_p u_t : Val}
    (hu : Ω₁ (.unnamed u) = none)
    (hlook_h : Ω₁.lookup h = some v_p)
    (hlook_t : (Ω₁.set (.unnamed u) v).lookup h_t = some u_t)
    (hatom : u_t.IsAtomic) :
    h.IsPrefixOf h_t ∨ h.Disjoint h_t := by
  have hne_h : h.base ≠ .unnamed u := by
    intro heq
    obtain ⟨w, hw⟩ := Ω₁.lookup_base_isSome hlook_h
    rw [heq, hu] at hw; contradiction
  by_cases hbase_t : h_t.base = .unnamed u
  · right
    refine ⟨fun hp => hne_h (by rw [Hole.base_eq_of_isPrefixOf hp, hbase_t]),
            fun hp => hne_h (by rw [← Hole.base_eq_of_isPrefixOf hp, hbase_t])⟩
  · rw [Ω₁.lookup_set_ne_base v hbase_t] at hlook_t
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_t hatom hlook_h with ⟨vh, h_eq⟩ | hdisj
    · left; exact Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩
    · right; exact hdisj.symm

theorem Val.canOverwriteInAssign_of_swap_comm {v_p v_p' u_t w_t : Val}
    (hv_p : v_p.canOverwriteInAssign .hlplPlus = Bool.true)
    (himp : u_t.canOverwriteInAssign .hlplPlus = Bool.true →
      w_t.canOverwriteInAssign .hlplPlus = Bool.true)
    (hstep : v_p' = v_p ∨ ∃ vh, v_p.lookup vh = some u_t ∧ v_p.update vh w_t = some v_p') :
    v_p'.canOverwriteInAssign .hlplPlus = Bool.true := by
  rcases hstep with rfl | ⟨vh, hlook, hupd⟩
  · exact hv_p
  · exact Val.update_canOverwriteInAssign_hlplPlus hv_p hlook himp hupd

theorem Val.sizeof_of_swap_comm {w w' u_t w_t : Val}
    (hstep : w' = w ∨ ∃ vh, w.lookup vh = some u_t ∧ w.update vh w_t = some w')
    (hw_t : w_t.sizeof = u_t.sizeof) :
    w'.sizeof = w.sizeof := by
  rcases hstep with rfl | ⟨vh, hlook, hupd⟩
  · rfl
  · exact Val.update_sizeof_eq hlook hupd hw_t

theorem State.erase_set_comm (Ω : State) {id₁ id₂ : Ident} (v : Val) (hne : id₁ ≠ id₂) :
    (Ω.set id₁ v).erase id₂ = (Ω.erase id₂).set id₁ v := by
  ext id'
  simp only [State.set_apply, State.erase_apply]
  by_cases h₁ : id' == id₁ <;> by_cases h₂ : id' == id₂
  · have e₁ := LawfulBEq.eq_of_beq h₁
    have e₂ := LawfulBEq.eq_of_beq h₂
    exact False.elim (hne (e₁.symm.trans e₂))
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · simp [h₁, h₂]

theorem StateRel.mergeLocs_not_containsNonPtrLoan_of_not_isPrefixOf
    {Ω_r Ω_clear : State} {h_merge h : Hole} {ℓ₀ ℓ₀' : Loan} {v₀ u : Val}
    (hlook_rel : Ω_r.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)))
    (hclear_rel : Ω_r.update h_merge v₀ = some Ω_clear)
    (hnoLoan : ¬ Ω_clear.containsNonPtrLoan ℓ₀)
    (hnoLoan' : ¬ Ω_clear.containsNonPtrLoan ℓ₀')
    (hlook : Ω_r.lookup h = some u)
    (hnot_pref : ¬ h.IsPrefixOf (h_merge.step .loc)) :
    u.containsNonPtrLoan ℓ₀ = Bool.false ∧ u.containsNonPtrLoan ℓ₀' = Bool.false := by
  have hunary₁ : ∀ δ, δ ≠ .loc → (Val.loc ℓ₀ (.loc ℓ₀' v₀)).lookup (.step .here δ) = none := by
    intro δ hne; cases δ <;> try rfl
    exact False.elim (hne rfl)
  have hnot_pref_outer : ¬ h.IsPrefixOf h_merge := fun hp => hnot_pref (Or.inr hp)
  rcases Hole.trichotomy_of_lookup_unary hlook_rel hunary₁ hlook with ⟨vh, h_eq⟩ | ⟨vh, rfl⟩ | hdisj
  · exact False.elim (hnot_pref_outer (Hole.isPrefixOf_iff_append.mpr ⟨vh, h_eq⟩))
  · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hnot_pref (Hole.isPrefixOf_refl _))
    · have hlook_inner : Ω_r.lookup (h_merge.step .loc) = some (.loc ℓ₀' v₀) := by
        simp [State.lookup, hlook_rel]
      have hδ : δ = .loc := by
        cases δ <;> try rfl
        all_goals
          rw [State.lookup_append hlook_inner, Val.lookup_prepend] at hlook
          simp [Val.lookup] at hlook
      subst hδ
      rw [Hole.append_prepend] at hlook
      have hlook_step₂ : Ω_r.lookup ((h_merge.step .loc).step .loc) = some v₀ := by
        simp [State.lookup, hlook_rel]
      have hv₀_vh : v₀.lookup vh' = some u := by
        rw [← State.lookup_append hlook_step₂ vh']; exact hlook
      have hlook_clear_m : Ω_clear.lookup h_merge = some v₀ :=
        State.lookup_of_update hclear_rel
      have hlook_clear : Ω_clear.lookup (h_merge.append vh') = some u := by
        rw [State.lookup_append hlook_clear_m vh', hv₀_vh]
      exact ⟨State.lookup_not_containsNonPtrLoan hnoLoan hlook_clear,
             State.lookup_not_containsNonPtrLoan hnoLoan' hlook_clear⟩
  · have hlook_clear : Ω_clear.lookup h = some u := by
      rw [State.lookup_of_update_disjoint hdisj hclear_rel, hlook]
    exact ⟨State.lookup_not_containsNonPtrLoan hnoLoan hlook_clear,
           State.lookup_not_containsNonPtrLoan hnoLoan' hlook_clear⟩

/-- Intermediate swapped-assignment relation (Section 3.3 / Appendix A of arXiv:2404.02680):
    `Ω_in = Ω₁[_u ↦ v]` (with `_u ∉ dom(Ω₁)`), `p` resolves to `h` in `Ω₁` with value `v_p`
    satisfying `canOverwriteInAssign .hlplPlus`, `Ω₁[h ← v] = Ω₂`, and `Ω₃ = Ω₂[_u ↦ v_p]`. -/
def AssignSwap (u : Unnamed) (p : Place) (Ω_in Ω₃ : State) : Prop :=
  ∃ v Ω₁ h v_p Ω₂,
    Ω_in = Ω₁.set (.unnamed u) v ∧
    Ω₁ (.unnamed u) = none ∧
    ResolvePlace .hlplPlus Ω₁ .mut p h ∧
    Ω₁.lookup h = some v_p ∧
    v_p.canOverwriteInAssign .hlplPlus = Bool.true ∧
    Ω₁.update h v = some Ω₂ ∧
    Ω₃ = Ω₂.set (.unnamed u) v_p ∧
    v_p.sizeof = p.ty.sizeof ∧
    v.sizeof = p.ty.sizeof

theorem AssignSwap.preserves_rel {u : Unnamed} {p : Place} {Ω_in_l Ω_in_r Ω₃_r : State}
    (hrel : StateRel Ω_in_l Ω_in_r)
    (hu_l : Ω_in_l (.unnamed u) ≠ none)
    (hu_r : ∀ w, Ω_in_r (.unnamed u) = some w → w.hasLoanOrLoc = Bool.false)
    (hswap : AssignSwap u p Ω_in_r Ω₃_r) :
    ∃ Ω₃_l, AssignSwap u p Ω_in_l Ω₃_l ∧ StateRel Ω₃_l Ω₃_r := by
  induction hrel generalizing Ω₃_r with
  | refl Ω =>
    exact ⟨Ω₃_r, hswap, .refl Ω₃_r⟩
  | @trans Ω_a Ω_mid Ω_b h₁ h₂ ih₁ ih₂ =>
    have hu_mid_ne : Ω_mid (.unnamed u) ≠ none :=
      fun hnone => hu_l (h₁.eq_none_of_eq_none hnone)
    have hu_mid_noloan : ∀ w, Ω_mid (.unnamed u) = some w → w.hasLoanOrLoc = Bool.false :=
      h₂.hasLoanOrLoc_false hu_r
    obtain ⟨Ω₃_mid, hswap_mid, hrel_mid⟩ := ih₂ hu_mid_ne hu_r hswap
    obtain ⟨Ω₃_l, hswap_l, hrel_l⟩ := ih₁ hu_l hu_mid_noloan hswap_mid
    exact ⟨Ω₃_l, hswap_l, .trans hrel_l hrel_mid⟩
  | @sharedReservedToPtr Ω_in_l Ω_in_r h_bor ℓ₀ v_bor hbor_rel hv_bor hupd_rel =>
    rcases hswap with ⟨v, Ω₁, h, v_p, Ω₂, hΩ_in, hu₁, hres, hlook_h, hvalid, hupd_h, rfl, hsize_p, hsize_v⟩
    subst hΩ_in
    have hatom : v_bor.IsAtomic := by
      rcases hv_bor with rfl | rfl
      · exact Val.isAtomic_borrowShr ℓ₀
      · exact Val.isAtomic_borrowRes ℓ₀
    have hrel_h := Hole.prefix_or_disjoint_of_lookup_isAtomic hu₁ hlook_h hbor_rel hatom
    obtain ⟨hlook_sw, hcomm⟩ := State.swap_comm hu₁ hlook_h hupd_h hbor_rel hrel_h
    obtain ⟨v', v_p', Ω₁', Ω₂', rfl, hu₁', hcases₁, hv', hlook₁'_h, hv_p', hupd₁'_h, hupd_sw⟩ :=
      hcomm hupd_rel
    have hvalid' := Val.canOverwriteInAssign_of_swap_comm hvalid (fun _ => rfl) hv_p'
    have hw_size : (Val.ptr ℓ₀).sizeof = v_bor.sizeof := by
      rcases hv_bor with rfl | rfl <;> rfl
    have hsize_v' : v'.sizeof = p.ty.sizeof :=
      (Val.sizeof_of_swap_comm hv' hw_size).trans hsize_v
    have hsize_p' : v_p'.sizeof = p.ty.sizeof :=
      (Val.sizeof_of_swap_comm hv_p' hw_size).trans hsize_p
    have hres' : ResolvePlace .hlplPlus Ω₁' .mut p h := by
      rcases hcases₁ with ⟨_, rfl, _⟩ | ⟨hbase, _, hupd₁_bor⟩
      · exact hres
      · have hbor₁ : Ω₁.lookup h_bor = some v_bor := by
          rwa [Ω₁.lookup_set_ne_base v hbase] at hbor_rel
        exact ResolvePlace.sharedReservedToPtr hbor₁ hv_bor hupd₁_bor hres
    exact ⟨Ω₂'.set (.unnamed u) v_p',
      ⟨v', Ω₁', h, v_p', Ω₂', rfl, hu₁', hres', hlook₁'_h, hvalid', hupd₁'_h, rfl, hsize_p', hsize_v'⟩,
      .sharedReservedToPtr hlook_sw hv_bor hupd_sw⟩
  | @sharedLoanToLoc Ω_in_l Ω_in_r h_sloan ℓ₀ v₀ hloan_rel hupd_rel hnoBor_rel =>
    rcases hswap with ⟨v, Ω₁, h, v_p, Ω₂, hΩ_in, hu₁, hres, hlook_h, hvalid, hupd_h, rfl, hsize_p, hsize_v⟩
    subst hΩ_in
    have hne_sloan : h_sloan.base ≠ .unnamed u :=
      State.base_ne_of_lookup_hasLoanOrLoc hu_r hloan_rel rfl
    have hloan₁ : Ω₁.lookup h_sloan = some (.loanShr ℓ₀ v₀) := by
      rwa [Ω₁.lookup_set_ne_base v hne_sloan] at hloan_rel
    by_cases hp : h.IsPrefixOf h_sloan
    · obtain ⟨hlook_sw, hcomm⟩ := State.swap_comm hu₁ hlook_h hupd_h hloan_rel (Or.inl hp)
      obtain ⟨v', v_p', Ω₁', Ω₂', hΩ_in_l, hu₁', hcases₁, hv', hlook₁'_h, hv_p', hupd₁'_h, hupd_sw⟩ :=
        hcomm hupd_rel
      rcases hcases₁ with ⟨hcon, _⟩ | ⟨_, hv'_eq, hupd₁_sloan⟩
      · exact False.elim (hne_sloan hcon)
      subst hv'_eq hΩ_in_l
      have hnoBor_sw : ¬ (Ω₂'.set (.unnamed u) v_p').containsBorrowShrRes ℓ₀ :=
        State.swap_not_containsBorrowShrRes hu₁' hlook₁'_h hupd₁'_h hnoBor_rel
      have hvalid' := Val.canOverwriteInAssign_of_swap_comm hvalid
        (fun h => by simp [Val.canOverwriteInAssign, Val.hasOuterLoan] at h) hv_p'
      have hsize_v' : v'.sizeof = p.ty.sizeof :=
        (Val.sizeof_of_swap_comm hv' rfl).trans hsize_v
      have hsize_p' : v_p'.sizeof = p.ty.sizeof :=
        (Val.sizeof_of_swap_comm hv_p' rfl).trans hsize_p
      obtain ⟨hnoBor₁', _⟩ := State.set_not_containsBorrowShrRes_inv hnoBor_rel hu₁'
      have hres' := ResolvePlace.sharedLoanToLoc hloan₁ hupd₁_sloan hnoBor₁' hres
      rw [Hole.replaceStepAt_eq_self_of_not_step_isPrefixOf
        (Hole.not_step_isPrefixOf_of_isPrefixOf .loanShr hp)] at hres'
      exact ⟨Ω₂'.set (.unnamed u) v_p',
        ⟨v', Ω₁', h, v_p', Ω₂', rfl, hu₁', hres', hlook₁'_h, hvalid', hupd₁'_h, rfl, hsize_p', hsize_v'⟩,
        .sharedLoanToLoc hlook_sw hupd_sw hnoBor_sw⟩
    · rw [Ω₁.update_set_ne_base v (.loc ℓ₀ v₀) hne_sloan] at hupd_rel
      obtain ⟨Ω₁_l, hupd₁_sloan, rfl⟩ := Option.map_eq_some_iff.mp hupd_rel
      have hu₁_l : Ω₁_l (.unnamed u) = none :=
        (Ω₁.update_eq_none_iff hloan₁ hupd₁_sloan (.unnamed u)).mpr hu₁
      obtain ⟨hnoBor₁_l, hv_noBor⟩ := State.set_not_containsBorrowShrRes_inv hnoBor_rel hu₁_l
      obtain ⟨hlook₁_l, hcomm₁⟩ :=
        StateRel.sharedLoanToLoc_of_not_isPrefixOf hloan₁ hupd₁_sloan hnoBor₁_l hlook_h hp
      have hv_p_noBor : v_p.containsBorrowShrRes ℓ₀ = Bool.false :=
        State.lookup_not_containsBorrowShrRes hnoBor₁_l hlook₁_l
      obtain ⟨v₀', Ω₂_l, hupd₂_l, hloan₂, hupd₂_sloan, hnoBor₂_l, _⟩ :=
        hcomm₁ hupd_h hv_noBor
      have hres_l := ResolvePlace.sharedLoanToLoc hloan₁ hupd₁_sloan hnoBor₁_l hres
      have hloan_sw : (Ω₂.set (.unnamed u) v_p).lookup h_sloan = some (.loanShr ℓ₀ v₀') := by
        rw [Ω₂.lookup_set_ne_base v_p hne_sloan, hloan₂]
      have hupd_sw : (Ω₂.set (.unnamed u) v_p).update h_sloan (.loc ℓ₀ v₀') =
          some (Ω₂_l.set (.unnamed u) v_p) := by
        rw [Ω₂.update_set_ne_base v_p (.loc ℓ₀ v₀') hne_sloan, hupd₂_sloan]; rfl
      have hnoBor_sw : ¬ (Ω₂_l.set (.unnamed u) v_p).containsBorrowShrRes ℓ₀ :=
        State.set_not_containsBorrowShrRes hnoBor₂_l (.unnamed u) hv_p_noBor
      exact ⟨Ω₂_l.set (.unnamed u) v_p,
        ⟨v, Ω₁_l, h.replaceStepAt h_sloan .loanShr .loc, v_p, Ω₂_l, rfl, hu₁_l, hres_l, hlook₁_l, hvalid, hupd₂_l, rfl, hsize_p, hsize_v⟩,
        .sharedLoanToLoc hloan_sw hupd_sw hnoBor_sw⟩
  | @mergeLocs Ω_in_r Ω_in_m Ω_in_clear h_merge ℓ₀ ℓ₀' v₀ hlook_rel hupd_rel hclear_rel hnoLoan hnoLoan' =>
    rcases hswap with ⟨v, Ω₁, h, v_p, Ω₂, hΩ_in, hu₁, hres, hlook_h, hvalid, hupd_h, rfl, hsize_p, hsize_v⟩
    subst hΩ_in
    have hne_merge : h_merge.base ≠ .unnamed u :=
      State.base_ne_of_lookup_hasLoanOrLoc hu_r hlook_rel rfl
    have hlook₁_m : Ω₁.lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀)) := by
      rwa [Ω₁.lookup_set_ne_base v hne_merge] at hlook_rel
    by_cases hp : h.IsPrefixOf (h_merge.step .loc)
    · have hp_merge : h.IsPrefixOf h_merge := by
        rcases hp with rfl | hp_merge
        · have hstep_look : Ω₁.lookup (h_merge.step .loc) = some (.loc ℓ₀' v₀) := by
            simp [State.lookup, hlook₁_m]
          rw [hstep_look] at hlook_h
          cases hlook_h
          simp [Val.canOverwriteInAssign, Val.hasOuterLoc] at hvalid
        · exact hp_merge
      obtain ⟨hlook_sw, hcomm⟩ := State.swap_comm hu₁ hlook_h hupd_h hlook_rel (Or.inl hp_merge)
      obtain ⟨v', v_p_m, Ω₁_m, Ω₂_m, hΩ_in_m, hu₁_m, hcases_m, hv'_step, hlook₁_m_h, hv_p_m, hupd₁_m_h, hupd_sw⟩ :=
        hcomm hupd_rel
      rcases hcases_m with ⟨hcon, _⟩ | ⟨_, hv'_eq, hupd₁_merge⟩
      · exact False.elim (hne_merge hcon)
      subst hv'_eq hΩ_in_m
      obtain ⟨v'', v_p_c, Ω₁_c, Ω₂_c, hΩ_in_c, hu₁_c, hcases_c, _, hlook₁_c_h, _, hupd₁_c_h, hclear_sw⟩ :=
        hcomm hclear_rel
      rcases hcases_c with ⟨hcon, _⟩ | ⟨_, hv''_eq, hclear₁_merge⟩
      · exact False.elim (hne_merge hcon)
      subst hv''_eq hΩ_in_c
      have hnoLoan_sw := State.swap_not_containsNonPtrLoan hu₁_c hlook₁_c_h hupd₁_c_h hnoLoan
      have hnoLoan'_sw := State.swap_not_containsNonPtrLoan hu₁_c hlook₁_c_h hupd₁_c_h hnoLoan'
      obtain ⟨hnoLoan₁_c, _⟩ := State.set_not_containsNonPtrLoan_inv hnoLoan hu₁_c
      obtain ⟨hnoLoan'₁_c, _⟩ := State.set_not_containsNonPtrLoan_inv hnoLoan' hu₁_c
      have hres_l := ResolvePlace.mergeLocs hlook₁_m hupd₁_merge hclear₁_merge hnoLoan₁_c hnoLoan'₁_c hres
      rw [Hole.unwrapStepAt_eq_self_of_not_step_isPrefixOf
        (Hole.not_step_isPrefixOf_of_isPrefixOf .loc hp_merge)] at hres_l
      have hvalid_m := Val.canOverwriteInAssign_of_swap_comm hvalid
        (fun h => by simp [Val.canOverwriteInAssign, Val.hasOuterLoc] at h) hv_p_m
      have hvalid_sub : (v_p_m.substLoan ℓ₀ ℓ₀').canOverwriteInAssign .hlplPlus = Bool.true := by
        simpa using hvalid_m
      have hsize_p_sub : (v_p_m.substLoan ℓ₀ ℓ₀').sizeof = p.ty.sizeof := by
        rw [Val.sizeof_substLoan]
        exact (Val.sizeof_of_swap_comm hv_p_m rfl).trans hsize_p
      have hsize_v_sub : (v''.substLoan ℓ₀ ℓ₀').sizeof = p.ty.sizeof := by
        rw [Val.sizeof_substLoan]
        exact (Val.sizeof_of_swap_comm hv'_step rfl).trans hsize_v
      have hu₁_sub : (Ω₁_m.substLoan ℓ₀ ℓ₀') (.unnamed u) = none := by
        simp [hu₁_m]
      have hlook₁_sub : (Ω₁_m.substLoan ℓ₀ ℓ₀').lookup h = some (v_p_m.substLoan ℓ₀ ℓ₀') := by
        rw [State.lookup_substLoan, hlook₁_m_h]; rfl
      have hupd₁_sub : (Ω₁_m.substLoan ℓ₀ ℓ₀').update h (v''.substLoan ℓ₀ ℓ₀') =
          some (Ω₂_m.substLoan ℓ₀ ℓ₀') :=
        State.update_substLoan hupd₁_m_h ℓ₀ ℓ₀'
      refine ⟨(Ω₂_m.substLoan ℓ₀ ℓ₀').set (.unnamed u) (v_p_m.substLoan ℓ₀ ℓ₀'),
        ⟨v''.substLoan ℓ₀ ℓ₀', Ω₁_m.substLoan ℓ₀ ℓ₀', h, v_p_m.substLoan ℓ₀ ℓ₀', Ω₂_m.substLoan ℓ₀ ℓ₀',
          State.set_substLoan Ω₁_m (.unnamed u) v'' ℓ₀ ℓ₀', hu₁_sub, hres_l, hlook₁_sub, hvalid_sub, hupd₁_sub, rfl, hsize_p_sub, hsize_v_sub⟩, ?_⟩
      rw [← State.set_substLoan Ω₂_m (.unnamed u) v_p_m ℓ₀ ℓ₀']
      exact .mergeLocs hlook_sw hupd_sw hclear_sw hnoLoan_sw hnoLoan'_sw
    · rw [Ω₁.update_set_ne_base v (.loc ℓ₀ v₀) hne_merge] at hupd_rel
      obtain ⟨Ω₁_m, hupd₁_merge, rfl⟩ := Option.map_eq_some_iff.mp hupd_rel
      rw [Ω₁.update_set_ne_base v v₀ hne_merge] at hclear_rel
      obtain ⟨Ω₁_c, hclear₁_merge, rfl⟩ := Option.map_eq_some_iff.mp hclear_rel
      have hu₁_m : Ω₁_m (.unnamed u) = none :=
        (Ω₁.update_eq_none_iff hlook₁_m hupd₁_merge (.unnamed u)).mpr hu₁
      have hu₁_c : Ω₁_c (.unnamed u) = none :=
        (Ω₁.update_eq_none_iff hlook₁_m hclear₁_merge (.unnamed u)).mpr hu₁
      obtain ⟨hnoLoan₁_c, hv_noLoan⟩ := State.set_not_containsNonPtrLoan_inv hnoLoan hu₁_c
      obtain ⟨hnoLoan'₁_c, hv_noLoan'⟩ := State.set_not_containsNonPtrLoan_inv hnoLoan' hu₁_c
      obtain ⟨hv_p_noLoan, hv_p_noLoan'⟩ :=
        StateRel.mergeLocs_not_containsNonPtrLoan_of_not_isPrefixOf
          hlook₁_m hclear₁_merge hnoLoan₁_c hnoLoan'₁_c hlook_h hp
      obtain ⟨_, hlook₁_l, hcomm₁⟩ :=
        StateRel.mergeLocs_of_not_isPrefixOf hlook₁_m hupd₁_merge hclear₁_merge hnoLoan₁_c hnoLoan'₁_c hlook_h hp
      obtain ⟨v₀', Ω₂_m, Ω₂_c, _, hupd₂_sub, hlook₂_m, hupd₂_merge, hclear₂_merge, hnoLoan₂_c, hnoLoan'₂_c, _⟩ :=
        hcomm₁ hupd_h hv_noLoan hv_noLoan'
      have hres_l := ResolvePlace.mergeLocs hlook₁_m hupd₁_merge hclear₁_merge hnoLoan₁_c hnoLoan'₁_c hres
      have hu₁_sub : (Ω₁_m.substLoan ℓ₀ ℓ₀') (.unnamed u) = none := by
        simp [hu₁_m]
      have hvalid_sub : (v_p.substLoan ℓ₀ ℓ₀').canOverwriteInAssign .hlplPlus = Bool.true := by
        simpa using hvalid
      have hsize_p_sub : (v_p.substLoan ℓ₀ ℓ₀').sizeof = p.ty.sizeof := by
        rw [Val.sizeof_substLoan]; exact hsize_p
      have hsize_v_sub : (v.substLoan ℓ₀ ℓ₀').sizeof = p.ty.sizeof := by
        rw [Val.sizeof_substLoan]; exact hsize_v
      have hlook_sw : (Ω₂.set (.unnamed u) v_p).lookup h_merge = some (.loc ℓ₀ (.loc ℓ₀' v₀')) := by
        rw [Ω₂.lookup_set_ne_base v_p hne_merge, hlook₂_m]
      have hupd_sw : (Ω₂.set (.unnamed u) v_p).update h_merge (.loc ℓ₀ v₀') =
          some (Ω₂_m.set (.unnamed u) v_p) := by
        rw [Ω₂.update_set_ne_base v_p (.loc ℓ₀ v₀') hne_merge, hupd₂_merge]; rfl
      have hclear_sw : (Ω₂.set (.unnamed u) v_p).update h_merge v₀' =
          some (Ω₂_c.set (.unnamed u) v_p) := by
        rw [Ω₂.update_set_ne_base v_p v₀' hne_merge, hclear₂_merge]; rfl
      have hnoLoan_sw := State.set_not_containsNonPtrLoan hnoLoan₂_c (.unnamed u) hv_p_noLoan
      have hnoLoan'_sw := State.set_not_containsNonPtrLoan hnoLoan'₂_c (.unnamed u) hv_p_noLoan'
      refine ⟨(Ω₂_m.substLoan ℓ₀ ℓ₀').set (.unnamed u) (v_p.substLoan ℓ₀ ℓ₀'),
        ⟨v.substLoan ℓ₀ ℓ₀', Ω₁_m.substLoan ℓ₀ ℓ₀', h.unwrapStepAt h_merge .loc, v_p.substLoan ℓ₀ ℓ₀', Ω₂_m.substLoan ℓ₀ ℓ₀',
          State.set_substLoan Ω₁_m (.unnamed u) v ℓ₀ ℓ₀', hu₁_sub, hres_l, hlook₁_l, hvalid_sub, hupd₂_sub, rfl, hsize_p_sub, hsize_v_sub⟩, ?_⟩
      rw [← State.set_substLoan Ω₂_m (.unnamed u) v_p ℓ₀ ℓ₀']
      exact .mergeLocs hlook_sw hupd_sw hclear_sw hnoLoan_sw hnoLoan'_sw
  | @mutBorrowToPtr Ω_in_l Ω_in_r Ω_in_1 Ω_in_2 Ω_in_3 h_loan h_bor ℓ₀ τ₀ v₀ hloan_rel hbor_rel hnotInShr hclear₁ hclear₂ hnoLoanCtx hnoLoanVal hupd₁ hupd₂ hsize_rel =>
    rcases hswap with ⟨v, Ω₁, h, v_p, Ω₂, hΩ_in, hu₁, hres, hlook_h, hvalid, hupd_h, rfl, hsize_p, hsize_v⟩
    subst hΩ_in
    have hne_loan : h_loan.base ≠ .unnamed u :=
      State.base_ne_of_lookup_hasLoanOrLoc hu_r hloan_rel rfl
    have hloan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ₀ τ₀) := by
      rwa [Ω₁.lookup_set_ne_base v hne_loan] at hloan_rel
    have hdisj_lb := Hole.disjoint_of_mutBorrowToPtr hloan_rel hbor_rel hnoLoanVal
    have hrel_loan := Hole.prefix_or_disjoint_of_lookup_isAtomic hu₁ hlook_h hloan_rel (Val.isAtomic_loanMut ℓ₀)
    by_cases hrel_bor : h.IsPrefixOf h_bor ∨ h.Disjoint h_bor
    · obtain ⟨hlook_bor_sw, hcomm_bor⟩ := State.swap_comm hu₁ hlook_h hupd_h hbor_rel hrel_bor
      obtain ⟨hlook_loan_sw, _⟩ := State.swap_comm hu₁ hlook_h hupd_h hloan_rel hrel_loan
      obtain ⟨v_c1, v_p_c1, Ω₁_c1, Ω₂_c1, rfl, hu₁_c1, hcases_c1, _, hlook_h_c1, _, hupd_h_c1, hclear₁_sw⟩ :=
        hcomm_bor hclear₁
      have hloan_c1 : (Ω₁_c1.set (.unnamed u) v_c1).lookup h_loan = some (.loanMut ℓ₀ τ₀) := by
        rw [State.lookup_of_update_disjoint hdisj_lb.symm hclear₁, hloan_rel]
      obtain ⟨_, hcomm_loan_c1⟩ := State.swap_comm hu₁_c1 hlook_h_c1 hupd_h_c1 hloan_c1 hrel_loan
      obtain ⟨v_c2, v_p_c2, Ω₁_c2, Ω₂_c2, hΩ_in_2, hu₁_c2, hcases_c2, _, hlook_h_c2, _, hupd_h_c2, hclear₂_sw⟩ :=
        hcomm_loan_c1 hclear₂
      rcases hcases_c2 with ⟨hcon, _⟩ | ⟨_, rfl, hclear₂_loan⟩
      · exact False.elim (hne_loan hcon)
      subst hΩ_in_2
      have hnoLoanCtx_sw : (Ω₂_c2.set (.unnamed u) v_p_c2).FreshLoan ℓ₀ :=
        State.swap_freshLoan hu₁_c2 hlook_h_c2 hupd_h_c2 hnoLoanCtx
      obtain ⟨v_u1, v_p_u1, Ω₁_u1, Ω₂_u1, rfl, hu₁_u1, hcases_u1, hv_u1, hlook_h_u1, hv_p_u1, hupd_h_u1, hupd₁_sw⟩ :=
        hcomm_bor hupd₁
      have hloan_u1 : (Ω₁_u1.set (.unnamed u) v_u1).lookup h_loan = some (.loanMut ℓ₀ τ₀) := by
        rw [State.lookup_of_update_disjoint hdisj_lb.symm hupd₁, hloan_rel]
      obtain ⟨_, hcomm_loan_u1⟩ := State.swap_comm hu₁_u1 hlook_h_u1 hupd_h_u1 hloan_u1 hrel_loan
      obtain ⟨v_u2, v_p_u2, Ω₁_u2, Ω₂_u2, hΩ_in_l, hu₁_u2, hcases_u2, _, hlook_h_u2, hv_p_u2, hupd_h_u2, hupd₂_sw⟩ :=
        hcomm_loan_u1 hupd₂
      rcases hcases_u2 with ⟨hcon, _⟩ | ⟨_, rfl, hupd₂_loan⟩
      · exact False.elim (hne_loan hcon)
      subst hΩ_in_l
      have hvalid_u1 := Val.canOverwriteInAssign_of_swap_comm hvalid (fun _ => rfl) hv_p_u1
      have hvalid_u2 := Val.canOverwriteInAssign_of_swap_comm hvalid_u1
        (fun h => by simp [Val.canOverwriteInAssign, Val.hasOuterLoan] at h) hv_p_u2
      have hw_u2_size : (Val.loc ℓ₀ v₀).sizeof = (Val.loanMut ℓ₀ τ₀).sizeof := hsize_rel
      have hsize_v_u2 : v_u2.sizeof = p.ty.sizeof :=
        (Val.sizeof_of_swap_comm hv_u1 rfl).trans hsize_v
      have hsize_p_u1 : v_p_u1.sizeof = p.ty.sizeof :=
        (Val.sizeof_of_swap_comm hv_p_u1 rfl).trans hsize_p
      have hsize_p_u2 : v_p_u2.sizeof = p.ty.sizeof :=
        (Val.sizeof_of_swap_comm hv_p_u2 hw_u2_size).trans hsize_p_u1
      have hnotInShr_sw := Hole.insideSharedValue_swapHole (h := h) hne_loan hnotInShr
      have hres_u2 : ResolvePlace .hlplPlus Ω₁_u2 .mut p h := by
        rcases hcases_u1 with ⟨_, hΩ₁_u1, _⟩ | ⟨hne_bor, _, hupd₁_bor⟩
        · rw [hΩ₁_u1] at hupd₂_loan
          exact ResolvePlace.of_update_loanMut hloan₁ hupd₂_loan hsize_rel hres
        · rcases hcases_c1 with ⟨hcon, _⟩ | ⟨_, _, hclear₁_bor⟩
          · exact False.elim (hne_bor hcon)
          have hbor₁ : Ω₁.lookup h_bor = some (.borrowMut ℓ₀ v₀) := by
            rwa [Ω₁.lookup_set_ne_base v hne_bor] at hbor_rel
          obtain ⟨hnoLoanCtx₁, _⟩ := State.set_freshLoan_inv hnoLoanCtx hu₁_c2
          have hres' := ResolvePlace.mutBorrowToPtr
            hloan₁ hbor₁ hnotInShr hclear₁_bor hclear₂_loan hnoLoanCtx₁ hnoLoanVal hupd₁_bor hupd₂_loan hsize_rel hres
          have hnot_step : ¬ (h_bor.step .borrowMut).IsPrefixOf h := by
            rcases hrel_bor with hp | hdisj
            · exact Hole.not_step_isPrefixOf_of_isPrefixOf .borrowMut hp
            · exact Hole.not_step_isPrefixOf_of_disjoint .borrowMut hdisj.symm
          rwa [Hole.moveMutBorAt_eq_self_of_not_step_isPrefixOf hnot_step] at hres'
      exact ⟨Ω₂_u2.set (.unnamed u) v_p_u2,
        ⟨v_u2, Ω₁_u2, h, v_p_u2, Ω₂_u2, rfl, hu₁_u2, hres_u2, hlook_h_u2, hvalid_u2, hupd_h_u2, rfl, hsize_p_u2, hsize_v_u2⟩,
        .mutBorrowToPtr hlook_loan_sw hlook_bor_sw hnotInShr_sw hclear₁_sw hclear₂_sw
          hnoLoanCtx_sw hnoLoanVal hupd₁_sw hupd₂_sw hsize_rel⟩
    · have hp_bor : ¬ h.IsPrefixOf h_bor := fun hp => hrel_bor (Or.inl hp)
      have hp_bor_h : h_bor.IsPrefixOf h :=
        Classical.byContradiction fun hnot => hrel_bor (Or.inr ⟨hp_bor, hnot⟩)
      have hne_h : h.base ≠ .unnamed u := by
        intro heq
        obtain ⟨w, hw⟩ := Ω₁.lookup_base_isSome hlook_h
        rw [heq, hu₁] at hw; contradiction
      have hne_bor : h_bor.base ≠ .unnamed u := by
        rw [Hole.base_eq_of_isPrefixOf hp_bor_h]; exact hne_h
      have hp_loan : ¬ h.IsPrefixOf h_loan :=
        fun hp => hdisj_lb.2 (Hole.isPrefixOf_trans hp_bor_h hp)
      have hbor₁ : Ω₁.lookup h_bor = some (.borrowMut ℓ₀ v₀) := by
        rwa [Ω₁.lookup_set_ne_base v hne_bor] at hbor_rel
      rw [Ω₁.update_set_ne_base v .bot hne_bor] at hclear₁
      obtain ⟨Ω₁_c1, hclear₁_bor, rfl⟩ := Option.map_eq_some_iff.mp hclear₁
      rw [Ω₁_c1.update_set_ne_base v .bot hne_loan] at hclear₂
      obtain ⟨Ω₁_c2, hclear₂_loan, rfl⟩ := Option.map_eq_some_iff.mp hclear₂
      rw [Ω₁.update_set_ne_base v (.ptr ℓ₀) hne_bor] at hupd₁
      obtain ⟨Ω₁_u1, hupd₁_bor, rfl⟩ := Option.map_eq_some_iff.mp hupd₁
      rw [Ω₁_u1.update_set_ne_base v (.loc ℓ₀ v₀) hne_loan] at hupd₂
      obtain ⟨Ω₁_l, hupd₂_loan, rfl⟩ := Option.map_eq_some_iff.mp hupd₂
      have hu₁_c1 : Ω₁_c1 (.unnamed u) = none :=
        (Ω₁.update_eq_none_iff hbor₁ hclear₁_bor (.unnamed u)).mpr hu₁
      have hloan₁_c1 : Ω₁_c1.lookup h_loan = some (.loanMut ℓ₀ τ₀) := by
        rw [State.lookup_of_update_disjoint hdisj_lb.symm hclear₁_bor, hloan₁]
      have hu₁_c2 : Ω₁_c2 (.unnamed u) = none :=
        (Ω₁_c1.update_eq_none_iff hloan₁_c1 hclear₂_loan (.unnamed u)).mpr hu₁_c1
      have hu₁_u1 : Ω₁_u1 (.unnamed u) = none :=
        (Ω₁.update_eq_none_iff hbor₁ hupd₁_bor (.unnamed u)).mpr hu₁
      have hloan₁_u1 : Ω₁_u1.lookup h_loan = some (.loanMut ℓ₀ τ₀) := by
        rw [State.lookup_of_update_disjoint hdisj_lb.symm hupd₁_bor, hloan₁]
      have hu₁_l : Ω₁_l (.unnamed u) = none :=
        (Ω₁_u1.update_eq_none_iff hloan₁_u1 hupd₂_loan (.unnamed u)).mpr hu₁_u1
      obtain ⟨hnoLoanCtx₁, hv_noLoan⟩ := State.set_freshLoan_inv hnoLoanCtx hu₁_c2
      have hv_p_noLoan := StateRel.mutBorrowToPtr_not_containsLoan_of_not_isPrefixOf
        hloan₁ hbor₁ hclear₁_bor hclear₂_loan hnoLoanCtx₁ hnoLoanVal hlook_h hp_bor hp_loan
      obtain ⟨hlook₁_l, hcomm₁⟩ := StateRel.mutBorrowToPtr_of_not_isPrefixOf
        hloan₁ hbor₁ hnotInShr hclear₁_bor hclear₂_loan hnoLoanCtx₁ hnoLoanVal hupd₁_bor hupd₂_loan
        hlook_h hp_bor hp_loan
      obtain ⟨v₀', Ω₂_c1, Ω₂_c2, Ω₂_u1, Ω₂_l, hupd₂_l, hloan₂, hbor₂,
        hclear₂_1, hclear₂_2, hnoLoanCtx₂, hnoLoanVal', hupd₂_1, hupd₂_2, hlast⟩ :=
        hcomm₁ hupd_h hv_noLoan
      have hsize'_rel : v₀'.sizeof = τ₀.sizeof :=
        (hlast hsize_rel (hsize_v.trans hsize_p.symm)).1
      have hres_l := ResolvePlace.mutBorrowToPtr
        hloan₁ hbor₁ hnotInShr hclear₁_bor hclear₂_loan hnoLoanCtx₁ hnoLoanVal hupd₁_bor hupd₂_loan hsize_rel hres
      have hloan_sw : (Ω₂.set (.unnamed u) v_p).lookup h_loan = some (.loanMut ℓ₀ τ₀) := by
        rw [Ω₂.lookup_set_ne_base v_p hne_loan, hloan₂]
      have hbor_sw : (Ω₂.set (.unnamed u) v_p).lookup h_bor = some (.borrowMut ℓ₀ v₀') := by
        rw [Ω₂.lookup_set_ne_base v_p hne_bor, hbor₂]
      have hclear₁_sw : (Ω₂.set (.unnamed u) v_p).update h_bor .bot =
          some (Ω₂_c1.set (.unnamed u) v_p) := by
        rw [Ω₂.update_set_ne_base v_p .bot hne_bor, hclear₂_1]; rfl
      have hclear₂_sw : (Ω₂_c1.set (.unnamed u) v_p).update h_loan .bot =
          some (Ω₂_c2.set (.unnamed u) v_p) := by
        rw [Ω₂_c1.update_set_ne_base v_p .bot hne_loan, hclear₂_2]; rfl
      have hnoLoanCtx_sw := State.set_freshLoan hnoLoanCtx₂ (.unnamed u) hv_p_noLoan
      have hupd₁_sw : (Ω₂.set (.unnamed u) v_p).update h_bor (.ptr ℓ₀) =
          some (Ω₂_u1.set (.unnamed u) v_p) := by
        rw [Ω₂.update_set_ne_base v_p (.ptr ℓ₀) hne_bor, hupd₂_1]; rfl
      have hupd₂_sw : (Ω₂_u1.set (.unnamed u) v_p).update h_loan (.loc ℓ₀ v₀') =
          some (Ω₂_l.set (.unnamed u) v_p) := by
        rw [Ω₂_u1.update_set_ne_base v_p (.loc ℓ₀ v₀') hne_loan, hupd₂_2]; rfl
      exact ⟨Ω₂_l.set (.unnamed u) v_p,
        ⟨v, Ω₁_l, h.moveMutBorAt h_bor h_loan, v_p, Ω₂_l, rfl, hu₁_l, hres_l, hlook₁_l, hvalid, hupd₂_l, rfl, hsize_p, hsize_v⟩,
        .mutBorrowToPtr hloan_sw hbor_sw hnotInShr hclear₁_sw hclear₂_sw
          hnoLoanCtx_sw hnoLoanVal' hupd₁_sw hupd₂_sw hsize'_rel⟩
  | @removeAnon Ω_in_r u₀ v_u hu₀ hhlpl hnoloc =>
    rcases hswap with ⟨v, Ω₁, h, v_p, Ω₂, hΩ_in, hu₁, hres, hlook_h, hvalid, hupd_h, rfl, hsize_p, hsize_v⟩
    subst hΩ_in
    have hne_u : Ident.unnamed u ≠ .unnamed u₀ := by
      rintro heq
      cases heq
      exact hu_l (State.erase_self _ _)
    have hu₀_1 : Ω₁ (.unnamed u₀) = some v_u := by
      rwa [Ω₁.set_ne v hne_u.symm] at hu₀
    obtain ⟨hne_h_u₀, hres_l⟩ := ResolvePlace.removeAnon hu₀_1 hhlpl hnoloc hres
    have hu₁_l : (Ω₁.erase (.unnamed u₀)) (.unnamed u) = none := by
      rw [Ω₁.erase_ne hne_u, hu₁]
    have hlook₁_l : (Ω₁.erase (.unnamed u₀)).lookup h = some v_p := by
      rw [State.lookup_erase_ne_base Ω₁ hne_h_u₀, hlook_h]
    have hupd₁_l : (Ω₁.erase (.unnamed u₀)).update h v = some (Ω₂.erase (.unnamed u₀)) := by
      rw [State.update_erase_ne_base Ω₁ v hne_h_u₀, hupd_h]; rfl
    have hu₀_2 : (Ω₂.set (.unnamed u) v_p) (.unnamed u₀) = some v_u := by
      rw [Ω₂.set_ne v_p hne_u.symm, State.update_apply_ne_base hupd_h hne_h_u₀.symm, hu₀_1]
    refine ⟨(Ω₂.erase (.unnamed u₀)).set (.unnamed u) v_p,
      ⟨v, Ω₁.erase (.unnamed u₀), h, v_p, Ω₂.erase (.unnamed u₀),
        State.erase_set_comm Ω₁ v hne_u, hu₁_l, hres_l, hlook₁_l, hvalid, hupd₁_l, rfl, hsize_p, hsize_v⟩, ?_⟩
    rw [← State.erase_set_comm Ω₂ v_p hne_u]
    exact .removeAnon hu₀_2 hhlpl hnoloc
  | @subst Ω_in_r ℓ ℓ' hfresh =>
    rcases hswap with ⟨v, Ω₁, h, v_p, Ω₂, hΩ_in, hu₁, hres, hlook_h, hvalid, hupd_h, rfl, hsize_p, hsize_v⟩
    subst hΩ_in
    obtain ⟨hfresh₁, hv_no⟩ := State.set_freshLoan_inv hfresh hu₁
    have hv_p_no := State.lookup_not_containsLoan hfresh₁ hlook_h
    have hfresh₂ := State.update_freshLoan hfresh₁ hv_no hupd_h
    have hu₁_l : (Ω₁.substLoan ℓ ℓ') (.unnamed u) = none :=
      (State.substLoan_eq_none_iff Ω₁ (.unnamed u) ℓ ℓ').mpr hu₁
    have hres_l := hres.substLoan ℓ ℓ'
    have hlook₁_l : (Ω₁.substLoan ℓ ℓ').lookup h = some (v_p.substLoan ℓ ℓ') := by
      rw [State.lookup_substLoan, hlook_h]; rfl
    have hvalid_l : (v_p.substLoan ℓ ℓ').canOverwriteInAssign .hlplPlus = Bool.true := by
      simpa using hvalid
    have hsize_p_l : (v_p.substLoan ℓ ℓ').sizeof = p.ty.sizeof :=
      (Val.sizeof_substLoan ℓ ℓ' v_p).trans hsize_p
    have hsize_v_l : (v.substLoan ℓ ℓ').sizeof = p.ty.sizeof :=
      (Val.sizeof_substLoan ℓ ℓ' v).trans hsize_v
    have hupd₁_l : (Ω₁.substLoan ℓ ℓ').update h (v.substLoan ℓ ℓ') = some (Ω₂.substLoan ℓ ℓ') :=
      State.update_substLoan hupd_h ℓ ℓ'
    refine ⟨(Ω₂.substLoan ℓ ℓ').set (.unnamed u) (v_p.substLoan ℓ ℓ'),
      ⟨v.substLoan ℓ ℓ', Ω₁.substLoan ℓ ℓ', h, v_p.substLoan ℓ ℓ', Ω₂.substLoan ℓ ℓ',
        State.set_substLoan Ω₁ (.unnamed u) v ℓ ℓ', hu₁_l, hres_l, hlook₁_l, hvalid_l, hupd₁_l, rfl, hsize_p_l, hsize_v_l⟩, ?_⟩
    rw [← State.set_substLoan Ω₂ (.unnamed u) v_p ℓ ℓ']
    exact .subst (State.set_freshLoan hfresh₂ (.unnamed u) hv_p_no)

/-- `Assign-Preserves-HLPL+-Rel` (Section 3.3 / Appendix A of arXiv:2404.02680):
    `AssignWrite` in `HLPL+` preserves `StateRel` (`≤`). -/
theorem AssignWrite.preserves_rel {v_l v_r : Val} {Ω₁_l Ω₁_r Ω₃_r : State} {p : Place}
    (hv_r : v_r.hasLoanOrLoc = Bool.false)
    (hrel : ValStateRel v_l Ω₁_l v_r Ω₁_r)
    (hwrite : AssignWrite .hlplPlus Ω₁_r p v_r Ω₃_r) :
    ∃ Ω₃_l, AssignWrite .hlplPlus Ω₁_l p v_l Ω₃_l ∧ StateRel Ω₃_l Ω₃_r := by
  rcases hwrite with ⟨h_r, v_p_r, Ω₂_r, u, hres_r, hlook_r, hvalid_r, hupd_r, hfresh_r, rfl, hsize_p_r, hsize_v_r⟩
  have hu_r : Ω₁_r (.unnamed u) = none :=
    (Ω₁_r.update_eq_none_iff hlook_r hupd_r (.unnamed u)).mp hfresh_r
  have hu_l : Ω₁_l (.unnamed u) = none := hrel.1 u hu_r
  have hrel_in : StateRel (Ω₁_l.set (.unnamed u) v_l) (Ω₁_r.set (.unnamed u) v_r) :=
    hrel.2 u hu_l hu_r
  have hu_in_l : (Ω₁_l.set (.unnamed u) v_l) (.unnamed u) ≠ none := by
    rw [Ω₁_l.set_self (.unnamed u) v_l]; nofun
  have hu_in_r : ∀ w, (Ω₁_r.set (.unnamed u) v_r) (.unnamed u) = some w → w.hasLoanOrLoc = Bool.false := by
    intro w hw
    rw [Ω₁_r.set_self (.unnamed u) v_r] at hw
    cases hw
    exact hv_r
  have hswap_r : AssignSwap u p (Ω₁_r.set (.unnamed u) v_r) (Ω₂_r.set (.unnamed u) v_p_r) :=
    ⟨v_r, Ω₁_r, h_r, v_p_r, Ω₂_r, rfl, hu_r, hres_r, hlook_r, hvalid_r, hupd_r, rfl, hsize_p_r, hsize_v_r⟩
  obtain ⟨Ω₃_l, ⟨v'_l, Ω'₁_l, h_l, v_p_l, Ω₂_l, hΩ_in_l, hu'₁_l, hres_l, hlook_l, hvalid_l, hupd_l, rfl, hsize_p_l, hsize_v_l⟩, hrel₃⟩ :=
    AssignSwap.preserves_rel hrel_in hu_in_l hu_in_r hswap_r
  have hv'_eq : v'_l = v_l := by
    have h := congrArg (· (.unnamed u)) hΩ_in_l
    simpa [State.set_self] using h.symm
  subst v'_l
  have hΩ'₁_eq : Ω'₁_l = Ω₁_l := by
    apply State.ext; intro id
    by_cases heq : id = .unnamed u
    · subst heq; rw [hu'₁_l, hu_l]
    · have h := congrArg (· id) hΩ_in_l
      rw [Ω₁_l.set_ne v_l heq, Ω'₁_l.set_ne v_l heq] at h
      exact h.symm
  subst Ω'₁_l
  have hfresh_l : Ω₂_l (.unnamed u) = none :=
    (State.update_eq_none_iff hlook_l hupd_l (.unnamed u)).mpr hu_l
  exact ⟨Ω₂_l.set (.unnamed u) v_p_l,
    ⟨h_l, v_p_l, Ω₂_l, u, hres_l, hlook_l, hvalid_l, hupd_l, hfresh_l, rfl, hsize_p_l, hsize_v_l⟩, hrel₃⟩

/-! ## `StepEvalStmt.preserves_rel` and Unconditional End-to-End Forward Simulation Theorems -/

theorem ValStateRel.var_eq_none_iff {v_l : Val} {Ω_l : State} {v_r : Val} {Ω_r : State}
    (hrel : ValStateRel v_l Ω_l v_r Ω_r) (x : Var) :
    Ω_l (.var x) = none ↔ Ω_r (.var x) = none := by
  obtain ⟨u, hu_r⟩ := Ω_r.exists_fresh_unnamed
  have hu_l : Ω_l (.unnamed u) = none := hrel.1 u hu_r
  have hrel_u := hrel.2 u hu_l hu_r
  have hiff := hrel_u.var_eq_none_iff x
  have hne : Ident.var x ≠ .unnamed u := nofun
  rwa [State.set_ne _ _ hne, State.set_ne _ _ hne] at hiff

theorem ValStateRel.set_var_of_fresh {v_l : Val} {Ω₁_l : State} {v_r : Val} {Ω₁_r : State}
    {x : Var} {τ : Ty}
    (hnoLoan : v_r.hasLoanOrLoc = Bool.false)
    (hval_rel : ValStateRel v_l Ω₁_l v_r Ω₁_r)
    (hfresh_r : Ω₁_r (.var x) = none)
    (hsize_r : v_r.sizeof = τ.sizeof) :
    StateRel (Ω₁_l.set (.var x) v_l) (Ω₁_r.set (.var x) v_r) := by
  obtain ⟨u, hu_r⟩ := Ω₁_r.exists_fresh_unnamed
  have hu_l : Ω₁_l (.unnamed u) = none := hval_rel.1 u hu_r
  have hrel_u : StateRel (Ω₁_l.set (.unnamed u) v_l) (Ω₁_r.set (.unnamed u) v_r) :=
    hval_rel.2 u hu_l hu_r
  have hne : Ident.unnamed u ≠ .var x := nofun
  have hx_u_r : (Ω₁_r.set (.unnamed u) v_r) (.var x) = none := by
    rw [State.set_ne _ _ hne.symm, hfresh_r]
  have hrel_in : StateRel ((Ω₁_l.set (.unnamed u) v_l).set (.var x) (.bot τ))
      ((Ω₁_r.set (.unnamed u) v_r).set (.var x) (.bot τ)) :=
    hrel_u.set_var_bot hx_u_r
  have hcomm_l : (Ω₁_l.set (.unnamed u) v_l).set (.var x) (.bot τ) =
      (Ω₁_l.set (.var x) (.bot τ)).set (.unnamed u) v_l :=
    State.set_set_comm Ω₁_l v_l (.bot τ) hne
  have hcomm_r : (Ω₁_r.set (.unnamed u) v_r).set (.var x) (.bot τ) =
      (Ω₁_r.set (.var x) (.bot τ)).set (.unnamed u) v_r :=
    State.set_set_comm Ω₁_r v_r (.bot τ) hne
  rw [hcomm_l, hcomm_r] at hrel_in
  have hu_bot_r : (Ω₁_r.set (.var x) (.bot τ)) (.unnamed u) = none := by
    rw [State.set_ne _ _ hne, hu_r]
  have hu_bot_l : (Ω₁_l.set (.var x) (.bot τ)) (.unnamed u) = none := by
    rw [State.set_ne _ _ hne, hu_l]
  have hu_in_l : ((Ω₁_l.set (.var x) (.bot τ)).set (.unnamed u) v_l) (.unnamed u) ≠ none := by
    rw [State.set_self]; nofun
  have hu_in_r : ∀ w, ((Ω₁_r.set (.var x) (.bot τ)).set (.unnamed u) v_r) (.unnamed u) = some w →
      w.hasLoanOrLoc = Bool.false := by
    intro w hw
    rw [State.set_self] at hw
    cases hw
    exact hnoLoan
  have hdom_r : (Ω₁_r.set (.var x) (.bot τ)).inDom x := by
    simp [State.inDom]
  have hlook_r : (Ω₁_r.set (.var x) (.bot τ)).lookup (.id (.var x)) = some (.bot τ) := by
    simp [State.lookup]
  have hupd_r : (Ω₁_r.set (.var x) (.bot τ)).update (.id (.var x)) v_r =
      some (Ω₁_r.set (.var x) v_r) := by
    simp [State.update, State.set_set_self]
  have hswap_r : AssignSwap u (.var x τ)
      ((Ω₁_r.set (.var x) (.bot τ)).set (.unnamed u) v_r)
      ((Ω₁_r.set (.var x) v_r).set (.unnamed u) (.bot τ)) :=
    ⟨v_r, Ω₁_r.set (.var x) (.bot τ), .id (.var x), .bot τ, Ω₁_r.set (.var x) v_r,
      rfl, hu_bot_r, .base hdom_r, hlook_r, rfl, hupd_r, rfl, rfl, hsize_r⟩
  obtain ⟨Ω₃_l, ⟨v'_l, Ω'₁_l, h_l, v_p_l, Ω₂_l, hΩ_in_l, hu'₁_l, hres_l, hlook_l, _, hupd_l, rfl, _, _⟩, hrel₃⟩ :=
    AssignSwap.preserves_rel hrel_in hu_in_l hu_in_r hswap_r
  have hv'_eq : v'_l = v_l := by
    have h := congrArg (· (.unnamed u)) hΩ_in_l
    simpa [State.set_self] using h.symm
  subst v'_l
  have hΩ'₁_eq : Ω'₁_l = Ω₁_l.set (.var x) (.bot τ) := by
    apply State.ext; intro id
    by_cases heq : id = .unnamed u
    · subst heq; rw [hu'₁_l, hu_bot_l]
    · have h := congrArg (· id) hΩ_in_l
      rw [State.set_ne _ _ heq, State.set_ne _ _ heq] at h
      exact h.symm
  subst hΩ'₁_eq
  cases hres_l
  simp only [State.lookup, State.set_self, Option.some.injEq] at hlook_l
  subst v_p_l
  simp only [State.update, State.set_set_self, Option.some.injEq] at hupd_l
  subst Ω₂_l
  have herase := hrel₃.erase_of_bot_or_none (id := .unnamed u) (Or.inl (State.set_self _ _ _))
  have hu_set_l : (Ω₁_l.set (.var x) v_l) (.unnamed u) = none := by
    rw [State.set_ne _ _ hne, hu_l]
  have hu_set_r : (Ω₁_r.set (.var x) v_r) (.unnamed u) = none := by
    rw [State.set_ne _ _ hne, hu_r]
  rwa [State.erase_set_eq_of_eq_none hu_set_l (.bot τ),
       State.erase_set_eq_of_eq_none hu_set_r (.bot τ)] at herase

theorem PassArgs.preserves_rel {Ω_l Ω_r Ω'_r : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hrel : StateRel Ω_l Ω_r)
    (hargs : PassArgs .hlplPlus Ω_r xs ops Ω'_r) :
    ∃ Ω'_l, PassArgs .hlplPlus Ω_l xs ops Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction hargs generalizing Ω_l with
  | nil _ =>
    exact ⟨Ω_l, .nil Ω_l, hrel⟩
  | @cons _ Ω₁_r _ x τ _ _ _ _ hop hfresh hrest hsize ih =>
    obtain ⟨v_l, Ω₁_l, hop_l, hval_rel, _⟩ := hop.preserves_rel hrel
    have hfresh_l : Ω₁_l (.var x) = none := (hval_rel.var_eq_none_iff x).mpr hfresh
    have hsize_l : v_l.sizeof = τ.sizeof := hval_rel.sizeof_eq.trans hsize
    have hrel₁ := ValStateRel.set_var_of_fresh hop.hasLoanOrLoc_false hval_rel hfresh hsize
    obtain ⟨Ω₃_l, hrest_l, hrel₃⟩ := ih hrel₁
    exact ⟨Ω₃_l, .cons hop_l hfresh_l hrest_l hsize_l, hrel₃⟩

theorem DropVars.preserves_rel {Ω_l Ω_r Ω'_r : State} {xs : List (Var × Ty)}
    (hrel : StateRel Ω_l Ω_r)
    (hdrop : DropVars .hlplPlus Ω_r xs Ω'_r) :
    ∃ Ω'_l, DropVars .hlplPlus Ω_l xs Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction hdrop generalizing Ω_l with
  | nil _ =>
    exact ⟨Ω_l, .nil Ω_l, hrel⟩
  | @cons _ Ω₁_r _ x τ _ _ v_p_r u hres hlook hoverwrite hupd hfresh _ hsize_p ih =>
    have hval_rel : ValStateRel (.bot τ) Ω_l (.bot τ) _ :=
      ValStateRel.of_stateRel_no_loans hrel (fun _ => rfl)
    have hwrite_r : AssignWrite .hlplPlus _ (.var x τ) (.bot τ) (Ω₁_r.set (.unnamed u) v_p_r) :=
      ⟨_, v_p_r, Ω₁_r, u, hres, hlook, hoverwrite, hupd, hfresh, rfl, hsize_p, rfl⟩
    obtain ⟨_, ⟨h_l, v_p_l, Ω₁_l, u_l, hres_l, hlook_l, hvalid_l, hupd_l, hfresh_l, rfl, hsize_p_l, _⟩, hrel₁⟩ :=
      AssignWrite.preserves_rel rfl hval_rel hwrite_r
    have hx_r : (Ω₁_r.set (.unnamed u) v_p_r) (.var x) = some (.bot τ) := by
      cases hres
      simp only [State.update, Option.some.injEq] at hupd
      subst hupd
      have hne : Ident.var x ≠ .unnamed u := nofun
      rw [State.set_ne _ _ hne, State.set_self]
    have hrel₁_erase := hrel₁.erase_var_of_bot hx_r
    obtain ⟨Ω₂_l, hrest_l, hrel₂⟩ := ih hrel₁_erase
    exact ⟨Ω₂_l, .cons hres_l hlook_l hvalid_l hupd_l hfresh_l hrest_l hsize_p_l, hrel₂⟩

theorem PopReturn.preserves_rel {Ω_l Ω_r Ω'_r : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hrel : StateRel Ω_l Ω_r)
    (hpop : PopReturn .hlplPlus Ω_r retVar retTy dest Ω'_r) :
    ∃ Ω'_l, PopReturn .hlplPlus Ω_l retVar retTy dest Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  cases hpop with
  | @mk Ω₁_r _ _ _ _ _ _ _ _ hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    obtain ⟨v_l, Ω₁_l, hmove_l, hval_rel, _⟩ := hmove.preserves_rel hrel
    have hret_bot : Ω₁_r (.var retVar) = some (.bot retTy) := by
      cases hmove with
      | move hres_mov _ _ hupd_mov _ =>
        cases hres_mov
        simp only [State.update, Option.some.injEq] at hupd_mov
        subst hupd_mov
        exact State.set_self _ _ _
    have hval_rel_erase := hval_rel.erase_var_of_bot hret_bot
    have hwrite_r : AssignWrite .hlplPlus (Ω₁_r.erase (.var retVar)) dest _ _ :=
      ⟨_, _, _, _, hres, hlook, hoverwrite, hupd, hfresh, rfl, hsize_p, hsize_v⟩
    obtain ⟨_, ⟨h_l, v_p_l, Ω₂_l, u_l, hres_l, hlook_l, hvalid_l, hupd_l, hfresh_l, rfl, hsize_p_l, hsize_v_l⟩, hrel₃⟩ :=
      AssignWrite.preserves_rel hmove.hasLoanOrLoc_false hval_rel_erase hwrite_r
    exact ⟨_, .mk hmove_l hres_l hlook_l hvalid_l hupd_l hfresh_l hsize_p_l hsize_v_l, hrel₃⟩

/-- `Eval-Preserves-HLPL+-Rel` (Theorem 3.2 of arXiv:2404.02680):
    `HLPL+` statement evaluation preserves the state refinement relation `≤` (`StateRel`). -/
theorem StepEvalStmt.preserves_rel {prog : Prog} {n : Nat} {Ω_l Ω_r : State} {s : Stmt} {res_r : StepResult}
    (hrel : StateRel Ω_l Ω_r)
    (heval : StepEvalStmt .hlplPlus prog n Ω_r s res_r) :
    ∃ res_l, StepEvalStmt .hlplPlus prog n Ω_l s res_l ∧ StepResultRel res_l res_r := by
  induction heval generalizing Ω_l with
  | zero Ω₀ s₀ =>
    exact ⟨.div, .zero Ω_l s₀, .div⟩
  | reorg hreorg _ ih =>
    obtain ⟨Ω₁_l, hreorg_l, hrel₁⟩ := hreorg.preserves_rel hrel
    obtain ⟨res_l, heval_l, hres_rel⟩ := ih hrel₁
    exact ⟨res_l, .reorg hreorg_l heval_l, hres_rel⟩
  | skip n₀ _ =>
    exact ⟨.done .unit Ω_l, .skip n₀ Ω_l, .done hrel⟩
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨res₀_l, hs₀_l, hrel₀⟩ := ih₀ hrel
    cases hrel₀ with
    | done hrel₁ =>
      obtain ⟨res₁_l, hs₁_l, hrel₁'⟩ := ih₁ hrel₁
      exact ⟨res₁_l, .seqUnit hs₀_l hs₁_l, hrel₁'⟩
  | seqPropagate hr _ ih₀ =>
    obtain ⟨res₀_l, hs₀_l, hrel₀⟩ := ih₀ hrel
    cases hrel₀ with
    | done hrel₁ =>
      exact ⟨_, .seqPropagate hr hs₀_l, .done hrel₁⟩
  | seqDiv _ ih₀ =>
    obtain ⟨res₀_l, hs₀_l, hrel₀⟩ := ih₀ hrel
    cases hrel₀ with
    | div =>
      exact ⟨.div, .seqDiv hs₀_l, .div⟩
  | ifTrue hcond _ ih =>
    obtain ⟨v_l, Ω'_l, hcond_l, _, hlit⟩ := hcond.preserves_rel hrel
    obtain ⟨rfl, hrel'⟩ := hlit _ rfl
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hrel'
    exact ⟨res_l, .ifTrue hcond_l hs_l, hres_rel⟩
  | ifFalse hcond _ ih =>
    obtain ⟨v_l, Ω'_l, hcond_l, _, hlit⟩ := hcond.preserves_rel hrel
    obtain ⟨rfl, hrel'⟩ := hlit _ rfl
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hrel'
    exact ⟨res_l, .ifFalse hcond_l hs_l, hres_rel⟩
  | matchSum hread hbranch _ ih =>
    obtain ⟨v_l, hread_l, hbranch_l⟩ := hread.matchBranch_preserves_rel hrel hbranch
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hrel
    exact ⟨res_l, .matchSum hread_l hbranch_l hs_l, hres_rel⟩
  | output hread hcopy =>
    obtain ⟨v'_l, Ω'_l, hop_l, _, _⟩ := (EvalOp.copy hread hcopy).preserves_rel hrel
    cases hop_l with
    | copy hread_l hcopy_l =>
      exact ⟨.done .unit Ω_l, .output hread_l hcopy_l, .done hrel⟩
  | assign hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    obtain ⟨v_l, Ω'_l, hrv_l, hval_rel⟩ := hrv.preserves_rel hrel
    have hwrite_r : AssignWrite .hlplPlus _ _ _ _ :=
      ⟨_, _, _, _, hres, hlook, hoverwrite, hupd, hfresh, rfl, hsize_p, hsize_v⟩
    obtain ⟨Ω'''_l, ⟨h_l, v_p_l, Ω''_l, u_l, hres_l, hlook_l, hvalid_l, hupd_l, hfresh_l, rfl, hsize_p_l, hsize_v_l⟩, hrel₃⟩ :=
      AssignWrite.preserves_rel hrv.hasLoanOrLoc_false hval_rel hwrite_r
    exact ⟨_, .assign hrv_l hres_l hlook_l hvalid_l hupd_l hfresh_l hsize_p_l hsize_v_l, .done hrel₃⟩
  | ret n₀ _ =>
    exact ⟨.done .ret Ω_l, .ret n₀ Ω_l, .done hrel⟩
  | panic n₀ _ =>
    exact ⟨.done .panic Ω_l, .panic n₀ Ω_l, .done hrel⟩
  | brk n₀ _ i =>
    exact ⟨.done (.brk i) Ω_l, .brk n₀ Ω_l i, .done hrel⟩
  | cont n₀ _ i =>
    exact ⟨.done (.cont i) Ω_l, .cont n₀ Ω_l i, .done hrel⟩
  | loopBreakInner _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopBreakInner hs_l, .done hrel'⟩
  | loopBreakOuter _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopBreakOuter hs_l, .done hrel'⟩
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨res₁_l, hs₁_l, hrel₁⟩ := ih₁ hrel
    cases hrel₁ with
    | done hrel₁' =>
      obtain ⟨res₂_l, hs₂_l, hrel₂⟩ := ih₂ hrel₁'
      exact ⟨res₂_l, .loopContinueInner hs₁_l hs₂_l, hrel₂⟩
  | loopContinueOuter _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopContinueOuter hs_l, .done hrel'⟩
  | loopPanic _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopPanic hs_l, .done hrel'⟩
  | loopReturn _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopReturn hs_l, .done hrel'⟩
  | loopDiv _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hrel
    cases hres_rel with
    | div =>
      exact ⟨.div, .loopDiv hs_l, .div⟩
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    obtain ⟨Ω₁_l, hargs_l, hrel₁⟩ := hargs.preserves_rel hrel
    obtain ⟨Ω₂_l, hinit_l, hrel₂⟩ := hinit.preserves_rel hrel₁
    obtain ⟨res₃_l, hbody_l, hrel₃⟩ := ih hrel₂
    cases hrel₃ with
    | done hrel₃' =>
      obtain ⟨Ω₄_l, hdrop_l, hrel₄⟩ := hdrop.preserves_rel hrel₃'
      obtain ⟨Ω₅_l, hpop_l, hrel₅⟩ := hpop.preserves_rel hrel₄
      rw [← hrel.freshVarShift_eq] at hargs_l hinit_l hbody_l hdrop_l hpop_l
      exact ⟨_, .callRet hfd hargs_l hinit_l hbody_l hdrop_l hpop_l, .done hrel₅⟩
  | callPanic hfd hargs hinit _ ih =>
    obtain ⟨Ω₁_l, hargs_l, hrel₁⟩ := hargs.preserves_rel hrel
    obtain ⟨Ω₂_l, hinit_l, hrel₂⟩ := hinit.preserves_rel hrel₁
    obtain ⟨res₃_l, hbody_l, hrel₃⟩ := ih hrel₂
    cases hrel₃ with
    | done hrel₃' =>
      rw [← hrel.freshVarShift_eq] at hargs_l hinit_l hbody_l
      exact ⟨_, .callPanic hfd hargs_l hinit_l hbody_l, .done hrel₃'⟩
  | callDiv hfd hargs hinit _ ih =>
    obtain ⟨Ω₁_l, hargs_l, hrel₁⟩ := hargs.preserves_rel hrel
    obtain ⟨Ω₂_l, hinit_l, hrel₂⟩ := hinit.preserves_rel hrel₁
    obtain ⟨res₃_l, hbody_l, hrel₃⟩ := ih hrel₂
    cases hrel₃ with
    | div =>
      rw [← hrel.freshVarShift_eq] at hargs_l hinit_l hbody_l
      exact ⟨.div, .callDiv hfd hargs_l hinit_l hbody_l, .div⟩

/-- Statement-level `Eval-LLBC-Preserve-Rel` (Theorem 3.3 of arXiv:2404.02680):
    any `LLBC` evaluation of `s` from a pure `LLBC` state `Ω` lifts to an `HLPL+` evaluation
    of `compileToHLPLStmt s` from `Ω` with related result `res_l ≤ res_r`. -/
theorem StepEvalStmt.llbc_to_hlplPlus_rel
    {prog : Prog} {n : Nat} {Ω : State} {s : Stmt} {res_r : StepResult}
    (hΩ : Ω.isLLBC) (heval : StepEvalStmt .llbc prog n Ω s res_r) :
    (∀ r Ω'_r, res_r = .done r Ω'_r → Ω'_r.isLLBC) ∧
      ∃ res_l, StepEvalStmt .hlplPlus (compileToHLPLProg prog) n Ω (compileToHLPLStmt s) res_l ∧ StepResultRel res_l res_r :=
  StepEvalStmt.llbc_to_hlplPlus_rel_of_stage2
    AssignWrite.preserves_rel DropVars.preserves_rel PopReturn.preserves_rel
    StepEvalStmt.preserves_rel hΩ heval

/-- Unified step-indexed forward simulation from `LLBC` to `HLPL`, covering both
    terminating (`.done`) and diverging (`.div`) executions of `compileToHLPLStmt s`. -/
theorem stepEvalStmt_llbc_to_hlpl
    {prog : Prog} {n : Nat} {Ω_l Ω_r : State} {s : Stmt} {res_r : StepResult}
    (hHLPL : Ω_l.isHLPL) (hLLBC : Ω_r.isLLBC)
    (hrel : StateRel Ω_l Ω_r)
    (heval : StepEvalStmt .llbc prog n Ω_r s res_r) :
    (∀ r Ω'_r, res_r = .done r Ω'_r → Ω'_r.isLLBC) ∧
      ∃ res_l,
        (∀ r Ω'_l, res_l = .done r Ω'_l → Ω'_l.isHLPL) ∧
        StepEvalStmt .hlpl (compileToHLPLProg prog) n Ω_l (compileToHLPLStmt s) res_l ∧
        StepResultRel res_l res_r :=
  stepEvalStmt_llbc_to_hlpl_of_stage2
    AssignWrite.preserves_rel DropVars.preserves_rel PopReturn.preserves_rel
    StepEvalStmt.preserves_rel hHLPL hLLBC hrel heval

/-- End-to-end Forward Simulation from `LLBC` to `HLPL` (`Eval-Preserves-HLPL-LLBC-Rel`,
    Theorem 3.1 of arXiv:2404.02680):
    if `Ω_l ≤ Ω_r` (with `Ω_l` a pure `HLPL` state and `Ω_r` a pure `LLBC` state)
    and `prog, Ω_r ⊢_llbc s ⇓^n (r, Ω'_r)`, then there exists a pure `HLPL` state `Ω'_l` such that
    `compileToHLPLProg prog, Ω_l ⊢_hlpl (compileToHLPLStmt s) ⇓^n (r, Ω'_l)` and `Ω'_l ≤ Ω'_r`. -/
theorem forward_simulation_llbc_to_hlpl
    {prog : Prog} {n : Nat} {Ω_l Ω_r Ω'_r : State} {s : Stmt} {r : Outcome}
    (hHLPL : Ω_l.isHLPL) (hLLBC : Ω_r.isLLBC)
    (hrel : StateRel Ω_l Ω_r)
    (heval : StepEvalStmt .llbc prog n Ω_r s (.done r Ω'_r)) :
    ∃ Ω'_l, Ω'_l.isHLPL ∧ Ω'_r.isLLBC ∧
      StepEvalStmt .hlpl (compileToHLPLProg prog) n Ω_l (compileToHLPLStmt s) (.done r Ω'_l) ∧ StateRel Ω'_l Ω'_r :=
  forward_simulation_llbc_to_hlpl_of_stage2
    AssignWrite.preserves_rel DropVars.preserves_rel PopReturn.preserves_rel
    StepEvalStmt.preserves_rel hHLPL hLLBC hrel heval

/-- Divergence preservation from `LLBC` to `HLPL`:
    if `Ω_l ≤ Ω_r` (with `Ω_l` a pure `HLPL` state and `Ω_r` a pure `LLBC` state)
    and `s` diverges from `Ω_r` in `LLBC`, then `compileToHLPLStmt s` also diverges from `Ω_l` in `HLPL`. -/
theorem diverges_llbc_to_hlpl
    {prog : Prog} {Ω_l Ω_r : State} {s : Stmt}
    (hHLPL : Ω_l.isHLPL) (hLLBC : Ω_r.isLLBC)
    (hrel : StateRel Ω_l Ω_r)
    (hdiv : Diverges .llbc prog Ω_r s) :
    Diverges .hlpl (compileToHLPLProg prog) Ω_l (compileToHLPLStmt s) :=
  diverges_llbc_to_hlpl_of_stage2
    AssignWrite.preserves_rel DropVars.preserves_rel PopReturn.preserves_rel
    StepEvalStmt.preserves_rel hHLPL hLLBC hrel hdiv

end LeanDev.LLBC
