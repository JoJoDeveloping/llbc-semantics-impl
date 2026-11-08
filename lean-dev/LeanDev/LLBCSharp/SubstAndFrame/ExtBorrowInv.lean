import LeanDev.LLBCSharp.SubstAndFrame.Union

namespace LeanDev.LLBCSharp

private theorem Val.hasNoLoansOrBorrows_of_isPlainVal {v : Val}
    (hplain : v.isPlainVal = Bool.true) :
    v.hasNoLoansOrBorrows = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih =>
    simp only [Val.isPlainVal] at hplain
    exact ih hplain
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    simp only [Val.hasNoLoansOrBorrows, ih₀ hplain.1, ih₁ hplain.2, Bool.and_self]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

private theorem Val.hasNoLoansOrBorrows_of_isAnonClearable {v : Val}
    (hclear : v.isAnonClearable = Bool.true) :
    v.hasNoLoansOrBorrows = Bool.true := by
  induction v with
  | lit _ | bot _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih hclear
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hclear
    simp only [Val.hasNoLoansOrBorrows, ih₀ hclear.1, ih₁ hclear.2, Bool.and_self]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hclear

private theorem containsLoan_of_containsBorrowShrRes_val {v : Val} {ℓ : Loan}
    (h : v.containsBorrowShrRes ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | lit _ | bot _ | sym _ _ | loanMut _ _ | ignored _ =>
    simp [Val.containsBorrowShrRes] at h
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simpa [Val.containsBorrowShrRes, Val.containsLoan] using h
  | left v _ ih | right v _ ih =>
    simpa [Val.containsBorrowShrRes, Val.containsLoan] using ih h
  | borrowMut ℓ' v ih | loanShr ℓ' v ih =>
    simp only [Val.containsBorrowShrRes] at h
    simp [Val.containsLoan, ih h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · simp [Val.containsLoan, ih₀ h₀]
    · simp [Val.containsLoan, ih₁ h₁]

private theorem containsLoan_of_containsBorrowShrRes_abs {A : RegionAbs} {ℓ : Loan}
    (h : A.containsBorrowShrRes ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  simp only [RegionAbs.containsBorrowShrRes, RegionAbs.containsLoan, List.any_eq_true] at h ⊢
  obtain ⟨v, hv, hcon⟩ := h
  exact ⟨v, hv, containsLoan_of_containsBorrowShrRes_val hcon⟩

private theorem eq_of_mem_list_of_countP_le_one {xs : List RegionAbs} {A B : RegionAbs}
    (huniq : xs.countP (fun C => C.absId == A.absId) ≤ 1)
    (hmemA : A ∈ xs) (hB : B ∈ xs) (hId : B.absId = A.absId) : B = A := by
  induction xs with
  | nil => nomatch hmemA
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmemA with hEqA | hmemA_tl
    · rcases List.mem_cons.mp hB with hEqB | hB_tl
      · exact hEqB.trans hEqA.symm
      · have hhd : (hd.absId == A.absId) = Bool.true := beq_iff_eq.mpr (congrArg RegionAbs.absId hEqA.symm)
        rw [List.countP_cons, hhd] at huniq
        simp only [↓reduceIte] at huniq
        have hz : tl.countP (fun C => C.absId == A.absId) = 0 := by omega
        have hfalse := List.countP_eq_zero.mp hz B hB_tl
        simp [hId] at hfalse
    · rcases List.mem_cons.mp hB with hEqB | hB_tl
      · have hhd : (hd.absId == A.absId) = Bool.true :=
          beq_iff_eq.mpr ((congrArg RegionAbs.absId hEqB.symm).trans hId)
        rw [List.countP_cons, hhd] at huniq
        simp only [↓reduceIte] at huniq
        have hz : tl.countP (fun C => C.absId == A.absId) = 0 := by omega
        have hfalse := List.countP_eq_zero.mp hz A hmemA_tl
        simp at hfalse
      · simp only [List.countP_cons] at huniq
        exact ih (by split at huniq <;> omega) hmemA_tl hB_tl

private theorem eq_of_mem_abs_of_uniqueAbsAt {Ω : State} {A B : RegionAbs}
    (hA : Ω.findAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (hB : B ∈ Ω.abs) (hId : B.absId = A.absId) : B = A :=
  eq_of_mem_list_of_countP_le_one huniq (List.mem_of_find?_eq_some hA) hB hId

private theorem RewriteBorrowShr.preserves_allUniqueAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hu : Ω₁.AllUniqueAbs) :
    Ω₂.AllUniqueAbs := by
  induction hrew with
  | refl => exact hu
  | step _ _ hupd _ ih =>
    unfold State.AllUniqueAbs at ih ⊢; rwa [State.abs_map_absId_update hupd]

private theorem RewriteBorrowShrRes.preserves_allUniqueAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hu : Ω₁.AllUniqueAbs) :
    Ω₂.AllUniqueAbs := by
  induction hrew with
  | refl => exact hu
  | stepShr _ _ hupd _ ih =>
    unfold State.AllUniqueAbs at ih ⊢; rwa [State.abs_map_absId_update hupd]
  | stepRes _ _ hupd _ ih =>
    unfold State.AllUniqueAbs at ih ⊢; rwa [State.abs_map_absId_update hupd]

private theorem RewriteBorrowShrList.preserves_allUniqueAbs {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hu : Ω₁.AllUniqueAbs) :
    Ω₂.AllUniqueAbs := by
  induction hrew with
  | nil => exact hu
  | cons hhead _ ih => exact ih (hhead.preserves_allUniqueAbs hu)

private theorem RewriteBorrowShr.freshAbsId_iff {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (absId : AbsId) :
    Ω₂.FreshAbsId absId ↔ Ω₁.FreshAbsId absId := by
  have hmap : ∀ {Ω_a Ω_b : State} {h : Hole} {w : Val},
      Ω_a.update h w = some Ω_b → Ω_b.abs.map RegionAbs.absId = Ω_a.abs.map RegionAbs.absId := by
    intro Ω_a Ω_b h w hupd
    induction h generalizing w Ω_b with
    | id _ => simp [State.update] at hupd; subst hupd; rfl
    | abs a idx =>
      simp only [State.update] at hupd
      split at hupd <;> try contradiction
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd; subst hupd
      simp only [State.updateAbsVals, List.map_map]
      apply List.map_congr_left
      intro B _; simp only [Function.comp_apply]; split <;> rfl
    | step h₀ δ ih =>
      cases δ <;> simp only [State.update] at hupd <;>
        (split at hupd <;> try contradiction) <;> exact ih hupd
  have heq : Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
    induction hrew with
    | refl => rfl
    | step _ _ hupd _ ih => exact (hmap hupd).trans ih
  simp only [State.FreshAbsId, State.containsAbsId]
  constructor <;> intro hf ⟨B, hB, hId⟩ <;> apply hf
  · have hmem : absId ∈ Ω₁.abs.map RegionAbs.absId := hId ▸ List.mem_map_of_mem hB
    rw [← heq] at hmem
    obtain ⟨C, hC, hCId⟩ := List.mem_map.mp hmem
    exact ⟨C, hC, hCId⟩
  · have hmem : absId ∈ Ω₂.abs.map RegionAbs.absId := hId ▸ List.mem_map_of_mem hB
    rw [heq] at hmem
    obtain ⟨C, hC, hCId⟩ := List.mem_map.mp hmem
    exact ⟨C, hC, hCId⟩

private theorem RewriteBorrowShrRes.freshAbsId_iff {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (absId : AbsId) :
    Ω₂.FreshAbsId absId ↔ Ω₁.FreshAbsId absId := by
  have hmap : ∀ {Ω_a Ω_b : State} {h : Hole} {w : Val},
      Ω_a.update h w = some Ω_b → Ω_b.abs.map RegionAbs.absId = Ω_a.abs.map RegionAbs.absId := by
    intro Ω_a Ω_b h w hupd
    induction h generalizing w Ω_b with
    | id _ => simp [State.update] at hupd; subst hupd; rfl
    | abs a idx =>
      simp only [State.update] at hupd
      split at hupd <;> try contradiction
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd; subst hupd
      simp only [State.updateAbsVals, List.map_map]
      apply List.map_congr_left
      intro B _; simp only [Function.comp_apply]; split <;> rfl
    | step h₀ δ ih =>
      cases δ <;> simp only [State.update] at hupd <;>
        (split at hupd <;> try contradiction) <;> exact ih hupd
  have heq : Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
    induction hrew with
    | refl => rfl
    | stepShr _ _ hupd _ ih => exact (hmap hupd).trans ih
    | stepRes _ _ hupd _ ih => exact (hmap hupd).trans ih
  simp only [State.FreshAbsId, State.containsAbsId]
  constructor <;> intro hf ⟨B, hB, hId⟩ <;> apply hf
  · have hmem : absId ∈ Ω₁.abs.map RegionAbs.absId := hId ▸ List.mem_map_of_mem hB
    rw [← heq] at hmem
    obtain ⟨C, hC, hCId⟩ := List.mem_map.mp hmem
    exact ⟨C, hC, hCId⟩
  · have hmem : absId ∈ Ω₂.abs.map RegionAbs.absId := hId ▸ List.mem_map_of_mem hB
    rw [heq] at hmem
    obtain ⟨C, hC, hCId⟩ := List.mem_map.mp hmem
    exact ⟨C, hC, hCId⟩

private theorem State.AllUniqueAbs.of_stateRelHLLC {Ω_l Ω_r : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω_l Ω_r k e) (hu : Ω_l.AllUniqueAbs) :
    Ω_r.AllUniqueAbs :=
  hrel.preserves_allUniqueAbs hu

private theorem list_find?_eq_none_of_countP_zero {α : Type _} (p : α → Bool) {xs : List α}
    (hz : xs.countP p = 0) :
    xs.find? p = none := by
  rw [List.countP_eq_zero] at hz
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.find?_cons]
    have hhd : p hd = Bool.false := Bool.not_eq_true _ |>.mp (hz hd List.mem_cons_self)
    rw [hhd]
    exact ih (fun x hx => hz x (List.mem_cons_of_mem _ hx))

private theorem list_map_ite_eq_self_of_countP_zero {xs : List RegionAbs} {absId : AbsId}
    (hz : xs.countP (fun B => B.absId == absId) = 0) (vals' : List Val) :
    xs.map (fun B => if B.absId == absId then { B with vals := vals' } else B) = xs := by
  rw [List.countP_eq_zero] at hz
  calc
    xs.map (fun B => if B.absId == absId then { B with vals := vals' } else B)
      = xs.map id := by
        apply List.map_congr_left
        intro B hB
        have hne : (B.absId == absId) = Bool.false := Bool.not_eq_true _ |>.mp (hz B hB)
        simp [hne]
    _ = xs := List.map_id xs

/-! #### Chunk 2: `ExtBorrowInv`, `CallFrameSubst`, and Call-Body Framing -/

def Val.closedUnder (S : Loan → Prop) : Val → Prop
  | .lit _ | .bot _ | .sym _ _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ => True
  | .left v _ | .right v _ => v.closedUnder S
  | .pair v₀ v₁ => v₀.closedUnder S ∧ v₁.closedUnder S
  | .borrowMut ℓ₁ u | .loanShr ℓ₁ u =>
      (S ℓ₁ → ∀ ℓ₂, u.containsLoan ℓ₂ = Bool.true → S ℓ₂) ∧ u.closedUnder S

def State.ClosedFor (S : Loan → Prop) (Ω : State) : Prop :=
  (∀ x w ℓ', Ω (.var x) = some w → w.containsLoan ℓ' = Bool.true → S ℓ') ∧
  (∀ id w, Ω id = some w → w.closedUnder S) ∧
  (∀ A ∈ Ω.abs, ∀ w ∈ A.vals, w.closedUnder S)

def ExtBorrowInv (ℓ : Loan) (Ω : State) : Prop :=
  (Ω.containsBorrowMut ℓ ∨ Ω.containsBorrowShrRes ℓ) ∧
  ¬ Ω.containsLoanMut ℓ ∧
  ¬ Ω.containsLoanShr ℓ ∧
  ∃ S : Loan → Prop, ¬ S ℓ ∧ Ω.ClosedFor S

theorem Val.closedUnder_of_hasNoLoansOrBorrows {v : Val} {S : Loan → Prop}
    (h : v.hasNoLoansOrBorrows = Bool.true) :
    v.closedUnder S := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => trivial
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.hasNoLoansOrBorrows] at h

theorem Val.containsBorrowShrRes_eq_false_of_containsLoan_false {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  cases hb : v.containsBorrowShrRes ℓ
  · rfl
  · rw [containsLoan_of_containsBorrowShrRes_val hb] at h; cases h

theorem Val.containsLoanMut_eq_false_of_containsLoan_false {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) :
    v.containsLoanMut ℓ = Bool.false := by
  cases hb : v.containsLoanMut ℓ
  · rfl
  · rw [Val.containsLoan_of_containsLoanMut hb] at h; cases h

theorem Val.containsLoanShr_eq_false_of_containsLoan_false {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) :
    v.containsLoanShr ℓ = Bool.false := by
  cases hb : v.containsLoanShr ℓ
  · rfl
  · rw [Val.containsLoan_of_containsLoanShr hb] at h; cases h

theorem Val.closedUnder_congr {v : Val} {S S' : Loan → Prop}
    (hagree : ∀ ℓ', v.containsLoan ℓ' = Bool.true → (S' ℓ' ↔ S ℓ'))
    (hclosed : v.closedUnder S) :
    v.closedUnder S' := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => trivial
  | left v _ ih | right v _ ih =>
    exact ih (fun ℓ' h => hagree ℓ' h) hclosed
  | pair v₀ v₁ ih₀ ih₁ =>
    exact ⟨ih₀ (fun ℓ' h => hagree ℓ' (by simp [Val.containsLoan, h])) hclosed.1,
           ih₁ (fun ℓ' h => hagree ℓ' (by simp [Val.containsLoan, h])) hclosed.2⟩
  | borrowMut ℓ₁ u ih | loanShr ℓ₁ u ih =>
    obtain ⟨himp, hu⟩ := hclosed
    refine ⟨fun hs₁ ℓ₂ h₂ => ?_, ih (fun ℓ' h => hagree ℓ' (by simp [Val.containsLoan, h])) hu⟩
    have h₁_con : (Val.borrowMut ℓ₁ u).containsLoan ℓ₁ = Bool.true := by simp [Val.containsLoan]
    have h₂_con : (Val.borrowMut ℓ₁ u).containsLoan ℓ₂ = Bool.true := by simp [Val.containsLoan, h₂]
    exact (hagree ℓ₂ h₂_con).mpr (himp ((hagree ℓ₁ h₁_con).mp hs₁) ℓ₂ h₂)

theorem State.ClosedFor.congr {Ω : State} {S S' : Loan → Prop}
    (hagree : ∀ ℓ', Ω.containsLoan ℓ' → (S' ℓ' ↔ S ℓ'))
    (hclosed : Ω.ClosedFor S) :
    Ω.ClosedFor S' := by
  refine ⟨?_, ?_, ?_⟩
  · intro x w ℓ' hx hcon
    exact (hagree ℓ' (Or.inl ⟨.var x, w, hx, hcon⟩)).mpr (hclosed.1 x w ℓ' hx hcon)
  · intro id w hid
    exact Val.closedUnder_congr (fun ℓ' hcon => hagree ℓ' (Or.inl ⟨id, w, hid, hcon⟩))
      (hclosed.2.1 id w hid)
  · intro A hA w hw
    exact Val.closedUnder_congr
      (fun ℓ' hcon => hagree ℓ' (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, hcon⟩⟩))
      (hclosed.2.2 A hA w hw)

theorem State.containsLoan_of_lookup_val {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hcon : v.containsLoan ℓ = Bool.true) :
    Ω.containsLoan ℓ := by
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
      rename_i u₀ u₁ hp; cases hlook; exact ih hp (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; exact ih hp (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hp; cases hlook; exact ih hp (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hp; cases hlook; exact ih hp (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; exact ih hp (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; exact ih hp (by simp [Val.containsLoan, hcon])

theorem State.containsLoanMut_of_lookup_val {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hcon : v.containsLoanMut ℓ = Bool.true) :
    Ω.containsLoanMut ℓ := by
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
      rename_i u₀ u₁ hp; cases hlook; exact ih hp (by simp [Val.containsLoanMut, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; exact ih hp (by simp [Val.containsLoanMut, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hp; cases hlook; exact ih hp (by simp [Val.containsLoanMut, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hp; cases hlook; exact ih hp (by simp [Val.containsLoanMut, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; exact ih hp (by simp [Val.containsLoanMut, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; exact ih hp (by simp [Val.containsLoanMut, hcon])

theorem ExtBorrowInv.containsLoan {ℓ : Loan} {Ω : State} (hinv : ExtBorrowInv ℓ Ω) :
    Ω.containsLoan ℓ := by
  rcases hinv.1 with hbm | hbs
  · exact State.containsLoan_of_containsBorrowMut hbm
  · rcases hbs with ⟨id, v, hid, hv⟩ | ⟨A, hA, hAb⟩
    · exact Or.inl ⟨id, v, hid, containsLoan_of_containsBorrowShrRes_val hv⟩
    · exact Or.inr ⟨A, hA, containsLoan_of_containsBorrowShrRes_abs hAb⟩

theorem ExtBorrowInv.not_freshLoan {ℓ : Loan} {Ω : State} (hinv : ExtBorrowInv ℓ Ω) :
    ¬ Ω.FreshLoan ℓ :=
  fun hf => hf hinv.containsLoan

theorem State.ClosedFor.lookup_closedUnder {S : Loan → Prop} {Ω : State}
    (hclosed : Ω.ClosedFor S) {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) :
    v.closedUnder S := by
  induction h generalizing v with
  | id i => exact hclosed.2.1 i v hlook
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      exact hclosed.2.2 A (List.mem_of_find?_eq_some hfind) v (List.mem_of_getElem? hlook)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; exact (ih hp).1
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; exact (ih hp).2
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hp; cases hlook; have ih' := ih hp; exact ih'
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hp; cases hlook; have ih' := ih hp; exact ih'
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; exact (ih hp).2
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; exact (ih hp).2

theorem State.ClosedFor.resolvePlace_loans {S : Loan → Prop} {Ω : State}
    (hclosed : Ω.ClosedFor S) {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) :
    ∀ {v : Val} {ℓ' : Loan}, Ω.lookup h = some v → v.containsLoan ℓ' = Bool.true → S ℓ' := by
  refine @ResolvePlace.rec Ω
    (fun _ _ h _ => ∀ {v : Val} {ℓ' : Loan}, Ω.lookup h = some v → v.containsLoan ℓ' = Bool.true → S ℓ')
    (fun _ _ h _ => ∀ {v : Val} {ℓ' : Loan}, Ω.lookup h = some v → v.containsLoan ℓ' = Bool.true → S ℓ')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro _ x _ _ v ℓ' hlook hcon
    exact hclosed.1 x v ℓ' hlook hcon
  · intro _ _ h₀ v₀ v₁ _ hlook₀ ih v ℓ' hlook hcon
    simp only [State.lookup, hlook₀, Option.some.injEq] at hlook
    subst hlook
    exact ih hlook₀ (by simp [Val.containsLoan, hcon])
  · intro _ _ h₀ v₀ v₁ _ hlook₀ _ ih v ℓ' hlook hcon
    simp only [State.lookup, hlook₀, Option.some.injEq] at hlook
    subst hlook
    exact ih hlook₀ (by simp [Val.containsLoan, hcon])
  · intro _ _ h₀ v₀ τ₁ _ hlook₀ ih v ℓ' hlook hcon
    simp only [State.lookup, hlook₀, Option.some.injEq] at hlook
    subst hlook
    exact ih hlook₀ (by simp [Val.containsLoan, hcon])
  · intro _ _ h₀ v₀ τ₀ _ hlook₀ ih v ℓ' hlook hcon
    simp only [State.lookup, hlook₀, Option.some.injEq] at hlook
    subst hlook
    exact ih hlook₀ (by simp [Val.containsLoan, hcon])
  · intro _ _ h₀ ℓ₀ v₀ _ _ hlook₀ ih v ℓ' hlook hcon
    simp only [State.lookup, hlook₀, Option.some.injEq] at hlook
    subst hlook
    have hs₀ : S ℓ₀ := ih hlook₀ (by simp [Val.containsLoan])
    exact (hclosed.lookup_closedUnder hlook₀).1 hs₀ ℓ' hcon
  · intro _ h₀ h_loan ℓ₀ _ v₀ _ hlook₀ hloan ih v ℓ' hlook hcon
    rw [hloan] at hlook
    injection hlook with hv
    subst hv
    have hs₀ : S ℓ₀ := ih hlook₀ (by simp [Val.containsLoan])
    simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hcon
    rcases hcon with rfl | hv₀
    · exact hs₀
    · exact (hclosed.lookup_closedUnder hloan).1 hs₀ ℓ' hv₀
  · intro _ _ _ _ ih v ℓ' hlook hcon
    exact ih hlook hcon
  · intro _ h₀ ℓ₀ v₀ _ hlook₀ ih v ℓ' hlook hcon
    simp only [State.lookup, hlook₀, Option.some.injEq] at hlook
    subst hlook
    exact ih hlook₀ (by simp [Val.containsLoan, hcon])

theorem ResolvePlace.not_insideAbs_of_ne_imm {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hk : k ≠ .imm) (hres : ResolvePlace Ω k p h) :
    h.insideAbs = Bool.false := by
  refine @ResolvePlace.rec Ω
    (fun k _ h _ => k ≠ .imm → h.insideAbs = Bool.false)
    (fun k _ h _ => k ≠ .imm → h.insideAbs = Bool.false)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres hk
  · intro _ _ _ _ _; rfl
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)
  · intro _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)

theorem State.ClosedFor.of_update {S S' : Loan → Prop} {Ω Ω' : State} {h : Hole} {v w : Val}
    (hclosed : Ω.ClosedFor S)
    (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h w = some Ω')
    (hw_closed : w.closedUnder S')
    (hagree : ∀ ℓ', Ω.containsLoan ℓ' → (S' ℓ' ↔ S ℓ'))
    (himp : (∀ ℓ', v.containsLoan ℓ' = Bool.true → S ℓ') →
            (∀ ℓ', w.containsLoan ℓ' = Bool.true → S' ℓ')) :
    Ω'.ClosedFor S' := by
  have hclosed' : Ω.ClosedFor S' := hclosed.congr hagree
  induction h generalizing v w Ω' with
  | id i =>
    simp only [State.lookup] at hlook
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    refine ⟨?_, ?_, hclosed'.2.2⟩
    · intro x u ℓ' hx hcon
      by_cases hEq : Ident.var x = i
      · subst hEq
        simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hx
        subst hx
        exact himp (fun ℓ₂ h₂ => hclosed.1 x v ℓ₂ hlook h₂) ℓ' hcon
      · rw [State.set_ne _ _ hEq] at hx
        exact hclosed'.1 x u ℓ' hx hcon
    · intro id' u hid'
      by_cases hEq : id' = i
      · subst hEq
        simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
        subst hid'
        exact hw_closed
      · rw [State.set_ne _ _ hEq] at hid'
        exact hclosed'.2.1 id' u hid'
  | abs absId idx =>
    simp only [State.lookup] at hlook
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      refine ⟨hclosed'.1, hclosed'.2.1, ?_⟩
      intro B' hB' u hu
      simp only [State.updateAbsVals, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      by_cases hEq : B.absId == absId
      · simp only [hEq, ↓reduceIte] at hu
        rcases List.mem_or_eq_of_mem_set hu with hu_mem | rfl
        · exact hclosed'.2.2 A (List.mem_of_find?_eq_some hfind) u hu_mem
        · exact hw_closed
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hu
        exact hclosed'.2.2 B hB u hu
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> simp only [State.update] at hupd
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; rw [hp] at hupd
      have hu₁_closed : u₁.closedUnder S' := (hclosed'.lookup_closedUnder hp).2
      refine ih hp hupd ⟨hw_closed, hu₁_closed⟩ (fun hpair ℓ' hcon => ?_)
      simp only [Val.containsLoan, Bool.or_eq_true] at hcon
      rcases hcon with hw | hu₁
      · exact himp (fun ℓ₂ h₂ => hpair ℓ₂ (by simp [Val.containsLoan, h₂])) ℓ' hw
      · exact (hagree ℓ' (State.containsLoan_of_lookup_val hp (by simp [Val.containsLoan, hu₁]))).mpr
          (hpair ℓ' (by simp [Val.containsLoan, hu₁]))
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; rw [hp] at hupd
      have hu₀_closed : u₀.closedUnder S' := (hclosed'.lookup_closedUnder hp).1
      refine ih hp hupd ⟨hu₀_closed, hw_closed⟩ (fun hpair ℓ' hcon => ?_)
      simp only [Val.containsLoan, Bool.or_eq_true] at hcon
      rcases hcon with hu₀ | hw
      · exact (hagree ℓ' (State.containsLoan_of_lookup_val hp (by simp [Val.containsLoan, hu₀]))).mpr
          (hpair ℓ' (by simp [Val.containsLoan, hu₀]))
      · exact himp (fun ℓ₂ h₂ => hpair ℓ₂ (by simp [Val.containsLoan, h₂])) ℓ' hw
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hp; cases hlook; rw [hp] at hupd
      exact ih hp hupd hw_closed himp
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hp; cases hlook; rw [hp] at hupd
      exact ih hp hupd hw_closed himp
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; rw [hp] at hupd
      have hℓ₀_con : Ω.containsLoan ℓ₀ := State.containsLoan_of_lookup_val hp (by simp [Val.containsLoan])
      have hbm_closed : (Val.borrowMut ℓ₀ w).closedUnder S' := by
        refine ⟨fun hs' ℓ₂ h₂ => ?_, hw_closed⟩
        have hs₀ : S ℓ₀ := (hagree ℓ₀ hℓ₀_con).mp hs'
        exact himp ((hclosed.lookup_closedUnder hp).1 hs₀) ℓ₂ h₂
      refine ih hp hupd hbm_closed (fun hbm ℓ' hcon => ?_)
      simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hcon
      rcases hcon with hEq | hw
      · subst hEq; exact (hagree _ hℓ₀_con).mpr (hbm _ (by simp [Val.containsLoan]))
      · exact himp (fun ℓ₂ h₂ => hbm ℓ₂ (by simp [Val.containsLoan, h₂])) ℓ' hw
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; rw [hp] at hupd
      have hℓ₀_con : Ω.containsLoan ℓ₀ := State.containsLoan_of_lookup_val hp (by simp [Val.containsLoan])
      have hls_closed : (Val.loanShr ℓ₀ w).closedUnder S' := by
        refine ⟨fun hs' ℓ₂ h₂ => ?_, hw_closed⟩
        have hs₀ : S ℓ₀ := (hagree ℓ₀ hℓ₀_con).mp hs'
        exact himp ((hclosed.lookup_closedUnder hp).1 hs₀) ℓ₂ h₂
      refine ih hp hupd hls_closed (fun hls ℓ' hcon => ?_)
      simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hcon
      rcases hcon with hEq | hw
      · subst hEq; exact (hagree _ hℓ₀_con).mpr (hls _ (by simp [Val.containsLoan]))
      · exact himp (fun ℓ₂ h₂ => hls ℓ₂ (by simp [Val.containsLoan, h₂])) ℓ' hw

theorem State.update_not_containsLoanMut {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ)
    (hw : w.containsLoanMut ℓ = Bool.false)
    (hupd : Ω.update h w = some Ω') :
    ¬ Ω'.containsLoanMut ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rintro (⟨id', u, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · by_cases hEq : id' = i
      · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
        subst hid'; rw [hw] at hcon; cases hcon
      · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', u, hid', hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      rintro (⟨id', u, hid', hcon⟩ | ⟨B', hB', hcon⟩)
      · exact hno (Or.inl ⟨id', u, hid', hcon⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == absId
        · simp only [hEq, ↓reduceIte, RegionAbs.containsLoanMut, List.any_eq_true] at hcon
          obtain ⟨u, hu, hu_con⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with hu_mem | rfl
          · exact hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, List.any_eq_true.mpr ⟨u, hu_mem, hu_con⟩⟩)
          · rw [hw] at hu_con; cases hu_con
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hno (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i u₀ u₁ hp
      have hu₁ : u₁.containsLoanMut ℓ = Bool.false := by
        cases hc : u₁.containsLoanMut ℓ
        · rfl
        · exact False.elim (hno (State.containsLoanMut_of_lookup_val hp (by simp [Val.containsLoanMut, hc])))
      exact ih (by simp [Val.containsLoanMut, hw, hu₁]) hupd
    · split at hupd <;> try contradiction
      rename_i u₀ u₁ hp
      have hu₀ : u₀.containsLoanMut ℓ = Bool.false := by
        cases hc : u₀.containsLoanMut ℓ
        · rfl
        · exact False.elim (hno (State.containsLoanMut_of_lookup_val hp (by simp [Val.containsLoanMut, hc])))
      exact ih (by simp [Val.containsLoanMut, hu₀, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsLoanMut, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsLoanMut, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsLoanMut, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsLoanMut, hw]) hupd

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
      rename_i ℓ₀ u₀ hp; cases hlook; exact ih hp (by simp [Val.containsLoanShr, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; exact ih hp (by simp [Val.containsLoanShr, hcon])

theorem State.update_not_containsLoanShr {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ)
    (hw : w.containsLoanShr ℓ = Bool.false)
    (hupd : Ω.update h w = some Ω') :
    ¬ Ω'.containsLoanShr ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rintro (⟨id', u, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · by_cases hEq : id' = i
      · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
        subst hid'; rw [hw] at hcon; cases hcon
      · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', u, hid', hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      rintro (⟨id', u, hid', hcon⟩ | ⟨B', hB', hcon⟩)
      · exact hno (Or.inl ⟨id', u, hid', hcon⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == absId
        · simp only [hEq, ↓reduceIte, RegionAbs.containsLoanShr, List.any_eq_true] at hcon
          obtain ⟨u, hu, hu_con⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with hu_mem | rfl
          · exact hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, List.any_eq_true.mpr ⟨u, hu_mem, hu_con⟩⟩)
          · rw [hw] at hu_con; cases hu_con
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hno (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i u₀ u₁ hp
      have hu₁ : u₁.containsLoanShr ℓ = Bool.false := by
        cases hc : u₁.containsLoanShr ℓ
        · rfl
        · exact False.elim (hno (State.containsLoanShr_of_lookup_val hp (by simp [Val.containsLoanShr, hc])))
      exact ih (by simp [Val.containsLoanShr, hw, hu₁]) hupd
    · split at hupd <;> try contradiction
      rename_i u₀ u₁ hp
      have hu₀ : u₀.containsLoanShr ℓ = Bool.false := by
        cases hc : u₀.containsLoanShr ℓ
        · rfl
        · exact False.elim (hno (State.containsLoanShr_of_lookup_val hp (by simp [Val.containsLoanShr, hc])))
      exact ih (by simp [Val.containsLoanShr, hu₀, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsLoanShr, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsLoanShr, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsLoanShr, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ₀ u₀ hp
      have hne : (ℓ == ℓ₀) = Bool.false := by
        cases hEq : ℓ == ℓ₀
        · rfl
        · exact False.elim (hno (State.containsLoanShr_of_lookup_val hp (by simp [Val.containsLoanShr, hEq])))
      exact ih (by simp [Val.containsLoanShr, hne, hw]) hupd

theorem State.containsBorrowMut_of_lookup_val {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hcon : v.containsBorrowMut ℓ = Bool.true) :
    Ω.containsBorrowMut ℓ := by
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
      rename_i u₀ u₁ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowMut, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowMut, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowMut, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowMut, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowMut, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowMut, hcon])

theorem State.containsBorrowShrRes_of_lookup_val {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hcon : v.containsBorrowShrRes ℓ = Bool.true) :
    Ω.containsBorrowShrRes ℓ := by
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
      rename_i u₀ u₁ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])

theorem State.update_borrows_of_uniqueAbsIn {Ω Ω' : State} {h : Hole} {v w : Val} (ℓ : Loan)
    (huniq : h.UniqueAbsIn Ω)
    (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h w = some Ω') :
    (Ω.containsBorrowMut ℓ → v.containsBorrowMut ℓ = Bool.true ∨ Ω'.containsBorrowMut ℓ) ∧
    (Ω.containsBorrowShrRes ℓ → v.containsBorrowShrRes ℓ = Bool.true ∨ Ω'.containsBorrowShrRes ℓ) := by
  induction h generalizing v w Ω' with
  | id i =>
    simp only [State.lookup] at hlook
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    refine ⟨?_, ?_⟩
    · rintro (⟨id', u, hid', hcon⟩ | ⟨A, hA, hcon⟩)
      · by_cases hEq : id' = i
        · subst hEq; rw [hlook] at hid'; injection hid' with hEq_u; subst hEq_u; exact Or.inl hcon
        · exact Or.inr (Or.inl ⟨id', u, by rwa [State.set_ne _ _ hEq], hcon⟩)
      · exact Or.inr (Or.inr ⟨A, hA, hcon⟩)
    · rintro (⟨id', u, hid', hcon⟩ | ⟨A, hA, hcon⟩)
      · by_cases hEq : id' = i
        · subst hEq; rw [hlook] at hid'; injection hid' with hEq_u; subst hEq_u; exact Or.inl hcon
        · exact Or.inr (Or.inl ⟨id', u, by rwa [State.set_ne _ _ hEq], hcon⟩)
      · exact Or.inr (Or.inr ⟨A, hA, hcon⟩)
  | abs absId idx =>
    simp only [Hole.UniqueAbsIn, Hole.absId?] at huniq
    simp only [State.lookup] at hlook
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook hupd
      split at hupd <;> try contradiction
      rename_i hlt
      simp only [Option.some.injEq] at hupd
      subst hupd
      have hfind' : List.find? (fun (B : RegionAbs) => B.absId == absId) Ω.abs = some A := hfind
      have hIdA_beq := List.find?_some hfind'
      have hIdA : A.absId = absId := eq_of_beq hIdA_beq
      have hfindA : Ω.findAbs? A.absId = some A := by rwa [hIdA]
      have huniqA : Ω.UniqueAbsAt A.absId := by rwa [hIdA]
      have hfind_upd : (Ω.updateAbsVals absId (A.vals.set idx w)).findAbs? absId =
          some { A with vals := A.vals.set idx w } :=
        State.findAbs?_updateAbsVals_self hfind (A.vals.set idx w)
      have hmem' : { A with vals := A.vals.set idx w } ∈ (Ω.updateAbsVals absId (A.vals.set idx w)).abs :=
        List.mem_of_find?_eq_some hfind_upd
      refine ⟨?_, ?_⟩
      · rintro (⟨id', u, hid', hcon⟩ | ⟨B, hB, hcon⟩)
        · exact Or.inr (Or.inl ⟨id', u, hid', hcon⟩)
        · by_cases hEq : B.absId = absId
          · have hBA : B = A := eq_of_mem_abs_of_uniqueAbsAt hfindA huniqA hB (hEq.trans hIdA.symm)
            subst B
            simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hcon
            obtain ⟨u, hu, hu_con⟩ := hcon
            obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hu
            by_cases hj : j = idx
            · subst hj
              rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hlook
              subst hlook
              exact Or.inl hu_con
            · right; right
              refine ⟨{ A with vals := A.vals.set idx w }, hmem', List.any_eq_true.mpr ⟨A.vals[j], ?_, hu_con⟩⟩
              have hset_j : (A.vals.set idx w)[j]'(by simp [hj_lt]) = A.vals[j] :=
                List.getElem_set_ne (Ne.symm hj) (by simp [hj_lt])
              rw [← hset_j]
              exact List.getElem_mem _
          · right; right
            refine ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hEq]⟩, hcon⟩
      · rintro (⟨id', u, hid', hcon⟩ | ⟨B, hB, hcon⟩)
        · exact Or.inr (Or.inl ⟨id', u, hid', hcon⟩)
        · by_cases hEq : B.absId = absId
          · have hBA : B = A := eq_of_mem_abs_of_uniqueAbsAt hfindA huniqA hB (hEq.trans hIdA.symm)
            subst B
            simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcon
            obtain ⟨u, hu, hu_con⟩ := hcon
            obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hu
            by_cases hj : j = idx
            · subst hj
              rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hlook
              subst hlook
              exact Or.inl hu_con
            · right; right
              refine ⟨{ A with vals := A.vals.set idx w }, hmem', List.any_eq_true.mpr ⟨A.vals[j], ?_, hu_con⟩⟩
              have hset_j : (A.vals.set idx w)[j]'(by simp [hj_lt]) = A.vals[j] :=
                List.getElem_set_ne (Ne.symm hj) (by simp [hj_lt])
              rw [← hset_j]
              exact List.getElem_mem _
          · right; right
            refine ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hEq]⟩, hcon⟩
  | step h₀ δ ih =>
    have huniq₀ : h₀.UniqueAbsIn Ω := huniq
    cases δ <;> simp only [State.lookup] at hlook <;> simp only [State.update] at hupd
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; rw [hp] at hupd
      have hlook₀' := State.lookup_of_update hupd
      obtain ⟨ihm, ihs⟩ := ih huniq₀ hp hupd
      refine ⟨fun hm => ?_, fun hs => ?_⟩
      · rcases ihm hm with hcon | hΩ'
        · simp only [Val.containsBorrowMut, Bool.or_eq_true] at hcon
          exact hcon.elim Or.inl (fun h₁ => Or.inr (State.containsBorrowMut_of_lookup_val hlook₀' (by simp [Val.containsBorrowMut, h₁])))
        · exact Or.inr hΩ'
      · rcases ihs hs with hcon | hΩ'
        · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hcon
          exact hcon.elim Or.inl (fun h₁ => Or.inr (State.containsBorrowShrRes_of_lookup_val hlook₀' (by simp [Val.containsBorrowShrRes, h₁])))
        · exact Or.inr hΩ'
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; rw [hp] at hupd
      have hlook₀' := State.lookup_of_update hupd
      obtain ⟨ihm, ihs⟩ := ih huniq₀ hp hupd
      refine ⟨fun hm => ?_, fun hs => ?_⟩
      · rcases ihm hm with hcon | hΩ'
        · simp only [Val.containsBorrowMut, Bool.or_eq_true] at hcon
          exact hcon.elim (fun h₀ => Or.inr (State.containsBorrowMut_of_lookup_val hlook₀' (by simp [Val.containsBorrowMut, h₀]))) Or.inl
        · exact Or.inr hΩ'
      · rcases ihs hs with hcon | hΩ'
        · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hcon
          exact hcon.elim (fun h₀ => Or.inr (State.containsBorrowShrRes_of_lookup_val hlook₀' (by simp [Val.containsBorrowShrRes, h₀]))) Or.inl
        · exact Or.inr hΩ'
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hp; cases hlook; rw [hp] at hupd
      have ih' := ih huniq₀ hp hupd; exact ih'
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hp; cases hlook; rw [hp] at hupd
      have ih' := ih huniq₀ hp hupd; exact ih'
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; rw [hp] at hupd
      have hlook₀' := State.lookup_of_update hupd
      obtain ⟨ihm, ihs⟩ := ih huniq₀ hp hupd
      refine ⟨fun hm => ?_, ihs⟩
      rcases ihm hm with hcon | hΩ'
      · simp only [Val.containsBorrowMut, Bool.or_eq_true] at hcon
        exact hcon.elim (fun hEq => Or.inr (State.containsBorrowMut_of_lookup_val hlook₀' (by simp [Val.containsBorrowMut, hEq]))) Or.inl
      · exact Or.inr hΩ'
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; rw [hp] at hupd
      have ih' := ih huniq₀ hp hupd; exact ih'

theorem ExtBorrowInv.of_update_preserve {ℓ : Loan} {Ω Ω' : State} {h : Hole} {v w : Val}
    {S S' : Loan → Prop}
    (hinv : ExtBorrowInv ℓ Ω)
    (hS : ¬ S ℓ ∧ Ω.ClosedFor S)
    (hS'_not : ¬ S' ℓ)
    (huniq : h.UniqueAbsIn Ω)
    (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h w = some Ω')
    (hw_closed : w.closedUnder S')
    (hagree : ∀ ℓ', Ω.containsLoan ℓ' → (S' ℓ' ↔ S ℓ'))
    (himp : (∀ ℓ', v.containsLoan ℓ' = Bool.true → S ℓ') →
            (∀ ℓ', w.containsLoan ℓ' = Bool.true → S' ℓ'))
    (hw_nlm : w.containsLoanMut ℓ = Bool.false)
    (hw_nls : w.containsLoanShr ℓ = Bool.false)
    (hbor_bm : v.containsBorrowMut ℓ = Bool.true → Ω'.containsBorrowMut ℓ ∨ Ω'.containsBorrowShrRes ℓ)
    (hbor_bs : v.containsBorrowShrRes ℓ = Bool.true → Ω'.containsBorrowMut ℓ ∨ Ω'.containsBorrowShrRes ℓ) :
    ExtBorrowInv ℓ Ω' := by
  obtain ⟨hbm_upd, hbs_upd⟩ := State.update_borrows_of_uniqueAbsIn ℓ huniq hlook hupd
  refine ⟨?_,
    State.update_not_containsLoanMut hinv.2.1 hw_nlm hupd,
    State.update_not_containsLoanShr hinv.2.2.1 hw_nls hupd,
    ⟨S', hS'_not, hS.2.of_update hlook hupd hw_closed hagree himp⟩⟩
  rcases hinv.1 with hbm | hbs
  · exact (hbm_upd hbm).elim hbor_bm Or.inl
  · exact (hbs_upd hbs).elim hbor_bs Or.inr

theorem State.ClosedFor.set_unnamed {S : Loan → Prop} {Ω : State} {u : Unnamed} {w : Val}
    (hclosed : Ω.ClosedFor S) (hw : w.closedUnder S) :
    (Ω.set (.unnamed u) w).ClosedFor S := by
  refine ⟨?_, ?_, hclosed.2.2⟩
  · intro x v ℓ' hx hcon
    rw [State.set_ne _ _ (by simp)] at hx
    exact hclosed.1 x v ℓ' hx hcon
  · intro id' v hid'
    by_cases hEq : id' = .unnamed u
    · subst hEq
      simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
      subst hid'; exact hw
    · rw [State.set_ne _ _ hEq] at hid'
      exact hclosed.2.1 id' v hid'

theorem State.set_not_containsLoanMut {Ω : State} {id : Ident} {w : Val} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) (hw : w.containsLoanMut ℓ = Bool.false) :
    ¬ (Ω.set id w).containsLoanMut ℓ := by
  rintro (⟨id', u, hid', hcon⟩ | ⟨A, hA, hcon⟩)
  · by_cases hEq : id' = id
    · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
      subst hid'; rw [hw] at hcon; cases hcon
    · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', u, hid', hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.set_not_containsLoanShr {Ω : State} {id : Ident} {w : Val} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (hw : w.containsLoanShr ℓ = Bool.false) :
    ¬ (Ω.set id w).containsLoanShr ℓ := by
  rintro (⟨id', u, hid', hcon⟩ | ⟨A, hA, hcon⟩)
  · by_cases hEq : id' = id
    · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
      subst hid'; rw [hw] at hcon; cases hcon
    · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', u, hid', hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.set_borrows_of_none {Ω : State} {id : Ident} {w : Val} {ℓ : Loan}
    (hfresh : Ω id = none) :
    (Ω.containsBorrowMut ℓ → (Ω.set id w).containsBorrowMut ℓ) ∧
    (Ω.containsBorrowShrRes ℓ → (Ω.set id w).containsBorrowShrRes ℓ) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨id', u, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · have hne : id' ≠ id := by intro hEq; subst hEq; rw [hfresh] at hid'; cases hid'
      exact Or.inl ⟨id', u, by rwa [State.set_ne _ _ hne], hcon⟩
    · exact Or.inr ⟨A, hA, hcon⟩
  · rintro (⟨id', u, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · have hne : id' ≠ id := by intro hEq; subst hEq; rw [hfresh] at hid'; cases hid'
      exact Or.inl ⟨id', u, by rwa [State.set_ne _ _ hne], hcon⟩
    · exact Or.inr ⟨A, hA, hcon⟩

theorem State.ClosedFor.erase_unnamed {S : Loan → Prop} {Ω : State} {u : Unnamed}
    (hclosed : Ω.ClosedFor S) :
    (Ω.erase (.unnamed u)).ClosedFor S := by
  refine ⟨?_, ?_, hclosed.2.2⟩
  · intro x v ℓ' hx hcon
    have hne : (Ident.var x == Ident.unnamed u) = Bool.false := rfl
    simp only [State.erase_apply, hne, Bool.false_eq_true, ↓reduceIte] at hx
    exact hclosed.1 x v ℓ' hx hcon
  · intro id' v hid'
    by_cases hEq : id' = .unnamed u
    · subst hEq; simp [State.erase_apply] at hid'
    · simp only [State.erase_apply, beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at hid'
      exact hclosed.2.1 id' v hid'

theorem State.erase_not_containsLoanMut {Ω : State} {id : Ident} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) :
    ¬ (Ω.erase id).containsLoanMut ℓ := by
  rintro (⟨id', u, hid', hcon⟩ | ⟨A, hA, hcon⟩)
  · by_cases hEq : id' = id
    · subst hEq; simp [State.erase_apply] at hid'
    · simp only [State.erase_apply, beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at hid'
      exact hno (Or.inl ⟨id', u, hid', hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.erase_not_containsLoanShr {Ω : State} {id : Ident} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) :
    ¬ (Ω.erase id).containsLoanShr ℓ := by
  rintro (⟨id', u, hid', hcon⟩ | ⟨A, hA, hcon⟩)
  · by_cases hEq : id' = id
    · subst hEq; simp [State.erase_apply] at hid'
    · simp only [State.erase_apply, beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at hid'
      exact hno (Or.inl ⟨id', u, hid', hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.ClosedFor.pushAbs {S : Loan → Prop} {Ω : State} {A : RegionAbs}
    (hclosed : Ω.ClosedFor S) (hA : ∀ w ∈ A.vals, w.closedUnder S) :
    (Ω.pushAbs A).ClosedFor S := by
  refine ⟨hclosed.1, hclosed.2.1, ?_⟩
  intro B hB w hw
  simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
  rcases hB with hB | rfl
  · exact hclosed.2.2 B hB w hw
  · exact hA w hw

theorem State.ClosedFor.pushAbsList {S : Loan → Prop} {Ω : State} {As : List RegionAbs}
    (hclosed : Ω.ClosedFor S) (hAs : ∀ A ∈ As, ∀ w ∈ A.vals, w.closedUnder S) :
    (Ω.pushAbsList As).ClosedFor S := by
  refine ⟨hclosed.1, hclosed.2.1, ?_⟩
  intro B hB w hw
  simp only [State.pushAbsList, List.mem_append] at hB
  rcases hB with hB | hB
  · exact hclosed.2.2 B hB w hw
  · exact hAs B hB w hw

theorem State.pushAbsList_not_containsLoanMut {Ω : State} {As : List RegionAbs} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ)
    (hAs : ∀ A ∈ As, ∀ w ∈ A.vals, w.containsLoanMut ℓ = Bool.false) :
    ¬ (Ω.pushAbsList As).containsLoanMut ℓ := by
  rintro (⟨id', u, hid', hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hno (Or.inl ⟨id', u, hid', hcon⟩)
  · simp only [State.pushAbsList, List.mem_append] at hB
    rcases hB with hB | hB
    · exact hno (Or.inr ⟨B, hB, hcon⟩)
    · simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcon
      obtain ⟨w, hw, hw_con⟩ := hcon
      rw [hAs B hB w hw] at hw_con; cases hw_con

theorem State.pushAbsList_not_containsLoanShr {Ω : State} {As : List RegionAbs} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ)
    (hAs : ∀ A ∈ As, ∀ w ∈ A.vals, w.containsLoanShr ℓ = Bool.false) :
    ¬ (Ω.pushAbsList As).containsLoanShr ℓ := by
  rintro (⟨id', u, hid', hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hno (Or.inl ⟨id', u, hid', hcon⟩)
  · simp only [State.pushAbsList, List.mem_append] at hB
    rcases hB with hB | hB
    · exact hno (Or.inr ⟨B, hB, hcon⟩)
    · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hcon
      obtain ⟨w, hw, hw_con⟩ := hcon
      rw [hAs B hB w hw] at hw_con; cases hw_con

theorem State.pushAbsList_borrows {Ω : State} {As : List RegionAbs} {ℓ : Loan} :
    (Ω.containsBorrowMut ℓ → (Ω.pushAbsList As).containsBorrowMut ℓ) ∧
    (Ω.containsBorrowShrRes ℓ → (Ω.pushAbsList As).containsBorrowShrRes ℓ) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨id', u, hid', hcon⟩ | ⟨B, hB, hcon⟩)
    · exact Or.inl ⟨id', u, hid', hcon⟩
    · exact Or.inr ⟨B, List.mem_append_left _ hB, hcon⟩
  · rintro (⟨id', u, hid', hcon⟩ | ⟨B, hB, hcon⟩)
    · exact Or.inl ⟨id', u, hid', hcon⟩
    · exact Or.inr ⟨B, List.mem_append_left _ hB, hcon⟩

theorem State.ClosedFor.removeAbs {S : Loan → Prop} {Ω : State} {absId : AbsId}
    (hclosed : Ω.ClosedFor S) :
    (Ω.removeAbs absId).ClosedFor S := by
  refine ⟨hclosed.1, hclosed.2.1, ?_⟩
  intro B hB w hw
  simp only [State.removeAbs, List.mem_filter] at hB
  exact hclosed.2.2 B hB.1 w hw

theorem State.removeAbs_not_containsLoanMut {Ω : State} {absId : AbsId} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) :
    ¬ (Ω.removeAbs absId).containsLoanMut ℓ := by
  rintro (⟨id', u, hid', hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hno (Or.inl ⟨id', u, hid', hcon⟩)
  · simp only [State.removeAbs, List.mem_filter] at hB
    exact hno (Or.inr ⟨B, hB.1, hcon⟩)

theorem State.removeAbs_not_containsLoanShr {Ω : State} {absId : AbsId} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) :
    ¬ (Ω.removeAbs absId).containsLoanShr ℓ := by
  rintro (⟨id', u, hid', hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hno (Or.inl ⟨id', u, hid', hcon⟩)
  · simp only [State.removeAbs, List.mem_filter] at hB
    exact hno (Or.inr ⟨B, hB.1, hcon⟩)

theorem State.ClosedFor.updateAbsVals {S : Loan → Prop} {Ω : State} {absId : AbsId} {vals' : List Val}
    (hclosed : Ω.ClosedFor S) (hvals : ∀ w ∈ vals', w.closedUnder S) :
    (Ω.updateAbsVals absId vals').ClosedFor S := by
  refine ⟨hclosed.1, hclosed.2.1, ?_⟩
  intro B' hB' w hw
  simp only [State.updateAbsVals, List.mem_map] at hB'
  obtain ⟨B, hB, rfl⟩ := hB'
  by_cases hEq : B.absId == absId
  · simp only [hEq, ↓reduceIte] at hw
    exact hvals w hw
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hw
    exact hclosed.2.2 B hB w hw

theorem State.updateAbsVals_not_containsLoanMut {Ω : State} {absId : AbsId} {vals' : List Val} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) (hvals : ∀ w ∈ vals', w.containsLoanMut ℓ = Bool.false) :
    ¬ (Ω.updateAbsVals absId vals').containsLoanMut ℓ := by
  rintro (⟨id', u, hid', hcon⟩ | ⟨B', hB', hcon⟩)
  · exact hno (Or.inl ⟨id', u, hid', hcon⟩)
  · simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == absId
    · simp only [hEq, ↓reduceIte, RegionAbs.containsLoanMut, List.any_eq_true] at hcon
      obtain ⟨w, hw, hw_con⟩ := hcon
      rw [hvals w hw] at hw_con; cases hw_con
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
      exact hno (Or.inr ⟨B, hB, hcon⟩)

theorem State.updateAbsVals_not_containsLoanShr {Ω : State} {absId : AbsId} {vals' : List Val} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (hvals : ∀ w ∈ vals', w.containsLoanShr ℓ = Bool.false) :
    ¬ (Ω.updateAbsVals absId vals').containsLoanShr ℓ := by
  rintro (⟨id', u, hid', hcon⟩ | ⟨B', hB', hcon⟩)
  · exact hno (Or.inl ⟨id', u, hid', hcon⟩)
  · simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == absId
    · simp only [hEq, ↓reduceIte, RegionAbs.containsLoanShr, List.any_eq_true] at hcon
      obtain ⟨w, hw, hw_con⟩ := hcon
      rw [hvals w hw] at hw_con; cases hw_con
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
      exact hno (Or.inr ⟨B, hB, hcon⟩)

theorem ToAbs.ext_props {v : Val} {As : List RegionAbs} (hto : ToAbs v As) :
    (∀ A ∈ As, ∀ w ∈ A.vals, ∀ ℓ', w.containsLoanMut ℓ' = Bool.true → v.containsLoanMut ℓ' = Bool.true) ∧
    (∀ A ∈ As, ∀ w ∈ A.vals, ∀ ℓ', w.containsLoanShr ℓ' = Bool.true → v.containsLoanShr ℓ' = Bool.true) ∧
    (∀ S, v.closedUnder S → ∀ A ∈ As, ∀ w ∈ A.vals, w.closedUnder S) ∧
    (∀ ℓ', v.containsBorrowMut ℓ' = Bool.true → ∃ A ∈ As, A.containsBorrowMut ℓ' = Bool.true) ∧
    (∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → ∃ A ∈ As, A.containsBorrowShrRes ℓ' = Bool.true) := by
  induction hto with
  | @empty v hplain =>
    have hno := Val.containsLoan_eq_false_of_hasNoLoansOrBorrows hplain
    refine ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ _ h => nomatch h), ?_, ?_⟩
    · intro ℓ' h; rw [Val.containsBorrowMut_eq_false_of_containsLoan_false (hno ℓ')] at h; cases h
    · intro ℓ' h; rw [Val.containsBorrowShrRes_eq_false_of_containsLoan_false (hno ℓ')] at h; cases h
  | @plain absId regions v hplain =>
    have hnlb := Val.hasNoLoansOrBorrows_of_isPlainVal hplain
    have hno := Val.containsLoan_eq_false_of_hasNoLoansOrBorrows hnlb
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A hA w hw ℓ' hcon; simp at hA; subst hA; simp at hw; subst hw; exact hcon
    · intro A hA w hw ℓ' hcon; simp at hA; subst hA; simp at hw; subst hw; exact hcon
    · intro S hcl A hA w hw; simp at hA; subst hA; simp at hw; subst hw; exact hcl
    · intro ℓ' h; rw [Val.containsBorrowMut_eq_false_of_containsLoan_false (hno ℓ')] at h; cases h
    · intro ℓ' h; rw [Val.containsBorrowShrRes_eq_false_of_containsLoan_false (hno ℓ')] at h; cases h
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    obtain ⟨hl₁, hl₂, hl₃, hl₄, hl₅⟩ := ihl
    obtain ⟨hr₁, hr₂, hr₃, hr₄, hr₅⟩ := ihr
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A hA w hw ℓ' hcon
      rcases List.mem_append.mp hA with hA | hA
      · simp [Val.containsLoanMut, hl₁ A hA w hw ℓ' hcon]
      · simp [Val.containsLoanMut, hr₁ A hA w hw ℓ' hcon]
    · intro A hA w hw ℓ' hcon
      rcases List.mem_append.mp hA with hA | hA
      · simp [Val.containsLoanShr, hl₂ A hA w hw ℓ' hcon]
      · simp [Val.containsLoanShr, hr₂ A hA w hw ℓ' hcon]
    · intro S hcl A hA w hw
      rcases List.mem_append.mp hA with hA | hA
      · exact hl₃ S hcl.1 A hA w hw
      · exact hr₃ S hcl.2 A hA w hw
    · intro ℓ' hcon
      simp only [Val.containsBorrowMut, Bool.or_eq_true] at hcon
      rcases hcon with h₀ | h₁
      · obtain ⟨A, hA, hb⟩ := hl₄ ℓ' h₀; exact ⟨A, List.mem_append_left _ hA, hb⟩
      · obtain ⟨A, hA, hb⟩ := hr₄ ℓ' h₁; exact ⟨A, List.mem_append_right _ hA, hb⟩
    · intro ℓ' hcon
      simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hcon
      rcases hcon with h₀ | h₁
      · obtain ⟨A, hA, hb⟩ := hl₅ ℓ' h₀; exact ⟨A, List.mem_append_left _ hA, hb⟩
      · obtain ⟨A, hA, hb⟩ := hr₅ ℓ' h₁; exact ⟨A, List.mem_append_right _ hA, hb⟩
  | sharedBorrow absId regions ℓ₀ τ =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A hA w hw ℓ' hcon; simp at hA; subst hA; simp at hw; subst hw; exact hcon
    · intro A hA w hw ℓ' hcon; simp at hA; subst hA; simp at hw; subst hw; exact hcon
    · intro S _ A hA w hw; simp at hA; subst hA; simp at hw; subst hw; trivial
    · intro ℓ' hcon; simp [Val.containsBorrowMut] at hcon
    · intro ℓ' hcon
      exact ⟨{ absId := absId, regions := regions, vals := [.borrowShr ℓ₀ τ] },
        List.mem_singleton_self _, by simp [RegionAbs.containsBorrowShrRes, hcon]⟩
  | sharedLoan absId regions ℓ₀ v₀ =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A hA w hw ℓ' hcon; simp at hA; subst hA; simp at hw; subst hw; exact hcon
    · intro A hA w hw ℓ' hcon; simp at hA; subst hA; simp at hw; subst hw; exact hcon
    · intro S hcl A hA w hw; simp at hA; subst hA; simp at hw; subst hw; exact hcl
    · intro ℓ' hcon
      exact ⟨{ absId := absId, regions := regions, vals := [.loanShr ℓ₀ v₀] },
        List.mem_singleton_self _, by simp [RegionAbs.containsBorrowMut, List.any_cons, hcon]⟩
    · intro ℓ' hcon
      exact ⟨{ absId := absId, regions := regions, vals := [.loanShr ℓ₀ v₀] },
        List.mem_singleton_self _, by simp [RegionAbs.containsBorrowShrRes, List.any_cons, hcon]⟩
  | mutLoan absId regions ℓ₀ τ =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A hA w hw ℓ' hcon; simp at hA; subst hA; simp at hw; subst hw; exact hcon
    · intro A hA w hw ℓ' hcon; simp at hA; subst hA; simp at hw; subst hw; exact hcon
    · intro S _ A hA w hw; simp at hA; subst hA; simp at hw; subst hw; trivial
    · intro ℓ' hcon; simp [Val.containsBorrowMut] at hcon
    · intro ℓ' hcon; simp [Val.containsBorrowShrRes] at hcon
  | @mutBorrow ℓ₀ v₀ As absId regions τ _ _ _ _ _ ih =>
    obtain ⟨ih₁, ih₂, ih₃, ih₄, ih₅⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A hA w hw ℓ' hcon
      simp at hA; subst hA
      simp only [List.mem_cons, List.mem_flatMap] at hw
      rcases hw with rfl | ⟨B, hB, hwB⟩
      · simp [Val.containsLoanMut] at hcon
      · exact ih₁ B hB w hwB ℓ' hcon
    · intro A hA w hw ℓ' hcon
      simp at hA; subst hA
      simp only [List.mem_cons, List.mem_flatMap] at hw
      rcases hw with rfl | ⟨B, hB, hwB⟩
      · simp [Val.containsLoanShr] at hcon
      · exact ih₂ B hB w hwB ℓ' hcon
    · intro S hcl A hA w hw
      simp at hA; subst hA
      simp only [List.mem_cons, List.mem_flatMap] at hw
      rcases hw with rfl | ⟨B, hB, hwB⟩
      · exact ⟨fun _ _ h => by simp [Val.containsLoan] at h, trivial⟩
      · exact ih₃ S hcl.2 B hB w hwB
    · intro ℓ' hcon
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simp only [Val.containsBorrowMut, Bool.or_eq_true] at hcon
      rcases hcon with hEq | hinner_bm
      · simp [RegionAbs.containsBorrowMut, Val.containsBorrowMut, hEq]
      · obtain ⟨B, hB, hb⟩ := ih₄ ℓ' hinner_bm
        simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hb ⊢
        obtain ⟨u, hu, hu_con⟩ := hb
        exact ⟨u, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨B, hB, hu⟩), hu_con⟩
    · intro ℓ' hcon
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      obtain ⟨B, hB, hb⟩ := ih₅ ℓ' hcon
      simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hb ⊢
      obtain ⟨u, hu, hu_con⟩ := hb
      exact ⟨u, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨B, hB, hu⟩), hu_con⟩

theorem MergeAbs.ext_props {A₀ A₁ A : RegionAbs} {ℓ : Loan}
    (hmerge : MergeAbs A₀ A₁ A)
    (hnlm₀ : A₀.containsLoanMut ℓ = Bool.false)
    (hnls₀ : A₀.containsLoanShr ℓ = Bool.false) :
    (∀ w ∈ A.vals, w ∈ A₀.vals ∨ w ∈ A₁.vals) ∧
    (A₀.containsBorrowMut ℓ = Bool.true ∨ A₁.containsBorrowMut ℓ = Bool.true →
      A.containsBorrowMut ℓ = Bool.true) ∧
    (A₀.containsBorrowShrRes ℓ = Bool.true ∨ A₁.containsBorrowShrRes ℓ = Bool.true →
      A.containsBorrowShrRes ℓ = Bool.true) := by
  induction hmerge with
  | union A₀ A₁ absId =>
    refine ⟨fun w hw => List.mem_append.mp hw, ?_, ?_⟩
    · intro h; simp only [RegionAbs.containsBorrowMut, List.any_append, Bool.or_eq_true]; exact h
    · intro h; simp only [RegionAbs.containsBorrowShrRes, List.any_append, Bool.or_eq_true]; exact h
  | @mutCancel A₀ A₁ A ℓ_c τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have hne : (ℓ == ℓ_c) = Bool.false := by
      cases hEq : ℓ == ℓ_c
      · rfl
      · have hcon : A₀.containsLoanMut ℓ = Bool.true := by
          simp [RegionAbs.containsLoanMut, hvals₀, Val.containsLoanMut, hEq]
        rw [hnlm₀] at hcon; cases hcon
    have hnlm₀' : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanMut ℓ = Bool.false := by
      cases hc : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanMut ℓ
      · rfl
      · simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc
        obtain ⟨u, hu, hu_con⟩ := hc
        have hmem : u ∈ A₀.vals := by rw [hvals₀]; rcases List.mem_append.mp hu with h | h <;> simp [h]
        have hcon : A₀.containsLoanMut ℓ = Bool.true := List.any_eq_true.mpr ⟨u, hmem, hu_con⟩
        rw [hnlm₀] at hcon; cases hcon
    have hnls₀' : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanShr ℓ = Bool.false := by
      cases hc : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanShr ℓ
      · rfl
      · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
        obtain ⟨u, hu, hu_con⟩ := hc
        have hmem : u ∈ A₀.vals := by rw [hvals₀]; rcases List.mem_append.mp hu with h | h <;> simp [h]
        have hcon : A₀.containsLoanShr ℓ = Bool.true := List.any_eq_true.mpr ⟨u, hmem, hu_con⟩
        rw [hnls₀] at hcon; cases hcon
    obtain ⟨ih_mem, ih_bm, ih_bs⟩ := ih hnlm₀' hnls₀'
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rcases ih_mem w hw with h₀ | h₁
      · left; rw [hvals₀]; rcases List.mem_append.mp h₀ with h | h <;> simp [h]
      · right; rw [hvals₁]; rcases List.mem_append.mp h₁ with h | h <;> simp [h]
    · intro hbor
      apply ih_bm
      rcases hbor with h₀ | h₁
      · left
        simp only [RegionAbs.containsBorrowMut, hvals₀, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowMut, Bool.or_false] at h₀ ⊢
        exact h₀
      · right
        simp only [RegionAbs.containsBorrowMut, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowMut, hne, Bool.or_false] at h₁ ⊢
        exact h₁
    · intro hbor
      apply ih_bs
      rcases hbor with h₀ | h₁
      · left
        simp only [RegionAbs.containsBorrowShrRes, hvals₀, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowShrRes, Bool.or_false] at h₀ ⊢
        exact h₀
      · right
        simp only [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowShrRes, Bool.or_false] at h₁ ⊢
        exact h₁
  | @sharedCancel A₀ A₁ A ℓ_c _ v pre₁ suf₁ hloan hvals₁ _ ih =>
    have hne : (ℓ == ℓ_c) = Bool.false := by
      cases hEq : ℓ == ℓ_c
      · rfl
      · have hcon : A₀.containsLoanShr ℓ = Bool.true :=
          List.any_eq_true.mpr ⟨.loanShr ℓ_c v, hloan, by simp [Val.containsLoanShr, hEq]⟩
        rw [hnls₀] at hcon; cases hcon
    obtain ⟨ih_mem, ih_bm, ih_bs⟩ := ih hnlm₀ hnls₀
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rcases ih_mem w hw with h₀ | h₁
      · exact Or.inl h₀
      · right; rw [hvals₁]; rcases List.mem_append.mp h₁ with h | h <;> simp [h]
    · intro hbor
      apply ih_bm
      rcases hbor with h₀ | h₁
      · exact Or.inl h₀
      · right
        simp only [RegionAbs.containsBorrowMut, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowMut, Bool.or_false] at h₁ ⊢
        exact h₁
    · intro hbor
      apply ih_bs
      rcases hbor with h₀ | h₁
      · exact Or.inl h₀
      · right
        simp only [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowShrRes, hne, Bool.or_false] at h₁ ⊢
        exact h₁

theorem SharedReborrowVal.ext_props {Ω_a : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω_a v v_k v_f splits) :
    (∀ p ∈ splits, v.containsLoanShr p.1 = Bool.true) ∧
    (∀ ℓ', v_k.containsLoan ℓ' = Bool.true → v.containsLoan ℓ' = Bool.true ∨ ∃ ℓ_a, (ℓ_a, ℓ') ∈ splits) ∧
    (∀ ℓ', v_f.containsLoan ℓ' = Bool.true → v.containsLoan ℓ' = Bool.true ∨ ∃ ℓ_a, (ℓ_a, ℓ') ∈ splits) ∧
    (∀ ℓ', v_k.containsLoanMut ℓ' = Bool.true → v.containsLoanMut ℓ' = Bool.true) ∧
    (∀ ℓ', v_f.containsLoanMut ℓ' = Bool.true → v.containsLoanMut ℓ' = Bool.true) ∧
    (∀ ℓ', v_k.containsLoanShr ℓ' = Bool.true → v.containsLoanShr ℓ' = Bool.true ∨ ∃ ℓ_a, (ℓ_a, ℓ') ∈ splits) ∧
    (∀ ℓ', v_f.containsLoanShr ℓ' = Bool.true → v.containsLoanShr ℓ' = Bool.true ∨ ∃ ℓ_a, (ℓ_a, ℓ') ∈ splits) ∧
    (∀ ℓ', v.containsBorrowMut ℓ' = Bool.false) ∧
    (∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true →
      v_k.containsBorrowShrRes ℓ' = Bool.true ∧ v_f.containsBorrowShrRes ℓ' = Bool.true) ∧
    (∀ S, (∀ p ∈ splits, S p.1 ↔ S p.2) → v.closedUnder S → v_k.closedUnder S ∧ v_f.closedUnder S) := by
  induction hpart with
  | lit _ =>
    exact ⟨fun _ h => (by cases h), fun _ h => Or.inl h, fun _ h => Or.inl h, fun _ h => h, fun _ h => h,
      fun _ h => Or.inl h, fun _ h => Or.inl h, fun _ => rfl, fun _ h => ⟨h, h⟩, fun _ _ _ => ⟨trivial, trivial⟩⟩
  | borrowShr _ _ =>
    exact ⟨fun _ h => (by cases h), fun _ h => Or.inl h, fun _ h => Or.inl h, fun _ h => h, fun _ h => h,
      fun _ h => Or.inl h, fun _ h => Or.inl h, fun _ => rfl, fun _ h => ⟨h, h⟩, fun _ _ _ => ⟨trivial, trivial⟩⟩
  | @sym v σ τ hplain _ _ _ =>
    have hnlb := Val.hasNoLoansOrBorrows_of_isPlainVal hplain
    have hno := Val.containsLoan_eq_false_of_hasNoLoansOrBorrows hnlb
    refine ⟨fun _ h => (by cases h), fun _ h => Or.inl h, ?_, fun _ h => h, ?_, fun _ h => Or.inl h, ?_, ?_, ?_, fun _ _ h => ⟨h, trivial⟩⟩
    · intro _ h; simp [Val.containsLoan] at h
    · intro _ h; simp [Val.containsLoanMut] at h
    · intro _ h; simp [Val.containsLoanShr] at h
    · intro ℓ'; exact Val.containsBorrowMut_eq_false_of_containsLoan_false (hno ℓ')
    · intro ℓ' h; rw [Val.containsBorrowShrRes_eq_false_of_containsLoan_false (hno ℓ')] at h; cases h
  | left _ _ ih | right _ _ ih =>
    have ih' := ih; exact ih'
  | pair _ _ _ iha ihb =>
    obtain ⟨ha₀, ha₁, ha₂, ha₃, ha₄, ha₅, ha₆, ha₇, ha₈, ha₉⟩ := iha
    obtain ⟨hb₀, hb₁, hb₂, hb₃, hb₄, hb₅, hb₆, hb₇, hb₈, hb₉⟩ := ihb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; simp only [Val.containsLoanShr, Bool.or_eq_true]
      exact (List.mem_append.mp hp).imp (ha₀ p) (hb₀ p)
    · intro ℓ' h; simp only [Val.containsLoan, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact (ha₁ ℓ' h).imp Or.inl (fun ⟨ℓ_a, hm⟩ => ⟨ℓ_a, List.mem_append_left _ hm⟩)
      · exact (hb₁ ℓ' h).imp Or.inr (fun ⟨ℓ_a, hm⟩ => ⟨ℓ_a, List.mem_append_right _ hm⟩)
    · intro ℓ' h; simp only [Val.containsLoan, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact (ha₂ ℓ' h).imp Or.inl (fun ⟨ℓ_a, hm⟩ => ⟨ℓ_a, List.mem_append_left _ hm⟩)
      · exact (hb₂ ℓ' h).imp Or.inr (fun ⟨ℓ_a, hm⟩ => ⟨ℓ_a, List.mem_append_right _ hm⟩)
    · intro ℓ' h; simp only [Val.containsLoanMut, Bool.or_eq_true] at h ⊢; exact h.imp (ha₃ ℓ') (hb₃ ℓ')
    · intro ℓ' h; simp only [Val.containsLoanMut, Bool.or_eq_true] at h ⊢; exact h.imp (ha₄ ℓ') (hb₄ ℓ')
    · intro ℓ' h; simp only [Val.containsLoanShr, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact (ha₅ ℓ' h).imp Or.inl (fun ⟨ℓ_a, hm⟩ => ⟨ℓ_a, List.mem_append_left _ hm⟩)
      · exact (hb₅ ℓ' h).imp Or.inr (fun ⟨ℓ_a, hm⟩ => ⟨ℓ_a, List.mem_append_right _ hm⟩)
    · intro ℓ' h; simp only [Val.containsLoanShr, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact (ha₆ ℓ' h).imp Or.inl (fun ⟨ℓ_a, hm⟩ => ⟨ℓ_a, List.mem_append_left _ hm⟩)
      · exact (hb₆ ℓ' h).imp Or.inr (fun ⟨ℓ_a, hm⟩ => ⟨ℓ_a, List.mem_append_right _ hm⟩)
    · intro ℓ'; simp [Val.containsBorrowMut, ha₇ ℓ', hb₇ ℓ']
    · intro ℓ' h; simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨hk, hf⟩ := ha₈ ℓ' h; simp [Val.containsBorrowShrRes, hk, hf]
      · obtain ⟨hk, hf⟩ := hb₈ ℓ' h; simp [Val.containsBorrowShrRes, hk, hf]
    · intro S hS ⟨hca, hcb⟩
      have hsa := ha₉ S (fun p hp => hS p (List.mem_append_left _ hp)) hca
      have hsb := hb₉ S (fun p hp => hS p (List.mem_append_right _ hp)) hcb
      exact ⟨⟨hsa.1, hsb.1⟩, ⟨hsa.2, hsb.2⟩⟩
  | loanShr_keep _ ih =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := ih
    refine ⟨?_, ?_, ?_, h₃, h₄, ?_, ?_, h₇, h₈, ?_⟩
    · intro p hp; simp [Val.containsLoanShr, h₀ p hp]
    · intro ℓ' h; simp only [Val.containsLoan, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · exact (h₁ ℓ' h).imp Or.inr id
    · intro ℓ' h; simp only [Val.containsLoan, Bool.or_eq_true]
      exact (h₂ ℓ' h).imp Or.inr id
    · intro ℓ' h; simp only [Val.containsLoanShr, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · exact (h₅ ℓ' h).imp Or.inr id
    · intro ℓ' h; simp only [Val.containsLoanShr, Bool.or_eq_true]
      exact (h₆ ℓ' h).imp Or.inr id
    · intro S hS ⟨himp, hcu⟩
      have hsub := h₉ S hS hcu
      refine ⟨⟨fun hs ℓ₂ hk => ?_, hsub.1⟩, hsub.2⟩
      rcases h₁ ℓ₂ hk with hc | ⟨ℓ_a, hm⟩
      · exact himp hs ℓ₂ hc
      · exact (hS (ℓ_a, ℓ₂) hm).mp (himp hs ℓ_a (Val.containsLoan_of_containsLoanShr (h₀ (ℓ_a, ℓ₂) hm)))
  | loanShr_fresh _ ih =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := ih
    refine ⟨?_, ?_, ?_, h₃, h₄, ?_, ?_, h₇, h₈, ?_⟩
    · intro p hp; simp [Val.containsLoanShr, h₀ p hp]
    · intro ℓ' h; simp only [Val.containsLoan, Bool.or_eq_true]
      exact (h₁ ℓ' h).imp Or.inr id
    · intro ℓ' h; simp only [Val.containsLoan, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · exact (h₂ ℓ' h).imp Or.inr id
    · intro ℓ' h; simp only [Val.containsLoanShr, Bool.or_eq_true]
      exact (h₅ ℓ' h).imp Or.inr id
    · intro ℓ' h; simp only [Val.containsLoanShr, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · exact (h₆ ℓ' h).imp Or.inr id
    · intro S hS ⟨himp, hcu⟩
      have hsub := h₉ S hS hcu
      refine ⟨hsub.1, ⟨fun hs ℓ₂ hf => ?_, hsub.2⟩⟩
      rcases h₂ ℓ₂ hf with hc | ⟨ℓ_a, hm⟩
      · exact himp hs ℓ₂ hc
      · exact (hS (ℓ_a, ℓ₂) hm).mp (himp hs ℓ_a (Val.containsLoan_of_containsLoanShr (h₀ (ℓ_a, ℓ₂) hm)))
  | @loanShr_split_keep ℓ_a ℓ_r _ _ _ sp_tl _ ih =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := ih
    refine ⟨?_, ?_, ?_, h₃, h₄, ?_, ?_, h₇, h₈, ?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
      · simp [Val.containsLoanShr]
      · simp [Val.containsLoanShr, h₀ p hp]
    · intro ℓ' h; simp only [Val.containsLoan, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · exact (h₁ ℓ' h).imp Or.inr (fun ⟨ℓ_a', hm⟩ => ⟨ℓ_a', List.mem_cons_of_mem _ hm⟩)
    · intro ℓ' h; simp only [Val.containsLoan, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inr ⟨ℓ_a, eq_of_beq h ▸ List.mem_cons_self⟩
      · exact (h₂ ℓ' h).imp Or.inr (fun ⟨ℓ_a', hm⟩ => ⟨ℓ_a', List.mem_cons_of_mem _ hm⟩)
    · intro ℓ' h; simp only [Val.containsLoanShr, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · exact (h₅ ℓ' h).imp Or.inr (fun ⟨ℓ_a', hm⟩ => ⟨ℓ_a', List.mem_cons_of_mem _ hm⟩)
    · intro ℓ' h; simp only [Val.containsLoanShr, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inr ⟨ℓ_a, eq_of_beq h ▸ List.mem_cons_self⟩
      · exact (h₆ ℓ' h).imp Or.inr (fun ⟨ℓ_a', hm⟩ => ⟨ℓ_a', List.mem_cons_of_mem _ hm⟩)
    · intro S hS ⟨himp, hcu⟩
      have hS_tl : ∀ p ∈ sp_tl, S p.1 ↔ S p.2 := fun p hp => hS p (List.mem_cons_of_mem _ hp)
      have hsub := h₉ S hS_tl hcu
      refine ⟨⟨fun hs ℓ₂ hk => ?_, hsub.1⟩, ⟨fun hs_r ℓ₂ hf => ?_, hsub.2⟩⟩
      · rcases h₁ ℓ₂ hk with hc | ⟨ℓ_a', hm⟩
        · exact himp hs ℓ₂ hc
        · exact (hS_tl (ℓ_a', ℓ₂) hm).mp (himp hs ℓ_a' (Val.containsLoan_of_containsLoanShr (h₀ (ℓ_a', ℓ₂) hm)))
      · have hs : S ℓ_a := (hS (ℓ_a, ℓ_r) List.mem_cons_self).mpr hs_r
        rcases h₂ ℓ₂ hf with hc | ⟨ℓ_a', hm⟩
        · exact himp hs ℓ₂ hc
        · exact (hS_tl (ℓ_a', ℓ₂) hm).mp (himp hs ℓ_a' (Val.containsLoan_of_containsLoanShr (h₀ (ℓ_a', ℓ₂) hm)))
  | @loanShr_split_fresh ℓ_a ℓ_r _ _ _ sp_tl _ ih =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := ih
    refine ⟨?_, ?_, ?_, h₃, h₄, ?_, ?_, h₇, h₈, ?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
      · simp [Val.containsLoanShr]
      · simp [Val.containsLoanShr, h₀ p hp]
    · intro ℓ' h; simp only [Val.containsLoan, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inr ⟨ℓ_a, eq_of_beq h ▸ List.mem_cons_self⟩
      · exact (h₁ ℓ' h).imp Or.inr (fun ⟨ℓ_a', hm⟩ => ⟨ℓ_a', List.mem_cons_of_mem _ hm⟩)
    · intro ℓ' h; simp only [Val.containsLoan, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · exact (h₂ ℓ' h).imp Or.inr (fun ⟨ℓ_a', hm⟩ => ⟨ℓ_a', List.mem_cons_of_mem _ hm⟩)
    · intro ℓ' h; simp only [Val.containsLoanShr, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inr ⟨ℓ_a, eq_of_beq h ▸ List.mem_cons_self⟩
      · exact (h₅ ℓ' h).imp Or.inr (fun ⟨ℓ_a', hm⟩ => ⟨ℓ_a', List.mem_cons_of_mem _ hm⟩)
    · intro ℓ' h; simp only [Val.containsLoanShr, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · exact (h₆ ℓ' h).imp Or.inr (fun ⟨ℓ_a', hm⟩ => ⟨ℓ_a', List.mem_cons_of_mem _ hm⟩)
    · intro S hS ⟨himp, hcu⟩
      have hS_tl : ∀ p ∈ sp_tl, S p.1 ↔ S p.2 := fun p hp => hS p (List.mem_cons_of_mem _ hp)
      have hsub := h₉ S hS_tl hcu
      refine ⟨⟨fun hs_r ℓ₂ hk => ?_, hsub.1⟩, ⟨fun hs ℓ₂ hf => ?_, hsub.2⟩⟩
      · have hs : S ℓ_a := (hS (ℓ_a, ℓ_r) List.mem_cons_self).mpr hs_r
        rcases h₁ ℓ₂ hk with hc | ⟨ℓ_a', hm⟩
        · exact himp hs ℓ₂ hc
        · exact (hS_tl (ℓ_a', ℓ₂) hm).mp (himp hs ℓ_a' (Val.containsLoan_of_containsLoanShr (h₀ (ℓ_a', ℓ₂) hm)))
      · rcases h₂ ℓ₂ hf with hc | ⟨ℓ_a', hm⟩
        · exact himp hs ℓ₂ hc
        · exact (hS_tl (ℓ_a', ℓ₂) hm).mp (himp hs ℓ_a' (Val.containsLoan_of_containsLoanShr (h₀ (ℓ_a', ℓ₂) hm)))

theorem RewriteBorrowShr.ext_preserve {ℓ ℓ₀ ℓ₁ : Loan} {S : Loan → Prop} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω_a Ω_b)
    (hinv : ExtBorrowInv ℓ Ω_a)
    (hS : ¬ S ℓ ∧ Ω_a.ClosedFor S)
    (hne₀ : ℓ ≠ ℓ₀) (_hne₁ : ℓ ≠ ℓ₁)
    (hS₀₁ : S ℓ₀ → S ℓ₁) :
    ExtBorrowInv ℓ Ω_b ∧ Ω_b.ClosedFor S := by
  induction hrew with
  | refl => exact ⟨hinv, hS.2⟩
  | @step Ω₁ Ω₂ h τ _ hlook hupd huniq ih =>
    obtain ⟨hinv₁, hcl₁⟩ := ih
    have hsub : (∀ ℓ', (Val.borrowShr ℓ₀ τ).containsLoan ℓ' = Bool.true → S ℓ') →
        ∀ ℓ', (Val.borrowShr ℓ₁ τ).containsLoan ℓ' = Bool.true → S ℓ' := by
      intro h₀ ℓ' h₁
      have hEq : ℓ' = ℓ₁ := eq_of_beq h₁
      subst hEq
      exact hS₀₁ (h₀ ℓ₀ (beq_self_eq_true ℓ₀))
    have hcl₂ : Ω₂.ClosedFor S :=
      State.ClosedFor.of_update (w := .borrowShr ℓ₁ τ) hcl₁ hlook hupd trivial (fun _ _ => Iff.rfl) hsub
    refine ⟨ExtBorrowInv.of_update_preserve hinv₁ ⟨hS.1, hcl₁⟩ hS.1 huniq hlook hupd trivial
      (fun _ _ => Iff.rfl) hsub rfl rfl
      (fun h => by simp [Val.containsBorrowMut] at h)
      (fun h => by simp [Val.containsBorrowShrRes, beq_false_of_ne hne₀] at h), hcl₂⟩

theorem RewriteBorrowShrRes.ext_preserve {ℓ ℓ₀ ℓ₁ : Loan} {S : Loan → Prop} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω_a Ω_b)
    (hinv : ExtBorrowInv ℓ Ω_a)
    (hS : ¬ S ℓ ∧ Ω_a.ClosedFor S)
    (hne₀ : ℓ ≠ ℓ₀) (_hne₁ : ℓ ≠ ℓ₁)
    (hS₀₁ : S ℓ₀ → S ℓ₁) :
    ExtBorrowInv ℓ Ω_b ∧ Ω_b.ClosedFor S := by
  induction hrew with
  | refl => exact ⟨hinv, hS.2⟩
  | @stepShr Ω₁ Ω₂ h τ _ hlook hupd huniq ih =>
    obtain ⟨hinv₁, hcl₁⟩ := ih
    have hsub : (∀ ℓ', (Val.borrowShr ℓ₀ τ).containsLoan ℓ' = Bool.true → S ℓ') →
        ∀ ℓ', (Val.borrowShr ℓ₁ τ).containsLoan ℓ' = Bool.true → S ℓ' := by
      intro h₀ ℓ' h₁
      have hEq : ℓ' = ℓ₁ := eq_of_beq h₁
      subst hEq
      exact hS₀₁ (h₀ ℓ₀ (beq_self_eq_true ℓ₀))
    have hcl₂ : Ω₂.ClosedFor S :=
      State.ClosedFor.of_update (w := .borrowShr ℓ₁ τ) hcl₁ hlook hupd trivial (fun _ _ => Iff.rfl) hsub
    refine ⟨ExtBorrowInv.of_update_preserve hinv₁ ⟨hS.1, hcl₁⟩ hS.1 huniq hlook hupd trivial
      (fun _ _ => Iff.rfl) hsub rfl rfl
      (fun h => by simp [Val.containsBorrowMut] at h)
      (fun h => by simp [Val.containsBorrowShrRes, beq_false_of_ne hne₀] at h), hcl₂⟩
  | @stepRes Ω₁ Ω₂ h τ _ hlook hupd huniq ih =>
    obtain ⟨hinv₁, hcl₁⟩ := ih
    have hsub : (∀ ℓ', (Val.borrowRes ℓ₀ τ).containsLoan ℓ' = Bool.true → S ℓ') →
        ∀ ℓ', (Val.borrowRes ℓ₁ τ).containsLoan ℓ' = Bool.true → S ℓ' := by
      intro h₀ ℓ' h₁
      have hEq : ℓ' = ℓ₁ := eq_of_beq h₁
      subst hEq
      exact hS₀₁ (h₀ ℓ₀ (beq_self_eq_true ℓ₀))
    have hcl₂ : Ω₂.ClosedFor S :=
      State.ClosedFor.of_update (w := .borrowRes ℓ₁ τ) hcl₁ hlook hupd trivial (fun _ _ => Iff.rfl) hsub
    refine ⟨ExtBorrowInv.of_update_preserve hinv₁ ⟨hS.1, hcl₁⟩ hS.1 huniq hlook hupd trivial
      (fun _ _ => Iff.rfl) hsub rfl rfl
      (fun h => by simp [Val.containsBorrowMut] at h)
      (fun h => by simp [Val.containsBorrowShrRes, beq_false_of_ne hne₀] at h), hcl₂⟩

theorem RewriteBorrowShrList.ext_preserve {ℓ : Loan} {splits : List (Loan × Loan)} {S : Loan → Prop}
    {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShrList splits Ω_a Ω_b)
    (hinv : ExtBorrowInv ℓ Ω_a)
    (hS : ¬ S ℓ ∧ Ω_a.ClosedFor S)
    (hne₁ : ∀ p ∈ splits, ℓ ≠ p.1)
    (hne₂ : ∀ p ∈ splits, ℓ ≠ p.2)
    (hS_splits : ∀ p ∈ splits, S p.1 → S p.2) :
    ExtBorrowInv ℓ Ω_b ∧ Ω_b.ClosedFor S := by
  induction hrew with
  | nil => exact ⟨hinv, hS.2⟩
  | cons hhead _ ih =>
    obtain ⟨hinv_mid, hcl_mid⟩ := hhead.ext_preserve hinv hS
      (hne₁ _ List.mem_cons_self) (hne₂ _ List.mem_cons_self) (hS_splits _ List.mem_cons_self)
    exact ih hinv_mid ⟨hS.1, hcl_mid⟩
      (fun q hq => hne₁ q (List.mem_cons_of_mem _ hq))
      (fun q hq => hne₂ q (List.mem_cons_of_mem _ hq))
      (fun q hq => hS_splits q (List.mem_cons_of_mem _ hq))

theorem mem_splits_fst_eq_of_nodup_snd {splits : List (Loan × Loan)}
    (hnodup : (splits.map Prod.snd).Nodup)
    {ℓ_a ℓ_a' ℓ_r : Loan}
    (h₁ : (ℓ_a, ℓ_r) ∈ splits) (h₂ : (ℓ_a', ℓ_r) ∈ splits) :
    ℓ_a' = ℓ_a := by
  induction splits with
  | nil => nomatch h₁
  | cons p tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.mp h₁ with rfl | h₁_tl
    · rcases List.mem_cons.mp h₂ with hEq | h₂_tl
      · exact (Prod.mk.inj hEq).1
      · exact False.elim (hnodup.1 ⟨(ℓ_a', ℓ_r), h₂_tl, rfl⟩)
    · rcases List.mem_cons.mp h₂ with rfl | h₂_tl
      · exact False.elim (hnodup.1 ⟨(ℓ_a, ℓ_r), h₁_tl, rfl⟩)
      · exact ih hnodup.2 h₁_tl h₂_tl

theorem Val.substLoan_containsLoan_inv {ℓ_new ℓ_old ℓ' : Loan} {v : Val}
    (hc : (v.substLoan ℓ_new ℓ_old).containsLoan ℓ' = Bool.true) :
    ∃ ℓ'', v.containsLoan ℓ'' = Bool.true ∧ ℓ' = (if ℓ'' == ℓ_old then ℓ_new else ℓ'') := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => simp [Val.substLoan, Val.containsLoan] at hc
  | left _ _ ih | right _ _ ih => exact ih hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substLoan, Val.containsLoan, Bool.or_eq_true] at hc
    rcases hc with h₀ | h₁
    · obtain ⟨ℓ'', h, hEq⟩ := ih₀ h₀; exact ⟨ℓ'', by simp [Val.containsLoan, h], hEq⟩
    · obtain ⟨ℓ'', h, hEq⟩ := ih₁ h₁; exact ⟨ℓ'', by simp [Val.containsLoan, h], hEq⟩
  | loanMut ℓ₀ _ | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    exact ⟨ℓ₀, beq_self_eq_true ℓ₀, eq_of_beq hc⟩
  | borrowMut ℓ₀ v₀ ih | loanShr ℓ₀ v₀ ih =>
    simp only [Val.substLoan, Val.containsLoan, Bool.or_eq_true] at hc
    rcases hc with hEq | hv
    · exact ⟨ℓ₀, by simp [Val.containsLoan], eq_of_beq hEq⟩
    · obtain ⟨ℓ'', h, hEq⟩ := ih hv; exact ⟨ℓ'', by simp [Val.containsLoan, h], hEq⟩

theorem Val.substLoan_ext_props {ℓ ℓ_new ℓ_old : Loan} {S : Loan → Prop} {v : Val}
    (hne_old : ℓ ≠ ℓ_old) (hne_new : ℓ ≠ ℓ_new)
    (hnofresh : v.containsLoan ℓ_new = Bool.false) (hcl : v.closedUnder S) :
    (v.substLoan ℓ_new ℓ_old).containsBorrowMut ℓ = v.containsBorrowMut ℓ ∧
    (v.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ ∧
    (v.substLoan ℓ_new ℓ_old).containsLoanMut ℓ = v.containsLoanMut ℓ ∧
    (v.substLoan ℓ_new ℓ_old).containsLoanShr ℓ = v.containsLoanShr ℓ ∧
    (v.substLoan ℓ_new ℓ_old).closedUnder (fun ℓ' => (S ℓ' ∧ ℓ' ≠ ℓ_new) ∨ (S ℓ_old ∧ ℓ' = ℓ_new)) := by
  have hbeq_eq : ∀ ℓ₀ : Loan, (ℓ == (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀)) = (ℓ == ℓ₀) := by
    intro ℓ₀
    by_cases h₀ : ℓ₀ == ℓ_old
    · have hEq₀ : ℓ₀ = ℓ_old := eq_of_beq h₀
      subst hEq₀; simp [beq_false_of_ne hne_new, beq_false_of_ne hne_old]
    · simp [h₀]
  have hS_iff : ∀ ℓ'' : Loan, ℓ'' ≠ ℓ_new →
      (((S (if ℓ'' == ℓ_old then ℓ_new else ℓ'') ∧ (if ℓ'' == ℓ_old then ℓ_new else ℓ'') ≠ ℓ_new) ∨
        (S ℓ_old ∧ (if ℓ'' == ℓ_old then ℓ_new else ℓ'') = ℓ_new)) ↔ S ℓ'') := by
    intro ℓ'' hne''
    by_cases h₀ : ℓ'' == ℓ_old
    · have hEq₀ : ℓ'' = ℓ_old := eq_of_beq h₀
      subst hEq₀; simp
    · simp [h₀, hne'']
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ =>
    exact ⟨rfl, rfl, rfl, rfl, trivial⟩
  | loanMut ℓ₀ _ =>
    exact ⟨rfl, rfl, hbeq_eq ℓ₀, rfl, trivial⟩
  | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    exact ⟨rfl, hbeq_eq ℓ₀, rfl, rfl, trivial⟩
  | left _ _ ih | right _ _ ih =>
    exact ih hnofresh hcl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hnofresh
    obtain ⟨r₀_bm, r₀_bs, r₀_lm, r₀_ls, r₀_cl⟩ := ih₀ hnofresh.1 hcl.1
    obtain ⟨r₁_bm, r₁_bs, r₁_lm, r₁_ls, r₁_cl⟩ := ih₁ hnofresh.2 hcl.2
    exact ⟨by simp [Val.substLoan, Val.containsBorrowMut, r₀_bm, r₁_bm],
      by simp [Val.substLoan, Val.containsBorrowShrRes, r₀_bs, r₁_bs],
      by simp [Val.substLoan, Val.containsLoanMut, r₀_lm, r₁_lm],
      by simp [Val.substLoan, Val.containsLoanShr, r₀_ls, r₁_ls],
      ⟨r₀_cl, r₁_cl⟩⟩
  | borrowMut ℓ₀ v₀ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hnofresh
    have hne₀ : ℓ₀ ≠ ℓ_new := fun hEq => by subst hEq; simp at hnofresh
    obtain ⟨r_bm, r_bs, r_lm, r_ls, r_cl⟩ := ih hnofresh.2 hcl.2
    refine ⟨by simp only [Val.substLoan, Val.containsBorrowMut, hbeq_eq ℓ₀, r_bm], r_bs, r_lm, r_ls, ?_, r_cl⟩
    intro hs' ℓ' hc'
    obtain ⟨ℓ'', hc'', rfl⟩ := Val.substLoan_containsLoan_inv hc'
    have hne'' : ℓ'' ≠ ℓ_new := fun hEq => by subst hEq; rw [hnofresh.2] at hc''; cases hc''
    exact (hS_iff ℓ'' hne'').mpr (hcl.1 ((hS_iff ℓ₀ hne₀).mp hs') ℓ'' hc'')
  | loanShr ℓ₀ v₀ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hnofresh
    have hne₀ : ℓ₀ ≠ ℓ_new := fun hEq => by subst hEq; simp at hnofresh
    obtain ⟨r_bm, r_bs, r_lm, r_ls, r_cl⟩ := ih hnofresh.2 hcl.2
    refine ⟨r_bm, r_bs, r_lm, by simp only [Val.substLoan, Val.containsLoanShr, hbeq_eq ℓ₀, r_ls], ?_, r_cl⟩
    intro hs' ℓ' hc'
    obtain ⟨ℓ'', hc'', rfl⟩ := Val.substLoan_containsLoan_inv hc'
    have hne'' : ℓ'' ≠ ℓ_new := fun hEq => by subst hEq; rw [hnofresh.2] at hc''; cases hc''
    exact (hS_iff ℓ'' hne'').mpr (hcl.1 ((hS_iff ℓ₀ hne₀).mp hs') ℓ'' hc'')

theorem ExtBorrowInv.of_stateRelHLLC {ℓ : Loan} {Ω₁ Ω₂ : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω₁ Ω₂ k e) (hinv : ExtBorrowInv ℓ Ω₁) :
    ExtBorrowInv ℓ Ω₂ := by
  induction hrel with
  | refl _ _ => exact hinv
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hinv)
  | @toSymbolic Ω_a Ω_b h v σ τ _ _ hlook hplain _ hupd _ _ _ huniq =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hno := Val.containsLoan_eq_false_of_hasNoLoansOrBorrows (Val.hasNoLoansOrBorrows_of_isPlainVal hplain)
    exact ExtBorrowInv.of_update_preserve hinv ⟨hS_not, hS_cl⟩ hS_not huniq hlook hupd trivial
      (fun _ _ => Iff.rfl) (fun _ _ hc => by simp [Val.containsLoan] at hc) rfl rfl
      (fun hc => by rw [Val.containsBorrowMut_eq_false_of_containsLoan_false (hno ℓ)] at hc; cases hc)
      (fun hc => by rw [Val.containsBorrowShrRes_eq_false_of_containsLoan_false (hno ℓ)] at hc; cases hc)
  | @moveValue Ω_a Ω_mid h v u τ _ _ hlook _ _ hnotInAbs hupd hfresh _ _ _ _ =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have huniq : h.UniqueAbsIn Ω_a := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
    have hv_cl : v.closedUnder S := hS_cl.lookup_closedUnder hlook
    have hv_nlm : v.containsLoanMut ℓ = Bool.false := by
      cases hc : v.containsLoanMut ℓ
      · rfl
      · exact False.elim (hinv.2.1 (State.containsLoanMut_of_lookup_val hlook hc))
    have hv_nls : v.containsLoanShr ℓ = Bool.false := by
      cases hc : v.containsLoanShr ℓ
      · rfl
      · exact False.elim (hinv.2.2.1 (State.containsLoanShr_of_lookup_val hlook hc))
    have hcl_mid : Ω_mid.ClosedFor S :=
      hS_cl.of_update hlook hupd trivial (fun _ _ => Iff.rfl) (fun _ _ hc => by simp [Val.containsLoan] at hc)
    obtain ⟨hbm_upd, hbs_upd⟩ := State.update_borrows_of_uniqueAbsIn ℓ huniq hlook hupd
    obtain ⟨hbm_set, hbs_set⟩ := State.set_borrows_of_none (w := v) (ℓ := ℓ) hfresh
    refine ⟨?_,
      State.set_not_containsLoanMut (State.update_not_containsLoanMut hinv.2.1 rfl hupd) hv_nlm,
      State.set_not_containsLoanShr (State.update_not_containsLoanShr hinv.2.2.1 rfl hupd) hv_nls,
      ⟨S, hS_not, hcl_mid.set_unnamed hv_cl⟩⟩
    rcases hinv.1 with hbm | hbs
    · rcases hbm_upd hbm with hv_bm | hmid_bm
      · exact Or.inl (Or.inl ⟨.unnamed u, v, by simp, hv_bm⟩)
      · exact Or.inl (hbm_set hmid_bm)
    · rcases hbs_upd hbs with hv_bs | hmid_bs
      · exact Or.inr (Or.inl ⟨.unnamed u, v, by simp, hv_bs⟩)
      · exact Or.inr (hbs_set hmid_bs)
  | @toAbs Ω_a u v As _ _ hlook htoAbs _ _ =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    obtain ⟨hto_lm, hto_ls, hto_cl, hto_bm, hto_bs⟩ := htoAbs.toToAbs.ext_props
    have hv_cl : v.closedUnder S := hS_cl.2.1 (.unnamed u) v hlook
    refine ⟨?_,
      State.pushAbsList_not_containsLoanMut (State.erase_not_containsLoanMut hinv.2.1)
        (fun A hA w hw => by
          cases hc : w.containsLoanMut ℓ
          · rfl
          · exact False.elim (hinv.2.1 (Or.inl ⟨.unnamed u, v, hlook, hto_lm A hA w hw ℓ hc⟩))),
      State.pushAbsList_not_containsLoanShr (State.erase_not_containsLoanShr hinv.2.2.1)
        (fun A hA w hw => by
          cases hc : w.containsLoanShr ℓ
          · rfl
          · exact False.elim (hinv.2.2.1 (Or.inl ⟨.unnamed u, v, hlook, hto_ls A hA w hw ℓ hc⟩))),
      ⟨S, hS_not, hS_cl.erase_unnamed.pushAbsList (hto_cl S hv_cl)⟩⟩
    rcases hinv.1 with (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩) | (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩)
    · by_cases hEq : id' = .unnamed u
      · subst hEq; rw [hlook] at hid'; injection hid' with hEq_w; subst hEq_w
        obtain ⟨A, hA, hb⟩ := hto_bm ℓ hcon
        exact Or.inl (Or.inr ⟨A, List.mem_append_right _ hA, hb⟩)
      · exact Or.inl (Or.inl ⟨id', w, by simp [State.erase_apply, beq_false_of_ne hEq, hid'], hcon⟩)
    · exact Or.inl (Or.inr ⟨B, List.mem_append_left _ hB, hcon⟩)
    · by_cases hEq : id' = .unnamed u
      · subst hEq; rw [hlook] at hid'; injection hid' with hEq_w; subst hEq_w
        obtain ⟨A, hA, hb⟩ := hto_bs ℓ hcon
        exact Or.inr (Or.inr ⟨A, List.mem_append_right _ hA, hb⟩)
      · exact Or.inr (Or.inl ⟨id', w, by simp [State.erase_apply, beq_false_of_ne hEq, hid'], hcon⟩)
    · exact Or.inr (Or.inr ⟨B, List.mem_append_left _ hB, hcon⟩)
  | @mergeAbs Ω_a A₀ A₁ A _ _ hA₀ hA₁ _ hmerge huniq₀ huniq₁ _ _ _ =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hmem₀ : A₀ ∈ Ω_a.abs := List.mem_of_find?_eq_some hA₀
    have hmem₁ : A₁ ∈ Ω_a.abs := List.mem_of_find?_eq_some hA₁
    have hnlm₀ : A₀.containsLoanMut ℓ = Bool.false := by
      cases hc : A₀.containsLoanMut ℓ
      · rfl
      · exact False.elim (hinv.2.1 (Or.inr ⟨A₀, hmem₀, hc⟩))
    have hnls₀ : A₀.containsLoanShr ℓ = Bool.false := by
      cases hc : A₀.containsLoanShr ℓ
      · rfl
      · exact False.elim (hinv.2.2.1 (Or.inr ⟨A₀, hmem₀, hc⟩))
    obtain ⟨hm_mem, hm_bm, hm_bs⟩ := hmerge.toMergeAbs.ext_props hnlm₀ hnls₀
    have hmemA_out : A ∈ (((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).abs := by
      simp [State.pushAbs]
    refine ⟨?_, ?_, ?_, ⟨S, hS_not, hS_cl.removeAbs.removeAbs.pushAbs (fun w hw => ?_)⟩⟩
    · rcases hinv.1 with (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩) | (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩)
      · exact Or.inl (Or.inl ⟨id', w, hid', hcon⟩)
      · by_cases hEq₀ : B.absId = A₀.absId
        · have hBA₀ := eq_of_mem_abs_of_uniqueAbsAt hA₀ huniq₀ hB hEq₀
          subst B; exact Or.inl (Or.inr ⟨A, hmemA_out, hm_bm (Or.inl hcon)⟩)
        · by_cases hEq₁ : B.absId = A₁.absId
          · have hBA₁ := eq_of_mem_abs_of_uniqueAbsAt hA₁ huniq₁ hB hEq₁
            subst B; exact Or.inl (Or.inr ⟨A, hmemA_out, hm_bm (Or.inr hcon)⟩)
          · exact Or.inl (Or.inr ⟨B, by simp [State.pushAbs, State.removeAbs, hB, hEq₀, hEq₁], hcon⟩)
      · exact Or.inr (Or.inl ⟨id', w, hid', hcon⟩)
      · by_cases hEq₀ : B.absId = A₀.absId
        · have hBA₀ := eq_of_mem_abs_of_uniqueAbsAt hA₀ huniq₀ hB hEq₀
          subst B; exact Or.inr (Or.inr ⟨A, hmemA_out, hm_bs (Or.inl hcon)⟩)
        · by_cases hEq₁ : B.absId = A₁.absId
          · have hBA₁ := eq_of_mem_abs_of_uniqueAbsAt hA₁ huniq₁ hB hEq₁
            subst B; exact Or.inr (Or.inr ⟨A, hmemA_out, hm_bs (Or.inr hcon)⟩)
          · exact Or.inr (Or.inr ⟨B, by simp [State.pushAbs, State.removeAbs, hB, hEq₀, hEq₁], hcon⟩)
    · rintro (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩)
      · exact hinv.2.1 (Or.inl ⟨id', w, hid', hcon⟩)
      · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact (State.removeAbs_not_containsLoanMut (State.removeAbs_not_containsLoanMut hinv.2.1)) (Or.inr ⟨B, hB, hcon⟩)
        · simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcon
          obtain ⟨w, hw, hw_con⟩ := hcon
          rcases hm_mem w hw with hw₀ | hw₁
          · exact hinv.2.1 (Or.inr ⟨A₀, hmem₀, List.any_eq_true.mpr ⟨w, hw₀, hw_con⟩⟩)
          · exact hinv.2.1 (Or.inr ⟨A₁, hmem₁, List.any_eq_true.mpr ⟨w, hw₁, hw_con⟩⟩)
    · rintro (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩)
      · exact hinv.2.2.1 (Or.inl ⟨id', w, hid', hcon⟩)
      · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact (State.removeAbs_not_containsLoanShr (State.removeAbs_not_containsLoanShr hinv.2.2.1)) (Or.inr ⟨B, hB, hcon⟩)
        · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hcon
          obtain ⟨w, hw, hw_con⟩ := hcon
          rcases hm_mem w hw with hw₀ | hw₁
          · exact hinv.2.2.1 (Or.inr ⟨A₀, hmem₀, List.any_eq_true.mpr ⟨w, hw₀, hw_con⟩⟩)
          · exact hinv.2.2.1 (Or.inr ⟨A₁, hmem₁, List.any_eq_true.mpr ⟨w, hw₁, hw_con⟩⟩)
    · rcases hm_mem w hw with hw₀ | hw₁
      · exact hS_cl.2.2 A₀ hmem₀ w hw₀
      · exact hS_cl.2.2 A₁ hmem₁ w hw₁
  | @clearAbs Ω_a A _ hA hempty huniq =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    refine ⟨?_, State.removeAbs_not_containsLoanMut hinv.2.1,
      State.removeAbs_not_containsLoanShr hinv.2.2.1, ⟨S, hS_not, hS_cl.removeAbs⟩⟩
    rcases hinv.1 with (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩) | (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩)
    · exact Or.inl (Or.inl ⟨id', w, hid', hcon⟩)
    · have hne : B.absId ≠ A.absId := by
        intro hEq; have hBA := eq_of_mem_abs_of_uniqueAbsAt hA huniq hB hEq
        subst B; simp [RegionAbs.containsBorrowMut, hempty] at hcon
      exact Or.inl (Or.inr ⟨B, by simp [State.removeAbs, hB, hne], hcon⟩)
    · exact Or.inr (Or.inl ⟨id', w, hid', hcon⟩)
    · have hne : B.absId ≠ A.absId := by
        intro hEq; have hBA := eq_of_mem_abs_of_uniqueAbsAt hA huniq hB hEq
        subst B; simp [RegionAbs.containsBorrowShrRes, hempty] at hcon
      exact Or.inr (Or.inr ⟨B, by simp [State.removeAbs, hB, hne], hcon⟩)
  | @freshMutLoan Ω_a Ω_mid h v ℓ_new τ u _ _ hlook hfreshLoan hupd hfreshAnon _ _ _ hnotInAbs _ =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hne : ℓ ≠ ℓ_new := fun hEq => hfreshLoan (hEq ▸ hinv.containsLoan)
    let S₀ : Loan → Prop := fun ℓ' => S ℓ' ∧ Ω_a.containsLoan ℓ'
    have hcl₀ : Ω_a.ClosedFor S₀ := hS_cl.congr (fun _ hc => ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩)
    let Pv : Prop := ∀ ℓ', v.containsLoan ℓ' = Bool.true → S₀ ℓ'
    let S' : Loan → Prop := fun ℓ' => S₀ ℓ' ∨ (Pv ∧ ℓ' = ℓ_new)
    have hS'_not : ¬ S' ℓ := by rintro (⟨hs, _⟩ | ⟨_, rfl⟩); exact hS_not hs; exact hne rfl
    have hagree : ∀ ℓ', Ω_a.containsLoan ℓ' → (S' ℓ' ↔ S₀ ℓ') := by
      intro ℓ' hc; constructor
      · rintro (hs | ⟨_, rfl⟩); exact hs; exact False.elim (hfreshLoan hc)
      · exact Or.inl
    have huniq : h.UniqueAbsIn Ω_a := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
    have hcl_mid : Ω_mid.ClosedFor S' :=
      hcl₀.of_update hlook hupd trivial hagree
        (fun hv ℓ' hc => by simp only [Val.containsLoan, beq_iff_eq] at hc; exact Or.inr ⟨hv, hc⟩)
    have hbm_cl : (Val.borrowMut ℓ_new v).closedUnder S' := by
      refine ⟨fun hs_new ℓ₂ h₂ => ?_, Val.closedUnder_congr
        (fun ℓ' hv_c => hagree ℓ' (State.containsLoan_of_lookup_val hlook hv_c))
        (hcl₀.lookup_closedUnder hlook)⟩
      rcases hs_new with ⟨_, hc⟩ | ⟨hv, _⟩
      · exact False.elim (hfreshLoan hc)
      · exact Or.inl (hv ℓ₂ h₂)
    have hv_nlm : (Val.borrowMut ℓ_new v).containsLoanMut ℓ = Bool.false := by
      cases hc : v.containsLoanMut ℓ
      · simp [Val.containsLoanMut, hc]
      · exact False.elim (hinv.2.1 (State.containsLoanMut_of_lookup_val hlook hc))
    have hv_nls : (Val.borrowMut ℓ_new v).containsLoanShr ℓ = Bool.false := by
      cases hc : v.containsLoanShr ℓ
      · simp [Val.containsLoanShr, hc]
      · exact False.elim (hinv.2.2.1 (State.containsLoanShr_of_lookup_val hlook hc))
    obtain ⟨hbm_upd, hbs_upd⟩ := State.update_borrows_of_uniqueAbsIn ℓ huniq hlook hupd
    obtain ⟨hbm_set, hbs_set⟩ := State.set_borrows_of_none (w := .borrowMut ℓ_new v) (ℓ := ℓ) hfreshAnon
    refine ⟨?_,
      State.set_not_containsLoanMut
        (State.update_not_containsLoanMut hinv.2.1 (by simp [Val.containsLoanMut, beq_false_of_ne hne]) hupd) hv_nlm,
      State.set_not_containsLoanShr
        (State.update_not_containsLoanShr hinv.2.2.1 rfl hupd) hv_nls,
      ⟨S', hS'_not, hcl_mid.set_unnamed hbm_cl⟩⟩
    rcases hinv.1 with hbm | hbs
    · rcases hbm_upd hbm with hv_bm | hmid_bm
      · exact Or.inl (Or.inl ⟨.unnamed u, .borrowMut ℓ_new v, by simp, by simp [Val.containsBorrowMut, hv_bm]⟩)
      · exact Or.inl (hbm_set hmid_bm)
    · rcases hbs_upd hbs with hv_bs | hmid_bs
      · exact Or.inr (Or.inl ⟨.unnamed u, .borrowMut ℓ_new v, by simp, by simp [Val.containsBorrowShrRes, hv_bs]⟩)
      · exact Or.inr (hbs_set hmid_bs)
  | @freshSharedLoan Ω_a Ω_b h v ℓ_new _ hlook hfreshLoan hupd _ huniq _ _ =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hne : ℓ ≠ ℓ_new := fun hEq => hfreshLoan (hEq ▸ hinv.containsLoan)
    let S₀ : Loan → Prop := fun ℓ' => S ℓ' ∧ Ω_a.containsLoan ℓ'
    have hcl₀ : Ω_a.ClosedFor S₀ := hS_cl.congr (fun _ hc => ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩)
    let Pv : Prop := ∀ ℓ', v.containsLoan ℓ' = Bool.true → S₀ ℓ'
    let S' : Loan → Prop := fun ℓ' => S₀ ℓ' ∨ (Pv ∧ ℓ' = ℓ_new)
    have hS'_not : ¬ S' ℓ := by rintro (⟨hs, _⟩ | ⟨_, rfl⟩); exact hS_not hs; exact hne rfl
    have hagree : ∀ ℓ', Ω_a.containsLoan ℓ' → (S' ℓ' ↔ S₀ ℓ') := by
      intro ℓ' hc; constructor
      · rintro (hs | ⟨_, rfl⟩); exact hs; exact False.elim (hfreshLoan hc)
      · exact Or.inl
    have hls_cl : (Val.loanShr ℓ_new v).closedUnder S' := by
      refine ⟨fun hs_new ℓ₂ h₂ => ?_, Val.closedUnder_congr
        (fun ℓ' hv_c => hagree ℓ' (State.containsLoan_of_lookup_val hlook hv_c))
        (hcl₀.lookup_closedUnder hlook)⟩
      rcases hs_new with ⟨_, hc⟩ | ⟨hv, _⟩
      · exact False.elim (hfreshLoan hc)
      · exact Or.inl (hv ℓ₂ h₂)
    have hv_nlm : (Val.loanShr ℓ_new v).containsLoanMut ℓ = Bool.false := by
      cases hc : v.containsLoanMut ℓ
      · simp [Val.containsLoanMut, hc]
      · exact False.elim (hinv.2.1 (State.containsLoanMut_of_lookup_val hlook hc))
    have hv_nls : (Val.loanShr ℓ_new v).containsLoanShr ℓ = Bool.false := by
      cases hc : v.containsLoanShr ℓ
      · simp [Val.containsLoanShr, beq_false_of_ne hne, hc]
      · exact False.elim (hinv.2.2.1 (State.containsLoanShr_of_lookup_val hlook hc))
    have hlook' := State.lookup_of_update hupd
    exact ExtBorrowInv.of_update_preserve hinv ⟨fun h => hS_not h.1, hcl₀⟩ hS'_not huniq hlook hupd hls_cl hagree
      (fun hv ℓ' hc => by
        simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
        exact hc.elim (fun hEq => Or.inr ⟨hv, hEq⟩) (fun h₂ => Or.inl (hv ℓ' h₂)))
      hv_nlm hv_nls
      (fun hc => Or.inl (State.containsBorrowMut_of_lookup_val hlook' (by simp [Val.containsBorrowMut, hc])))
      (fun hc => Or.inr (State.containsBorrowShrRes_of_lookup_val hlook' (by simp [Val.containsBorrowShrRes, hc])))
  | @reborrowMutBorrow Ω_a Ω_mid h ℓ₀ ℓ₁ v τ u _ _ hlook hfreshLoan hupd hfreshAnon _ _ huniq _ =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hne₁ : ℓ ≠ ℓ₁ := fun hEq => hfreshLoan (hEq ▸ hinv.containsLoan)
    let S₀ : Loan → Prop := fun ℓ' => S ℓ' ∧ Ω_a.containsLoan ℓ'
    have hcl₀ : Ω_a.ClosedFor S₀ := hS_cl.congr (fun _ hc => ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩)
    let S' : Loan → Prop := fun ℓ' => S₀ ℓ' ∨ (S₀ ℓ₀ ∧ ℓ' = ℓ₁)
    have hS'_not : ¬ S' ℓ := by rintro (⟨hs, _⟩ | ⟨_, rfl⟩); exact hS_not hs; exact hne₁ rfl
    have hagree : ∀ ℓ', Ω_a.containsLoan ℓ' → (S' ℓ' ↔ S₀ ℓ') := by
      intro ℓ' hc; constructor
      · rintro (hs | ⟨_, rfl⟩); exact hs; exact False.elim (hfreshLoan hc)
      · exact Or.inl
    obtain ⟨himp₀, hv_cl₀⟩ := hcl₀.lookup_closedUnder hlook
    have hbm₁_cl : (Val.borrowMut ℓ₁ v).closedUnder S' := by
      refine ⟨fun hs₁ ℓ₂ h₂ => ?_, Val.closedUnder_congr
        (fun ℓ' hv_c => hagree ℓ' (State.containsLoan_of_lookup_val hlook (by simp [Val.containsLoan, hv_c])))
        hv_cl₀⟩
      rcases hs₁ with ⟨_, hc⟩ | ⟨hs₀, _⟩
      · exact False.elim (hfreshLoan hc)
      · exact Or.inl (himp₀ hs₀ ℓ₂ h₂)
    have hcl_mid : Ω_mid.ClosedFor S' :=
      hcl₀.of_update hlook hupd hbm₁_cl hagree
        (fun hbm ℓ' hc => by
          simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
          exact hc.elim
            (fun hEq => Or.inr ⟨hbm ℓ₀ (by simp [Val.containsLoan]), hEq⟩)
            (fun h₂ => Or.inl (hbm ℓ' (by simp [Val.containsLoan, h₂]))))
    have hbm_anon_cl : (Val.borrowMut ℓ₀ (.loanMut ℓ₁ τ)).closedUnder S' := by
      refine ⟨fun hs₀' ℓ₂ h₂ => ?_, trivial⟩
      simp only [Val.containsLoan, beq_iff_eq] at h₂
      subst h₂
      have hℓ₀_con : Ω_a.containsLoan ℓ₀ := State.containsLoan_of_lookup_val hlook (by simp [Val.containsLoan])
      exact Or.inr ⟨(hagree ℓ₀ hℓ₀_con).mp hs₀', rfl⟩
    have hv_nlm : (Val.borrowMut ℓ₁ v).containsLoanMut ℓ = Bool.false := by
      cases hc : v.containsLoanMut ℓ
      · simp [Val.containsLoanMut, hc]
      · exact False.elim (hinv.2.1 (State.containsLoanMut_of_lookup_val hlook (by simp [Val.containsLoanMut, hc])))
    have hv_nls : (Val.borrowMut ℓ₁ v).containsLoanShr ℓ = Bool.false := by
      cases hc : v.containsLoanShr ℓ
      · simp [Val.containsLoanShr, hc]
      · exact False.elim (hinv.2.2.1 (State.containsLoanShr_of_lookup_val hlook (by simp [Val.containsLoanShr, hc])))
    have hlook_mid := State.lookup_of_update hupd
    obtain ⟨hbm_upd, hbs_upd⟩ := State.update_borrows_of_uniqueAbsIn ℓ huniq hlook hupd
    obtain ⟨hbm_set, hbs_set⟩ :=
      State.set_borrows_of_none (w := .borrowMut ℓ₀ (.loanMut ℓ₁ τ)) (ℓ := ℓ) hfreshAnon
    refine ⟨?_,
      State.set_not_containsLoanMut
        (State.update_not_containsLoanMut hinv.2.1 hv_nlm hupd)
        (by simp [Val.containsLoanMut, beq_false_of_ne hne₁]),
      State.set_not_containsLoanShr
        (State.update_not_containsLoanShr hinv.2.2.1 hv_nls hupd) rfl,
      ⟨S', hS'_not, hcl_mid.set_unnamed hbm_anon_cl⟩⟩
    rcases hinv.1 with hbm | hbs
    · rcases hbm_upd hbm with hv_bm | hmid_bm
      · simp only [Val.containsBorrowMut, Bool.or_eq_true] at hv_bm
        rcases hv_bm with hEq | hv_inner
        · exact Or.inl (Or.inl ⟨.unnamed u, .borrowMut ℓ₀ (.loanMut ℓ₁ τ), by simp, by simp [Val.containsBorrowMut, hEq]⟩)
        · exact Or.inl (hbm_set (State.containsBorrowMut_of_lookup_val hlook_mid (by simp [Val.containsBorrowMut, hv_inner])))
      · exact Or.inl (hbm_set hmid_bm)
    · rcases hbs_upd hbs with hv_bs | hmid_bs
      · exact Or.inr (hbs_set (State.containsBorrowShrRes_of_lookup_val hlook_mid hv_bs))
      · exact Or.inr (hbs_set hmid_bs)
  | @freshSharedBorrow Ω_a h ℓ₀ v u τ _ _ _ hfreshAnon _ _ =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    obtain ⟨hbm_set, hbs_set⟩ := State.set_borrows_of_none (w := .borrowShr ℓ₀ τ) (ℓ := ℓ) hfreshAnon
    exact ⟨hinv.1.imp hbm_set hbs_set,
      State.set_not_containsLoanMut hinv.2.1 rfl,
      State.set_not_containsLoanShr hinv.2.2.1 rfl,
      ⟨S, hS_not, hS_cl.set_unnamed trivial⟩⟩
  | @reborrowSharedLoan Ω_a Ω_mid Ω₂ Ω_end h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions _ _
      hlook hpart hfreshLoan _ hupd _ hrew _ _ _ _ huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    obtain ⟨h_sp_ls, hk_l, hf_l, hk_lm, hf_lm, hk_ls, hf_ls, hv_nbm, hv_bs, hv_cl_fn⟩ := hpart.ext_props
    have hne₀ : ℓ ≠ ℓ₀ := fun hEq =>
      hinv.2.2.1 (State.containsLoanShr_of_lookup_val hlook (by simp [Val.containsLoanShr, hEq]))
    have hne₁ : ℓ ≠ ℓ₁ := fun hEq => hfreshLoan (hEq ▸ hinv.containsLoan)
    have hne_sp₁ : ∀ p ∈ splits, ℓ ≠ p.1 := fun p hp hEq =>
      hinv.2.2.1 (State.containsLoanShr_of_lookup_val hlook (by simp [Val.containsLoanShr, hEq ▸ h_sp_ls p hp]))
    have hne_sp₂ : ∀ p ∈ splits, ℓ ≠ p.2 := fun p hp hEq =>
      hfreshSplits p hp (hEq ▸ hinv.containsLoan)
    let S₀ : Loan → Prop := fun ℓ' => S ℓ' ∧ Ω_a.containsLoan ℓ'
    have hcl₀ : Ω_a.ClosedFor S₀ := hS_cl.congr (fun _ hc => ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩)
    let S' : Loan → Prop := fun ℓ' => S₀ ℓ' ∨ (S₀ ℓ₀ ∧ ℓ' = ℓ₁) ∨ (∃ ℓ_a, (ℓ_a, ℓ') ∈ splits ∧ S₀ ℓ_a)
    have hS'_not : ¬ S' ℓ := by
      rintro (⟨hs, _⟩ | ⟨_, rfl⟩ | ⟨ℓ_a, hm, _⟩)
      · exact hS_not hs
      · exact hne₁ rfl
      · exact hne_sp₂ (ℓ_a, ℓ) hm rfl
    have hagree : ∀ ℓ', Ω_a.containsLoan ℓ' → (S' ℓ' ↔ S₀ ℓ') := by
      intro ℓ' hc; constructor
      · rintro (hs | ⟨_, rfl⟩ | ⟨ℓ_a, hm, _⟩)
        · exact hs
        · exact False.elim (hfreshLoan hc)
        · exact False.elim (hfreshSplits (ℓ_a, ℓ') hm hc)
      · exact Or.inl
    have hS'_splits : ∀ p ∈ splits, S' p.1 ↔ S' p.2 := by
      intro ⟨ℓ_a, ℓ_r⟩ hp
      have hcon_a : Ω_a.containsLoan ℓ_a :=
        State.containsLoan_of_lookup_val hlook
          (by simp [Val.containsLoan, Val.containsLoan_of_containsLoanShr (h_sp_ls (ℓ_a, ℓ_r) hp)])
      rw [hagree ℓ_a hcon_a]
      constructor
      · intro hs₀; exact Or.inr (Or.inr ⟨ℓ_a, hp, hs₀⟩)
      · rintro (⟨_, hc⟩ | ⟨_, rfl⟩ | ⟨ℓ_a', hm, hs₀⟩)
        · exact False.elim (hfreshSplits (ℓ_a, ℓ_r) hp hc)
        · exact False.elim (hneSplits (ℓ_a, ℓ_r) hp rfl)
        · exact mem_splits_fst_eq_of_nodup_snd hnodupSplits hp hm ▸ hs₀
    obtain ⟨himp₀, hv_cl₀⟩ := hcl₀.lookup_closedUnder hlook
    have hv_cl' : v.closedUnder S' := Val.closedUnder_congr
      (fun ℓ' hc => hagree ℓ' (State.containsLoan_of_lookup_val hlook (by simp [Val.containsLoan, hc]))) hv_cl₀
    obtain ⟨hvk_cl', hvf_cl'⟩ := hv_cl_fn S' hS'_splits hv_cl'
    have hls_f_cl : (Val.loanShr ℓ₁ v_fresh).closedUnder S' := by
      refine ⟨fun hs₁ ℓ₂ h₂ => ?_, hvf_cl'⟩
      have hs₀ : S₀ ℓ₀ := by
        rcases hs₁ with ⟨_, hc⟩ | ⟨hs₀, _⟩ | ⟨ℓ_a, hm, _⟩
        · exact False.elim (hfreshLoan hc)
        · exact hs₀
        · exact False.elim (hneSplits (ℓ_a, ℓ₁) hm rfl)
      rcases hf_l ℓ₂ h₂ with hc | ⟨ℓ_a, hm⟩
      · exact Or.inl (himp₀ hs₀ ℓ₂ hc)
      · exact Or.inr (Or.inr ⟨ℓ_a, hm, himp₀ hs₀ ℓ_a (Val.containsLoan_of_containsLoanShr (h_sp_ls (ℓ_a, ℓ₂) hm))⟩)
    have hls_k_cl : (Val.loanShr ℓ₀ v_keep).closedUnder S' := by
      refine ⟨fun hs₀' ℓ₂ h₂ => ?_, hvk_cl'⟩
      have hℓ₀_con : Ω_a.containsLoan ℓ₀ := State.containsLoan_of_lookup_val hlook (by simp [Val.containsLoan])
      have hs₀ : S₀ ℓ₀ := (hagree ℓ₀ hℓ₀_con).mp hs₀'
      rcases hk_l ℓ₂ h₂ with hc | ⟨ℓ_a, hm⟩
      · exact Or.inl (himp₀ hs₀ ℓ₂ hc)
      · exact Or.inr (Or.inr ⟨ℓ_a, hm, himp₀ hs₀ ℓ_a (Val.containsLoan_of_containsLoanShr (h_sp_ls (ℓ_a, ℓ₂) hm))⟩)
    have hvf_nlm : (Val.loanShr ℓ₁ v_fresh).containsLoanMut ℓ = Bool.false := by
      cases hc : v_fresh.containsLoanMut ℓ
      · simp [Val.containsLoanMut, hc]
      · exact False.elim (hinv.2.1 (State.containsLoanMut_of_lookup_val hlook (by simp [Val.containsLoanMut, hf_lm ℓ hc])))
    have hvf_nls : (Val.loanShr ℓ₁ v_fresh).containsLoanShr ℓ = Bool.false := by
      cases hc : v_fresh.containsLoanShr ℓ
      · simp [Val.containsLoanShr, beq_false_of_ne hne₁, hc]
      · rcases hf_ls ℓ hc with hc' | ⟨ℓ_a, hm⟩
        · exact False.elim (hinv.2.2.1 (State.containsLoanShr_of_lookup_val hlook (by simp [Val.containsLoanShr, hc'])))
        · exact False.elim (hne_sp₂ (ℓ_a, ℓ) hm rfl)
    have hvk_nlm : (Val.loanShr ℓ₀ v_keep).containsLoanMut ℓ = Bool.false := by
      cases hc : v_keep.containsLoanMut ℓ
      · simp [Val.containsLoanMut, hc]
      · exact False.elim (hinv.2.1 (State.containsLoanMut_of_lookup_val hlook (by simp [Val.containsLoanMut, hk_lm ℓ hc])))
    have hvk_nls : (Val.loanShr ℓ₀ v_keep).containsLoanShr ℓ = Bool.false := by
      cases hc : v_keep.containsLoanShr ℓ
      · simp [Val.containsLoanShr, beq_false_of_ne hne₀, hc]
      · rcases hk_ls ℓ hc with hc' | ⟨ℓ_a, hm⟩
        · exact False.elim (hinv.2.2.1 (State.containsLoanShr_of_lookup_val hlook (by simp [Val.containsLoanShr, hc'])))
        · exact False.elim (hne_sp₂ (ℓ_a, ℓ) hm rfl)
    have hlook_mid := State.lookup_of_update hupd
    have hcl_mid : Ω_mid.ClosedFor S' :=
      hcl₀.of_update hlook hupd hls_f_cl hagree
        (fun hls ℓ' hc => by
          simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
          rcases hc with rfl | h₂
          · exact Or.inr (Or.inl ⟨hls ℓ₀ (by simp [Val.containsLoan]), rfl⟩)
          · rcases hf_l ℓ' h₂ with hc' | ⟨ℓ_a, hm⟩
            · exact Or.inl (hls ℓ' (by simp [Val.containsLoan, hc']))
            · exact Or.inr (Or.inr ⟨ℓ_a, hm, hls ℓ_a (by simp [Val.containsLoan, Val.containsLoan_of_containsLoanShr (h_sp_ls (ℓ_a, ℓ') hm)])⟩))
    have hinv_mid : ExtBorrowInv ℓ Ω_mid :=
      ExtBorrowInv.of_update_preserve hinv ⟨fun h => hS_not h.1, hcl₀⟩ hS'_not huniq hlook hupd hls_f_cl hagree
        (fun hls ℓ' hc => by
          simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
          rcases hc with rfl | h₂
          · exact Or.inr (Or.inl ⟨hls ℓ₀ (by simp [Val.containsLoan]), rfl⟩)
          · rcases hf_l ℓ' h₂ with hc' | ⟨ℓ_a, hm⟩
            · exact Or.inl (hls ℓ' (by simp [Val.containsLoan, hc']))
            · exact Or.inr (Or.inr ⟨ℓ_a, hm, hls ℓ_a (by simp [Val.containsLoan, Val.containsLoan_of_containsLoanShr (h_sp_ls (ℓ_a, ℓ') hm)])⟩))
        hvf_nlm hvf_nls
        (fun hc => by simp [Val.containsBorrowMut, hv_nbm ℓ] at hc)
        (fun hc => Or.inr (State.containsBorrowShrRes_of_lookup_val hlook_mid
          (by simp [Val.containsBorrowShrRes, (hv_bs ℓ hc).2])))
    have hS₀₁ : S' ℓ₀ → S' ℓ₁ := by
      intro hs₀'
      have hℓ₀_con : Ω_a.containsLoan ℓ₀ := State.containsLoan_of_lookup_val hlook (by simp [Val.containsLoan])
      exact Or.inr (Or.inl ⟨(hagree ℓ₀ hℓ₀_con).mp hs₀', rfl⟩)
    obtain ⟨hinv₂, hcl₂⟩ := hrew.ext_preserve hinv_mid ⟨hS'_not, hcl_mid⟩ hne₀ hne₁ hS₀₁
    obtain ⟨hinv_end, hcl_end⟩ := hrewSplits.ext_preserve hinv₂ ⟨hS'_not, hcl₂⟩
      hne_sp₁ hne_sp₂ (fun p hp => (hS'_splits p hp).mp)
    obtain ⟨hbm_push, hbs_push⟩ :=
      State.pushAbsList_borrows (Ω := Ω_end)
        (As := [{ absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }]) (ℓ := ℓ)
    exact ⟨hinv_end.1.imp hbm_push hbs_push,
      State.pushAbsList_not_containsLoanMut hinv_end.2.1
        (fun A hA w hw => by
          simp at hA; subst hA; simp at hw
          rcases hw with rfl | rfl; rfl; exact hvk_nlm),
      State.pushAbsList_not_containsLoanShr hinv_end.2.2.1
        (fun A hA w hw => by
          simp at hA; subst hA; simp at hw
          rcases hw with rfl | rfl; rfl; exact hvk_nls),
      ⟨S', hS'_not, hcl_end.pushAbs (fun w hw => by
        simp at hw; rcases hw with rfl | rfl; trivial; exact hls_k_cl)⟩⟩
  | @absEndSharedLoan Ω_a Ω_b h ℓ₀ v _ _ hlook _ hupd _ huniq =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    obtain ⟨_, hv_cl⟩ := hS_cl.lookup_closedUnder hlook
    have hv_nlm : v.containsLoanMut ℓ = Bool.false := by
      cases hc : v.containsLoanMut ℓ
      · rfl
      · exact False.elim (hinv.2.1 (State.containsLoanMut_of_lookup_val hlook (by simp [Val.containsLoanMut, hc])))
    have hv_nls : v.containsLoanShr ℓ = Bool.false := by
      cases hc : v.containsLoanShr ℓ
      · rfl
      · exact False.elim (hinv.2.2.1 (State.containsLoanShr_of_lookup_val hlook (by simp [Val.containsLoanShr, hc])))
    have hlook' := State.lookup_of_update hupd
    exact ExtBorrowInv.of_update_preserve hinv ⟨hS_not, hS_cl⟩ hS_not huniq hlook hupd hv_cl
      (fun _ _ => Iff.rfl)
      (fun hls ℓ' hc => hls ℓ' (by simp [Val.containsLoan, hc]))
      hv_nlm hv_nls
      (fun hc => Or.inl (State.containsBorrowMut_of_lookup_val hlook' hc))
      (fun hc => Or.inr (State.containsBorrowShrRes_of_lookup_val hlook' hc))
  | @absEndDupSharedBorrow Ω_a A ℓ₀ τ₁ τ₂ pre suf _ hA hvals _ huniq =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hmemA : A ∈ Ω_a.abs := List.mem_of_find?_eq_some hA
    have hsub : ∀ w ∈ pre ++ [.borrowShr ℓ₀ τ₁] ++ suf, w ∈ A.vals := by
      intro w hw; rw [hvals]; simp at hw ⊢
      rcases hw with hw | rfl | hw
      · exact Or.inl hw
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr hw))
    have hfind' := State.findAbs?_updateAbsVals_self hA (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)
    have hmem' := List.mem_of_find?_eq_some hfind'
    refine ⟨?_,
      State.updateAbsVals_not_containsLoanMut hinv.2.1 (fun w hw => by
        cases hc : w.containsLoanMut ℓ
        · rfl
        · exact False.elim (hinv.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, hsub w hw, hc⟩⟩))),
      State.updateAbsVals_not_containsLoanShr hinv.2.2.1 (fun w hw => by
        cases hc : w.containsLoanShr ℓ
        · rfl
        · exact False.elim (hinv.2.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, hsub w hw, hc⟩⟩))),
      ⟨S, hS_not, hS_cl.updateAbsVals (fun w hw => hS_cl.2.2 A hmemA w (hsub w hw))⟩⟩
    rcases hinv.1 with (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩) | (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩)
    · exact Or.inl (Or.inl ⟨id', w, hid', hcon⟩)
    · by_cases hEq : B.absId = A.absId
      · have hBA := eq_of_mem_abs_of_uniqueAbsAt hA huniq hB hEq
        subst B
        have hcon' : ({ A with vals := pre ++ [.borrowShr ℓ₀ τ₁] ++ suf } : RegionAbs).containsBorrowMut ℓ = Bool.true := by
          simp only [RegionAbs.containsBorrowMut, hvals, List.any_append, List.any_cons, List.any_nil,
            Val.containsBorrowMut, Bool.or_false] at hcon ⊢
          exact hcon
        exact Or.inl (Or.inr ⟨_, hmem', hcon'⟩)
      · exact Or.inl (Or.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hEq]⟩, hcon⟩)
    · exact Or.inr (Or.inl ⟨id', w, hid', hcon⟩)
    · by_cases hEq : B.absId = A.absId
      · have hBA := eq_of_mem_abs_of_uniqueAbsAt hA huniq hB hEq
        subst B
        have hcon' : ({ A with vals := pre ++ [.borrowShr ℓ₀ τ₁] ++ suf } : RegionAbs).containsBorrowShrRes ℓ = Bool.true := by
          simp only [RegionAbs.containsBorrowShrRes, hvals, List.any_append, List.any_cons, List.any_nil,
            Val.containsBorrowShrRes, Bool.or_false, Bool.or_eq_true] at hcon ⊢
          rcases hcon with (h₁ | h₂ | h₂) | h₃
          · exact Or.inl (Or.inl h₁)
          · exact Or.inl (Or.inr h₂)
          · exact Or.inl (Or.inr h₂)
          · exact Or.inr h₃
        exact Or.inr (Or.inr ⟨_, hmem', hcon'⟩)
      · exact Or.inr (Or.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hEq]⟩, hcon⟩)
  | @reborrowSharedBorrow Ω_a Ω_mid Ω₂ Ω_end h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions _ _
      hloan hpart hfreshLoan _ hupd hrew _ _ _ huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    obtain ⟨h_sp_ls, hk_l, hf_l, hk_lm, hf_lm, hk_ls, hf_ls, hv_nbm, hv_bs, hv_cl_fn⟩ := hpart.ext_props
    have hne₀ : ℓ ≠ ℓ₀ := fun hEq =>
      hinv.2.2.1 (State.containsLoanShr_of_lookup_val hloan (by simp [Val.containsLoanShr, hEq]))
    have hne₁ : ℓ ≠ ℓ₁ := fun hEq => hfreshLoan (hEq ▸ hinv.containsLoan)
    have hne_sp₁ : ∀ p ∈ splits, ℓ ≠ p.1 := fun p hp hEq =>
      hinv.2.2.1 (State.containsLoanShr_of_lookup_val hloan (by simp [Val.containsLoanShr, hEq ▸ h_sp_ls p hp]))
    have hne_sp₂ : ∀ p ∈ splits, ℓ ≠ p.2 := fun p hp hEq =>
      hfreshSplits p hp (hEq ▸ hinv.containsLoan)
    let S₀ : Loan → Prop := fun ℓ' => S ℓ' ∧ Ω_a.containsLoan ℓ'
    have hcl₀ : Ω_a.ClosedFor S₀ := hS_cl.congr (fun _ hc => ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩)
    let S' : Loan → Prop := fun ℓ' => S₀ ℓ' ∨ (S₀ ℓ₀ ∧ ℓ' = ℓ₁) ∨ (∃ ℓ_a, (ℓ_a, ℓ') ∈ splits ∧ S₀ ℓ_a)
    have hS'_not : ¬ S' ℓ := by
      rintro (⟨hs, _⟩ | ⟨_, rfl⟩ | ⟨ℓ_a, hm, _⟩)
      · exact hS_not hs
      · exact hne₁ rfl
      · exact hne_sp₂ (ℓ_a, ℓ) hm rfl
    have hagree : ∀ ℓ', Ω_a.containsLoan ℓ' → (S' ℓ' ↔ S₀ ℓ') := by
      intro ℓ' hc; constructor
      · rintro (hs | ⟨_, rfl⟩ | ⟨ℓ_a, hm, _⟩)
        · exact hs
        · exact False.elim (hfreshLoan hc)
        · exact False.elim (hfreshSplits (ℓ_a, ℓ') hm hc)
      · exact Or.inl
    have hS'_splits : ∀ p ∈ splits, S' p.1 ↔ S' p.2 := by
      intro ⟨ℓ_a, ℓ_r⟩ hp
      have hcon_a : Ω_a.containsLoan ℓ_a :=
        State.containsLoan_of_lookup_val hloan
          (by simp [Val.containsLoan, Val.containsLoan_of_containsLoanShr (h_sp_ls (ℓ_a, ℓ_r) hp)])
      rw [hagree ℓ_a hcon_a]
      constructor
      · intro hs₀; exact Or.inr (Or.inr ⟨ℓ_a, hp, hs₀⟩)
      · rintro (⟨_, hc⟩ | ⟨_, rfl⟩ | ⟨ℓ_a', hm, hs₀⟩)
        · exact False.elim (hfreshSplits (ℓ_a, ℓ_r) hp hc)
        · exact False.elim (hneSplits (ℓ_a, ℓ_r) hp rfl)
        · exact mem_splits_fst_eq_of_nodup_snd hnodupSplits hp hm ▸ hs₀
    obtain ⟨himp₀, hv_cl₀⟩ := hcl₀.lookup_closedUnder hloan
    have hv_cl' : v.closedUnder S' := Val.closedUnder_congr
      (fun ℓ' hc => hagree ℓ' (State.containsLoan_of_lookup_val hloan (by simp [Val.containsLoan, hc]))) hv_cl₀
    obtain ⟨hvk_cl', hvf_cl'⟩ := hv_cl_fn S' hS'_splits hv_cl'
    have hls_k_cl : (Val.loanShr ℓ₀ v_keep).closedUnder S' := by
      refine ⟨fun hs₀' ℓ₂ h₂ => ?_, hvk_cl'⟩
      have hℓ₀_con : Ω_a.containsLoan ℓ₀ := State.containsLoan_of_lookup_val hloan (by simp [Val.containsLoan])
      have hs₀ : S₀ ℓ₀ := (hagree ℓ₀ hℓ₀_con).mp hs₀'
      rcases hk_l ℓ₂ h₂ with hc | ⟨ℓ_a, hm⟩
      · exact Or.inl (himp₀ hs₀ ℓ₂ hc)
      · exact Or.inr (Or.inr ⟨ℓ_a, hm, himp₀ hs₀ ℓ_a (Val.containsLoan_of_containsLoanShr (h_sp_ls (ℓ_a, ℓ₂) hm))⟩)
    have hls_f_cl : (Val.loanShr ℓ₁ v_fresh).closedUnder S' := by
      refine ⟨fun hs₁ ℓ₂ h₂ => ?_, hvf_cl'⟩
      have hs₀ : S₀ ℓ₀ := by
        rcases hs₁ with ⟨_, hc⟩ | ⟨hs₀, _⟩ | ⟨ℓ_a, hm, _⟩
        · exact False.elim (hfreshLoan hc)
        · exact hs₀
        · exact False.elim (hneSplits (ℓ_a, ℓ₁) hm rfl)
      rcases hf_l ℓ₂ h₂ with hc | ⟨ℓ_a, hm⟩
      · exact Or.inl (himp₀ hs₀ ℓ₂ hc)
      · exact Or.inr (Or.inr ⟨ℓ_a, hm, himp₀ hs₀ ℓ_a (Val.containsLoan_of_containsLoanShr (h_sp_ls (ℓ_a, ℓ₂) hm))⟩)
    have hvk_nlm : (Val.loanShr ℓ₀ v_keep).containsLoanMut ℓ = Bool.false := by
      cases hc : v_keep.containsLoanMut ℓ
      · simp [Val.containsLoanMut, hc]
      · exact False.elim (hinv.2.1 (State.containsLoanMut_of_lookup_val hloan (by simp [Val.containsLoanMut, hk_lm ℓ hc])))
    have hvk_nls : (Val.loanShr ℓ₀ v_keep).containsLoanShr ℓ = Bool.false := by
      cases hc : v_keep.containsLoanShr ℓ
      · simp [Val.containsLoanShr, beq_false_of_ne hne₀, hc]
      · rcases hk_ls ℓ hc with hc' | ⟨ℓ_a, hm⟩
        · exact False.elim (hinv.2.2.1 (State.containsLoanShr_of_lookup_val hloan (by simp [Val.containsLoanShr, hc'])))
        · exact False.elim (hne_sp₂ (ℓ_a, ℓ) hm rfl)
    have hvf_nlm : (Val.loanShr ℓ₁ v_fresh).containsLoanMut ℓ = Bool.false := by
      cases hc : v_fresh.containsLoanMut ℓ
      · simp [Val.containsLoanMut, hc]
      · exact False.elim (hinv.2.1 (State.containsLoanMut_of_lookup_val hloan (by simp [Val.containsLoanMut, hf_lm ℓ hc])))
    have hvf_nls : (Val.loanShr ℓ₁ v_fresh).containsLoanShr ℓ = Bool.false := by
      cases hc : v_fresh.containsLoanShr ℓ
      · simp [Val.containsLoanShr, beq_false_of_ne hne₁, hc]
      · rcases hf_ls ℓ hc with hc' | ⟨ℓ_a, hm⟩
        · exact False.elim (hinv.2.2.1 (State.containsLoanShr_of_lookup_val hloan (by simp [Val.containsLoanShr, hc'])))
        · exact False.elim (hne_sp₂ (ℓ_a, ℓ) hm rfl)
    have hlook_mid := State.lookup_of_update hupd
    have hcl_mid : Ω_mid.ClosedFor S' :=
      hcl₀.of_update hloan hupd hls_k_cl hagree
        (fun hls ℓ' hc => by
          simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
          rcases hc with rfl | h₂
          · exact Or.inl (hls ℓ' (by simp [Val.containsLoan]))
          · rcases hk_l ℓ' h₂ with hc' | ⟨ℓ_a, hm⟩
            · exact Or.inl (hls ℓ' (by simp [Val.containsLoan, hc']))
            · exact Or.inr (Or.inr ⟨ℓ_a, hm, hls ℓ_a (by simp [Val.containsLoan, Val.containsLoan_of_containsLoanShr (h_sp_ls (ℓ_a, ℓ') hm)])⟩))
    have hinv_mid : ExtBorrowInv ℓ Ω_mid :=
      ExtBorrowInv.of_update_preserve hinv ⟨fun h => hS_not h.1, hcl₀⟩ hS'_not huniq hloan hupd hls_k_cl hagree
        (fun hls ℓ' hc => by
          simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
          rcases hc with rfl | h₂
          · exact Or.inl (hls ℓ' (by simp [Val.containsLoan]))
          · rcases hk_l ℓ' h₂ with hc' | ⟨ℓ_a, hm⟩
            · exact Or.inl (hls ℓ' (by simp [Val.containsLoan, hc']))
            · exact Or.inr (Or.inr ⟨ℓ_a, hm, hls ℓ_a (by simp [Val.containsLoan, Val.containsLoan_of_containsLoanShr (h_sp_ls (ℓ_a, ℓ') hm)])⟩))
        hvk_nlm hvk_nls
        (fun hc => by simp [Val.containsBorrowMut, hv_nbm ℓ] at hc)
        (fun hc => Or.inr (State.containsBorrowShrRes_of_lookup_val hlook_mid
          (by simp [Val.containsBorrowShrRes, (hv_bs ℓ hc).1])))
    have hS₀₁ : S' ℓ₀ → S' ℓ₁ := by
      intro hs₀'
      have hℓ₀_con : Ω_a.containsLoan ℓ₀ := State.containsLoan_of_lookup_val hloan (by simp [Val.containsLoan])
      exact Or.inr (Or.inl ⟨(hagree ℓ₀ hℓ₀_con).mp hs₀', rfl⟩)
    obtain ⟨hinv₂, hcl₂⟩ := hrew.ext_preserve hinv_mid ⟨hS'_not, hcl_mid⟩ hne₀ hne₁ hS₀₁
    obtain ⟨hinv_end, hcl_end⟩ := hrewSplits.ext_preserve hinv₂ ⟨hS'_not, hcl₂⟩
      hne_sp₁ hne_sp₂ (fun p hp => (hS'_splits p hp).mp)
    obtain ⟨hbm_push, hbs_push⟩ :=
      State.pushAbsList_borrows (Ω := Ω_end)
        (As := [{ absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }]) (ℓ := ℓ)
    exact ⟨hinv_end.1.imp hbm_push hbs_push,
      State.pushAbsList_not_containsLoanMut hinv_end.2.1
        (fun A hA w hw => by
          simp at hA; subst hA; simp at hw
          rcases hw with rfl | rfl; rfl; exact hvf_nlm),
      State.pushAbsList_not_containsLoanShr hinv_end.2.2.1
        (fun A hA w hw => by
          simp at hA; subst hA; simp at hw
          rcases hw with rfl | rfl; rfl; exact hvf_nls),
      ⟨S', hS'_not, hcl_end.pushAbs (fun w hw => by
        simp at hw; rcases hw with rfl | rfl; trivial; exact hls_f_cl)⟩⟩
  | @absClearValue Ω_a A v pre suf _ hA hplain hvals huniq =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hmemA : A ∈ Ω_a.abs := List.mem_of_find?_eq_some hA
    have hno := Val.containsLoan_eq_false_of_hasNoLoansOrBorrows hplain
    have hsub : ∀ w ∈ pre ++ suf, w ∈ A.vals := by
      intro w hw; rw [hvals]; simp at hw ⊢
      exact hw.elim Or.inl (Or.inr ∘ Or.inr)
    have hfind' := State.findAbs?_updateAbsVals_self hA (pre ++ suf)
    have hmem' := List.mem_of_find?_eq_some hfind'
    refine ⟨?_,
      State.updateAbsVals_not_containsLoanMut hinv.2.1 (fun w hw => by
        cases hc : w.containsLoanMut ℓ
        · rfl
        · exact False.elim (hinv.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, hsub w hw, hc⟩⟩))),
      State.updateAbsVals_not_containsLoanShr hinv.2.2.1 (fun w hw => by
        cases hc : w.containsLoanShr ℓ
        · rfl
        · exact False.elim (hinv.2.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, hsub w hw, hc⟩⟩))),
      ⟨S, hS_not, hS_cl.updateAbsVals (fun w hw => hS_cl.2.2 A hmemA w (hsub w hw))⟩⟩
    rcases hinv.1 with (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩) | (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩)
    · exact Or.inl (Or.inl ⟨id', w, hid', hcon⟩)
    · by_cases hEq : B.absId = A.absId
      · have hBA := eq_of_mem_abs_of_uniqueAbsAt hA huniq hB hEq
        subst B
        have hv_nbm := Val.containsBorrowMut_eq_false_of_containsLoan_false (hno ℓ)
        have hcon' : ({ A with vals := pre ++ suf } : RegionAbs).containsBorrowMut ℓ = Bool.true := by
          simp only [RegionAbs.containsBorrowMut, hvals, List.any_append, List.any_cons, List.any_nil,
            hv_nbm, Bool.or_false] at hcon ⊢
          exact hcon
        exact Or.inl (Or.inr ⟨_, hmem', hcon'⟩)
      · exact Or.inl (Or.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hEq]⟩, hcon⟩)
    · exact Or.inr (Or.inl ⟨id', w, hid', hcon⟩)
    · by_cases hEq : B.absId = A.absId
      · have hBA := eq_of_mem_abs_of_uniqueAbsAt hA huniq hB hEq
        subst B
        have hv_nbs := Val.containsBorrowShrRes_eq_false_of_containsLoan_false (hno ℓ)
        have hcon' : ({ A with vals := pre ++ suf } : RegionAbs).containsBorrowShrRes ℓ = Bool.true := by
          simp only [RegionAbs.containsBorrowShrRes, hvals, List.any_append, List.any_cons, List.any_nil,
            hv_nbs, Bool.or_false] at hcon ⊢
          exact hcon
        exact Or.inr (Or.inr ⟨_, hmem', hcon'⟩)
      · exact Or.inr (Or.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hEq]⟩, hcon⟩)
  | @absDeconstructPair Ω_a A v₀ v₁ pre suf _ hA hvals _ _ huniq =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hmemA : A ∈ Ω_a.abs := List.mem_of_find?_eq_some hA
    have hmem_pair : Val.pair v₀ v₁ ∈ A.vals := by rw [hvals]; simp
    have hfind' := State.findAbs?_updateAbsVals_self hA (pre ++ [v₀, v₁] ++ suf)
    have hmem' := List.mem_of_find?_eq_some hfind'
    have hpair_cl : v₀.closedUnder S ∧ v₁.closedUnder S := hS_cl.2.2 A hmemA _ hmem_pair
    refine ⟨?_,
      State.updateAbsVals_not_containsLoanMut hinv.2.1 (fun w hw => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with (hw | hw | hw) | hw
        · cases hc : w.containsLoanMut ℓ; rfl
          exact False.elim (hinv.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, by rw [hvals]; simp [hw], hc⟩⟩))
        · subst w; cases hc : v₀.containsLoanMut ℓ; rfl
          exact False.elim (hinv.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨.pair v₀ v₁, hmem_pair, by simp [Val.containsLoanMut, hc]⟩⟩))
        · subst w; cases hc : v₁.containsLoanMut ℓ; rfl
          exact False.elim (hinv.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨.pair v₀ v₁, hmem_pair, by simp [Val.containsLoanMut, hc]⟩⟩))
        · cases hc : w.containsLoanMut ℓ; rfl
          exact False.elim (hinv.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, by rw [hvals]; simp [hw], hc⟩⟩))),
      State.updateAbsVals_not_containsLoanShr hinv.2.2.1 (fun w hw => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with (hw | hw | hw) | hw
        · cases hc : w.containsLoanShr ℓ; rfl
          exact False.elim (hinv.2.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, by rw [hvals]; simp [hw], hc⟩⟩))
        · subst w; cases hc : v₀.containsLoanShr ℓ; rfl
          exact False.elim (hinv.2.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨.pair v₀ v₁, hmem_pair, by simp [Val.containsLoanShr, hc]⟩⟩))
        · subst w; cases hc : v₁.containsLoanShr ℓ; rfl
          exact False.elim (hinv.2.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨.pair v₀ v₁, hmem_pair, by simp [Val.containsLoanShr, hc]⟩⟩))
        · cases hc : w.containsLoanShr ℓ; rfl
          exact False.elim (hinv.2.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, by rw [hvals]; simp [hw], hc⟩⟩))),
      ⟨S, hS_not, hS_cl.updateAbsVals (fun w hw => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with (hw | hw | hw) | hw
        · exact hS_cl.2.2 A hmemA w (by rw [hvals]; simp [hw])
        · subst w; exact hpair_cl.1
        · subst w; exact hpair_cl.2
        · exact hS_cl.2.2 A hmemA w (by rw [hvals]; simp [hw]))⟩⟩
    rcases hinv.1 with (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩) | (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩)
    · exact Or.inl (Or.inl ⟨id', w, hid', hcon⟩)
    · by_cases hEq : B.absId = A.absId
      · have hBA := eq_of_mem_abs_of_uniqueAbsAt hA huniq hB hEq
        subst B
        have hcon' : ({ A with vals := pre ++ [v₀, v₁] ++ suf } : RegionAbs).containsBorrowMut ℓ = Bool.true := by
          simp only [RegionAbs.containsBorrowMut, hvals, List.any_append, List.any_cons, List.any_nil,
            Val.containsBorrowMut, Bool.or_false, Bool.or_assoc] at hcon ⊢
          exact hcon
        exact Or.inl (Or.inr ⟨_, hmem', hcon'⟩)
      · exact Or.inl (Or.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hEq]⟩, hcon⟩)
    · exact Or.inr (Or.inl ⟨id', w, hid', hcon⟩)
    · by_cases hEq : B.absId = A.absId
      · have hBA := eq_of_mem_abs_of_uniqueAbsAt hA huniq hB hEq
        subst B
        have hcon' : ({ A with vals := pre ++ [v₀, v₁] ++ suf } : RegionAbs).containsBorrowShrRes ℓ = Bool.true := by
          simp only [RegionAbs.containsBorrowShrRes, hvals, List.any_append, List.any_cons, List.any_nil,
            Val.containsBorrowShrRes, Bool.or_false, Bool.or_assoc] at hcon ⊢
          exact hcon
        exact Or.inr (Or.inr ⟨_, hmem', hcon'⟩)
      · exact Or.inr (Or.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hEq]⟩, hcon⟩)
  | @absDeconstructSum Ω_a A w₀ v τ pre suf _ hA hw hvals _ huniq =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hmemA : A ∈ Ω_a.abs := List.mem_of_find?_eq_some hA
    have hmem_w₀ : w₀ ∈ A.vals := by rw [hvals]; simp
    have hfind' := State.findAbs?_updateAbsVals_self hA (pre ++ [v] ++ suf)
    have hmem' := List.mem_of_find?_eq_some hfind'
    have hv_cl : v.closedUnder S := by
      have hw_cl := hS_cl.2.2 A hmemA w₀ hmem_w₀
      rcases hw with rfl | rfl <;> exact hw_cl
    refine ⟨?_,
      State.updateAbsVals_not_containsLoanMut hinv.2.1 (fun w hw_mem => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw_mem
        rcases hw_mem with (hw_mem | hw_mem) | hw_mem
        · cases hc : w.containsLoanMut ℓ; rfl
          exact False.elim (hinv.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, by rw [hvals]; simp [hw_mem], hc⟩⟩))
        · subst w; cases hc : v.containsLoanMut ℓ; rfl
          have hcon_w₀ : w₀.containsLoanMut ℓ = Bool.true := by rcases hw with rfl | rfl <;> exact hc
          exact False.elim (hinv.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w₀, hmem_w₀, hcon_w₀⟩⟩))
        · cases hc : w.containsLoanMut ℓ; rfl
          exact False.elim (hinv.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, by rw [hvals]; simp [hw_mem], hc⟩⟩))),
      State.updateAbsVals_not_containsLoanShr hinv.2.2.1 (fun w hw_mem => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw_mem
        rcases hw_mem with (hw_mem | hw_mem) | hw_mem
        · cases hc : w.containsLoanShr ℓ; rfl
          exact False.elim (hinv.2.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, by rw [hvals]; simp [hw_mem], hc⟩⟩))
        · subst w; cases hc : v.containsLoanShr ℓ; rfl
          have hcon_w₀ : w₀.containsLoanShr ℓ = Bool.true := by rcases hw with rfl | rfl <;> exact hc
          exact False.elim (hinv.2.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w₀, hmem_w₀, hcon_w₀⟩⟩))
        · cases hc : w.containsLoanShr ℓ; rfl
          exact False.elim (hinv.2.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, by rw [hvals]; simp [hw_mem], hc⟩⟩))),
      ⟨S, hS_not, hS_cl.updateAbsVals (fun w hw_mem => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw_mem
        rcases hw_mem with (hw_mem | hw_mem) | hw_mem
        · exact hS_cl.2.2 A hmemA w (by rw [hvals]; simp [hw_mem])
        · subst w; exact hv_cl
        · exact hS_cl.2.2 A hmemA w (by rw [hvals]; simp [hw_mem]))⟩⟩
    rcases hinv.1 with (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩) | (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩)
    · exact Or.inl (Or.inl ⟨id', w, hid', hcon⟩)
    · by_cases hEq : B.absId = A.absId
      · have hBA := eq_of_mem_abs_of_uniqueAbsAt hA huniq hB hEq
        subst B
        have hcon' : ({ A with vals := pre ++ [v] ++ suf } : RegionAbs).containsBorrowMut ℓ = Bool.true := by
          rcases hw with rfl | rfl <;>
            simp only [RegionAbs.containsBorrowMut, hvals, List.any_append, List.any_cons, List.any_nil,
              Val.containsBorrowMut, Bool.or_false] at hcon ⊢ <;>
            exact hcon
        exact Or.inl (Or.inr ⟨_, hmem', hcon'⟩)
      · exact Or.inl (Or.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hEq]⟩, hcon⟩)
    · exact Or.inr (Or.inl ⟨id', w, hid', hcon⟩)
    · by_cases hEq : B.absId = A.absId
      · have hBA := eq_of_mem_abs_of_uniqueAbsAt hA huniq hB hEq
        subst B
        have hcon' : ({ A with vals := pre ++ [v] ++ suf } : RegionAbs).containsBorrowShrRes ℓ = Bool.true := by
          rcases hw with rfl | rfl <;>
            simp only [RegionAbs.containsBorrowShrRes, hvals, List.any_append, List.any_cons, List.any_nil,
              Val.containsBorrowShrRes, Bool.or_false] at hcon ⊢ <;>
            exact hcon
        exact Or.inr (Or.inr ⟨_, hmem', hcon'⟩)
      · exact Or.inr (Or.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hEq]⟩, hcon⟩)
  | @anonValue Ω_a u v _ _ hfreshAnon hclear _ =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hnlb := Val.hasNoLoansOrBorrows_of_isAnonClearable hclear
    have hno := Val.containsLoan_eq_false_of_hasNoLoansOrBorrows hnlb
    obtain ⟨hbm_set, hbs_set⟩ := State.set_borrows_of_none (w := v) (ℓ := ℓ) hfreshAnon
    exact ⟨hinv.1.imp hbm_set hbs_set,
      State.set_not_containsLoanMut hinv.2.1 (Val.containsLoanMut_eq_false_of_containsLoan_false (hno ℓ)),
      State.set_not_containsLoanShr hinv.2.2.1 (Val.containsLoanShr_eq_false_of_containsLoan_false (hno ℓ)),
      ⟨S, hS_not, hS_cl.set_unnamed (Val.closedUnder_of_hasNoLoansOrBorrows hnlb)⟩⟩
  | @absPerm Ω_a A vals' _ hA hperm huniq =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hmemA : A ∈ Ω_a.abs := List.mem_of_find?_eq_some hA
    have hfind' := State.findAbs?_updateAbsVals_self hA vals'
    have hmem' := List.mem_of_find?_eq_some hfind'
    refine ⟨?_,
      State.updateAbsVals_not_containsLoanMut hinv.2.1 (fun w hw => by
        cases hc : w.containsLoanMut ℓ; rfl
        exact False.elim (hinv.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, hperm.mem_iff.mpr hw, hc⟩⟩))),
      State.updateAbsVals_not_containsLoanShr hinv.2.2.1 (fun w hw => by
        cases hc : w.containsLoanShr ℓ; rfl
        exact False.elim (hinv.2.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, hperm.mem_iff.mpr hw, hc⟩⟩))),
      ⟨S, hS_not, hS_cl.updateAbsVals (fun w hw => hS_cl.2.2 A hmemA w (hperm.mem_iff.mpr hw))⟩⟩
    rcases hinv.1 with (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩) | (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩)
    · exact Or.inl (Or.inl ⟨id', w, hid', hcon⟩)
    · by_cases hEq : B.absId = A.absId
      · have hBA := eq_of_mem_abs_of_uniqueAbsAt hA huniq hB hEq
        subst B
        simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hcon
        obtain ⟨u, hu, hu_con⟩ := hcon
        exact Or.inl (Or.inr ⟨_, hmem', List.any_eq_true.mpr ⟨u, hperm.mem_iff.mp hu, hu_con⟩⟩)
      · exact Or.inl (Or.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hEq]⟩, hcon⟩)
    · exact Or.inr (Or.inl ⟨id', w, hid', hcon⟩)
    · by_cases hEq : B.absId = A.absId
      · have hBA := eq_of_mem_abs_of_uniqueAbsAt hA huniq hB hEq
        subst B
        simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcon
        obtain ⟨u, hu, hu_con⟩ := hcon
        exact Or.inr (Or.inr ⟨_, hmem', List.any_eq_true.mpr ⟨u, hperm.mem_iff.mp hu, hu_con⟩⟩)
      · exact Or.inr (Or.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hEq]⟩, hcon⟩)
  | @substLoan Ω_a ℓ_new ℓ_old _ hfresh hvalid =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hne_new : ℓ ≠ ℓ_new := fun hEq => hfresh (hEq ▸ hinv.containsLoan)
    have hne_old : ℓ ≠ ℓ_old := by
      intro hEq; subst hEq
      rcases hvalid with ⟨hlm, _⟩ | ⟨hls, _⟩
      · exact hinv.2.1 hlm
      · exact hinv.2.2.1 hls
    have hnofresh_env : ∀ id' w, Ω_a id' = some w → w.containsLoan ℓ_new = Bool.false := by
      intro id' w hid'
      cases hc : w.containsLoan ℓ_new; rfl
      exact False.elim (hfresh (Or.inl ⟨id', w, hid', hc⟩))
    have hnofresh_abs : ∀ B ∈ Ω_a.abs, ∀ w ∈ B.vals, w.containsLoan ℓ_new = Bool.false := by
      intro B hB w hw
      cases hc : w.containsLoan ℓ_new; rfl
      exact False.elim (hfresh (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩))
    let S' : Loan → Prop := fun ℓ' => (S ℓ' ∧ ℓ' ≠ ℓ_new) ∨ (S ℓ_old ∧ ℓ' = ℓ_new)
    have hS'_not : ¬ S' ℓ := by rintro (⟨hs, _⟩ | ⟨_, rfl⟩); exact hS_not hs; exact hne_new rfl
    refine ⟨?_, ?_, ?_, ⟨S', hS'_not, ?_, ?_, ?_⟩⟩
    · rcases hinv.1 with (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩) | (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩)
      · obtain ⟨rbm, _, _, _, _⟩ := Val.substLoan_ext_props hne_old hne_new (hnofresh_env id' w hid') (hS_cl.2.1 id' w hid')
        exact Or.inl (Or.inl ⟨id', w.substLoan ℓ_new ℓ_old, by simp [State.substLoan_apply, hid'], rbm.symm ▸ hcon⟩)
      · simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hcon
        obtain ⟨w, hw, hw_con⟩ := hcon
        obtain ⟨rbm, _, _, _, _⟩ := Val.substLoan_ext_props hne_old hne_new (hnofresh_abs B hB w hw) (hS_cl.2.2 B hB w hw)
        exact Or.inl (Or.inr ⟨B.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hB,
          List.any_eq_true.mpr ⟨w.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hw, rbm.symm ▸ hw_con⟩⟩)
      · obtain ⟨_, rbs, _, _, _⟩ := Val.substLoan_ext_props hne_old hne_new (hnofresh_env id' w hid') (hS_cl.2.1 id' w hid')
        exact Or.inr (Or.inl ⟨id', w.substLoan ℓ_new ℓ_old, by simp [State.substLoan_apply, hid'], rbs.symm ▸ hcon⟩)
      · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcon
        obtain ⟨w, hw, hw_con⟩ := hcon
        obtain ⟨_, rbs, _, _, _⟩ := Val.substLoan_ext_props hne_old hne_new (hnofresh_abs B hB w hw) (hS_cl.2.2 B hB w hw)
        exact Or.inr (Or.inr ⟨B.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hB,
          List.any_eq_true.mpr ⟨w.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hw, rbs.symm ▸ hw_con⟩⟩)
    · rintro (⟨id', w', hid', hcon⟩ | ⟨B', hB', hcon⟩)
      · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hid'
        obtain ⟨w, hid, rfl⟩ := hid'
        obtain ⟨_, _, rlm, _, _⟩ := Val.substLoan_ext_props hne_old hne_new (hnofresh_env id' w hid) (hS_cl.2.1 id' w hid)
        exact hinv.2.1 (Or.inl ⟨id', w, hid, rlm ▸ hcon⟩)
      · simp only [State.substLoan, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        simp only [RegionAbs.containsLoanMut, RegionAbs.substLoan, List.any_eq_true, List.mem_map] at hcon
        obtain ⟨_, ⟨w, hw, rfl⟩, hw_con⟩ := hcon
        obtain ⟨_, _, rlm, _, _⟩ := Val.substLoan_ext_props hne_old hne_new (hnofresh_abs B hB w hw) (hS_cl.2.2 B hB w hw)
        exact hinv.2.1 (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, rlm ▸ hw_con⟩⟩)
    · rintro (⟨id', w', hid', hcon⟩ | ⟨B', hB', hcon⟩)
      · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hid'
        obtain ⟨w, hid, rfl⟩ := hid'
        obtain ⟨_, _, _, rls, _⟩ := Val.substLoan_ext_props hne_old hne_new (hnofresh_env id' w hid) (hS_cl.2.1 id' w hid)
        exact hinv.2.2.1 (Or.inl ⟨id', w, hid, rls ▸ hcon⟩)
      · simp only [State.substLoan, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        simp only [RegionAbs.containsLoanShr, RegionAbs.substLoan, List.any_eq_true, List.mem_map] at hcon
        obtain ⟨_, ⟨w, hw, rfl⟩, hw_con⟩ := hcon
        obtain ⟨_, _, _, rls, _⟩ := Val.substLoan_ext_props hne_old hne_new (hnofresh_abs B hB w hw) (hS_cl.2.2 B hB w hw)
        exact hinv.2.2.1 (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, rls ▸ hw_con⟩⟩)
    · intro x w' ℓ' hx hc'
      change (Ω_a.substLoan ℓ_new ℓ_old) (.var x) = some w' at hx
      rw [State.substLoan_apply] at hx
      obtain ⟨w, hx₀, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨ℓ'', hc'', rfl⟩ := Val.substLoan_containsLoan_inv hc'
      have hne'' : ℓ'' ≠ ℓ_new := fun hEq => by
        subst hEq; rw [hnofresh_env (.var x) w hx₀] at hc''; cases hc''
      have hs'' : S ℓ'' := hS_cl.1 x w ℓ'' hx₀ hc''
      by_cases h₀ : ℓ'' == ℓ_old
      · have hEq₀ : ℓ'' = ℓ_old := eq_of_beq h₀
        subst hEq₀; simp only [beq_self_eq_true, ↓reduceIte]; exact Or.inr ⟨hs'', rfl⟩
      · simp only [h₀, Bool.false_eq_true, ↓reduceIte]; exact Or.inl ⟨hs'', hne''⟩
    · intro id' w' hid'
      change (Ω_a.substLoan ℓ_new ℓ_old) id' = some w' at hid'
      rw [State.substLoan_apply] at hid'
      obtain ⟨w, hid₀, rfl⟩ := Option.map_eq_some_iff.mp hid'
      exact (Val.substLoan_ext_props hne_old hne_new (hnofresh_env id' w hid₀) (hS_cl.2.1 id' w hid₀)).2.2.2.2
    · intro B' hB' w' hw'
      simp only [State.substLoan, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      simp only [RegionAbs.substLoan, List.mem_map] at hw'
      obtain ⟨w, hw, rfl⟩ := hw'
      exact (Val.substLoan_ext_props hne_old hne_new (hnofresh_abs B hB w hw) (hS_cl.2.2 B hB w hw)).2.2.2.2
  | @botCongr Ω_a Ω_b h τ₁ τ₂ _ hlook hupd _ huniq =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    exact ExtBorrowInv.of_update_preserve hinv ⟨hS_not, hS_cl⟩ hS_not huniq hlook hupd trivial
      (fun _ _ => Iff.rfl) (fun _ _ hc => by simp [Val.containsLoan] at hc) rfl rfl
      (fun hc => by simp [Val.containsBorrowMut] at hc)
      (fun hc => by simp [Val.containsBorrowShrRes] at hc)
  | @borrowCongr Ω_a Ω_b h ℓ₀ τ₁ τ₂ v₁ v₂ _ hv hlook hupd _ huniq =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hlook' := State.lookup_of_update hupd
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ExtBorrowInv.of_update_preserve hinv ⟨hS_not, hS_cl⟩ hS_not huniq hlook hupd trivial
        (fun _ _ => Iff.rfl) (fun h₁ ℓ' hc => h₁ ℓ' hc) rfl rfl
        (fun hc => by simp [Val.containsBorrowMut] at hc)
        (fun hc => Or.inr (State.containsBorrowShrRes_of_lookup_val hlook' hc))
    · exact ExtBorrowInv.of_update_preserve hinv ⟨hS_not, hS_cl⟩ hS_not huniq hlook hupd trivial
        (fun _ _ => Iff.rfl) (fun h₁ ℓ' hc => h₁ ℓ' hc) rfl rfl
        (fun hc => by simp [Val.containsBorrowMut] at hc)
        (fun hc => Or.inr (State.containsBorrowShrRes_of_lookup_val hlook' hc))

theorem ExtBorrowInv.of_stateRelEnv {ℓ : Loan} {S₁ S₂ : EnvState}
    (hrel : StateRelEnv S₁ S₂) (hinv : ExtBorrowInv ℓ S₁.Ω) :
    ExtBorrowInv ℓ S₂.Ω :=
  let ⟨_, h'⟩ := hrel.exists_hllc (.val (.lit .unit))
  hinv.of_stateRelHLLC h'

theorem Val.canEndMutBor_of_lookup' {v u : Val} {vh : ValHole}
    (hvalid : v.canEndMutBor = Bool.true) (hlook : v.lookup vh = some u) :
    u.canEndMutBor = Bool.true := by
  induction vh generalizing u with
  | here => simp [Val.lookup] at hlook; subst hlook; exact hvalid
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> (split at hlook <;> try contradiction)
    · rename_i a b hp; cases hlook; exact ((Bool.and_eq_true _ _).mp (ih hp)).1
    · rename_i a b hp; cases hlook; exact ((Bool.and_eq_true _ _).mp (ih hp)).2
    · rename_i a _ hp; cases hlook; have ih' := ih hp; exact ih'
    · rename_i a _ hp; cases hlook; have ih' := ih hp; exact ih'
    · rename_i _ a hp; cases hlook; have ih' := ih hp; exact ih'
    · rename_i _ a hp; have hc := ih hp; simp [Val.canEndMutBor] at hc

theorem Val.lookup_prepend_none_of_loanMut {ℓ₀ : Loan} {τ : Ty} (δ₀ : ValStep) (vh' : ValHole) :
    (Val.loanMut ℓ₀ τ).lookup (Hole.ValHole.prepend δ₀ vh') = none := by
  induction vh' with
  | here => cases δ₀ <;> rfl
  | step vh' δ ih => cases δ <;> simp [Hole.ValHole.prepend, Val.lookup, ih]

theorem Val.lookup_prepend_none_of_borrowRes {ℓ₀ : Loan} {τ : Ty} (δ₀ : ValStep) (vh' : ValHole) :
    (Val.borrowRes ℓ₀ τ).lookup (Hole.ValHole.prepend δ₀ vh') = none := by
  induction vh' with
  | here => cases δ₀ <;> rfl
  | step vh' δ ih => cases δ <;> simp [Hole.ValHole.prepend, Val.lookup, ih]

theorem Hole.disjoint_of_endMutBorrow {Ω : State} {h_loan h_borrow : Hole} {ℓ₀ : Loan} {τ : Ty} {v : Val}
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ₀ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ₀ v))
    (hvalid : v.canEndMutBor = Bool.true) :
    h_borrow.Disjoint h_loan := by
  refine ⟨?_, ?_⟩
  · intro hp
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hbor vh] at hloan
    have hc := Val.canEndMutBor_of_lookup' (by simp [Val.canEndMutBor, hvalid]) hloan
    simp [Val.canEndMutBor] at hc
  · intro hp
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hloan vh] at hbor
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hbor
    · rw [Val.lookup_prepend_none_of_loanMut] at hbor; cases hbor

theorem Hole.disjoint_of_activateReserved {Ω : State} {h_loan h_borrow : Hole} {ℓ₀ : Loan} {τ_b : Ty} {v : Val}
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ₀ τ_b))
    (hvalid : v.canEndMutBor = Bool.true) :
    h_borrow.Disjoint h_loan := by
  refine ⟨?_, ?_⟩
  · intro hp
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hbor vh] at hloan
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hloan
    · rw [Val.lookup_prepend_none_of_borrowRes] at hloan; cases hloan
  · intro hp
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · rw [Hole.append_here, hloan] at hbor; cases hbor
    · rw [Hole.append_prepend] at hbor
      cases δ₀ with
      | loanShr =>
        have hstep : Ω.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
        rw [State.lookup_append hstep vh'] at hbor
        have hc := Val.canEndMutBor_of_lookup' hvalid hbor
        simp [Val.canEndMutBor] at hc
      | fst => rw [State.lookup_append_none (by simp [State.lookup, hloan]) vh'] at hbor; cases hbor
      | snd => rw [State.lookup_append_none (by simp [State.lookup, hloan]) vh'] at hbor; cases hbor
      | left => rw [State.lookup_append_none (by simp [State.lookup, hloan]) vh'] at hbor; cases hbor
      | right => rw [State.lookup_append_none (by simp [State.lookup, hloan]) vh'] at hbor; cases hbor
      | borrowMut => rw [State.lookup_append_none (by simp [State.lookup, hloan]) vh'] at hbor; cases hbor

theorem ReleaseAbsValsHLLC.ext_preserve {ℓ : Loan} {S : Loan → Prop} {Ω₀ Ω₁ : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω₀ vs Ω₁ pairs shrPairs)
    (hbor : (Ω₀.containsBorrowMut ℓ ∨ ∃ w ∈ vs, w.containsBorrowMut ℓ = Bool.true) ∨
            (Ω₀.containsBorrowShrRes ℓ ∨ ∃ w ∈ vs, w.containsBorrowShrRes ℓ = Bool.true))
    (hnlm : ¬ Ω₀.containsLoanMut ℓ)
    (hnls : ¬ Ω₀.containsLoanShr ℓ)
    (hvs_nl : ∀ w ∈ vs, w.containsLoanMut ℓ = Bool.false ∧ w.containsLoanShr ℓ = Bool.false)
    (hS_not : ¬ S ℓ)
    (hcl : Ω₀.ClosedFor S) :
    ExtBorrowInv ℓ Ω₁ := by
  induction hrel with
  | nil _ =>
    refine ⟨?_, hnlm, hnls, ⟨S, hS_not, hcl⟩⟩
    rcases hbor with (h | ⟨_, hm, _⟩) | (h | ⟨_, hm, _⟩)
    · exact Or.inl h
    · cases hm
    · exact Or.inr h
    · cases hm
  | @plain _ _ v rest _ _ hplain _ ih =>
    have hno := Val.containsLoan_eq_false_of_hasNoLoansOrBorrows hplain
    have hv_nbm := Val.containsBorrowMut_eq_false_of_containsLoan_false (hno ℓ)
    have hv_nbs := Val.containsBorrowShrRes_eq_false_of_containsLoan_false (hno ℓ)
    apply ih _ hnlm hnls (fun w hw => hvs_nl w (List.mem_cons_of_mem _ hw)) hcl
    rcases hbor with (h | ⟨w, hw, hc⟩) | (h | ⟨w, hw, hc⟩)
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp hw with rfl | hw
      · rw [hv_nbm] at hc; cases hc
      · exact Or.inl (Or.inr ⟨w, hw, hc⟩)
    · exact Or.inr (Or.inl h)
    · rcases List.mem_cons.mp hw with rfl | hw
      · rw [hv_nbs] at hc; cases hc
      · exact Or.inr (Or.inr ⟨w, hw, hc⟩)
  | @sharedBorrow Ω_a _ ℓ₀ τ rest u _ _ hfresh _ ih =>
    obtain ⟨hbm_set, hbs_set⟩ := State.set_borrows_of_none (w := .borrowShr ℓ₀ τ) (ℓ := ℓ) hfresh
    apply ih _ (State.set_not_containsLoanMut hnlm rfl) (State.set_not_containsLoanShr hnls rfl)
      (fun w hw => hvs_nl w (List.mem_cons_of_mem _ hw)) (hcl.set_unnamed trivial)
    rcases hbor with (h | ⟨w, hw, hc⟩) | (h | ⟨w, hw, hc⟩)
    · exact Or.inl (Or.inl (hbm_set h))
    · rcases List.mem_cons.mp hw with rfl | hw
      · simp [Val.containsBorrowMut] at hc
      · exact Or.inl (Or.inr ⟨w, hw, hc⟩)
    · exact Or.inr (Or.inl (hbs_set h))
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inl (Or.inl ⟨.unnamed u, .borrowShr ℓ₀ τ, by simp, hc⟩))
      · exact Or.inr (Or.inr ⟨w, hw, hc⟩)
  | @mutBorrow Ω_a _ ℓ₀ v' rest u σ τ _ _ hfreshAnon _ _ _ _ hv' ih =>
    have hno := Val.containsLoan_eq_false_of_hasNoLoansOrBorrows
      (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv')
    have hv'_nbm := Val.containsBorrowMut_eq_false_of_containsLoan_false (hno ℓ)
    have hv'_nbs := Val.containsBorrowShrRes_eq_false_of_containsLoan_false (hno ℓ)
    obtain ⟨hbm_set, hbs_set⟩ := State.set_borrows_of_none (w := .borrowMut ℓ₀ (.sym σ τ)) (ℓ := ℓ) hfreshAnon
    have hbm_cl : (Val.borrowMut ℓ₀ (.sym σ τ)).closedUnder S :=
      ⟨fun _ _ hc => by simp [Val.containsLoan] at hc, trivial⟩
    apply ih _ (State.set_not_containsLoanMut hnlm rfl) (State.set_not_containsLoanShr hnls rfl)
      (fun w hw => hvs_nl w (List.mem_cons_of_mem _ hw)) (hcl.set_unnamed hbm_cl)
    rcases hbor with (h | ⟨w, hw, hc⟩) | (h | ⟨w, hw, hc⟩)
    · exact Or.inl (Or.inl (hbm_set h))
    · rcases List.mem_cons.mp hw with rfl | hw
      · simp only [Val.containsBorrowMut, hv'_nbm, Bool.or_false] at hc
        exact Or.inl (Or.inl (Or.inl ⟨.unnamed u, .borrowMut ℓ₀ (.sym σ τ), by simp,
          by simp [Val.containsBorrowMut, hc]⟩))
      · exact Or.inl (Or.inr ⟨w, hw, hc⟩)
    · exact Or.inr (Or.inl (hbs_set h))
    · rcases List.mem_cons.mp hw with rfl | hw
      · simp [Val.containsBorrowShrRes, hv'_nbs] at hc
      · exact Or.inr (Or.inr ⟨w, hw, hc⟩)

theorem ExtBorrowInv.of_reorgHLLCM {m : SymMode} {ℓ : Loan} {Ω₁ Ω₂ : State} {k e : HLLC.Expr}
    (hreorg : ReorgHLLCM m Ω₁ Ω₂ k e) (hinv : ExtBorrowInv ℓ Ω₁) :
    ExtBorrowInv ℓ Ω₂ := by
  induction hreorg with
  | none => exact hinv
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hinv)
  | @endMutBorrow Ω_a Ω_mid Ω_b h_loan h_borrow ℓ₀ τ v _ hloan hbor _ hnotInAbs hvalid hupd₁ hupd₂ _ _ huniq _ =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hne₀ : ℓ ≠ ℓ₀ := fun hEq =>
      hinv.2.1 (State.containsLoanMut_of_lookup_val hloan (by simp [Val.containsLoanMut, hEq]))
    have hdisj := Hole.disjoint_of_endMutBorrow hloan hbor hvalid
    have hloan_mid : Ω_mid.lookup h_loan = some (.loanMut ℓ₀ τ) :=
      (State.lookup_of_update_disjoint hdisj hupd₁).trans hloan
    have hbor_uniq : h_borrow.UniqueAbsIn Ω_a := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
    have hloan_uniq : h_loan.UniqueAbsIn Ω_mid := huniq.of_update hupd₁
    obtain ⟨himp₀, hv_cl⟩ := hS_cl.lookup_closedUnder hbor
    have hcl_mid : Ω_mid.ClosedFor S :=
      hS_cl.of_update hbor hupd₁ trivial (fun _ _ => Iff.rfl) (fun _ _ hc => by simp [Val.containsLoan] at hc)
    have hcl_b : Ω_b.ClosedFor S :=
      hcl_mid.of_update hloan_mid hupd₂ hv_cl (fun _ _ => Iff.rfl)
        (fun hl ℓ' hc => himp₀ (hl ℓ₀ (beq_self_eq_true ℓ₀)) ℓ' hc)
    have hv_nlm : v.containsLoanMut ℓ = Bool.false := by
      cases hc : v.containsLoanMut ℓ; rfl
      exact False.elim (hinv.2.1 (State.containsLoanMut_of_lookup_val hbor (by simp [Val.containsLoanMut, hc])))
    have hv_nls : v.containsLoanShr ℓ = Bool.false := by
      cases hc : v.containsLoanShr ℓ; rfl
      exact False.elim (hinv.2.2.1 (State.containsLoanShr_of_lookup_val hbor (by simp [Val.containsLoanShr, hc])))
    have hlook_b := State.lookup_of_update hupd₂
    obtain ⟨hbm₁, hbs₁⟩ := State.update_borrows_of_uniqueAbsIn ℓ hbor_uniq hbor hupd₁
    obtain ⟨hbm₂, hbs₂⟩ := State.update_borrows_of_uniqueAbsIn ℓ hloan_uniq hloan_mid hupd₂
    refine ⟨?_,
      State.update_not_containsLoanMut (State.update_not_containsLoanMut hinv.2.1 rfl hupd₁) hv_nlm hupd₂,
      State.update_not_containsLoanShr (State.update_not_containsLoanShr hinv.2.2.1 rfl hupd₁) hv_nls hupd₂,
      ⟨S, hS_not, hcl_b⟩⟩
    rcases hinv.1 with hbm | hbs
    · rcases hbm₁ hbm with hv_bm | hmid_bm
      · simp only [Val.containsBorrowMut, beq_false_of_ne hne₀, Bool.false_or] at hv_bm
        exact Or.inl (State.containsBorrowMut_of_lookup_val hlook_b hv_bm)
      · rcases hbm₂ hmid_bm with hlm_bm | hb_bm
        · simp [Val.containsBorrowMut] at hlm_bm
        · exact Or.inl hb_bm
    · rcases hbs₁ hbs with hv_bs | hmid_bs
      · exact Or.inr (State.containsBorrowShrRes_of_lookup_val hlook_b hv_bs)
      · rcases hbs₂ hmid_bs with hlm_bs | hb_bs
        · simp [Val.containsBorrowShrRes] at hlm_bs
        · exact Or.inr hb_bs
  | @endSharedReservedBorrow Ω_a Ω_b h h_loan ℓ₀ v v' _ hlook hv _ hnotInAbs hloan hupd =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hne₀ : ℓ ≠ ℓ₀ := fun hEq =>
      hinv.2.2.1 (State.containsLoanShr_of_lookup_val hloan (by simp [Val.containsLoanShr, hEq]))
    have huniq : h.UniqueAbsIn Ω_a := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
    exact ExtBorrowInv.of_update_preserve hinv ⟨hS_not, hS_cl⟩ hS_not huniq hlook hupd trivial
      (fun _ _ => Iff.rfl) (fun _ _ hc => by simp [Val.containsLoan] at hc) rfl rfl
      (fun hc => by rcases hv with ⟨_, rfl | rfl⟩ <;> simp [Val.containsBorrowMut] at hc)
      (fun hc => by rcases hv with ⟨_, rfl | rfl⟩ <;> simp [Val.containsBorrowShrRes, beq_false_of_ne hne₀] at hc)
  | @endSharedLoan Ω_a Ω_b h ℓ₀ v _ hlook _ hupd _ huniq =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    obtain ⟨_, hv_cl⟩ := hS_cl.lookup_closedUnder hlook
    have hv_nlm : v.containsLoanMut ℓ = Bool.false := by
      cases hc : v.containsLoanMut ℓ; rfl
      exact False.elim (hinv.2.1 (State.containsLoanMut_of_lookup_val hlook (by simp [Val.containsLoanMut, hc])))
    have hv_nls : v.containsLoanShr ℓ = Bool.false := by
      cases hc : v.containsLoanShr ℓ; rfl
      exact False.elim (hinv.2.2.1 (State.containsLoanShr_of_lookup_val hlook (by simp [Val.containsLoanShr, hc])))
    have hlook' := State.lookup_of_update hupd
    exact ExtBorrowInv.of_update_preserve hinv ⟨hS_not, hS_cl⟩ hS_not huniq hlook hupd hv_cl
      (fun _ _ => Iff.rfl) (fun hls ℓ' hc => hls ℓ' (by simp [Val.containsLoan, hc]))
      hv_nlm hv_nls
      (fun hc => Or.inl (State.containsBorrowMut_of_lookup_val hlook' hc))
      (fun hc => Or.inr (State.containsBorrowShrRes_of_lookup_val hlook' hc))
  | @activateReserved Ω_a _ _ Ω₃ Ω_b h_loan h_borrow ℓ₀ τ τ_b v _ hloan hbor hloanNotAbs hborNotAbs hvalid _ _ _ _ hupd₁ hupd₂ _ _ =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hne₀ : ℓ ≠ ℓ₀ := fun hEq =>
      hinv.2.2.1 (State.containsLoanShr_of_lookup_val hloan (by simp [Val.containsLoanShr, hEq]))
    have hdisj := Hole.disjoint_of_activateReserved hloan hbor hvalid
    have hloan₃ : Ω₃.lookup h_loan = some (.loanShr ℓ₀ v) :=
      (State.lookup_of_update_disjoint hdisj hupd₁).trans hloan
    have hbor_b : Ω_b.lookup h_borrow = some (.borrowMut ℓ₀ v) :=
      (State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd₂).trans (State.lookup_of_update hupd₁)
    have hbor_uniq : h_borrow.UniqueAbsIn Ω_a := Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs
    have hloan_uniq : h_loan.UniqueAbsIn Ω₃ := (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs).of_update hupd₁
    obtain ⟨himp₀, hv_cl⟩ := hS_cl.lookup_closedUnder hloan
    have hbm_cl : (Val.borrowMut ℓ₀ v).closedUnder S := ⟨himp₀, hv_cl⟩
    have hcl₃ : Ω₃.ClosedFor S :=
      hS_cl.of_update hbor hupd₁ hbm_cl (fun _ _ => Iff.rfl)
        (fun hbr ℓ' hc => by
          have hs₀ : S ℓ₀ := hbr ℓ₀ (beq_self_eq_true ℓ₀)
          simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
          exact hc.elim (fun hEq => hEq ▸ hs₀) (himp₀ hs₀ ℓ'))
    have hcl_b : Ω_b.ClosedFor S :=
      hcl₃.of_update hloan₃ hupd₂ trivial (fun _ _ => Iff.rfl)
        (fun hls ℓ' hc => (eq_of_beq hc) ▸ hls ℓ₀ (by simp [Val.containsLoan]))
    have hv_nlm : (Val.borrowMut ℓ₀ v).containsLoanMut ℓ = Bool.false := by
      cases hc : v.containsLoanMut ℓ; simp [Val.containsLoanMut, hc]
      exact False.elim (hinv.2.1 (State.containsLoanMut_of_lookup_val hloan (by simp [Val.containsLoanMut, hc])))
    have hv_nls : (Val.borrowMut ℓ₀ v).containsLoanShr ℓ = Bool.false := by
      cases hc : v.containsLoanShr ℓ; simp [Val.containsLoanShr, hc]
      exact False.elim (hinv.2.2.1 (State.containsLoanShr_of_lookup_val hloan (by simp [Val.containsLoanShr, hc])))
    obtain ⟨hbm₁, hbs₁⟩ := State.update_borrows_of_uniqueAbsIn ℓ hbor_uniq hbor hupd₁
    obtain ⟨hbm₂, hbs₂⟩ := State.update_borrows_of_uniqueAbsIn ℓ hloan_uniq hloan₃ hupd₂
    refine ⟨?_,
      State.update_not_containsLoanMut
        (State.update_not_containsLoanMut hinv.2.1 hv_nlm hupd₁)
        (by simp [Val.containsLoanMut, beq_false_of_ne hne₀]) hupd₂,
      State.update_not_containsLoanShr
        (State.update_not_containsLoanShr hinv.2.2.1 hv_nls hupd₁) rfl hupd₂,
      ⟨S, hS_not, hcl_b⟩⟩
    rcases hinv.1 with hbm | hbs
    · rcases hbm₁ hbm with hbr_bm | h₃_bm
      · simp [Val.containsBorrowMut] at hbr_bm
      · rcases hbm₂ h₃_bm with hls_bm | hb_bm
        · simp only [Val.containsBorrowMut] at hls_bm
          exact Or.inl (State.containsBorrowMut_of_lookup_val hbor_b (by simp [Val.containsBorrowMut, hls_bm]))
        · exact Or.inl hb_bm
    · rcases hbs₁ hbs with hbr_bs | h₃_bs
      · simp [Val.containsBorrowShrRes, beq_false_of_ne hne₀] at hbr_bs
      · rcases hbs₂ h₃_bs with hls_bs | hb_bs
        · exact Or.inr (State.containsBorrowShrRes_of_lookup_val hbor_b hls_bs)
        · exact Or.inr hb_bs
  | @expandPair Ω_a Ω_b h σ σ₀ σ₁ τ₀ τ₁ _ _ hlook _ _ _ hupd huniq =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    exact ExtBorrowInv.of_update_preserve hinv ⟨hS_not, hS_cl⟩ hS_not huniq hlook hupd ⟨trivial, trivial⟩
      (fun _ _ => Iff.rfl) (fun _ _ hc => by simp [Val.containsLoan] at hc) rfl rfl
      (fun hc => by simp [Val.containsBorrowMut] at hc)
      (fun hc => by simp [Val.containsBorrowShrRes] at hc)
  | @endAbstraction Ω_a Ω_b A _ _ _ _ _ hA hrel _ huniq =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hmemA : A ∈ Ω_a.abs := List.mem_of_find?_eq_some hA
    apply hrel.ext_preserve _ (State.removeAbs_not_containsLoanMut hinv.2.1)
      (State.removeAbs_not_containsLoanShr hinv.2.2.1) _ hS_not hS_cl.removeAbs
    · rcases hinv.1 with (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩) | (⟨id', w, hid', hcon⟩ | ⟨B, hB, hcon⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨id', w, hid', hcon⟩))
      · by_cases hEq : B.absId = A.absId
        · have hBA := eq_of_mem_abs_of_uniqueAbsAt hA huniq hB hEq
          subst B; exact Or.inl (Or.inr (List.any_eq_true.mp hcon))
        · exact Or.inl (Or.inl (Or.inr ⟨B, by simp [State.removeAbs, hB, hEq], hcon⟩))
      · exact Or.inr (Or.inl (Or.inl ⟨id', w, hid', hcon⟩))
      · by_cases hEq : B.absId = A.absId
        · have hBA := eq_of_mem_abs_of_uniqueAbsAt hA huniq hB hEq
          subst B; exact Or.inr (Or.inr (List.any_eq_true.mp hcon))
        · exact Or.inr (Or.inl (Or.inr ⟨B, by simp [State.removeAbs, hB, hEq], hcon⟩))
    · intro w hw
      refine ⟨?_, ?_⟩
      · cases hc : w.containsLoanMut ℓ; rfl
        exact False.elim (hinv.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩))
      · cases hc : w.containsLoanShr ℓ; rfl
        exact False.elim (hinv.2.2.1 (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩))

abbrev ExtBorrowInv.of_reorgHLLC {ℓ : Loan} {Ω₁ Ω₂ : State} {k e : HLLC.Expr}
    (hreorg : ReorgHLLC Ω₁ Ω₂ k e) (hinv : ExtBorrowInv ℓ Ω₁) :
    ExtBorrowInv ℓ Ω₂ :=
  hinv.of_reorgHLLCM hreorg

theorem ExtBorrowInv.of_reorgEnv {m : SymMode} {ℓ : Loan} {S₁ S₂ : EnvState}
    (hreorg : ReorgEnv m S₁ S₂) (hinv : ExtBorrowInv ℓ S₁.Ω) :
    ExtBorrowInv ℓ S₂.Ω :=
  let ⟨_, h'⟩ := hreorg.exists_hllc (.val (.lit .unit))
  hinv.of_reorgHLLCM h'

theorem CopyVal.ext_props {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') :
    (∀ ℓ', v'.containsLoan ℓ' = Bool.true → v.containsLoan ℓ' = Bool.true) ∧
    (∀ S : Loan → Prop, v'.closedUnder S) := by
  induction hcopy with
  | scalar _ | sharedBorrow _ => exact ⟨fun _ h => h, fun _ => trivial⟩
  | sym _ _ => exact ⟨fun _ h => by simp [Val.containsLoan] at h, fun _ => trivial⟩
  | sharedLoan _ ih =>
    exact ⟨fun ℓ' h => by simp [Val.containsLoan, ih.1 ℓ' h], ih.2⟩
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ =>
    exact ⟨fun ℓ' h => by
      simp only [Val.containsLoan, Bool.or_eq_true] at h ⊢
      exact h.imp (ih₀.1 ℓ') (ih₁.1 ℓ'),
      fun S => ⟨ih₀.2 S, ih₁.2 S⟩⟩

theorem ExtBorrowInv.of_evalOp_closed {m : SymMode} {ℓ : Loan} {S : Loan → Prop}
    {Ω₁ Ω₂ : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₁ op v Ω₂)
    (hinv : ExtBorrowInv ℓ Ω₁)
    (hS_not : ¬ S ℓ) (hS_cl : Ω₁.ClosedFor S) :
    ExtBorrowInv ℓ Ω₂ ∧ Ω₂.ClosedFor S ∧
    (∀ ℓ', v.containsLoan ℓ' = Bool.true → S ℓ') ∧ v.closedUnder S := by
  induction heval with
  | @move Ω_a Ω_b p h w hres hlook _ hupd _ =>
    have huniq : h.UniqueAbsIn Ω_a :=
      Hole.uniqueAbsIn_of_insideAbs_false (ResolvePlace.not_insideAbs_of_ne_imm (by decide) hres)
    have hw_S : ∀ ℓ', w.containsLoan ℓ' = Bool.true → S ℓ' :=
      fun _ hc => hS_cl.resolvePlace_loans hres hlook hc
    have hw_nloan : w.containsLoan ℓ = Bool.false := by
      cases hc : w.containsLoan ℓ; rfl; exact False.elim (hS_not (hw_S ℓ hc))
    have hcl_b : Ω_b.ClosedFor S :=
      hS_cl.of_update hlook hupd trivial (fun _ _ => Iff.rfl) (fun _ _ hc => by simp [Val.containsLoan] at hc)
    exact ⟨ExtBorrowInv.of_update_preserve hinv ⟨hS_not, hS_cl⟩ hS_not huniq hlook hupd trivial
      (fun _ _ => Iff.rfl) (fun _ _ hc => by simp [Val.containsLoan] at hc) rfl rfl
      (fun hc => by rw [Val.containsBorrowMut_eq_false_of_containsLoan_false hw_nloan] at hc; cases hc)
      (fun hc => by rw [Val.containsBorrowShrRes_eq_false_of_containsLoan_false hw_nloan] at hc; cases hc),
      hcl_b, hw_S, hS_cl.lookup_closedUnder hlook⟩
  | @copy Ω_a p u v' hread hcopy =>
    cases hread with
    | mk hres hlook _ =>
      obtain ⟨hc_l, hc_cl⟩ := hcopy.ext_props
      exact ⟨hinv, hS_cl, fun ℓ' hc => hS_cl.resolvePlace_loans hres hlook (hc_l ℓ' hc), hc_cl S⟩
  | const _ =>
    exact ⟨hinv, hS_cl, fun _ hc => by simp [Val.containsLoan] at hc, trivial⟩
  | sumLeft _ ih | sumRight _ ih =>
    exact ih hinv hS_cl
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨hinv₁, hcl₁, hv₀_S, hv₀_cl⟩ := ih₀ hinv hS_cl
    obtain ⟨hinv₂, hcl₂, hv₁_S, hv₁_cl⟩ := ih₁ hinv₁ hcl₁
    exact ⟨hinv₂, hcl₂,
      fun ℓ' hc => by
        simp only [Val.containsLoan, Bool.or_eq_true] at hc
        exact hc.elim (hv₀_S ℓ') (hv₁_S ℓ'),
      ⟨hv₀_cl, hv₁_cl⟩⟩

theorem ExtBorrowInv.of_evalOp {m : SymMode} {ℓ : Loan} {Ω₁ Ω₂ : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₁ op v Ω₂) (hinv : ExtBorrowInv ℓ Ω₁) :
    ExtBorrowInv ℓ Ω₂ := by
  obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
  exact (ExtBorrowInv.of_evalOp_closed heval hinv hS_not hS_cl).1

theorem ExtBorrowInv.of_evalArgs_closed {m : SymMode} {ℓ : Loan} {S : Loan → Prop}
    {Ω₁ Ω₂ : State} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω₁ ops vs Ω₂)
    (hinv : ExtBorrowInv ℓ Ω₁)
    (hS_not : ¬ S ℓ) (hS_cl : Ω₁.ClosedFor S) :
    ExtBorrowInv ℓ Ω₂ ∧ Ω₂.ClosedFor S ∧
    (∀ w ∈ vs, (∀ ℓ', w.containsLoan ℓ' = Bool.true → S ℓ') ∧ w.closedUnder S) := by
  induction hargs with
  | nil _ => exact ⟨hinv, hS_cl, fun _ h => nomatch h⟩
  | cons hhead _ ih =>
    obtain ⟨hinv₁, hcl₁, hv_S, hv_cl⟩ := ExtBorrowInv.of_evalOp_closed hhead hinv hS_not hS_cl
    obtain ⟨hinv₂, hcl₂, hvs⟩ := ih hinv₁ hcl₁
    refine ⟨hinv₂, hcl₂, fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨hv_S, hv_cl⟩
    · exact hvs w hw

theorem ExtBorrowInv.of_evalArgs {m : SymMode} {ℓ : Loan}
    {Ω₁ Ω₂ : State} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω₁ ops vs Ω₂) (hinv : ExtBorrowInv ℓ Ω₁) :
    ExtBorrowInv ℓ Ω₂ := by
  obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
  exact (ExtBorrowInv.of_evalArgs_closed hargs hinv hS_not hS_cl).1

theorem ExtBorrowInv.of_evalRval_closed {m : SymMode} {ℓ : Loan}
    {Ω₁ Ω₂ : State} {rv : Rval} {v : Val}
    (hrv : EvalRval m Ω₁ rv v Ω₂) (hinv : ExtBorrowInv ℓ Ω₁) :
    ExtBorrowInv ℓ Ω₂ ∧
    ∃ S' : Loan → Prop, ¬ S' ℓ ∧ Ω₂.ClosedFor S' ∧
      (∀ ℓ', v.containsLoan ℓ' = Bool.true → S' ℓ') ∧ v.closedUnder S' := by
  obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
  cases hrv with
  | op heval =>
    obtain ⟨hinv₂, hcl₂, hv_S, hv_cl⟩ := ExtBorrowInv.of_evalOp_closed heval hinv hS_not hS_cl
    exact ⟨hinv₂, S, hS_not, hcl₂, hv_S, hv_cl⟩
  | @mutBorrow _ p h v₀ ℓ₀ τ hres hlook _ hfresh hupd _ =>
    have huniq : h.UniqueAbsIn Ω₁ :=
      Hole.uniqueAbsIn_of_insideAbs_false (ResolvePlace.not_insideAbs_of_ne_imm (by decide) hres)
    have hne₀ : ℓ ≠ ℓ₀ := fun hEq => hfresh (hEq ▸ hinv.containsLoan)
    have hv₀_S : ∀ ℓ', v₀.containsLoan ℓ' = Bool.true → S ℓ' :=
      fun _ hc => hS_cl.resolvePlace_loans hres hlook hc
    have hv₀_nloan : v₀.containsLoan ℓ = Bool.false := by
      cases hc : v₀.containsLoan ℓ; rfl; exact False.elim (hS_not (hv₀_S ℓ hc))
    let S₀ : Loan → Prop := fun ℓ' => S ℓ' ∧ Ω₁.containsLoan ℓ'
    have hcl₀ : Ω₁.ClosedFor S₀ := hS_cl.congr (fun _ hc => ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩)
    let S' : Loan → Prop := fun ℓ' => S₀ ℓ' ∨ ℓ' = ℓ₀
    have hS'_not : ¬ S' ℓ := by rintro (⟨hs, _⟩ | rfl); exact hS_not hs; exact hne₀ rfl
    have hagree : ∀ ℓ', Ω₁.containsLoan ℓ' → (S' ℓ' ↔ S₀ ℓ') := by
      intro ℓ' hc
      constructor
      · rintro (hs | rfl); exact hs; exact False.elim (hfresh hc)
      · exact Or.inl
    have hcl₂ : Ω₂.ClosedFor S' :=
      hcl₀.of_update hlook hupd trivial hagree (fun _ _ hc => Or.inr (eq_of_beq hc))
    have hv₀_S' : ∀ ℓ', v₀.containsLoan ℓ' = Bool.true → S' ℓ' :=
      fun ℓ' hc => Or.inl ⟨hv₀_S ℓ' hc, State.containsLoan_of_lookup_val hlook hc⟩
    have hv₀_cl' : v₀.closedUnder S' :=
      Val.closedUnder_congr (fun ℓ' hc => hagree ℓ' (State.containsLoan_of_lookup_val hlook hc))
        (hcl₀.lookup_closedUnder hlook)
    exact ⟨ExtBorrowInv.of_update_preserve hinv ⟨fun h => hS_not h.1, hcl₀⟩ hS'_not huniq hlook hupd trivial
      hagree (fun _ _ hc => Or.inr (eq_of_beq hc))
      (by simp [Val.containsLoanMut, beq_false_of_ne hne₀]) rfl
      (fun hc => by rw [Val.containsBorrowMut_eq_false_of_containsLoan_false hv₀_nloan] at hc; cases hc)
      (fun hc => by rw [Val.containsBorrowShrRes_eq_false_of_containsLoan_false hv₀_nloan] at hc; cases hc),
      S', hS'_not, hcl₂,
      fun ℓ' hc => by
        simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
        exact hc.elim Or.inr (hv₀_S' ℓ'),
      ⟨fun _ => hv₀_S', hv₀_cl'⟩⟩
  | @sharedBorrow _ p h v₀ v' ℓ₀ hres hlook _ hloan hupd huniq =>
    have hv₀_S : ∀ ℓ', v₀.containsLoan ℓ' = Bool.true → S ℓ' :=
      fun _ hc => hS_cl.resolvePlace_loans hres hlook hc
    rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨_, hfresh, rfl⟩
    · have hs₀ : S ℓ₀ := hv₀_S ℓ₀ (by simp [Val.containsLoan])
      have hv₀_cl : (Val.loanShr ℓ₀ v'').closedUnder S := hS_cl.lookup_closedUnder hlook
      have hv₀_nlm : (Val.loanShr ℓ₀ v'').containsLoanMut ℓ = Bool.false := by
        cases hc : (Val.loanShr ℓ₀ v'').containsLoanMut ℓ; rfl
        exact False.elim (hinv.2.1 (State.containsLoanMut_of_lookup_val hlook hc))
      have hv₀_nls : (Val.loanShr ℓ₀ v'').containsLoanShr ℓ = Bool.false := by
        cases hc : (Val.loanShr ℓ₀ v'').containsLoanShr ℓ; rfl
        exact False.elim (hinv.2.2.1 (State.containsLoanShr_of_lookup_val hlook hc))
      have hlook' := State.lookup_of_update hupd
      exact ⟨ExtBorrowInv.of_update_preserve hinv ⟨hS_not, hS_cl⟩ hS_not huniq hlook hupd hv₀_cl
        (fun _ _ => Iff.rfl) id hv₀_nlm hv₀_nls
        (fun hc => Or.inl (State.containsBorrowMut_of_lookup_val hlook' hc))
        (fun hc => Or.inr (State.containsBorrowShrRes_of_lookup_val hlook' hc)),
        S, hS_not, hS_cl.of_update hlook hupd hv₀_cl (fun _ _ => Iff.rfl) id,
        fun ℓ' hc => (eq_of_beq hc) ▸ hs₀, trivial⟩
    · have hne₀ : ℓ ≠ ℓ₀ := fun hEq => hfresh (hEq ▸ hinv.containsLoan)
      let S₀ : Loan → Prop := fun ℓ' => S ℓ' ∧ Ω₁.containsLoan ℓ'
      have hcl₀ : Ω₁.ClosedFor S₀ := hS_cl.congr (fun _ hc => ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩)
      let S' : Loan → Prop := fun ℓ' => S₀ ℓ' ∨ ℓ' = ℓ₀
      have hS'_not : ¬ S' ℓ := by rintro (⟨hs, _⟩ | rfl); exact hS_not hs; exact hne₀ rfl
      have hagree : ∀ ℓ', Ω₁.containsLoan ℓ' → (S' ℓ' ↔ S₀ ℓ') := by
        intro ℓ' hc
        constructor
        · rintro (hs | rfl); exact hs; exact False.elim (hfresh hc)
        · exact Or.inl
      have hv₀_S' : ∀ ℓ', v₀.containsLoan ℓ' = Bool.true → S' ℓ' :=
        fun ℓ' hc => Or.inl ⟨hv₀_S ℓ' hc, State.containsLoan_of_lookup_val hlook hc⟩
      have hv₀_cl' : v₀.closedUnder S' :=
        Val.closedUnder_congr (fun ℓ' hc => hagree ℓ' (State.containsLoan_of_lookup_val hlook hc))
          (hcl₀.lookup_closedUnder hlook)
      have hls_cl' : (Val.loanShr ℓ₀ v₀).closedUnder S' := ⟨fun _ => hv₀_S', hv₀_cl'⟩
      have hls_nlm : (Val.loanShr ℓ₀ v₀).containsLoanMut ℓ = Bool.false := by
        cases hc : v₀.containsLoanMut ℓ; simp [Val.containsLoanMut, hc]
        exact False.elim (hinv.2.1 (State.containsLoanMut_of_lookup_val hlook hc))
      have hls_nls : (Val.loanShr ℓ₀ v₀).containsLoanShr ℓ = Bool.false := by
        cases hc : v₀.containsLoanShr ℓ; simp [Val.containsLoanShr, beq_false_of_ne hne₀, hc]
        exact False.elim (hinv.2.2.1 (State.containsLoanShr_of_lookup_val hlook hc))
      have hlook' := State.lookup_of_update hupd
      have hsub : (∀ ℓ', v₀.containsLoan ℓ' = Bool.true → S₀ ℓ') →
          ∀ ℓ', (Val.loanShr ℓ₀ v₀).containsLoan ℓ' = Bool.true → S' ℓ' := by
        intro hv ℓ' hc
        simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
        exact hc.elim Or.inr (fun h₂ => Or.inl (hv ℓ' h₂))
      exact ⟨ExtBorrowInv.of_update_preserve hinv ⟨fun h => hS_not h.1, hcl₀⟩ hS'_not huniq hlook hupd hls_cl'
        hagree hsub hls_nlm hls_nls
        (fun hc => Or.inl (State.containsBorrowMut_of_lookup_val hlook' (by simp [Val.containsBorrowMut, hc])))
        (fun hc => Or.inr (State.containsBorrowShrRes_of_lookup_val hlook' (by simp [Val.containsBorrowShrRes, hc]))),
        S', hS'_not, hcl₀.of_update hlook hupd hls_cl' hagree hsub,
        fun _ hc => Or.inr (eq_of_beq hc), trivial⟩
  | @reservedBorrow _ p h v₀ v' ℓ₀ hres hlook _ hloan hupd =>
    have huniq : h.UniqueAbsIn Ω₁ :=
      Hole.uniqueAbsIn_of_insideAbs_false (ResolvePlace.not_insideAbs_of_ne_imm (by decide) hres)
    have hv₀_S : ∀ ℓ', v₀.containsLoan ℓ' = Bool.true → S ℓ' :=
      fun _ hc => hS_cl.resolvePlace_loans hres hlook hc
    rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨_, hfresh, rfl⟩
    · have hs₀ : S ℓ₀ := hv₀_S ℓ₀ (by simp [Val.containsLoan])
      have hv₀_cl : (Val.loanShr ℓ₀ v'').closedUnder S := hS_cl.lookup_closedUnder hlook
      have hv₀_nlm : (Val.loanShr ℓ₀ v'').containsLoanMut ℓ = Bool.false := by
        cases hc : (Val.loanShr ℓ₀ v'').containsLoanMut ℓ; rfl
        exact False.elim (hinv.2.1 (State.containsLoanMut_of_lookup_val hlook hc))
      have hv₀_nls : (Val.loanShr ℓ₀ v'').containsLoanShr ℓ = Bool.false := by
        cases hc : (Val.loanShr ℓ₀ v'').containsLoanShr ℓ; rfl
        exact False.elim (hinv.2.2.1 (State.containsLoanShr_of_lookup_val hlook hc))
      have hlook' := State.lookup_of_update hupd
      exact ⟨ExtBorrowInv.of_update_preserve hinv ⟨hS_not, hS_cl⟩ hS_not huniq hlook hupd hv₀_cl
        (fun _ _ => Iff.rfl) id hv₀_nlm hv₀_nls
        (fun hc => Or.inl (State.containsBorrowMut_of_lookup_val hlook' hc))
        (fun hc => Or.inr (State.containsBorrowShrRes_of_lookup_val hlook' hc)),
        S, hS_not, hS_cl.of_update hlook hupd hv₀_cl (fun _ _ => Iff.rfl) id,
        fun ℓ' hc => (eq_of_beq hc) ▸ hs₀, trivial⟩
    · have hne₀ : ℓ ≠ ℓ₀ := fun hEq => hfresh (hEq ▸ hinv.containsLoan)
      let S₀ : Loan → Prop := fun ℓ' => S ℓ' ∧ Ω₁.containsLoan ℓ'
      have hcl₀ : Ω₁.ClosedFor S₀ := hS_cl.congr (fun _ hc => ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩)
      let S' : Loan → Prop := fun ℓ' => S₀ ℓ' ∨ ℓ' = ℓ₀
      have hS'_not : ¬ S' ℓ := by rintro (⟨hs, _⟩ | rfl); exact hS_not hs; exact hne₀ rfl
      have hagree : ∀ ℓ', Ω₁.containsLoan ℓ' → (S' ℓ' ↔ S₀ ℓ') := by
        intro ℓ' hc
        constructor
        · rintro (hs | rfl); exact hs; exact False.elim (hfresh hc)
        · exact Or.inl
      have hv₀_S' : ∀ ℓ', v₀.containsLoan ℓ' = Bool.true → S' ℓ' :=
        fun ℓ' hc => Or.inl ⟨hv₀_S ℓ' hc, State.containsLoan_of_lookup_val hlook hc⟩
      have hv₀_cl' : v₀.closedUnder S' :=
        Val.closedUnder_congr (fun ℓ' hc => hagree ℓ' (State.containsLoan_of_lookup_val hlook hc))
          (hcl₀.lookup_closedUnder hlook)
      have hls_cl' : (Val.loanShr ℓ₀ v₀).closedUnder S' := ⟨fun _ => hv₀_S', hv₀_cl'⟩
      have hls_nlm : (Val.loanShr ℓ₀ v₀).containsLoanMut ℓ = Bool.false := by
        cases hc : v₀.containsLoanMut ℓ; simp [Val.containsLoanMut, hc]
        exact False.elim (hinv.2.1 (State.containsLoanMut_of_lookup_val hlook hc))
      have hls_nls : (Val.loanShr ℓ₀ v₀).containsLoanShr ℓ = Bool.false := by
        cases hc : v₀.containsLoanShr ℓ; simp [Val.containsLoanShr, beq_false_of_ne hne₀, hc]
        exact False.elim (hinv.2.2.1 (State.containsLoanShr_of_lookup_val hlook hc))
      have hlook' := State.lookup_of_update hupd
      have hsub : (∀ ℓ', v₀.containsLoan ℓ' = Bool.true → S₀ ℓ') →
          ∀ ℓ', (Val.loanShr ℓ₀ v₀).containsLoan ℓ' = Bool.true → S' ℓ' := by
        intro hv ℓ' hc
        simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
        exact hc.elim Or.inr (fun h₂ => Or.inl (hv ℓ' h₂))
      exact ⟨ExtBorrowInv.of_update_preserve hinv ⟨fun h => hS_not h.1, hcl₀⟩ hS'_not huniq hlook hupd hls_cl'
        hagree hsub hls_nlm hls_nls
        (fun hc => Or.inl (State.containsBorrowMut_of_lookup_val hlook' (by simp [Val.containsBorrowMut, hc])))
        (fun hc => Or.inr (State.containsBorrowShrRes_of_lookup_val hlook' (by simp [Val.containsBorrowShrRes, hc]))),
        S', hS'_not, hcl₀.of_update hlook hupd hls_cl' hagree hsub,
        fun _ hc => Or.inr (eq_of_beq hc), trivial⟩
  | unOpNeg heval | unOpNot heval | unOpNegSym _ heval _ | unOpNotSym _ heval _ =>
    obtain ⟨hinv₂, hcl₂, _, _⟩ := ExtBorrowInv.of_evalOp_closed heval hinv hS_not hS_cl
    exact ⟨hinv₂, S, hS_not, hcl₂, fun _ hc => by simp [Val.containsLoan] at hc, trivial⟩
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ =>
    obtain ⟨hinv_m, hcl_m, _, _⟩ := ExtBorrowInv.of_evalOp_closed h₀ hinv hS_not hS_cl
    obtain ⟨hinv₂, hcl₂, _, _⟩ := ExtBorrowInv.of_evalOp_closed h₁ hinv_m hS_not hcl_m
    exact ⟨hinv₂, S, hS_not, hcl₂, fun _ hc => by simp [Val.containsLoan] at hc, trivial⟩

theorem ExtBorrowInv.of_evalRval {m : SymMode} {ℓ : Loan}
    {Ω₁ Ω₂ : State} {rv : Rval} {v : Val}
    (hrv : EvalRval m Ω₁ rv v Ω₂) (hinv : ExtBorrowInv ℓ Ω₁) :
    ExtBorrowInv ℓ Ω₂ :=
  (ExtBorrowInv.of_evalRval_closed hrv hinv).1

theorem ExtBorrowInv.of_evalOpEnv {m : SymMode} {ℓ : Loan}
    {S₁ S₂ : EnvState} {op : Operand} {v : Val}
    (heval : EvalOpEnv m S₁ op v S₂) (hinv : ExtBorrowInv ℓ S₁.Ω) :
    ExtBorrowInv ℓ S₂.Ω :=
  hinv.of_evalOp heval.toEvalOp

theorem ExtBorrowInv.of_evalArgsEnv {m : SymMode} {ℓ : Loan}
    {S₁ S₂ : EnvState} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgsEnv m S₁ ops vs S₂) (hinv : ExtBorrowInv ℓ S₁.Ω) :
    ExtBorrowInv ℓ S₂.Ω :=
  hinv.of_evalArgs hargs.toEvalArgs

theorem ExtBorrowInv.of_evalRvalEnv {m : SymMode} {ℓ : Loan}
    {S₁ S₂ : EnvState} {rv : Rval} {v : Val}
    (hrv : EvalRvalEnv m S₁ rv v S₂) (hinv : ExtBorrowInv ℓ S₁.Ω) :
    ExtBorrowInv ℓ S₂.Ω :=
  hinv.of_evalRval hrv.toEvalRval

theorem Val.substSym_ext_props {σ : SymId} {w u : Val} {ℓ : Loan} {S : Loan → Prop}
    (hw : w.hasNoLoansOrBorrows = Bool.true) :
    (∀ ℓ', (Val.substSym σ w u).containsLoan ℓ' = u.containsLoan ℓ') ∧
    (Val.substSym σ w u).containsBorrowMut ℓ = u.containsBorrowMut ℓ ∧
    (Val.substSym σ w u).containsBorrowShrRes ℓ = u.containsBorrowShrRes ℓ ∧
    (Val.substSym σ w u).containsLoanMut ℓ = u.containsLoanMut ℓ ∧
    (Val.substSym σ w u).containsLoanShr ℓ = u.containsLoanShr ℓ ∧
    (u.closedUnder S → (Val.substSym σ w u).closedUnder S) := by
  have hw_nl := Val.containsLoan_eq_false_of_hasNoLoansOrBorrows hw
  induction u with
  | sym σ' τ =>
    simp only [Val.substSym]
    split
    · exact ⟨fun ℓ' => hw_nl ℓ',
        Val.containsBorrowMut_eq_false_of_containsLoan_false (hw_nl ℓ),
        Val.containsBorrowShrRes_eq_false_of_containsLoan_false (hw_nl ℓ),
        Val.containsLoanMut_eq_false_of_containsLoan_false (hw_nl ℓ),
        Val.containsLoanShr_eq_false_of_containsLoan_false (hw_nl ℓ),
        fun _ => Val.closedUnder_of_hasNoLoansOrBorrows hw⟩
    · exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl, id⟩
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl, id⟩
  | left _ _ ih | right _ _ ih => exact ih
  | pair u₀ u₁ ih₀ ih₁ =>
    exact ⟨fun ℓ' => by simp [Val.substSym, Val.containsLoan, ih₀.1 ℓ', ih₁.1 ℓ'],
      by simp [Val.substSym, Val.containsBorrowMut, ih₀.2.1, ih₁.2.1],
      by simp [Val.substSym, Val.containsBorrowShrRes, ih₀.2.2.1, ih₁.2.2.1],
      by simp [Val.substSym, Val.containsLoanMut, ih₀.2.2.2.1, ih₁.2.2.2.1],
      by simp [Val.substSym, Val.containsLoanShr, ih₀.2.2.2.2.1, ih₁.2.2.2.2.1],
      fun ⟨h₀, h₁⟩ => ⟨ih₀.2.2.2.2.2 h₀, ih₁.2.2.2.2.2 h₁⟩⟩
  | borrowMut ℓ₀ u₀ ih =>
    exact ⟨fun ℓ' => by simp [Val.substSym, Val.containsLoan, ih.1 ℓ'],
      by simp [Val.substSym, Val.containsBorrowMut, ih.2.1],
      by simp [Val.substSym, Val.containsBorrowShrRes, ih.2.2.1],
      by simp [Val.substSym, Val.containsLoanMut, ih.2.2.2.1],
      by simp [Val.substSym, Val.containsLoanShr, ih.2.2.2.2.1],
      fun ⟨himp, hu⟩ => ⟨fun hs ℓ' hc => himp hs ℓ' ((ih.1 ℓ').symm.trans hc), ih.2.2.2.2.2 hu⟩⟩
  | loanShr ℓ₀ u₀ ih =>
    exact ⟨fun ℓ' => by simp [Val.substSym, Val.containsLoan, ih.1 ℓ'],
      by simp [Val.substSym, Val.containsBorrowMut, ih.2.1],
      by simp [Val.substSym, Val.containsBorrowShrRes, ih.2.2.1],
      by simp [Val.substSym, Val.containsLoanMut, ih.2.2.2.1],
      by simp [Val.substSym, Val.containsLoanShr, ih.2.2.2.2.1],
      fun ⟨himp, hu⟩ => ⟨fun hs ℓ' hc => himp hs ℓ' ((ih.1 ℓ').symm.trans hc), ih.2.2.2.2.2 hu⟩⟩

theorem ExtBorrowInv.of_substSym {ℓ : Loan} {Ω : State} {σ : SymId} {w : Val}
    (hw : w.hasNoLoansOrBorrows = Bool.true) (hinv : ExtBorrowInv ℓ Ω) :
    ExtBorrowInv ℓ (Ω.substSym σ w) := by
  obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
  refine ⟨?_, ?_, ?_, ⟨S, hS_not, ?_, ?_, ?_⟩⟩
  · rcases hinv.1 with (⟨id', u, hid', hc⟩ | ⟨A, hA, hc⟩) | (⟨id', u, hid', hc⟩ | ⟨A, hA, hc⟩)
    · refine Or.inl (Or.inl ⟨id', Val.substSym σ w u, by simp [State.substSym_apply, hid'], ?_⟩)
      exact ((Val.substSym_ext_props (σ := σ) (u := u) (S := S) hw).2.1).trans hc
    · obtain ⟨u, hu, hcu⟩ := List.any_eq_true.mp hc
      refine Or.inl (Or.inr ⟨A.substSym σ w, List.mem_map_of_mem hA, List.any_eq_true.mpr ⟨Val.substSym σ w u, List.mem_map_of_mem hu, ?_⟩⟩)
      exact ((Val.substSym_ext_props (σ := σ) (u := u) (S := S) hw).2.1).trans hcu
    · refine Or.inr (Or.inl ⟨id', Val.substSym σ w u, by simp [State.substSym_apply, hid'], ?_⟩)
      exact ((Val.substSym_ext_props (σ := σ) (u := u) (S := S) hw).2.2.1).trans hc
    · obtain ⟨u, hu, hcu⟩ := List.any_eq_true.mp hc
      refine Or.inr (Or.inr ⟨A.substSym σ w, List.mem_map_of_mem hA, List.any_eq_true.mpr ⟨Val.substSym σ w u, List.mem_map_of_mem hu, ?_⟩⟩)
      exact ((Val.substSym_ext_props (σ := σ) (u := u) (S := S) hw).2.2.1).trans hcu
  · rintro (⟨id', u', hid', hc⟩ | ⟨A', hA', hc⟩)
    · rw [State.substSym_apply] at hid'
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hid'
      exact hinv.2.1 (Or.inl ⟨id', u, hu, ((Val.substSym_ext_props (σ := σ) (u := u) (S := S) hw).2.2.2.1).symm.trans hc⟩)
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨u', hu', hcu⟩ := List.any_eq_true.mp hc
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
      exact hinv.2.1 (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, ((Val.substSym_ext_props (σ := σ) (u := u) (S := S) hw).2.2.2.1).symm.trans hcu⟩⟩)
  · rintro (⟨id', u', hid', hc⟩ | ⟨A', hA', hc⟩)
    · rw [State.substSym_apply] at hid'
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hid'
      exact hinv.2.2.1 (Or.inl ⟨id', u, hu, ((Val.substSym_ext_props (σ := σ) (u := u) (S := S) hw).2.2.2.2.1).symm.trans hc⟩)
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨u', hu', hcu⟩ := List.any_eq_true.mp hc
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
      exact hinv.2.2.1 (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, ((Val.substSym_ext_props (σ := σ) (u := u) (S := S) hw).2.2.2.2.1).symm.trans hcu⟩⟩)
  · intro x u' ℓ' hx hc
    change (Ω.substSym σ w) (.var x) = some u' at hx
    rw [State.substSym_apply] at hx
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact hS_cl.1 x u ℓ' hu (((Val.substSym_ext_props (σ := σ) (u := u) (ℓ := ℓ) (S := S) hw).1 ℓ').symm.trans hc)
  · intro id' u' hid'
    change (Ω.substSym σ w) id' = some u' at hid'
    rw [State.substSym_apply] at hid'
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hid'
    exact (Val.substSym_ext_props (σ := σ) (u := u) (ℓ := ℓ) hw).2.2.2.2.2 (hS_cl.2.1 id' u hu)
  · intro A' hA' u' hu'
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
    exact (Val.substSym_ext_props (σ := σ) (u := u) (ℓ := ℓ) hw).2.2.2.2.2 (hS_cl.2.2 A hA u hu)

theorem ExtBorrowInv.of_set_unnamed {ℓ : Loan} {S : Loan → Prop} {Ω : State} {u : Unnamed} {w : Val}
    (hinv : ExtBorrowInv ℓ Ω) (hS_not : ¬ S ℓ) (hcl : Ω.ClosedFor S)
    (hfresh : Ω (.unnamed u) = none) (hw_cl : w.closedUnder S)
    (hw_nlm : w.containsLoanMut ℓ = Bool.false) (hw_nls : w.containsLoanShr ℓ = Bool.false) :
    ExtBorrowInv ℓ (Ω.set (.unnamed u) w) := by
  obtain ⟨hbm, hbs⟩ := State.set_borrows_of_none (w := w) (ℓ := ℓ) hfresh
  exact ⟨hinv.1.imp hbm hbs,
    State.set_not_containsLoanMut hinv.2.1 hw_nlm,
    State.set_not_containsLoanShr hinv.2.2.1 hw_nls,
    ⟨S, hS_not, hcl.set_unnamed hw_cl⟩⟩

theorem ProjInput.flatten_ext_props {ρ : RegionVar} {v : Val} {τ : Ty} {v' : Val}
    (hproj : ProjInput ρ v τ v') :
    ∀ u ∈ v'.flattenProjInput,
      (∀ ℓ, u.containsLoanMut ℓ = Bool.false ∧ u.containsLoanShr ℓ = Bool.false) ∧
      (∀ S : Loan → Prop, u.closedUnder S) := by
  induction hproj with
  | ignore _ => intro _ hm; simp [Val.flattenProjInput] at hm
  | pair _ _ ih₀ ih₁ =>
    intro u hm
    simp only [Val.flattenProjInput, List.mem_append] at hm
    exact hm.elim (ih₀ u) (ih₁ u)
  | shared _ =>
    intro u hm
    simp only [Val.flattenProjInput, List.mem_singleton] at hm
    subst hm
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => trivial⟩
  | «mut» _ =>
    intro u hm
    simp only [Val.flattenProjInput, List.mem_singleton] at hm
    subst hm
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨fun _ _ hc => by simp [Val.containsLoan] at hc, trivial⟩⟩

theorem ProjInputs.flatMap_ext_props {ρ : RegionVar} {vs : List Val} {τs : List Ty} {vs' : List Val}
    (hprojs : ProjInputs ρ vs τs vs') :
    ∀ u ∈ vs'.flatMap Val.flattenProjInput,
      (∀ ℓ, u.containsLoanMut ℓ = Bool.false ∧ u.containsLoanShr ℓ = Bool.false) ∧
      (∀ S : Loan → Prop, u.closedUnder S) := by
  induction hprojs with
  | nil => intro _ hm; simp at hm
  | cons hhead _ ih =>
    intro u hm
    simp only [List.flatMap_cons, List.mem_append] at hm
    exact hm.elim (hhead.flatten_ext_props u) (ih u)

theorem ProjOutput.ext_props {Ω : State} {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val}
    (hout : ProjOutput Ω τ v_out A_out) :
    (∀ ℓ', v_out.containsLoan ℓ' = Bool.true → Ω.FreshLoan ℓ') ∧
    (∀ ρ, ∀ u ∈ A_out ρ, ∀ ℓ', u.containsLoan ℓ' = Bool.true → Ω.FreshLoan ℓ') ∧
    (∀ S : Loan → Prop, v_out.closedUnder S) ∧
    (∀ ρ, ∀ u ∈ A_out ρ, ∀ S : Loan → Prop, u.closedUnder S) := by
  induction hout with
  | symbolic _ _ =>
    exact ⟨fun _ hc => by simp [Val.containsLoan] at hc,
      (fun _ _ hm _ => nomatch hm),
      fun _ => trivial,
      (fun _ _ hm _ => nomatch hm)⟩
  | pair _ _ _ ih₀ ih₁ =>
    refine ⟨?_, ?_, fun S => ⟨ih₀.2.2.1 S, ih₁.2.2.1 S⟩, ?_⟩
    · intro ℓ' hc
      simp only [Val.containsLoan, Bool.or_eq_true] at hc
      exact hc.elim (ih₀.1 ℓ') (ih₁.1 ℓ')
    · intro ρ u hm
      rcases List.mem_append.mp hm with hm₀ | hm₁
      · exact ih₀.2.1 ρ u hm₀
      · exact ih₁.2.1 ρ u hm₁
    · intro ρ u hm
      rcases List.mem_append.mp hm with hm₀ | hm₁
      · exact ih₀.2.2.2 ρ u hm₀
      · exact ih₁.2.2.2 ρ u hm₁
  | shared _ _ hfreshLoan =>
    refine ⟨fun ℓ' hc => (eq_of_beq hc) ▸ hfreshLoan, ?_, fun _ => trivial, ?_⟩
    · intro ρ' u hm ℓ' hc
      dsimp only at hm; split at hm
      · simp only [List.mem_singleton] at hm; subst hm
        simp only [Val.containsLoan, Bool.or_false] at hc
        exact (eq_of_beq hc) ▸ hfreshLoan
      · cases hm
    · intro ρ' u hm S
      dsimp only at hm; split at hm
      · simp only [List.mem_singleton] at hm; subst hm
        exact ⟨fun _ _ hc => by simp [Val.containsLoan] at hc, trivial⟩
      · cases hm
  | «mut» _ _ hfreshLoan =>
    refine ⟨fun ℓ' hc => ?_, ?_, fun _ => ⟨fun _ _ hc => by simp [Val.containsLoan] at hc, trivial⟩, ?_⟩
    · simp only [Val.containsLoan, Bool.or_false] at hc
      exact (eq_of_beq hc) ▸ hfreshLoan
    · intro ρ' u hm ℓ' hc
      dsimp only at hm; split at hm
      · simp only [List.mem_singleton] at hm; subst hm
        exact (eq_of_beq hc) ▸ hfreshLoan
      · cases hm
    · intro ρ' u hm _
      dsimp only at hm; split at hm
      · simp only [List.mem_singleton] at hm; subst hm; trivial
      · cases hm

theorem ExtBorrowInv.of_symEvalStmtHLLC {prog : Prog} {prog_hllc : HLLC.Prog} {ℓ : Loan}
    {Ω : State} {s : Stmt} {S_out : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (heval : SymEvalStmtHLLC prog prog_hllc Ω s S_out K e) (hinv : ExtBorrowInv ℓ Ω) :
    ∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S_out → ExtBorrowInv ℓ Ω' := by
  refine (@SymEvalStmtHLLC.rec prog prog_hllc
    (fun Ω _ S_out _ _ _ =>
      ExtBorrowInv ℓ Ω → ∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S_out → ExtBorrowInv ℓ Ω')
    (fun S₀ _ S_out _ _ _ =>
      ∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S_out →
        ∃ r₀ Ω₀, (r₀, Ω₀) ∈ S₀ ∧ (ExtBorrowInv ℓ Ω₀ → ExtBorrowInv ℓ Ω'))
    (fun S_body _ S_out _ _ _ =>
      ∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S_out →
        ∃ r₀ Ω₀, (r₀, Ω₀) ∈ S_body ∧ (ExtBorrowInv ℓ Ω₀ → ExtBorrowInv ℓ Ω'))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    Ω s S_out K e heval) hinv
  · -- reorg
    intro Ω₀ Ω₁ _ S_out _ _ _ hreorg _ ih hinv₀ r Ω' hmem
    exact ih (hinv₀.of_reorgHLLCM hreorg) hmem
  · -- skip
    intro Ω₀ _ hinv₀ r Ω' hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact hinv₀
  · -- seq
    intro Ω₀ _ _ S₀ S_out _ _ _ _ _ ih₀ ih_cont hinv₀ r Ω' hmem
    obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_cont hmem
    exact hstep (ih₀ hinv₀ hmem₀)
  · -- ifTrue
    intro Ω₀ Ω₁ op _ _ S_out _ _ hcond _ _ ih hinv₀ r Ω' hmem
    exact ih (hinv₀.of_evalOp hcond) hmem
  · -- ifFalse
    intro Ω₀ Ω₁ op _ _ S_out _ _ hcond _ _ ih hinv₀ r Ω' hmem
    exact ih (hinv₀.of_evalOp hcond) hmem
  · -- ifSymbolic
    intro Ω₀ Ω₁ op v σ _ _ S₀ S₁ _ _ _ _ hcond _ _ _ _ ih₀ ih₁ hinv₀ r Ω' hmem
    have hinv₁ := hinv₀.of_evalOp hcond
    rcases List.mem_append.mp hmem with hmem₀ | hmem₁
    · exact ih₀ (hinv₁.of_substSym rfl) hmem₀
    · exact ih₁ (hinv₁.of_substSym rfl) hmem₁
  · -- matchSum
    intro Ω₀ _ _ _ _ _ S_out _ _ _ _ _ ih hinv₀ r Ω' hmem
    exact ih hinv₀ hmem
  · -- matchSymbolic
    intro Ω₀ _ _ σ σ₀ σ₁ τ₀ τ₁ _ _ S₀ S₁ _ _ _ _ _ _ _ _ _ _ ih₀ ih₁ hinv₀ r Ω' hmem
    rcases List.mem_append.mp hmem with hmem₀ | hmem₁
    · exact ih₀ (hinv₀.of_substSym rfl) hmem₀
    · exact ih₁ (hinv₀.of_substSym rfl) hmem₁
  · -- output
    intro Ω₀ _ _ _ _ _ _ hinv₀ r Ω' hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact hinv₀
  · -- assign
    intro Ω₀ Ω₁ Ω₂ p rv h v v_p u _ hrv hres hlook _ hupd hfresh _ _ _ _ _ _ hinv₀ r Ω' hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    obtain ⟨hinv₁, S', hS'_not, hcl₁, hv_S', hv_cl'⟩ := ExtBorrowInv.of_evalRval_closed hrv hinv₀
    have huniq : h.UniqueAbsIn Ω₁ :=
      Hole.uniqueAbsIn_of_insideAbs_false (ResolvePlace.not_insideAbs_of_ne_imm (by decide) hres)
    have hvp_S' : ∀ ℓ', v_p.containsLoan ℓ' = Bool.true → S' ℓ' :=
      fun _ hc => hcl₁.resolvePlace_loans hres hlook hc
    have hvp_nl : v_p.containsLoan ℓ = Bool.false := by
      cases hc : v_p.containsLoan ℓ; rfl; exact False.elim (hS'_not (hvp_S' ℓ hc))
    have hv_nl : v.containsLoan ℓ = Bool.false := by
      cases hc : v.containsLoan ℓ; rfl; exact False.elim (hS'_not (hv_S' ℓ hc))
    have hvp_cl' : v_p.closedUnder S' := hcl₁.lookup_closedUnder hlook
    have hcl₂ : Ω₂.ClosedFor S' :=
      hcl₁.of_update hlook hupd hv_cl' (fun _ _ => Iff.rfl) (fun _ => hv_S')
    have hinv₂ : ExtBorrowInv ℓ Ω₂ :=
      ExtBorrowInv.of_update_preserve hinv₁ ⟨hS'_not, hcl₁⟩ hS'_not huniq hlook hupd hv_cl'
        (fun _ _ => Iff.rfl) (fun _ => hv_S')
        (Val.containsLoanMut_eq_false_of_containsLoan_false hv_nl)
        (Val.containsLoanShr_eq_false_of_containsLoan_false hv_nl)
        (fun hc => by rw [Val.containsBorrowMut_eq_false_of_containsLoan_false hvp_nl] at hc; cases hc)
        (fun hc => by rw [Val.containsBorrowShrRes_eq_false_of_containsLoan_false hvp_nl] at hc; cases hc)
    exact hinv₂.of_set_unnamed hS'_not hcl₂ hfresh hvp_cl'
      (Val.containsLoanMut_eq_false_of_containsLoan_false hvp_nl)
      (Val.containsLoanShr_eq_false_of_containsLoan_false hvp_nl)
  · -- ret
    intro Ω₀ _ hinv₀ r Ω' hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, rfl⟩; exact hinv₀
  · -- panic
    intro Ω₀ _ hinv₀ r Ω' hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, rfl⟩; exact hinv₀
  · -- brk
    intro Ω₀ _ _ hinv₀ r Ω' hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, rfl⟩; exact hinv₀
  · -- cont
    intro Ω₀ _ _ hinv₀ r Ω' hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, rfl⟩; exact hinv₀
  · -- loop
    intro Ω₀ _ S_body S_out _ _ _ _ _ ih_body ih_cont hinv₀ r Ω' hmem
    obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_cont hmem
    exact hstep (ih_body hinv₀ hmem₀)
  · -- callSymbolic
    intro Ω₀ Ω_n Ω_abs Ω₁ dest fnName args fd argVals As v_out v_p h u _
      _ hargs hinst habs hres hlook _ hupd hfresh _ _ _ _ _ _ _ _ hinv₀ r Ω' hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    obtain ⟨S, hS_not, hS_cl⟩ := hinv₀.2.2.2
    obtain ⟨hinv_n, hcl_n, _⟩ := ExtBorrowInv.of_evalArgs_closed hargs hinv₀ hS_not hS_cl
    let S₀ : Loan → Prop := fun ℓ' => S ℓ' ∧ Ω_n.containsLoan ℓ'
    have hcl_n₀ : Ω_n.ClosedFor S₀ := hcl_n.congr (fun _ hc => ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩)
    cases hinst with
    | @mk A_in A_out absIds _ _ _ _ _ hin hout _ _ =>
      obtain ⟨hout_vf, hout_Af, hout_vcl, hout_Acl⟩ := hout.ext_props
      let S' : Loan → Prop := fun ℓ' => S₀ ℓ' ∨ v_out.containsLoan ℓ' = Bool.true
      have hS'_not : ¬ S' ℓ := by
        rintro (⟨hs, _⟩ | hvo)
        · exact hS_not hs
        · exact hout_vf ℓ hvo hinv_n.containsLoan
      have hagree_n : ∀ ℓ', Ω_n.containsLoan ℓ' → (S' ℓ' ↔ S₀ ℓ') := by
        intro ℓ' hc
        exact ⟨fun h => h.elim id (fun hvo => False.elim (hout_vf ℓ' hvo hc)), Or.inl⟩
      have hcl_n' : Ω_n.ClosedFor S' := hcl_n₀.congr hagree_n
      let As' : List RegionAbs := (absIds.zip fd.regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ],
          vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ })
      have hAs_props : ∀ B ∈ As',
          ∀ w ∈ B.vals,
            w.containsLoanMut ℓ = Bool.false ∧ w.containsLoanShr ℓ = Bool.false ∧ w.closedUnder S' := by
        intro B hB w hw
        obtain ⟨⟨id, ρ⟩, hzip, rfl⟩ := List.mem_map.mp hB
        have hρ : ρ ∈ fd.regions := (List.of_mem_zip hzip).2
        rcases List.mem_append.mp hw with hwin | hwout
        · obtain ⟨hnl, hcl_w⟩ := (hin ρ hρ).flatMap_ext_props w hwin
          exact ⟨(hnl ℓ).1, (hnl ℓ).2, hcl_w S'⟩
        · have hw_nl : w.containsLoan ℓ = Bool.false := by
            cases hc : w.containsLoan ℓ; rfl
            exact False.elim (hout_Af ρ w hwout ℓ hc hinv_n.containsLoan)
          exact ⟨Val.containsLoanMut_eq_false_of_containsLoan_false hw_nl,
            Val.containsLoanShr_eq_false_of_containsLoan_false hw_nl,
            hout_Acl ρ w hwout S'⟩
      subst habs
      have hcl_abs : (Ω_n.pushAbsList As').ClosedFor S' :=
        ⟨hcl_n'.1, hcl_n'.2.1, fun B hB w hw => by
          rcases List.mem_append.mp hB with hB_n | hB_As
          · exact hcl_n'.2.2 B hB_n w hw
          · exact (hAs_props B hB_As w hw).2.2⟩
      have hinv_abs : ExtBorrowInv ℓ (Ω_n.pushAbsList As') := by
        refine ⟨?_, ?_, ?_, ⟨S', hS'_not, hcl_abs⟩⟩
        · rcases hinv_n.1 with (⟨id', w, hid', hc⟩ | ⟨B, hB, hc⟩) | (⟨id', w, hid', hc⟩ | ⟨B, hB, hc⟩)
          · exact Or.inl (Or.inl ⟨id', w, hid', hc⟩)
          · exact Or.inl (Or.inr ⟨B, List.mem_append_left _ hB, hc⟩)
          · exact Or.inr (Or.inl ⟨id', w, hid', hc⟩)
          · exact Or.inr (Or.inr ⟨B, List.mem_append_left _ hB, hc⟩)
        · rintro (⟨id', w, hid', hc⟩ | ⟨B, hB, hc⟩)
          · exact hinv_n.2.1 (Or.inl ⟨id', w, hid', hc⟩)
          · rcases List.mem_append.mp hB with hB_n | hB_As
            · exact hinv_n.2.1 (Or.inr ⟨B, hB_n, hc⟩)
            · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
              rw [(hAs_props B hB_As w hw).1] at hcw; cases hcw
        · rintro (⟨id', w, hid', hc⟩ | ⟨B, hB, hc⟩)
          · exact hinv_n.2.2.1 (Or.inl ⟨id', w, hid', hc⟩)
          · rcases List.mem_append.mp hB with hB_n | hB_As
            · exact hinv_n.2.2.1 (Or.inr ⟨B, hB_n, hc⟩)
            · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
              rw [(hAs_props B hB_As w hw).2.1] at hcw; cases hcw
      have huniq : h.UniqueAbsIn (Ω_n.pushAbsList As') :=
        Hole.uniqueAbsIn_of_insideAbs_false (ResolvePlace.not_insideAbs_of_ne_imm (by decide) hres)
      have hvp_S' : ∀ ℓ', v_p.containsLoan ℓ' = Bool.true → S' ℓ' :=
        fun _ hc => hcl_abs.resolvePlace_loans hres hlook hc
      have hvp_nl : v_p.containsLoan ℓ = Bool.false := by
        cases hc : v_p.containsLoan ℓ; rfl; exact False.elim (hS'_not (hvp_S' ℓ hc))
      have hvo_nl : v_out.containsLoan ℓ = Bool.false := by
        cases hc : v_out.containsLoan ℓ; rfl; exact False.elim (hS'_not (Or.inr hc))
      have hvp_cl' : v_p.closedUnder S' := hcl_abs.lookup_closedUnder hlook
      have hcl₁ : Ω₁.ClosedFor S' :=
        hcl_abs.of_update hlook hupd (hout_vcl S') (fun _ _ => Iff.rfl) (fun _ _ hc => Or.inr hc)
      have hinv₁ : ExtBorrowInv ℓ Ω₁ :=
        ExtBorrowInv.of_update_preserve hinv_abs ⟨hS'_not, hcl_abs⟩ hS'_not huniq hlook hupd (hout_vcl S')
          (fun _ _ => Iff.rfl) (fun _ _ hc => Or.inr hc)
          (Val.containsLoanMut_eq_false_of_containsLoan_false hvo_nl)
          (Val.containsLoanShr_eq_false_of_containsLoan_false hvo_nl)
          (fun hc => by rw [Val.containsBorrowMut_eq_false_of_containsLoan_false hvp_nl] at hc; cases hc)
          (fun hc => by rw [Val.containsBorrowShrRes_eq_false_of_containsLoan_false hvp_nl] at hc; cases hc)
      exact hinv₁.of_set_unnamed hS'_not hcl₁ hfresh hvp_cl'
        (Val.containsLoanMut_eq_false_of_containsLoan_false hvp_nl)
        (Val.containsLoanShr_eq_false_of_containsLoan_false hvp_nl)
  · -- join
    intro Ω₀ _ S₀ S_out _ _ _ _ _ _ _ hback ih hinv₀ r Ω' hmem
    obtain ⟨Ω_m, _, _, hmem₀, hrel⟩ := hback r Ω' hmem
    exact (ih hinv₀ hmem₀).of_stateRelHLLC hrel
  · -- loopFixpoint
    intro Ω₀ Ω_inv _ S_body S_exit S_out _ _ _ _ _ hinit _ _ _ hexit _ ih_body ih_cont hinv₀ r Ω' hmem
    obtain ⟨r₀, Ω₁, hmem_e, hstep⟩ := ih_cont hmem
    exact hstep (ih_body (hinv₀.of_stateRelHLLC hinit) (hexit r₀ Ω₁ hmem_e))
  · -- postReorg
    intro Ω₀ _ S₀ S_out _ _ _ _ _ _ _ hback ih hinv₀ r Ω' hmem
    obtain ⟨Ω_m, _, _, hmem₀, hreorg⟩ := hback r Ω' hmem
    exact (ih hinv₀ hmem₀).of_reorgHLLCM hreorg
  · -- SymEvalContHLLC.nil
    intro _ r Ω' hmem; simp at hmem
  · -- SymEvalContHLLC.consUnit
    intro Ω₀ rest S₁ S_rest _ _ _ _ _ _ _ ih₁ ih_rest r Ω' hmem
    rcases List.mem_append.mp hmem with hmem₁ | hmem_rest
    · exact ⟨.unit, Ω₀, List.mem_cons_self .., fun hinv₀ => ih₁ hinv₀ hmem₁⟩
    · obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_rest hmem_rest
      exact ⟨r₀, Ω_m, List.mem_cons_of_mem _ hmem₀, hstep⟩
  · -- SymEvalContHLLC.consNonUnit
    intro r₁ Ω₀ rest S_rest _ _ _ _ _ _ ih_rest r Ω' hmem
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨r₁, Ω₀, List.mem_cons_self .., id⟩
    · obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_rest htail
      exact ⟨r₀, Ω_m, List.mem_cons_of_mem _ hmem₀, hstep⟩
  · -- SymEvalLoopContHLLC.nil
    intro _ r Ω' hmem; simp at hmem
  · -- SymEvalLoopContHLLC.consBreakInner
    intro Ω₀ rest S_rest _ _ _ _ _ ih_rest r Ω' hmem
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.brk 0, Ω₀, List.mem_cons_self .., id⟩
    · obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_rest htail
      exact ⟨r₀, Ω_m, List.mem_cons_of_mem _ hmem₀, hstep⟩
  · -- SymEvalLoopContHLLC.consBreakOuter
    intro i Ω₀ rest S_rest _ _ _ _ _ ih_rest r Ω' hmem
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.brk (i + 1), Ω₀, List.mem_cons_self .., id⟩
    · obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_rest htail
      exact ⟨r₀, Ω_m, List.mem_cons_of_mem _ hmem₀, hstep⟩
  · -- SymEvalLoopContHLLC.consContinueInner
    intro Ω₀ rest S_loop S_rest _ _ _ _ _ _ _ ih_loop ih_rest r Ω' hmem
    rcases List.mem_append.mp hmem with hmem_loop | hmem_rest
    · exact ⟨.cont 0, Ω₀, List.mem_cons_self .., fun hinv₀ => ih_loop hinv₀ hmem_loop⟩
    · obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_rest hmem_rest
      exact ⟨r₀, Ω_m, List.mem_cons_of_mem _ hmem₀, hstep⟩
  · -- SymEvalLoopContHLLC.consContinueOuter
    intro i Ω₀ rest S_rest _ _ _ _ _ ih_rest r Ω' hmem
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.cont (i + 1), Ω₀, List.mem_cons_self .., id⟩
    · obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_rest htail
      exact ⟨r₀, Ω_m, List.mem_cons_of_mem _ hmem₀, hstep⟩
  · -- SymEvalLoopContHLLC.consPanic
    intro Ω₀ rest S_rest _ _ _ _ _ ih_rest r Ω' hmem
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.panic, Ω₀, List.mem_cons_self .., id⟩
    · obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_rest htail
      exact ⟨r₀, Ω_m, List.mem_cons_of_mem _ hmem₀, hstep⟩
  · -- SymEvalLoopContHLLC.consReturn
    intro Ω₀ rest S_rest _ _ _ _ _ ih_rest r Ω' hmem
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.ret, Ω₀, List.mem_cons_self .., id⟩
    · obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_rest htail
      exact ⟨r₀, Ω_m, List.mem_cons_of_mem _ hmem₀, hstep⟩

end LeanDev.LLBCSharp
