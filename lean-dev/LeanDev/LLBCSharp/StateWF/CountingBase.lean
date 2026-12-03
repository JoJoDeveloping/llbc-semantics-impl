/-
  LLBCSharp StateWF Counting:
  - Generic `Val.treeSum` and `State.AnyValTree` toolkit
  - Generic additive counting (`ValStepAdditive`, `ValHoleAdditive`, `listSumCnt`, `absSumCnt`)
  - `IsZeroOf` and `AtMostOneOf` preservation across state updates, abstractions, and rewrites
-/
import LeanDev.LLBCSharp.Basic.SemanticsBase

namespace LeanDev.LLBCSharp

/-! ## 1. Generic `Val.treeSum` and `State.AnyValTree` Toolkit -/

def Val.treeSum (f : Val → Nat) : Val → Nat
  | .lit l => f (.lit l)
  | .rawPtr _ _ _ => 0
  | .bot τ => f (.bot τ)
  | .loanMut ℓ τ => f (.loanMut ℓ τ)
  | .borrowShr ℓ τ => f (.borrowShr ℓ τ)
  | .borrowRes ℓ τ => f (.borrowRes ℓ τ)
  | .sym σ τ => f (.sym σ τ)
  | .symB σ τ => f (.symB σ τ)
  | .ignored τ => f (.ignored τ)
  | .left u _ | .right u _ => u.treeSum f
  | .borrowMut ℓ u => f (.borrowMut ℓ .unit) + u.treeSum f
  | .loanShr ℓ u => f (.loanShr ℓ .unit) + u.treeSum f
  | .pair u₀ u₁ => u₀.treeSum f + u₁.treeSum f

theorem Val.treeSum_update_add (f : Val → Nat) {v v' v_p v_x : Val} {vh : ValHole}
    (hlook : v.lookup vh = some v_p)
    (hupd : v.update vh v_x = some v') :
    v'.treeSum f + v_p.treeSum f = v.treeSum f + v_x.treeSum f := by
  induction vh generalizing v_p v_x v' with
  | here =>
    simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    omega
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      have h := ih hmatch hupd
      simp only [Val.treeSum] at h ⊢
      omega
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      have h := ih hmatch hupd
      simp only [Val.treeSum] at h ⊢
      omega
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      simpa [Val.treeSum] using ih hmatch hupd
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      simpa [Val.treeSum] using ih hmatch hupd
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      have h := ih hmatch hupd
      simp only [Val.treeSum] at h ⊢
      omega
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      have h := ih hmatch hupd
      simp only [Val.treeSum] at h ⊢
      omega

def fLoanShr (ℓ : Loan) : Val → Nat
  | .loanShr ℓ' _ => if ℓ == ℓ' then 1 else 0
  | _ => 0

def fLoanMut (ℓ : Loan) : Val → Nat
  | .loanMut ℓ' _ => if ℓ == ℓ' then 1 else 0
  | _ => 0

def fBorMut (ℓ : Loan) : Val → Nat
  | .borrowMut ℓ' _ => if ℓ == ℓ' then 1 else 0
  | _ => 0

def fBorShrRes (ℓ : Loan) : Val → Nat
  | .borrowShr ℓ' _ | .borrowRes ℓ' _ => if ℓ == ℓ' then 1 else 0
  | _ => 0

def fLoanAny (ℓ : Loan) : Val → Nat
  | .loanShr ℓ' _ | .loanMut ℓ' _ | .borrowShr ℓ' _ | .borrowRes ℓ' _ | .borrowMut ℓ' _ =>
    if ℓ == ℓ' then 1 else 0
  | _ => 0

theorem Val.treeSum_borMut_eq (ℓ : Loan) (u : Val) :
    u.treeSum (fBorMut ℓ) = u.countBorrowMut ℓ := by
  induction u <;> simp_all [Val.treeSum, fBorMut, Val.countBorrowMut]

theorem Val.containsLoanMut_iff_treeSum_pos (ℓ : Loan) (u : Val) :
    u.containsLoanMut ℓ = Bool.true ↔
      1 ≤ u.treeSum (fLoanMut ℓ) := by
  induction u with
  | loanMut ℓ' _ =>
    by_cases h : (ℓ == ℓ') = Bool.true <;> simp_all [Val.containsLoanMut, Val.treeSum, fLoanMut]
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.containsLoanMut, Val.treeSum, fLoanMut]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.containsLoanMut, Val.treeSum, fLoanMut] using ih
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoanMut, Val.treeSum, Bool.or_eq_true, ih₀, ih₁]
    omega

theorem Val.containsLoanShr_iff_treeSum_pos (ℓ : Loan) (u : Val) :
    u.containsLoanShr ℓ = Bool.true ↔
      1 ≤ u.treeSum (fLoanShr ℓ) := by
  induction u with
  | loanShr ℓ' _ ih =>
    simp only [Val.containsLoanShr, Val.treeSum, Bool.or_eq_true, ih, fLoanShr]
    by_cases h : (ℓ == ℓ') = Bool.true <;> simp_all <;> omega
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.containsLoanShr, Val.treeSum, fLoanShr]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.containsLoanShr, Val.treeSum, fLoanShr] using ih
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoanShr, Val.treeSum, Bool.or_eq_true, ih₀, ih₁]
    omega

theorem Val.containsBorrowShrRes_iff_treeSum_pos (ℓ : Loan) (u : Val) :
    u.containsBorrowShrRes ℓ = Bool.true ↔
      1 ≤ u.treeSum (fBorShrRes ℓ) := by
  induction u with
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    by_cases h : (ℓ == ℓ') = Bool.true <;> simp_all [Val.containsBorrowShrRes, Val.treeSum, fBorShrRes]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.containsBorrowShrRes, Val.treeSum, fBorShrRes]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.containsBorrowShrRes, Val.treeSum, fBorShrRes] using ih
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Val.treeSum, Bool.or_eq_true, ih₀, ih₁]
    omega

theorem Val.containsLoan_iff_treeSum_fLoanAny (v : Val) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.true ↔ 1 ≤ v.treeSum (fLoanAny ℓ) := by
  induction v with
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true, Val.treeSum, ih₀, ih₁]
    omega
  | left v₀ _ ih =>
    simpa [Val.containsLoan, Val.treeSum, fLoanAny] using ih
  | right v₀ _ ih =>
    simpa [Val.containsLoan, Val.treeSum, fLoanAny] using ih
  | borrowMut ℓ' v₀ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true, Val.treeSum, fLoanAny, ih]
    cases h : (ℓ == ℓ')
    · simp
    · simp only [↓reduceIte, true_or, true_iff]; omega
  | loanShr ℓ' v₀ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true, Val.treeSum, fLoanAny, ih]
    cases h : (ℓ == ℓ')
    · simp
    · simp only [↓reduceIte, true_or, true_iff]; omega
  | borrowShr ℓ' _ =>
    simp only [Val.containsLoan, Val.treeSum, fLoanAny]
    cases (ℓ == ℓ') <;> simp
  | borrowRes ℓ' _ =>
    simp only [Val.containsLoan, Val.treeSum, fLoanAny]
    cases (ℓ == ℓ') <;> simp
  | loanMut ℓ' _ =>
    simp only [Val.containsLoan, Val.treeSum, fLoanAny]
    cases (ℓ == ℓ') <;> simp
  | lit _ | rawPtr _ _ _ | bot | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.containsLoan, Val.treeSum, fLoanAny]

def State.AnyValTree (f : Val → Nat) (Ω : State) : Prop :=
  (∃ id u, Ω id = some u ∧ 1 ≤ u.treeSum f) ∨
  (∃ A ∈ Ω.abs, ∃ u ∈ A.vals, 1 ≤ u.treeSum f)

theorem State.containsBorrowShrRes_iff_anyValTree (Ω : State) (ℓ : Loan) :
    Ω.containsBorrowShrRes ℓ ↔ Ω.AnyValTree (fBorShrRes ℓ) := by
  simp only [State.containsBorrowShrRes, State.AnyValTree, RegionAbs.containsBorrowShrRes, List.any_eq_true]
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsBorrowShrRes_iff_treeSum_pos ℓ u).mp hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsBorrowShrRes_iff_treeSum_pos ℓ u).mp hc⟩
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsBorrowShrRes_iff_treeSum_pos ℓ u).mpr hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsBorrowShrRes_iff_treeSum_pos ℓ u).mpr hc⟩

theorem State.containsLoan_iff_anyValTree_or_keyPres (Ω : State) (ℓ : Loan) :
    Ω.containsLoan ℓ ↔ Ω.AnyValTree (fLoanAny ℓ) ∨ Ω.containsKeyPresLoan ℓ := by
  simp only [State.containsLoan, State.AnyValTree, State.containsKeyPresLoan,
    RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, ⟨u, hu, hc⟩ | hkp⟩)
    · exact Or.inl (Or.inl ⟨id, u, hid, (Val.containsLoan_iff_treeSum_fLoanAny u ℓ).mp hu⟩)
    · exact Or.inl (Or.inr ⟨A, hA, u, hu, (Val.containsLoan_iff_treeSum_fLoanAny u ℓ).mp hc⟩)
    · exact Or.inr ⟨A, hA, hkp⟩
  · rintro ((⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩) | ⟨A, hA, hkp⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsLoan_iff_treeSum_fLoanAny u ℓ).mpr hu⟩
    · exact Or.inr ⟨A, hA, Or.inl ⟨u, hu, (Val.containsLoan_iff_treeSum_fLoanAny u ℓ).mpr hc⟩⟩
    · exact Or.inr ⟨A, hA, Or.inr hkp⟩

theorem State.containsLoan_of_anyValTree {Ω : State} {ℓ : Loan}
    (h : Ω.AnyValTree (fLoanAny ℓ)) : Ω.containsLoan ℓ :=
  (State.containsLoan_iff_anyValTree_or_keyPres Ω ℓ).mpr (Or.inl h)

theorem State.containsLoan_iff_anyValTree_of_not_keyPres {Ω : State} {ℓ : Loan}
    (hno_kp : ¬ Ω.containsKeyPresLoan ℓ) :
    Ω.containsLoan ℓ ↔ Ω.AnyValTree (fLoanAny ℓ) := by
  rw [State.containsLoan_iff_anyValTree_or_keyPres]
  exact ⟨fun h => h.elim id (fun hkp => False.elim (hno_kp hkp)), Or.inl⟩

theorem State.containsLoanShr_iff_anyValTree (Ω : State) (ℓ : Loan) :
    Ω.containsLoanShr ℓ ↔ Ω.AnyValTree (fLoanShr ℓ) := by
  simp only [State.containsLoanShr, State.AnyValTree, RegionAbs.containsLoanShr, List.any_eq_true]
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsLoanShr_iff_treeSum_pos ℓ u).mp hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsLoanShr_iff_treeSum_pos ℓ u).mp hc⟩
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsLoanShr_iff_treeSum_pos ℓ u).mpr hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsLoanShr_iff_treeSum_pos ℓ u).mpr hc⟩

theorem State.containsLoanMut_iff_anyValTree (Ω : State) (ℓ : Loan) :
    Ω.containsLoanMut ℓ ↔ Ω.AnyValTree (fLoanMut ℓ) := by
  simp only [State.containsLoanMut, State.AnyValTree, RegionAbs.containsLoanMut, List.any_eq_true]
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsLoanMut_iff_treeSum_pos ℓ u).mp hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsLoanMut_iff_treeSum_pos ℓ u).mp hc⟩
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsLoanMut_iff_treeSum_pos ℓ u).mpr hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsLoanMut_iff_treeSum_pos ℓ u).mpr hc⟩

theorem State.containsBorrowMut_iff_anyValTree (Ω : State) (ℓ : Loan) :
    Ω.containsBorrowMut ℓ ↔ Ω.AnyValTree (fBorMut ℓ) := by
  simp only [State.containsBorrowMut, State.AnyValTree, RegionAbs.containsBorrowMut, List.any_eq_true]
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · rw [Val.containsBorrowMut_iff_countBorrowMut_pos, ← Val.treeSum_borMut_eq] at hu
      exact Or.inl ⟨id, u, hid, hu⟩
    · rw [Val.containsBorrowMut_iff_countBorrowMut_pos, ← Val.treeSum_borMut_eq] at hc
      exact Or.inr ⟨A, hA, u, hu, hc⟩
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · refine Or.inl ⟨id, u, hid, ?_⟩
      rw [Val.containsBorrowMut_iff_countBorrowMut_pos, ← Val.treeSum_borMut_eq]; exact hu
    · refine Or.inr ⟨A, hA, u, hu, ?_⟩
      rw [Val.containsBorrowMut_iff_countBorrowMut_pos, ← Val.treeSum_borMut_eq]; exact hc

theorem State.AnyValTree.of_lookup {f : Val → Nat} {Ω : State} {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) (hpos : 1 ≤ u.treeSum f) :
    Ω.AnyValTree f := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hpos⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hf : Ω.findAbs? absId with
    | none => simp [hf] at hlook
    | some A =>
      simp only [hf] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hf, u, List.mem_of_getElem? hlook, hpos⟩
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hm; cases hlook
      exact ih hm (by simp only [Val.treeSum]; omega)

theorem State.AnyValTree.of_update {f : Val → Nat} {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω')
    (hany : Ω'.AnyValTree f) :
    Ω.AnyValTree f ∨ 1 ≤ w.treeSum f := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rcases hany with ⟨id', u, hid', hpos⟩ | hA
    · by_cases heq : id' = i
      · subst heq; rw [State.set_self] at hid'; cases hid'; exact Or.inr hpos
      · rw [State.set_ne _ _ heq] at hid'; exact Or.inl (Or.inl ⟨id', u, hid', hpos⟩)
    · exact Or.inl (Or.inr hA)
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A₀ =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      rcases hany with hE | ⟨B', hB', u, hu, hpos⟩
      · exact Or.inl (Or.inl hE)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == absId
        · simp only [hEq, ↓reduceIte] at hu
          rcases List.mem_or_eq_of_mem_set hu with hmem₀ | rfl
          · exact Or.inl (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfind, u, hmem₀, hpos⟩)
          · exact Or.inr hpos
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hu
          exact Or.inl (Or.inr ⟨B, hB, u, hu, hpos⟩)
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hpair
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · simp only [Val.treeSum] at hpos
        rcases (show 1 ≤ w.treeSum f ∨ 1 ≤ v₁.treeSum f by omega) with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (State.AnyValTree.of_lookup hpair (by simp only [Val.treeSum]; omega))
    · rename_i v₀ v₁ hpair
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · simp only [Val.treeSum] at hpos
        rcases (show 1 ≤ v₀.treeSum f ∨ 1 ≤ w.treeSum f by omega) with hv₀ | hw
        · exact Or.inl (State.AnyValTree.of_lookup hpair (by simp only [Val.treeSum]; omega))
        · exact Or.inr hw
    · rename_i v₀ τ₁ hleft
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · exact Or.inr (by simpa [Val.treeSum] using hpos)
    · rename_i v₀ τ₀ hright
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · exact Or.inr (by simpa [Val.treeSum] using hpos)
    · rename_i ℓ' v₀ hbor
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · simp only [Val.treeSum] at hpos
        rcases (show 1 ≤ f (.borrowMut ℓ' .unit) ∨ 1 ≤ w.treeSum f by omega) with hb | hw
        · exact Or.inl (State.AnyValTree.of_lookup hbor (by simp only [Val.treeSum]; omega))
        · exact Or.inr hw
    · rename_i ℓ' v₀ hloan
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · simp only [Val.treeSum] at hpos
        rcases (show 1 ≤ f (.loanShr ℓ' .unit) ∨ 1 ≤ w.treeSum f by omega) with hl | hw
        · exact Or.inl (State.AnyValTree.of_lookup hloan (by simp only [Val.treeSum]; omega))
        · exact Or.inr hw

theorem RewriteBorrowShr.anyValTree_imp {f : Val → Nat} {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hf : ∀ ℓ τ, f (.borrowShr ℓ τ) = 0)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hany : Ω₂.AnyValTree f) : Ω₁.AnyValTree f := by
  induction hrew with
  | refl => exact hany
  | step _ _ hupd _ ih =>
    rcases State.AnyValTree.of_update hupd hany with h₁ | hpos
    · exact ih h₁
    · simp [Val.treeSum, hf] at hpos

theorem RewriteBorrowShrRes.anyValTree_imp {f : Val → Nat} {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hf_s : ∀ ℓ τ, f (.borrowShr ℓ τ) = 0)
    (hf_r : ∀ ℓ τ, f (.borrowRes ℓ τ) = 0)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hany : Ω₂.AnyValTree f) : Ω₁.AnyValTree f := by
  induction hrew with
  | refl => exact hany
  | stepShr _ _ hupd _ ih =>
    rcases State.AnyValTree.of_update hupd hany with h₁ | hpos
    · exact ih h₁
    · simp [Val.treeSum, hf_s] at hpos
  | stepRes _ _ hupd _ ih =>
    rcases State.AnyValTree.of_update hupd hany with h₁ | hpos
    · exact ih h₁
    · simp [Val.treeSum, hf_r] at hpos

theorem RewriteBorrowShrList.anyValTree_imp {f : Val → Nat} {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hf : ∀ ℓ τ, f (.borrowShr ℓ τ) = 0)
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hany : Ω₂.AnyValTree f) : Ω₁.AnyValTree f := by
  induction hrew with
  | nil _ => exact hany
  | cons hstep _ ih => exact hstep.anyValTree_imp hf (ih hany)

theorem ToAbs.treeSum_pos_imp {f : Val → Nat} {v : Val} {As : List RegionAbs}
    (hign : ∀ τ, f (.ignored τ) = 0)
    (hto : ToAbs v As) {A : RegionAbs} {u : Val}
    (hA : A ∈ As) (hu : u ∈ A.vals) (hpos : 1 ≤ u.treeSum f) :
    1 ≤ v.treeSum f := by
  induction hto generalizing A u with
  | empty _ => nomatch hA
  | plain _ _ _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu; subst hu; exact hpos
  | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.treeSum] using ih hA hu hpos
  | pair _ _ _ ihl ihr =>
    rcases List.mem_append.mp hA with hl | hr
    · have := ihl hl hu hpos; simp only [Val.treeSum]; omega
    · have := ihr hr hu hpos; simp only [Val.treeSum]; omega
  | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu; subst hu; exact hpos
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_cons, List.mem_flatMap] at hu
    rcases hu with rfl | ⟨A_in, hA_in, hu_in⟩
    · simp only [Val.treeSum, hign] at hpos ⊢; omega
    · have := ih hA_in hu_in hpos; simp only [Val.treeSum]; omega
  | symB _ _ _ _ _ _ =>
    simp only [List.mem_singleton] at hA; subst hA
    nomatch hu

theorem SharedReborrowVal.treeSum_pos_imp {f : Val → Nat} {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (hsym : ∀ σ τ, f (.sym σ τ) = 0)
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hpos : 1 ≤ v_k.treeSum f ∨ 1 ≤ v_f.treeSum f)
    (hsplit : (∀ p ∈ splits, f (.loanShr p.2 .unit) = 0) := by intro _ _; rfl) :
    1 ≤ v.treeSum f := by
  induction hpart with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => rcases hpos with h | h <;> exact h
  | sym _ _ _ _ =>
    rcases hpos with hk | hf
    · exact hk
    · simp [Val.treeSum, hsym] at hf
  | left _ _ ih =>
    simp only [Val.treeSum] at hpos ⊢; exact ih hpos hsplit
  | right _ _ ih =>
    simp only [Val.treeSum] at hpos ⊢; exact ih hpos hsplit
  | @pair a a_k a_f b b_k b_f splits_a splits_b _ _ _ ih₁ ih₂ =>
    simp only [Val.treeSum] at hpos ⊢
    have hsplit_a : ∀ p ∈ splits_a, f (.loanShr p.2 .unit) = 0 := fun p hp => hsplit p (List.mem_append_left _ hp)
    have hsplit_b : ∀ p ∈ splits_b, f (.loanShr p.2 .unit) = 0 := fun p hp => hsplit p (List.mem_append_right _ hp)
    rcases (show (1 ≤ a_k.treeSum f ∨ 1 ≤ a_f.treeSum f) ∨ (1 ≤ b_k.treeSum f ∨ 1 ≤ b_f.treeSum f) by omega) with h₁ | h₂
    · have := ih₁ h₁ hsplit_a; omega
    · have := ih₂ h₂ hsplit_b; omega
  | @loanShr_keep ℓ' w wk wf splits' _ ih =>
    simp only [Val.treeSum] at hpos ⊢
    rcases hpos with hk | hf
    · rcases (show 1 ≤ f (.loanShr ℓ' .unit) ∨ 1 ≤ wk.treeSum f by omega) with h₀ | h₁
      · omega
      · have := ih (Or.inl h₁) hsplit; omega
    · have := ih (Or.inr hf) hsplit; omega
  | @loanShr_fresh ℓ' w wk wf splits' _ ih =>
    simp only [Val.treeSum] at hpos ⊢
    rcases hpos with hk | hf
    · have := ih (Or.inl hk) hsplit; omega
    · rcases (show 1 ≤ f (.loanShr ℓ' .unit) ∨ 1 ≤ wf.treeSum f by omega) with h₀ | h₁
      · omega
      · have := ih (Or.inr h₁) hsplit; omega
  | @loanShr_split_keep ℓ_a ℓ_r w wk wf splits' _ ih =>
    simp only [Val.treeSum] at hpos ⊢
    have hsplit' : ∀ p ∈ splits', f (.loanShr p.2 .unit) = 0 := fun p hp => hsplit p (List.mem_cons_of_mem _ hp)
    have hsplit_r : f (.loanShr ℓ_r .unit) = 0 := hsplit (ℓ_a, ℓ_r) (List.mem_cons.mpr (Or.inl rfl))
    rcases hpos with hk | hf
    · rcases (show 1 ≤ f (.loanShr ℓ_a .unit) ∨ 1 ≤ wk.treeSum f by omega) with h₀ | h₁
      · omega
      · have := ih (Or.inl h₁) hsplit'; omega
    · rcases (show 1 ≤ f (.loanShr ℓ_r .unit) ∨ 1 ≤ wf.treeSum f by omega) with h₀ | h₁
      · rw [hsplit_r] at h₀; contradiction
      · have := ih (Or.inr h₁) hsplit'; omega
  | @loanShr_split_fresh ℓ_a ℓ_r w wk wf splits' _ ih =>
    simp only [Val.treeSum] at hpos ⊢
    have hsplit' : ∀ p ∈ splits', f (.loanShr p.2 .unit) = 0 := fun p hp => hsplit p (List.mem_cons_of_mem _ hp)
    have hsplit_r : f (.loanShr ℓ_r .unit) = 0 := hsplit (ℓ_a, ℓ_r) (List.mem_cons.mpr (Or.inl rfl))
    rcases hpos with hk | hf
    · rcases (show 1 ≤ f (.loanShr ℓ_r .unit) ∨ 1 ≤ wk.treeSum f by omega) with h₀ | h₁
      · rw [hsplit_r] at h₀; contradiction
      · have := ih (Or.inl h₁) hsplit'; omega
    · rcases (show 1 ≤ f (.loanShr ℓ_a .unit) ∨ 1 ≤ wf.treeSum f by omega) with h₀ | h₁
      · omega
      · have := ih (Or.inr h₁) hsplit'; omega

theorem State.AnyValTree.of_updateAbsVals {f : Val → Nat} {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A)
    (hsub : ∀ u ∈ vals', 1 ≤ u.treeSum f → ∃ w ∈ A.vals, 1 ≤ w.treeSum f)
    (hany : (Ω.updateAbsVals A.absId vals').AnyValTree f) :
    Ω.AnyValTree f := by
  rcases hany with hE | ⟨B', hB', u, hu, hpos⟩
  · exact Or.inl hE
  · simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == A.absId
    · simp only [hEq, ↓reduceIte] at hu
      obtain ⟨w, hw, hw_pos⟩ := hsub u hu hpos
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hA, w, hw, hw_pos⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hu
      exact Or.inr ⟨B, hB, u, hu, hpos⟩

theorem State.AnyValTree.of_updateAbsProjs {f : Val → Nat} {Ω : State}
    (absId : AbsId) (projs' : List AbsProj)
    (hany : (Ω.updateAbsProjs absId projs').AnyValTree f) :
    Ω.AnyValTree f := by
  rcases hany with hE | ⟨B', hB', u, hu, hpos⟩
  · exact Or.inl hE
  · simp only [State.updateAbsProjs, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == absId
    · simp only [hEq, ↓reduceIte] at hu
      exact Or.inr ⟨B, hB, u, hu, hpos⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hu
      exact Or.inr ⟨B, hB, u, hu, hpos⟩

theorem State.AnyValTree.of_removeWaitsOnAll {f : Val → Nat} {Ω : State}
    (aid : AbsId)
    (hany : (Ω.removeWaitsOnAll aid).AnyValTree f) :
    Ω.AnyValTree f := by
  rcases hany with hE | ⟨B', hB', u, hu, hpos⟩
  · exact Or.inl hE
  · simp only [State.removeWaitsOnAll, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    exact Or.inr ⟨B, hB, u, hu, hpos⟩

theorem State.AnyValTree.of_rewriteWaitsOnAll {f : Val → Nat} {Ω : State}
    (a_new a_old : AbsId)
    (hany : (Ω.rewriteWaitsOnAll a_new a_old).AnyValTree f) :
    Ω.AnyValTree f := by
  rcases hany with hE | ⟨B', hB', u, hu, hpos⟩
  · exact Or.inl hE
  · simp only [State.rewriteWaitsOnAll, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    exact Or.inr ⟨B, hB, u, hu, hpos⟩

theorem State.AnyValTree.of_updateAbs {f : Val → Nat} {Ω : State} {A : RegionAbs}
    {vals' : List Val} {projs' : List AbsProj}
    (hA : Ω.findAbs? A.absId = some A)
    (hsub : ∀ u ∈ vals', 1 ≤ u.treeSum f → ∃ w ∈ A.vals, 1 ≤ w.treeSum f)
    (hany : (Ω.updateAbs A.absId vals' projs').AnyValTree f) :
    Ω.AnyValTree f := by
  rcases hany with hE | ⟨B', hB', u, hu, hpos⟩
  · exact Or.inl hE
  · simp only [State.updateAbs, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == A.absId
    · simp only [hEq, ↓reduceIte] at hu
      obtain ⟨w, hw, hw_pos⟩ := hsub u hu hpos
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hA, w, hw, hw_pos⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hu
      exact Or.inr ⟨B, hB, u, hu, hpos⟩

theorem State.anyValTree_subset_of_step {f : Val → Nat} {Ω_l Ω_r : State}
    (h0 : (∀ l, f (.lit l) = 0) ∧ (∀ τ, f (.bot τ) = 0) ∧
      (∀ σ τ, f (.sym σ τ) = 0) ∧ (∀ τ, f (.ignored τ) = 0) ∧
      (∀ ℓ τ, f (.borrowShr ℓ τ) = 0) ∧ (∀ ℓ τ, f (.borrowRes ℓ τ) = 0))
    (hsub : Ω_r.AnyValTree f)
    (hcase :
      (∃ h w, Ω_l.update h w = some Ω_r ∧ w.treeSum f = 0) ∨
      (∃ h v u τ Ω₁, Ω_l.lookup h = some v ∧ Ω_l.update h (.bot τ) = some Ω₁ ∧ Ω_r = Ω₁.set (.unnamed u) v) ∨
      (∃ u v As, Ω_l (.unnamed u) = some v ∧ ToAbs v As ∧ Ω_r = (Ω_l.erase (.unnamed u)).pushAbsList As) ∨
      (∃ A₀ A₁ A, Ω_l.findAbs? A₀.absId = some A₀ ∧ Ω_l.findAbs? A₁.absId = some A₁ ∧
        MergeAbs A₀ A₁ A ∧ Ω_r = ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ∨
      (∃ A : RegionAbs, Ω_r = Ω_l.removeAbs A.absId)) :
    Ω_l.AnyValTree f := by
  rcases hcase with ⟨h, w, hupd, hw0⟩ | ⟨h, v, u, τ, Ω₁, hlook, hupd, rfl⟩ |
    ⟨u, v, As, hlook, hto, rfl⟩ | ⟨A₀, A₁, A, hA₀, hA₁, hmerge, rfl⟩ | ⟨A, rfl⟩
  · rcases State.AnyValTree.of_update hupd hsub with hΩ | hpos
    · exact hΩ
    · omega
  · rcases hsub with ⟨id', w, hid', hpos⟩ | hA
    · by_cases heq : id' = .unnamed u
      · subst heq; rw [State.set_self] at hid'; cases hid'
        exact State.AnyValTree.of_lookup hlook hpos
      · rw [State.set_ne _ _ heq] at hid'
        rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ | hbot
        · exact hΩ
        · simp [Val.treeSum, h0.2.1] at hbot
    · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ | hbot
      · exact hΩ
      · simp [Val.treeSum, h0.2.1] at hbot
  · rcases hsub with ⟨id', w, hid', hpos⟩ | ⟨B, hB, w, hw, hpos⟩
    · simp only [State.pushAbsList_apply, State.erase_apply] at hid'
      cases heq : id' == .unnamed u <;> simp [heq] at hid'
      exact Or.inl ⟨id', w, hid', hpos⟩
    · simp only [State.pushAbsList, List.mem_append] at hB
      rcases hB with hB_old | hB_new
      · exact Or.inr ⟨B, hB_old, w, hw, hpos⟩
      · have hpos_v := ToAbs.treeSum_pos_imp h0.2.2.2.1 hto hB_new hw hpos
        exact Or.inl ⟨.unnamed u, v, hlook, hpos_v⟩
  · rcases hsub with ⟨id', w, hid', hpos⟩ | ⟨B, hB, w, hw, hpos⟩
    · exact Or.inl ⟨id', w, hid', hpos⟩
    · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB_rem | rfl
      · simp only [State.removeAbs, List.mem_filter] at hB_rem
        exact Or.inr ⟨B, hB_rem.1.1, w, hw, hpos⟩
      · rcases MergeAbs.vals_subset hmerge hw with hw₀ | hw₁
        · exact Or.inr ⟨A₀, List.mem_of_find?_eq_some hA₀, w, hw₀, hpos⟩
        · exact Or.inr ⟨A₁, List.mem_of_find?_eq_some hA₁, w, hw₁, hpos⟩
  · rcases hsub with ⟨id', w, hid', hpos⟩ | ⟨B, hB, w, hw, hpos⟩
    · exact Or.inl ⟨id', w, hid', hpos⟩
    · simp only [State.removeAbs, List.mem_filter] at hB
      exact Or.inr ⟨B, hB.1, w, hw, hpos⟩

/-! ## 2. Generic Additive Counting and `AtMostOneOf` / `IsZeroOf` Toolkit -/

structure ValStepAdditive (cnt : Val → Nat) : Prop where
  lit_zero : ∀ l, cnt (.lit l) = 0
  bot_zero : ∀ τ, cnt (.bot τ) = 0
  ignored_zero : ∀ τ, cnt (.ignored τ) = 0
  borrowShr_zero : ∀ ℓ τ, cnt (.borrowShr ℓ τ) = 0
  borrowRes_zero : ∀ ℓ τ, cnt (.borrowRes ℓ τ) = 0
  pair_add : ∀ v₀ v₁, cnt (.pair v₀ v₁) = cnt v₀ + cnt v₁
  left_eq : ∀ v τ, cnt (.left v τ) = cnt v
  right_eq : ∀ v τ, cnt (.right v τ) = cnt v
  loanShr_eq : ∀ ℓ v, cnt (.loanShr ℓ v) = cnt v
  borrowMut_ge : ∀ ℓ v, cnt v ≤ cnt (.borrowMut ℓ v)
  borrowMut_diff : ∀ ℓ v w, cnt (.borrowMut ℓ w) + cnt v = cnt (.borrowMut ℓ v) + cnt w

def listSumCnt (cnt : Val → Nat) (vs : List Val) : Nat :=
  (vs.map cnt).sum

def absSumCnt (cnt : Val → Nat) (As : List RegionAbs) : Nat :=
  (As.map (fun A => listSumCnt cnt A.vals)).sum

theorem listSumCnt_append (cnt : Val → Nat) (vs₁ vs₂ : List Val) :
    listSumCnt cnt (vs₁ ++ vs₂) = listSumCnt cnt vs₁ + listSumCnt cnt vs₂ := by
  simp [listSumCnt, List.map_append, List.sum_append]

theorem absSumCnt_append (cnt : Val → Nat) (As₁ As₂ : List RegionAbs) :
    absSumCnt cnt (As₁ ++ As₂) = absSumCnt cnt As₁ + absSumCnt cnt As₂ := by
  simp [absSumCnt, List.map_append, List.sum_append]

theorem listSumCnt_set_eq (cnt : Val → Nat) {vs : List Val} {idx : Nat} {u : Val} (w : Val)
    (hget : vs[idx]? = some u) :
    cnt u ≤ listSumCnt cnt vs ∧
    listSumCnt cnt (vs.set idx w) + cnt u = listSumCnt cnt vs + cnt w := by
  induction vs generalizing idx with
  | nil => simp at hget
  | cons v vs ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [listSumCnt, List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ idx =>
      simp only [List.getElem?_cons_succ] at hget
      obtain ⟨hle, heq⟩ := ih hget
      simp only [listSumCnt, List.set_cons_succ, List.map_cons, List.sum_cons] at hle heq ⊢
      omega

theorem absSumCnt_cons (cnt : Val → Nat) (B : RegionAbs) (Bs : List RegionAbs) :
    absSumCnt cnt (B :: Bs) = listSumCnt cnt B.vals + absSumCnt cnt Bs := rfl

theorem listSumCnt_cons (cnt : Val → Nat) (v : Val) (vs : List Val) :
    listSumCnt cnt (v :: vs) = cnt v + listSumCnt cnt vs := rfl

private theorem absSumCnt_updateAbs_fn_eq (cnt : Val → Nat) {As : List RegionAbs}
    {absId : AbsId} {A : RegionAbs} (vals' : List Val) (upd : RegionAbs → RegionAbs)
    (hupd_vals : ∀ B, (upd B).vals = vals')
    (hfind : As.find? (fun B => B.absId == absId) = some A)
    (huniq : As.countP (fun B => B.absId == absId) ≤ 1) :
    listSumCnt cnt A.vals ≤ absSumCnt cnt As ∧
    absSumCnt cnt (As.map (fun B => if B.absId == absId then upd B else B)) +
      listSumCnt cnt A.vals = absSumCnt cnt As + listSumCnt cnt vals' := by
  induction As with
  | nil => simp at hfind
  | cons B Bs ih =>
    by_cases hEq : (B.absId == absId) = Bool.true
    · simp only [List.find?_cons, hEq] at hfind
      injection hfind with hAB; subst hAB
      simp only [List.countP_cons, hEq, ite_true] at huniq
      have hzero : Bs.countP (fun C => C.absId == absId) = 0 := by omega
      have hmap_id : Bs.map (fun C => if C.absId == absId then upd C else C) = Bs := by
        apply list_map_eq_self
        intro C hC
        have hfalse : (C.absId == absId) = Bool.false :=
          Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hzero C hC)
        simp [hfalse]
      simp only [List.map_cons, hEq, ite_true, hmap_id, absSumCnt_cons, hupd_vals]
      omega
    · have hfalse : (B.absId == absId) = Bool.false := Bool.eq_false_iff.mpr hEq
      simp only [List.find?_cons, hfalse] at hfind
      simp only [List.countP_cons, hfalse, Bool.false_eq_true, ite_false] at huniq
      obtain ⟨hle, heq⟩ := ih hfind (by omega)
      simp only [List.map_cons, hfalse, Bool.false_eq_true, ite_false, absSumCnt_cons]
      omega

theorem absSumCnt_updateAbsVals_eq (cnt : Val → Nat) {As : List RegionAbs}
    {absId : AbsId} {A : RegionAbs} (vals' : List Val)
    (hfind : As.find? (fun B => B.absId == absId) = some A)
    (huniq : As.countP (fun B => B.absId == absId) ≤ 1) :
    listSumCnt cnt A.vals ≤ absSumCnt cnt As ∧
    absSumCnt cnt (As.map (fun B => if B.absId == absId then { B with vals := vals' } else B)) +
      listSumCnt cnt A.vals = absSumCnt cnt As + listSumCnt cnt vals' :=
  absSumCnt_updateAbs_fn_eq cnt vals' (fun B => { B with vals := vals' }) (fun _ => rfl) hfind huniq

@[simp]
theorem absSumCnt_updateAbsProjs_eq (cnt : Val → Nat) (As : List RegionAbs)
    (absId : AbsId) (projs' : List AbsProj) :
    absSumCnt cnt (As.map (fun B => if B.absId == absId then { B with projs := projs' } else B)) =
      absSumCnt cnt As := by
  induction As with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map_cons, absSumCnt_cons, ih]
    split <;> rfl

@[simp]
theorem absSumCnt_state_updateAbsProjs (cnt : Val → Nat) (Ω : State)
    (absId : AbsId) (projs' : List AbsProj) :
    absSumCnt cnt (Ω.updateAbsProjs absId projs').abs = absSumCnt cnt Ω.abs :=
  absSumCnt_updateAbsProjs_eq cnt Ω.abs absId projs'

@[simp]
theorem absSumCnt_removeWaitsOn_eq (cnt : Val → Nat) (As : List RegionAbs) (aid : AbsId) :
    absSumCnt cnt (As.map (RegionAbs.removeWaitsOn aid)) = absSumCnt cnt As := by
  induction As with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map_cons, absSumCnt_cons, ih]
    rfl

@[simp]
theorem absSumCnt_state_removeWaitsOnAll (cnt : Val → Nat) (Ω : State) (aid : AbsId) :
    absSumCnt cnt (Ω.removeWaitsOnAll aid).abs = absSumCnt cnt Ω.abs :=
  absSumCnt_removeWaitsOn_eq cnt Ω.abs aid

@[simp]
theorem absSumCnt_rewriteWaitsOn_eq (cnt : Val → Nat) (As : List RegionAbs)
    (a_new a_old : AbsId) :
    absSumCnt cnt (As.map (RegionAbs.rewriteWaitsOn a_new a_old)) = absSumCnt cnt As := by
  induction As with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map_cons, absSumCnt_cons, ih]
    rfl

@[simp]
theorem absSumCnt_state_rewriteWaitsOnAll (cnt : Val → Nat) (Ω : State)
    (a_new a_old : AbsId) :
    absSumCnt cnt (Ω.rewriteWaitsOnAll a_new a_old).abs = absSumCnt cnt Ω.abs :=
  absSumCnt_rewriteWaitsOn_eq cnt Ω.abs a_new a_old

theorem absSumCnt_updateAbs_eq (cnt : Val → Nat) {As : List RegionAbs}
    {absId : AbsId} {A : RegionAbs} (vals' : List Val) (projs' : List AbsProj)
    (hfind : As.find? (fun B => B.absId == absId) = some A)
    (huniq : As.countP (fun B => B.absId == absId) ≤ 1) :
    listSumCnt cnt A.vals ≤ absSumCnt cnt As ∧
    absSumCnt cnt (As.map (fun B => if B.absId == absId then { B with vals := vals', projs := projs' } else B)) +
      listSumCnt cnt A.vals = absSumCnt cnt As + listSumCnt cnt vals' :=
  absSumCnt_updateAbs_fn_eq cnt vals' (fun B => { B with vals := vals', projs := projs' })
    (fun _ => rfl) hfind huniq

theorem state_update_cnt_balance {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω) :
    (h.insideAbs = Bool.false →
      ∃ id v₀ v₀', Ω id = some v₀ ∧ Ω' = Ω.set id v₀' ∧
        cnt u ≤ cnt v₀ ∧ cnt v₀' + cnt u = cnt v₀ + cnt w) ∧
    (h.insideAbs = Bool.true →
      Ω'.env = Ω.env ∧ cnt u ≤ absSumCnt cnt Ω.abs ∧
        absSumCnt cnt Ω'.abs + cnt u = absSumCnt cnt Ω.abs + cnt w) := by
  induction h generalizing u w Ω' with
  | id id =>
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd
    subst hupd
    refine ⟨fun _ => ⟨id, u, w, hlook, rfl, Nat.le_refl _, by omega⟩,
      fun hc => by simp [Hole.insideAbs] at hc⟩
  | abs absId idx =>
    simp only [State.lookup, State.update] at hlook hupd
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook hupd
      have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook).1
      simp only [hlt, ite_true, Option.some.injEq] at hupd
      subst hupd
      have huniqA : Ω.abs.countP (fun B => B.absId == absId) ≤ 1 := huniq
      obtain ⟨hle_set, heq_set⟩ := listSumCnt_set_eq cnt w hlook
      obtain ⟨hle_abs, heq_abs⟩ := absSumCnt_updateAbsVals_eq cnt (A.vals.set idx w) hA huniqA
      refine ⟨fun hc => by simp [Hole.insideAbs] at hc,
        fun _ => ⟨rfl, Nat.le_trans hle_set hle_abs, by simp only [State.updateAbsVals]; omega⟩⟩
  | step h δ ih =>
    have huniq_h : h.UniqueAbsIn Ω := huniq
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · -- `.fst`
      split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      injection hlook with hu; subst hu
      rw [hpair] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hpair hupd huniq_h
      have hp := hadd.pair_add v₀ v₁
      have hp' := hadd.pair_add w v₁
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩
    · -- `.snd`
      split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      injection hlook with hu; subst hu
      rw [hpair] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hpair hupd huniq_h
      have hp := hadd.pair_add v₀ v₁
      have hp' := hadd.pair_add v₀ w
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩
    · -- `.left`
      split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      injection hlook with hu; subst hu
      rw [hleft] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hleft hupd huniq_h
      have hl := hadd.left_eq v₀ τ₁
      have hl' := hadd.left_eq w τ₁
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩
    · -- `.right`
      split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      injection hlook with hu; subst hu
      rw [hright] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hright hupd huniq_h
      have hr := hadd.right_eq v₀ τ₀
      have hr' := hadd.right_eq w τ₀
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩
    · -- `.borrowMut`
      split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      injection hlook with hu; subst hu
      rw [hbor] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hbor hupd huniq_h
      have hbge := hadd.borrowMut_ge ℓ v₀
      have hbd := hadd.borrowMut_diff ℓ v₀ w
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩
    · -- `.loanShr`
      split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      injection hlook with hu; subst hu
      rw [hloan] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hloan hupd huniq_h
      have hls := hadd.loanShr_eq ℓ v₀
      have hls' := hadd.loanShr_eq ℓ w
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩

def IsZeroOf (cnt : Val → Nat) (Ω : State) : Prop :=
  (∀ id v, Ω id = some v → cnt v = 0) ∧ absSumCnt cnt Ω.abs = 0

def AtMostOneOf (cnt : Val → Nat) (Ω : State) : Prop :=
  (∀ id v, Ω id = some v → cnt v ≤ 1) ∧
  (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω id₁ = some v₁ → Ω id₂ = some v₂ →
    1 ≤ cnt v₁ → cnt v₂ = 0) ∧
  absSumCnt cnt Ω.abs ≤ 1 ∧
  ¬ ((∃ id v, Ω id = some v ∧ 1 ≤ cnt v) ∧ 1 ≤ absSumCnt cnt Ω.abs)

theorem AtMostOneOf.of_zero {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω) :
    AtMostOneOf cnt Ω := by
  have hz2 := hz.2
  refine ⟨fun id v h => by have := hz.1 id v h; omega,
    fun _ id₂ _ v₂ _ _ h₂ _ => hz.1 id₂ v₂ h₂,
    by omega,
    fun ⟨_, ha⟩ => by omega⟩

theorem AtMostOneOf.of_zero_set {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω)
    (id : Ident) {w : Val} (hw : cnt w ≤ 1) :
    AtMostOneOf cnt (Ω.set id w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id' v hget
    by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hget; injection hget with hv; subst hv; exact hw
    · rw [State.set_ne Ω w heq] at hget; have := hz.1 id' v hget; omega
  · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hpos₁
    by_cases heq₁ : id₁ = id
    · subst heq₁
      rw [State.set_ne Ω w hne.symm] at h₂
      exact hz.1 id₂ v₂ h₂
    · rw [State.set_ne Ω w heq₁] at h₁
      have := hz.1 id₁ v₁ h₁; omega
  · simp [hz.2]
  · rintro ⟨_, ha⟩; simp [hz.2] at ha

theorem AtMostOneOf.of_zero_pushAbs {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω)
    {A : RegionAbs} (hA : listSumCnt cnt A.vals ≤ 1) :
    AtMostOneOf cnt (Ω.pushAbs A) := by
  have habs : absSumCnt cnt (Ω.pushAbs A).abs ≤ 1 := by
    simp only [State.pushAbs, absSumCnt_append, hz.2]
    simpa [absSumCnt] using hA
  refine ⟨fun id v h => by have := hz.1 id v h; omega,
    fun _ id₂ _ v₂ _ _ h₂ _ => hz.1 id₂ v₂ h₂,
    habs,
    fun ⟨⟨id, v, hget, hp⟩, _⟩ => by have := hz.1 id v hget; omega⟩

theorem AtMostOneOf.of_zero_update {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hz : IsZeroOf cnt Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hw : cnt w ≤ 1) :
    AtMostOneOf cnt Ω' := by
  obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, v₀', hv₀, rfl, hle, heq⟩ := hfalse hin
    have hv₀_z : cnt v₀ = 0 := hz.1 id v₀ hv₀
    exact AtMostOneOf.of_zero_set hz id (by omega)
  | true =>
    obtain ⟨henv, hle, heq⟩ := htrue hin
    have habs_z : absSumCnt cnt Ω.abs = 0 := hz.2
    have hget_eq : ∀ id, Ω' id = Ω id := fun id => by simp [State.get?, henv]
    refine ⟨fun id v hg => by rw [hget_eq] at hg; have := hz.1 id v hg; omega,
      fun _ id₂ _ v₂ _ _ h₂ _ => by rw [hget_eq] at h₂; exact hz.1 id₂ v₂ h₂,
      by omega,
      fun ⟨⟨id, v, hg, hp⟩, _⟩ => by rw [hget_eq] at hg; have := hz.1 id v hg; omega⟩

theorem AtMostOneOf.of_erase {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) (id : Ident) :
    AtMostOneOf cnt (Ω.erase id) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  refine ⟨?_, ?_, habs, ?_⟩
  · intro id' v hg
    rw [State.erase_apply] at hg
    split at hg <;> try contradiction
    exact hcnt id' v hg
  · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    rw [State.erase_apply] at h₁ h₂
    split at h₁ <;> try contradiction
    split at h₂ <;> try contradiction
    exact hpair id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
  · rintro ⟨⟨id', v, hg, hp⟩, ha⟩
    rw [State.erase_apply] at hg
    split at hg <;> try contradiction
    exact hcross ⟨⟨id', v, hg, hp⟩, ha⟩

theorem AtMostOneOf.of_set_zero_general {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) (id : Ident) {w : Val} (hw : cnt w = 0) :
    AtMostOneOf cnt (Ω.set id w) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  refine ⟨?_, ?_, habs, ?_⟩
  · intro id' v hg
    by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; injection hg with hv; subst hv; omega
    · rw [State.set_ne Ω w heq] at hg; exact hcnt id' v hg
  · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    by_cases heq₁ : id₁ = id
    · subst heq₁; rw [State.set_self] at h₁; injection h₁ with hv; subst hv; omega
    · rw [State.set_ne Ω w heq₁] at h₁
      by_cases heq₂ : id₂ = id
      · subst heq₂; rw [State.set_self] at h₂; injection h₂ with hv; subst hv; exact hw
      · rw [State.set_ne Ω w heq₂] at h₂
        exact hpair id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
  · rintro ⟨⟨id', v, hg, hp⟩, ha⟩
    by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; injection hg with hv; subst hv; omega
    · rw [State.set_ne Ω w heq] at hg
      exact hcross ⟨⟨id', v, hg, hp⟩, ha⟩

theorem AtMostOneOf.of_set_zero {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) {id : Ident} (hnone : Ω id = none) {w : Val} (hw : cnt w = 0) :
    AtMostOneOf cnt (Ω.set id w) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  refine ⟨?_, ?_, habs, ?_⟩
  · intro id' v hg
    by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; injection hg with hv; subst hv; omega
    · rw [State.set_ne Ω w heq] at hg; exact hcnt id' v hg
  · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    by_cases heq₁ : id₁ = id
    · subst heq₁; rw [State.set_self] at h₁; injection h₁ with hv; subst hv; omega
    · rw [State.set_ne Ω w heq₁] at h₁
      by_cases heq₂ : id₂ = id
      · subst heq₂; rw [State.set_self] at h₂; injection h₂ with hv; subst hv; exact hw
      · rw [State.set_ne Ω w heq₂] at h₂
        exact hpair id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
  · rintro ⟨⟨id', v, hg, hp⟩, ha⟩
    by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; injection hg with hv; subst hv; omega
    · rw [State.set_ne Ω w heq] at hg
      exact hcross ⟨⟨id', v, hg, hp⟩, ha⟩

theorem AtMostOneOf.of_pushAbs_zero {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) {A : RegionAbs} (hA : listSumCnt cnt A.vals = 0) :
    AtMostOneOf cnt (Ω.pushAbs A) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have habs_eq : absSumCnt cnt (Ω.pushAbs A).abs = absSumCnt cnt Ω.abs := by
    simp [State.pushAbs, absSumCnt, hA]
  exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩

theorem AtMostOneOf.of_update_le {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hamo : AtMostOneOf cnt Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hle_w : cnt w ≤ cnt u) :
    AtMostOneOf cnt Ω' := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id₀, v₀, v₀', hv₀, rfl, hle_u, heq⟩ := hfalse hin
    have hv₀_le : cnt v₀ ≤ 1 := hcnt id₀ v₀ hv₀
    have hv₀'_le : cnt v₀' ≤ cnt v₀ := by omega
    refine ⟨?_, ?_, habs, ?_⟩
    · intro id' v hg
      by_cases heq_id : id' = id₀
      · subst heq_id; rw [State.set_self] at hg; injection hg with hv; subst hv; omega
      · rw [State.set_ne Ω v₀' heq_id] at hg; exact hcnt id' v hg
    · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
      by_cases heq₁ : id₁ = id₀
      · subst heq₁
        rw [State.set_self] at h₁; injection h₁ with hv₁; subst hv₁
        rw [State.set_ne Ω v₀' hne.symm] at h₂
        exact hpair id₁ id₂ v₀ v₂ hne hv₀ h₂ (by omega)
      · rw [State.set_ne Ω v₀' heq₁] at h₁
        by_cases heq₂ : id₂ = id₀
        · subst heq₂
          rw [State.set_self] at h₂; injection h₂ with hv₂; subst hv₂
          have hz₀ := hpair id₁ id₂ v₁ v₀ hne h₁ hv₀ hp₁
          omega
        · rw [State.set_ne Ω v₀' heq₂] at h₂
          exact hpair id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    · rintro ⟨⟨id', v, hg, hp⟩, ha⟩
      by_cases heq_id : id' = id₀
      · subst heq_id; rw [State.set_self] at hg; injection hg with hv; subst hv
        exact hcross ⟨⟨id', v₀, hv₀, by omega⟩, ha⟩
      · rw [State.set_ne Ω v₀' heq_id] at hg
        exact hcross ⟨⟨id', v, hg, hp⟩, ha⟩
  | true =>
    obtain ⟨henv, hle_u, heq⟩ := htrue hin
    have hget_eq : ∀ id, Ω' id = Ω id := fun id => by simp [State.get?, henv]
    have habs'_le : absSumCnt cnt Ω'.abs ≤ absSumCnt cnt Ω.abs := by omega
    refine ⟨fun id v hg => hcnt id v (by rwa [← hget_eq]),
      fun id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁ =>
        hpair id₁ id₂ v₁ v₂ hne (by rwa [← hget_eq]) (by rwa [← hget_eq]) hp₁,
      by omega,
      fun ⟨⟨id, v, hg, hp⟩, ha⟩ => hcross ⟨⟨id, v, by rwa [← hget_eq], hp⟩, by omega⟩⟩

theorem AtMostOneOf.zero_of_update_pos {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hamo : AtMostOneOf cnt Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hpos : 1 ≤ cnt u)
    (hw : cnt w = 0) :
    cnt u = 1 ∧ IsZeroOf cnt Ω' := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, v₀', hv₀, rfl, hle_u, heq⟩ := hfalse hin
    have hv₀_le : cnt v₀ ≤ 1 := hcnt id v₀ hv₀
    have hu1 : cnt u = 1 := by omega
    have hv₀'_z : cnt v₀' = 0 := by omega
    refine ⟨hu1, ?_, ?_⟩
    · intro id' v hg
      by_cases heq_id : id' = id
      · subst heq_id; rw [State.set_self] at hg; injection hg with hv; subst hv; exact hv₀'_z
      · rw [State.set_ne Ω v₀' heq_id] at hg
        exact hpair id id' v₀ v (Ne.symm heq_id) hv₀ hg (by omega)
    · simp only [State.set_abs]
      cases hc : absSumCnt cnt Ω.abs with
      | zero => rfl
      | succ n => exfalso; exact hcross ⟨⟨id, v₀, hv₀, by omega⟩, by omega⟩
  | true =>
    obtain ⟨henv, hle_u, heq⟩ := htrue hin
    have hu1 : cnt u = 1 := by omega
    have habs'_z : absSumCnt cnt Ω'.abs = 0 := by omega
    have hget_eq : ∀ id, Ω' id = Ω id := fun id => by simp [State.get?, henv]
    refine ⟨hu1, ?_, habs'_z⟩
    intro id v hg
    rw [hget_eq] at hg
    cases hc : cnt v with
    | zero => rfl
    | succ n => exfalso; exact hcross ⟨⟨id, v, hg, by omega⟩, by omega⟩

theorem AtMostOneOf.of_move_to_set {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω₁ : State} {h : Hole} {u w_h w_id : Val} {id : Ident}
    (hamo : AtMostOneOf cnt Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w_h = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (hw_h : cnt w_h = 0)
    (hnone : Ω₁ id = none)
    (hw_id : cnt w_id ≤ cnt u) :
    AtMostOneOf cnt (Ω₁.set id w_id) := by
  cases hcu : cnt u with
  | zero =>
    have h₁ := hamo.of_update_le hadd hlook hupd huniq (by omega)
    exact h₁.of_set_zero hnone (by omega)
  | succ n =>
    obtain ⟨hu1, hz₁⟩ := hamo.zero_of_update_pos hadd hlook hupd huniq (by omega) hw_h
    exact AtMostOneOf.of_zero_set hz₁ id (by omega)

theorem AtMostOneOf.of_erase_pushAbsList {cnt : Val → Nat}
    {Ω : State} {id : Ident} {u : Val} {As : List RegionAbs}
    (hamo : AtMostOneOf cnt Ω)
    (hlook : Ω id = some u)
    (hAs : absSumCnt cnt As ≤ cnt u) :
    AtMostOneOf cnt ((Ω.erase id).pushAbsList As) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have hu_le : cnt u ≤ 1 := hcnt id u hlook
  cases hcu : cnt u with
  | zero =>
    have hAs_z : absSumCnt cnt As = 0 := by omega
    have habs_eq : absSumCnt cnt ((Ω.erase id).pushAbsList As).abs = absSumCnt cnt Ω.abs := by
      simp [State.pushAbsList, State.erase, absSumCnt_append, hAs_z]
    refine ⟨?_, ?_, by omega, ?_⟩
    · intro id' v hg
      simp only [State.pushAbsList_apply, State.erase_apply] at hg
      by_cases heq : id' == id
      · simp [heq] at hg
      · simp only [heq, Bool.false_eq_true, ite_false] at hg
        exact hcnt id' v hg
    · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
      simp only [State.pushAbsList_apply, State.erase_apply] at h₁ h₂
      by_cases heq₁ : id₁ == id
      · simp [heq₁] at h₁
      · by_cases heq₂ : id₂ == id
        · simp [heq₂] at h₂
        · simp only [heq₁, heq₂, Bool.false_eq_true, ite_false] at h₁ h₂
          exact hpair id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    · rintro ⟨⟨id', v, hg, hp⟩, ha⟩
      simp only [State.pushAbsList_apply, State.erase_apply] at hg
      by_cases heq : id' == id
      · simp [heq] at hg
      · simp only [heq, Bool.false_eq_true, ite_false] at hg
        exact hcross ⟨⟨id', v, hg, hp⟩, by omega⟩
  | succ n =>
    have habs_z : absSumCnt cnt Ω.abs = 0 := by
      cases hc : absSumCnt cnt Ω.abs with
      | zero => rfl
      | succ m => exfalso; exact hcross ⟨⟨id, u, hlook, by omega⟩, by omega⟩
    have henv_z : ∀ id' v, ((Ω.erase id).pushAbsList As) id' = some v → cnt v = 0 := by
      intro id' v hg
      simp only [State.pushAbsList_apply, State.erase_apply] at hg
      by_cases heq : id' == id
      · simp [heq] at hg
      · simp only [heq, Bool.false_eq_true, ite_false] at hg
        have hne_id : id ≠ id' := fun e => by subst e; simp at heq
        exact hpair id id' u v hne_id hlook hg (by omega)
    have habs_le : absSumCnt cnt ((Ω.erase id).pushAbsList As).abs ≤ 1 := by
      simp only [State.pushAbsList, State.erase, absSumCnt_append, habs_z]
      omega
    refine ⟨fun id' v hg => by have := henv_z id' v hg; omega,
      fun _ id₂ _ v₂ _ _ h₂ _ => henv_z id₂ v₂ h₂,
      habs_le,
      fun ⟨⟨id', v, hg, hp⟩, _⟩ => by have := henv_z id' v hg; omega⟩

theorem absSumCnt_removeAbs_le (cnt : Val → Nat) (As : List RegionAbs) (absId : AbsId) :
    absSumCnt cnt (As.filter (fun B => B.absId != absId)) ≤ absSumCnt cnt As := by
  induction As with
  | nil => simp [absSumCnt]
  | cons B Bs ih =>
    by_cases hB : (B.absId != absId) = Bool.true
    · simp only [List.filter_cons, hB, ite_true, absSumCnt_cons]; omega
    · have hf : (B.absId != absId) = Bool.false := Bool.eq_false_iff.mpr hB
      simp only [List.filter_cons, hf, Bool.false_eq_true, ite_false, absSumCnt_cons]; omega

theorem absSumCnt_removeAbs_add_of_find (cnt : Val → Nat) {As : List RegionAbs}
    {absId : AbsId} {A : RegionAbs}
    (hfind : As.find? (fun B => B.absId == absId) = some A) :
    absSumCnt cnt (As.filter (fun B => B.absId != absId)) + listSumCnt cnt A.vals ≤ absSumCnt cnt As := by
  induction As with
  | nil => simp at hfind
  | cons B Bs ih =>
    by_cases hEq : (B.absId == absId) = Bool.true
    · simp only [List.find?_cons, hEq] at hfind
      injection hfind with hAB; subst hAB
      have hbne : (B.absId != absId) = Bool.false := by simp [bne, hEq]
      have hsub := absSumCnt_removeAbs_le cnt Bs absId
      simp only [List.filter_cons, hbne, Bool.false_eq_true, ite_false, absSumCnt_cons] at hsub ⊢
      omega
    · have hfalse : (B.absId == absId) = Bool.false := Bool.eq_false_iff.mpr hEq
      have hbne : (B.absId != absId) = Bool.true := by simp [bne, hfalse]
      simp only [List.find?_cons, hfalse] at hfind
      have hih := ih hfind
      simp only [List.filter_cons, hbne, ite_true, absSumCnt_cons] at hih ⊢
      omega

theorem toAbs_absSumCnt_le {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    (hplain_empty : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → cnt w ≤ cnt w)
    {v : Val} {As : List RegionAbs} (htoAbs : ToAbs v As)
    (hemp : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → 0 ≤ cnt w) :
    absSumCnt cnt As ≤ cnt v := by
  let _ := hplain_empty; let _ := hemp
  have hflat : ∀ Xs : List RegionAbs, listSumCnt cnt (Xs.flatMap RegionAbs.vals) = absSumCnt cnt Xs := by
    intro Xs
    induction Xs with
    | nil => simp [listSumCnt, absSumCnt]
    | cons B Bs ihB =>
      simp only [List.flatMap_cons, listSumCnt_append, absSumCnt_cons, ihB]
  induction htoAbs with
  | empty _ => simp [absSumCnt]
  | plain absId regions _ => simp [absSumCnt, listSumCnt]
  | sumLeft _ ih => rw [hadd.left_eq]; exact ih
  | sumRight _ ih => rw [hadd.right_eq]; exact ih
  | pair _ _ _ ih_l ih_r =>
    rw [absSumCnt_append, hadd.pair_add]; omega
  | sharedBorrow _ _ ℓ τ => simp [absSumCnt, listSumCnt, hadd.borrowShr_zero]
  | sharedLoan _ _ ℓ w => simp [absSumCnt, listSumCnt, hadd.loanShr_eq]
  | mutLoan _ _ ℓ τ => simp [absSumCnt, listSumCnt]
  | @mutBorrow ℓ w As_in absId regions τ _ _ _ _ _ ih =>
    have hfl := hflat As_in
    have hign : cnt (.borrowMut ℓ (.ignored τ)) ≤ cnt (.borrowMut ℓ w) - cnt w := by
      have hd := hadd.borrowMut_diff ℓ w (.ignored τ)
      have hge := hadd.borrowMut_ge ℓ w
      rw [hadd.ignored_zero] at hd
      omega
    have hge := hadd.borrowMut_ge ℓ w
    have hcons : absSumCnt cnt [{ absId := absId, regions := regions, vals := .borrowMut ℓ (.ignored τ) :: As_in.flatMap RegionAbs.vals, projs := As_in.flatMap RegionAbs.projs }] =
        cnt (.borrowMut ℓ (.ignored τ)) + listSumCnt cnt (As_in.flatMap RegionAbs.vals) := by
      simp [absSumCnt, listSumCnt]
    rw [hcons, hfl]
    omega
  | symB _ _ _ _ _ _ => simp [absSumCnt, listSumCnt]

theorem mergeAbs_listSumCnt_le (cnt : Val → Nat) {A₀ A₁ A : RegionAbs}
    (hmerge : MergeAbs A₀ A₁ A) :
    listSumCnt cnt A.vals ≤ listSumCnt cnt A₀.vals + listSumCnt cnt A₁.vals := by
  induction hmerge with
  | union B₀ B₁ _ => simp [listSumCnt_append]
  | @mutCancel B₀ B₁ B ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have h₀ : listSumCnt cnt B₀.vals = listSumCnt cnt pre₀ + cnt (.loanMut ℓ τ) + listSumCnt cnt suf₀ := by
      simp [hvals₀, listSumCnt, Nat.add_assoc]
    have h₁ : listSumCnt cnt B₁.vals = listSumCnt cnt pre₁ + cnt (.borrowMut ℓ (.ignored τ)) + listSumCnt cnt suf₁ := by
      simp [hvals₁, listSumCnt, Nat.add_assoc]
    have h₀' : listSumCnt cnt { B₀ with vals := pre₀ ++ suf₀ }.vals = listSumCnt cnt pre₀ + listSumCnt cnt suf₀ :=
      listSumCnt_append cnt pre₀ suf₀
    have h₁' : listSumCnt cnt { B₁ with vals := pre₁ ++ suf₁ }.vals = listSumCnt cnt pre₁ + listSumCnt cnt suf₁ :=
      listSumCnt_append cnt pre₁ suf₁
    omega
  | @sharedCancel B₀ B₁ B ℓ τ v pre₁ suf₁ _ hvals₁ _ ih =>
    have h₁ : listSumCnt cnt B₁.vals = listSumCnt cnt pre₁ + cnt (.borrowShr ℓ τ) + listSumCnt cnt suf₁ := by
      simp [hvals₁, listSumCnt, Nat.add_assoc]
    have h₁' : listSumCnt cnt { B₁ with vals := pre₁ ++ suf₁ }.vals = listSumCnt cnt pre₁ + listSumCnt cnt suf₁ :=
      listSumCnt_append cnt pre₁ suf₁
    omega
  | projCancel _ _ _ _ _ ih => exact ih

theorem IsZeroOf.of_update_zero {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hz : IsZeroOf cnt Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hw : cnt w = 0) :
    IsZeroOf cnt Ω' := by
  obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, v₀', hv₀, rfl, hle, heq⟩ := hfalse hin
    have hv₀_z := hz.1 id v₀ hv₀
    refine ⟨fun id' z hg => ?_, hz.2⟩
    by_cases he : id' = id
    · subst he; rw [State.set_self] at hg; injection hg with hz'; subst hz'; omega
    · rw [State.set_ne _ _ he] at hg; exact hz.1 id' z hg
  | true =>
    obtain ⟨henv, hle, heq⟩ := htrue hin
    have habs_z := hz.2
    exact ⟨fun id' z hg => hz.1 id' z (by simpa [State.get?, henv] using hg), by omega⟩

theorem rewriteBorrowShr_preserves_isZeroOf {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hz : IsZeroOf cnt Ω₀) : IsZeroOf cnt Ω₁ := by
  induction hrew with
  | refl => exact hz
  | step _ hlook hupd huniq ih =>
    exact ih.of_update_zero hadd hlook hupd huniq (hadd.borrowShr_zero ℓ₁ _)

theorem rewriteBorrowShrRes_preserves_isZeroOf {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hz : IsZeroOf cnt Ω₀) : IsZeroOf cnt Ω₁ := by
  induction hrew with
  | refl => exact hz
  | stepShr _ hlook hupd huniq ih =>
    exact ih.of_update_zero hadd hlook hupd huniq (hadd.borrowShr_zero ℓ₁ _)
  | stepRes _ hlook hupd huniq ih =>
    exact ih.of_update_zero hadd hlook hupd huniq (hadd.borrowRes_zero ℓ₁ _)

theorem rewriteBorrowShr_preserves_atMostOneOf {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hamo : AtMostOneOf cnt Ω₀) : AtMostOneOf cnt Ω₁ := by
  induction hrew with
  | refl => exact hamo
  | step _ hlook hupd huniq ih =>
    exact ih.of_update_le hadd hlook hupd huniq
      (by rw [hadd.borrowShr_zero, hadd.borrowShr_zero]; exact Nat.le_refl 0)

theorem rewriteBorrowShrRes_preserves_atMostOneOf {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hamo : AtMostOneOf cnt Ω₀) : AtMostOneOf cnt Ω₁ := by
  induction hrew with
  | refl => exact hamo
  | stepShr _ hlook hupd huniq ih =>
    exact ih.of_update_le hadd hlook hupd huniq
      (by rw [hadd.borrowShr_zero, hadd.borrowShr_zero]; exact Nat.le_refl 0)
  | stepRes _ hlook hupd huniq ih =>
    exact ih.of_update_le hadd hlook hupd huniq
      (by rw [hadd.borrowRes_zero, hadd.borrowRes_zero]; exact Nat.le_refl 0)

theorem rewriteBorrowShrList_preserves_isZeroOf {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrList splits Ω₀ Ω₁)
    (hz : IsZeroOf cnt Ω₀) : IsZeroOf cnt Ω₁ := by
  induction hrew with
  | nil _ => exact hz
  | cons hstep _ ih => exact ih (rewriteBorrowShr_preserves_isZeroOf hadd hstep hz)

theorem rewriteBorrowShrList_preserves_atMostOneOf {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrList splits Ω₀ Ω₁)
    (hamo : AtMostOneOf cnt Ω₀) : AtMostOneOf cnt Ω₁ := by
  induction hrew with
  | nil _ => exact hamo
  | cons hstep _ ih => exact ih (rewriteBorrowShr_preserves_atMostOneOf hadd hstep hamo)

theorem atMostOneOf_mergeAbs {cnt : Val → Nat} {Ω_l : State} {A₀ A₁ A : RegionAbs}
    (hamo : AtMostOneOf cnt Ω_l)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbs A₀ A₁ A) :
    AtMostOneOf cnt (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have hA₁_rem : (Ω_l.removeAbs A₀.absId).findAbs? A₁.absId = some A₁ := by
    rw [State.findAbs?_removeAbs_ne Ω_l hne.symm, hA₁]
  have hb₀ := absSumCnt_removeAbs_add_of_find cnt hA₀
  have hb₁ := absSumCnt_removeAbs_add_of_find cnt (As := (Ω_l.removeAbs A₀.absId).abs) hA₁_rem
  have hm := mergeAbs_listSumCnt_le cnt hmerge
  have hsingle : absSumCnt cnt [A] = listSumCnt cnt A.vals := by simp [absSumCnt]
  have habs_le : absSumCnt cnt (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).abs ≤
      absSumCnt cnt Ω_l.abs := by
    simp only [State.pushAbs, absSumCnt_append, hsingle]
    simp only [State.removeAbs] at hb₀ hb₁ ⊢
    omega
  refine ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩

/-! ## 3. `ValHoleAdditive`, `countLoanShr`, and `countBorrowShrRes` -/

structure ValHoleAdditive (cnt : Val → Nat) : Prop where
  pair_add : ∀ v₀ v₁, cnt (.pair v₀ v₁) = cnt v₀ + cnt v₁
  left_eq : ∀ v τ, cnt (.left v τ) = cnt v
  right_eq : ∀ v τ, cnt (.right v τ) = cnt v
  borrowMut_ge : ∀ ℓ v, cnt v ≤ cnt (.borrowMut ℓ v)
  borrowMut_diff : ∀ ℓ v w, cnt (.borrowMut ℓ w) + cnt v = cnt (.borrowMut ℓ v) + cnt w
  loanShr_ge : ∀ ℓ v, cnt v ≤ cnt (.loanShr ℓ v)
  loanShr_diff : ∀ ℓ v w, cnt (.loanShr ℓ w) + cnt v = cnt (.loanShr ℓ v) + cnt w

theorem ValStepAdditive.toHoleAdditive {cnt : Val → Nat} (h : ValStepAdditive cnt) :
    ValHoleAdditive cnt where
  pair_add := h.pair_add
  left_eq := h.left_eq
  right_eq := h.right_eq
  borrowMut_ge := h.borrowMut_ge
  borrowMut_diff := h.borrowMut_diff
  loanShr_ge ℓ v := by rw [h.loanShr_eq]; exact Nat.le_refl _
  loanShr_diff ℓ v w := by rw [h.loanShr_eq, h.loanShr_eq]; omega

def Val.countLoanShr (ℓ : Loan) : Val → Nat
  | .loanShr ℓ' v => (if ℓ == ℓ' then 1 else 0) + v.countLoanShr ℓ
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => 0
  | .left v _ | .right v _ | .borrowMut _ v => v.countLoanShr ℓ
  | .pair v₀ v₁ => v₀.countLoanShr ℓ + v₁.countLoanShr ℓ

def Val.countBorrowShrRes (ℓ : Loan) : Val → Nat
  | .borrowShr ℓ' _ | .borrowRes ℓ' _ => if ℓ == ℓ' then 1 else 0
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .sym _ _ | .symB _ _ | .ignored _ => 0
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.countBorrowShrRes ℓ
  | .pair v₀ v₁ => v₀.countBorrowShrRes ℓ + v₁.countBorrowShrRes ℓ

theorem valHoleAdditive_countLoanShr (ℓ : Loan) : ValHoleAdditive (Val.countLoanShr ℓ) where
  pair_add _ _ := rfl
  left_eq _ _ := rfl
  right_eq _ _ := rfl
  borrowMut_ge _ _ := Nat.le_refl _
  borrowMut_diff _ _ _ := by simp [Val.countLoanShr]; omega
  loanShr_ge _ _ := by simp [Val.countLoanShr]
  loanShr_diff _ _ _ := by simp [Val.countLoanShr]; omega

theorem valHoleAdditive_countBorrowShrRes (ℓ : Loan) :
    ValHoleAdditive (Val.countBorrowShrRes ℓ) where
  pair_add _ _ := rfl
  left_eq _ _ := rfl
  right_eq _ _ := rfl
  borrowMut_ge _ _ := Nat.le_refl _
  borrowMut_diff _ _ _ := by simp [Val.countBorrowShrRes]; omega
  loanShr_ge _ _ := Nat.le_refl _
  loanShr_diff _ _ _ := by simp [Val.countBorrowShrRes]; omega

theorem state_update_hole_balance {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω) :
    (h.insideAbs = Bool.false →
      ∃ id v₀ v₀', Ω id = some v₀ ∧ Ω' = Ω.set id v₀' ∧
        cnt u ≤ cnt v₀ ∧ cnt v₀' + cnt u = cnt v₀ + cnt w) ∧
    (h.insideAbs = Bool.true →
      Ω'.env = Ω.env ∧ cnt u ≤ absSumCnt cnt Ω.abs ∧
        absSumCnt cnt Ω'.abs + cnt u = absSumCnt cnt Ω.abs + cnt w) := by
  induction h generalizing u w Ω' with
  | id id =>
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd
    subst hupd
    refine ⟨fun _ => ⟨id, u, w, hlook, rfl, Nat.le_refl _, by omega⟩,
      fun hc => by simp [Hole.insideAbs] at hc⟩
  | abs absId idx =>
    simp only [State.lookup, State.update] at hlook hupd
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook hupd
      have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook).1
      simp only [hlt, ite_true, Option.some.injEq] at hupd
      subst hupd
      obtain ⟨hle_set, heq_set⟩ := listSumCnt_set_eq cnt w hlook
      obtain ⟨hle_abs, heq_abs⟩ := absSumCnt_updateAbsVals_eq cnt (A.vals.set idx w) hA huniq
      refine ⟨fun hc => by simp [Hole.insideAbs] at hc,
        fun _ => ⟨rfl, Nat.le_trans hle_set hle_abs, by simp only [State.updateAbsVals]; omega⟩⟩
  | step h δ ih =>
    have huniq_h : h.UniqueAbsIn Ω := huniq
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; injection hlook with hu; subst hu; rw [hpair] at hupd
      obtain ⟨hf, ht⟩ := ih hpair hupd huniq_h
      have hp := hadd.pair_add v₀ v₁; have hp' := hadd.pair_add w v₁
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by omega, by omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by omega, by omega⟩⟩
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; injection hlook with hu; subst hu; rw [hpair] at hupd
      obtain ⟨hf, ht⟩ := ih hpair hupd huniq_h
      have hp := hadd.pair_add v₀ v₁; have hp' := hadd.pair_add v₀ w
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by omega, by omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by omega, by omega⟩⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; injection hlook with hu; subst hu; rw [hleft] at hupd
      obtain ⟨hf, ht⟩ := ih hleft hupd huniq_h
      have hl := hadd.left_eq v₀ τ₁; have hl' := hadd.left_eq w τ₁
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by omega, by omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by omega, by omega⟩⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; injection hlook with hu; subst hu; rw [hright] at hupd
      obtain ⟨hf, ht⟩ := ih hright hupd huniq_h
      have hr := hadd.right_eq v₀ τ₀; have hr' := hadd.right_eq w τ₀
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by omega, by omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by omega, by omega⟩⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; injection hlook with hu; subst hu; rw [hbor] at hupd
      obtain ⟨hf, ht⟩ := ih hbor hupd huniq_h
      have hbge := hadd.borrowMut_ge ℓ v₀; have hbd := hadd.borrowMut_diff ℓ v₀ w
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by omega, by omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by omega, by omega⟩⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; injection hlook with hu; subst hu; rw [hloan] at hupd
      obtain ⟨hf, ht⟩ := ih hloan hupd huniq_h
      have hlge := hadd.loanShr_ge ℓ v₀; have hld := hadd.loanShr_diff ℓ v₀ w
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by omega, by omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by omega, by omega⟩⟩

theorem IsZeroOf.not_of_lookup_pos {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {Ω : State} {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) (huniq : h.UniqueAbsIn Ω) (hpos : 1 ≤ cnt u) :
    ¬ IsZeroOf cnt Ω := by
  obtain ⟨Ω', hupd, _⟩ := State.update_lookup_self hlook u
  obtain ⟨hf, ht⟩ := state_update_hole_balance hadd hlook hupd huniq
  intro hz
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, _, hv₀, _, hle, _⟩ := hf hin
    have := hz.1 id v₀ hv₀; omega
  | true =>
    obtain ⟨_, hle, _⟩ := ht hin
    have := hz.2; omega

theorem IsZeroOf.iff_of_update_eq {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') (huniq : h.UniqueAbsIn Ω)
    (heq_cnt : cnt w = cnt u) :
    IsZeroOf cnt Ω' ↔ IsZeroOf cnt Ω := by
  obtain ⟨hf, ht⟩ := state_update_hole_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id₀, v₀, v₀', hv₀, rfl, _, heq⟩ := hf hin
    have hv_eq : cnt v₀' = cnt v₀ := by omega
    constructor
    · rintro ⟨henv', habs'⟩
      refine ⟨fun id' v hg => ?_, habs'⟩
      by_cases hid : id' = id₀
      · subst hid; rw [hv₀] at hg; cases hg; have := henv' id' v₀' (State.set_self Ω id' v₀'); omega
      · exact henv' id' v (by rw [State.set_ne Ω v₀' hid, hg])
    · rintro ⟨henv, habs⟩
      refine ⟨fun id' v hg => ?_, habs⟩
      by_cases hid : id' = id₀
      · subst hid; rw [State.set_self] at hg; cases hg; have := henv id' v₀ hv₀; omega
      · rw [State.set_ne Ω v₀' hid] at hg; exact henv id' v hg
  | true =>
    obtain ⟨henv, _, heq⟩ := ht hin
    have hget : ∀ id, Ω' id = Ω id := fun id => by simp [State.get?, henv]
    have habs_eq : absSumCnt cnt Ω'.abs = absSumCnt cnt Ω.abs := by omega
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun id v hg => h1 id v (by rwa [hget]), by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun id v hg => h1 id v (by rwa [← hget]), by omega⟩

theorem Val.containsLoanShr_iff_countLoanShr_pos {v : Val} {ℓ : Loan} :
    v.containsLoanShr ℓ = Bool.true ↔ 1 ≤ v.countLoanShr ℓ := by
  induction v with
  | loanShr ℓ' v ih =>
    simp only [Val.containsLoanShr, Val.countLoanShr, Bool.or_eq_true]
    by_cases hEq : (ℓ == ℓ') = Bool.true
    · simp [hEq]
    · simp only [Bool.not_eq_true] at hEq; simp [hEq, ih]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.containsLoanShr, Val.countLoanShr]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoanShr, Val.countLoanShr, Bool.or_eq_true, ih₀, ih₁]; omega

theorem Val.containsBorrowShrRes_iff_countBorrowShrRes_pos {v : Val} {ℓ : Loan} :
    v.containsBorrowShrRes ℓ = Bool.true ↔ 1 ≤ v.countBorrowShrRes ℓ := by
  induction v with
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp only [Val.containsBorrowShrRes, Val.countBorrowShrRes]
    cases ℓ == ℓ' <;> simp
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.containsBorrowShrRes, Val.countBorrowShrRes]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Val.countBorrowShrRes, Bool.or_eq_true, ih₀, ih₁]; omega

theorem isZeroOf_iff_not_exists {cnt : Val → Nat} {pred : Val → Bool}
    (hp : ∀ v, pred v = Bool.true ↔ 1 ≤ cnt v) {Ω : State} :
    IsZeroOf cnt Ω ↔
      ¬ ((∃ id v, Ω id = some v ∧ pred v = Bool.true) ∨
         (∃ A ∈ Ω.abs, A.vals.any pred = Bool.true)) := by
  constructor
  · rintro ⟨henv, habs⟩ (⟨id, v, hg, hv⟩ | ⟨A, hA, hAv⟩)
    · have := henv id v hg; have := (hp v).mp hv; omega
    · simp only [List.any_eq_true] at hAv
      obtain ⟨v, hv, hvp⟩ := hAv
      have hAz : listSumCnt cnt A.vals = 0 :=
        list_sum_eq_zero_iff.mp habs (listSumCnt cnt A.vals) (List.mem_map_of_mem hA)
      have hvz : cnt v = 0 := list_sum_eq_zero_iff.mp hAz (cnt v) (List.mem_map_of_mem hv)
      have := (hp v).mp hvp; omega
  · intro hno
    refine ⟨fun id v hg => ?_, list_sum_eq_zero_iff.mpr fun n hn => ?_⟩
    · cases hc : cnt v with
      | zero => rfl
      | succ _ => exact False.elim (hno (Or.inl ⟨id, v, hg, (hp v).mpr (by omega)⟩))
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hn
      refine list_sum_eq_zero_iff.mpr fun m hm => ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
      cases hc : cnt v with
      | zero => rfl
      | succ _ =>
        exact False.elim (hno (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, (hp v).mpr (by omega)⟩⟩))

theorem isZeroOf_countBorrowMut_iff {Ω : State} {ℓ : Loan} :
    IsZeroOf (Val.countBorrowMut ℓ) Ω ↔ ¬ Ω.containsBorrowMut ℓ :=
  isZeroOf_iff_not_exists (fun _ => Val.containsBorrowMut_iff_countBorrowMut_pos)

theorem isZeroOf_countLoanShr_iff {Ω : State} {ℓ : Loan} :
    IsZeroOf (Val.countLoanShr ℓ) Ω ↔ ¬ Ω.containsLoanShr ℓ :=
  isZeroOf_iff_not_exists (fun _ => Val.containsLoanShr_iff_countLoanShr_pos)

theorem isZeroOf_countBorrowShrRes_iff {Ω : State} {ℓ : Loan} :
    IsZeroOf (Val.countBorrowShrRes ℓ) Ω ↔ ¬ Ω.containsBorrowShrRes ℓ :=
  isZeroOf_iff_not_exists (fun _ => Val.containsBorrowShrRes_iff_countBorrowShrRes_pos)

/-! ## 4. Shared-Loan Pointee Type Counting (`badLoanShrTy`, `badBorrowShrResTy`) -/

/-- Count of `loan^s ℓ u` nodes in `v` whose inner value `u` violates `EqUpToRegions u.ty τ_ref`. -/
def Val.badLoanShrTy (ℓ : Loan) (τ_ref : Ty) : Val → Nat
  | .loanShr ℓ' u =>
    (if ℓ == ℓ' && !decide (EqUpToRegions u.ty τ_ref) then 1 else 0) + u.badLoanShrTy ℓ τ_ref
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => 0
  | .left u _ | .right u _ | .borrowMut _ u => u.badLoanShrTy ℓ τ_ref
  | .pair u₀ u₁ => u₀.badLoanShrTy ℓ τ_ref + u₁.badLoanShrTy ℓ τ_ref

/-- Count of `borrow^{s,r} ℓ τ` nodes in `v` violating `EqUpToRegions τ τ_ref`. -/
def Val.badBorrowShrResTy (ℓ : Loan) (τ_ref : Ty) : Val → Nat
  | .borrowShr ℓ' τ | .borrowRes ℓ' τ =>
    if ℓ == ℓ' && !decide (EqUpToRegions τ τ_ref) then 1 else 0
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .sym _ _ | .symB _ _ | .ignored _ => 0
  | .left u _ | .right u _ | .borrowMut _ u | .loanShr _ u => u.badBorrowShrResTy ℓ τ_ref
  | .pair u₀ u₁ => u₀.badBorrowShrResTy ℓ τ_ref + u₁.badBorrowShrResTy ℓ τ_ref

theorem Val.badLoanShrTy_le_countLoanShr (ℓ : Loan) (τ_ref : Ty) (v : Val) :
    v.badLoanShrTy ℓ τ_ref ≤ v.countLoanShr ℓ := by
  induction v with
  | loanShr ℓ' u ih =>
    simp only [Val.badLoanShrTy, Val.countLoanShr]
    cases ℓ == ℓ' <;> simp only [Bool.false_and, Bool.true_and, ↓reduceIte]
    · omega
    · split <;> omega
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => simp [Val.badLoanShrTy]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ => simp only [Val.badLoanShrTy, Val.countLoanShr]; omega

theorem Val.badBorrowShrResTy_le_countBorrowShrRes (ℓ : Loan) (τ_ref : Ty) (v : Val) :
    v.badBorrowShrResTy ℓ τ_ref ≤ v.countBorrowShrRes ℓ := by
  induction v with
  | borrowShr ℓ' τ | borrowRes ℓ' τ =>
    simp only [Val.badBorrowShrResTy, Val.countBorrowShrRes]
    cases ℓ == ℓ' <;> simp only [Bool.false_and, Bool.true_and, ↓reduceIte]
    · omega
    · split <;> omega
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ => simp [Val.badBorrowShrResTy]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ => simp only [Val.badBorrowShrResTy, Val.countBorrowShrRes]; omega

theorem IsZeroOf.mono {c₁ c₂ : Val → Nat} (hle : ∀ v, c₁ v ≤ c₂ v) {Ω : State}
    (hz : IsZeroOf c₂ Ω) : IsZeroOf c₁ Ω := by
  refine ⟨fun id v hg => by have := hle v; have := hz.1 id v hg; omega,
    list_sum_eq_zero_iff.mpr fun n hn => ?_⟩
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hn
  have hAz : listSumCnt c₂ A.vals = 0 :=
    list_sum_eq_zero_iff.mp hz.2 (listSumCnt c₂ A.vals) (List.mem_map_of_mem hA)
  refine list_sum_eq_zero_iff.mpr fun m hm => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
  have hvz : c₂ v = 0 := list_sum_eq_zero_iff.mp hAz (c₂ v) (List.mem_map_of_mem hv)
  have := hle v; omega

theorem valHoleAdditive_badBorrowShrResTy (ℓ : Loan) (τ_ref : Ty) :
    ValHoleAdditive (Val.badBorrowShrResTy ℓ τ_ref) where
  pair_add _ _ := rfl
  left_eq _ _ := rfl
  right_eq _ _ := rfl
  borrowMut_ge _ _ := Nat.le_refl _
  borrowMut_diff _ _ _ := by simp [Val.badBorrowShrResTy]; omega
  loanShr_ge _ _ := Nat.le_refl _
  loanShr_diff _ _ _ := by simp [Val.badBorrowShrResTy]; omega

theorem IsZeroOf.of_hole_update_le {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hz : IsZeroOf cnt Ω) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hle_cnt : cnt w ≤ cnt u) :
    IsZeroOf cnt Ω' := by
  obtain ⟨hf, ht⟩ := state_update_hole_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id₀, v₀, v₀', hv₀, rfl, hle, heq⟩ := hf hin
    have hv₀_z := hz.1 id₀ v₀ hv₀
    refine ⟨fun id' z hg => ?_, hz.2⟩
    by_cases he : id' = id₀
    · subst he; rw [State.set_self] at hg; injection hg with hz'; subst hz'; omega
    · rw [State.set_ne _ _ he] at hg; exact hz.1 id' z hg
  | true =>
    obtain ⟨henv, hle, heq⟩ := ht hin
    have := hz.2
    exact ⟨fun id' z hg => hz.1 id' z (by simpa [State.get?, henv] using hg), by omega⟩

theorem decide_eqUpToRegions_congr {τ₁ τ₂ τ_ref : Ty} (h : EqUpToRegions τ₁ τ₂) :
    decide (EqUpToRegions τ₁ τ_ref) = decide (EqUpToRegions τ₂ τ_ref) := by
  by_cases h₁ : EqUpToRegions τ₁ τ_ref
  · have h₂ : EqUpToRegions τ₂ τ_ref := h.symm.trans h₁
    simp [h₁, h₂]
  · have h₂ : ¬ EqUpToRegions τ₂ τ_ref := fun h₂ => h₁ (h.trans h₂)
    simp [h₁, h₂]

theorem state_update_badLoanShrTy_balance (ℓ : Loan) (τ_ref : Ty)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hcond : h.insideSharedValue = Bool.false ∨ EqUpToRegions u.ty w.ty) :
    let cnt := Val.badLoanShrTy ℓ τ_ref
    (h.insideAbs = Bool.false →
      ∃ id v₀ v₀', Ω id = some v₀ ∧ Ω' = Ω.set id v₀' ∧
        cnt u ≤ cnt v₀ ∧ cnt v₀' + cnt u = cnt v₀ + cnt w) ∧
    (h.insideAbs = Bool.true →
      Ω'.env = Ω.env ∧ cnt u ≤ absSumCnt cnt Ω.abs ∧
        absSumCnt cnt Ω'.abs + cnt u = absSumCnt cnt Ω.abs + cnt w) := by
  intro cnt
  induction h generalizing u w Ω' with
  | id id =>
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd
    subst hupd
    exact ⟨fun _ => ⟨id, u, w, hlook, rfl, Nat.le_refl _, by omega⟩,
      fun hc => by simp [Hole.insideAbs] at hc⟩
  | abs absId idx =>
    simp only [State.lookup, State.update] at hlook hupd
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook hupd
      have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook).1
      simp only [hlt, ite_true, Option.some.injEq] at hupd; subst hupd
      obtain ⟨hle_set, heq_set⟩ := listSumCnt_set_eq cnt w hlook
      obtain ⟨hle_abs, heq_abs⟩ := absSumCnt_updateAbsVals_eq cnt (A.vals.set idx w) hA huniq
      exact ⟨fun hc => by simp [Hole.insideAbs] at hc,
        fun _ => ⟨rfl, Nat.le_trans hle_set hle_abs, by simp only [State.updateAbsVals]; omega⟩⟩
  | step h δ ih =>
    have huniq_h : h.UniqueAbsIn Ω := huniq
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; injection hlook with hu; subst hu; rw [hpair] at hupd
      have hc' : h.insideSharedValue = Bool.false ∨ EqUpToRegions (Val.pair v₀ v₁).ty (Val.pair w v₁).ty :=
        hcond.imp (by simp [Hole.insideSharedValue, ValStep.isShared]) (fun ht => .pair ht (.refl _))
      obtain ⟨hf, ht⟩ := ih hpair hupd huniq_h hc'
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by simp only [cnt, Val.badLoanShrTy] at *; omega, by simp only [cnt, Val.badLoanShrTy] at *; omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by simp only [cnt, Val.badLoanShrTy] at *; omega, by simp only [cnt, Val.badLoanShrTy] at *; omega⟩⟩
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; injection hlook with hu; subst hu; rw [hpair] at hupd
      have hc' : h.insideSharedValue = Bool.false ∨ EqUpToRegions (Val.pair v₀ v₁).ty (Val.pair v₀ w).ty :=
        hcond.imp (by simp [Hole.insideSharedValue, ValStep.isShared]) (fun ht => .pair (.refl _) ht)
      obtain ⟨hf, ht⟩ := ih hpair hupd huniq_h hc'
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by simp only [cnt, Val.badLoanShrTy] at *; omega, by simp only [cnt, Val.badLoanShrTy] at *; omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by simp only [cnt, Val.badLoanShrTy] at *; omega, by simp only [cnt, Val.badLoanShrTy] at *; omega⟩⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; injection hlook with hu; subst hu; rw [hleft] at hupd
      have hc' : h.insideSharedValue = Bool.false ∨ EqUpToRegions (Val.left v₀ τ₁).ty (Val.left w τ₁).ty :=
        hcond.imp (by simp [Hole.insideSharedValue, ValStep.isShared]) (fun ht => .sum ht (.refl _))
      obtain ⟨hf, ht⟩ := ih hleft hupd huniq_h hc'
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by simp only [cnt, Val.badLoanShrTy] at *; omega, by simp only [cnt, Val.badLoanShrTy] at *; omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by simp only [cnt, Val.badLoanShrTy] at *; omega, by simp only [cnt, Val.badLoanShrTy] at *; omega⟩⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; injection hlook with hu; subst hu; rw [hright] at hupd
      have hc' : h.insideSharedValue = Bool.false ∨ EqUpToRegions (Val.right v₀ τ₀).ty (Val.right w τ₀).ty :=
        hcond.imp (by simp [Hole.insideSharedValue, ValStep.isShared]) (fun ht => .sum (.refl _) ht)
      obtain ⟨hf, ht⟩ := ih hright hupd huniq_h hc'
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by simp only [cnt, Val.badLoanShrTy] at *; omega, by simp only [cnt, Val.badLoanShrTy] at *; omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by simp only [cnt, Val.badLoanShrTy] at *; omega, by simp only [cnt, Val.badLoanShrTy] at *; omega⟩⟩
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor; injection hlook with hu; subst hu; rw [hbor] at hupd
      have hc' : h.insideSharedValue = Bool.false ∨ EqUpToRegions (Val.borrowMut ℓ' v₀).ty (Val.borrowMut ℓ' w).ty :=
        hcond.imp (by simp [Hole.insideSharedValue, ValStep.isShared]) (fun ht => .refMut 0 0 ht)
      obtain ⟨hf, ht⟩ := ih hbor hupd huniq_h hc'
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by simp only [cnt, Val.badLoanShrTy] at *; omega, by simp only [cnt, Val.badLoanShrTy] at *; omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by simp only [cnt, Val.badLoanShrTy] at *; omega, by simp only [cnt, Val.badLoanShrTy] at *; omega⟩⟩
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan; injection hlook with hu; subst hu; rw [hloan] at hupd
      have hty : EqUpToRegions v₀.ty w.ty := by
        rcases hcond with hns | ht
        · simp [Hole.insideSharedValue, ValStep.isShared] at hns
        · exact ht
      have hdec := decide_eqUpToRegions_congr (τ_ref := τ_ref) hty
      obtain ⟨hf, ht⟩ := ih hloan hupd huniq_h (Or.inr hty)
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by simp only [cnt, Val.badLoanShrTy, hdec] at *; omega, by simp only [cnt, Val.badLoanShrTy, hdec] at *; omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by simp only [cnt, Val.badLoanShrTy, hdec] at *; omega, by simp only [cnt, Val.badLoanShrTy, hdec] at *; omega⟩⟩

theorem not_isZeroOf_badLoanShrTy_of_lookup_pos {ℓ : Loan} {τ_ref : Ty}
    {Ω : State} {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) (huniq : h.UniqueAbsIn Ω)
    (hpos : 1 ≤ u.badLoanShrTy ℓ τ_ref) :
    ¬ IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω := by
  obtain ⟨Ω', hupd, _⟩ := State.update_lookup_self hlook u
  obtain ⟨hf, ht⟩ := state_update_badLoanShrTy_balance ℓ τ_ref hlook hupd huniq (Or.inr (.refl _))
  intro hz
  cases hin : h.insideAbs with
  | false => obtain ⟨id₀, v₀, _, hv₀, _, hle, _⟩ := hf hin; have := hz.1 id₀ v₀ hv₀; omega
  | true => obtain ⟨_, hle, _⟩ := ht hin; have := hz.2; omega

theorem isZeroOf_badLoanShrTy_of_update_le {ℓ : Loan} {τ_ref : Ty}
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hz : IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hcond : h.insideSharedValue = Bool.false ∨ EqUpToRegions u.ty w.ty)
    (hle_cnt : w.badLoanShrTy ℓ τ_ref ≤ u.badLoanShrTy ℓ τ_ref) :
    IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω' := by
  obtain ⟨hf, ht⟩ := state_update_badLoanShrTy_balance ℓ τ_ref hlook hupd huniq hcond
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id₀, v₀, v₀', hv₀, rfl, hle, heq⟩ := hf hin
    have hv₀_z := hz.1 id₀ v₀ hv₀
    refine ⟨fun id' z hg => ?_, hz.2⟩
    by_cases he : id' = id₀
    · subst he; rw [State.set_self] at hg; injection hg with hz'; subst hz'; omega
    · rw [State.set_ne _ _ he] at hg; exact hz.1 id' z hg
  | true =>
    obtain ⟨henv, hle, heq⟩ := ht hin
    have := hz.2
    exact ⟨fun id' z hg => hz.1 id' z (by simpa [State.get?, henv] using hg), by omega⟩

theorem IsZeroOf.of_set_zero_general {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω)
    (id : Ident) {v : Val} (hv : cnt v = 0) : IsZeroOf cnt (Ω.set id v) := by
  refine ⟨fun id' z hg => ?_, hz.2⟩
  by_cases he : id' = id
  · subst he; rw [State.set_self] at hg; injection hg with hz'; subst hz'; exact hv
  · rw [State.set_ne _ _ he] at hg; exact hz.1 id' z hg

theorem IsZeroOf.of_erase {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω) (id : Ident) :
    IsZeroOf cnt (Ω.erase id) := by
  refine ⟨fun id' z hg => ?_, hz.2⟩
  rw [State.erase_apply] at hg; split at hg <;> try contradiction
  exact hz.1 id' z hg

theorem IsZeroOf.of_removeAbs {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω) (absId : AbsId) :
    IsZeroOf cnt (Ω.removeAbs absId) :=
  ⟨hz.1, by have := absSumCnt_removeAbs_le cnt Ω.abs absId; have := hz.2; simp only [State.removeAbs]; omega⟩

theorem IsZeroOf.of_pushAbs_zero {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω)
    {A : RegionAbs} (hA : listSumCnt cnt A.vals = 0) : IsZeroOf cnt (Ω.pushAbs A) := by
  refine ⟨hz.1, ?_⟩
  rw [State.pushAbs, absSumCnt_append, hz.2]
  simp [absSumCnt, hA]

theorem IsZeroOf.of_pushAbsList_zero {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω)
    {As : List RegionAbs} (hAs : absSumCnt cnt As = 0) : IsZeroOf cnt (Ω.pushAbsList As) :=
  ⟨hz.1, by simp [State.pushAbsList, absSumCnt_append, hz.2, hAs]⟩

theorem IsZeroOf.of_updateAbsVals_le {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω)
    {A : RegionAbs} (hA : Ω.findAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    {vals' : List Val} (hle : listSumCnt cnt vals' ≤ listSumCnt cnt A.vals) :
    IsZeroOf cnt (Ω.updateAbsVals A.absId vals') := by
  obtain ⟨hle_abs, heq_abs⟩ := absSumCnt_updateAbsVals_eq cnt vals' hA huniq
  have := hz.2
  exact ⟨hz.1, by simp only [State.updateAbsVals]; omega⟩

theorem IsZeroOf.of_updateAbsProjs {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω)
    (absId : AbsId) (projs' : List AbsProj) :
    IsZeroOf cnt (Ω.updateAbsProjs absId projs') :=
  ⟨hz.1, by simp [hz.2]⟩

theorem AtMostOneOf.of_updateAbsProjs {cnt : Val → Nat} {Ω : State} (hamo : AtMostOneOf cnt Ω)
    (absId : AbsId) (projs' : List AbsProj) :
    AtMostOneOf cnt (Ω.updateAbsProjs absId projs') := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  exact ⟨hcnt, hpair, by simp [habs], by simpa using hcross⟩

theorem IsZeroOf.of_removeWaitsOnAll {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω)
    (aid : AbsId) :
    IsZeroOf cnt (Ω.removeWaitsOnAll aid) :=
  ⟨hz.1, by simp [hz.2]⟩

theorem AtMostOneOf.of_removeWaitsOnAll {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) (aid : AbsId) :
    AtMostOneOf cnt (Ω.removeWaitsOnAll aid) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  exact ⟨hcnt, hpair, by simp [habs], by simpa using hcross⟩

theorem IsZeroOf.of_rewriteWaitsOnAll {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω)
    (a_new a_old : AbsId) :
    IsZeroOf cnt (Ω.rewriteWaitsOnAll a_new a_old) :=
  ⟨hz.1, by simp [hz.2]⟩

theorem AtMostOneOf.of_rewriteWaitsOnAll {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) (a_new a_old : AbsId) :
    AtMostOneOf cnt (Ω.rewriteWaitsOnAll a_new a_old) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  exact ⟨hcnt, hpair, by simp [habs], by simpa using hcross⟩

theorem IsZeroOf.of_updateAbs_le {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω)
    {A : RegionAbs} (hA : Ω.findAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    {vals' : List Val} {projs' : List AbsProj}
    (hle : listSumCnt cnt vals' ≤ listSumCnt cnt A.vals) :
    IsZeroOf cnt (Ω.updateAbs A.absId vals' projs') := by
  obtain ⟨hle_abs, heq_abs⟩ := absSumCnt_updateAbs_eq cnt vals' projs' hA huniq
  have := hz.2
  exact ⟨hz.1, by simp only [State.updateAbs]; omega⟩

theorem AtMostOneOf.of_updateAbs_le {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) {A : RegionAbs} (hA : Ω.findAbs? A.absId = some A)
    (huniq : Ω.UniqueAbsAt A.absId) {vals' : List Val} {projs' : List AbsProj}
    (hle : listSumCnt cnt vals' ≤ listSumCnt cnt A.vals) :
    AtMostOneOf cnt (Ω.updateAbs A.absId vals' projs') := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  obtain ⟨hle_abs, heq_abs⟩ := absSumCnt_updateAbs_eq cnt vals' projs' hA huniq
  exact ⟨hcnt, hpair, by simp only [State.updateAbs]; omega,
    fun ⟨he, ha⟩ => hcross ⟨he, by simp only [State.updateAbs] at ha; omega⟩⟩

theorem IsZeroOf.of_mergeAbs {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω)
    {A₀ A₁ A : RegionAbs} (hA₀ : Ω.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω.findAbs? A₁.absId = some A₁) (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbs A₀ A₁ A) :
    IsZeroOf cnt (((Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) := by
  have hA₁_rem : (Ω.removeAbs A₀.absId).findAbs? A₁.absId = some A₁ := by
    rw [State.findAbs?_removeAbs_ne Ω hne.symm, hA₁]
  have hb₀ := absSumCnt_removeAbs_add_of_find cnt hA₀
  have hb₁ := absSumCnt_removeAbs_add_of_find cnt (As := (Ω.removeAbs A₀.absId).abs) hA₁_rem
  have hm := mergeAbs_listSumCnt_le cnt hmerge
  have := hz.2
  exact (hz.of_removeAbs A₀.absId |>.of_removeAbs A₁.absId).of_pushAbs_zero
    (by simp only [State.removeAbs] at hb₀ hb₁; omega)

end LeanDev.LLBCSharp
