/-
  LLBCSharp HLLC StateWF Counting:
  Counting invariants (`UniqueLoanShr`, `LoanShrClean`) and `findSharedLoanVal?` uniqueness
  for `EnvState.WF` preservation.
-/
import LeanDev.LLBCSharp.StateWF.CountingBase
import LeanDev.LLBCSharp.Basic.Semantics

namespace LeanDev.LLBCSharp

/-! ## 1. `badInShared`, `badLoanShrClean`, `UniqueLoanShr`, and `LoanShrClean` -/

/-- Count subvalues forbidden inside shared loans (`.bot`, `.loanMut`, `.borrowRes`, `.ignored`). -/
def Val.badInShared : Val → Nat
  | .bot _ | .loanMut _ _ | .borrowRes _ _ | .ignored _ => 1
  | .lit _ | .borrowShr _ _ | .sym _ _ => 0
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.badInShared
  | .pair v₀ v₁ => v₀.badInShared + v₁.badInShared

/-- Count shared loans whose payload violates `badInShared = 0`. -/
def Val.badLoanShrClean : Val → Nat
  | .loanShr _ u => u.badInShared + u.badLoanShrClean
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => 0
  | .left u _ | .right u _ | .borrowMut _ u => u.badLoanShrClean
  | .pair u₀ u₁ => u₀.badLoanShrClean + u₁.badLoanShrClean

/-- Every shared loan identifier `ℓ` occurs at most once as `.loanShr ℓ _` across `Ω`. -/
def State.UniqueLoanShr (Ω : State) : Prop :=
  ∀ ℓ : Loan, AtMostOneOf (Val.countLoanShr ℓ) Ω

/-- Every `.loanShr ℓ u` in `Ω` has `u.canTakeImmBor = Bool.true` (`u.badInShared = 0`). -/
def State.LoanShrClean (Ω : State) : Prop :=
  IsZeroOf Val.badLoanShrClean Ω

theorem Val.badInShared_eq_zero_iff_canTakeImmBor {v : Val} :
    v.badInShared = 0 ↔ v.canTakeImmBor = Bool.true := by
  induction v with
  | lit _ | borrowShr _ _ | sym _ _ => simp [Val.badInShared, Val.canTakeImmBor]
  | bot _ | loanMut _ _ | borrowRes _ _ | ignored _ => simp [Val.badInShared, Val.canTakeImmBor]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.badInShared, Val.canTakeImmBor] using ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.badInShared, Val.canTakeImmBor, Bool.and_eq_true, ← ih₀, ← ih₁]
    omega

theorem Val.countLoanShr_eq_zero_of_containsLoanShr_false {v : Val} {ℓ : Loan}
    (h : v.containsLoanShr ℓ = Bool.false) : v.countLoanShr ℓ = 0 := by
  cases hc : v.countLoanShr ℓ with
  | zero => rfl
  | succ n =>
    have hpos : 1 ≤ v.countLoanShr ℓ := by omega
    have htr := (Val.containsLoanShr_iff_countLoanShr_pos (v := v) (ℓ := ℓ)).mpr hpos
    rw [h] at htr; cases htr

theorem Val.badLoanShrClean_eq_zero_of_no_loanShr {v : Val}
    (h : ∀ ℓ, v.containsLoanShr ℓ = Bool.false) : v.badLoanShrClean = 0 := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl
  | loanShr ℓ _ => have := h ℓ; simp [Val.containsLoanShr] at this
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih (fun ℓ => by simpa [Val.containsLoanShr] using h ℓ)
  | pair v₀ v₁ ih₀ ih₁ =>
    have h₀ : ∀ ℓ, v₀.containsLoanShr ℓ = Bool.false := fun ℓ => by
      have := h ℓ; simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at this; exact this.1
    have h₁ : ∀ ℓ, v₁.containsLoanShr ℓ = Bool.false := fun ℓ => by
      have := h ℓ; simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at this; exact this.2
    simp [Val.badLoanShrClean, ih₀ h₀, ih₁ h₁]

theorem Val.containsLoanShr_false_of_canEndMutBor {v : Val} (ℓ : Loan)
    (h : v.canEndMutBor = Bool.true) : v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | borrowShr _ _ | sym _ _ => rfl
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ => simp [Val.canEndMutBor] at h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih (by simpa [Val.canEndMutBor] using h)
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.canEndMutBor, Bool.and_eq_true] at h
    simp [Val.containsLoanShr, ih₀ h.1, ih₁ h.2]

theorem Val.canEndMutBor_of_canTakeMutBor {v : Val}
    (h : v.canTakeMutBor = Bool.true) : v.canEndMutBor = Bool.true := by
  induction v with
  | lit _ | borrowShr _ _ | sym _ _ => rfl
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ => simp [Val.canTakeMutBor] at h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih (by simpa [Val.canTakeMutBor] using h)
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.canTakeMutBor, Bool.and_eq_true] at h
    simp [Val.canEndMutBor, ih₀ h.1, ih₁ h.2]

theorem Val.canTakeImmBor_of_canTakeMutBor {v : Val}
    (h : v.canTakeMutBor = Bool.true) : v.canTakeImmBor = Bool.true := by
  induction v with
  | lit _ | borrowShr _ _ | sym _ _ => rfl
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ => simp [Val.canTakeMutBor] at h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih (by simpa [Val.canTakeMutBor] using h)
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.canTakeMutBor, Bool.and_eq_true] at h
    simp [Val.canTakeImmBor, ih₀ h.1, ih₁ h.2]

theorem Val.canTakeMutBor_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) : v.canTakeMutBor = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at h
  | left _ _ ih | right _ _ ih => exact ih (by simpa [Val.isPlainVal] using h)
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.canTakeMutBor, ih₀ h.1, ih₁ h.2]

theorem Val.containsLoanShr_false_of_hasNoLoansOrBorrows {v : Val} (ℓ : Loan)
    (h : v.hasNoLoansOrBorrows = Bool.true) : v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.hasNoLoansOrBorrows] at h
  | left _ _ ih | right _ _ ih => exact ih (by simpa [Val.hasNoLoansOrBorrows] using h)
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    simp [Val.containsLoanShr, ih₀ h.1, ih₁ h.2]

/-! ## 2. Hole-Update Balance and Positivity for `badLoanShrClean` -/

theorem state_update_badLoanShrClean_le {Ω Ω' : State} {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hcond : h.insideSharedValue = Bool.false ∨ w.badInShared ≤ u.badInShared)
    (hle_clean : w.badLoanShrClean ≤ u.badLoanShrClean) :
    (h.insideAbs = Bool.false →
      ∃ id v₀ v₀', Ω id = some v₀ ∧ Ω' = Ω.set id v₀' ∧
        v₀'.badLoanShrClean ≤ v₀.badLoanShrClean) ∧
    (h.insideAbs = Bool.true →
      Ω'.env = Ω.env ∧
        absSumCnt Val.badLoanShrClean Ω'.abs ≤ absSumCnt Val.badLoanShrClean Ω.abs) := by
  induction h generalizing u w Ω' with
  | id id =>
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd
    subst hupd
    exact ⟨fun _ => ⟨id, u, w, hlook, rfl, hle_clean⟩, fun hc => by simp [Hole.insideAbs] at hc⟩
  | abs absId idx =>
    simp only [State.lookup, State.update] at hlook hupd
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook hupd
      have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook).1
      simp only [hlt, ite_true, Option.some.injEq] at hupd; subst hupd
      obtain ⟨_, heq_set⟩ := listSumCnt_set_eq Val.badLoanShrClean w hlook
      obtain ⟨_, heq_abs⟩ := absSumCnt_updateAbsVals_eq Val.badLoanShrClean (A.vals.set idx w) hA huniq
      exact ⟨fun hc => by simp [Hole.insideAbs] at hc,
        fun _ => ⟨rfl, by simp only [State.updateAbsVals]; omega⟩⟩
  | step h δ ih =>
    have huniq_h : h.UniqueAbsIn Ω := huniq
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; injection hlook with hu; subst hu; rw [hpair] at hupd
      have hc' : h.insideSharedValue = Bool.false ∨ (Val.pair w v₁).badInShared ≤ (Val.pair v₀ v₁).badInShared :=
        hcond.imp (by simp [Hole.insideSharedValue, ValStep.isShared]) (fun hb => by simp [Val.badInShared]; omega)
      exact ih hpair hupd huniq_h hc' (by simp [Val.badLoanShrClean]; omega)
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; injection hlook with hu; subst hu; rw [hpair] at hupd
      have hc' : h.insideSharedValue = Bool.false ∨ (Val.pair v₀ w).badInShared ≤ (Val.pair v₀ v₁).badInShared :=
        hcond.imp (by simp [Hole.insideSharedValue, ValStep.isShared]) (fun hb => by simp [Val.badInShared]; omega)
      exact ih hpair hupd huniq_h hc' (by simp [Val.badLoanShrClean]; omega)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; injection hlook with hu; subst hu; rw [hleft] at hupd
      have hc' : h.insideSharedValue = Bool.false ∨ (Val.left w τ₁).badInShared ≤ (Val.left v₀ τ₁).badInShared :=
        hcond.imp (by simp [Hole.insideSharedValue, ValStep.isShared]) (fun hb => by simpa [Val.badInShared] using hb)
      exact ih hleft hupd huniq_h hc' (by simpa [Val.badLoanShrClean] using hle_clean)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; injection hlook with hu; subst hu; rw [hright] at hupd
      have hc' : h.insideSharedValue = Bool.false ∨ (Val.right w τ₀).badInShared ≤ (Val.right v₀ τ₀).badInShared :=
        hcond.imp (by simp [Hole.insideSharedValue, ValStep.isShared]) (fun hb => by simpa [Val.badInShared] using hb)
      exact ih hright hupd huniq_h hc' (by simpa [Val.badLoanShrClean] using hle_clean)
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor; injection hlook with hu; subst hu; rw [hbor] at hupd
      have hc' : h.insideSharedValue = Bool.false ∨ (Val.borrowMut ℓ' w).badInShared ≤ (Val.borrowMut ℓ' v₀).badInShared :=
        hcond.imp (by simp [Hole.insideSharedValue, ValStep.isShared]) (fun hb => by simpa [Val.badInShared] using hb)
      exact ih hbor hupd huniq_h hc' (by simpa [Val.badLoanShrClean] using hle_clean)
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan; injection hlook with hu; subst hu; rw [hloan] at hupd
      have hb : w.badInShared ≤ v₀.badInShared := by
        rcases hcond with hns | hb
        · simp [Hole.insideSharedValue, ValStep.isShared] at hns
        · exact hb
      exact ih hloan hupd huniq_h (Or.inr (by simpa [Val.badInShared] using hb))
        (by simp [Val.badLoanShrClean]; omega)

theorem isZeroOf_badLoanShrClean_of_update_le {Ω Ω' : State} {h : Hole} {u w : Val}
    (hz : Ω.LoanShrClean) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hcond : h.insideSharedValue = Bool.false ∨ w.badInShared ≤ u.badInShared)
    (hle_clean : w.badLoanShrClean ≤ u.badLoanShrClean) :
    Ω'.LoanShrClean := by
  obtain ⟨hf, ht⟩ := state_update_badLoanShrClean_le hlook hupd huniq hcond hle_clean
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id₀, v₀, v₀', hv₀, rfl, hle⟩ := hf hin
    have hv₀_z := hz.1 id₀ v₀ hv₀
    refine ⟨fun id' z hg => ?_, hz.2⟩
    by_cases he : id' = id₀
    · subst he; rw [State.set_self] at hg; injection hg with hz'; subst hz'; omega
    · rw [State.set_ne _ _ he] at hg; exact hz.1 id' z hg
  | true =>
    obtain ⟨henv, hle⟩ := ht hin
    have := hz.2
    exact ⟨fun id' z hg => hz.1 id' z (by simpa [State.get?, henv] using hg), by omega⟩

theorem not_isZeroOf_badLoanShrClean_of_lookup {Ω : State} {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) (huniq : h.UniqueAbsIn Ω)
    (hbad : 1 ≤ u.badLoanShrClean ∨ (h.insideSharedValue = Bool.true ∧ 1 ≤ u.badInShared)) :
    ¬ Ω.LoanShrClean := by
  induction h generalizing u with
  | id id =>
    simp only [State.lookup, Hole.insideSharedValue, Bool.false_eq_true, false_and, or_false] at hlook hbad
    intro hz; have := hz.1 id u hlook; omega
  | abs absId idx =>
    simp only [State.lookup, Hole.insideSharedValue, Bool.false_eq_true, false_and, or_false] at hlook hbad
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook
      obtain ⟨hle_set, _⟩ := listSumCnt_set_eq Val.badLoanShrClean u hlook
      obtain ⟨hle_abs, _⟩ := absSumCnt_updateAbsVals_eq Val.badLoanShrClean (A.vals.set idx u) hA huniq
      intro hz; have := hz.2; omega
  | step h δ ih =>
    have huniq_h : h.UniqueAbsIn Ω := huniq
    cases δ <;> simp only [State.lookup, Hole.insideSharedValue, ValStep.isShared] at hlook hbad
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; injection hlook with hu; subst hu
      exact ih hpair huniq_h (hbad.imp (by simp [Val.badLoanShrClean]; omega)
        (fun ⟨hs, hb⟩ => ⟨by simpa using hs, by simp [Val.badInShared]; omega⟩))
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; injection hlook with hu; subst hu
      exact ih hpair huniq_h (hbad.imp (by simp [Val.badLoanShrClean]; omega)
        (fun ⟨hs, hb⟩ => ⟨by simpa using hs, by simp [Val.badInShared]; omega⟩))
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; injection hlook with hu; subst hu
      exact ih hleft huniq_h (hbad.imp (by simp [Val.badLoanShrClean])
        (fun ⟨hs, hb⟩ => ⟨by simpa using hs, by simpa [Val.badInShared] using hb⟩))
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; injection hlook with hu; subst hu
      exact ih hright huniq_h (hbad.imp (by simp [Val.badLoanShrClean])
        (fun ⟨hs, hb⟩ => ⟨by simpa using hs, by simpa [Val.badInShared] using hb⟩))
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor; injection hlook with hu; subst hu
      exact ih hbor huniq_h (hbad.imp (by simp [Val.badLoanShrClean])
        (fun ⟨hs, hb⟩ => ⟨by simpa using hs, by simpa [Val.badInShared] using hb⟩))
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan; injection hlook with hu; subst hu
      exact ih hloan huniq_h (Or.inl (by simp only [Val.badLoanShrClean]; rcases hbad with h₁ | ⟨_, h₂⟩ <;> omega))

theorem insideSharedValue_false_of_lookup_badInShared_pos {Ω : State} {h : Hole} {u : Val}
    (hz : Ω.LoanShrClean) (hlook : Ω.lookup h = some u) (huniq : h.UniqueAbsIn Ω)
    (hpos : 1 ≤ u.badInShared) : h.insideSharedValue = Bool.false := by
  cases hs : h.insideSharedValue with
  | false => rfl
  | true => exact False.elim (not_isZeroOf_badLoanShrClean_of_lookup hlook huniq (Or.inr ⟨hs, hpos⟩) hz)

theorem lookup_badLoanShrClean_zero {Ω : State} {h : Hole} {u : Val}
    (hz : Ω.LoanShrClean) (hlook : Ω.lookup h = some u) (huniq : h.UniqueAbsIn Ω) :
    u.badLoanShrClean = 0 := by
  cases hc : u.badLoanShrClean with
  | zero => rfl
  | succ n => exact False.elim (not_isZeroOf_badLoanShrClean_of_lookup hlook huniq (Or.inl (by omega)) hz)

theorem listSumCnt_flatMap_vals (cnt : Val → Nat) (Xs : List RegionAbs) :
    listSumCnt cnt (Xs.flatMap RegionAbs.vals) = absSumCnt cnt Xs := by
  induction Xs with
  | nil => simp [listSumCnt, absSumCnt]
  | cons B Bs ihB => simp only [List.flatMap_cons, listSumCnt_append, absSumCnt_cons, ihB]

theorem toAbs_badLoanShrClean_le {v : Val} {As : List RegionAbs} (htoAbs : ToAbs v As) :
    absSumCnt Val.badLoanShrClean As ≤ v.badLoanShrClean := by
  induction htoAbs with
  | empty _ => simp [absSumCnt]
  | plain _ _ _ | sharedBorrow _ _ _ _ | mutLoan _ _ _ _ | sharedLoan _ _ _ _ =>
    simp [absSumCnt, listSumCnt, Val.badLoanShrClean]
  | sumLeft _ ih | sumRight _ ih => simpa [Val.badLoanShrClean] using ih
  | pair _ _ _ ih₀ ih₁ => rw [absSumCnt_append]; simp only [Val.badLoanShrClean]; omega
  | mutBorrow _ _ _ _ _ ih =>
    simp only [absSumCnt, listSumCnt, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      Val.badLoanShrClean]
    rw [← listSumCnt, listSumCnt_flatMap_vals]; omega

theorem toAbs_countLoanShr_le (ℓ : Loan) {v : Val} {As : List RegionAbs} (htoAbs : ToAbs v As) :
    absSumCnt (Val.countLoanShr ℓ) As ≤ v.countLoanShr ℓ := by
  induction htoAbs with
  | empty _ => simp [absSumCnt]
  | plain _ _ _ | sharedBorrow _ _ _ _ | mutLoan _ _ _ _ | sharedLoan _ _ _ _ =>
    simp [absSumCnt, listSumCnt, Val.countLoanShr]
  | sumLeft _ ih | sumRight _ ih => simpa [Val.countLoanShr] using ih
  | pair _ _ _ ih₀ ih₁ => rw [absSumCnt_append]; simp only [Val.countLoanShr]; omega
  | mutBorrow _ _ _ _ _ ih =>
    simp only [absSumCnt, listSumCnt, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      Val.countLoanShr]
    rw [← listSumCnt, listSumCnt_flatMap_vals]; omega

/-! ## 3. `AtMostOneOf` Combinators for `ValHoleAdditive` Counters -/

theorem AtMostOneOf.of_zero_hole_update {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hz : IsZeroOf cnt Ω) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hw : cnt w ≤ 1) :
    AtMostOneOf cnt Ω' := by
  obtain ⟨hf, ht⟩ := state_update_hole_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, _, hv₀, rfl, _, heq⟩ := hf hin
    have := hz.1 id v₀ hv₀
    exact AtMostOneOf.of_zero_set hz id (by omega)
  | true =>
    obtain ⟨henv, _, heq⟩ := ht hin
    have := hz.2
    have hget : ∀ id, Ω' id = Ω id := fun id => by simp [State.get?, henv]
    exact ⟨fun id v hg => by rw [hget] at hg; have := hz.1 id v hg; omega,
      fun _ id₂ _ v₂ _ _ h₂ _ => by rw [hget] at h₂; exact hz.1 id₂ v₂ h₂,
      by omega,
      fun ⟨⟨id, v, hg, _⟩, _⟩ => by rw [hget] at hg; have := hz.1 id v hg; omega⟩

theorem AtMostOneOf.of_hole_update_le {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hamo : AtMostOneOf cnt Ω) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hle_w : cnt w ≤ cnt u) :
    AtMostOneOf cnt Ω' := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  obtain ⟨hf, ht⟩ := state_update_hole_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id₀, v₀, v₀', hv₀, rfl, hle_u, heq⟩ := hf hin
    have hv₀_le : cnt v₀ ≤ 1 := hcnt id₀ v₀ hv₀
    refine ⟨fun id' v hg => ?_, fun id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁ => ?_, habs, fun ⟨⟨id', v, hg, hp⟩, ha⟩ => ?_⟩
    · by_cases he : id' = id₀
      · subst he; rw [State.set_self] at hg; injection hg with hv; subst hv; omega
      · rw [State.set_ne Ω v₀' he] at hg; exact hcnt id' v hg
    · by_cases he₁ : id₁ = id₀
      · subst he₁; rw [State.set_self] at h₁; injection h₁ with hv₁; subst hv₁
        rw [State.set_ne Ω v₀' hne.symm] at h₂
        exact hpair id₁ id₂ v₀ v₂ hne hv₀ h₂ (by omega)
      · rw [State.set_ne Ω v₀' he₁] at h₁
        by_cases he₂ : id₂ = id₀
        · subst he₂; rw [State.set_self] at h₂; injection h₂ with hv₂; subst hv₂
          have := hpair id₁ id₂ v₁ v₀ hne h₁ hv₀ hp₁; omega
        · rw [State.set_ne Ω v₀' he₂] at h₂; exact hpair id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    · by_cases he : id' = id₀
      · subst he; rw [State.set_self] at hg; injection hg with hv; subst hv
        exact hcross ⟨⟨id', v₀, hv₀, by omega⟩, ha⟩
      · rw [State.set_ne Ω v₀' he] at hg; exact hcross ⟨⟨id', v, hg, hp⟩, ha⟩
  | true =>
    obtain ⟨henv, _, heq⟩ := ht hin
    have hget : ∀ id, Ω' id = Ω id := fun id => by simp [State.get?, henv]
    exact ⟨fun id v hg => hcnt id v (by rwa [← hget]),
      fun id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁ => hpair id₁ id₂ v₁ v₂ hne (by rwa [← hget]) (by rwa [← hget]) hp₁,
      by omega,
      fun ⟨⟨id, v, hg, hp⟩, ha⟩ => hcross ⟨⟨id, v, by rwa [← hget], hp⟩, by omega⟩⟩

theorem AtMostOneOf.zero_of_hole_update_pos {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hamo : AtMostOneOf cnt Ω) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hpos : 1 ≤ cnt u) (hw : cnt w = 0) :
    cnt u = 1 ∧ IsZeroOf cnt Ω' := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  obtain ⟨hf, ht⟩ := state_update_hole_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, v₀', hv₀, rfl, hle_u, heq⟩ := hf hin
    have hv₀_le : cnt v₀ ≤ 1 := hcnt id v₀ hv₀
    refine ⟨by omega, fun id' v hg => ?_, ?_⟩
    · by_cases he : id' = id
      · subst he; rw [State.set_self] at hg; injection hg with hv; subst hv; omega
      · rw [State.set_ne Ω v₀' he] at hg; exact hpair id id' v₀ v (Ne.symm he) hv₀ hg (by omega)
    · simp only [State.set_abs]
      cases hc : absSumCnt cnt Ω.abs with
      | zero => rfl
      | succ n => exfalso; exact hcross ⟨⟨id, v₀, hv₀, by omega⟩, by omega⟩
  | true =>
    obtain ⟨henv, _, heq⟩ := ht hin
    have hget : ∀ id, Ω' id = Ω id := fun id => by simp [State.get?, henv]
    refine ⟨by omega, fun id v hg => ?_, by omega⟩
    rw [hget] at hg
    cases hc : cnt v with
    | zero => rfl
    | succ n => exfalso; exact hcross ⟨⟨id, v, hg, by omega⟩, by omega⟩

theorem AtMostOneOf.of_hole_move_to_set {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {Ω Ω₁ : State} {h : Hole} {u w_h w_id : Val} {id : Ident}
    (hamo : AtMostOneOf cnt Ω) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w_h = some Ω₁)
    (huniq : h.UniqueAbsIn Ω) (hw_h : cnt w_h = 0) (hnone : Ω₁ id = none) (hw_id : cnt w_id ≤ cnt u) :
    AtMostOneOf cnt (Ω₁.set id w_id) := by
  cases hcu : cnt u with
  | zero =>
    exact (hamo.of_hole_update_le hadd hlook hupd huniq (by omega)).of_set_zero hnone (by omega)
  | succ _ =>
    obtain ⟨_, hz₁⟩ := hamo.zero_of_hole_update_pos hadd hlook hupd huniq (by omega) hw_h
    exact AtMostOneOf.of_zero_set hz₁ id (by omega)

theorem AtMostOneOf.of_hole_move_to_pushAbs {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {Ω Ω₁ : State} {h : Hole} {u w_h : Val} {A : RegionAbs}
    (hamo : AtMostOneOf cnt Ω) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w_h = some Ω₁)
    (huniq : h.UniqueAbsIn Ω) (hw_h : cnt w_h = 0) (hA : listSumCnt cnt A.vals ≤ cnt u) :
    AtMostOneOf cnt (Ω₁.pushAbs A) := by
  cases hcu : cnt u with
  | zero =>
    exact (hamo.of_hole_update_le hadd hlook hupd huniq (by omega)).of_pushAbs_zero (by omega)
  | succ _ =>
    obtain ⟨_, hz₁⟩ := hamo.zero_of_hole_update_pos hadd hlook hupd huniq (by omega) hw_h
    exact AtMostOneOf.of_zero_pushAbs hz₁ (by omega)

theorem AtMostOneOf.of_removeAbs {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) (absId : AbsId) :
    AtMostOneOf cnt (Ω.removeAbs absId) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have hle := absSumCnt_removeAbs_le cnt Ω.abs absId
  exact ⟨hcnt, hpair, by simp only [State.removeAbs]; omega,
    fun ⟨he, ha⟩ => hcross ⟨he, by simp only [State.removeAbs] at ha; omega⟩⟩

theorem AtMostOneOf.of_updateAbsVals_le {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) {A : RegionAbs} (hA : Ω.findAbs? A.absId = some A)
    (huniq : Ω.UniqueAbsAt A.absId) {vals' : List Val}
    (hle : listSumCnt cnt vals' ≤ listSumCnt cnt A.vals) :
    AtMostOneOf cnt (Ω.updateAbsVals A.absId vals') := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  obtain ⟨hle_abs, heq_abs⟩ := absSumCnt_updateAbsVals_eq cnt vals' hA huniq
  exact ⟨hcnt, hpair, by simp only [State.updateAbsVals]; omega,
    fun ⟨he, ha⟩ => hcross ⟨he, by simp only [State.updateAbsVals] at ha; omega⟩⟩

theorem rewriteBorrowShr_preserves_atMostOneOf_countLoanShr (ℓ : Loan)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω₀) : AtMostOneOf (Val.countLoanShr ℓ) Ω₁ := by
  induction hrew with
  | refl => exact hamo
  | step _ hlook hupd huniq ih =>
    exact ih.of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq (Nat.le_refl 0)

theorem rewriteBorrowShrRes_preserves_atMostOneOf_countLoanShr (ℓ : Loan)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω₀) : AtMostOneOf (Val.countLoanShr ℓ) Ω₁ := by
  induction hrew with
  | refl => exact hamo
  | stepShr _ hlook hupd huniq ih | stepRes _ hlook hupd huniq ih =>
    exact ih.of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq (Nat.le_refl 0)

theorem rewriteBorrowShrList_preserves_atMostOneOf_countLoanShr (ℓ : Loan)
    {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrList splits Ω₀ Ω₁)
    (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω₀) : AtMostOneOf (Val.countLoanShr ℓ) Ω₁ := by
  induction hrew with
  | nil _ => exact hamo
  | cons hs _ ih => exact ih (rewriteBorrowShr_preserves_atMostOneOf_countLoanShr ℓ hs hamo)

theorem rewriteBorrowShr_preserves_loanShrClean
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hz : Ω₀.LoanShrClean) : Ω₁.LoanShrClean := by
  induction hrew with
  | refl => exact hz
  | step _ hlook hupd huniq ih =>
    exact isZeroOf_badLoanShrClean_of_update_le ih hlook hupd huniq (Or.inr (Nat.le_refl 0)) (Nat.le_refl 0)

theorem rewriteBorrowShrRes_preserves_loanShrClean
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hz : Ω₀.LoanShrClean) : Ω₁.LoanShrClean := by
  induction hrew with
  | refl => exact hz
  | stepShr _ hlook hupd huniq ih | stepRes _ hlook hupd huniq ih =>
    exact isZeroOf_badLoanShrClean_of_update_le ih hlook hupd huniq (Or.inr (Nat.le_refl _)) (Nat.le_refl 0)

theorem rewriteBorrowShrList_preserves_loanShrClean
    {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrList splits Ω₀ Ω₁)
    (hz : Ω₀.LoanShrClean) : Ω₁.LoanShrClean := by
  induction hrew with
  | nil _ => exact hz
  | cons hs _ ih => exact ih (rewriteBorrowShr_preserves_loanShrClean hs hz)

/-! ## 4. Order-Independent Characterization and Uniqueness of `State.findSharedLoanVal?` -/

theorem Val.findSharedLoan?_eq_none_iff {v : Val} {ℓ : Loan} :
    v.findSharedLoan? ℓ = none ↔ v.countLoanShr ℓ = 0 := by
  induction v with
  | loanShr ℓ' w ih =>
    simp only [Val.findSharedLoan?, Val.countLoanShr]
    by_cases h : ℓ' == ℓ
    · have h' : (ℓ == ℓ') = Bool.true := by rw [beq_iff_eq] at h ⊢; exact h.symm
      simp [h, h']
    · have hf : (ℓ' == ℓ) = Bool.false := Bool.eq_false_iff.mpr h
      have hf' : (ℓ == ℓ') = Bool.false :=
        Bool.eq_false_iff.mpr (fun hc => h (by rw [beq_iff_eq] at hc ⊢; exact hc.symm))
      simpa [hf, hf'] using ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?, Val.countLoanShr, HOrElse.hOrElse, OrElse.orElse]
    cases h₀ : v₀.findSharedLoan? ℓ with
    | some _ =>
      have : v₀.countLoanShr ℓ ≠ 0 := fun hc => by rw [← ih₀, h₀] at hc; cases hc
      simp; omega
    | none =>
      have hz₀ := ih₀.mp h₀
      simpa [hz₀] using ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.findSharedLoan?, Val.countLoanShr] using ih
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?, Val.countLoanShr]

theorem Val.countLoanShr_pos_of_findSharedLoan? {v w : Val} {ℓ : Loan}
    (h : v.findSharedLoan? ℓ = some w) : 1 ≤ v.countLoanShr ℓ := by
  cases hc : v.countLoanShr ℓ with
  | zero => rw [Val.findSharedLoan?_eq_none_iff.mpr hc] at h; cases h
  | succ _ => omega

theorem list_le_sum_of_mem {n : Nat} {ns : List Nat} (h : n ∈ ns) : n ≤ ns.sum := by
  induction ns with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · simp
    · have := ih htl; simp; omega

theorem findSome?_eq_some_of_unique_choice {α β : Type} {f : α → Option β} {xs : List α}
    {a₀ : α} {b : β} (hall : ∀ a ∈ xs, f a = none ∨ f a = some b)
    (hmem : a₀ ∈ xs) (ha₀ : f a₀ = some b) :
    xs.findSome? f = some b := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [List.findSome?, ha₀]
    · rcases hall x (.head _) with hx | hx
      · simp [List.findSome?, hx, ih (fun a ha => hall a (.tail _ ha)) htl]
      · simp [List.findSome?, hx]

theorem findSome?_eq_some_of_sum_le_one {α β : Type} {wt : α → Nat} {f : α → Option β}
    {xs : List α} {a₀ : α} {b : β}
    (hpos : ∀ a b', f a = some b' → 1 ≤ wt a)
    (hsum : (xs.map wt).sum ≤ 1) (hmem : a₀ ∈ xs) (ha₀ : f a₀ = some b) :
    xs.findSome? f = some b := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [List.findSome?, ha₀]
    · have ha₀_le : wt a₀ ≤ (xs.map wt).sum := list_le_sum_of_mem (List.mem_map_of_mem htl)
      have ha₀_pos : 1 ≤ wt a₀ := hpos a₀ b ha₀
      cases hx : f x with
      | none => simp [List.findSome?, hx, ih (by omega) htl]
      | some b' => have := hpos x b' hx; omega

theorem findSome?_eq_none_of_all_none {α β : Type} {f : α → Option β} {xs : List α}
    (hall : ∀ a ∈ xs, f a = none) : xs.findSome? f = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.findSome?, hall x (.head _), ih (fun a ha => hall a (.tail _ ha))]

private theorem exists_mem_of_findSome?' {α β : Type} {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.findSome?] at h
    cases hx : f x with
    | some _ => rw [hx] at h; cases h; exact ⟨x, .head _, hx⟩
    | none => rw [hx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩

theorem State.findSharedLoanVal?_eq_some_iff {Ω : State} {ℓ : Loan} {w : Val}
    (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω) :
    Ω.findSharedLoanVal? ℓ = some w ↔
      (∃ id z, Ω id = some z ∧ z.findSharedLoan? ℓ = some w) ∨
      (∃ A ∈ Ω.abs, ∃ z ∈ A.vals, z.findSharedLoan? ℓ = some w) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  unfold State.findSharedLoanVal?
  constructor
  · intro h
    cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) with
    | some _ =>
      rw [henv] at h; injection h with hw; subst hw
      obtain ⟨⟨id, z⟩, hmem, hz⟩ := exists_mem_of_findSome?' henv
      exact .inl ⟨id, z, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := z)).mp hmem, hz⟩
    | none =>
      rw [henv] at h
      change Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) = some w at h
      obtain ⟨A, hA, hvals⟩ := exists_mem_of_findSome?' h
      obtain ⟨z, hz_mem, hz⟩ := exists_mem_of_findSome?' hvals
      exact .inr ⟨A, hA, z, hz_mem, hz⟩
  · rintro (⟨id, z, hid, hz⟩ | ⟨A, hA, z, hz_mem, hz⟩)
    · have hz_pos := Val.countLoanShr_pos_of_findSharedLoan? hz
      have hmem : (id, z) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := z)).mpr hid
      have henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
          (fun (_, v) => v.findSharedLoan? ℓ) = some w := by
        apply findSome?_eq_some_of_unique_choice ?_ hmem hz
        rintro ⟨id', z'⟩ hm'
        have hid' : Ω id' = some z' :=
          (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id') (v := z')).mp hm'
        by_cases he : id' = id
        · subst he; rw [hid] at hid'; injection hid' with hzz; subst hzz; exact .inr hz
        · exact .inl (Val.findSharedLoan?_eq_none_iff.mpr (hpair id id' z z' (Ne.symm he) hid hid' hz_pos))
      simp [henv]
    · have hz_pos := Val.countLoanShr_pos_of_findSharedLoan? hz
      have hA_le : listSumCnt (Val.countLoanShr ℓ) A.vals ≤ absSumCnt (Val.countLoanShr ℓ) Ω.abs :=
        list_le_sum_of_mem (List.mem_map_of_mem hA)
      have hz_le : z.countLoanShr ℓ ≤ listSumCnt (Val.countLoanShr ℓ) A.vals :=
        list_le_sum_of_mem (List.mem_map_of_mem hz_mem)
      have henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
          (fun (_, v) => v.findSharedLoan? ℓ) = none := by
        apply findSome?_eq_none_of_all_none
        rintro ⟨id', z'⟩ hm'
        have hid' : Ω id' = some z' :=
          (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id') (v := z')).mp hm'
        apply Val.findSharedLoan?_eq_none_iff.mpr
        cases hc : z'.countLoanShr ℓ with
        | zero => rfl
        | succ _ => exfalso; exact hcross ⟨⟨id', z', hid', by omega⟩, by omega⟩
      have hA_find : A.vals.findSome? (fun v => v.findSharedLoan? ℓ) = some w :=
        findSome?_eq_some_of_sum_le_one (wt := Val.countLoanShr ℓ)
          (fun _ _ hf => Val.countLoanShr_pos_of_findSharedLoan? hf)
          (by change listSumCnt (Val.countLoanShr ℓ) A.vals ≤ 1; omega) hz_mem hz
      have habs_find : Ω.abs.findSome? (fun B => B.vals.findSome? (fun v => v.findSharedLoan? ℓ)) = some w :=
        findSome?_eq_some_of_sum_le_one (wt := fun B : RegionAbs => listSumCnt (Val.countLoanShr ℓ) B.vals)
          (fun B _ hf => by
            obtain ⟨v, hv, hfv⟩ := exists_mem_of_findSome?' hf
            have hp := Val.countLoanShr_pos_of_findSharedLoan? hfv
            have hle : v.countLoanShr ℓ ≤ listSumCnt (Val.countLoanShr ℓ) B.vals :=
              list_le_sum_of_mem (List.mem_map_of_mem hv)
            omega)
          habs hA hA_find
      simp [henv, habs_find]

theorem lookup_countLoanShr_le_one {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω) (hlook : Ω.lookup h = some u)
    (huniq : h.UniqueAbsIn Ω) : u.countLoanShr ℓ ≤ 1 := by
  obtain ⟨Ω', hupd, _⟩ := State.update_lookup_self hlook u
  obtain ⟨hf, ht⟩ := state_update_hole_balance (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, _, hv₀, _, hle, _⟩ := hf hin
    have := hamo.1 id v₀ hv₀; omega
  | true =>
    obtain ⟨_, hle, _⟩ := ht hin
    have := hamo.2.2.1; omega

theorem State.findSharedLoanVal?_of_lookup {Ω : State} {h : Hole} {u w : Val} {ℓ : Loan}
    (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω) (hlook : Ω.lookup h = some u)
    (huniq : h.UniqueAbsIn Ω) (hfind : u.findSharedLoan? ℓ = some w) :
    Ω.findSharedLoanVal? ℓ = some w := by
  induction h generalizing u with
  | id id =>
    exact (State.findSharedLoanVal?_eq_some_iff hamo).mpr (.inl ⟨id, u, hlook, hfind⟩)
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook
      exact (State.findSharedLoanVal?_eq_some_iff hamo).mpr
        (.inr ⟨A, List.mem_of_find?_eq_some hA, u, List.mem_of_getElem? hlook, hfind⟩)
  | step h δ ih =>
    have huniq_h : h.UniqueAbsIn Ω := huniq
    have hpos := Val.countLoanShr_pos_of_findSharedLoan? hfind
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; injection hlook with hu; subst hu
      exact ih hp huniq_h (by simp [Val.findSharedLoan?, hfind])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; injection hlook with hu; subst hu
      have hle := lookup_countLoanShr_le_one hamo hp huniq_h
      have hz₀ : v₀.findSharedLoan? ℓ = none :=
        Val.findSharedLoan?_eq_none_iff.mpr (by simp only [Val.countLoanShr] at hle; omega)
      exact ih hp huniq_h (by simp [Val.findSharedLoan?, hz₀, hfind])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hp; injection hlook with hu; subst hu
      exact ih hp huniq_h (by simpa [Val.findSharedLoan?] using hfind)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hp; injection hlook with hu; subst hu
      exact ih hp huniq_h (by simpa [Val.findSharedLoan?] using hfind)
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hp; injection hlook with hu; subst hu
      exact ih hp huniq_h (by simpa [Val.findSharedLoan?] using hfind)
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hp; injection hlook with hu; subst hu
      have hle := lookup_countLoanShr_le_one hamo hp huniq_h
      have hne : (ℓ' == ℓ) = Bool.false := by
        simp only [Val.countLoanShr] at hle
        cases hb : ℓ == ℓ'
        · exact Bool.eq_false_iff.mpr (fun hc => by
            rw [beq_iff_eq] at hc; subst hc; simp at hb)
        · rw [hb] at hle; simp at hle; omega
      exact ih hp huniq_h (by simp [Val.findSharedLoan?, hne, hfind])

theorem State.findSharedLoanVal?_of_lookup_loanShr {Ω : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω) (hlook : Ω.lookup h = some (.loanShr ℓ w))
    (huniq : h.UniqueAbsIn Ω) :
    Ω.findSharedLoanVal? ℓ = some w :=
  State.findSharedLoanVal?_of_lookup hamo hlook huniq (by simp [Val.findSharedLoan?])

theorem Val.clean_of_findSharedLoan? {v w : Val} {ℓ : Loan}
    (hfind : v.findSharedLoan? ℓ = some w) (hz : v.badLoanShrClean = 0) :
    w.badInShared = 0 ∧ w.badLoanShrClean = 0 := by
  induction v with
  | loanShr ℓ' u ih =>
    simp only [Val.findSharedLoan?, Val.badLoanShrClean] at hfind hz
    by_cases h : ℓ' == ℓ
    · simp [h] at hfind; subst hfind; omega
    · simp only [h] at hfind; exact ih hfind (by omega)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?, Val.badLoanShrClean, HOrElse.hOrElse, OrElse.orElse] at hfind hz
    cases h₀ : v₀.findSharedLoan? ℓ with
    | some _ => rw [h₀] at hfind; injection hfind with hw; subst hw; exact ih₀ h₀ (by omega)
    | none => rw [h₀] at hfind; exact ih₁ hfind (by omega)
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih (by simpa [Val.findSharedLoan?] using hfind) (by simpa [Val.badLoanShrClean] using hz)
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hfind

theorem State.LoanShrClean.of_findSharedLoanVal? {Ω : State} {ℓ : Loan} {w : Val}
    (hz : Ω.LoanShrClean) (hfind : Ω.findSharedLoanVal? ℓ = some w) :
    w.badInShared = 0 ∧ w.badLoanShrClean = 0 := by
  unfold State.findSharedLoanVal? at hfind
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) with
  | some _ =>
    rw [henv] at hfind; injection hfind with hw; subst hw
    obtain ⟨⟨id, z⟩, hmem, hfz⟩ := exists_mem_of_findSome?' henv
    exact Val.clean_of_findSharedLoan? hfz
      (hz.1 id z ((Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := z)).mp hmem))
  | none =>
    rw [henv] at hfind
    change Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) = some w at hfind
    obtain ⟨A, hA, hvals⟩ := exists_mem_of_findSome?' hfind
    obtain ⟨z, hz_mem, hfz⟩ := exists_mem_of_findSome?' hvals
    have hAz : listSumCnt Val.badLoanShrClean A.vals = 0 :=
      list_sum_eq_zero_iff.mp hz.2 _ (List.mem_map_of_mem hA)
    have hzz : z.badLoanShrClean = 0 :=
      list_sum_eq_zero_iff.mp hAz _ (List.mem_map_of_mem hz_mem)
    exact Val.clean_of_findSharedLoan? hfz hzz

theorem State.exists_findSharedLoanVal?_of_containsLoanShr {Ω : State} {ℓ : Loan}
    (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω) (hcon : Ω.containsLoanShr ℓ) :
    ∃ w, Ω.findSharedLoanVal? ℓ = some w := by
  rcases hcon with ⟨id, z, hid, hcz⟩ | ⟨A, hA, hcA⟩
  · have hpos := (Val.containsLoanShr_iff_countLoanShr_pos (v := z) (ℓ := ℓ)).mp hcz
    cases hf : z.findSharedLoan? ℓ with
    | none => rw [Val.findSharedLoan?_eq_none_iff] at hf; omega
    | some w => exact ⟨w, (State.findSharedLoanVal?_eq_some_iff hamo).mpr (.inl ⟨id, z, hid, hf⟩)⟩
  · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hcA
    obtain ⟨z, hz_mem, hcz⟩ := hcA
    have hpos := (Val.containsLoanShr_iff_countLoanShr_pos (v := z) (ℓ := ℓ)).mp hcz
    cases hf : z.findSharedLoan? ℓ with
    | none => rw [Val.findSharedLoan?_eq_none_iff] at hf; omega
    | some w => exact ⟨w, (State.findSharedLoanVal?_eq_some_iff hamo).mpr (.inr ⟨A, hA, z, hz_mem, hf⟩)⟩

theorem State.findSharedLoanVal?_eq_of_erase_no_loanShr {Ω : State} {id : Ident} {ℓ : Loan}
    (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω)
    (hno : ∀ w, Ω id = some w → w.containsLoanShr ℓ = Bool.false) :
    (Ω.erase id).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  have hamo' := hamo.of_erase id
  apply Option.ext; intro w
  rw [State.findSharedLoanVal?_eq_some_iff hamo', State.findSharedLoanVal?_eq_some_iff hamo]
  refine ⟨?_, ?_⟩
  · rintro (⟨id', z, hg, hf⟩ | hA)
    · rw [State.erase_apply] at hg; split at hg <;> try contradiction
      exact .inl ⟨id', z, hg, hf⟩
    · exact .inr hA
  · rintro (⟨id', z, hg, hf⟩ | hA)
    · by_cases he : id' == id
      · have heq := eq_of_beq he; subst heq
        have := Val.findSharedLoan?_eq_none_iff.mpr
          (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno z hg))
        rw [this] at hf; cases hf
      · exact .inl ⟨id', z, by simp [State.erase_apply, he, hg], hf⟩
    · exact .inr hA

theorem State.findSharedLoanVal?_eq_of_set_no_loanShr {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω)
    (hno_old : ∀ w, Ω id = some w → w.containsLoanShr ℓ = Bool.false)
    (hno_new : v.containsLoanShr ℓ = Bool.false) :
    (Ω.set id v).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  have hv0 := Val.countLoanShr_eq_zero_of_containsLoanShr_false hno_new
  have hamo' := hamo.of_set_zero_general id hv0
  apply Option.ext; intro w
  rw [State.findSharedLoanVal?_eq_some_iff hamo', State.findSharedLoanVal?_eq_some_iff hamo]
  refine ⟨?_, ?_⟩
  · rintro (⟨id', z, hg, hf⟩ | hA)
    · by_cases he : id' = id
      · subst he; rw [State.set_self] at hg; injection hg with hz; subst hz
        rw [Val.findSharedLoan?_eq_none_iff.mpr hv0] at hf; cases hf
      · rw [State.set_ne _ _ he] at hg; exact .inl ⟨id', z, hg, hf⟩
    · exact .inr hA
  · rintro (⟨id', z, hg, hf⟩ | hA)
    · by_cases he : id' = id
      · subst he
        rw [Val.findSharedLoan?_eq_none_iff.mpr
          (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_old z hg))] at hf
        cases hf
      · exact .inl ⟨id', z, by rw [State.set_ne _ _ he, hg], hf⟩
    · exact .inr hA

end LeanDev.LLBCSharp
