/-
  Preservation of `State.UniqueLoanShr`, `State.LoanShrClean`, and `findSharedLoanVal?`
  Across Operational Judgments (`EvalOp`, `EvalRval`, `ReleaseAbsValsHLLC`, `Reorg`,
  and Overwrite-and-Save Writes).
-/
import LeanDev.LLBCSharp.StateWF.SemanticsBase
import LeanDev.LLBCSharp.StateWF.Refinement

namespace LeanDev.LLBCSharp

/-! ## 1. Value-Level Properties for `EvalOp`, `EvalRval`, and Shared Loans -/

theorem Val.badInShared_and_clean_of_canTakeMutBor {v : Val}
    (h : v.canTakeMutBor = Bool.true) :
    v.badInShared = 0 ∧ v.badLoanShrClean = 0 ∧ v.isBot = Bool.false := by
  refine ⟨?_, Val.badLoanShrClean_eq_zero_of_no_loanShr
    (fun ℓ => Val.containsLoanShr_false_of_canEndMutBor ℓ (Val.canEndMutBor_of_canTakeMutBor h)), ?_⟩
  · induction v <;> simp_all [Val.canTakeMutBor, Val.badInShared]
  · cases v <;> simp_all [Val.canTakeMutBor, Val.isBot]

theorem EvalRval.no_loanShr_and_clean {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (hrv : EvalRval m Ω rv v Ω') :
    (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧ v.badLoanShrClean = 0 ∧ v.isBot = Bool.false := by
  cases hrv with
  | op heval =>
    have ht := heval.canTakeMutBor_true
    have hc := Val.canEndMutBor_of_canTakeMutBor ht
    exact ⟨fun ℓ => Val.containsLoanShr_false_of_canEndMutBor ℓ hc,
      (Val.badInShared_and_clean_of_canTakeMutBor ht).2.1,
      (Val.badInShared_and_clean_of_canTakeMutBor ht).2.2⟩
  | mutBorrow _ _ hvalid _ _ _ _ =>
    have hc := Val.canEndMutBor_of_canTakeMutBor hvalid
    exact ⟨fun ℓ => by simpa [Val.containsLoanShr] using Val.containsLoanShr_false_of_canEndMutBor ℓ hc,
      by simpa [Val.badLoanShrClean] using (Val.badInShared_and_clean_of_canTakeMutBor hvalid).2.1, rfl⟩
  | sharedBorrow _ _ _ _ _ _ | reservedBorrow _ _ _ _ _ =>
    exact ⟨fun _ => rfl, rfl, rfl⟩
  | unOpNeg _ | unOpNot _ | binOpAdd _ _ | binOpSub _ _ | binOpMul _ _
  | binOpLe _ _ | binOpEq _ _ =>
    exact ⟨fun _ => rfl, rfl, rfl⟩
  | unOpNegSym _ _ _ | unOpNotSym _ _ _
  | binOpArithSym _ _ _ _ _ _ _ _ | binOpCmpSym _ _ _ _ _ _ _ _ =>
    exact ⟨fun _ => rfl, rfl, rfl⟩

theorem Val.containsSym_of_findSharedLoan? {z w : Val} {ℓ : Loan} {σ : SymId}
    (hfind : z.findSharedLoan? ℓ = some w) (hcon : w.containsSym σ = Bool.true) :
    z.containsSym σ = Bool.true := by
  induction z with
  | loanShr ℓ' u ih =>
    simp only [Val.findSharedLoan?] at hfind
    by_cases h : ℓ' == ℓ
    · simp only [h, ↓reduceIte, Option.some.injEq] at hfind; subst hfind
      simpa [Val.containsSym] using hcon
    · simp only [h] at hfind; simpa [Val.containsSym] using ih hfind
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hfind
    cases h₀ : v₀.findSharedLoan? ℓ with
    | some _ => rw [h₀] at hfind; cases hfind; simp [Val.containsSym, ih₀ h₀]
    | none => rw [h₀] at hfind; simp [Val.containsSym, ih₁ hfind]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.containsSym] using ih (by simpa [Val.findSharedLoan?] using hfind)
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hfind

/-! ## 2. `UniqueLoanShr`, `LoanShrClean`, and `findSharedLoanVal?` for `EvalOp`, `EvalRval`, and Writes -/

theorem EvalOp.preserves_loanShr {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (hall : Ω.AllUniqueAbs)
    (hu : Ω.UniqueLoanShr) (hz : Ω.LoanShrClean) :
    Ω'.UniqueLoanShr ∧ Ω'.LoanShrClean ∧
      (∀ ℓ, Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ) := by
  induction heval with
  | @move _ _ _ h _ hres hlook hvalid hupd _ =>
    have hns := hres.insideSharedValue_false_of_ne_imm (by decide)
    have huniq := hall.uniqueAbsIn h
    have hc := Val.canEndMutBor_of_canTakeMutBor hvalid
    refine ⟨fun ℓ => (hu ℓ).of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq (Nat.zero_le _),
      isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq (Or.inl hns) (Nat.zero_le _),
      fun ℓ => update_preserves_findSharedLoanVal?_of_find_eq hall hu hns hlook hupd (Nat.zero_le _) ?_⟩
    rw [Val.findSharedLoan?_eq_none_iff.mpr rfl,
      Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false
        (Val.containsLoanShr_false_of_canEndMutBor ℓ hc))]
  | copy _ _ | const _ => exact ⟨hu, hz, fun _ => rfl⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hall hu hz
  | pair h₀ _ _ ih₀ ih₁ =>
    obtain ⟨hu₁, hz₁, hf₁⟩ := ih₀ hall hu hz
    obtain ⟨hu₂, hz₂, hf₂⟩ := ih₁ (h₀.preserves_allUniqueAbs hall) hu₁ hz₁
    exact ⟨hu₂, hz₂, fun ℓ => (hf₂ ℓ).trans (hf₁ ℓ)⟩

theorem EvalRval.preserves_loanShr {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (hrv : EvalRval m Ω rv v Ω') (hall : Ω.AllUniqueAbs)
    (hu : Ω.UniqueLoanShr) (hz : Ω.LoanShrClean) :
    Ω'.UniqueLoanShr ∧ Ω'.LoanShrClean := by
  cases hrv with
  | op heval | unOpNeg heval | unOpNot heval
  | unOpNegSym _ heval _ | unOpNotSym _ heval _ =>
    exact ⟨(heval.preserves_loanShr hall hu hz).1, (heval.preserves_loanShr hall hu hz).2.1⟩
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ =>
    obtain ⟨hu₁, hz₁, _⟩ := h₀.preserves_loanShr hall hu hz
    obtain ⟨hu₂, hz₂, _⟩ := h₁.preserves_loanShr (h₀.preserves_allUniqueAbs hall) hu₁ hz₁
    exact ⟨hu₂, hz₂⟩
  | @mutBorrow _ _ h _ _ _ hres hlook _ _ hupd _ _ =>
    have hns := hres.insideSharedValue_false_of_ne_imm (by decide)
    have huniq := hall.uniqueAbsIn h
    exact ⟨fun ℓ => (hu ℓ).of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq (Nat.zero_le _),
      isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq (Or.inl hns) (Nat.zero_le _)⟩
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    rcases hloan with ⟨_, rfl, rfl⟩ | ⟨hnot, hfresh, rfl⟩
    · rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd
      injection hupd with heq; subst heq; exact ⟨hu, hz⟩
    · have hrel := StateRelHLLC.freshSharedLoan (k_r := .val (.lit .unit)) hlook hfresh hupd (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl) huniq
        (fun h' heq => ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ hres) (heq ▸ hlook)
          (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl)) hvalid
      exact ⟨hrel.preserves_uniqueLoanShr hall hu, hrel.preserves_loanShrClean hall hz⟩
  | @reservedBorrow _ _ h _ _ _ hres hlook hvalid hloan hupd =>
    have huniq := hall.uniqueAbsIn h
    rcases hloan with ⟨_, rfl, rfl⟩ | ⟨hnot, hfresh, rfl⟩
    · rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd
      injection hupd with heq; subst heq; exact ⟨hu, hz⟩
    · have hrel := StateRelHLLC.freshSharedLoan (k_r := .val (.lit .unit)) hlook hfresh hupd (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl) huniq
        (fun h' heq => ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ hres) (heq ▸ hlook)
          (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl)) hvalid
      exact ⟨hrel.preserves_uniqueLoanShr hall hu, hrel.preserves_loanShrClean hall hz⟩

theorem assign_write_loanShr {Ω' Ω'' : State} {h : Hole} {v v_p : Val} {u : Unnamed}
    (hall : Ω'.AllUniqueAbs) (hu : Ω'.UniqueLoanShr) (hz : Ω'.LoanShrClean)
    (hlook : Ω'.lookup h = some v_p) (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none) (hnotShr : h.insideSharedValue = Bool.false)
    (hv_cnt : ∀ ℓ, v.countLoanShr ℓ = 0) (hv_clean : v.badLoanShrClean = 0) :
    (Ω''.set (.unnamed u) v_p).UniqueLoanShr ∧
      (Ω''.set (.unnamed u) v_p).LoanShrClean ∧
      (∀ ℓ, (Ω''.set (.unnamed u) v_p).findSharedLoanVal? ℓ = Ω'.findSharedLoanVal? ℓ) := by
  have huniq := hall.uniqueAbsIn h
  have hvp_clean := lookup_badLoanShrClean_zero hz hlook huniq
  exact ⟨fun ℓ => (hu ℓ).of_hole_move_to_set (valHoleAdditive_countLoanShr ℓ)
      hlook hupd huniq (hv_cnt ℓ) hfresh (Nat.le_refl _),
    (isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq (Or.inl hnotShr)
      (by omega)).of_set_zero_general (.unnamed u) hvp_clean,
    fun ℓ => findSharedLoanVal?_hole_relocate hall hu hnotShr hlook hupd hfresh
      (hv_cnt ℓ) (Nat.le_refl _) rfl⟩

/-! ## 3. `ReleaseAbsVals` / `ReleaseAbsValsHLLC` and `Reorg` Shared-Loan Preservation -/

theorem findSharedLoanVal?_removeAbs_no_loanShr {Ω : State} {A : RegionAbs} {ℓ : Loan}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hA : Ω.findAbs? A.absId = some A)
    (hno : ∀ z ∈ A.vals, z.countLoanShr ℓ = 0) :
    (Ω.removeAbs A.absId).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  have hamo := hu ℓ
  have hamo' := hamo.of_removeAbs A.absId
  apply Option.ext; intro w
  rw [State.findSharedLoanVal?_eq_some_iff hamo', State.findSharedLoanVal?_eq_some_iff hamo]
  refine ⟨fun h => h.imp id fun ⟨B, hB, z, hz, hf⟩ => ⟨B, (List.mem_filter.mp hB).1, z, hz, hf⟩, ?_⟩
  rintro (hE | ⟨B, hB, z, hz, hf⟩)
  · exact .inl hE
  · by_cases he : (B.absId == A.absId) = Bool.true
    · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hB he
      subst hBA
      rw [Val.findSharedLoan?_eq_none_iff.mpr (hno z hz)] at hf; cases hf
    · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, z, hz, hf⟩

theorem ReleaseAbsValsHLLC.vals_countLoanShr_zero {Ω₀ Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω₀ vs Ω' pairs shrPairs) {z : Val} (hz : z ∈ vs) (ℓ : Loan) :
    z.countLoanShr ℓ = 0 := by
  induction hrel with
  | nil => cases hz
  | plain hplain _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · have : ∀ u : Val, u.hasNoLoansOrBorrows = Bool.true → u.countLoanShr ℓ = 0 := by
        intro u hu; induction u <;> simp_all [Val.hasNoLoansOrBorrows, Val.countLoanShr]
      exact this z hplain
    · exact ih htl
  | sharedBorrow _ _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · rfl
    · exact ih htl
  | mutBorrow _ _ _ _ _ hv' ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · have hnl := Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv'
      have : ∀ u : Val, u.hasNoLoansOrBorrows = Bool.true → u.countLoanShr ℓ = 0 := by
        intro u hu; induction u <;> simp_all [Val.hasNoLoansOrBorrows, Val.countLoanShr]
      simpa [Val.countLoanShr] using this _ hnl
    · exact ih htl

theorem ReleaseAbsValsHLLC.preserves_loanShr {Ω₀ Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω₀ vs Ω' pairs shrPairs) (hu : Ω₀.UniqueLoanShr) (hz : Ω₀.LoanShrClean) :
    Ω'.UniqueLoanShr ∧ Ω'.LoanShrClean ∧
      (∀ ℓ, Ω'.findSharedLoanVal? ℓ = Ω₀.findSharedLoanVal? ℓ) := by
  induction hrel with
  | nil => exact ⟨hu, hz, fun _ => rfl⟩
  | plain _ _ ih => exact ih hu hz
  | sharedBorrow hfresh _ ih =>
    obtain ⟨hu', hz', hf'⟩ := ih (fun ℓ => (hu ℓ).of_set_zero_general _ rfl)
      (hz.of_set_zero_general _ rfl)
    exact ⟨hu', hz', fun ℓ => (hf' ℓ).trans (State.findSharedLoanVal?_eq_of_set_no_loanShr
      (hu ℓ) (fun w hw => by rw [hfresh] at hw; cases hw) rfl)⟩
  | mutBorrow hfreshAnon _ _ _ _ _ ih =>
    obtain ⟨hu', hz', hf'⟩ := ih (fun ℓ => (hu ℓ).of_set_zero_general _ rfl)
      (hz.of_set_zero_general _ rfl)
    exact ⟨hu', hz', fun ℓ => (hf' ℓ).trans (State.findSharedLoanVal?_eq_of_set_no_loanShr
      (hu ℓ) (fun w hw => by rw [hfreshAnon] at hw; cases hw) rfl)⟩

theorem ReleaseAbsValsHLLC.inv {Ω₀ Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω₀ vs Ω' pairs shrPairs) :
    (∀ u ∈ pairs.map Prod.fst ++ shrPairs.map Prod.fst, Ω₀ (.unnamed u) = none) ∧
    (pairs.map Prod.fst ++ shrPairs.map Prod.fst).Nodup ∧
    (pairs.map (fun p => p.2.1)).Nodup ∧
    (∀ p ∈ pairs, Ω₀.FreshSym p.2.1) ∧
    (∀ p ∈ shrPairs, Val.borrowShr p.2.1 p.2.2 ∈ vs) ∧
    (∀ id w, Ω' id = some w →
      (Ω₀ id = some w ∧ ∀ u, id = .unnamed u → u ∉ pairs.map Prod.fst ∧ u ∉ shrPairs.map Prod.fst) ∨
      (∃ u σ τ ℓ, id = .unnamed u ∧ (u, σ, τ) ∈ pairs ∧ w = .borrowMut ℓ (.sym σ τ)) ∨
      (∃ u ℓ τ, id = .unnamed u ∧ (u, ℓ, τ) ∈ shrPairs ∧ w = .borrowShr ℓ τ)) := by
  induction hrel with
  | nil _ =>
    exact ⟨by simp, by simp, by simp, by simp, by simp,
      fun id w hg => .inl ⟨hg, fun _ _ => ⟨by simp, by simp⟩⟩⟩
  | plain _ _ ih =>
    exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1,
      fun p hp => List.mem_cons_of_mem _ (ih.2.2.2.2.1 p hp), ih.2.2.2.2.2⟩
  | @sharedBorrow Ω_cur _ ℓ₀ τ₀ _ u₀ pairs' shrPairs' hfresh _ ih =>
    obtain ⟨hnone', hnd_u', hnd_s', hfr_s', hmem_shr', hchar'⟩ := ih
    have hu₀_not : u₀ ∉ pairs'.map Prod.fst ++ shrPairs'.map Prod.fst := fun hm => by
      have := hnone' u₀ hm; rw [State.set_self] at this; cases this
    have hnone_cur : ∀ u ∈ pairs'.map Prod.fst ++ (u₀ :: shrPairs'.map Prod.fst), Ω_cur (.unnamed u) = none := by
      intro u hm
      rcases List.mem_append.mp hm with hp | hs
      · have hne : Ident.unnamed u ≠ .unnamed u₀ := fun he => by cases he; exact hu₀_not (List.mem_append_left _ hp)
        have := hnone' u (List.mem_append_left _ hp); rwa [State.set_ne _ _ hne] at this
      · rcases List.mem_cons.mp hs with rfl | htl
        · exact hfresh
        · have hne : Ident.unnamed u ≠ .unnamed u₀ := fun he => by cases he; exact hu₀_not (List.mem_append_right _ htl)
          have := hnone' u (List.mem_append_right _ htl); rwa [State.set_ne _ _ hne] at this
    refine ⟨hnone_cur, List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu₀_not, hnd_u'⟩),
      hnd_s', fun p hp c => hfr_s' p hp ?_, ?_, fun id w hg => ?_⟩
    · rcases c with ⟨id', z, hid', hcz⟩ | hA
      · have hne : id' ≠ .unnamed u₀ := fun he => by subst he; rw [hfresh] at hid'; cases hid'
        exact .inl ⟨id', z, by rwa [State.set_ne _ _ hne], hcz⟩
      · exact .inr hA
    · intro p hp; rcases List.mem_cons.mp hp with rfl | htl
      · exact .head _
      · exact .tail _ (hmem_shr' p htl)
    · rcases hchar' id w hg with ⟨hg₀, hnu⟩ | hmut | ⟨u, ℓ, τ, rfl, hm, rfl⟩
      · by_cases he : id = .unnamed u₀
        · subst he; rw [State.set_self] at hg₀; cases hg₀
          exact .inr (.inr ⟨u₀, ℓ₀, τ₀, rfl, .head _, rfl⟩)
        · rw [State.set_ne _ _ he] at hg₀
          exact .inl ⟨hg₀, fun u hu => ⟨(hnu u hu).1, fun hm => by
            rcases List.mem_cons.mp hm with rfl | htl
            · exact he hu
            · exact (hnu u hu).2 htl⟩⟩
      · exact .inr (.inl hmut)
      · exact .inr (.inr ⟨u, ℓ, τ, rfl, .tail _ hm, rfl⟩)
  | @mutBorrow Ω_cur _ ℓ₀ _ _ u₀ σ₀ τ₀ pairs' shrPairs' hfreshAnon hfreshSym _ _ _ _ ih =>
    obtain ⟨hnone', hnd_u', hnd_s', hfr_s', hmem_shr', hchar'⟩ := ih
    have hu₀_not : u₀ ∉ pairs'.map Prod.fst ++ shrPairs'.map Prod.fst := fun hm => by
      have := hnone' u₀ hm; rw [State.set_self] at this; cases this
    have hσ₀_not : σ₀ ∉ pairs'.map (fun p => p.2.1) := fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact hfr_s' p hp (.inl ⟨.unnamed u₀, .borrowMut ℓ₀ (.sym p.2.1 τ₀),
        State.set_self .., by simp [Val.containsSym]⟩)
    refine ⟨?_, List.nodup_cons.mpr ⟨hu₀_not, hnd_u'⟩, List.nodup_cons.mpr ⟨hσ₀_not, hnd_s'⟩,
      ?_, fun p hp => .tail _ (hmem_shr' p hp), fun id w hg => ?_⟩
    · intro u hm
      rcases List.mem_cons.mp hm with rfl | htl
      · exact hfreshAnon
      · have hne : Ident.unnamed u ≠ .unnamed u₀ := fun he => by cases he; exact hu₀_not htl
        have := hnone' u htl; rwa [State.set_ne _ _ hne] at this
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact hfreshSym
      · intro c; apply hfr_s' p htl
        rcases c with ⟨id', z, hid', hcz⟩ | hA
        · have hne : id' ≠ .unnamed u₀ := fun he => by subst he; rw [hfreshAnon] at hid'; cases hid'
          exact .inl ⟨id', z, by rwa [State.set_ne _ _ hne], hcz⟩
        · exact .inr hA
    · rcases hchar' id w hg with ⟨hg₀, hnu⟩ | ⟨u, σ, τ, ℓ, rfl, hm, rfl⟩ | hshr
      · by_cases he : id = .unnamed u₀
        · subst he; rw [State.set_self] at hg₀; cases hg₀
          exact .inr (.inl ⟨u₀, σ₀, τ₀, ℓ₀, rfl, .head _, rfl⟩)
        · rw [State.set_ne _ _ he] at hg₀
          exact .inl ⟨hg₀, fun u hu => ⟨fun hm => by
            rcases List.mem_cons.mp hm with rfl | htl
            · exact he hu
            · exact (hnu u hu).1 htl, (hnu u hu).2⟩⟩
      · exact .inr (.inl ⟨u, σ, τ, ℓ, rfl, .tail _ hm, rfl⟩)
      · exact .inr (.inr hshr)

theorem reorg_endMutBorrow_loanShr {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ : Ty} {v : Val}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) (hz : Ω.LoanShrClean)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (huniq : h_loan.UniqueAbsIn Ω) :
    Ω₁.lookup h_loan = some (.loanMut ℓ τ) ∧
    Ω₁.UniqueLoanShr ∧ Ω₁.LoanShrClean ∧
    Ω'.UniqueLoanShr ∧ Ω'.LoanShrClean ∧
    (∀ ℓ', Ω₁.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ') ∧
    (∀ ℓ', Ω'.findSharedLoanVal? ℓ' = Ω₁.findSharedLoanVal? ℓ') := by
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
      · rw [State.lookup_append hbor, Val.lookup_prepend] at hloan
        cases δ <;> try (simp [Val.lookup] at hloan)
        have hc := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hloan)
        simp [Val.canEndMutBor] at hc
    · exact hd
  have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
  have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  have huniq₁ : h_loan.UniqueAbsIn Ω₁ := huniq.of_update hupd₁
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₁]; exact hall
  have hns_bor := insideSharedValue_of_insideBorrowedValue_false hnotInBor
  have hns_loan := insideSharedValue_false_of_lookup_badInShared_pos hz hloan huniq (by simp [Val.badInShared])
  have hv_cnt : ∀ ℓ', v.countLoanShr ℓ' = 0 := fun ℓ' =>
    Val.countLoanShr_eq_zero_of_containsLoanShr_false (Val.containsLoanShr_false_of_canEndMutBor ℓ' hvalid)
  have hv_clean := Val.badLoanShrClean_eq_zero_of_no_loanShr
    (fun ℓ' => Val.containsLoanShr_false_of_canEndMutBor ℓ' hvalid)
  have hu₁ : Ω₁.UniqueLoanShr := fun ℓ' =>
    (hu ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hbor hupd₁ huniq_bor (Nat.zero_le _)
  have hz₁ : Ω₁.LoanShrClean :=
    isZeroOf_badLoanShrClean_of_update_le hz hbor hupd₁ huniq_bor (Or.inl hns_bor) (Nat.zero_le _)
  have hf₁ : ∀ ℓ', Ω₁.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' := fun ℓ' =>
    update_preserves_findSharedLoanVal?_of_find_eq hall hu hns_bor hbor hupd₁ (Nat.zero_le _)
      (by rw [Val.findSharedLoan?_eq_none_iff.mpr rfl,
          Val.findSharedLoan?_eq_none_iff.mpr (by simpa [Val.countLoanShr] using hv_cnt ℓ')])
  have hu' : Ω'.UniqueLoanShr := fun ℓ' =>
    (hu₁ ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hlook₁ hupd₂ huniq₁ (by rw [hv_cnt ℓ']; exact Nat.le_refl 0)
  have hz' : Ω'.LoanShrClean :=
    isZeroOf_badLoanShrClean_of_update_le hz₁ hlook₁ hupd₂ huniq₁
      (Or.inl (insideSharedValue_false_of_lookup_badInShared_pos hz₁ hlook₁ huniq₁ (by simp [Val.badInShared])))
      (by rw [hv_clean]; exact Nat.le_refl 0)
  have hf₂ : ∀ ℓ', Ω'.findSharedLoanVal? ℓ' = Ω₁.findSharedLoanVal? ℓ' := fun ℓ' =>
    update_preserves_findSharedLoanVal?_of_find_eq hall₁ hu₁
      (insideSharedValue_false_of_lookup_badInShared_pos hz₁ hlook₁ huniq₁ (by simp [Val.badInShared]))
      hlook₁ hupd₂ (by rw [hv_cnt ℓ']; exact Nat.le_refl 0)
      (by rw [Val.findSharedLoan?_eq_none_iff.mpr (hv_cnt ℓ'), Val.findSharedLoan?_eq_none_iff.mpr rfl])
  exact ⟨hlook₁, hu₁, hz₁, hu', hz', hf₁, hf₂⟩

theorem reorg_activateReserved_loanShr {Ω Ω₃ Ω' : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) (hz : Ω.LoanShrClean)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω') :
    h_borrow.Disjoint h_loan ∧
    Ω₃.lookup h_loan = some (.loanShr ℓ v) ∧
    Ω₃.UniqueLoanShr ∧ Ω₃.LoanShrClean ∧
    Ω'.UniqueLoanShr ∧ Ω'.LoanShrClean ∧
    (∀ ℓ', Ω₃.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ') ∧
    (∀ ℓ', ℓ' ≠ ℓ → Ω'.findSharedLoanVal? ℓ' = Ω₃.findSharedLoanVal? ℓ') := by
  have hdisj : h_borrow.Disjoint h_loan := by
    rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hloan with ⟨vh, rfl⟩ | hd
    · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hbor; rw [hbor] at hloan; cases hloan
      · rw [State.lookup_append hloan, Val.lookup_prepend] at hbor
        cases δ <;> try (simp [Val.lookup] at hbor)
        have hc := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hbor)
        simp [Val.canEndMutBor] at hc
    · exact hd
  have hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v) := by
    rw [State.lookup_of_update_disjoint hdisj hupd₁, hloan]
  have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs
  have huniq_loan₃ : h_loan.UniqueAbsIn Ω₃ := Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs
  have hall₃ : Ω₃.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₁]; exact hall
  have hns_bor := insideSharedValue_false_of_lookup_badInShared_pos hz hbor huniq_bor (by simp [Val.badInShared])
  have hv_cnt : ∀ ℓ', v.countLoanShr ℓ' = 0 := fun ℓ' =>
    Val.countLoanShr_eq_zero_of_containsLoanShr_false (Val.containsLoanShr_false_of_canEndMutBor ℓ' hvalid)
  have hv_clean := Val.badLoanShrClean_eq_zero_of_no_loanShr
    (fun ℓ' => Val.containsLoanShr_false_of_canEndMutBor ℓ' hvalid)
  have hu₃ : Ω₃.UniqueLoanShr := fun ℓ' =>
    (hu ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hbor hupd₁ huniq_bor
      (by simp [Val.countLoanShr, hv_cnt ℓ'])
  have hz₃ : Ω₃.LoanShrClean :=
    isZeroOf_badLoanShrClean_of_update_le hz hbor hupd₁ huniq_bor (Or.inl hns_bor)
      (by simp [Val.badLoanShrClean, hv_clean])
  have hf₃ : ∀ ℓ', Ω₃.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' := fun ℓ' =>
    update_preserves_findSharedLoanVal?_of_find_eq hall hu hns_bor hbor hupd₁
      (by simp [Val.countLoanShr, hv_cnt ℓ'])
      (by rw [Val.findSharedLoan?_eq_none_iff.mpr (by simp [Val.countLoanShr, hv_cnt ℓ']),
          Val.findSharedLoan?_eq_none_iff.mpr rfl])
  have hu' : Ω'.UniqueLoanShr := fun ℓ' =>
    (hu₃ ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hlook₃ hupd₂ huniq_loan₃ (Nat.zero_le _)
  have hz' : Ω'.LoanShrClean :=
    isZeroOf_badLoanShrClean_of_update_le hz₃ hlook₃ hupd₂ huniq_loan₃ (Or.inl hnotInShr) (Nat.zero_le _)
  have hf' : ∀ ℓ', ℓ' ≠ ℓ → Ω'.findSharedLoanVal? ℓ' = Ω₃.findSharedLoanVal? ℓ' := fun ℓ' hne =>
    update_preserves_findSharedLoanVal?_of_find_eq hall₃ hu₃ hnotInShr hlook₃ hupd₂ (Nat.zero_le _)
      (by rw [Val.findSharedLoan?_eq_none_iff.mpr rfl,
          Val.findSharedLoan?_eq_none_iff.mpr (by simp [Val.countLoanShr, beq_false_of_ne hne, hv_cnt ℓ'])])
  exact ⟨hdisj, hlook₃, hu₃, hz₃, hu', hz', hf₃, hf'⟩

theorem ReorgHLLCM.preserves_loanShr {m : SymMode} {Ω Ω' : State} {k e : HLLC.Expr}
    (hreorg : ReorgHLLCM m Ω Ω' k e) (hall : Ω.AllUniqueAbs)
    (hu : Ω.UniqueLoanShr) (hz : Ω.LoanShrClean) :
    Ω'.AllUniqueAbs ∧ Ω'.UniqueLoanShr ∧ Ω'.LoanShrClean := by
  induction hreorg with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ _ _ huniq _ =>
    obtain ⟨_, _, _, hu', hz', _, _⟩ :=
      reorg_endMutBorrow_loanShr hall hu hz hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ huniq
    refine ⟨?_, hu', hz'⟩
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₂, State.abs_map_absId_update hupd₁]; exact hall
  | endSharedReservedBorrow hlook _ hnotInBor hnotInAbs _ hupd =>
    refine ⟨?_, fun ℓ => (hu ℓ).of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hlook hupd
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) (Nat.zero_le _),
      isZeroOf_badLoanShrClean_of_update_le hz hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
        (Or.inl (insideSharedValue_of_insideBorrowedValue_false hnotInBor)) (Nat.zero_le _)⟩
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hall
  | endSharedLoan hlook _ hupd _ huniq =>
    refine ⟨?_, fun ℓ' => (hu ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hlook hupd huniq
        (by simp only [Val.countLoanShr]; split <;> omega),
      isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq (Or.inr (Nat.le_refl _))
        (by simp [Val.badLoanShrClean])⟩
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hall
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr _ _ _ hupd₁ hupd₂ _ _ =>
    obtain ⟨_, _, _, _, hu', hz', _, _⟩ :=
      reorg_activateReserved_loanShr hall hu hz hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hupd₁ hupd₂
    refine ⟨?_, hu', hz'⟩
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₂, State.abs_map_absId_update hupd₁]; exact hall
  | expandPair _ hlook _ _ _ hupd huniq =>
    refine ⟨?_, fun ℓ' => (hu ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hlook hupd huniq (Nat.le_refl 0),
      isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq (Or.inr (Nat.le_refl 0)) (Nat.le_refl 0)⟩
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hall
  | endAbstraction _ _ hrel _ _ =>
    obtain ⟨hu', hz', _⟩ := hrel.preserves_loanShr (fun ℓ => (hu ℓ).of_removeAbs _) (hz.of_removeAbs _)
    refine ⟨?_, hu', hz'⟩
    unfold State.AllUniqueAbs; rw [hrel.abs_eq]; exact hall.removeAbs _
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨ha₁, hu₁, hz₁⟩ := ih₁ hall hu hz
    exact ih₂ ha₁ hu₁ hz₁
  | none => exact ⟨hall, hu, hz⟩


theorem ReorgEnv.preserves_loanShr {m : SymMode} {S S' : EnvState}
    (hreorg : ReorgEnv m S S') (hall : S.Ω.AllUniqueAbs)
    (hu : S.Ω.UniqueLoanShr) (hz : S.Ω.LoanShrClean) :
    S'.Ω.AllUniqueAbs ∧ S'.Ω.UniqueLoanShr ∧ S'.Ω.LoanShrClean :=
  let ⟨_, hh⟩ := hreorg.exists_hllc (.val (.lit .unit))
  hh.preserves_loanShr hall hu hz

end LeanDev.LLBCSharp
