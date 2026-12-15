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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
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
    rcases hloan with ⟨_, rfl, rfl⟩ | ⟨_, hfresh, rfl⟩
    · rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd
      injection hupd with heq; subst heq; exact ⟨hu, hz⟩
    · exact freshSharedLoan_preserves_loanShr hlook hfresh hupd huniq hvalid hu hz
  | @reservedBorrow _ _ h _ _ _ hres hlook hvalid hloan hupd =>
    have huniq := hall.uniqueAbsIn h
    rcases hloan with ⟨_, rfl, rfl⟩ | ⟨_, hfresh, rfl⟩
    · rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd
      injection hupd with heq; subst heq; exact ⟨hu, hz⟩
    · exact freshSharedLoan_preserves_loanShr hlook hfresh hupd huniq hvalid hu hz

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

theorem ReleaseAbsValsI.vals_countLoanShr_zero {Ω₀ Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsI Ω₀ vs Ω' pairs shrPairs) {z : Val} (hz : z ∈ vs) (ℓ : Loan) :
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
  | mutBorrow _ _ _ _ _ hv' _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · have hnl := Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv'
      have : ∀ u : Val, u.hasNoLoansOrBorrows = Bool.true → u.countLoanShr ℓ = 0 := by
        intro u hu; induction u <;> simp_all [Val.hasNoLoansOrBorrows, Val.countLoanShr]
      simpa [Val.countLoanShr] using this _ hnl
    · exact ih htl

theorem ReleaseAbsValsI.preserves_loanShr {Ω₀ Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsI Ω₀ vs Ω' pairs shrPairs) (hu : Ω₀.UniqueLoanShr) (hz : Ω₀.LoanShrClean) :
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
  | mutBorrow hfreshAnon _ _ _ _ _ _ ih =>
    obtain ⟨hu', hz', hf'⟩ := ih (fun ℓ => (hu ℓ).of_set_zero_general _ rfl)
      (hz.of_set_zero_general _ rfl)
    exact ⟨hu', hz', fun ℓ => (hf' ℓ).trans (State.findSharedLoanVal?_eq_of_set_no_loanShr
      (hu ℓ) (fun w hw => by rw [hfreshAnon] at hw; cases hw) rfl)⟩

theorem ReleaseAbsValsNestedI.vals_countLoanShr_zero {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs)
    {z : Val} (hz : z ∈ vs) (ℓ : Loan) : z.countLoanShr ℓ = 0 := by
  induction hrel with
  | nil => cases hz
  | plain hplain _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · have : ∀ u : Val, u.hasNoLoansOrBorrows = Bool.true → u.countLoanShr ℓ = 0 := by
        intro u hu; induction u <;> simp_all [Val.hasNoLoansOrBorrows, Val.countLoanShr]
      exact this z hplain
    · exact ih htl
  | sharedBorrow _ _ ih => rcases List.mem_cons.mp hz with rfl | htl; rfl; exact ih htl
  | mutBorrow _ _ _ _ _ hv' _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · have hnl := Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv'
      have : ∀ u : Val, u.hasNoLoansOrBorrows = Bool.true → u.countLoanShr ℓ = 0 := by
        intro u hu; induction u <;> simp_all [Val.hasNoLoansOrBorrows, Val.countLoanShr]
      simpa [Val.countLoanShr] using this _ hnl
    · exact ih htl
  | mutBorrowPending _ _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl; rfl; exact ih htl

private theorem State.resolvePendingLoanProjs_preserves_loanShr {Ω : State} (ℓ₀ : Loan) (σ_new : SymId) :
    (Ω.UniqueLoanShr → (Ω.resolvePendingLoanProjs ℓ₀ σ_new).UniqueLoanShr) ∧
    (Ω.LoanShrClean → (Ω.resolvePendingLoanProjs ℓ₀ σ_new).LoanShrClean) ∧
    (∀ ℓ, (Ω.resolvePendingLoanProjs ℓ₀ σ_new).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ) := by
  refine ⟨fun hu ℓ => ?_, fun hz => ?_, fun ℓ => ?_⟩
  · have ha : absSumCnt (Val.countLoanShr ℓ) (Ω.resolvePendingLoanProjs ℓ₀ σ_new).abs =
        absSumCnt (Val.countLoanShr ℓ) Ω.abs := by
      simp [State.resolvePendingLoanProjs, absSumCnt, List.map_map, Function.comp_def]
    rcases hu ℓ with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, by simpa [ha] using h3, fun ⟨a, b⟩ => h4 ⟨a, by simpa [ha] using b⟩⟩
  · have ha : absSumCnt Val.badLoanShrClean (Ω.resolvePendingLoanProjs ℓ₀ σ_new).abs =
        absSumCnt Val.badLoanShrClean Ω.abs := by
      simp [State.resolvePendingLoanProjs, absSumCnt, List.map_map, Function.comp_def]
    exact ⟨hz.1, by simpa [ha] using hz.2⟩
  · dsimp only [State.findSharedLoanVal?, State.resolvePendingLoanProjs, HOrElse.hOrElse, OrElse.orElse]
    congr 1; funext _
    induction Ω.abs with
    | nil => rfl
    | cons A rest ih =>
      simp only [List.map_cons, List.findSome?]
      cases List.findSome? (fun v => Val.findSharedLoan? ℓ v) A.vals <;> simp [ih]

theorem ReleaseAbsValsNestedI.preserves_loanShr {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs)
    (hu : Ω₀.UniqueLoanShr) (hz : Ω₀.LoanShrClean) :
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
  | mutBorrow hfreshAnon _ _ _ _ _ _ ih =>
    obtain ⟨hu', hz', hf'⟩ := ih (fun ℓ => (hu ℓ).of_set_zero_general _ rfl)
      (hz.of_set_zero_general _ rfl)
    exact ⟨hu', hz', fun ℓ => (hf' ℓ).trans (State.findSharedLoanVal?_eq_of_set_no_loanShr
      (hu ℓ) (fun w hw => by rw [hfreshAnon] at hw; cases hw) rfl)⟩
  | @mutBorrowPending Ω _ ℓ₀ u σ_new τ_in _ _ _ _ _ _ hfreshAnon _ _ _ _ ih =>
    have hu₁ : (Ω.set (.unnamed u) (.borrowMut ℓ₀ (.symB σ_new τ_in))).UniqueLoanShr :=
      fun ℓ => (hu ℓ).of_set_zero_general _ rfl
    have hz₁ : (Ω.set (.unnamed u) (.borrowMut ℓ₀ (.symB σ_new τ_in))).LoanShrClean :=
      hz.of_set_zero_general _ rfl
    have hr := State.resolvePendingLoanProjs_preserves_loanShr
      (Ω := Ω.set (.unnamed u) (.borrowMut ℓ₀ (.symB σ_new τ_in))) ℓ₀ σ_new
    obtain ⟨hu', hz', hf'⟩ := ih (hr.1 hu₁) (hr.2.1 hz₁)
    refine ⟨hu', hz', fun ℓ => (hf' ℓ).trans ((hr.2.2 ℓ).trans ?_)⟩
    exact State.findSharedLoanVal?_eq_of_set_no_loanShr (hu ℓ)
      (fun w hw => by rw [hfreshAnon] at hw; cases hw) rfl

private theorem ReleaseAbsValsNestedI.abs_map_absId {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs) :
    Ω'.abs.map RegionAbs.absId = Ω₀.abs.map RegionAbs.absId := by
  induction hrel with
  | nil => rfl
  | plain _ _ ih => exact ih
  | sharedBorrow _ _ ih => exact ih
  | mutBorrow _ _ _ _ _ _ _ ih => exact ih
  | mutBorrowPending _ _ _ _ _ _ _ ih =>
    simpa [State.resolvePendingLoanProjs, List.map_map, Function.comp_def] using ih

theorem ReleaseAbsValsI.inv {Ω₀ Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsI Ω₀ vs Ω' pairs shrPairs) :
    (∀ u ∈ pairs.map Prod.fst ++ shrPairs.map Prod.fst, Ω₀ (.unnamed u) = none) ∧
    (pairs.map Prod.fst ++ shrPairs.map Prod.fst).Nodup ∧
    (pairs.map (fun p => p.2.1)).Nodup ∧
    (∀ p ∈ pairs, Ω₀.FreshSym p.2.1) ∧
    (∀ p ∈ shrPairs, Val.borrowShr p.2.1 p.2.2 ∈ vs) ∧
    (∀ id w, Ω' id = some w →
      (Ω₀ id = some w ∧ ∀ u, id = .unnamed u → u ∉ pairs.map Prod.fst ∧ u ∉ shrPairs.map Prod.fst) ∨
      (∃ u σ τ ℓ, id = .unnamed u ∧ (u, σ, τ) ∈ pairs ∧
        (w = .borrowMut ℓ (.sym σ τ) ∨ w = .borrowMut ℓ (.symB σ τ))) ∨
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
  | @mutBorrow Ω_cur _ ℓ₀ _ _ u₀ σ₀ τ₀ pairs' shrPairs' hfreshAnon hfreshSym _ _ _ _ _ ih =>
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
    · rcases hchar' id w hg with ⟨hg₀, hnu⟩ | ⟨u, σ, τ, ℓ, rfl, hm, hw⟩ | hshr
      · by_cases he : id = .unnamed u₀
        · subst he; rw [State.set_self] at hg₀; cases hg₀
          exact .inr (.inl ⟨u₀, σ₀, τ₀, ℓ₀, rfl, .head _, .inl rfl⟩)
        · rw [State.set_ne _ _ he] at hg₀
          exact .inl ⟨hg₀, fun u hu => ⟨fun hm => by
            rcases List.mem_cons.mp hm with rfl | htl
            · exact he hu
            · exact (hnu u hu).1 htl, (hnu u hu).2⟩⟩
      · exact .inr (.inl ⟨u, σ, τ, ℓ, rfl, .tail _ hm, hw⟩)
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

private theorem Val.containsLoanShr_false_of_canSplitPendingMut (ℓ : Loan) {v : Val}
    (hv : v.canSplitPendingMut = Bool.true) : v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | sym _ _ | symB _ _ => rfl
  | loanShr _ _ | borrowRes _ _ | ignored _ => simp [Val.canSplitPendingMut] at hv
  | left w _ ih | right w _ ih | borrowMut _ w ih =>
    exact ih (by simpa [Val.canSplitPendingMut] using hv)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.canSplitPendingMut, Bool.and_eq_true] at hv
    simp [Val.containsLoanShr, ih₀ hv.1, ih₁ hv.2]

private theorem splitPendingByTy_fst_no_loanShr_of_canSplitPendingMut (R : List RegionVar)
    {v : Val} (τ : Ty) (hv : v.canSplitPendingMut = Bool.true) :
    (∀ ℓ, (splitPendingByTy R v τ).1.containsLoanShr ℓ = Bool.false) ∧
    (splitPendingByTy R v τ).1.badLoanShrClean = 0 := by
  have hclean_of : ∀ u : Val, (∀ ℓ, u.containsLoanShr ℓ = Bool.false) → u.badLoanShrClean = 0 :=
    fun u hu => Val.badLoanShrClean_eq_zero_of_no_loanShr hu
  have h1 : ∀ ℓ, (splitPendingByTy R v τ).1.containsLoanShr ℓ = Bool.false := by
    intro ℓ
    induction v generalizing τ with
    | lit _ | rawPtr _ _ _ | borrowShr _ _ | sym _ _ | symB _ _ =>
      cases τ <;> simp [splitPendingByTy, Val.containsLoanShr] <;>
        first | rfl | (split <;> rfl)
    | loanMut _ _ =>
      cases τ <;> simp [splitPendingByTy, Val.containsLoanShr] <;>
        first | rfl | (split <;> rfl)
    | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
      simp [Val.canSplitPendingMut] at hv
    | left w _ ih =>
      cases τ with
      | sum τ₀ τ₁ =>
        have hw : w.canSplitPendingMut = Bool.true := by simpa [Val.canSplitPendingMut] using hv
        simpa [splitPendingByTy, Val.containsLoanShr] using ih τ₀ hw
      | _ => simpa [splitPendingByTy] using Val.containsLoanShr_false_of_canSplitPendingMut ℓ hv
    | right w _ ih =>
      cases τ with
      | sum τ₀ τ₁ =>
        have hw : w.canSplitPendingMut = Bool.true := by simpa [Val.canSplitPendingMut] using hv
        simpa [splitPendingByTy, Val.containsLoanShr] using ih τ₁ hw
      | _ => simpa [splitPendingByTy] using Val.containsLoanShr_false_of_canSplitPendingMut ℓ hv
    | pair v₀ v₁ ih₀ ih₁ =>
      simp only [Val.canSplitPendingMut, Bool.and_eq_true] at hv
      cases τ with
      | pair τ₀ τ₁ =>
        simp [splitPendingByTy, Val.containsLoanShr, ih₀ τ₀ hv.1, ih₁ τ₁ hv.2]
      | _ =>
        simpa [splitPendingByTy] using Val.containsLoanShr_false_of_canSplitPendingMut ℓ
          (by simp [Val.canSplitPendingMut, hv])
    | borrowMut ℓ' w ih =>
      have hw : w.canSplitPendingMut = Bool.true := by simpa [Val.canSplitPendingMut] using hv
      cases τ with
      | refMut ρ' τ' =>
        dsimp only [splitPendingByTy]
        split
        · exact ih τ' hw
        · simpa [Val.containsLoanShr] using ih τ' hw
      | _ => simpa [splitPendingByTy] using Val.containsLoanShr_false_of_canSplitPendingMut ℓ hv
  exact ⟨h1, hclean_of _ h1⟩

private theorem splitPendingByTy_fst_no_loanShr (R : List RegionVar) {v : Val} (τ : Ty)
    (hv : v.canEndMutBor = Bool.true) :
    (∀ ℓ, (splitPendingByTy R v τ).1.containsLoanShr ℓ = Bool.false) ∧
    (splitPendingByTy R v τ).1.badLoanShrClean = 0 := by
  have hclean_of : ∀ u : Val, (∀ ℓ, u.containsLoanShr ℓ = Bool.false) → u.badLoanShrClean = 0 :=
    fun u hu => Val.badLoanShrClean_eq_zero_of_no_loanShr hu
  have h1 : ∀ ℓ, (splitPendingByTy R v τ).1.containsLoanShr ℓ = Bool.false := by
    intro ℓ
    induction v generalizing τ with
    | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | sym _ _ | symB _ _ =>
      cases τ <;> simp [splitPendingByTy, Val.containsLoanShr] <;>
        first | rfl | (split <;> rfl)
    | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ => simp [Val.canEndMutBor] at hv
    | left w _ ih =>
      cases τ with
      | sum τ₀ τ₁ =>
        have hw : w.canEndMutBor = Bool.true := by simpa [Val.canEndMutBor] using hv
        simpa [splitPendingByTy, Val.containsLoanShr] using ih τ₀ hw
      | _ => simpa [splitPendingByTy] using Val.containsLoanShr_false_of_canEndMutBor ℓ hv
    | right w _ ih =>
      cases τ with
      | sum τ₀ τ₁ =>
        have hw : w.canEndMutBor = Bool.true := by simpa [Val.canEndMutBor] using hv
        simpa [splitPendingByTy, Val.containsLoanShr] using ih τ₁ hw
      | _ => simpa [splitPendingByTy] using Val.containsLoanShr_false_of_canEndMutBor ℓ hv
    | pair v₀ v₁ ih₀ ih₁ =>
      simp only [Val.canEndMutBor, Bool.and_eq_true] at hv
      cases τ with
      | pair τ₀ τ₁ =>
        simp [splitPendingByTy, Val.containsLoanShr, ih₀ τ₀ hv.1, ih₁ τ₁ hv.2]
      | _ =>
        simpa [splitPendingByTy] using Val.containsLoanShr_false_of_canEndMutBor ℓ
          (by simp [Val.canEndMutBor, hv])
    | borrowMut ℓ' w ih =>
      have hw : w.canEndMutBor = Bool.true := by simpa [Val.canEndMutBor] using hv
      cases τ with
      | refMut ρ' τ' =>
        dsimp only [splitPendingByTy]
        split
        · exact ih τ' hw
        · simpa [Val.containsLoanShr] using ih τ' hw
      | _ => simpa [splitPendingByTy] using Val.containsLoanShr_false_of_canEndMutBor ℓ hv
  exact ⟨h1, hclean_of _ h1⟩

private theorem splitPendingByTy_pipeVals_no_loanShr (R : List RegionVar) (v : Val) (τ : Ty) :
    ∀ z ∈ (splitPendingByTy R v τ).2.1,
      (∀ ℓ, z.countLoanShr ℓ = 0) ∧ z.badLoanShrClean = 0 := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | borrowRes _ _ | sym _ _ | ignored _
  | loanShr _ _ =>
    cases τ <;> simp [splitPendingByTy]
  | borrowShr _ _ =>
    cases τ <;> simp [splitPendingByTy] <;>
      first | exact False.elim ‹_› | (split <;> simp [Val.countLoanShr, Val.badLoanShrClean])
  | loanMut _ _ =>
    cases τ <;> simp [splitPendingByTy] <;>
      first | exact False.elim ‹_› | (split <;> simp)
  | symB _ _ =>
    cases τ <;> simp [splitPendingByTy] <;>
      first | exact False.elim ‹_› | (split <;> simp)
  | left w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => intro z hz; exact ih τ₀ z hz
    | _ => simp [splitPendingByTy]
  | right w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => intro z hz; exact ih τ₁ z hz
    | _ => simp [splitPendingByTy]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      intro z hz
      simp only [splitPendingByTy, List.mem_append] at hz
      rcases hz with h₀ | h₁
      · exact ih₀ τ₀ z h₀
      · exact ih₁ τ₁ z h₁
    | _ => simp [splitPendingByTy]
  | borrowMut ℓ' w ih =>
    cases τ with
    | refMut ρ' τ' =>
      intro z hz
      dsimp only [splitPendingByTy] at hz
      split at hz
      · rw [List.mem_singleton.mp hz]; exact ⟨fun _ => rfl, rfl⟩
      · exact ih τ' z hz
    | _ => simp [splitPendingByTy]

private theorem splitPendingByTyDag_fst_no_loanShr_of_canSplitPendingMut (R : List RegionVar)
    {v : Val} (τ : Ty) (hv : v.canSplitPendingMut = Bool.true) :
    (∀ ℓ, (splitPendingByTyDag R v τ).1.containsLoanShr ℓ = Bool.false) ∧
    (splitPendingByTyDag R v τ).1.badLoanShrClean = 0 := by
  have hclean_of : ∀ u : Val, (∀ ℓ, u.containsLoanShr ℓ = Bool.false) → u.badLoanShrClean = 0 :=
    fun u hu => Val.badLoanShrClean_eq_zero_of_no_loanShr hu
  have h1 : ∀ ℓ, (splitPendingByTyDag R v τ).1.containsLoanShr ℓ = Bool.false := by
    intro ℓ
    induction v generalizing τ with
    | lit _ | rawPtr _ _ _ | borrowShr _ _ | sym _ _ | symB _ _ =>
      cases τ <;> simp [splitPendingByTyDag, Val.containsLoanShr] <;>
        first | rfl | (split <;> rfl)
    | loanMut _ _ =>
      cases τ <;> simp [splitPendingByTyDag, Val.containsLoanShr] <;>
        first | rfl | (split <;> rfl)
    | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
      simp [Val.canSplitPendingMut] at hv
    | left w _ ih =>
      cases τ with
      | sum τ₀ τ₁ =>
        have hw : w.canSplitPendingMut = Bool.true := by simpa [Val.canSplitPendingMut] using hv
        simpa [splitPendingByTyDag, Val.containsLoanShr] using ih τ₀ hw
      | _ => simpa [splitPendingByTyDag] using Val.containsLoanShr_false_of_canSplitPendingMut ℓ hv
    | right w _ ih =>
      cases τ with
      | sum τ₀ τ₁ =>
        have hw : w.canSplitPendingMut = Bool.true := by simpa [Val.canSplitPendingMut] using hv
        simpa [splitPendingByTyDag, Val.containsLoanShr] using ih τ₁ hw
      | _ => simpa [splitPendingByTyDag] using Val.containsLoanShr_false_of_canSplitPendingMut ℓ hv
    | pair v₀ v₁ ih₀ ih₁ =>
      simp only [Val.canSplitPendingMut, Bool.and_eq_true] at hv
      cases τ with
      | pair τ₀ τ₁ =>
        simp [splitPendingByTyDag, Val.containsLoanShr, ih₀ τ₀ hv.1, ih₁ τ₁ hv.2]
      | _ =>
        simpa [splitPendingByTyDag] using Val.containsLoanShr_false_of_canSplitPendingMut ℓ
          (by simp [Val.canSplitPendingMut, hv])
    | borrowMut ℓ' w ih =>
      have hw : w.canSplitPendingMut = Bool.true := by simpa [Val.canSplitPendingMut] using hv
      cases τ with
      | refMut ρ' τ' =>
        dsimp only [splitPendingByTyDag]
        split
        · exact ih τ' hw
        · simpa [Val.containsLoanShr] using ih τ' hw
      | _ => simpa [splitPendingByTyDag] using Val.containsLoanShr_false_of_canSplitPendingMut ℓ hv
  exact ⟨h1, hclean_of _ h1⟩

private theorem splitPendingByTyDag_pipeVals_no_loanShr (R : List RegionVar) (v : Val) (τ : Ty) :
    ∀ z ∈ (splitPendingByTyDag R v τ).2.1,
      (∀ ℓ, z.countLoanShr ℓ = 0) ∧ z.badLoanShrClean = 0 := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | borrowRes _ _ | sym _ _ | ignored _
  | loanShr _ _ =>
    cases τ <;> simp [splitPendingByTyDag]
  | borrowShr _ _ =>
    cases τ <;> simp [splitPendingByTyDag] <;>
      first | exact False.elim ‹_› | (split <;> simp [Val.countLoanShr, Val.badLoanShrClean])
  | loanMut _ _ =>
    cases τ <;> simp [splitPendingByTyDag] <;>
      first | exact False.elim ‹_› | (split <;> simp)
  | symB _ _ =>
    cases τ <;> simp [splitPendingByTyDag] <;>
      first | exact False.elim ‹_› | (split <;> simp)
  | left w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => intro z hz; exact ih τ₀ z hz
    | _ => simp [splitPendingByTyDag]
  | right w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => intro z hz; exact ih τ₁ z hz
    | _ => simp [splitPendingByTyDag]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      intro z hz
      simp only [splitPendingByTyDag, List.mem_append] at hz
      rcases hz with h₀ | h₁
      · exact ih₀ τ₀ z h₀
      · exact ih₁ τ₁ z h₁
    | _ => simp [splitPendingByTyDag]
  | borrowMut ℓ' w ih =>
    cases τ with
    | refMut ρ' τ' =>
      intro z hz
      dsimp only [splitPendingByTyDag] at hz
      split at hz
      · rcases List.mem_cons.mp hz with rfl | htl
        · exact ⟨fun _ => rfl, rfl⟩
        · exact ih τ' z htl
      · exact ih τ' z hz
    | _ => simp [splitPendingByTyDag]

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

theorem ReleaseAbsProjsI.preserves_uniqueLoanShr {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) (hu : Ω.UniqueLoanShr) :
    Ω'.UniqueLoanShr := fun ℓ =>
  hrel.preserves_atMostOneOf (hu ℓ)

theorem ReleaseAbsProjsI.preserves_loanShrClean {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) (hz : Ω.LoanShrClean) :
    Ω'.LoanShrClean :=
  hrel.preserves_isZeroOf hz

theorem ReleaseAbsProjsI.preserves_findSharedLoanVal? {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) (ℓ : Loan) :
    Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  induction hrel with
  | nil => rfl
  | projBorrows _ _ _ _ _ _ _ _ _ _ ih
  | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih.trans (State.findSharedLoanVal?_updateAbsProjs ..)

section MapAbsProjsLoanShr

private theorem mapAbsProjs_absSumCnt_eq' {cnt : Val → Nat} {As : List RegionAbs}
    {f : RegionAbs → RegionAbs} (hvals : ∀ A, (f A).vals = A.vals) :
    absSumCnt cnt (As.map f) = absSumCnt cnt As := by
  simp only [absSumCnt, List.map_map]
  congr 1
  exact List.map_congr_left fun A _ => by simp [hvals A]

private theorem mapAbsProjs_uniqueLoanShr {Ω : State} {f : RegionAbs → RegionAbs}
    (hvals : ∀ A, (f A).vals = A.vals) (hu : Ω.UniqueLoanShr) :
    ({ Ω with abs := Ω.abs.map f } : State).UniqueLoanShr := fun ℓ => by
  rcases hu ℓ with ⟨hcnt, hpair, habs, hcross⟩
  refine ⟨hcnt, hpair, ?_, ?_⟩
  · simpa [mapAbsProjs_absSumCnt_eq' hvals] using habs
  · exact fun ⟨he, ha⟩ => hcross ⟨he, (mapAbsProjs_absSumCnt_eq' hvals).symm ▸ ha⟩

private theorem mapAbsProjs_loanShrClean {Ω : State} {f : RegionAbs → RegionAbs}
    (hvals : ∀ A, (f A).vals = A.vals) (hz : Ω.LoanShrClean) :
    ({ Ω with abs := Ω.abs.map f } : State).LoanShrClean :=
  ⟨hz.1, by simpa [mapAbsProjs_absSumCnt_eq' hvals] using hz.2⟩

private theorem mapAbsProjs_findSharedLoanVal? (Ω : State) (f : RegionAbs → RegionAbs)
    (hvals : ∀ A, (f A).vals = A.vals) (ℓ : Loan) :
    ({ Ω with abs := Ω.abs.map f } : State).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  have hmap : (Ω.abs.map f).findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) =
      Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) := by
    induction Ω.abs with
    | nil => rfl
    | cons A As ih =>
      simp only [List.map_cons, List.findSome?_cons, hvals A]
      cases A.vals.findSome? (fun v => v.findSharedLoan? ℓ) with
      | none => exact ih
      | some _ => rfl
  simp only [State.findSharedLoanVal?, hmap]

private theorem mapAbsProjs_containsLoanShr_iff {Ω : State} {f : RegionAbs → RegionAbs}
    (hvals : ∀ A, (f A).vals = A.vals) (ℓ : Loan) :
    ({ Ω with abs := Ω.abs.map f } : State).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := by
  simp only [State.containsLoanShr, RegionAbs.containsLoanShr, List.mem_map]
  constructor
  · rintro (h | ⟨B, ⟨A, hA, rfl⟩, hc⟩)
    · exact .inl h
    · rw [hvals] at hc; exact .inr ⟨A, hA, hc⟩
  · rintro (h | ⟨A, hA, hc⟩)
    · exact .inl h
    · exact .inr ⟨f A, ⟨A, hA, rfl⟩, (hvals A).symm ▸ hc⟩

private theorem mapAbsProjs_envBorrowsHaveLoan {Ω : State} {f : RegionAbs → RegionAbs}
    (hvals : ∀ A, (f A).vals = A.vals) (hno : Ω.EnvBorrowsHaveLoan) :
    ({ Ω with abs := Ω.abs.map f } : State).EnvBorrowsHaveLoan :=
  fun id v ℓ hid hb => (mapAbsProjs_containsLoanShr_iff hvals ℓ).mpr (hno id v ℓ hid hb)

private theorem mapAbsProjs_sharedLoansBorrowsHaveLoan {Ω : State} (f : RegionAbs → RegionAbs)
    (hvals : ∀ A, (f A).vals = A.vals) (hshr : Ω.SharedLoansBorrowsHaveLoan) :
    ({ Ω with abs := Ω.abs.map f } : State).SharedLoansBorrowsHaveLoan :=
  fun ℓ_s w_s ℓ hf hb =>
    (mapAbsProjs_containsLoanShr_iff hvals ℓ).mpr
      (hshr ℓ_s w_s ℓ ((mapAbsProjs_findSharedLoanVal? Ω f hvals ℓ_s).symm.trans hf) hb)

end MapAbsProjsLoanShr

theorem State.expandSymPairProjs_preserves_uniqueLoanShr (Ω : State) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty)
    (hu : Ω.UniqueLoanShr) : (Ω.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁).UniqueLoanShr :=
  mapAbsProjs_uniqueLoanShr (fun _ => rfl) hu

theorem State.expandSymPairProjs_preserves_loanShrClean (Ω : State) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty)
    (hz : Ω.LoanShrClean) : (Ω.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁).LoanShrClean :=
  mapAbsProjs_loanShrClean (fun _ => rfl) hz

theorem State.expandSymPairProjs_preserves_findSharedLoanVal? (Ω : State) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty)
    (ℓ : Loan) : (Ω.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
  mapAbsProjs_findSharedLoanVal? Ω (RegionAbs.expandSymPair σ σ₀ σ₁ τ₀ τ₁) (fun _ => rfl) ℓ

theorem State.expandSymPairProjs_preserves_envBorrowsHaveLoan (Ω : State) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty)
    (hno : Ω.EnvBorrowsHaveLoan) : (Ω.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁).EnvBorrowsHaveLoan :=
  mapAbsProjs_envBorrowsHaveLoan (fun _ => rfl) hno

theorem State.expandSymPairProjs_preserves_sharedLoansBorrowsHaveLoan (Ω : State) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty)
    (hshr : Ω.SharedLoansBorrowsHaveLoan) : (Ω.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁).SharedLoansBorrowsHaveLoan :=
  mapAbsProjs_sharedLoansBorrowsHaveLoan (RegionAbs.expandSymPair σ σ₀ σ₁ τ₀ τ₁) (fun _ => rfl) hshr

theorem State.expandSymSumLeftProjs_preserves_uniqueLoanShr (Ω : State) (σ σ₀ : SymId) (τ₀ : Ty)
    (hu : Ω.UniqueLoanShr) : (Ω.expandSymSumLeftProjs σ σ₀ τ₀).UniqueLoanShr :=
  mapAbsProjs_uniqueLoanShr (fun _ => rfl) hu

theorem State.expandSymSumLeftProjs_preserves_loanShrClean (Ω : State) (σ σ₀ : SymId) (τ₀ : Ty)
    (hz : Ω.LoanShrClean) : (Ω.expandSymSumLeftProjs σ σ₀ τ₀).LoanShrClean :=
  mapAbsProjs_loanShrClean (fun _ => rfl) hz

theorem State.expandSymSumLeftProjs_preserves_findSharedLoanVal? (Ω : State) (σ σ₀ : SymId) (τ₀ : Ty)
    (ℓ : Loan) : (Ω.expandSymSumLeftProjs σ σ₀ τ₀).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
  mapAbsProjs_findSharedLoanVal? Ω (RegionAbs.expandSymSumLeft σ σ₀ τ₀) (fun _ => rfl) ℓ

theorem State.expandSymSumLeftProjs_preserves_envBorrowsHaveLoan (Ω : State) (σ σ₀ : SymId) (τ₀ : Ty)
    (hno : Ω.EnvBorrowsHaveLoan) : (Ω.expandSymSumLeftProjs σ σ₀ τ₀).EnvBorrowsHaveLoan :=
  mapAbsProjs_envBorrowsHaveLoan (fun _ => rfl) hno

theorem State.expandSymSumLeftProjs_preserves_sharedLoansBorrowsHaveLoan (Ω : State) (σ σ₀ : SymId) (τ₀ : Ty)
    (hshr : Ω.SharedLoansBorrowsHaveLoan) : (Ω.expandSymSumLeftProjs σ σ₀ τ₀).SharedLoansBorrowsHaveLoan :=
  mapAbsProjs_sharedLoansBorrowsHaveLoan (RegionAbs.expandSymSumLeft σ σ₀ τ₀) (fun _ => rfl) hshr

theorem State.expandSymSumRightProjs_preserves_uniqueLoanShr (Ω : State) (σ σ₁ : SymId) (τ₁ : Ty)
    (hu : Ω.UniqueLoanShr) : (Ω.expandSymSumRightProjs σ σ₁ τ₁).UniqueLoanShr :=
  mapAbsProjs_uniqueLoanShr (fun _ => rfl) hu

theorem State.expandSymSumRightProjs_preserves_loanShrClean (Ω : State) (σ σ₁ : SymId) (τ₁ : Ty)
    (hz : Ω.LoanShrClean) : (Ω.expandSymSumRightProjs σ σ₁ τ₁).LoanShrClean :=
  mapAbsProjs_loanShrClean (fun _ => rfl) hz

theorem State.expandSymSumRightProjs_preserves_findSharedLoanVal? (Ω : State) (σ σ₁ : SymId) (τ₁ : Ty)
    (ℓ : Loan) : (Ω.expandSymSumRightProjs σ σ₁ τ₁).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
  mapAbsProjs_findSharedLoanVal? Ω (RegionAbs.expandSymSumRight σ σ₁ τ₁) (fun _ => rfl) ℓ

theorem State.expandSymSumRightProjs_preserves_envBorrowsHaveLoan (Ω : State) (σ σ₁ : SymId) (τ₁ : Ty)
    (hno : Ω.EnvBorrowsHaveLoan) : (Ω.expandSymSumRightProjs σ σ₁ τ₁).EnvBorrowsHaveLoan :=
  mapAbsProjs_envBorrowsHaveLoan (fun _ => rfl) hno

theorem State.expandSymSumRightProjs_preserves_sharedLoansBorrowsHaveLoan (Ω : State) (σ σ₁ : SymId) (τ₁ : Ty)
    (hshr : Ω.SharedLoansBorrowsHaveLoan) : (Ω.expandSymSumRightProjs σ σ₁ τ₁).SharedLoansBorrowsHaveLoan :=
  mapAbsProjs_sharedLoansBorrowsHaveLoan (RegionAbs.expandSymSumRight σ σ₁ τ₁) (fun _ => rfl) hshr

private theorem expandSymRefProjs_absSumCnt_loanShr_le_add {As : List RegionAbs}
    (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : SymId) (ρ : RegionVar) (τ₀ : Ty) (ℓ' : Loan)
    (huniq : As.countP (fun A => A.absId == ownerId) ≤ 1) :
    absSumCnt (Val.countLoanShr ℓ') (As.map fun A =>
      let A' := A.expandSymRef σ σ₀ ρ τ₀
      if A.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (Val.mkSym σ₀ τ₀)] }
      else A') ≤ absSumCnt (Val.countLoanShr ℓ') As + (Val.loanShr ℓ (Val.mkSym σ₀ τ₀)).countLoanShr ℓ' := by
  induction As with
  | nil => simp [absSumCnt]
  | cons A rest ih =>
    simp only [List.countP_cons, List.map_cons, absSumCnt_cons] at huniq ⊢
    by_cases hEq : (A.absId == ownerId) = Bool.true
    · have hrest_zero : rest.countP (fun B => B.absId == ownerId) = 0 := by
        simp only [hEq, ↓reduceIte] at huniq; omega
      have hrest_eq : absSumCnt (Val.countLoanShr ℓ') (rest.map fun B =>
          let B' := B.expandSymRef σ σ₀ ρ τ₀
          if B.absId == ownerId then { B' with vals := B'.vals ++ [.loanShr ℓ (Val.mkSym σ₀ τ₀)] }
          else B') = absSumCnt (Val.countLoanShr ℓ') rest := by
        simp only [absSumCnt, List.map_map, Function.comp_def]
        congr 1
        refine List.map_congr_left fun B hB => ?_
        have hne : (B.absId == ownerId) = Bool.false := by
          rw [List.countP_eq_zero] at hrest_zero
          simpa [Bool.not_eq_true] using hrest_zero B hB
        simp [hne, RegionAbs.expandSymRef]
      rw [hrest_eq]
      simp [hEq, RegionAbs.expandSymRef, listSumCnt]
      omega
    · simp only [Bool.not_eq_true] at hEq
      have huniq' : rest.countP (fun A => A.absId == ownerId) ≤ 1 := by
        simp only [hEq, Bool.false_eq_true, ↓reduceIte] at huniq; omega
      have ih' := ih huniq'
      simp [hEq, RegionAbs.expandSymRef] at ih' ⊢
      omega

theorem State.expandSymRefProjs_preserves_uniqueLoanShr {Ω : State}
    (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : SymId) (ρ : RegionVar) (τ₀ : Ty)
    (hu : Ω.UniqueLoanShr) (huniq : Ω.UniqueAbsAt ownerId)
    (hz : IsZeroOf (Val.countLoanShr ℓ) Ω) :
    (Ω.expandSymRefProjs ownerId ℓ σ σ₀ ρ τ₀).UniqueLoanShr := fun ℓ' => by
  by_cases hEq : ℓ' = ℓ
  · subst hEq
    have hle := expandSymRefProjs_absSumCnt_loanShr_le_add ownerId ℓ' σ σ₀ ρ τ₀ ℓ' huniq
    have hcnt_v : (Val.loanShr ℓ' (Val.mkSym σ₀ τ₀)).countLoanShr ℓ' = 1 := by
      simp [Val.countLoanShr, Val.mkSym_countLoanShr]
    have habs_le : absSumCnt (Val.countLoanShr ℓ') (Ω.expandSymRefProjs ownerId ℓ' σ σ₀ ρ τ₀).abs ≤ 1 := by
      change absSumCnt (Val.countLoanShr ℓ') (Ω.abs.map fun A =>
        let A' := A.expandSymRef σ σ₀ ρ τ₀
        if A.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ' (Val.mkSym σ₀ τ₀)] }
        else A') ≤ 1
      have := hz.2
      omega
    refine ⟨fun id v hg => ?_, fun id₁ id₂ v₁ v₂ hne h₁ h₂ hp => ?_, habs_le, fun ⟨⟨id, v, hg, hp⟩, _⟩ => ?_⟩
    · simp only [State.expandSymRefProjs] at hg; rw [hz.1 id v hg]; omega
    · simp only [State.expandSymRefProjs] at h₁
      have hz₁ := hz.1 id₁ v₁ h₁; omega
    · simp only [State.expandSymRefProjs] at hg
      have hz₁ := hz.1 id v hg; omega
  · have hval : (Val.loanShr ℓ (Val.mkSym σ₀ τ₀)).countLoanShr ℓ' = 0 := by
      simp [Val.countLoanShr, Val.mkSym_countLoanShr, beq_false_of_ne hEq]
    exact State.expandSymRefProjs_atMostOneOf_of_zero ownerId ℓ σ σ₀ ρ τ₀ (hu ℓ') hval

theorem State.expandSymRefProjs_preserves_loanShrClean {Ω : State}
    (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : SymId) (ρ : RegionVar) (τ₀ : Ty)
    (hz : Ω.LoanShrClean) :
    (Ω.expandSymRefProjs ownerId ℓ σ σ₀ ρ τ₀).LoanShrClean := by
  refine State.expandSymRefProjs_isZeroOf_of_zero ownerId ℓ σ σ₀ ρ τ₀ hz ?_
  simp only [Val.badLoanShrClean]
  unfold Val.mkSym; split <;> rfl

theorem ReorgITreeM.preserves_loanShr {E : LeanDev.ITree.Effect} {R : Type}
    {m : SymMode} {Ω Ω' : State} {k e : ContITree E R}
    (hreorg : ReorgITreeM m Ω Ω' k e) (hall : Ω.AllUniqueAbs)
    (hu : Ω.UniqueLoanShr) (hz : Ω.LoanShrClean) :
    Ω'.AllUniqueAbs ∧ Ω'.UniqueLoanShr ∧ Ω'.LoanShrClean := by
  induction hreorg with
  | congr _ _ ih => exact ih hall hu hz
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
  | @expandSymPair Ω Ω₁ h σ σ₀ σ₁ τ₀ τ₁ _ _ hlook _ _ _ hupd huniq _ =>
    have hall₁ : Ω₁.AllUniqueAbs := by
      unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hall
    have hcnt_pair : ∀ ℓ', (Val.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)).countLoanShr ℓ' = 0 := by
      intro ℓ'; simp [Val.countLoanShr, Val.mkSym_countLoanShr]
    have hclean_pair : (Val.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)).badLoanShrClean = 0 := by
      simp only [Val.badLoanShrClean]; unfold Val.mkSym; split <;> split <;> rfl
    have hu₁ : Ω₁.UniqueLoanShr := fun ℓ' =>
      (hu ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hlook hupd huniq
        (by rw [hcnt_pair ℓ']; exact Nat.le_refl 0)
    have hz₁ : Ω₁.LoanShrClean :=
      isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq
        (Or.inr (by simp only [Val.badInShared]; unfold Val.mkSym; split <;> split <;> exact Nat.le_refl 0))
        (by rw [hclean_pair]; exact Nat.le_refl 0)
    exact ⟨State.expandSymPairProjs_preserves_allUniqueAbs Ω₁ σ σ₀ σ₁ τ₀ τ₁ hall₁,
      State.expandSymPairProjs_preserves_uniqueLoanShr Ω₁ σ σ₀ σ₁ τ₀ τ₁ hu₁,
      State.expandSymPairProjs_preserves_loanShrClean Ω₁ σ σ₀ σ₁ τ₀ τ₁ hz₁⟩
  | @expandSymRefMut Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ R_reg pre suf _ _ hlook _ _ _ hupd huniq howner huniqOwner _ _ _ _ =>
    have hall₁ : Ω₁.AllUniqueAbs := by
      unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hall
    have hu₁ : Ω₁.UniqueLoanShr := fun ℓ' =>
      (hu ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hlook hupd huniq (Nat.le_refl 0)
    have hz₁ : Ω₁.LoanShrClean :=
      isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq (Or.inr (Nat.le_refl 0)) (Nat.le_refl 0)
    have hself : A_owner.absId = ownerId :=
      eq_of_beq (List.find?_some (p := fun A : RegionAbs => A.absId == ownerId) howner)
    have hA' : Ω₁.findAbs? A_owner.absId = some A_owner := hself ▸ howner
    have huniq' : Ω₁.UniqueAbsAt A_owner.absId := hself ▸ huniqOwner
    refine ⟨?_, ?_, ?_⟩
    · unfold State.AllUniqueAbs
      rw [State.abs_map_absId_updateAbs]
      exact hall₁
    · rw [← hself]
      exact hu₁.of_updateAbs_le hA' huniq' (fun ℓ' => by simp [listSumCnt, Val.countLoanShr])
    · rw [← hself]
      exact hz₁.of_updateAbs_le hA' huniq' (by simp [listSumCnt, Val.badLoanShrClean])
  | @expandSymRefMutNested Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ R_reg pre suf _ _ hlook _ _ _ _ _ _ _ hupd huniq _ _ _ _ _ _ _ =>
    have hall₁ : Ω₁.AllUniqueAbs := by
      unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hall
    have hu₁ : Ω₁.UniqueLoanShr := fun ℓ' =>
      (hu ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hlook hupd huniq (Nat.le_refl 0)
    have hz₁ : Ω₁.LoanShrClean :=
      isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq (Or.inr (Nat.le_refl 0)) (Nat.le_refl 0)
    have habs_cnt : ∀ (f : Val → Nat) (hf : f (.loanMut ℓ τ₀) = 0),
        absSumCnt f (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀).abs = absSumCnt f Ω₁.abs := by
      intro f hf
      simp only [State.expandSymRefMutNestedProjs, absSumCnt, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left fun A _ => ?_
      split <;> simp [listSumCnt, hf]
    refine ⟨?_, fun ℓ' => ?_, ⟨hz₁.1, ?_⟩⟩
    · unfold State.AllUniqueAbs at hall₁ ⊢
      have hmap : ((Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀).abs.map RegionAbs.absId) =
          (Ω₁.abs.map RegionAbs.absId) := by
        simp only [State.expandSymRefMutNestedProjs, List.map_map, Function.comp_def]
        refine List.map_congr_left fun A _ => by split <;> rfl
      rw [hmap]; exact hall₁
    · have ha := habs_cnt (Val.countLoanShr ℓ') (by simp [Val.countLoanShr])
      rcases hu₁ ℓ' with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, by simpa [ha] using h3, fun ⟨a, b⟩ => h4 ⟨a, by simpa [ha] using b⟩⟩
    · have ha := habs_cnt Val.badLoanShrClean rfl
      simpa [ha] using hz₁.2
  | @expandSymRef Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ _ _ hlook _ _ hfreshLoan _ hupd huniq howner huniqOwner _ _ =>
    have hall₁ : Ω₁.AllUniqueAbs := by
      unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hall
    have hu₁ : Ω₁.UniqueLoanShr := fun ℓ' =>
      (hu ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hlook hupd huniq (Nat.le_refl 0)
    have hz₁ : Ω₁.LoanShrClean :=
      isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq (Or.inr (Nat.le_refl 0)) (Nat.le_refl 0)
    have hz_ℓ₁ : IsZeroOf (Val.countLoanShr ℓ) Ω₁ :=
      (isZeroOf_countLoanShr_of_freshLoan hfreshLoan).of_hole_update_zero
        (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq rfl
    exact ⟨State.expandSymRefProjs_preserves_allUniqueAbs Ω₁ ownerId ℓ σ σ₀ r τ₀ hall₁,
      State.expandSymRefProjs_preserves_uniqueLoanShr ownerId ℓ σ σ₀ r τ₀ hu₁ huniqOwner hz_ℓ₁,
      State.expandSymRefProjs_preserves_loanShrClean ownerId ℓ σ σ₀ r τ₀ hz₁⟩
  | endAbstraction _ _ _ _ _ hrel hrelProjs _ _ =>
    obtain ⟨hu_mid, hz_mid, _⟩ := hrel.preserves_loanShr (fun ℓ => (hu ℓ).of_removeAbs _) (hz.of_removeAbs _)
    exact ⟨hrelProjs.preserves_allUniqueAbs
        (by unfold State.AllUniqueAbs; rw [hrel.abs_eq]; exact hall.removeAbs _),
      hrelProjs.preserves_uniqueLoanShr hu_mid,
      hrelProjs.preserves_loanShrClean hz_mid⟩
  | @endAbstractionNested Ω_cur Ω_mid Ω_p A _ _ _ _ _ _ _ _ _ _ hrel hrelProjs _ _ =>
    obtain ⟨hu_mid, hz_mid, _⟩ := hrel.preserves_loanShr (fun ℓ => (hu ℓ).of_removeAbs _) (hz.of_removeAbs _)
    have hall_mid : Ω_mid.AllUniqueAbs := by
      unfold State.AllUniqueAbs
      have hrm : (Ω_cur.removeAbs A.absId).AllUniqueAbs := hall.removeAbs _
      unfold State.AllUniqueAbs at hrm
      rw [hrel.abs_map_absId]
      exact hrm
    have hall_p := hrelProjs.preserves_allUniqueAbs hall_mid
    have hu_p := hrelProjs.preserves_uniqueLoanShr hu_mid
    have hz_p := hrelProjs.preserves_loanShrClean hz_mid
    refine ⟨?_, fun ℓ => ?_, ⟨hz_p.1, ?_⟩⟩
    · unfold State.AllUniqueAbs at hall_p ⊢
      simpa [State.removeWaitsOnAll, List.map_map, Function.comp_def] using hall_p
    · have ha : absSumCnt (Val.countLoanShr ℓ) (Ω_p.removeWaitsOnAll A.absId).abs =
          absSumCnt (Val.countLoanShr ℓ) Ω_p.abs := by
        simp [State.removeWaitsOnAll, absSumCnt, List.map_map, Function.comp_def]
      rcases hu_p ℓ with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, by simpa [ha] using h3, fun ⟨a, b⟩ => h4 ⟨a, by simpa [ha] using b⟩⟩
    · have ha : absSumCnt Val.badLoanShrClean (Ω_p.removeWaitsOnAll A.absId).abs =
          absSumCnt Val.badLoanShrClean Ω_p.abs := by
        simp [State.removeWaitsOnAll, absSumCnt, List.map_map, Function.comp_def]
      simpa [ha] using hz_p.2
  | @splitPendingMutBorrow Ω_cur Ω₁ Ω₂ h_loan h_borrow pipeId A_pipe ℓ τ_in v_gb R_reg
      pre_p suf_p _ hloan hloanAbs hbor hnotInBor hnotInAbs _ hvalid hupd₁ hupd₂ hpipe _ huniqLoan huniqPipe
      _ _ _ =>
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
      · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
      · exact hd
    have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    have huniq_bor : h_borrow.UniqueAbsIn Ω_cur := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
    have huniq₁ : h_loan.UniqueAbsIn Ω₁ := huniqLoan.of_update hupd₁
    have hall₁ : Ω₁.AllUniqueAbs := by
      unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₁]; exact hall
    have hall₂ : Ω₂.AllUniqueAbs := by
      unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₂]; exact hall₁
    have hns_bor := insideSharedValue_of_insideBorrowedValue_false hnotInBor
    have hu₁ : Ω₁.UniqueLoanShr := fun ℓ' =>
      (hu ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hbor hupd₁ huniq_bor (Nat.zero_le _)
    have hz₁ : Ω₁.LoanShrClean :=
      isZeroOf_badLoanShrClean_of_update_le hz hbor hupd₁ huniq_bor (Or.inl hns_bor) (Nat.zero_le _)
    obtain ⟨hfst_nls, hfst_clean⟩ := splitPendingByTy_fst_no_loanShr_of_canSplitPendingMut R_reg τ_in hvalid
    have hu₂ : Ω₂.UniqueLoanShr := fun ℓ' =>
      (hu₁ ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hlook₁ hupd₂ huniq₁
        (by rw [Val.countLoanShr_eq_zero_of_containsLoanShr_false (hfst_nls ℓ')]; exact Nat.le_refl 0)
    have hz₂ : Ω₂.LoanShrClean :=
      isZeroOf_badLoanShrClean_of_update_le hz₁ hlook₁ hupd₂ huniq₁
        (Or.inl (insideSharedValue_false_of_lookup_badInShared_pos hz₁ hlook₁ huniq₁ (by simp [Val.badInShared])))
        (by rw [hfst_clean]; exact Nat.le_refl 0)
    have hpipe_cnt : ∀ ℓ',
        listSumCnt (Val.countLoanShr ℓ') (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1) ≤
          listSumCnt (Val.countLoanShr ℓ') A_pipe.vals := by
      intro ℓ'
      rw [listSumCnt_append]
      have h0 : listSumCnt (Val.countLoanShr ℓ') (splitPendingByTy R_reg v_gb τ_in).2.1 = 0 := by
        simp only [listSumCnt]
        rw [list_sum_eq_zero_iff]
        intro x hx
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        exact (splitPendingByTy_pipeVals_no_loanShr R_reg v_gb τ_in z hz).1 ℓ'
      omega
    have hpipe_clean :
        listSumCnt Val.badLoanShrClean (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1) ≤
          listSumCnt Val.badLoanShrClean A_pipe.vals := by
      rw [listSumCnt_append]
      have h0 : listSumCnt Val.badLoanShrClean (splitPendingByTy R_reg v_gb τ_in).2.1 = 0 := by
        simp only [listSumCnt]
        rw [list_sum_eq_zero_iff]
        intro x hx
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        exact (splitPendingByTy_pipeVals_no_loanShr R_reg v_gb τ_in z hz).2
      omega
    have hself : A_pipe.absId = pipeId :=
      eq_of_beq (List.find?_some (p := fun A : RegionAbs => A.absId == pipeId) hpipe)
    have hA' : Ω₂.findAbs? A_pipe.absId = some A_pipe := hself ▸ hpipe
    have huniq' : Ω₂.UniqueAbsAt A_pipe.absId := hself ▸ huniqPipe
    have hsum_nps : ∀ (Ω_x : State) (f : Val → Nat),
        absSumCnt f (Ω_x.updateAbsNoPureShr pipeId
          (A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb)).abs =
        absSumCnt f Ω_x.abs := by
      intro Ω_x f
      simp only [State.updateAbsNoPureShr, absSumCnt, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left fun A _ => by split <;> rfl
    have hu₃ : (Ω₂.updateAbs pipeId (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
        (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).UniqueLoanShr := by
      rw [← hself]; exact hu₂.of_updateAbs_le hA' huniq' hpipe_cnt
    have hz₃ : (Ω₂.updateAbs pipeId (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
        (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).LoanShrClean := by
      rw [← hself]; exact hz₂.of_updateAbs_le hA' huniq' hpipe_clean
    refine ⟨?_, fun ℓ' => ?_, ⟨hz₃.1, ?_⟩⟩
    · unfold State.AllUniqueAbs
      rw [State.abs_map_absId_updateAbsNoPureShr, State.abs_map_absId_updateAbs]
      exact hall₂
    · rcases hu₃ ℓ' with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, by simpa [hsum_nps, List.append_assoc] using h3,
        fun ⟨a, b⟩ => h4 ⟨a, by simpa [hsum_nps, List.append_assoc] using b⟩⟩
    · simpa [hsum_nps, List.append_assoc] using hz₃.2
  | @splitPendingMutBorrowMulti Ω_cur Ω₁ Ω₂ h_loan h_borrow ℓ τ_in v_gb targets _ _ _ _
      hloan hloanAbs hbor hnotInBor hnotInAbs _ hvalid hupd₁ hupd₂ _ huniqLoan _ _ _ _ =>
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
      · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
      · exact hd
    have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    have huniq_bor : h_borrow.UniqueAbsIn Ω_cur := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
    have huniq₁ : h_loan.UniqueAbsIn Ω₁ := huniqLoan.of_update hupd₁
    have hall₁ : Ω₁.AllUniqueAbs := by
      unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₁]; exact hall
    have hall₂ : Ω₂.AllUniqueAbs := by
      unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₂]; exact hall₁
    have hns_bor := insideSharedValue_of_insideBorrowedValue_false hnotInBor
    have hu₁ : Ω₁.UniqueLoanShr := fun ℓ' =>
      (hu ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hbor hupd₁ huniq_bor (Nat.zero_le _)
    have hz₁ : Ω₁.LoanShrClean :=
      isZeroOf_badLoanShrClean_of_update_le hz hbor hupd₁ huniq_bor (Or.inl hns_bor) (Nat.zero_le _)
    obtain ⟨hfst_nls, hfst_clean⟩ :=
      splitPendingByTyDag_fst_no_loanShr_of_canSplitPendingMut (targets.flatMap SplitPendingTarget.R_reg) τ_in hvalid
    have hu₂ : Ω₂.UniqueLoanShr := fun ℓ' =>
      (hu₁ ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hlook₁ hupd₂ huniq₁
        (by rw [Val.countLoanShr_eq_zero_of_containsLoanShr_false (hfst_nls ℓ')]; exact Nat.le_refl 0)
    have hz₂ : Ω₂.LoanShrClean :=
      isZeroOf_badLoanShrClean_of_update_le hz₁ hlook₁ hupd₂ huniq₁
        (Or.inl (insideSharedValue_false_of_lookup_badInShared_pos hz₁ hlook₁ huniq₁ (by simp [Val.badInShared])))
        (by rw [hfst_clean]; exact Nat.le_refl 0)
    have habs_cnt : ∀ (f : Val → Nat) (hf : ∀ R z, z ∈ (splitPendingByTyDag R v_gb τ_in).2.1 → f z = 0),
        absSumCnt f (updateAbsListMulti Ω₂ targets v_gb τ_in).abs = absSumCnt f Ω₂.abs := by
      intro f hf
      simp only [updateAbsListMulti, absSumCnt, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left fun A _ => ?_
      cases targets.find? (fun t => t.pipeId == A.absId) with
      | none => rfl
      | some t =>
        dsimp only
        rw [listSumCnt_append]
        have h0 : listSumCnt f (splitPendingByTyDag t.R_reg v_gb τ_in).2.1 = 0 := by
          simp only [listSumCnt]
          rw [list_sum_eq_zero_iff]
          intro x hx
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
          exact hf t.R_reg z hz
        simp only [h0, Nat.add_zero]
    refine ⟨?_, fun ℓ' => ?_, ⟨hz₂.1, ?_⟩⟩
    · unfold State.AllUniqueAbs at hall₂ ⊢
      have hmap : ((updateAbsListMulti Ω₂ targets v_gb τ_in).abs.map RegionAbs.absId) =
          (Ω₂.abs.map RegionAbs.absId) := by
        simp only [updateAbsListMulti, List.map_map, Function.comp_def]
        refine List.map_congr_left fun A _ => by cases targets.find? (fun t => t.pipeId == A.absId) <;> rfl
      rw [hmap]; exact hall₂
    · have ha := habs_cnt (Val.countLoanShr ℓ') (fun R z hz => (splitPendingByTyDag_pipeVals_no_loanShr R v_gb τ_in z hz).1 ℓ')
      rcases hu₂ ℓ' with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, by simpa [ha] using h3, fun ⟨a, b⟩ => h4 ⟨a, by simpa [ha] using b⟩⟩
    · have ha := habs_cnt Val.badLoanShrClean (fun R z hz => (splitPendingByTyDag_pipeVals_no_loanShr R v_gb τ_in z hz).2)
      simpa [ha] using hz₂.2
  | dropStaticMut hlook hnb hna _ _ _ _ _ _ hupd =>
    have hb := dropStaticBor_preserves_baseWF hlook hnb hna hupd
    exact ⟨hb.1 hall, hb.2.2.2.2.2.2.2.2.2 hu, hb.2.2.2.2.2.2.2.2.1 hz⟩
  | dropStaticLoanMut hA _ hvals _ _ huniq =>
    have hb := dropStaticLoanMut_preserves_baseWF hA hvals huniq
    exact ⟨hb.1 hall, hb.2.2.2.2.2.2.2.2.2 hu, hb.2.2.2.2.2.2.2.2.1 hz⟩
  | freezeStatic hlook hnb hna hpt hupd _ hA _ hvals _ _ huniq _ _ =>
    have hb := freezeStatic_preserves_baseWF hlook hnb hna hpt hupd hA hvals huniq
    exact ⟨hb.1 hall, hb.2.2.2.2.2.2.2.2.2 hu, hb.2.2.2.2.2.2.2.2.1 hz⟩
  | @clearStaticAbs Ω₀ A _ _ _ _ _ _ _ =>
    have hb := clearStaticAbs_preserves_baseWF (Ω := Ω₀) A.absId
    exact ⟨hb.1 hall, hb.2.2.2.2.2.2.2.2.2 hu, hb.2.2.2.2.2.2.2.2.1 hz⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨ha₁, hu₁, hz₁⟩ := ih₁ hall hu hz
    exact ih₂ ha₁ hu₁ hz₁
  | none => exact ⟨hall, hu, hz⟩


/-! ## 4. `EnvBorrowsHaveLoan` and `SharedLoansBorrowsHaveLoan` Across `EvalOp`, `EvalArgs`, `EvalRval`, `InstSig`, and Writes -/

private theorem sem_containsLoanShr_of_hole_update {Ω Ω' : State} {h : Hole} {u w : Val}
    {ℓ : Loan} (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hle : u.treeSum (fLoanShr ℓ) ≤ w.treeSum (fLoanShr ℓ))
    (hls : Ω.containsLoanShr ℓ) : Ω'.containsLoanShr ℓ :=
  (State.containsLoanShr_iff_anyValTree Ω' ℓ).mpr
    (State.AnyValTree.to_update_le hlook hupd huniq hle
      ((State.containsLoanShr_iff_anyValTree Ω ℓ).mp hls))

private theorem sem_containsLoanShr_of_lookup_borrowShrRes {Ω : State} {h : Hole} {v : Val}
    {ℓ : Loan} (hnotInAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    (hb : v.containsBorrowShrRes ℓ = Bool.true) (hno : Ω.EnvBorrowsHaveLoan) :
    Ω.containsLoanShr ℓ := by
  obtain ⟨Ω₁, hupd, _⟩ := State.update_lookup_self hlook v
  obtain ⟨id, v₀, _, hid, _, hle, _⟩ := (state_update_hole_balance
    (valHoleAdditive_countBorrowShrRes ℓ) hlook hupd
    (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)).1 hnotInAbs
  have hp := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hb
  exact hno id v₀ ℓ hid (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega))

private theorem sem_envBorrowsHaveLoan_of_hole_update {Ω Ω' : State} {h : Hole} {u w : Val}
    (hno : Ω.EnvBorrowsHaveLoan) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hsrc : ∀ ℓ, h.insideAbs = Bool.false → w.containsBorrowShrRes ℓ = Bool.true →
      Ω.containsLoanShr ℓ)
    (hkeep : ∀ ℓ, Ω'.containsBorrowShrRes ℓ →
      u.treeSum (fLoanShr ℓ) ≤ w.treeSum (fLoanShr ℓ)) :
    Ω'.EnvBorrowsHaveLoan := by
  obtain ⟨_, ht⟩ := state_update_hole_balance (valHoleAdditive_countBorrowShrRes 0) hlook hupd huniq
  intro id v' ℓ hid hb
  have hbsr' : Ω'.containsBorrowShrRes ℓ := .inl ⟨id, v', hid, hb⟩
  have hls_Ω : Ω.containsLoanShr ℓ := by
    cases hin : h.insideAbs with
    | true =>
      obtain ⟨henv, _, _⟩ := ht hin
      exact hno id v' ℓ (by simpa [State.get?, henv] using hid) hb
    | false =>
      obtain ⟨id₀, v₀, _, hid₀, hset, _, _⟩ :=
        (state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ) hlook hupd huniq).1 hin
      by_cases he : id = id₀
      · subst he; rw [hset, State.set_self] at hid; cases hid
        have hp' := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hb
        by_cases hv0 : 1 ≤ v₀.countBorrowShrRes ℓ
        · exact hno id v₀ ℓ hid₀ (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr hv0)
        · exact hsrc ℓ hin (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega))
      · rw [hset, State.set_ne _ _ he] at hid
        exact hno id v' ℓ hid hb
  exact sem_containsLoanShr_of_hole_update hlook hupd huniq (hkeep ℓ hbsr') hls_Ω

theorem ResolvePlace.loanShr_or_not_insideAbs_or_insideSharedValue {Ω : State}
    {k : Cap} {p : Place} {h : Hole} (hres : ResolvePlace Ω k p h) :
    (∃ ℓ₀ w, Ω.lookup h = some (.loanShr ℓ₀ w)) ∨
      h.insideAbs = Bool.false ∨
      h.insideSharedValue = Bool.true := by
  refine @ResolvePlace.rec Ω
    (fun _ _ h _ => (∃ ℓ₀ w, Ω.lookup h = some (.loanShr ℓ₀ w)) ∨
      h.insideAbs = Bool.false ∨ h.insideSharedValue = Bool.true)
    (fun _ _ h _ => (∃ ℓ₀ w, Ω.lookup h = some (.loanShr ℓ₀ w)) ∨
      h.insideAbs = Bool.false ∨ h.insideSharedValue = Bool.true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro _ _ _ _; exact .inr (.inl rfl)
  · intro _ _ h₀ _ _ _ hlook ih
    rcases ih with ⟨_, _, hl⟩ | hna | hns
    · rw [hlook] at hl; cases hl
    · exact .inr (.inl hna)
    · exact .inr (.inr (by simp [Hole.insideSharedValue, ValStep.isShared, hns]))
  · intro _ _ h₀ _ _ _ hlook _ ih
    rcases ih with ⟨_, _, hl⟩ | hna | hns
    · rw [hlook] at hl; cases hl
    · exact .inr (.inl hna)
    · exact .inr (.inr (by simp [Hole.insideSharedValue, ValStep.isShared, hns]))
  · intro _ _ h₀ _ _ _ hlook ih
    rcases ih with ⟨_, _, hl⟩ | hna | hns
    · rw [hlook] at hl; cases hl
    · exact .inr (.inl hna)
    · exact .inr (.inr (by simp [Hole.insideSharedValue, ValStep.isShared, hns]))
  · intro _ _ h₀ _ _ _ hlook ih
    rcases ih with ⟨_, _, hl⟩ | hna | hns
    · rw [hlook] at hl; cases hl
    · exact .inr (.inl hna)
    · exact .inr (.inr (by simp [Hole.insideSharedValue, ValStep.isShared, hns]))
  · intro _ _ h₀ _ _ _ _ hlook ih
    rcases ih with ⟨_, _, hl⟩ | hna | hns
    · rw [hlook] at hl; cases hl
    · exact .inr (.inl hna)
    · exact .inr (.inr (by simp [Hole.insideSharedValue, ValStep.isShared, hns]))
  · intro _ _ _ ℓ _ w _ _ hloan _; exact .inl ⟨ℓ, w, hloan⟩
  · intro _ _ _ _ ih; exact ih
  · intro _ _ _ _ _ _ _; exact .inr (.inr (by simp [Hole.insideSharedValue, ValStep.isShared]))

private theorem ResolvePlace.borrowShrRes_has_loanShr_of_all {Ω : State}
    {k : Cap} {p : Place} {h : Hole} {v : Val} {ℓ : Loan}
    (hres : ResolvePlace Ω k p h) (hlook : Ω.lookup h = some v)
    (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.AllSharedLoansBorrowsHaveLoan)
    (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    Ω.containsLoanShr ℓ := by
  rcases hres.loanShr_or_not_insideAbs_or_insideSharedValue with ⟨ℓ₀, w, hl⟩ | hna | hns
  · rw [hl] at hlook; cases hlook
    exact hshr ℓ (State.anyBorInLoanShr_of_lookup_loanShr hl hb)
  · exact sem_containsLoanShr_of_lookup_borrowShrRes hna hlook hb hno
  · exact hshr ℓ (State.anyBorInLoanShr_of_lookup_insideSharedValue hns hlook hb)

private theorem EvalOp.preserves_allBorrowsHaveLoan {m : SymMode} {Ω Ω' : State}
    {op : Operand} {v : Val} (heval : EvalOp m Ω op v Ω')
    (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.AllSharedLoansBorrowsHaveLoan) :
    Ω'.EnvBorrowsHaveLoan ∧ Ω'.AllSharedLoansBorrowsHaveLoan ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → Ω'.containsLoanShr ℓ) ∧
      (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω'.containsLoanShr ℓ) := by
  induction heval with
  | @move Ω₀ Ω'₀ p h v hres hlook hvalid hupd _ =>
    have hna := hres.insideAbs_false_of_ne_imm (by decide)
    have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω₀) hna
    have hzero : ∀ ℓ, v.treeSum (fLoanShr ℓ) = 0 :=
      Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hvalid
    have hkeep : ∀ ℓ, Ω₀.containsLoanShr ℓ → Ω'₀.containsLoanShr ℓ := fun ℓ hls =>
      sem_containsLoanShr_of_hole_update hlook hupd huniq (by simp [hzero ℓ]) hls
    refine ⟨sem_envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
        (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
        (fun ℓ _ => by simp [hzero ℓ]),
      State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
        (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
        (fun ℓ _ => by simp [hzero ℓ]),
      hkeep,
      fun ℓ hb => hkeep ℓ (sem_containsLoanShr_of_lookup_borrowShrRes hna hlook hb hno)⟩
  | copy hread hcopy =>
    refine ⟨hno, hshr, fun _ h => h, fun ℓ hb => ?_⟩
    cases hread with
    | mk hres hlook _ =>
      exact hres.borrowShrRes_has_loanShr_of_all hlook hno hshr (hcopy.containsBorrowShrRes_imp hb)
  | const _ =>
    exact ⟨hno, hshr, fun _ h => h, fun _ hb => by simp [Val.containsBorrowShrRes] at hb⟩
  | sumLeft _ ih | sumRight _ ih =>
    obtain ⟨hno', hshr', hkeep, hv⟩ := ih hno hshr
    exact ⟨hno', hshr', hkeep, fun ℓ hb => hv ℓ (by simpa [Val.containsBorrowShrRes] using hb)⟩
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨hno₁, hshr₁, hkeep₁, hv₀⟩ := ih₀ hno hshr
    obtain ⟨hno₂, hshr₂, hkeep₂, hv₁⟩ := ih₁ hno₁ hshr₁
    refine ⟨hno₂, hshr₂, fun ℓ h => hkeep₂ ℓ (hkeep₁ ℓ h), fun ℓ hb => ?_⟩
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hb
    exact hb.elim (fun h₀ => hkeep₂ ℓ (hv₀ ℓ h₀)) (hv₁ ℓ)

theorem EvalOp.preserves_borrowsHaveLoan {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (hu : Ω.UniqueLoanShr)
    (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.SharedLoansBorrowsHaveLoan) :
    Ω'.EnvBorrowsHaveLoan ∧ Ω'.SharedLoansBorrowsHaveLoan ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → Ω'.containsLoanShr ℓ) ∧
      (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω'.containsLoanShr ℓ) := by
  obtain ⟨hno', hshr', hkeep, hv⟩ := heval.preserves_allBorrowsHaveLoan hno (hshr.to_all hu)
  exact ⟨hno', hshr'.to_sharedLoansBorrowsHaveLoan, hkeep, hv⟩

theorem EvalArgs.preserves_loanShr {m : SymMode} {Ω Ω' : State}
    {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω ops vs Ω') (hall : Ω.AllUniqueAbs)
    (hu : Ω.UniqueLoanShr) (hz : Ω.LoanShrClean) :
    Ω'.AllUniqueAbs ∧ Ω'.UniqueLoanShr ∧ Ω'.LoanShrClean ∧
      (∀ ℓ, Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ) := by
  induction hargs with
  | nil => exact ⟨hall, hu, hz, fun _ => rfl⟩
  | cons hhd _ ih =>
    obtain ⟨hu₁, hz₁, hf₁⟩ := hhd.preserves_loanShr hall hu hz
    obtain ⟨hall₂, hu₂, hz₂, hf₂⟩ := ih (hhd.preserves_allUniqueAbs hall) hu₁ hz₁
    exact ⟨hall₂, hu₂, hz₂, fun ℓ => (hf₂ ℓ).trans (hf₁ ℓ)⟩

private theorem EvalArgs.preserves_allBorrowsHaveLoan {m : SymMode} {Ω Ω' : State}
    {ops : List Operand} {vs : List Val} (hargs : EvalArgs m Ω ops vs Ω')
    (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.AllSharedLoansBorrowsHaveLoan) :
    Ω'.EnvBorrowsHaveLoan ∧ Ω'.AllSharedLoansBorrowsHaveLoan ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → Ω'.containsLoanShr ℓ) ∧
      (∀ v ∈ vs, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω'.containsLoanShr ℓ) := by
  induction hargs with
  | nil => exact ⟨hno, hshr, fun _ h => h, fun _ hm => by cases hm⟩
  | cons hhd _ ih =>
    obtain ⟨hno₁, hshr₁, hkeep₁, hv_hd⟩ := hhd.preserves_allBorrowsHaveLoan hno hshr
    obtain ⟨hno₂, hshr₂, hkeep₂, hv_tl⟩ := ih hno₁ hshr₁
    refine ⟨hno₂, hshr₂, fun ℓ h => hkeep₂ ℓ (hkeep₁ ℓ h), fun v hv ℓ hb => ?_⟩
    rcases List.mem_cons.mp hv with rfl | htl
    · exact hkeep₂ ℓ (hv_hd ℓ hb)
    · exact hv_tl v htl ℓ hb

theorem EvalArgs.preserves_borrowsHaveLoan {m : SymMode} {Ω Ω' : State}
    {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω ops vs Ω') (hu : Ω.UniqueLoanShr)
    (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.SharedLoansBorrowsHaveLoan) :
    Ω'.EnvBorrowsHaveLoan ∧ Ω'.SharedLoansBorrowsHaveLoan ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → Ω'.containsLoanShr ℓ) ∧
      (∀ v ∈ vs, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω'.containsLoanShr ℓ) := by
  obtain ⟨hno', hshr', hkeep, hvs⟩ := hargs.preserves_allBorrowsHaveLoan hno (hshr.to_all hu)
  exact ⟨hno', hshr'.to_sharedLoansBorrowsHaveLoan, hkeep, hvs⟩

private theorem sharedLoanStep_preserves_allBorrowsHaveLoan {Ω Ω' : State}
    {k : Cap} {p : Place} {h : Hole} {v v' : Val} {ℓ : Loan}
    (hres : ResolvePlace Ω k p h) (hlook : Ω.lookup h = some v)
    (hloan : SharedLoanStep Ω v v' ℓ) (hupd : Ω.update h v' = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.AllSharedLoansBorrowsHaveLoan) :
    Ω'.EnvBorrowsHaveLoan ∧ Ω'.AllSharedLoansBorrowsHaveLoan ∧
      (∀ ℓ', Ω.containsLoanShr ℓ' → Ω'.containsLoanShr ℓ') ∧
      Ω'.containsLoanShr ℓ := by
  rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨_, _, rfl⟩
  · rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd
    injection hupd with heq; subst heq
    exact ⟨hno, hshr, fun _ h => h,
      (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]))⟩
  · have hv_bor : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → Ω.containsLoanShr ℓ' :=
      fun ℓ' hb => hres.borrowShrRes_has_loanShr_of_all hlook hno hshr hb
    have hkeep : ∀ ℓ', Ω.containsLoanShr ℓ' → Ω'.containsLoanShr ℓ' := fun ℓ' hls =>
      sem_containsLoanShr_of_hole_update hlook hupd huniq (by simp [Val.treeSum, fLoanShr]) hls
    refine ⟨sem_envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
        (fun ℓ' _ hb => hv_bor ℓ' (by simpa [Val.containsBorrowShrRes] using hb))
        (fun _ _ => by simp [Val.treeSum, fLoanShr]),
      State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
        (fun ℓ' hs => hv_bor ℓ' (hs.elim id fun h => by simpa [Val.containsBorrowShrRes] using h.2))
        (fun _ _ => by simp [Val.treeSum, fLoanShr]),
      hkeep,
      (State.containsLoanShr_iff_anyValTree Ω' ℓ).mpr
        (State.AnyValTree.of_lookup (State.lookup_of_update hupd)
          (by simp [Val.treeSum, fLoanShr]))⟩

theorem EvalRval.preserves_borrowsHaveLoan {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (hrv : EvalRval m Ω rv v Ω') (hu : Ω.UniqueLoanShr)
    (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.SharedLoansBorrowsHaveLoan) :
    Ω'.EnvBorrowsHaveLoan ∧ Ω'.SharedLoansBorrowsHaveLoan ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → Ω'.containsLoanShr ℓ) ∧
      (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω'.containsLoanShr ℓ) := by
  have hshr_all := hshr.to_all hu
  cases hrv with
  | op heval => exact heval.preserves_borrowsHaveLoan hu hno hshr
  | unOpNeg heval | unOpNot heval | unOpNegSym _ heval _ | unOpNotSym _ heval _ =>
    obtain ⟨hno', hshr', hkeep, _⟩ := heval.preserves_borrowsHaveLoan hu hno hshr
    exact ⟨hno', hshr', hkeep, fun _ hb => by simp [Val.containsBorrowShrRes] at hb⟩
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ =>
    obtain ⟨hno₁, hshr₁, hkeep₁, _⟩ := h₀.preserves_allBorrowsHaveLoan hno hshr_all
    obtain ⟨hno₂, hshr₂, hkeep₂, _⟩ := h₁.preserves_allBorrowsHaveLoan hno₁ hshr₁
    exact ⟨hno₂, hshr₂.to_sharedLoansBorrowsHaveLoan,
      fun ℓ h => hkeep₂ ℓ (hkeep₁ ℓ h),
      fun _ hb => by simp [Val.containsBorrowShrRes] at hb⟩
  | @mutBorrow _ _ h v₀ _ _ hres hlook hvalid _ hupd _ _ =>
    have hna := hres.insideAbs_false_of_ne_imm (by decide)
    have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω) hna
    have hzero : ∀ ℓ, v₀.treeSum (fLoanShr ℓ) = 0 :=
      Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hvalid
    have hkeep : ∀ ℓ, Ω.containsLoanShr ℓ → Ω'.containsLoanShr ℓ := fun ℓ hls =>
      sem_containsLoanShr_of_hole_update hlook hupd huniq (by simp [hzero ℓ, Val.treeSum, fLoanShr]) hls
    exact ⟨sem_envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
        (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
        (fun ℓ _ => by simp [hzero ℓ, Val.treeSum, fLoanShr]),
      (State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr_all hlook hupd huniq
        (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
        (fun ℓ _ => by simp [hzero ℓ, Val.treeSum, fLoanShr])).to_sharedLoansBorrowsHaveLoan,
      hkeep,
      fun ℓ hb => hkeep ℓ (sem_containsLoanShr_of_lookup_borrowShrRes hna hlook
        (by simpa [Val.containsBorrowShrRes] using hb) hno)⟩
  | sharedBorrow hres hlook _ hloan hupd huniq =>
    obtain ⟨hno', hshr', hkeep, hls⟩ :=
      sharedLoanStep_preserves_allBorrowsHaveLoan hres hlook hloan hupd huniq hno hshr_all
    refine ⟨hno', hshr'.to_sharedLoansBorrowsHaveLoan, hkeep, fun ℓ' hb => ?_⟩
    simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb; exact hls
  | reservedBorrow hres hlook _ hloan hupd =>
    have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω)
      (hres.insideAbs_false_of_ne_imm (by decide))
    obtain ⟨hno', hshr', hkeep, hls⟩ :=
      sharedLoanStep_preserves_allBorrowsHaveLoan hres hlook hloan hupd huniq hno hshr_all
    refine ⟨hno', hshr'.to_sharedLoansBorrowsHaveLoan, hkeep, fun ℓ' hb => ?_⟩
    simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb; exact hls

private theorem ProjInput.no_loanShr {Ω : State} {ρ : RegionVar}
    {v : Val} {τ : Ty} {vs : List Val} {ps : List AbsProj}
    (hp : ProjInput Ω ρ v τ vs ps) {z : Val} (hz : z ∈ vs) :
    (∀ ℓ_s, z.findSharedLoan? ℓ_s = none) ∧ (∀ ℓ, z.hasBorInLoanShr ℓ = Bool.false) := by
  induction hp with
  | ignore _ | symProj _ _ _ _ => cases hz
  | pair _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · exact ih₀ h₀
    · exact ih₁ h₁
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih hz
  | shared _ | «mut» _ =>
    rw [List.mem_singleton.mp hz]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | sharedOpaque _ _ _ _ _ =>
    split at hz
    · rw [List.mem_singleton.mp hz]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    · cases hz
  | sharedNested _ _ _ _ _ ih =>
    rcases List.mem_append.mp hz with h_head | h_in
    · split at h_head
      · rw [List.mem_singleton.mp h_head]; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · cases h_head
    · exact ih h_in

private theorem ProjInputs.no_loanShr {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {vs' : List Val} {ps : List AbsProj}
    (hps : ProjInputs Ω ρ vs τs vs' ps) {z : Val} (hz : z ∈ vs') :
    (∀ ℓ_s, z.findSharedLoan? ℓ_s = none) ∧ (∀ ℓ, z.hasBorInLoanShr ℓ = Bool.false) := by
  induction hps with
  | nil => cases hz
  | cons hhd _ ih =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · exact hhd.no_loanShr h₀
    · exact ih h₁

private theorem sem_projOutput_borrowShrRes_has_loanShr {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} (hproj : ProjOutput Ω τ v A) {ℓ : Loan}
    (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    ∃ ρ ∈ τ.allRegions, ∃ u ∈ (A ρ).1, u.containsLoanShr ℓ = Bool.true := by
  induction hproj with
  | symbolic _ _ | «mut» _ _ _ | symProj _ _ _ _ => simp [Val.containsBorrowShrRes] at hb
  | @shared ρ₀ τ₀ σ₀ _ _ _ _ =>
    simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb
    exact ⟨ρ₀, by simp [Ty.allRegions], .loanShr ℓ (Val.mkSym σ₀ τ₀), by simp, by simp [Val.containsLoanShr]⟩
  | @sharedUnfold ρ₀ τ₀ ℓ_out v_in _ _ _ _ _ _ _ =>
    simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb
    exact ⟨ρ₀, by simp [Ty.allRegions], .loanShr ℓ v_in, List.mem_append_left _ (by simp), by simp [Val.containsLoanShr]⟩
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hb
    rcases hb with h₀ | h₁
    · obtain ⟨ρ, hρ, u, hu, hls⟩ := ih₀ h₀
      exact ⟨ρ, List.mem_append_left _ hρ, u, List.mem_append_left _ hu, hls⟩
    · obtain ⟨ρ, hρ, u, hu, hls⟩ := ih₁ h₁
      exact ⟨ρ, List.mem_append_right _ hρ, u, List.mem_append_right _ hu, hls⟩

private theorem ProjInputNested.no_loanShr {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVs nestVs : List Val} {ps pipe : List AbsProj}
    (hp : ProjInputNested Ω ρ allowAny v τ dirVs nestVs ps pipe) {z : Val}
    (hz : z ∈ dirVs ++ nestVs) :
    (∀ ℓ_s, z.findSharedLoan? ℓ_s = none) ∧ (∀ ℓ, z.hasBorInLoanShr ℓ = Bool.false) := by
  induction hp with
  | base h =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · exact h.no_loanShr h₀
    · cases h₁
  | symProjInner _ _ _ _ => cases hz
  | pair _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hz with hdir | hnest
    · rcases List.mem_append.mp hdir with h₀ | h₁
      · exact ih₀ (List.mem_append_left _ h₀)
      · exact ih₁ (List.mem_append_left _ h₁)
    · rcases List.mem_append.mp hnest with h₀ | h₁
      · exact ih₀ (List.mem_append_right _ h₀)
      · exact ih₁ (List.mem_append_right _ h₁)
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih hz
  | mutNested _ _ _ _ ih =>
    split at hz
    · rcases List.mem_append.mp hz with h₀ | h₁
      · rw [List.mem_singleton.mp h₀]; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · cases h₁
    · exact ih (by simpa using hz)

private theorem ProjInputsNested.no_loanShr {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {dirVs nestVs : List Val} {ps pipe : List AbsProj}
    (hps : ProjInputsNested Ω ρ vs τs dirVs nestVs ps pipe) {z : Val}
    (hz : z ∈ dirVs ++ nestVs) :
    (∀ ℓ_s, z.findSharedLoan? ℓ_s = none) ∧ (∀ ℓ, z.hasBorInLoanShr ℓ = Bool.false) := by
  induction hps with
  | nil => cases hz
  | cons hhd _ ih =>
    rcases List.mem_append.mp hz with hdir | hnest
    · rcases List.mem_append.mp hdir with h₀ | h₁
      · exact hhd.no_loanShr (List.mem_append_left _ h₀)
      · exact ih (List.mem_append_left _ h₁)
    · rcases List.mem_append.mp hnest with h₀ | h₁
      · exact hhd.no_loanShr (List.mem_append_right _ h₀)
      · exact ih (List.mem_append_right _ h₁)

private theorem sem_projOutputNested_abs_findSharedLoan?_has_loanShr {Ω : State}
    {τ : Ty} {v : Val} {A_main : RegionVar → List Val × List AbsProj}
    {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputNested Ω τ v A_main A_pipe) {ρ : RegionVar} {z w_s : Val}
    {ℓ_s ℓ : Loan} (hz : z ∈ (A_main ρ).1) (hf : z.findSharedLoan? ℓ_s = some w_s)
    (hb : w_s.containsBorrowShrRes ℓ = Bool.true) :
    ∃ ρ' ∈ τ.allRegions, ∃ u ∈ (A_main ρ').1, u.containsLoanShr ℓ = Bool.true := by
  induction hproj generalizing ρ with
  | base h => exact h.abs_findSharedLoan?_has_loanShr hz hf hb
  | pair _ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · obtain ⟨ρ', hρ', u, hu, hls⟩ := ih₀ h₀
      exact ⟨ρ', List.mem_append_left _ hρ', u, List.mem_append_left _ hu, hls⟩
    · obtain ⟨ρ', hρ', u, hu, hls⟩ := ih₁ h₁
      exact ⟨ρ', List.mem_append_right _ hρ', u, List.mem_append_right _ hu, hls⟩
  | refMutNested _ _ _ _ _ _ =>
    dsimp only at hz; split at hz
    · rw [List.mem_singleton.mp hz] at hf; simp [Val.findSharedLoan?] at hf
    · cases hz

private theorem sem_projOutputNested_borrowShrRes_has_loanShr {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputNested Ω τ v A_main A_pipe) {ℓ : Loan}
    (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    ∃ ρ ∈ τ.allRegions, ∃ u ∈ (A_main ρ).1, u.containsLoanShr ℓ = Bool.true := by
  induction hproj with
  | base h => exact sem_projOutput_borrowShrRes_has_loanShr h hb
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hb
    rcases hb with h₀ | h₁
    · obtain ⟨ρ, hρ, u, hu, hls⟩ := ih₀ h₀
      exact ⟨ρ, List.mem_append_left _ hρ, u, List.mem_append_left _ hu, hls⟩
    · obtain ⟨ρ, hρ, u, hu, hls⟩ := ih₁ h₁
      exact ⟨ρ, List.mem_append_right _ hρ, u, List.mem_append_right _ hu, hls⟩
  | refMutNested _ _ _ _ _ _ => simp [Val.containsBorrowShrRes] at hb

private theorem ProjInputDag.no_loanShr {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVs nestVs : List Val} {ps pipe : List AbsProj}
    (hp : ProjInputDag Ω ρ allowAny v τ dirVs nestVs ps pipe) {z : Val}
    (hz : z ∈ dirVs ++ nestVs) :
    (∀ ℓ_s, z.findSharedLoan? ℓ_s = none) ∧ (∀ ℓ, z.hasBorInLoanShr ℓ = Bool.false) := by
  induction hp with
  | ignore _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ => cases hz
  | pair _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hz with hdir | hnest
    · rcases List.mem_append.mp hdir with h₀ | h₁
      · exact ih₀ (List.mem_append_left _ h₀)
      · exact ih₁ (List.mem_append_left _ h₁)
    · rcases List.mem_append.mp hnest with h₀ | h₁
      · exact ih₀ (List.mem_append_right _ h₀)
      · exact ih₁ (List.mem_append_right _ h₁)
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih hz
  | shared _ =>
    rw [List.mem_singleton.mp hz]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | «mut» _ =>
    rcases List.mem_append.mp hz with h | h
    · split at h
      · cases h
      · rw [List.mem_singleton.mp h]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    · split at h
      · rw [List.mem_singleton.mp h]; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · cases h
  | sharedOpaque _ _ _ _ _ =>
    simp only [List.append_nil] at hz
    split at hz
    · rw [List.mem_singleton.mp hz]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    · cases hz
  | sharedNested _ _ _ _ _ ih =>
    rcases List.mem_append.mp hz with hdir | hnest
    · rcases List.mem_append.mp hdir with h_head | h_in
      · split at h_head
        · rw [List.mem_singleton.mp h_head]; exact ⟨fun _ => rfl, fun _ => rfl⟩
        · cases h_head
      · exact ih (List.mem_append_left _ h_in)
    · exact ih (List.mem_append_right _ hnest)
  | mutNested _ _ _ _ ih =>
    rcases List.mem_append.mp hz with hdir | hnest
    · split at hdir
      · rw [List.mem_singleton.mp hdir]; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · cases hdir
    · split at hnest
      · split at hnest
        · rw [List.mem_singleton.mp hnest]; exact ⟨fun _ => rfl, fun _ => rfl⟩
        · cases hnest
      · exact ih hnest

private theorem ProjInputsDag.no_loanShr {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {dirVs nestVs : List Val} {ps pipe : List AbsProj}
    (hps : ProjInputsDag Ω ρ vs τs dirVs nestVs ps pipe) {z : Val}
    (hz : z ∈ dirVs ++ nestVs) :
    (∀ ℓ_s, z.findSharedLoan? ℓ_s = none) ∧ (∀ ℓ, z.hasBorInLoanShr ℓ = Bool.false) := by
  induction hps with
  | nil => cases hz
  | cons hhd _ ih =>
    rcases List.mem_append.mp hz with hdir | hnest
    · rcases List.mem_append.mp hdir with h₀ | h₁
      · exact hhd.no_loanShr (List.mem_append_left _ h₀)
      · exact ih (List.mem_append_left _ h₁)
    · rcases List.mem_append.mp hnest with h₀ | h₁
      · exact hhd.no_loanShr (List.mem_append_right _ h₀)
      · exact ih (List.mem_append_right _ h₁)

private theorem sem_projOutputDag_borrowShrRes_has_loanShr {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputDag Ω τ v A_main A_pipe) {ℓ : Loan}
    (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    ∃ ρ ∈ τ.allRegions, ∃ u ∈ (A_main ρ).1, u.containsLoanShr ℓ = Bool.true := by
  induction hproj with
  | symbolic _ _ | «mut» _ _ _ | refMutNested _ _ _ _ _ _ | symProj _ _ _ _ _ =>
    simp [Val.containsBorrowShrRes] at hb
  | @shared ρ₀ τ₀ σ₀ _ _ _ _ _ _ =>
    simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb
    exact ⟨ρ₀, by simp [Ty.allRegions], .loanShr ℓ (Val.mkSym σ₀ τ₀), by simp, by simp [Val.containsLoanShr]⟩
  | @sharedUnfold ρ₀ τ₀ ℓ_out v_in _ _ _ _ _ _ _ =>
    simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb
    exact ⟨ρ₀, by simp [Ty.allRegions], .loanShr ℓ v_in, List.mem_append_left _ (by simp), by simp [Val.containsLoanShr]⟩
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hb
    rcases hb with h₀ | h₁
    · obtain ⟨ρ, hρ, u, hu, hls⟩ := ih₀ h₀
      exact ⟨ρ, List.mem_append_left _ hρ, u, List.mem_append_left _ hu, hls⟩
    · obtain ⟨ρ, hρ, u, hu, hls⟩ := ih₁ h₁
      exact ⟨ρ, List.mem_append_right _ hρ, u, List.mem_append_right _ hu, hls⟩

private theorem sem_projOutputDag_val_findSharedLoan?_eq_none {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputDag Ω τ v A_main A_pipe) (ℓ_s : Loan) :
    v.findSharedLoan? ℓ_s = none := by
  induction hproj with
  | symbolic _ _ | shared _ _ _ _ _ | «mut» _ _ _ | refMutNested _ _ _ _ _ _ | symProj _ _ _ _ _ => rfl
  | sharedUnfold _ _ _ _ _ => rfl
  | pair _ _ _ ih₀ ih₁ =>
    simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, ih₀, ih₁]

private theorem sem_projOutputDag_abs_findSharedLoan?_has_loanShr {Ω : State}
    {τ : Ty} {v : Val} {A_main : RegionVar → List Val × List AbsProj}
    {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputDag Ω τ v A_main A_pipe) {ρ : RegionVar} {z w_s : Val}
    {ℓ_s ℓ : Loan} (hz : z ∈ (A_main ρ).1) (hf : z.findSharedLoan? ℓ_s = some w_s)
    (hb : w_s.containsBorrowShrRes ℓ = Bool.true) :
    ∃ ρ' ∈ τ.allRegions, ∃ u ∈ (A_main ρ').1, u.containsLoanShr ℓ = Bool.true := by
  induction hproj generalizing ρ with
  | symbolic _ _ => cases hz
  | symProj _ _ _ _ _ => dsimp only at hz; split at hz <;> cases hz
  | «mut» _ _ _ | refMutNested _ _ _ _ _ _ =>
    dsimp only at hz; split at hz
    · rw [List.mem_singleton.mp hz] at hf; simp [Val.findSharedLoan?] at hf
    · cases hz
  | @shared ρ₀ τ₀ σ₀ ℓ₀ _ _ _ _ _ =>
    dsimp only at hz; split at hz
    · rw [List.mem_singleton.mp hz] at hf
      simp only [Val.findSharedLoan?] at hf
      split at hf
      · injection hf with hw; subst hw
        rw [Val.mkSym_containsBorrowShrRes] at hb; cases hb
      · unfold Val.mkSym at hf; split at hf <;> simp [Val.findSharedLoan?] at hf
    · cases hz
  | @sharedUnfold ρ₀ τ₀ ℓ₀ v_in A_in P_in _ _ _ hinner _ ih =>
    dsimp only at hz
    rcases List.mem_append.mp hz with h₀ | h₁
    · split at h₀
      · rw [List.mem_singleton.mp h₀] at hf
        simp only [Val.findSharedLoan?] at hf
        split at hf
        · injection hf with hw; subst hw
          obtain ⟨ρ', hρ', u, hu, hls⟩ := sem_projOutputDag_borrowShrRes_has_loanShr hinner hb
          exact ⟨ρ', List.mem_cons_of_mem _ hρ', u, List.mem_append_right _ hu, hls⟩
        · rw [sem_projOutputDag_val_findSharedLoan?_eq_none hinner ℓ_s] at hf; cases hf
      · cases h₀
    · obtain ⟨ρ', hρ', u, hu, hls⟩ := ih h₁
      exact ⟨ρ', List.mem_cons_of_mem _ hρ', u, List.mem_append_right _ hu, hls⟩
  | pair _ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · obtain ⟨ρ', hρ', u, hu, hls⟩ := ih₀ h₀
      exact ⟨ρ', List.mem_append_left _ hρ', u, List.mem_append_left _ hu, hls⟩
    · obtain ⟨ρ', hρ', u, hu, hls⟩ := ih₁ h₁
      exact ⟨ρ', List.mem_append_right _ hρ', u, List.mem_append_right _ hu, hls⟩

private theorem list_findSome?_append_or {α β : Type} {f : α → Option β}
    {xs ys : List α} {b : β} (h : (xs ++ ys).findSome? f = some b) :
    xs.findSome? f = some b ∨ (xs.findSome? f = none ∧ ys.findSome? f = some b) := by
  induction xs with
  | nil => exact .inr ⟨rfl, h⟩
  | cons x xs ih =>
    simp only [List.cons_append, List.findSome?] at h ⊢
    cases hx : f x with
    | some _ => rw [hx] at h; exact .inl h
    | none => rw [hx] at h; exact ih h

theorem InstSig.pushAbsList_borrowsHaveLoan {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out)
    (hret_regs : ∀ ρ ∈ retTy.nonStaticRegions, ρ ∈ regions)
    (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.SharedLoansBorrowsHaveLoan) :
    (Ω.pushAbsList As).EnvBorrowsHaveLoan ∧
      (Ω.pushAbsList As).SharedLoansBorrowsHaveLoan ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → (Ω.pushAbsList As).containsLoanShr ℓ) := by
  have hkeep : ∀ ℓ, Ω.containsLoanShr ℓ → (Ω.pushAbsList As).containsLoanShr ℓ := by
    rintro ℓ (⟨id, z, hid, hz⟩ | ⟨B, hB, hz⟩)
    · exact .inl ⟨id, z, hid, hz⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hz⟩
  refine ⟨fun id v ℓ hid hb => hkeep ℓ (hno id v ℓ hid hb), ?_, hkeep⟩
  cases hinst with
  | @mk A_in A_out absIds _ hlen _ _ _ hin hout _ _ _ _ _ _ nps _ _ _ _ _ _ =>
    intro ℓ_s w_s ℓ hf hb
    dsimp only [State.findSharedLoanVal?, State.pushAbsList, HOrElse.hOrElse, OrElse.orElse] at hf
    cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
        (fun (_, v) => v.findSharedLoan? ℓ_s) with
    | some w' =>
      rw [henv] at hf; cases hf
      exact hkeep ℓ (hshr ℓ_s w_s ℓ
        (by simp [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse, henv]) hb)
    | none =>
      rw [henv] at hf
      rcases list_findSome?_append_or hf with hold | ⟨_, hnew⟩
      · exact hkeep ℓ (hshr ℓ_s w_s ℓ
          (by simp [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse, henv, hold]) hb)
      · obtain ⟨w₁, A, w₂, hEqA, ha, _⟩ := List.findSome?_eq_some_iff.mp hnew
        obtain ⟨_, z, _, hEqz, hfz, _⟩ := List.findSome?_eq_some_iff.mp ha
        have hAm : A ∈ w₁ ++ A :: w₂ := by simp
        rw [← hEqA] at hAm
        have hzm : z ∈ A.vals := by rw [hEqz]; simp
        have hout_mem : ∃ ρ₀, z ∈ (A_out ρ₀).1 := by
          rcases List.mem_append.mp hAm with hfin | hstat
          · obtain ⟨⟨_, ρ⟩, hp_mem, rfl⟩ := List.mem_map.mp hfin
            have hρ : ρ ∈ regions := (List.of_mem_zip hp_mem).2
            rcases List.mem_append.mp hzm with hin_m | hout_m
            · rw [((hin ρ hρ).no_loanShr hin_m).1 ℓ_s] at hfz; cases hfz
            · exact ⟨ρ, hout_m⟩
          · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat
            exact ⟨staticRegion, hzm⟩
        obtain ⟨_, hout_m⟩ := hout_mem
        obtain ⟨ρ', hρ', u, hu, hls⟩ := hout.abs_findSharedLoan?_has_loanShr hout_m hfz hb
        by_cases hst : ρ' = staticRegion
        · subst hst
          exact .inr ⟨_, List.mem_append_right _ (List.mem_append_right _
            (mem_mkStaticOutAbs_of_mem_vals hu)), List.any_eq_true.mpr ⟨u, hu, hls⟩⟩
        · have hreg := hret_regs ρ' ((Ty.mem_nonStaticRegions_iff ρ' retTy).mpr ⟨hρ', hst⟩)
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hreg
          let aid' := absIds[i]'(hlen ▸ hi)
          let A_abs : RegionAbs :=
            { absId := aid', regions := [regions[i]], vals := (A_in regions[i]).1 ++ (A_out regions[i]).1,
              projs := (A_in regions[i]).2 ++ (A_out regions[i]).2, noPureShr := nps }
          refine .inr ⟨A_abs, ?_, List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩
          exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
            ⟨(aid', regions[i]), List.mem_iff_getElem.mpr ⟨i, by simp [hlen, hi], by simp [aid']⟩, rfl⟩))
  | @mkNested A_in A_out A_in_dir A_in_nest P_in P_out absIds pipeIds
      _ _ _ _ _ _ _ _ _ hin hA_in_vals hout _ _ _ _ _ _ pipeChildTys outerEdgeTys nps _ _ _ _ _ _ =>
    intro ℓ_s w_s ℓ hf hb
    dsimp only [State.findSharedLoanVal?, State.pushAbsList, HOrElse.hOrElse, OrElse.orElse] at hf
    cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
        (fun (_, v) => v.findSharedLoan? ℓ_s) with
    | some w' =>
      rw [henv] at hf; cases hf
      exact hkeep ℓ (hshr ℓ_s w_s ℓ
        (by simp [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse, henv]) hb)
    | none =>
      rw [henv] at hf
      rcases list_findSome?_append_or hf with hold | ⟨_, hnew⟩
      · exact hkeep ℓ (hshr ℓ_s w_s ℓ
          (by simp [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse, henv, hold]) hb)
      · obtain ⟨w₁, A, w₂, hEqA, ha, _⟩ := List.findSome?_eq_some_iff.mp hnew
        obtain ⟨_, z, _, hEqz, hfz, _⟩ := List.findSome?_eq_some_iff.mp ha
        have hAm : A ∈ w₁ ++ A :: w₂ := by simp
        rw [← hEqA] at hAm
        have hzm : z ∈ A.vals := by rw [hEqz]; simp
        have hout_mem : ∃ ρ₀, z ∈ (A_out ρ₀).1 := by
          rcases List.mem_append.mp hAm with hfin | hstat
          · dsimp only [buildNestedAbsList] at hfin
            obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hfin
            split at hmem
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl
              · cases hzm
              · rcases List.mem_append.mp hzm with hin_m | hout_m
                · rw [hA_in_vals ρ hρ] at hin_m
                  rw [((hin ρ hρ).no_loanShr hin_m).1 ℓ_s] at hfz; cases hfz
                · exact ⟨ρ, hout_m⟩
            · simp only [List.mem_singleton] at hmem; subst hmem
              rcases List.mem_append.mp hzm with hin_m | hout_m
              · rw [hA_in_vals ρ hρ] at hin_m
                rw [((hin ρ hρ).no_loanShr hin_m).1 ℓ_s] at hfz; cases hfz
              · exact ⟨ρ, hout_m⟩
          · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat
            exact ⟨staticRegion, hzm⟩
        obtain ⟨_, hout_m⟩ := hout_mem
        obtain ⟨ρ', hρ', u, hu, hls⟩ :=
          sem_projOutputNested_abs_findSharedLoan?_has_loanShr hout hout_m hfz hb
        by_cases hst : ρ' = staticRegion
        · subst hst
          exact .inr ⟨_, List.mem_append_right _ (List.mem_append_right _
            (mem_mkStaticOutAbs_of_mem_vals hu)), List.any_eq_true.mpr ⟨u, hu, hls⟩⟩
        · have hreg := hret_regs ρ' ((Ty.mem_nonStaticRegions_iff ρ' retTy).mpr ⟨hρ', hst⟩)
          by_cases hni : (nestedInnerRegionsOf regions paramTys retTy).contains ρ'
          · exact .inr ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ', hreg, by
              dsimp only; simp only [hni, ↓reduceIte]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩)),
              List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩
          · exact .inr ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ', hreg, by
              dsimp only; simp only [hni, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_self⟩)),
              List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩

theorem InstSig.preserves_borrowsHaveLoan {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out)
    (hret_regs : ∀ ρ ∈ retTy.nonStaticRegions, ρ ∈ regions)
    (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.SharedLoansBorrowsHaveLoan) :
    (Ω.pushAbsList As).EnvBorrowsHaveLoan ∧
      (Ω.pushAbsList As).SharedLoansBorrowsHaveLoan ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → (Ω.pushAbsList As).containsLoanShr ℓ) ∧
      (∀ ℓ, v_out.containsBorrowShrRes ℓ = Bool.true → (Ω.pushAbsList As).containsLoanShr ℓ) := by
  obtain ⟨hno', hshr', hkeep⟩ := hinst.pushAbsList_borrowsHaveLoan hret_regs hno hshr
  refine ⟨hno', hshr', hkeep, fun ℓ hb => ?_⟩
  cases hinst with
  | @mk A_in A_out absIds _ hlen _ _ _ _ hout _ _ _ _ _ _ nps _ _ _ _ _ _ =>
    obtain ⟨ρ, hρ, u, hu, hls⟩ := sem_projOutput_borrowShrRes_has_loanShr hout hb
    by_cases hst : ρ = staticRegion
    · subst hst
      exact .inr ⟨_, List.mem_append_right _ (List.mem_append_right _
        (mem_mkStaticOutAbs_of_mem_vals hu)), List.any_eq_true.mpr ⟨u, hu, hls⟩⟩
    · have hreg := hret_regs ρ ((Ty.mem_nonStaticRegions_iff ρ retTy).mpr ⟨hρ, hst⟩)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hreg
      let aid := absIds[i]'(hlen ▸ hi)
      let A_abs : RegionAbs :=
        { absId := aid, regions := [regions[i]], vals := (A_in regions[i]).1 ++ (A_out regions[i]).1,
          projs := (A_in regions[i]).2 ++ (A_out regions[i]).2, noPureShr := nps }
      refine .inr ⟨A_abs, ?_, List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
        ⟨(aid, regions[i]), List.mem_iff_getElem.mpr ⟨i, by simp [hlen, hi], by simp [aid]⟩, rfl⟩))
  | mkNested _ _ _ _ _ _ _ _ _ _ hout _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨ρ, hρ, u, hu, hls⟩ := sem_projOutputNested_borrowShrRes_has_loanShr hout hb
    by_cases hst : ρ = staticRegion
    · subst hst
      exact .inr ⟨_, List.mem_append_right _ (List.mem_append_right _
        (mem_mkStaticOutAbs_of_mem_vals hu)), List.any_eq_true.mpr ⟨u, hu, hls⟩⟩
    · have hreg := hret_regs ρ ((Ty.mem_nonStaticRegions_iff ρ retTy).mpr ⟨hρ, hst⟩)
      by_cases hni : (nestedInnerRegionsOf regions paramTys retTy).contains ρ
      · exact .inr ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ, hreg, by
          dsimp only; simp only [hni, ↓reduceIte]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩)),
          List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩
      · exact .inr ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ, hreg, by
          dsimp only; simp only [hni, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_self⟩)),
          List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩

theorem InstSigDag.pushAbsList_borrowsHaveLoan {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω regions paramTys argVals retTy outlives As v_out)
    (hret_regs : ∀ ρ ∈ retTy.nonStaticRegions, ρ ∈ regions)
    (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.SharedLoansBorrowsHaveLoan) :
    (Ω.pushAbsList As).EnvBorrowsHaveLoan ∧
      (Ω.pushAbsList As).SharedLoansBorrowsHaveLoan ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → (Ω.pushAbsList As).containsLoanShr ℓ) := by
  have hkeep : ∀ ℓ, Ω.containsLoanShr ℓ → (Ω.pushAbsList As).containsLoanShr ℓ := by
    rintro ℓ (⟨id, z, hid, hz⟩ | ⟨B, hB, hz⟩)
    · exact .inl ⟨id, z, hid, hz⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hz⟩
  refine ⟨fun id v ℓ hid hb => hkeep ℓ (hno id v ℓ hid hb), ?_, hkeep⟩
  cases hinst with
  | @mk A_in A_out A_in_dir A_in_nest P_in P_out absIds pipeIds _
      _ _ _ _ _ _ _ _ hin hA_in_vals hout _ _ _ _ _ _ pipeChildTys outerEdgeTys outlEdgeTys nps _ _ _ _ _ _ =>
    intro ℓ_s w_s ℓ hf hb
    dsimp only [State.findSharedLoanVal?, State.pushAbsList, HOrElse.hOrElse, OrElse.orElse] at hf
    cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
        (fun (_, v) => v.findSharedLoan? ℓ_s) with
    | some w' =>
      rw [henv] at hf; cases hf
      exact hkeep ℓ (hshr ℓ_s w_s ℓ
        (by simp [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse, henv]) hb)
    | none =>
      rw [henv] at hf
      rcases list_findSome?_append_or hf with hold | ⟨_, hnew⟩
      · exact hkeep ℓ (hshr ℓ_s w_s ℓ
          (by simp [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse, henv, hold]) hb)
      · obtain ⟨w₁, A, w₂, hEqA, ha, _⟩ := List.findSome?_eq_some_iff.mp hnew
        obtain ⟨_, z, _, hEqz, hfz, _⟩ := List.findSome?_eq_some_iff.mp ha
        have hAm : A ∈ w₁ ++ A :: w₂ := by simp
        rw [← hEqA] at hAm
        have hzm : z ∈ A.vals := by rw [hEqz]; simp
        have hout_mem : ∃ ρ₀, z ∈ (A_out ρ₀).1 := by
          rcases List.mem_append.mp hAm with hfin | hstat
          · dsimp only [buildDagAbsList] at hfin
            obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hfin
            split at hmem
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl
              · cases hzm
              · rcases List.mem_append.mp hzm with hin_m | hout_m
                · rw [hA_in_vals ρ hρ] at hin_m
                  rw [((hin ρ hρ).no_loanShr hin_m).1 ℓ_s] at hfz; cases hfz
                · exact ⟨ρ, hout_m⟩
            · simp only [List.mem_singleton] at hmem; subst hmem
              rcases List.mem_append.mp hzm with hin_m | hout_m
              · rw [hA_in_vals ρ hρ] at hin_m
                rw [((hin ρ hρ).no_loanShr hin_m).1 ℓ_s] at hfz; cases hfz
              · exact ⟨ρ, hout_m⟩
          · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat
            exact ⟨staticRegion, hzm⟩
        obtain ⟨_, hout_m⟩ := hout_mem
        obtain ⟨ρ', hρ', u, hu, hls⟩ :=
          sem_projOutputDag_abs_findSharedLoan?_has_loanShr hout hout_m hfz hb
        by_cases hst : ρ' = staticRegion
        · subst hst
          exact .inr ⟨_, List.mem_append_right _ (List.mem_append_right _
            (mem_mkStaticOutAbs_of_mem_vals hu)), List.any_eq_true.mpr ⟨u, hu, hls⟩⟩
        · have hreg := hret_regs ρ' ((Ty.mem_nonStaticRegions_iff ρ' retTy).mpr ⟨hρ', hst⟩)
          by_cases hni : (nestedInnerRegionsDagOf regions paramTys retTy).contains ρ'
          · exact .inr ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ', hreg, by
              dsimp only; simp only [hni, ↓reduceIte]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩)),
              List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩
          · exact .inr ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ', hreg, by
              dsimp only; simp only [hni, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_self⟩)),
              List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩

theorem InstSigDag.preserves_borrowsHaveLoan {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω regions paramTys argVals retTy outlives As v_out)
    (hret_regs : ∀ ρ ∈ retTy.nonStaticRegions, ρ ∈ regions)
    (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.SharedLoansBorrowsHaveLoan) :
    (Ω.pushAbsList As).EnvBorrowsHaveLoan ∧
      (Ω.pushAbsList As).SharedLoansBorrowsHaveLoan ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → (Ω.pushAbsList As).containsLoanShr ℓ) ∧
      (∀ ℓ, v_out.containsBorrowShrRes ℓ = Bool.true → (Ω.pushAbsList As).containsLoanShr ℓ) := by
  obtain ⟨hno', hshr', hkeep⟩ := hinst.pushAbsList_borrowsHaveLoan hret_regs hno hshr
  refine ⟨hno', hshr', hkeep, fun ℓ hb => ?_⟩
  cases hinst with
  | mk _ _ _ _ _ _ _ _ _ _ hout _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨ρ, hρ, u, hu, hls⟩ := sem_projOutputDag_borrowShrRes_has_loanShr hout hb
    by_cases hst : ρ = staticRegion
    · subst hst
      exact .inr ⟨_, List.mem_append_right _ (List.mem_append_right _
        (mem_mkStaticOutAbs_of_mem_vals hu)), List.any_eq_true.mpr ⟨u, hu, hls⟩⟩
    · have hreg := hret_regs ρ ((Ty.mem_nonStaticRegions_iff ρ retTy).mpr ⟨hρ, hst⟩)
      by_cases hni : (nestedInnerRegionsDagOf regions paramTys retTy).contains ρ
      · exact .inr ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ, hreg, by
          dsimp only; simp only [hni, ↓reduceIte]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩)),
          List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩
      · exact .inr ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ, hreg, by
          dsimp only; simp only [hni, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_self⟩)),
          List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩

theorem InstSigPanic.pushAbsList_borrowsHaveLoan {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs}
    (hinst : InstSigPanic Ω regions paramTys argVals retTy As)
    (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.SharedLoansBorrowsHaveLoan) :
    (Ω.pushAbsList As).EnvBorrowsHaveLoan ∧
      (Ω.pushAbsList As).SharedLoansBorrowsHaveLoan ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → (Ω.pushAbsList As).containsLoanShr ℓ) := by
  have hkeep : ∀ ℓ, Ω.containsLoanShr ℓ → (Ω.pushAbsList As).containsLoanShr ℓ := by
    rintro ℓ (⟨id, z, hid, hz⟩ | ⟨B, hB, hz⟩)
    · exact .inl ⟨id, z, hid, hz⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hz⟩
  refine ⟨fun id v ℓ hid hb => hkeep ℓ (hno id v ℓ hid hb), ?_, hkeep⟩
  cases hinst with
  | mk _ _ _ _ hin _ _ _ _ _ _ _ _ =>
    intro ℓ_s w_s ℓ hf hb
    dsimp only [State.findSharedLoanVal?, State.pushAbsList, HOrElse.hOrElse, OrElse.orElse] at hf
    cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
        (fun (_, v) => v.findSharedLoan? ℓ_s) with
    | some w' =>
      rw [henv] at hf; cases hf
      exact hkeep ℓ (hshr ℓ_s w_s ℓ
        (by simp [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse, henv]) hb)
    | none =>
      rw [henv] at hf
      rcases list_findSome?_append_or hf with hold | ⟨_, hnew⟩
      · exact hkeep ℓ (hshr ℓ_s w_s ℓ
          (by simp [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse, henv, hold]) hb)
      · obtain ⟨w₁, A, w₂, hEqA, ha, _⟩ := List.findSome?_eq_some_iff.mp hnew
        obtain ⟨_, z, _, hEqz, hfz, _⟩ := List.findSome?_eq_some_iff.mp ha
        have hAm : A ∈ w₁ ++ A :: w₂ := by simp
        rw [← hEqA] at hAm
        have hzm : z ∈ A.vals := by rw [hEqz]; simp
        obtain ⟨⟨_, ρ⟩, hp_mem, rfl⟩ := List.mem_map.mp hAm
        rw [((hin ρ (List.of_mem_zip hp_mem).2).no_loanShr hzm).1 ℓ_s] at hfz; cases hfz
  | mkNested _ _ _ _ _ _ _ _ hin hA_in_vals _ _ _ _ _ _ _ _ _ =>
    intro ℓ_s w_s ℓ hf hb
    dsimp only [State.findSharedLoanVal?, State.pushAbsList, HOrElse.hOrElse, OrElse.orElse] at hf
    cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
        (fun (_, v) => v.findSharedLoan? ℓ_s) with
    | some w' =>
      rw [henv] at hf; cases hf
      exact hkeep ℓ (hshr ℓ_s w_s ℓ
        (by simp [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse, henv]) hb)
    | none =>
      rw [henv] at hf
      rcases list_findSome?_append_or hf with hold | ⟨_, hnew⟩
      · exact hkeep ℓ (hshr ℓ_s w_s ℓ
          (by simp [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse, henv, hold]) hb)
      · obtain ⟨w₁, A, w₂, hEqA, ha, _⟩ := List.findSome?_eq_some_iff.mp hnew
        obtain ⟨_, z, _, hEqz, hfz, _⟩ := List.findSome?_eq_some_iff.mp ha
        have hAm : A ∈ w₁ ++ A :: w₂ := by simp
        rw [← hEqA] at hAm
        have hzm : z ∈ A.vals := by rw [hEqz]; simp
        dsimp only [buildNestedAbsList] at hAm
        obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hAm
        split at hmem
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · cases hzm
          · rw [hA_in_vals ρ hρ] at hzm
            rw [((hin ρ hρ).no_loanShr hzm).1 ℓ_s] at hfz; cases hfz
        · simp only [List.mem_singleton] at hmem; subst hmem
          rw [hA_in_vals ρ hρ] at hzm
          rw [((hin ρ hρ).no_loanShr hzm).1 ℓ_s] at hfz; cases hfz

theorem InstSigPanic.preserves_borrowsHaveLoan {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs}
    (hinst : InstSigPanic Ω regions paramTys argVals retTy As)
    (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.SharedLoansBorrowsHaveLoan) :
    (Ω.pushAbsList As).EnvBorrowsHaveLoan ∧
      (Ω.pushAbsList As).SharedLoansBorrowsHaveLoan ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → (Ω.pushAbsList As).containsLoanShr ℓ) :=
  hinst.pushAbsList_borrowsHaveLoan hno hshr

theorem InstSigDagPanic.pushAbsList_borrowsHaveLoan {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)} {As : List RegionAbs}
    (hinst : InstSigDagPanic Ω regions paramTys argVals retTy outlives As)
    (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.SharedLoansBorrowsHaveLoan) :
    (Ω.pushAbsList As).EnvBorrowsHaveLoan ∧
      (Ω.pushAbsList As).SharedLoansBorrowsHaveLoan ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → (Ω.pushAbsList As).containsLoanShr ℓ) := by
  have hkeep : ∀ ℓ, Ω.containsLoanShr ℓ → (Ω.pushAbsList As).containsLoanShr ℓ := by
    rintro ℓ (⟨id, z, hid, hz⟩ | ⟨B, hB, hz⟩)
    · exact .inl ⟨id, z, hid, hz⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hz⟩
  refine ⟨fun id v ℓ hid hb => hkeep ℓ (hno id v ℓ hid hb), ?_, hkeep⟩
  cases hinst with
  | mk _ _ _ _ _ _ _ _ hin hA_in_vals _ _ _ _ _ _ _ _ _ _ =>
    intro ℓ_s w_s ℓ hf hb
    dsimp only [State.findSharedLoanVal?, State.pushAbsList, HOrElse.hOrElse, OrElse.orElse] at hf
    cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
        (fun (_, v) => v.findSharedLoan? ℓ_s) with
    | some w' =>
      rw [henv] at hf; cases hf
      exact hkeep ℓ (hshr ℓ_s w_s ℓ
        (by simp [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse, henv]) hb)
    | none =>
      rw [henv] at hf
      rcases list_findSome?_append_or hf with hold | ⟨_, hnew⟩
      · exact hkeep ℓ (hshr ℓ_s w_s ℓ
          (by simp [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse, henv, hold]) hb)
      · obtain ⟨w₁, A, w₂, hEqA, ha, _⟩ := List.findSome?_eq_some_iff.mp hnew
        obtain ⟨_, z, _, hEqz, hfz, _⟩ := List.findSome?_eq_some_iff.mp ha
        have hAm : A ∈ w₁ ++ A :: w₂ := by simp
        rw [← hEqA] at hAm
        have hzm : z ∈ A.vals := by rw [hEqz]; simp
        dsimp only [buildDagAbsList] at hAm
        obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hAm
        split at hmem
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · cases hzm
          · rw [hA_in_vals ρ hρ] at hzm
            rw [((hin ρ hρ).no_loanShr hzm).1 ℓ_s] at hfz; cases hfz
        · simp only [List.mem_singleton] at hmem; subst hmem
          rw [hA_in_vals ρ hρ] at hzm
          rw [((hin ρ hρ).no_loanShr hzm).1 ℓ_s] at hfz; cases hfz

theorem InstSigDagPanic.preserves_borrowsHaveLoan {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)} {As : List RegionAbs}
    (hinst : InstSigDagPanic Ω regions paramTys argVals retTy outlives As)
    (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.SharedLoansBorrowsHaveLoan) :
    (Ω.pushAbsList As).EnvBorrowsHaveLoan ∧
      (Ω.pushAbsList As).SharedLoansBorrowsHaveLoan ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → (Ω.pushAbsList As).containsLoanShr ℓ) :=
  hinst.pushAbsList_borrowsHaveLoan hno hshr

theorem assign_write_borrowsHaveLoan_of_all {Ω' Ω'' : State} {h : Hole} {v v_p : Val}
    {u : Unnamed}
    (hno : Ω'.EnvBorrowsHaveLoan) (hshr : Ω'.AllSharedLoansBorrowsHaveLoan)
    (hlook : Ω'.lookup h = some v_p) (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none) (hnotInAbs : h.insideAbs = Bool.false)
    (hv_bor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω'.containsLoanShr ℓ) :
    (Ω''.set (.unnamed u) v_p).EnvBorrowsHaveLoan ∧
      (Ω''.set (.unnamed u) v_p).AllSharedLoansBorrowsHaveLoan ∧
      (∀ ℓ, Ω'.containsLoanShr ℓ → (Ω''.set (.unnamed u) v_p).containsLoanShr ℓ) := by
  have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω') hnotInAbs
  have hnone₀ : Ω' (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
  have hkeep : ∀ ℓ, Ω'.containsLoanShr ℓ → (Ω''.set (.unnamed u) v_p).containsLoanShr ℓ := by
    intro ℓ hls
    obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ :=
      (state_update_hole_balance (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq).1 hnotInAbs
    rcases hls with ⟨id', u', hg', hc'⟩ | ⟨A, hA, hc'⟩
    · have hp' := Val.containsLoanShr_iff_countLoanShr_pos.mp hc'
      by_cases he₀ : id' = id₀
      · subst he₀; rw [hid₀] at hg'; cases hg'
        by_cases hn : 1 ≤ v_new.countLoanShr ℓ
        · have hne_u : id' ≠ .unnamed u := fun hc => by subst hc; rw [hnone₀] at hid₀; cases hid₀
          exact .inl ⟨id', v_new, by rw [State.set_ne _ _ hne_u, hset, State.set_self],
            Val.containsLoanShr_iff_countLoanShr_pos.mpr hn⟩
        · exact .inl ⟨.unnamed u, v_p, State.set_self ..,
            Val.containsLoanShr_iff_countLoanShr_pos.mpr (by omega)⟩
      · have hne_u : id' ≠ .unnamed u := fun hc => by subst hc; rw [hnone₀] at hg'; cases hg'
        exact .inl ⟨id', u', by rw [State.set_ne _ _ hne_u, hset, State.set_ne _ _ he₀, hg'], hc'⟩
    · exact .inr ⟨A, by simpa [State.update_abs_eq_of_not_insideAbs hnotInAbs hupd] using hA, hc'⟩
  refine ⟨?_, ?_, hkeep⟩
  · intro id w ℓ hid hb
    apply hkeep ℓ
    by_cases he_u : id = .unnamed u
    · subst he_u; rw [State.set_self] at hid; cases hid
      exact sem_containsLoanShr_of_lookup_borrowShrRes hnotInAbs hlook hb hno
    · rw [State.set_ne _ _ he_u] at hid
      obtain ⟨id₀, v₀, _, hid₀, hset, _, hbal⟩ :=
        (state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ) hlook hupd huniq).1 hnotInAbs
      by_cases he₀ : id = id₀
      · subst he₀; rw [hset, State.set_self] at hid; cases hid
        have hp := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hb
        by_cases hv0 : 1 ≤ v₀.countBorrowShrRes ℓ
        · exact hno id v₀ ℓ hid₀ (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr hv0)
        · exact hv_bor ℓ (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega))
      · rw [hset, State.set_ne _ _ he₀] at hid
        exact hno id w ℓ hid hb
  · intro ℓ hany
    apply hkeep ℓ
    rcases hany with ⟨id, w, hid, hwb⟩ | hB
    · by_cases he_u : id = .unnamed u
      · subst he_u; rw [State.set_self] at hid; cases hid
        exact hshr ℓ (State.anyBorInLoanShr_of_lookup_hasBorInLoanShr hlook hwb)
      · rw [State.set_ne _ _ he_u] at hid
        rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd (.inl ⟨id, w, hid, hwb⟩) with
            h₀ | hw | ⟨_, hw⟩
        · exact hshr ℓ h₀
        · exact hv_bor ℓ (Val.containsBorrowShrRes_of_hasBorInLoanShr hw)
        · exact hv_bor ℓ hw
    · rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd (.inr hB) with
          h₀ | hw | ⟨_, hw⟩
      · exact hshr ℓ h₀
      · exact hv_bor ℓ (Val.containsBorrowShrRes_of_hasBorInLoanShr hw)
      · exact hv_bor ℓ hw

theorem assign_write_borrowsHaveLoan {Ω' Ω'' : State} {h : Hole} {v v_p : Val} {u : Unnamed}
    (hu : Ω'.UniqueLoanShr) (hno : Ω'.EnvBorrowsHaveLoan)
    (hshr : Ω'.SharedLoansBorrowsHaveLoan)
    (hlook : Ω'.lookup h = some v_p) (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none) (hnotInAbs : h.insideAbs = Bool.false)
    (hv_bor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω'.containsLoanShr ℓ) :
    (Ω''.set (.unnamed u) v_p).EnvBorrowsHaveLoan ∧
      (Ω''.set (.unnamed u) v_p).SharedLoansBorrowsHaveLoan := by
  obtain ⟨hno_out, hshr_out, _⟩ := assign_write_borrowsHaveLoan_of_all hno (hshr.to_all hu)
    hlook hupd hfresh hnotInAbs hv_bor
  exact ⟨hno_out, hshr_out.to_sharedLoansBorrowsHaveLoan⟩

end LeanDev.LLBCSharp
