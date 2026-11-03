/-
  Section 5 and Appendix E of "Sound Borrow-Checking for Rust via Symbolic Semantics"
  (arXiv:2404.02680):
  - Value Join (`JoinVal`, Figures 45 & 47) and Lemma E.1 (`JoinVal.preserves_rel`, `join_values_le`)
  - Environment/State Join (`JoinState`, Figure 46) and Lemma E.2 (`JoinState.preserves_rel`, `join_states_le`)
  - Marked Region Abstraction Merge (`MergeMarkedAbs`), State Collapse (`Collapse`, `CollapseStar`, Figure 48),
    Lemma E.3 (`MergeMarkedAbs.projMarked`, `collapse_merge_abs_le`), and Lemma E.4 (`Collapse.preserves_rel`, `collapse_le`)
  - Theorem 5.1 (`join_collapse_le`)
-/
import LeanDev.LLBCSharp.Join.MarkedState

namespace LeanDev.LLBCSharp

/-! ## 4. Value Join (`JoinVal`, Figures 45 & 47) and Lemma E.1 (`join_values_le`, page 83) -/

/-- Value join judgment `Ω_l, Ω_r, h ⊢ v₀ ⊔ v₁ ⇝ (v₂, As)` (Figures 45 and 47 of arXiv:2404.02680).
    Joins value `v₀` (at hole `h` in left state `Ω_l`) and value `v₁` (at hole `h` in right state `Ω_r`)
    into a joined value `v₂` and a list of marked region abstractions `As : List MarkedRegionAbs`. -/
inductive JoinVal : State → State → Hole → Val → Val → Val → List MarkedRegionAbs → Prop where
  /-- `Join-Same` (Figure 45):
      `⊥, loan^{s,m}, borrow^{s,r,m} ∉ v` implies `Ω₀, Ω₁, Ω[.] ⊢ v ⊔ v ⇝ (v, ∅)`. -/
  | same (Ω_l Ω_r : State) (h : Hole) (v : Val)
      (hplain : v.isPlainVal = Bool.true) :
      JoinVal Ω_l Ω_r h v v v []

  /-- `Join-Symbolic` (Figure 45):
      `⊥, loan^{s,m}, borrow^{s,r,m} ∉ v₀, v₁` and `σ` fresh implies
      `Ω₀, Ω₁, Ω[.] ⊢ v₀ ⊔ v₁ ⇝ (σ : τ, ∅)`. -/
  | symbolic {Ω_l Ω_r : State} (h : Hole) {v₀ v₁ : Val} (σ : SymId) (τ : Ty)
      (hplain₀ : v₀.isPlainVal = Bool.true)
      (hplain₁ : v₁.isPlainVal = Bool.true)
      (hfresh_l : Ω_l.FreshSym σ)
      (hfresh_r : Ω_r.FreshSym σ)
      (hsize₀ : v₀.sizeof = τ.sizeof := by rfl)
      (hsize₁ : v₁.sizeof = τ.sizeof := by rfl)
      (hty₀ : v₀.ty = τ := by first | rfl | assumption)
      (hty₁ : v₁.ty = τ := by first | rfl | assumption) :
      JoinVal Ω_l Ω_r h v₀ v₁ (.sym σ τ) []

  /-- `Join-Bottom-Other` (Figure 45):
      `no outer loan ∈ v`, `⊢ v ≺_{to-abs} As`, and `h` not inside a borrowed value implies
      `Ω₀, Ω₁, Ω[.] ⊢ ⊥ ⊔ v ⇝ (⊥, As^r)`. -/
  | botLeft {Ω_l Ω_r : State} {h : Hole} (τ : Ty) {v : Val} {As : List RegionAbs}
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnoOuter : v.hasOuterLoan = Bool.false)
      (htoAbs : ToAbs v As)
      (hfresh_l : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
      (hfresh_r : ∀ A ∈ As, Ω_r.FreshAbsId A.absId)
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      JoinVal Ω_l Ω_r h (.bot τ) v (.bot τ) (As.map MarkedRegionAbs.markRight)

  /-- `Join-Other-Bottom` (Figure 45):
      `no outer loan ∈ v`, `⊢ v ≺_{to-abs} As`, and `h` not inside a borrowed value implies
      `Ω₀, Ω₁, Ω[.] ⊢ v ⊔ ⊥ ⇝ (⊥, As^l)`. -/
  | botRight {Ω_l Ω_r : State} {h : Hole} {v : Val} (τ : Ty) {As : List RegionAbs}
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnoOuter : v.hasOuterLoan = Bool.false)
      (htoAbs : ToAbs v As)
      (hfresh_l : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
      (hfresh_r : ∀ A ∈ As, Ω_r.FreshAbsId A.absId)
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      JoinVal Ω_l Ω_r h v (.bot τ) (.bot τ) (As.map MarkedRegionAbs.markLeft)

  /-- `Join-MutBorrows` (Figure 45):
      `borrow^r, loan^{s,m}, ⊥ ∉ v₀, v₁`, `v₀ ⊔ v₁ ⇝ (v₂, As)` at `h.step .borrowMut`, and `ℓ₂, A'` fresh
      implies `(borrow^m ℓ₀ v₀) ⊔ (borrow^m ℓ₁ v₁) ⇝ (borrow^m ℓ₂ v₂, As ++ [A' { (borrow^m ℓ₀ _)^l, (borrow^m ℓ₁ _)^r, loan^m ℓ₂ }])`. -/
  | mutBorrows {Ω_l Ω_r Ω'_l₀ Ω'_r₀ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} (ℓ₂ : Loan)
      {v₀ v₁ v₂ : Val} (τ : Ty) (absId : AbsId) (regions : List RegionVar)
      {As : List MarkedRegionAbs}
      (hcan₀ : v₀.canTakeMutBor = Bool.true)
      (hcan₁ : v₁.canTakeMutBor = Bool.true)
      (hinner : JoinVal Ω_l Ω_r (h.step .borrowMut) v₀ v₁ v₂ As)
      (hupd_l₀ : Ω_l.update (h.step .borrowMut) v₂ = some Ω'_l₀)
      (hupd_r₀ : Ω_r.update (h.step .borrowMut) v₂ = some Ω'_r₀)
      (hfreshLoan_l : (Ω'_l₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .left))).FreshLoan ℓ₂)
      (hfreshLoan_r : (Ω'_r₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .right))).FreshLoan ℓ₂)
      (hfreshAbs_l : (Ω'_l₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .left))).FreshAbsId absId)
      (hfreshAbs_r : (Ω'_r₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .right))).FreshAbsId absId)
      (hsize : v₂.sizeof = τ.sizeof := by rfl) :
      JoinVal Ω_l Ω_r h (.borrowMut ℓ₀ v₀) (.borrowMut ℓ₁ v₁) (.borrowMut ℓ₂ v₂)
        (As ++
          [{ absId := absId
             regions := regions
             vals :=
               [MarkedVal.left (.borrowMut ℓ₀ (.ignored τ)),
                MarkedVal.right (.borrowMut ℓ₁ (.ignored τ)),
                MarkedVal.unmarked (.loanMut ℓ₂ τ)] }])

  /-- `Join-SharedBorrows` (Figure 45):
      `loan^s ℓ₀ v₀ ∈ Ω_l`, `loan^s ℓ₁ v₁ ∈ Ω_r`, `⊥, loan^m, borrow^{s,r,m} ∉ v₀, v₁`, and
      `ℓ₂, σ₀, σ₁, A₀, A₁` fresh implies
      `(borrow^s ℓ₀) ⊔ (borrow^s ℓ₁) ⇝ (borrow^s ℓ₂, A₀^l { borrow^s ℓ₀, loan^s ℓ₂ σ₀ } ∪ A₁^r { borrow^s ℓ₁, loan^s ℓ₂ σ₁ })`. -/
  | sharedBorrows {Ω_l Ω_r : State} {h h_loan₀ h_loan₁ : Hole} {ℓ₀ ℓ₁ : Loan} (ℓ₂ : Loan)
      {v₀ v₁ : Val} (σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty)
      (absId₀ absId₁ : AbsId) (regions₀ regions₁ : List RegionVar)
      (hloan₀ : Ω_l.lookup h_loan₀ = some (.loanShr ℓ₀ v₀))
      (hloan₁ : Ω_r.lookup h_loan₁ = some (.loanShr ℓ₁ v₁))
      (hplain₀ : v₀.isPlainVal = Bool.true)
      (hplain₁ : v₁.isPlainVal = Bool.true)
      (hfreshLoan_l : Ω_l.FreshLoan ℓ₂)
      (hfreshLoan_r : Ω_r.FreshLoan ℓ₂)
      (hfreshSym₀ : Ω_l.FreshSym σ₀)
      (hfreshSym₁ : Ω_r.FreshSym σ₁)
      (hfreshAbs₀_l : Ω_l.FreshAbsId absId₀)
      (hfreshAbs₀_r : Ω_r.FreshAbsId absId₀)
      (hfreshAbs₁_l : Ω_l.FreshAbsId absId₁)
      (hfreshAbs₁_r : Ω_r.FreshAbsId absId₁)
      (hneAbs : absId₀ ≠ absId₁)
      (hsize₀ : v₀.sizeof = τ₀.sizeof := by rfl)
      (hsize₁ : v₁.sizeof = τ₁.sizeof := by rfl)
      (hty₀ : v₀.ty = τ₀ := by first | rfl | assumption)
      (hty₁ : v₁.ty = τ₁ := by first | rfl | assumption)
      (huniq_loan₀ : h_loan₀.UniqueAbsIn Ω_l := by first | trivial | decide)
      (huniq_loan₁ : h_loan₁.UniqueAbsIn Ω_r := by first | trivial | decide) :
      JoinVal Ω_l Ω_r h (.borrowShr ℓ₀) (.borrowShr ℓ₁) (.borrowShr ℓ₂)
        [{ absId := absId₀
           regions := regions₀
           vals := [MarkedVal.left (.borrowShr ℓ₀), MarkedVal.left (.loanShr ℓ₂ (.sym σ₀ τ₀))] },
         { absId := absId₁
           regions := regions₁
           vals := [MarkedVal.right (.borrowShr ℓ₁), MarkedVal.right (.loanShr ℓ₂ (.sym σ₁ τ₁))] }]

  /-- `Join-MutLoans` (Figure 45):
      `ℓ₂, A` fresh implies `(loan^m ℓ₀) ⊔ (loan^m ℓ₁) ⇝ (loan^m ℓ₂, A { borrow^m ℓ₂ _, (loan^m ℓ₀)^l, (loan^m ℓ₁)^r })`. -/
  | mutLoans {Ω_l Ω_r : State} (h : Hole) (ℓ₀ ℓ₁ ℓ₂ : Loan) (τ : Ty)
      (absId : AbsId) (regions : List RegionVar)
      (hfreshLoan_l : Ω_l.FreshLoan ℓ₂)
      (hfreshLoan_r : Ω_r.FreshLoan ℓ₂)
      (hfreshAbs_l : Ω_l.FreshAbsId absId)
      (hfreshAbs_r : Ω_r.FreshAbsId absId)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide) :
      JoinVal Ω_l Ω_r h (.loanMut ℓ₀ τ) (.loanMut ℓ₁ τ) (.loanMut ℓ₂ τ)
        [{ absId := absId
           regions := regions
           vals :=
             [MarkedVal.unmarked (.borrowMut ℓ₂ (.ignored τ)),
              MarkedVal.left (.loanMut ℓ₀ τ),
              MarkedVal.right (.loanMut ℓ₁ τ)] }]

  /-- `Join-SharedLoans` (Figure 45):
      `⊥, loan^m, borrow^{s,r,m} ∉ v₀, v₁` and `ℓ₂, σ, A` fresh implies
      `(loan^s ℓ₀ v₀) ⊔ (loan^s ℓ₁ v₁) ⇝ (loan^s ℓ₂ σ, A { borrow^s ℓ₂, (loan^s ℓ₀ v₀)^l, (loan^s ℓ₁ v₁)^r })`. -/
  | sharedLoans {Ω_l Ω_r : State} (h : Hole) (ℓ₀ ℓ₁ ℓ₂ : Loan) {v₀ v₁ : Val}
      (σ : SymId) (τ : Ty) (absId : AbsId) (regions : List RegionVar)
      (hplain₀ : v₀.isPlainVal = Bool.true)
      (hplain₁ : v₁.isPlainVal = Bool.true)
      (hfreshLoan_l : Ω_l.FreshLoan ℓ₂)
      (hfreshLoan_r : Ω_r.FreshLoan ℓ₂)
      (hfreshSym_l : Ω_l.FreshSym σ)
      (hfreshSym_r : Ω_r.FreshSym σ)
      (hfreshAbs_l : Ω_l.FreshAbsId absId)
      (hfreshAbs_r : Ω_r.FreshAbsId absId)
      (hnoLoanShr_l : ∀ Ω'_l, Ω_l.update h (.loanShr ℓ₂ v₀) = some Ω'_l → ¬ Ω'_l.containsLoanShr ℓ₀)
      (hnoLoanShr_r : ∀ Ω'_r, Ω_r.update h (.loanShr ℓ₂ v₁) = some Ω'_r → ¬ Ω'_r.containsLoanShr ℓ₁)
      (hsize₀ : v₀.sizeof = τ.sizeof := by rfl)
      (hsize₁ : v₁.sizeof = τ.sizeof := by rfl)
      (hty₀ : v₀.ty = τ := by first | rfl | assumption)
      (hty₁ : v₁.ty = τ := by first | rfl | assumption) :
      JoinVal Ω_l Ω_r h (.loanShr ℓ₀ v₀) (.loanShr ℓ₁ v₁) (.loanShr ℓ₂ (.sym σ τ))
        [{ absId := absId
           regions := regions
           vals :=
             [MarkedVal.unmarked (.borrowShr ℓ₂),
              MarkedVal.left (.loanShr ℓ₀ v₀),
              MarkedVal.right (.loanShr ℓ₁ v₁)] }]

  /-- `Join-MutLoan-Other` (Figure 45):
      `no borrows, ⊥ ∈ v`, `⊢ v ≺_{to-abs} As`, and `ℓ₁, A₀, A₁` fresh implies
      `(loan^m ℓ₀) ⊔ v ⇝ (loan^m ℓ₁, A₀^l { borrow^m ℓ₁ _, loan^m ℓ₀ } ∪ A₁^r { borrow^m ℓ₁ _, (∪ As) })`. -/
  | mutLoanLeft {Ω_l Ω_r : State} (h : Hole) (ℓ₀ ℓ₁ : Loan) (τ : Ty) {v : Val}
      {As : List RegionAbs} (absId₀ absId₁ : AbsId) (regions₀ regions₁ : List RegionVar)
      (hnoBorBot : v.hasNoBorrowsOrBot = Bool.true)
      (htoAbs : ToAbs v As)
      (hfreshLoan_l : Ω_l.FreshLoan ℓ₁)
      (hfreshLoan_r : Ω_r.FreshLoan ℓ₁)
      (hfreshAbs₀_l : Ω_l.FreshAbsId absId₀)
      (hfreshAbs₀_r : Ω_r.FreshAbsId absId₀)
      (hfreshAbs₁_l : Ω_l.FreshAbsId absId₁)
      (hfreshAbs₁_r : Ω_r.FreshAbsId absId₁)
      (hneAbs : absId₀ ≠ absId₁)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide) :
      JoinVal Ω_l Ω_r h (.loanMut ℓ₀ τ) v (.loanMut ℓ₁ τ)
        [{ absId := absId₀
           regions := regions₀
           vals := [MarkedVal.left (.borrowMut ℓ₁ (.ignored τ)), MarkedVal.left (.loanMut ℓ₀ τ)] },
         { absId := absId₁
           regions := regions₁
           vals := MarkedVal.right (.borrowMut ℓ₁ (.ignored τ)) ::
             (As.flatMap RegionAbs.vals).map MarkedVal.right }]

  /-- `Join-Other-MutLoan` (Figure 45):
      `no borrows, ⊥ ∈ v`, `⊢ v ≺_{to-abs} As`, and `ℓ₁, A₀, A₁` fresh implies
      `v ⊔ (loan^m ℓ₀) ⇝ (loan^m ℓ₁, A₀^l { borrow^m ℓ₁ _, (∪ As) } ∪ A₁^r { borrow^m ℓ₁ _, loan^m ℓ₀ })`. -/
  | mutLoanRight {Ω_l Ω_r : State} (h : Hole) {v : Val} (ℓ₀ ℓ₁ : Loan) (τ : Ty)
      {As : List RegionAbs} (absId₀ absId₁ : AbsId) (regions₀ regions₁ : List RegionVar)
      (hnoBorBot : v.hasNoBorrowsOrBot = Bool.true)
      (htoAbs : ToAbs v As)
      (hfreshLoan_l : Ω_l.FreshLoan ℓ₁)
      (hfreshLoan_r : Ω_r.FreshLoan ℓ₁)
      (hfreshAbs₀_l : Ω_l.FreshAbsId absId₀)
      (hfreshAbs₀_r : Ω_r.FreshAbsId absId₀)
      (hfreshAbs₁_l : Ω_l.FreshAbsId absId₁)
      (hfreshAbs₁_r : Ω_r.FreshAbsId absId₁)
      (hneAbs : absId₀ ≠ absId₁)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide) :
      JoinVal Ω_l Ω_r h v (.loanMut ℓ₀ τ) (.loanMut ℓ₁ τ)
        [{ absId := absId₀
           regions := regions₀
           vals := MarkedVal.left (.borrowMut ℓ₁ (.ignored τ)) ::
             (As.flatMap RegionAbs.vals).map MarkedVal.left },
         { absId := absId₁
           regions := regions₁
           vals := [MarkedVal.right (.borrowMut ℓ₁ (.ignored τ)), MarkedVal.right (.loanMut ℓ₀ τ)] }]

  /-- `Join-SharedLoan-Other` (Figure 45):
      `ℓ'` fresh on the right and `(loan^s ℓ v₀) ⊔ (loan^s ℓ' v₁) ⇝ (v₂, As)` in `Ω_l, Ω_r[loan^s ℓ' v₁]`
      implies `(loan^s ℓ v₀) ⊔ v₁ ⇝ (v₂, As)`. -/
  | sharedLoanLeft {Ω_l Ω_r Ω_r₀ : State} {h : Hole} (ℓ ℓ' : Loan)
      {v₀ v₁ v₂ : Val} {As : List MarkedRegionAbs}
      (hcan₀ : v₀.canTakeImmBor = Bool.true)
      (hcan₁ : v₁.canTakeImmBor = Bool.true)
      (hfreshLoan_r : Ω_r.FreshLoan ℓ')
      (hupd_r_init : Ω_r.update h (.loanShr ℓ' v₁) = some Ω_r₀)
      (hinner : JoinVal Ω_l Ω_r₀ h (.loanShr ℓ v₀) (.loanShr ℓ' v₁) v₂ As)
      (hnotLoanShr : ∀ ℓ₀ w, v₁ ≠ .loanShr ℓ₀ w := by rintro _ _ ⟨⟩)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr := by rintro _ ⟨⟩) :
      JoinVal Ω_l Ω_r h (.loanShr ℓ v₀) v₁ v₂ As

  /-- `Join-Other-SharedLoan` (Figure 45):
      `ℓ'` fresh on the left and `(loan^s ℓ' v₀) ⊔ (loan^s ℓ v₁) ⇝ (v₂, As)` in `Ω_l[loan^s ℓ' v₀], Ω_r`
      implies `v₀ ⊔ (loan^s ℓ v₁) ⇝ (v₂, As)`. -/
  | sharedLoanRight {Ω_l Ω_r Ω_l₀ : State} {h : Hole} (ℓ ℓ' : Loan)
      {v₀ v₁ v₂ : Val} {As : List MarkedRegionAbs}
      (hcan₀ : v₀.canTakeImmBor = Bool.true)
      (hcan₁ : v₁.canTakeImmBor = Bool.true)
      (hfreshLoan_l : Ω_l.FreshLoan ℓ')
      (hupd_l_init : Ω_l.update h (.loanShr ℓ' v₀) = some Ω_l₀)
      (hinner : JoinVal Ω_l₀ Ω_r h (.loanShr ℓ' v₀) (.loanShr ℓ v₁) v₂ As)
      (hnotLoanShr : ∀ ℓ₀ w, v₀ ≠ .loanShr ℓ₀ w := by rintro _ _ ⟨⟩)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr := by rintro _ ⟨⟩) :
      JoinVal Ω_l Ω_r h v₀ (.loanShr ℓ v₁) v₂ As

  /-- `Join-Tuple` (Figure 45):
      Joins `(v₀, w₀)` and `(v₁, w₁)` by first joining `v₀ ⊔ v₁ ⇝ (v₂, As₀)` at `h.step .fst`
      and then joining `w₀ ⊔ w₁ ⇝ (w₂, As₁)` at `h.step .snd` in the resulting states. -/
  | pair {Ω_l Ω_r Ω'_l₀ Ω'_r₀ : State} {h : Hole} {v₀ v₁ v₂ w₀ w₁ w₂ : Val}
      {As₀ As₁ : List MarkedRegionAbs}
      (hfst : JoinVal Ω_l Ω_r (h.step .fst) v₀ v₁ v₂ As₀)
      (hupd_l₀ : Ω_l.update (h.step .fst) v₂ = some Ω'_l₀)
      (hupd_r₀ : Ω_r.update (h.step .fst) v₂ = some Ω'_r₀)
      (hsnd : JoinVal
        (Ω'_l₀.pushAbsList (As₀.map (MarkedRegionAbs.projMarked .left)))
        (Ω'_r₀.pushAbsList (As₀.map (MarkedRegionAbs.projMarked .right)))
        (h.step .snd) w₀ w₁ w₂ As₁) :
      JoinVal Ω_l Ω_r h (.pair v₀ w₀) (.pair v₁ w₁) (.pair v₂ w₂) (As₀ ++ As₁)

  /-- `Join-Sum` (`Left` case, Figure 45):
      `v₀ ⊔ v₁ ⇝ (v₂, As)` at `h.step .left` implies `(Left v₀) ⊔ (Left v₁) ⇝ (Left v₂, As)`. -/
  | sumLeft {Ω_l Ω_r : State} {h : Hole} {v₀ v₁ v₂ : Val} (τ₁ : Ty)
      {As : List MarkedRegionAbs}
      (hinner : JoinVal Ω_l Ω_r (h.step .left) v₀ v₁ v₂ As) :
      JoinVal Ω_l Ω_r h (.left v₀ τ₁) (.left v₁ τ₁) (.left v₂ τ₁) As

  /-- `Join-Sum` (`Right` case, Figure 45):
      `v₀ ⊔ v₁ ⇝ (v₂, As)` at `h.step .right` implies `(Right v₀) ⊔ (Right v₁) ⇝ (Right v₂, As)`. -/
  | sumRight {Ω_l Ω_r : State} {h : Hole} {v₀ v₁ v₂ : Val} (τ₀ : Ty)
      {As : List MarkedRegionAbs}
      (hinner : JoinVal Ω_l Ω_r (h.step .right) v₀ v₁ v₂ As) :
      JoinVal Ω_l Ω_r h (.right v₀ τ₀) (.right v₁ τ₀) (.right v₂ τ₀) As

  /-- `Join-Same-MutBorrow` (Figure 47):
      `borrow^r, loan^{s,m}, ⊥ ∉ v₀, v₁` and `v₀ ⊔ v₁ ⇝ (v₂, As)` at `h.step .borrowMut` implies
      `(borrow^m ℓ v₀) ⊔ (borrow^m ℓ v₁) ⇝ (borrow^m ℓ v₂, As)`. -/
  | sameMutBorrow {Ω_l Ω_r : State} {h : Hole} (ℓ : Loan) {v₀ v₁ v₂ : Val}
      {As : List MarkedRegionAbs}
      (hcan₀ : v₀.canTakeMutBor = Bool.true)
      (hcan₁ : v₁.canTakeMutBor = Bool.true)
      (hinner : JoinVal Ω_l Ω_r (h.step .borrowMut) v₀ v₁ v₂ As) :
      JoinVal Ω_l Ω_r h (.borrowMut ℓ v₀) (.borrowMut ℓ v₁) (.borrowMut ℓ v₂) As

  /-- `Join-Same-SharedLoan` (Figure 47):
      `borrow^r, loan^m, ⊥ ∉ v₀, v₁` and `v₀ ⊔ v₁ ⇝ (v₂, As)` at `h.step .loanShr` implies
      `(loan^s ℓ v₀) ⊔ (loan^s ℓ v₁) ⇝ (loan^s ℓ v₂, As)`. -/
  | sameSharedLoan {Ω_l Ω_r : State} {h : Hole} (ℓ : Loan) {v₀ v₁ v₂ : Val}
      {As : List MarkedRegionAbs}
      (hcan₀ : v₀.canTakeImmBor = Bool.true)
      (hcan₁ : v₁.canTakeImmBor = Bool.true)
      (hinner : JoinVal Ω_l Ω_r (h.step .loanShr) v₀ v₁ v₂ As) :
      JoinVal Ω_l Ω_r h (.loanShr ℓ v₀) (.loanShr ℓ v₁) (.loanShr ℓ v₂) As

  /-- `Join-MutBorrows-Precise` (Figure 47):
      Two-step reborrow of mutable borrows producing `A₀` and `A₁` so that merging `A₀` and `A₁`
      cancels the intermediate loans `ℓ₂, ℓ₃`. -/
  | mutBorrowsPrecise {Ω_l Ω_r Ω'_l₀ Ω'_r₀ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} (ℓ₂ ℓ₃ ℓ₄ : Loan)
      {v₀ v₁ v₂ : Val} (τ : Ty) (absId₀ absId₁ : AbsId) (regions₀ regions₁ : List RegionVar)
      {As : List MarkedRegionAbs}
      (hcan₀ : v₀.canTakeMutBor = Bool.true)
      (hcan₁ : v₁.canTakeMutBor = Bool.true)
      (hinner : JoinVal Ω_l Ω_r (h.step .borrowMut) v₀ v₁ v₂ As)
      (hupd_l₀ : Ω_l.update (h.step .borrowMut) v₂ = some Ω'_l₀)
      (hupd_r₀ : Ω_r.update (h.step .borrowMut) v₂ = some Ω'_r₀)
      (hfreshLoan₂_l : (Ω'_l₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .left))).FreshLoan ℓ₂)
      (hfreshLoan₃_r : (Ω'_r₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .right))).FreshLoan ℓ₃)
      (hfreshLoan₄_l : (Ω'_l₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .left))).FreshLoan ℓ₄)
      (hfreshLoan₄_r : (Ω'_r₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .right))).FreshLoan ℓ₄)
      (hneLoan_l : ℓ₂ ≠ ℓ₄)
      (hneLoan_r : ℓ₃ ≠ ℓ₄)
      (hfreshAbs₀_l : (Ω'_l₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .left))).FreshAbsId absId₀)
      (hfreshAbs₀_r : (Ω'_r₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .right))).FreshAbsId absId₀)
      (hfreshAbs₁_l : (Ω'_l₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .left))).FreshAbsId absId₁)
      (hfreshAbs₁_r : (Ω'_r₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .right))).FreshAbsId absId₁)
      (hneAbs : absId₀ ≠ absId₁)
      (hsize : v₂.sizeof = τ.sizeof := by rfl) :
      JoinVal Ω_l Ω_r h (.borrowMut ℓ₀ v₀) (.borrowMut ℓ₁ v₁) (.borrowMut ℓ₄ v₂)
        (As ++
          [{ absId := absId₀
             regions := regions₀
             vals :=
               [MarkedVal.left (.borrowMut ℓ₀ (.ignored τ)),
                MarkedVal.right (.borrowMut ℓ₁ (.ignored τ)),
                MarkedVal.left (.loanMut ℓ₂ τ),
                MarkedVal.right (.loanMut ℓ₃ τ)] },
           { absId := absId₁
             regions := regions₁
             vals :=
               [MarkedVal.left (.borrowMut ℓ₂ (.ignored τ)),
                MarkedVal.right (.borrowMut ℓ₃ (.ignored τ)),
                MarkedVal.unmarked (.loanMut ℓ₄ τ)] }])

  /-- `Join-SharedBorrows-Precise` (Figure 47):
      Precise join of shared borrows producing `A₀` and `A₁` so that merging `A₀` and `A₁`
      and collapsing duplicate shared borrows leaves an abstraction with no marked values. -/
  | sharedBorrowsPrecise {Ω_l Ω_r : State} {h h_loan₀_l h_loan₁_l h_loan₀_r h_loan₁_r : Hole}
      {ℓ₀ ℓ₁ : Loan} (ℓ₂ : Loan) {v₀_l v₁_l v₀_r v₁_r : Val} (σ : SymId) (τ : Ty)
      (absId₀ absId₁ : AbsId) (regions₀ regions₁ : List RegionVar)
      (hloan₀_l : Ω_l.lookup h_loan₀_l = some (.loanShr ℓ₀ v₀_l))
      (hloan₁_l : Ω_l.lookup h_loan₁_l = some (.loanShr ℓ₁ v₁_l))
      (hloan₀_r : Ω_r.lookup h_loan₀_r = some (.loanShr ℓ₀ v₀_r))
      (hloan₁_r : Ω_r.lookup h_loan₁_r = some (.loanShr ℓ₁ v₁_r))
      (hplain₀ : v₀_l.isPlainVal = Bool.true)
      (hplain₁ : v₁_r.isPlainVal = Bool.true)
      (hfreshLoan_l : Ω_l.FreshLoan ℓ₂)
      (hfreshLoan_r : Ω_r.FreshLoan ℓ₂)
      (hfreshSym_l : Ω_l.FreshSym σ)
      (hfreshSym_r : Ω_r.FreshSym σ)
      (hfreshAbs₀_l : Ω_l.FreshAbsId absId₀)
      (hfreshAbs₀_r : Ω_r.FreshAbsId absId₀)
      (hfreshAbs₁_l : Ω_l.FreshAbsId absId₁)
      (hfreshAbs₁_r : Ω_r.FreshAbsId absId₁)
      (hneAbs : absId₀ ≠ absId₁)
      (hsize₀ : v₀_l.sizeof = τ.sizeof := by rfl)
      (hsize₁ : v₁_r.sizeof = τ.sizeof := by rfl)
      (hty₀ : v₀_l.ty = τ := by first | rfl | assumption)
      (hty₁ : v₁_r.ty = τ := by first | rfl | assumption)
      (huniq_loan₀_l : h_loan₀_l.UniqueAbsIn Ω_l := by first | trivial | decide)
      (huniq_loan₁_r : h_loan₁_r.UniqueAbsIn Ω_r := by first | trivial | decide) :
      JoinVal Ω_l Ω_r h (.borrowShr ℓ₀) (.borrowShr ℓ₁) (.borrowShr ℓ₂)
        [{ absId := absId₀
           regions := regions₀
           vals :=
             [MarkedVal.left (.borrowShr ℓ₀),
              MarkedVal.right (.borrowShr ℓ₁),
              MarkedVal.unmarked (.loanShr ℓ₂ (.sym σ τ))] },
         { absId := absId₁
           regions := regions₁
           vals :=
             [MarkedVal.right (.borrowShr ℓ₀),
              MarkedVal.left (.borrowShr ℓ₁)] }]

/-! ### Helper Lemmas for Lemma E.1 (`JoinVal.preserves_rel`) -/

private theorem State.exists_root_containsLoan_of_lookup {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsLoan ℓ = Bool.true) :
    ∃ id v_root, Ω id = some v_root ∧ v_root.containsLoan ℓ = Bool.true := by
  induction h generalizing u with
  | id i => exact ⟨i, u, hlook, hcon⟩
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsLoan, hcon])

private theorem State.not_containsLoan_of_lookup {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u)
    (hfresh : Ω.FreshLoan ℓ) :
    u.containsLoan ℓ = Bool.false := by
  cases hcon : u.containsLoan ℓ with
  | false => rfl
  | true =>
    obtain ⟨id, v_root, hroot, hcon_root⟩ :=
      State.exists_root_containsLoan_of_lookup hnotAbs hlook hcon
    exact False.elim (hfresh (Or.inl ⟨id, v_root, hroot, hcon_root⟩))

private theorem State.FreshLoan.of_update_val {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hfresh : Ω.FreshLoan ℓ)
    (hw : w.containsLoan ℓ = Bool.false) :
    Ω'.FreshLoan ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
    · simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; rw [hw] at hcon; contradiction
      · exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
    · exact hfresh (Or.inr ⟨A, hA, hcon⟩)
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals
      rename_i hmatch
      have hlu := State.not_containsLoan_of_lookup hnotAbs hmatch hfresh
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hlu
      exact ih hnotAbs hupd (by simp [Val.containsLoan, hw, hlu])

private theorem State.FreshLoan.pushAbs {Ω : State} {ℓ : Loan} {A : RegionAbs}
    (hfresh : Ω.FreshLoan ℓ) (hA : A.containsLoan ℓ = Bool.false) :
    (Ω.pushAbs A).FreshLoan ℓ := by
  rintro (⟨id, w, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hfresh (Or.inl ⟨id, w, hlook, hcon⟩)
  · rcases List.mem_append.mp hB with hB | hB
    · exact hfresh (Or.inr ⟨B, hB, hcon⟩)
    · simp_all

private theorem State.FreshSym.pushAbs {Ω : State} {σ : SymId} {A : RegionAbs}
    (hfresh : Ω.FreshSym σ) (hA : A.containsSym σ = Bool.false) :
    (Ω.pushAbs A).FreshSym σ := by
  rintro (⟨id, w, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hfresh (Or.inl ⟨id, w, hlook, hcon⟩)
  · rcases List.mem_append.mp hB with hB | hB
    · exact hfresh (Or.inr ⟨B, hB, hcon⟩)
    · simp_all

private theorem State.eq_of_update_self {Ω Ω' : State} {h : Hole} {v : Val}
    (hnotAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h v = some Ω') : Ω' = Ω :=
  Option.some.inj ((State.update_self_of_lookup_not_insideAbs hnotAbs hlook).symm.trans hupd).symm

private theorem le_intro_marked_other {Ω : State} {v : Val} {As : List RegionAbs}
    (htoAbs : ToAbs v As) (hfresh : ∀ A ∈ As, Ω.FreshAbsId A.absId) (m : JoinSide) :
    StateRel Ω (Ω.pushAbsList
      ((As.map (match m with | .left => MarkedRegionAbs.markRight | .right => MarkedRegionAbs.markLeft)).map
        (MarkedRegionAbs.projMarked m))) := by
  apply StateRel.le_intro_empty_absList
  · intro A hA
    rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
    rcases List.mem_map.mp hA₀ with ⟨B, _, rfl⟩
    cases m <;> simp
  · rw [MarkedRegionAbs.map_absId_map_projMarked]
    cases m <;> simp only [MarkedRegionAbs.map_absId_map_markRight,
      MarkedRegionAbs.map_absId_map_markLeft, htoAbs.nodup_absId]
  · intro A hA
    rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
    rcases List.mem_map.mp hA₀ with ⟨B, hB, rfl⟩
    cases m <;> exact hfresh B hB

private theorem Val.lookup_borrowShr_prepend_eq_none (ℓ : Loan) (δ : ValStep) (vh : ValHole) :
    (Val.borrowShr ℓ).lookup (Hole.ValHole.prepend δ vh) = none := by
  induction vh with
  | here => cases δ <;> rfl
  | step vh δ' ih => cases δ' <;> simp [Hole.ValHole.prepend, Val.lookup, ih]

private theorem Val.update_loanShr_prepend {ℓ : Loan} {v w u : Val} {δ : ValStep} {vh : ValHole}
    (hupd : (Val.loanShr ℓ v).update (Hole.ValHole.prepend δ vh) w = some u) :
    ∃ v', u = .loanShr ℓ v' := by
  induction vh generalizing w u with
  | here =>
    cases δ <;> simp [Hole.ValHole.prepend, Val.update, Val.lookup] at hupd
    exact ⟨w, hupd.symm⟩
  | step vh δ' ih =>
    cases δ' <;> simp only [Hole.ValHole.prepend, Val.update] at hupd <;>
      split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem State.lookup_loanShr_of_update_borrowShr {Ω Ω' : State} {h h_loan : Hole}
    {ℓ₀ ℓ₂ ℓ₁ : Loan} {v : Val}
    (hbor : Ω.lookup h = some (.borrowShr ℓ₀))
    (hupd : Ω.update h (.borrowShr ℓ₂) = some Ω')
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ₁ v)) :
    ∃ v', Ω'.lookup h_loan = some (.loanShr ℓ₁ v') := by
  have hnot_pref : ¬ h.IsPrefixOf h_loan := by
    intro hp
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hlook_eq := State.lookup_append hbor vh
    rw [hloan] at hlook_eq
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook_eq
    · rw [Val.lookup_borrowShr_prepend_eq_none] at hlook_eq
      contradiction
  by_cases hpref : h_loan.IsPrefixOf h
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hpref
    obtain ⟨u', hval_upd, hstate_upd⟩ := State.update_append_inv hloan vh hupd
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hnot_pref (Hole.isPrefixOf_refl _))
    · obtain ⟨v', rfl⟩ := Val.update_loanShr_prepend hval_upd
      exact ⟨v', State.lookup_of_update hstate_upd⟩
  · have hdisj : h.Disjoint h_loan := ⟨hnot_pref, hpref⟩
    exact ⟨v, (State.lookup_of_update_disjoint hdisj hupd).trans hloan⟩

private theorem reborrow_mutBorrow_after_sub {Ω Ω'₀ Ω' : State} {h : Hole}
    {ℓ₀ ℓ₂ : Loan} {v₀ v₂ : Val} {τ : Ty} {absId : AbsId} {regions : List RegionVar}
    {As_m : List RegionAbs}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some (.borrowMut ℓ₀ v₀))
    (hupd₀ : Ω.update (h.step .borrowMut) v₂ = some Ω'₀)
    (hupd : Ω.update h (.borrowMut ℓ₂ v₂) = some Ω')
    (ih : StateRel Ω (Ω'₀.pushAbsList As_m))
    (hfreshLoan : (Ω'₀.pushAbsList As_m).FreshLoan ℓ₂)
    (hfreshAbs : (Ω'₀.pushAbsList As_m).FreshAbsId absId)
    (hsize : v₂.sizeof = τ.sizeof) :
    StateRel Ω ((Ω'.pushAbsList As_m).pushAbs
      { absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₂ τ] }) := by
  have hupd₀_eq : Ω.update h (.borrowMut ℓ₀ v₂) = some Ω'₀ := by
    simpa [State.update, hlook] using hupd₀
  have hlook₁ : (Ω'₀.pushAbsList As_m).lookup h = some (.borrowMut ℓ₀ v₂) := by
    rw [State.lookup_pushAbsList_of_not_insideAbs hnotAbs, State.lookup_of_update hupd₀_eq]
  have hupd₁ : (Ω'₀.pushAbsList As_m).update h (.borrowMut ℓ₂ v₂) = some (Ω'.pushAbsList As_m) := by
    apply State.update_pushAbsList_of_not_insideAbs hnotAbs _ As_m
    rwa [State.update_idem hupd₀_eq]
  obtain ⟨u, hfreshAnon⟩ := (Ω'.pushAbsList As_m).exists_fresh_unnamed
  have hfreshAbs' := State.FreshAbsId.of_update_not_insideAbs hnotAbs hupd₁ hfreshAbs
  exact StateRel.trans ih
    (StateRel.le_reborrow_mutBorrow_abs hlook₁ hfreshLoan hupd₁ hfreshAnon hfreshAbs' hsize
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs))

private theorem reborrow_mutBorrow_precise_after_sub {Ω Ω'₀ Ω' : State} {h : Hole}
    {ℓ₀ ℓ_mid ℓ₄ : Loan} {v₀ v₂ : Val} {τ : Ty}
    {absId₀ absId₁ : AbsId} {regions₀ regions₁ : List RegionVar}
    {As_m : List RegionAbs}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some (.borrowMut ℓ₀ v₀))
    (hupd₀ : Ω.update (h.step .borrowMut) v₂ = some Ω'₀)
    (hupd : Ω.update h (.borrowMut ℓ₄ v₂) = some Ω')
    (ih : StateRel Ω (Ω'₀.pushAbsList As_m))
    (hfreshLoan_mid : (Ω'₀.pushAbsList As_m).FreshLoan ℓ_mid)
    (hfreshLoan₄ : (Ω'₀.pushAbsList As_m).FreshLoan ℓ₄)
    (hneLoan : ℓ_mid ≠ ℓ₄)
    (hfreshAbs₀ : (Ω'₀.pushAbsList As_m).FreshAbsId absId₀)
    (hfreshAbs₁ : (Ω'₀.pushAbsList As_m).FreshAbsId absId₁)
    (hneAbs : absId₀ ≠ absId₁)
    (hsize : v₂.sizeof = τ.sizeof) :
    StateRel Ω (((Ω'.pushAbsList As_m).pushAbs
      { absId := absId₀, regions := regions₀, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_mid τ] }).pushAbs
      { absId := absId₁, regions := regions₁, vals := [.borrowMut ℓ_mid (.ignored τ), .loanMut ℓ₄ τ] }) := by
  have hupd₀_eq : Ω.update h (.borrowMut ℓ₀ v₂) = some Ω'₀ := by
    simpa [State.update, hlook] using hupd₀
  have hlook₁ : (Ω'₀.pushAbsList As_m).lookup h = some (.borrowMut ℓ₀ v₂) := by
    rw [State.lookup_pushAbsList_of_not_insideAbs hnotAbs, State.lookup_of_update hupd₀_eq]
  obtain ⟨Ω_mid₀, hupd_mid₀, _⟩ := State.update_lookup_self hlook (.borrowMut ℓ_mid v₂)
  have hstep₁ := reborrow_mutBorrow_after_sub (regions := regions₀)
    hnotAbs hlook hupd₀ hupd_mid₀ ih hfreshLoan_mid hfreshAbs₀ hsize
  let A₀ : RegionAbs := { absId := absId₀, regions := regions₀, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_mid τ] }
  let Ω₂ := (Ω_mid₀.pushAbsList As_m).pushAbs A₀
  have hupd_mid₁ : (Ω'₀.pushAbsList As_m).update h (.borrowMut ℓ_mid v₂) = some (Ω_mid₀.pushAbsList As_m) := by
    apply State.update_pushAbsList_of_not_insideAbs hnotAbs _ As_m
    rwa [State.update_idem hupd₀_eq]
  have hlook₂ : Ω₂.lookup h = some (.borrowMut ℓ_mid v₂) := by
    rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs, State.lookup_of_update hupd_mid₁]
  have hupd₂ : Ω₂.update h (.borrowMut ℓ₄ v₂) = some ((Ω'.pushAbsList As_m).pushAbs A₀) := by
    apply State.update_pushAbs_of_not_insideAbs hnotAbs _ A₀
    apply State.update_pushAbsList_of_not_insideAbs hnotAbs _ As_m
    rwa [State.update_idem hupd_mid₀]
  have hnotCon₁ := State.not_containsLoan_of_lookup hnotAbs hlook₁ hfreshLoan₄
  simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotCon₁
  have hfreshLoan₄' : Ω₂.FreshLoan ℓ₄ :=
    (State.FreshLoan.of_update_val hnotAbs hupd_mid₁ hfreshLoan₄
      (by simp [Val.containsLoan, beq_false_of_ne hneLoan.symm, hnotCon₁.2])).pushAbs
      (by simp [A₀, RegionAbs.containsLoan, Val.containsLoan,
            beq_false_of_ne hnotCon₁.1, beq_false_of_ne hneLoan.symm])
  obtain ⟨u₂, hfreshAnon₂⟩ := ((Ω'.pushAbsList As_m).pushAbs A₀).exists_fresh_unnamed
  have hupd_final : (Ω'₀.pushAbsList As_m).update h (.borrowMut ℓ₄ v₂) = some (Ω'.pushAbsList As_m) := by
    apply State.update_pushAbsList_of_not_insideAbs hnotAbs _ As_m
    rwa [State.update_idem hupd₀_eq]
  have hfreshAbs₁' : ((Ω'.pushAbsList As_m).pushAbs A₀).FreshAbsId absId₁ :=
    State.FreshAbsId.pushAbs (State.FreshAbsId.of_update_not_insideAbs hnotAbs hupd_final hfreshAbs₁) hneAbs
  exact StateRel.trans hstep₁
    (StateRel.le_reborrow_mutBorrow_abs hlook₂ hfreshLoan₄' hupd₂ hfreshAnon₂ hfreshAbs₁' hsize
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs))

private theorem sharedBorrowsPrecise_side {Ω Ω' : State} {h h_loan₀ h_loan₁ : Hole}
    {ℓ₀ ℓ₁ ℓ₂ : Loan} {v₀ v₁ : Val} {σ : SymId} {τ : Ty}
    {absId₀ absId₁ : AbsId} {regions₀ regions₁ : List RegionVar}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some (.borrowShr ℓ₀))
    (hupd : Ω.update h (.borrowShr ℓ₂) = some Ω')
    (hloan₀ : Ω.lookup h_loan₀ = some (.loanShr ℓ₀ v₀))
    (hloan₁ : Ω.lookup h_loan₁ = some (.loanShr ℓ₁ v₁))
    (hplain₀ : v₀.isPlainVal = Bool.true)
    (hfreshLoan : Ω.FreshLoan ℓ₂)
    (hfreshSym : Ω.FreshSym σ)
    (hfreshAbs₀ : Ω.FreshAbsId absId₀)
    (hfreshAbs₁ : Ω.FreshAbsId absId₁)
    (hneAbs : absId₀ ≠ absId₁)
    (hsize₀ : v₀.sizeof = τ.sizeof)
    (hty₀ : v₀.ty = τ)
    (huniq_loan₀ : h_loan₀.UniqueAbsIn Ω) :
    StateRel Ω ((Ω'.pushAbs
      { absId := absId₀, regions := regions₀, vals := [.borrowShr ℓ₀, .loanShr ℓ₂ (.sym σ τ)] }).pushAbs
      { absId := absId₁, regions := regions₁, vals := [.borrowShr ℓ₁] }) := by
  let A₀ : RegionAbs := { absId := absId₀, regions := regions₀, vals := [.borrowShr ℓ₀, .loanShr ℓ₂ (.sym σ τ)] }
  have hstep₁ := StateRel.reborrowSharedBorrow_sym (absId := absId₀) (regions := regions₀)
    hloan₀ hplain₀ hlook hfreshLoan hfreshSym hfreshAbs₀ hupd hsize₀ hty₀
    huniq_loan₀ (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
  obtain ⟨v₁', hloan₁'⟩ := State.lookup_loanShr_of_update_borrowShr hlook hupd hloan₁
  exact StateRel.trans hstep₁
    (StateRel.le_fresh_sharedBorrow_abs (State.lookup_pushAbs_of_lookup hloan₁' A₀)
      (State.FreshAbsId.pushAbs (A := A₀) (State.FreshAbsId.of_update_not_insideAbs hnotAbs hupd hfreshAbs₁) hneAbs))

/-- **Lemma E.1 (`JoinVal.preserves_rel` / `join_values_le`, Appendix E.2, page 83 of arXiv:2404.02680)**:
    If `h.insideAbs = Bool.false`, `Ω_l.lookup h = some v₀`, `Ω_r.lookup h = some v₁`,
    and `JoinVal Ω_l Ω_r h v₀ v₁ v₂ As`, then for the updated states
    `Ω_l.update h v₂ = some Ω'_l` and `Ω_r.update h v₂ = some Ω'_r`, we have:
    - `StateRel Ω_l (Ω'_l.pushAbsList (As.map (MarkedRegionAbs.projMarked .left)))`
    - `StateRel Ω_r (Ω'_r.pushAbsList (As.map (MarkedRegionAbs.projMarked .right)))`. -/
theorem JoinVal.preserves_rel {Ω_l Ω_r Ω'_l Ω'_r : State} {h : Hole}
    {v₀ v₁ v₂ : Val} {As : List MarkedRegionAbs}
    (hjoin : JoinVal Ω_l Ω_r h v₀ v₁ v₂ As)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook_l : Ω_l.lookup h = some v₀)
    (hlook_r : Ω_r.lookup h = some v₁)
    (hupd_l : Ω_l.update h v₂ = some Ω'_l)
    (hupd_r : Ω_r.update h v₂ = some Ω'_r) :
    StateRel Ω_l (Ω'_l.pushAbsList (As.map (MarkedRegionAbs.projMarked .left))) ∧
    StateRel Ω_r (Ω'_r.pushAbsList (As.map (MarkedRegionAbs.projMarked .right))) := by
  induction hjoin generalizing Ω'_l Ω'_r with
  | same Ω_l Ω_r h v _ =>
    cases State.eq_of_update_self hnotAbs hlook_l hupd_l
    cases State.eq_of_update_self hnotAbs hlook_r hupd_r
    simp only [List.map_nil, State.pushAbsList_nil]
    exact ⟨StateRel.refl _, StateRel.refl _⟩

  | symbolic h σ τ hplain₀ hplain₁ hfresh_l hfresh_r hsize₀ hsize₁ hty₀ hty₁ =>
    simp only [List.map_nil, State.pushAbsList_nil]
    exact ⟨StateRel.toSymbolic hlook_l hplain₀ hfresh_l hupd_l hsize₀ hty₀ (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs),
           StateRel.toSymbolic hlook_r hplain₁ hfresh_r hupd_r hsize₁ hty₁ (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)⟩

  | @botLeft Ω_l Ω_r h τ v As hnotInBor hnoOuter htoAbs hfresh_l hfresh_r hsize =>
    cases State.eq_of_update_self hnotAbs hlook_l hupd_l
    rw [MarkedRegionAbs.map_projMarked_right_map_markRight]
    exact ⟨le_intro_marked_other htoAbs hfresh_l .left,
           StateRel.le_moveValue_toAbs hlook_r hnoOuter hnotInBor hnotAbs hupd_r htoAbs hfresh_r hsize⟩

  | @botRight Ω_l Ω_r h v τ As hnotInBor hnoOuter htoAbs hfresh_l hfresh_r hsize =>
    cases State.eq_of_update_self hnotAbs hlook_r hupd_r
    rw [MarkedRegionAbs.map_projMarked_left_map_markLeft]
    exact ⟨StateRel.le_moveValue_toAbs hlook_l hnoOuter hnotInBor hnotAbs hupd_l htoAbs hfresh_l hsize,
           le_intro_marked_other htoAbs hfresh_r .right⟩

  | @mutBorrows Ω_l Ω_r Ω'_l₀ Ω'_r₀ h ℓ₀ ℓ₁ ℓ₂ v₀ v₁ v₂ τ absId regions As
      _ _ _ hupd_l₀ hupd_r₀ hfreshLoan_l hfreshLoan_r hfreshAbs_l hfreshAbs_r hsize ih =>
    obtain ⟨ih_l, ih_r⟩ := ih hnotAbs
      (by simp [State.lookup, hlook_l]) (by simp [State.lookup, hlook_r]) hupd_l₀ hupd_r₀
    simp only [List.map_append, List.map_cons, List.map_nil, State.pushAbsList_append,
      State.pushAbsList_singleton, MarkedRegionAbs.projMarked, List.filterMap_cons,
      List.filterMap_nil, MarkedVal.projMarked_left_left, MarkedVal.projMarked_right_left,
      MarkedVal.projMarked_left_right, MarkedVal.projMarked_right_right,
      MarkedVal.projMarked_unmarked]
    exact ⟨reborrow_mutBorrow_after_sub hnotAbs hlook_l hupd_l₀ hupd_l ih_l hfreshLoan_l hfreshAbs_l hsize,
           reborrow_mutBorrow_after_sub hnotAbs hlook_r hupd_r₀ hupd_r ih_r hfreshLoan_r hfreshAbs_r hsize⟩

  | @sharedBorrows Ω_l Ω_r h h_loan₀ h_loan₁ ℓ₀ ℓ₁ ℓ₂ v₀ v₁ σ₀ σ₁ τ₀ τ₁
      absId₀ absId₁ regions₀ regions₁
      hloan₀ hloan₁ hplain₀ hplain₁ hfreshLoan_l hfreshLoan_r hfreshSym₀ hfreshSym₁
      hfreshAbs₀_l hfreshAbs₀_r hfreshAbs₁_l hfreshAbs₁_r hneAbs hsize₀ hsize₁ hty₀ hty₁
      huniq_loan₀ huniq_loan₁ =>
    simp only [List.map_cons, List.map_nil, State.pushAbsList_cons, State.pushAbsList_nil,
      MarkedRegionAbs.projMarked, List.filterMap_cons, List.filterMap_nil,
      MarkedVal.projMarked_left_left, MarkedVal.projMarked_right_left,
      MarkedVal.projMarked_left_right, MarkedVal.projMarked_right_right]
    have hstep_l₁ := StateRel.reborrowSharedBorrow_sym (absId := absId₀) (regions := regions₀)
      hloan₀ hplain₀ hlook_l hfreshLoan_l hfreshSym₀ hfreshAbs₀_l hupd_l hsize₀ hty₀
      huniq_loan₀ (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
    let A₀_empty : RegionAbs := { absId := absId₀, regions := regions₀, vals := [] }
    have hstep_r₁ : StateRel Ω_r (Ω_r.pushAbs A₀_empty) :=
      StateRel.le_intro_empty_abs hfreshAbs₀_r
    have hstep_r₂ := StateRel.reborrowSharedBorrow_sym (absId := absId₁) (regions := regions₁)
      (State.lookup_pushAbs_of_lookup hloan₁ A₀_empty) hplain₁
      ((State.lookup_pushAbs_of_not_insideAbs hnotAbs A₀_empty).trans hlook_r)
      (hfreshLoan_r.pushAbs rfl) (hfreshSym₁.pushAbs rfl)
      (State.FreshAbsId.pushAbs hfreshAbs₁_r hneAbs)
      (State.update_pushAbs_of_not_insideAbs hnotAbs hupd_r A₀_empty) hsize₁ hty₁
      (Hole.UniqueAbsIn.pushAbs_of_lookup_freshAbsId huniq_loan₁ hloan₁ hfreshAbs₀_r)
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
    exact ⟨StateRel.trans hstep_l₁
             (StateRel.le_intro_empty_abs (State.FreshAbsId.pushAbs (State.FreshAbsId.of_update_not_insideAbs hnotAbs hupd_l hfreshAbs₁_l) hneAbs)),
           StateRel.trans hstep_r₁ hstep_r₂⟩

  | mutLoans h ℓ₀ ℓ₁ ℓ₂ τ absId regions hfreshLoan_l hfreshLoan_r hfreshAbs_l hfreshAbs_r hnotInShr =>
    simp only [List.map_cons, List.map_nil, State.pushAbsList_singleton,
      MarkedRegionAbs.projMarked, List.filterMap_cons, List.filterMap_nil,
      MarkedVal.projMarked_unmarked, MarkedVal.projMarked_left_left,
      MarkedVal.projMarked_right_left, MarkedVal.projMarked_left_right,
      MarkedVal.projMarked_right_right]
    obtain ⟨u_l, hfreshAnon_l⟩ := Ω'_l.exists_fresh_unnamed
    obtain ⟨u_r, hfreshAnon_r⟩ := Ω'_r.exists_fresh_unnamed
    exact ⟨StateRel.le_reborrow_mutLoan_abs hlook_l hfreshLoan_l hupd_l hfreshAnon_l
             (State.FreshAbsId.of_update_not_insideAbs hnotAbs hupd_l hfreshAbs_l) hnotInShr hnotAbs,
           StateRel.le_reborrow_mutLoan_abs hlook_r hfreshLoan_r hupd_r hfreshAnon_r
             (State.FreshAbsId.of_update_not_insideAbs hnotAbs hupd_r hfreshAbs_r) hnotInShr hnotAbs⟩

  | @sharedLoans Ω_l Ω_r h ℓ₀ ℓ₁ ℓ₂ v₀ v₁ σ τ absId regions hplain₀ hplain₁
      hfreshLoan_l hfreshLoan_r hfreshSym_l hfreshSym_r hfreshAbs_l hfreshAbs_r
      hnoLoanShr_l hnoLoanShr_r hsize₀ hsize₁ hty₀ hty₁ =>
    simp only [List.map_cons, List.map_nil, State.pushAbsList_singleton,
      MarkedRegionAbs.projMarked, List.filterMap_cons, List.filterMap_nil,
      MarkedVal.projMarked_unmarked, MarkedVal.projMarked_left_left,
      MarkedVal.projMarked_right_left, MarkedVal.projMarked_left_right,
      MarkedVal.projMarked_right_right]
    exact ⟨StateRel.reborrowSharedLoanZero hlook_l hplain₀
             hfreshLoan_l hfreshSym_l hfreshAbs_l hupd_l hnoLoanShr_l hsize₀ hty₀
             (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs),
           StateRel.reborrowSharedLoanZero hlook_r hplain₁
             hfreshLoan_r hfreshSym_r hfreshAbs_r hupd_r hnoLoanShr_r hsize₁ hty₁
             (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)⟩

  | @mutLoanLeft Ω_l Ω_r h ℓ₀ ℓ₁ τ v As absId₀ absId₁ regions₀ regions₁
      hnoBorBot htoAbs hfreshLoan_l hfreshLoan_r hfreshAbs₀_l hfreshAbs₀_r
      hfreshAbs₁_l hfreshAbs₁_r hneAbs hsize hty hnotInShr =>
    simp only [List.map_cons, List.map_nil, State.pushAbsList_cons, State.pushAbsList_nil,
      MarkedRegionAbs.projMarked, List.filterMap_cons, List.filterMap_nil,
      MarkedVal.projMarked_left_left, MarkedVal.projMarked_right_left,
      MarkedVal.projMarked_left_right, MarkedVal.projMarked_right_right,
      MarkedRegionAbs.filterMap_projMarked_left_map_right,
      MarkedRegionAbs.filterMap_projMarked_right_map_right]
    obtain ⟨u_l, hfreshAnon_l⟩ := Ω'_l.exists_fresh_unnamed
    have hstep_l₁ := StateRel.le_reborrow_mutLoan_abs (regions := regions₀)
      hlook_l hfreshLoan_l hupd_l hfreshAnon_l (State.FreshAbsId.of_update_not_insideAbs hnotAbs hupd_l hfreshAbs₀_l)
      hnotInShr hnotAbs
    let A₀_empty : RegionAbs := { absId := absId₀, regions := regions₀, vals := [] }
    have hstep_r₁ : StateRel Ω_r (Ω_r.pushAbs A₀_empty) :=
      StateRel.le_intro_empty_abs hfreshAbs₀_r
    have hstep_r₂ := StateRel.le_fresh_mutLoan_toAbs (regions := regions₁)
      ((State.lookup_pushAbs_of_not_insideAbs hnotAbs A₀_empty).trans hlook_r)
      hnotInShr hnotAbs hnoBorBot htoAbs (hfreshLoan_r.pushAbs rfl)
      (State.update_pushAbs_of_not_insideAbs hnotAbs hupd_r A₀_empty)
      (State.FreshAbsId.pushAbs hfreshAbs₁_r hneAbs) hsize hty
    exact ⟨StateRel.trans hstep_l₁
             (StateRel.le_intro_empty_abs (State.FreshAbsId.pushAbs (State.FreshAbsId.of_update_not_insideAbs hnotAbs hupd_l hfreshAbs₁_l) hneAbs)),
           StateRel.trans hstep_r₁ hstep_r₂⟩

  | @mutLoanRight Ω_l Ω_r h v ℓ₀ ℓ₁ τ As absId₀ absId₁ regions₀ regions₁
      hnoBorBot htoAbs hfreshLoan_l hfreshLoan_r hfreshAbs₀_l hfreshAbs₀_r
      hfreshAbs₁_l hfreshAbs₁_r hneAbs hsize hty hnotInShr =>
    simp only [List.map_cons, List.map_nil, State.pushAbsList_cons, State.pushAbsList_nil,
      MarkedRegionAbs.projMarked, List.filterMap_cons, List.filterMap_nil,
      MarkedVal.projMarked_left_left, MarkedVal.projMarked_right_left,
      MarkedVal.projMarked_left_right, MarkedVal.projMarked_right_right,
      MarkedRegionAbs.filterMap_projMarked_left_map_left,
      MarkedRegionAbs.filterMap_projMarked_right_map_left]
    have hstep_l₁ := StateRel.le_fresh_mutLoan_toAbs (regions := regions₀)
      hlook_l hnotInShr hnotAbs hnoBorBot htoAbs hfreshLoan_l hupd_l hfreshAbs₀_l hsize hty
    let A₀_empty : RegionAbs := { absId := absId₀, regions := regions₀, vals := [] }
    have hstep_r₁ : StateRel Ω_r (Ω_r.pushAbs A₀_empty) :=
      StateRel.le_intro_empty_abs hfreshAbs₀_r
    obtain ⟨u_r, hfreshAnon_r⟩ := (Ω'_r.pushAbs A₀_empty).exists_fresh_unnamed
    have hstep_r₂ := StateRel.le_reborrow_mutLoan_abs (regions := regions₁)
      ((State.lookup_pushAbs_of_not_insideAbs hnotAbs A₀_empty).trans hlook_r)
      (hfreshLoan_r.pushAbs rfl)
      (State.update_pushAbs_of_not_insideAbs hnotAbs hupd_r A₀_empty)
      hfreshAnon_r
      (State.FreshAbsId.pushAbs (State.FreshAbsId.of_update_not_insideAbs hnotAbs hupd_r hfreshAbs₁_r) hneAbs)
      hnotInShr hnotAbs
    exact ⟨StateRel.trans hstep_l₁
             (StateRel.le_intro_empty_abs (State.FreshAbsId.pushAbs (State.FreshAbsId.of_update_not_insideAbs hnotAbs hupd_l hfreshAbs₁_l) hneAbs)),
           StateRel.trans hstep_r₁ hstep_r₂⟩

  | @sharedLoanLeft Ω_l Ω_r Ω_r₀ h ℓ ℓ' v₀ v₁ v₂ As _ _ hfreshLoan_r hupd_r_init _ hnotLoanShr hnotStepShr ih =>
    have hupd_r₀ : Ω_r₀.update h v₂ = some Ω'_r := by rwa [State.update_idem hupd_r_init]
    obtain ⟨ih_l, ih_r⟩ := ih hnotAbs hlook_l (State.lookup_of_update hupd_r_init) hupd_l hupd_r₀
    exact ⟨ih_l, StateRel.trans (StateRel.freshSharedLoan hlook_r hfreshLoan_r hupd_r_init hnotLoanShr
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) hnotStepShr) ih_r⟩

  | @sharedLoanRight Ω_l Ω_r Ω_l₀ h ℓ ℓ' v₀ v₁ v₂ As _ _ hfreshLoan_l hupd_l_init _ hnotLoanShr hnotStepShr ih =>
    have hupd_l₀ : Ω_l₀.update h v₂ = some Ω'_l := by rwa [State.update_idem hupd_l_init]
    obtain ⟨ih_l, ih_r⟩ := ih hnotAbs (State.lookup_of_update hupd_l_init) hlook_r hupd_l₀ hupd_r
    exact ⟨StateRel.trans (StateRel.freshSharedLoan hlook_l hfreshLoan_l hupd_l_init hnotLoanShr
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) hnotStepShr) ih_l, ih_r⟩

  | @pair Ω_l Ω_r Ω'_l₀ Ω'_r₀ h v₀ v₁ v₂ w₀ w₁ w₂ As₀ As₁
      _ hupd_l₀ hupd_r₀ _ ih_fst ih_snd =>
    obtain ⟨hstep_l₁, hstep_r₁⟩ := ih_fst hnotAbs
      (by simp [State.lookup, hlook_l]) (by simp [State.lookup, hlook_r]) hupd_l₀ hupd_r₀
    have hupd_l₀_eq : Ω_l.update h (.pair v₂ w₀) = some Ω'_l₀ := by simpa [State.update, hlook_l] using hupd_l₀
    have hupd_r₀_eq : Ω_r.update h (.pair v₂ w₁) = some Ω'_r₀ := by simpa [State.update, hlook_r] using hupd_r₀
    let As₀_l := As₀.map (MarkedRegionAbs.projMarked .left)
    let As₀_r := As₀.map (MarkedRegionAbs.projMarked .right)
    have hlook_l₀ : (Ω'_l₀.pushAbsList As₀_l).lookup h = some (.pair v₂ w₀) := by
      rw [State.lookup_pushAbsList_of_not_insideAbs hnotAbs, State.lookup_of_update hupd_l₀_eq]
    have hlook_r₀ : (Ω'_r₀.pushAbsList As₀_r).lookup h = some (.pair v₂ w₁) := by
      rw [State.lookup_pushAbsList_of_not_insideAbs hnotAbs, State.lookup_of_update hupd_r₀_eq]
    have hupd_snd_l : (Ω'_l₀.pushAbsList As₀_l).update (h.step .snd) w₂ = some (Ω'_l.pushAbsList As₀_l) := by
      simp only [State.update, hlook_l₀]
      apply State.update_pushAbsList_of_not_insideAbs hnotAbs _ As₀_l
      rwa [State.update_idem hupd_l₀_eq]
    have hupd_snd_r : (Ω'_r₀.pushAbsList As₀_r).update (h.step .snd) w₂ = some (Ω'_r.pushAbsList As₀_r) := by
      simp only [State.update, hlook_r₀]
      apply State.update_pushAbsList_of_not_insideAbs hnotAbs _ As₀_r
      rwa [State.update_idem hupd_r₀_eq]
    obtain ⟨hstep_l₂, hstep_r₂⟩ := ih_snd hnotAbs
      (by simp [State.lookup, As₀_l, hlook_l₀]) (by simp [State.lookup, As₀_r, hlook_r₀]) hupd_snd_l hupd_snd_r
    simp only [List.map_append, State.pushAbsList_append]
    exact ⟨StateRel.trans hstep_l₁ hstep_l₂, StateRel.trans hstep_r₁ hstep_r₂⟩

  | sumLeft h _ ih =>
    exact ih hnotAbs (by simp [State.lookup, hlook_l]) (by simp [State.lookup, hlook_r])
      (by simpa [State.update, hlook_l] using hupd_l) (by simpa [State.update, hlook_r] using hupd_r)

  | sumRight h _ ih =>
    exact ih hnotAbs (by simp [State.lookup, hlook_l]) (by simp [State.lookup, hlook_r])
      (by simpa [State.update, hlook_l] using hupd_l) (by simpa [State.update, hlook_r] using hupd_r)

  | sameMutBorrow h _ _ _ ih =>
    exact ih hnotAbs (by simp [State.lookup, hlook_l]) (by simp [State.lookup, hlook_r])
      (by simpa [State.update, hlook_l] using hupd_l) (by simpa [State.update, hlook_r] using hupd_r)

  | sameSharedLoan h _ _ _ ih =>
    exact ih hnotAbs (by simp [State.lookup, hlook_l]) (by simp [State.lookup, hlook_r])
      (by simpa [State.update, hlook_l] using hupd_l) (by simpa [State.update, hlook_r] using hupd_r)

  | @mutBorrowsPrecise Ω_l Ω_r Ω'_l₀ Ω'_r₀ h ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ v₀ v₁ v₂ τ absId₀ absId₁ regions₀ regions₁ As
      _ _ _ hupd_l₀ hupd_r₀ hfreshLoan₂_l hfreshLoan₃_r hfreshLoan₄_l hfreshLoan₄_r
      hneLoan_l hneLoan_r hfreshAbs₀_l hfreshAbs₀_r hfreshAbs₁_l hfreshAbs₁_r hneAbs hsize ih =>
    obtain ⟨ih_l, ih_r⟩ := ih hnotAbs
      (by simp [State.lookup, hlook_l]) (by simp [State.lookup, hlook_r]) hupd_l₀ hupd_r₀
    simp only [List.map_append, List.map_cons, List.map_nil, State.pushAbsList_append,
      State.pushAbsList_cons, State.pushAbsList_nil, MarkedRegionAbs.projMarked,
      List.filterMap_cons, List.filterMap_nil, MarkedVal.projMarked_left_left,
      MarkedVal.projMarked_right_left, MarkedVal.projMarked_left_right,
      MarkedVal.projMarked_right_right, MarkedVal.projMarked_unmarked]
    exact ⟨reborrow_mutBorrow_precise_after_sub hnotAbs hlook_l hupd_l₀ hupd_l ih_l
             hfreshLoan₂_l hfreshLoan₄_l hneLoan_l hfreshAbs₀_l hfreshAbs₁_l hneAbs hsize,
           reborrow_mutBorrow_precise_after_sub hnotAbs hlook_r hupd_r₀ hupd_r ih_r
             hfreshLoan₃_r hfreshLoan₄_r hneLoan_r hfreshAbs₀_r hfreshAbs₁_r hneAbs hsize⟩

  | @sharedBorrowsPrecise Ω_l Ω_r h h_loan₀_l h_loan₁_l h_loan₀_r h_loan₁_r ℓ₀ ℓ₁ ℓ₂
      v₀_l v₁_l v₀_r v₁_r σ τ absId₀ absId₁ regions₀ regions₁
      hloan₀_l hloan₁_l hloan₀_r hloan₁_r hplain₀ hplain₁
      hfreshLoan_l hfreshLoan_r hfreshSym_l hfreshSym_r
      hfreshAbs₀_l hfreshAbs₀_r hfreshAbs₁_l hfreshAbs₁_r hneAbs hsize₀ hsize₁ hty₀ hty₁
      huniq_loan₀_l huniq_loan₁_r =>
    simp only [List.map_cons, List.map_nil, State.pushAbsList_cons, State.pushAbsList_nil,
      MarkedRegionAbs.projMarked, List.filterMap_cons, List.filterMap_nil,
      MarkedVal.projMarked_left_left, MarkedVal.projMarked_right_left,
      MarkedVal.projMarked_left_right, MarkedVal.projMarked_right_right,
      MarkedVal.projMarked_unmarked]
    exact ⟨sharedBorrowsPrecise_side hnotAbs hlook_l hupd_l hloan₀_l hloan₁_l hplain₀
             hfreshLoan_l hfreshSym_l hfreshAbs₀_l hfreshAbs₁_l hneAbs hsize₀ hty₀ huniq_loan₀_l,
           sharedBorrowsPrecise_side hnotAbs hlook_r hupd_r hloan₁_r hloan₀_r hplain₁
             hfreshLoan_r hfreshSym_r hfreshAbs₀_r hfreshAbs₁_r hneAbs hsize₁ hty₁ huniq_loan₁_r⟩

alias join_values_le := JoinVal.preserves_rel

/-! ## 5. Environment/State Join (`JoinState`, Figure 46) and Lemma E.2 (`join_states_le`, page 84) -/

/-- Environment/state join judgment `⊢ Ω_l ⊔ Ω_r ⇝ Ω_j` (Figure 46, page 81 of arXiv:2404.02680).
    Joins two `LLBC#` states `Ω_l` and `Ω_r` into a marked state `Ω_j : MarkedState` by
    iteratively joining matching environment bindings and lifting unilateral region abstractions. -/
inductive JoinState : State → State → MarkedState → Prop where
  /-- Base case: `Ω_l` and `Ω_r` match the left and right projections of `Ω_j`. -/
  | refl (Ω_l Ω_r : State) (Ω_j : MarkedState)
      (h_l : Ω_j.projMarked .left = Ω_l)
      (h_r : Ω_j.projMarked .right = Ω_r) :
      JoinState Ω_l Ω_r Ω_j

  /-- `Join-Env` (Figure 46):
      `Ω_l(id) = v₀`, `Ω_r(id) = v₁`, `JoinVal Ω_l Ω_r (.id id) v₀ v₁ v₂ As`, and
      `JoinState ((Ω_l[id ↦ v₂]).pushAbsList As_l) ((Ω_r[id ↦ v₂]).pushAbsList As_r) Ω_j`
      implies `JoinState Ω_l Ω_r Ω_j`. -/
  | joinEnv {Ω_l Ω_r : State} {Ω_j : MarkedState} (id : Ident) {v₀ v₁ v₂ : Val}
      {As : List MarkedRegionAbs}
      (hlook_l : Ω_l id = some v₀)
      (hlook_r : Ω_r id = some v₁)
      (hjoin : JoinVal Ω_l Ω_r (.id id) v₀ v₁ v₂ As)
      (hrest : JoinState
        ((Ω_l.set id v₂).pushAbsList (As.map (MarkedRegionAbs.projMarked .left)))
        ((Ω_r.set id v₂).pushAbsList (As.map (MarkedRegionAbs.projMarked .right)))
        Ω_j) :
      JoinState Ω_l Ω_r Ω_j

  /-- Introduce a fresh empty region abstraction on the right to match an abstraction on the left. -/
  | introAbsRight {Ω_l Ω_r : State} {Ω_j : MarkedState} (absId : AbsId) (regions : List RegionVar)
      (hfresh_r : Ω_r.FreshAbsId absId)
      (hrest : JoinState Ω_l (Ω_r.pushAbs { absId := absId, regions := regions, vals := [] }) Ω_j) :
      JoinState Ω_l Ω_r Ω_j

  /-- Introduce a fresh empty region abstraction on the left to match an abstraction on the right. -/
  | introAbsLeft {Ω_l Ω_r : State} {Ω_j : MarkedState} (absId : AbsId) (regions : List RegionVar)
      (hfresh_l : Ω_l.FreshAbsId absId)
      (hrest : JoinState (Ω_l.pushAbs { absId := absId, regions := regions, vals := [] }) Ω_r Ω_j) :
      JoinState Ω_l Ω_r Ω_j

/-- **Lemma E.2 (`JoinState.preserves_rel` / `join_states_le`, Appendix E.2, page 84 of arXiv:2404.02680)**:
    If `⊢ Ω_l ⊔ Ω_r ⇝ Ω_j` (`JoinState Ω_l Ω_r Ω_j`), then:
    - `StateRel Ω_l (Ω_j.projMarked .left)` (`Ω_l ≤ proj_marked l Ω_j`)
    - `StateRel Ω_r (Ω_j.projMarked .right)` (`Ω_r ≤ proj_marked r Ω_j`). -/
theorem JoinState.preserves_rel {Ω_l Ω_r : State} {Ω_j : MarkedState}
    (hjoin : JoinState Ω_l Ω_r Ω_j) :
    StateRel Ω_l (Ω_j.projMarked .left) ∧ StateRel Ω_r (Ω_j.projMarked .right) := by
  induction hjoin with
  | refl Ω_l Ω_r Ω_j h_l h_r =>
    rw [h_l, h_r]
    exact ⟨StateRel.refl Ω_l, StateRel.refl Ω_r⟩
  | joinEnv id hlook_l hlook_r hval _ ih =>
    have hstep := hval.preserves_rel rfl hlook_l hlook_r rfl rfl
    exact ⟨StateRel.trans hstep.1 ih.1, StateRel.trans hstep.2 ih.2⟩
  | introAbsRight absId regions hfresh_r _ ih =>
    exact ⟨ih.1, StateRel.trans (StateRel.le_intro_empty_abs hfresh_r) ih.2⟩
  | introAbsLeft absId regions hfresh_l _ ih =>
    exact ⟨StateRel.trans (StateRel.le_intro_empty_abs hfresh_l) ih.1, ih.2⟩

alias join_states_le := JoinState.preserves_rel

/-! ## 6. Marked Region Abstraction Merge (`MergeMarkedAbs`) and Lemma E.3 (`collapse_merge_abs_le`, page 84) -/

/-- Directional merge of marked region abstractions `⊢ A₀ ⋈ A₁ = A` (Appendix E.2, Lemma E.3, page 84):
    extends `MergeAbs` to marked region abstractions where a loan and borrow with the same
    optional marker `mark : Option JoinSide` (both unmarked, both `.left`, or both `.right`) cancel. -/
inductive MergeMarkedAbs : MarkedRegionAbs → MarkedRegionAbs → MarkedRegionAbs → Prop where
  /-- `MergeMarkedAbs-Union`: `⊢ A₀ ⋈ A₁ = A₀ ∪ A₁`. -/
  | union (A₀ A₁ : MarkedRegionAbs) (absId : AbsId) :
      MergeMarkedAbs A₀ A₁
        { absId := absId
          regions := A₀.regions ++ A₁.regions
          vals := A₀.vals ++ A₁.vals }

  /-- `MergeMarkedAbs-Mut`: cancels `{ mark := mark, val := loan^m ℓ }` in `A₀` with
      `{ mark := mark, val := borrow^m ℓ _ }` in `A₁` carrying the same marker `mark`. -/
  | mutCancel {A₀ A₁ A : MarkedRegionAbs} (mark : Option JoinSide)
      {ℓ : Loan} {τ : Ty} {pre₀ suf₀ pre₁ suf₁ : List MarkedVal}
      (hvals₀ : A₀.vals = pre₀ ++ [{ mark := mark, val := .loanMut ℓ τ }] ++ suf₀)
      (hvals₁ : A₁.vals = pre₁ ++ [{ mark := mark, val := .borrowMut ℓ (.ignored τ) }] ++ suf₁)
      (hmerge : MergeMarkedAbs { A₀ with vals := pre₀ ++ suf₀ } { A₁ with vals := pre₁ ++ suf₁ } A) :
      MergeMarkedAbs A₀ A₁ A

  /-- `MergeMarkedAbs-Shared`: cancels `{ mark := mark, val := borrow^s ℓ }` in `A₁` against
      `{ mark := mark, val := loan^s ℓ v }` in `A₀` carrying the same marker `mark`. -/
  | sharedCancel {A₀ A₁ A : MarkedRegionAbs} (mark : Option JoinSide)
      {ℓ : Loan} {v : Val} {pre₁ suf₁ : List MarkedVal}
      (hloan : ({ mark := mark, val := .loanShr ℓ v } : MarkedVal) ∈ A₀.vals)
      (hvals₁ : A₁.vals = pre₁ ++ [{ mark := mark, val := .borrowShr ℓ }] ++ suf₁)
      (hmerge : MergeMarkedAbs A₀ { A₁ with vals := pre₁ ++ suf₁ } A) :
      MergeMarkedAbs A₀ A₁ A

/-- Whether branch `m` retains a value carrying optional marker `mark`. -/
def JoinSide.keepsMark (m : JoinSide) : Option JoinSide → Bool
  | none => Bool.true
  | some m' => m' == m

/-- Join two optional branch markers (`m₀ ⊔ m₁`, matching `join_pm` in Aeneas's
    `abs_simplify_duplicated_borrows`): `m₀ ⊔ m₁ = m₀` if `m₀ = m₁`, and `none` (unmarked) if `m₀ ≠ m₁`. -/
def joinMark (m₀ m₁ : Option JoinSide) : Option JoinSide :=
  if m₀ == m₁ then m₀ else none

@[simp]
theorem JoinSide.keepsMark_joinMark (s : JoinSide) (m₀ m₁ : Option JoinSide) :
    s.keepsMark (joinMark m₀ m₁) = (s.keepsMark m₀ || s.keepsMark m₁) := by
  rcases m₀ with _ | (_ | _) <;> rcases m₁ with _ | (_ | _) <;> cases s <;> rfl

private theorem MarkedVal.projMarked_eq_if_keepsMark (m : JoinSide) (mark : Option JoinSide) (v : Val) :
    (MarkedVal.mk mark v).projMarked m = if m.keepsMark mark then some v else none := by
  cases mark <;> rfl

private theorem MarkedRegionAbs.projMarked_eq_of_keepsMark_false {A : MarkedRegionAbs}
    {m : JoinSide} {mark : Option JoinSide} {v : Val} {pre suf : List MarkedVal}
    (hvals : A.vals = pre ++ [{ mark := mark, val := v }] ++ suf)
    (hkeep : m.keepsMark mark = Bool.false) :
    A.projMarked m = ({ A with vals := pre ++ suf }).projMarked m := by
  simp [MarkedRegionAbs.projMarked, hvals, List.filterMap_append,
    MarkedVal.projMarked_eq_if_keepsMark, hkeep]

private theorem MarkedRegionAbs.projMarked_vals_of_keepsMark_true {A : MarkedRegionAbs}
    {m : JoinSide} {mark : Option JoinSide} {v : Val} {pre suf : List MarkedVal}
    (hvals : A.vals = pre ++ [{ mark := mark, val := v }] ++ suf)
    (hkeep : m.keepsMark mark = Bool.true) :
    (A.projMarked m).vals =
      pre.filterMap (MarkedVal.projMarked m) ++ [v] ++ suf.filterMap (MarkedVal.projMarked m) := by
  simp [MarkedRegionAbs.projMarked, hvals, List.filterMap_append,
    MarkedVal.projMarked_eq_if_keepsMark, hkeep]

/-- **Lemma E.3 (`MergeMarkedAbs.projMarked` / `collapse_merge_abs_le`, Appendix E.2, page 84 of arXiv:2404.02680)**:
    If `⊢ A₀ ⋈ A₁ = A₂` (`MergeMarkedAbs A₀ A₁ A₂`), then for both projections `m ∈ {.left, .right}`,
    `⊢ proj_marked m A₀ ⋈ proj_marked m A₁ = proj_marked m A₂`
    (`MergeAbs (A₀.projMarked m) (A₁.projMarked m) (A₂.projMarked m)`). -/
theorem MergeMarkedAbs.projMarked {A₀ A₁ A₂ : MarkedRegionAbs}
    (hmerge : MergeMarkedAbs A₀ A₁ A₂) (m : JoinSide) :
    MergeAbs (A₀.projMarked m) (A₁.projMarked m) (A₂.projMarked m) := by
  induction hmerge with
  | union A₀ A₁ absId =>
    simpa [MarkedRegionAbs.projMarked, List.filterMap_append] using
      MergeAbs.union (A₀.projMarked m) (A₁.projMarked m) absId
  | @mutCancel A₀ A₁ A mark ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    cases hkeep : m.keepsMark mark with
    | false =>
      rwa [MarkedRegionAbs.projMarked_eq_of_keepsMark_false hvals₀ hkeep,
           MarkedRegionAbs.projMarked_eq_of_keepsMark_false hvals₁ hkeep]
    | true =>
      exact MergeAbs.mutCancel
        (MarkedRegionAbs.projMarked_vals_of_keepsMark_true hvals₀ hkeep)
        (MarkedRegionAbs.projMarked_vals_of_keepsMark_true hvals₁ hkeep)
        (by simpa [MarkedRegionAbs.projMarked, List.filterMap_append] using ih)
  | @sharedCancel A₀ A₁ A mark ℓ v pre₁ suf₁ hloan hvals₁ _ ih =>
    cases hkeep : m.keepsMark mark with
    | false =>
      rwa [MarkedRegionAbs.projMarked_eq_of_keepsMark_false hvals₁ hkeep]
    | true =>
      have hloan' : .loanShr ℓ v ∈ (A₀.projMarked m).vals :=
        List.mem_filterMap.mpr ⟨{ mark := mark, val := .loanShr ℓ v }, hloan, by
          simp [MarkedVal.projMarked_eq_if_keepsMark, hkeep]⟩
      exact MergeAbs.sharedCancel hloan'
        (MarkedRegionAbs.projMarked_vals_of_keepsMark_true hvals₁ hkeep)
        (by simpa [MarkedRegionAbs.projMarked, List.filterMap_append] using ih)

alias collapse_merge_abs_le := MergeMarkedAbs.projMarked

/-! ## 7. State Collapse (`Collapse`, `CollapseStar`, Figure 48) and Lemma E.4 (`collapse_le`, page 85) -/

/-- Single collapse step `Ω ⇝ Ω'` on a `MarkedState` (Figure 48, page 25 & page 82 of arXiv:2404.02680). -/
inductive Collapse : MarkedState → MarkedState → Prop where
  /-- `Collapse-DupMutBorrow` (Figure 48):
      `A (borrow^m ℓ _)^l (borrow^m ℓ _)^r ⇝ A (borrow^m ℓ _)`. -/
  | dupMutBorrow {Ω : MarkedState} {A : MarkedRegionAbs} {ℓ : Loan} {τ : Ty}
      {mv₀ mv₁ : MarkedVal} {pre mid suf : List MarkedVal}
      (hA : Ω.findAbs? A.absId = some A)
      (hmarks :
        (mv₀ = MarkedVal.left (.borrowMut ℓ (.ignored τ)) ∧
         mv₁ = MarkedVal.right (.borrowMut ℓ (.ignored τ))) ∨
        (mv₀ = MarkedVal.right (.borrowMut ℓ (.ignored τ)) ∧
         mv₁ = MarkedVal.left (.borrowMut ℓ (.ignored τ))))
      (hvals : A.vals = pre ++ [mv₀] ++ mid ++ [mv₁] ++ suf)
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
      Collapse Ω
        (Ω.updateAbsVals A.absId
          (pre ++ [MarkedVal.unmarked (.borrowMut ℓ (.ignored τ))] ++ mid ++ suf))

  /-- `Collapse-DupMutLoan` (Figure 48):
      `A (loan^m ℓ)^l (loan^m ℓ)^r ⇝ A (loan^m ℓ)`. -/
  | dupMutLoan {Ω : MarkedState} {A : MarkedRegionAbs} {ℓ : Loan} {τ : Ty}
      {mv₀ mv₁ : MarkedVal} {pre mid suf : List MarkedVal}
      (hA : Ω.findAbs? A.absId = some A)
      (hmarks :
        (mv₀ = MarkedVal.left (.loanMut ℓ τ) ∧ mv₁ = MarkedVal.right (.loanMut ℓ τ)) ∨
        (mv₀ = MarkedVal.right (.loanMut ℓ τ) ∧ mv₁ = MarkedVal.left (.loanMut ℓ τ)))
      (hvals : A.vals = pre ++ [mv₀] ++ mid ++ [mv₁] ++ suf)
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
      Collapse Ω
        (Ω.updateAbsVals A.absId
          (pre ++ [MarkedVal.unmarked (.loanMut ℓ τ)] ++ mid ++ suf))

  /-- `Collapse-DupSharedBorrow` (Figure 48, unified shared-borrow deduplication, Fix 1):
      `A ({ mark := m₀, val := borrow^s ℓ }) ({ mark := m₁, val := borrow^s ℓ }) ⇝
       A ({ mark := joinMark m₀ m₁, val := borrow^s ℓ })`
      when every projection `s` retaining both borrows (`s.keepsMark m₀ && s.keepsMark m₁`)
      contains a backing shared loan `loan^s ℓ _`. -/
  | dupSharedBorrow {Ω : MarkedState} {A : MarkedRegionAbs} (m₀ m₁ : Option JoinSide) {ℓ : Loan}
      {pre mid suf : List MarkedVal}
      (hA : Ω.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [{ mark := m₀, val := .borrowShr ℓ }] ++ mid ++
        [{ mark := m₁, val := .borrowShr ℓ }] ++ suf)
      (hloan : ∀ s : JoinSide, s.keepsMark m₀ = Bool.true → s.keepsMark m₁ = Bool.true →
        ∃ h_loan v_loan, (Ω.projMarked s).lookup h_loan = some (.loanShr ℓ v_loan) := by
          intro s h₀ h₁; cases s <;> simp [JoinSide.keepsMark] at h₀ h₁)
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
      Collapse Ω
        (Ω.updateAbsVals A.absId
          (pre ++ [{ mark := joinMark m₀ m₁, val := .borrowShr ℓ }] ++ mid ++ suf))

  /-- `Collapse-DupSharedLoan-Same`:
      `A (loan^s ℓ v)^l (loan^s ℓ v)^r ⇝ A (loan^s ℓ v)` when both branches have the same shared value `v`. -/
  | dupSharedLoanSame {Ω : MarkedState} {A : MarkedRegionAbs} {ℓ : Loan} {v : Val}
      {mv₀ mv₁ : MarkedVal} {pre mid suf : List MarkedVal}
      (hA : Ω.findAbs? A.absId = some A)
      (hmarks :
        (mv₀ = MarkedVal.left (.loanShr ℓ v) ∧ mv₁ = MarkedVal.right (.loanShr ℓ v)) ∨
        (mv₀ = MarkedVal.right (.loanShr ℓ v) ∧ mv₁ = MarkedVal.left (.loanShr ℓ v)))
      (hvals : A.vals = pre ++ [mv₀] ++ mid ++ [mv₁] ++ suf)
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
      Collapse Ω
        (Ω.updateAbsVals A.absId
          (pre ++ [MarkedVal.unmarked (.loanShr ℓ v)] ++ mid ++ suf))

  /-- `Collapse-DupSharedLoan` (Figure 48):
      `A (loan^s ℓ v₀)^l (loan^s ℓ v₁)^r ⇝ A (loan^s ℓ σ)` when `v₀, v₁` are plain and `σ` is fresh. -/
  | dupSharedLoanSym {Ω : MarkedState} {A : MarkedRegionAbs} {ℓ : Loan} {v₀ v₁ : Val}
      (σ : SymId) (τ : Ty) {mv₀ mv₁ : MarkedVal} {pre mid suf : List MarkedVal}
      (hA : Ω.findAbs? A.absId = some A)
      (hmarks :
        (mv₀ = MarkedVal.left (.loanShr ℓ v₀) ∧ mv₁ = MarkedVal.right (.loanShr ℓ v₁)) ∨
        (mv₀ = MarkedVal.right (.loanShr ℓ v₁) ∧ mv₁ = MarkedVal.left (.loanShr ℓ v₀)))
      (hvals : A.vals = pre ++ [mv₀] ++ mid ++ [mv₁] ++ suf)
      (hplain₀ : v₀.isPlainVal = Bool.true)
      (hplain₁ : v₁.isPlainVal = Bool.true)
      (hfresh_l : (Ω.projMarked .left).FreshSym σ)
      (hfresh_r : (Ω.projMarked .right).FreshSym σ)
      (hsize₀ : v₀.sizeof = τ.sizeof := by rfl)
      (hsize₁ : v₁.sizeof = τ.sizeof := by rfl)
      (hty₀ : v₀.ty = τ := by first | rfl | assumption)
      (hty₁ : v₁.ty = τ := by first | rfl | assumption)
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
      Collapse Ω
        (Ω.updateAbsVals A.absId
          (pre ++ [MarkedVal.unmarked (.loanShr ℓ (.sym σ τ))] ++ mid ++ suf))

  /-- `Collapse-MergeAbs` (Figure 48):
      `A₀, A₁ ⇝ A` when `⊢ A₀ ⋈ A₁ = A`. -/
  | mergeAbs {Ω : MarkedState} {A₀ A₁ A : MarkedRegionAbs}
      (hA₀ : Ω.findAbs? A₀.absId = some A₀)
      (hA₁ : Ω.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId)
      (hmerge : MergeMarkedAbs A₀ A₁ A)
      (huniq₀ : Ω.UniqueAbsAt A₀.absId := by first | trivial | decide)
      (huniq₁ : Ω.UniqueAbsAt A₁.absId := by first | trivial | decide)
      (hfreshAbs : ((Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId := by first | trivial | decide)
      (hnoDupShr : ∀ m ℓ,
        (A₁.projMarked m).containsBorrowShrRes ℓ = Bool.true →
        (A.projMarked m).containsBorrowShrRes ℓ = Bool.false →
          ¬ (((Ω.projMarked m).removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ :=
        by intro m; cases m <;> intro _ h₁ h₂ <;> rw [h₁] at * <;> cases h₂)
      (hnoDupMut : ∀ m ℓ,
        (A₀.projMarked m).containsLoanMut ℓ = Bool.true →
        (A.projMarked m).containsLoanMut ℓ = Bool.false →
          (((Ω.projMarked m).removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧
            (A.projMarked m).containsLoan ℓ = Bool.false :=
        by intro m; cases m <;> intro _ h₁ h₂ <;> rw [h₁] at * <;> cases h₂) :
      Collapse Ω (((Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)

  /-- `Collapse-ClearEmptyAbs`: removes an empty region abstraction `A {}` (`A.vals = []`). -/
  | clearEmptyAbs {Ω : MarkedState} {A : MarkedRegionAbs}
      (hA : Ω.findAbs? A.absId = some A)
      (hempty : A.vals = [])
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
      Collapse Ω (Ω.removeAbs A.absId)

  /-- `Collapse-Unmarked-SharedLoan` (missing rule in Figure 48, Fix 2):
      `A ({ mark := some side, val := borrow^s ℓ }) ⇝ A (borrow^s ℓ)`
      when `loan^s ℓ _` is live in both projections of `Ω` (e.g. an unmarked shared loan in `Ω`). -/
  | unmarkedSharedLoan {Ω : MarkedState} {A : MarkedRegionAbs} (side : JoinSide) {ℓ : Loan}
      {h_loan_l h_loan_r : Hole} {v_l v_r : Val} {pre suf : List MarkedVal}
      (hA : Ω.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [{ mark := some side, val := .borrowShr ℓ }] ++ suf)
      (hloan_l : (Ω.projMarked .left).lookup h_loan_l = some (.loanShr ℓ v_l))
      (hloan_r : (Ω.projMarked .right).lookup h_loan_r = some (.loanShr ℓ v_r))
      (hnodupAbs : (Ω.abs.map MarkedRegionAbs.absId).Nodup := by first | trivial | decide) :
      Collapse Ω
        (Ω.updateAbsVals A.absId
          (pre ++ [MarkedVal.unmarked (.borrowShr ℓ)] ++ suf))

  /-- `Collapse-Elim-SharedLoan` (missing rule in Figure 48, Fix 3):
      `A ({ mark := some side, val := loan^s ℓ v }) ⇝ A`
      when `no borrow^{s,r} ℓ ∈ proj_marked side Ω`, `no borrows, loans ∈ v`, and `ℓ` is fresh after removal. -/
  | elimSharedLoan {Ω : MarkedState} {A : MarkedRegionAbs} (side : JoinSide) {ℓ : Loan} {v : Val}
      {pre suf : List MarkedVal}
      (hA : Ω.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [{ mark := some side, val := .loanShr ℓ v }] ++ suf)
      (hv : v.hasNoLoansOrBorrows = Bool.true := by decide)
      (hnoBor : ¬ (Ω.projMarked side).containsBorrowShrRes ℓ :=
        by exact State.not_containsBorrowShrRes_of_hasBorrowShrRes_false (by decide))
      (hfreshLoan : ((Ω.updateAbsVals A.absId (pre ++ suf)).projMarked side).FreshLoan ℓ :=
        by exact State.freshLoan_of_hasLoan_false (by decide))
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
      Collapse Ω (Ω.updateAbsVals A.absId (pre ++ suf))

/-- Reflexive-transitive closure `Ω ⇝* Ω'` of `Collapse` (Section 5, Theorem 5.1). -/
inductive CollapseStar : MarkedState → MarkedState → Prop where
  | refl (Ω : MarkedState) : CollapseStar Ω Ω
  | step {Ω₀ Ω₁ Ω₂ : MarkedState} (h₁ : Collapse Ω₀ Ω₁) (h₂ : CollapseStar Ω₁ Ω₂) :
      CollapseStar Ω₀ Ω₂

namespace CollapseStar

theorem single {Ω₀ Ω₁ : MarkedState} (h : Collapse Ω₀ Ω₁) : CollapseStar Ω₀ Ω₁ :=
  .step h (.refl Ω₁)

theorem trans {Ω₀ Ω₁ Ω₂ : MarkedState} (h₁ : CollapseStar Ω₀ Ω₁) (h₂ : CollapseStar Ω₁ Ω₂) :
    CollapseStar Ω₀ Ω₂ := by
  induction h₁ with
  | refl _ => exact h₂
  | step s _ ih => exact .step s (ih h₂)

end CollapseStar

/-! ### Helper Lemmas for Lemma E.4 (`Collapse.preserves_rel`) -/

private theorem perm_append_singleton {α : Type} (v : α) (xs : List α) :
    (xs ++ [v]).Perm (v :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl [v]
  | cons x xs ih => exact (ih.cons x).trans (List.Perm.swap v x xs)

private theorem perm_mid_singleton (v : Val) (pre mid suf : List Val) :
    (pre ++ (mid ++ v :: suf)).Perm (pre ++ v :: (mid ++ suf)) := by
  simpa [List.append_assoc] using ((perm_append_singleton v mid).append_left pre).append_right suf

private theorem collapse_dup_preserves_rel {Ω : MarkedState} {A : MarkedRegionAbs} {v : Val}
    {mv₀ mv₁ : MarkedVal} {pre mid suf : List MarkedVal}
    (hA : Ω.findAbs? A.absId = some A)
    (hmarks :
      (mv₀ = MarkedVal.left v ∧ mv₁ = MarkedVal.right v) ∨
      (mv₀ = MarkedVal.right v ∧ mv₁ = MarkedVal.left v))
    (hvals : A.vals = pre ++ [mv₀] ++ mid ++ [mv₁] ++ suf)
    (huniq : Ω.UniqueAbsAt A.absId)
    (m : JoinSide) :
    StateRel (Ω.projMarked m)
      ((Ω.updateAbsVals A.absId (pre ++ [MarkedVal.unmarked v] ++ mid ++ suf)).projMarked m) := by
  rw [MarkedState.projMarked_updateAbsVals]
  have hfind_m : (Ω.projMarked m).findAbs? (A.projMarked m).absId = some (A.projMarked m) := by
    simp [MarkedState.findAbs?_projMarked, hA]
  refine StateRel.absPerm hfind_m ?_ ((MarkedState.uniqueAbsAt_projMarked m Ω A.absId).mpr huniq)
  have h₂ : (pre ++ [MarkedVal.unmarked v] ++ mid ++ suf).filterMap (MarkedVal.projMarked m) =
      pre.filterMap (MarkedVal.projMarked m) ++ (v :: mid.filterMap (MarkedVal.projMarked m)) ++
      suf.filterMap (MarkedVal.projMarked m) := by
    simp [List.filterMap_append, List.append_assoc]
  rw [h₂]
  rcases hmarks with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases m <;>
    simp only [MarkedRegionAbs.projMarked, hvals, List.filterMap_append, List.filterMap_cons,
      MarkedVal.projMarked_left_left, MarkedVal.projMarked_right_left,
      MarkedVal.projMarked_left_right, MarkedVal.projMarked_right_right,
      List.append_assoc, List.cons_append, List.nil_append]
  · exact List.Perm.refl _
  · exact perm_mid_singleton v _ _ _
  · exact perm_mid_singleton v _ _ _
  · exact List.Perm.refl _

private theorem getElem?_append_cons (pre suf : List Val) (x : Val) :
    (pre ++ (x :: suf))[pre.length]? = some x := by
  induction pre <;> simp [*]

private theorem set_append_cons (pre suf : List Val) (x y : Val) :
    (pre ++ (x :: suf)).set pre.length y = pre ++ (y :: suf) := by
  induction pre <;> simp [*]

private theorem length_lt_append_cons (pre suf : List Val) (x : Val) :
    pre.length < (pre ++ (x :: suf)).length := by simp

private theorem toSymbolic_in_abs {Ω : State} {A : RegionAbs} {ℓ : Loan} {v : Val}
    {σ : SymId} {τ : Ty} {pre_m suf_m : List Val}
    (hfind : Ω.findAbs? A.absId = some A)
    (hvals : A.vals = pre_m ++ (.loanShr ℓ v :: suf_m))
    (hplain : v.isPlainVal = Bool.true)
    (hfresh : Ω.FreshSym σ)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hty : v.ty = τ := by first | rfl | assumption) :
    StateRel Ω (Ω.updateAbsVals A.absId (pre_m ++ (.loanShr ℓ (.sym σ τ) :: suf_m))) :=
  StateRel.toSymbolic
    (h := .step (.abs A.absId pre_m.length) .loanShr)
    (by simp only [State.lookup, hfind, hvals, getElem?_append_cons])
    hplain hfresh
    (by simp only [State.update, State.lookup, hfind, hvals,
          getElem?_append_cons, length_lt_append_cons, ↓reduceIte, set_append_cons])
    hsize hty
    (by simpa [Hole.UniqueAbsIn, Hole.absId?] using huniq)

private theorem updateAbsVals_idem (Ω : State) (absId : AbsId) (vs₁ vs₂ : List Val) :
    (Ω.updateAbsVals absId vs₁).updateAbsVals absId vs₂ = Ω.updateAbsVals absId vs₂ := by
  simp only [State.updateAbsVals, State.mk.injEq, true_and, List.map_map]
  apply List.map_congr_left
  intro B _
  simp only [Function.comp_apply]
  by_cases h : B.absId == absId <;> simp [h]

private theorem findAbs?_updateAbsVals_self {Ω : State} {A : RegionAbs}
    (hfind : Ω.findAbs? A.absId = some A) (vs : List Val) :
    (Ω.updateAbsVals A.absId vs).findAbs? A.absId = some { A with vals := vs } := by
  rcases Ω with ⟨env, As⟩
  simp only [State.findAbs?, State.updateAbsVals] at hfind ⊢
  induction As with
  | nil => simp at hfind
  | cons B Bs ih =>
    simp only [List.find?_cons, List.map_cons] at hfind ⊢
    by_cases h : B.absId == A.absId
    · simp only [h, Option.some.injEq] at hfind
      subst hfind
      simp
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hfind ⊢
      exact ih hfind

private theorem uniqueAbsAt_updateAbsVals {Ω : State} {absId : AbsId}
    (huniq : Ω.UniqueAbsAt absId) (vs : List Val) :
    (Ω.updateAbsVals absId vs).UniqueAbsAt absId := by
  simp only [State.UniqueAbsAt, State.updateAbsVals, List.countP_map] at huniq ⊢
  have hcongr :
      ((fun B : RegionAbs => B.absId == absId) ∘
        fun B : RegionAbs => if B.absId == absId then { B with vals := vs } else B) =
      (fun B : RegionAbs => B.absId == absId) := by
    funext B
    simp only [Function.comp_apply]
    by_cases h : B.absId == absId <;> simp [h]
  rwa [hcongr]

private theorem map_update_eq_self_of_countP_zero {As : List RegionAbs} {absId : AbsId} {vs : List Val}
    (hzero : As.countP (fun B => B.absId == absId) = 0) :
    As.map (fun B => if B.absId == absId then { B with vals := vs } else B) = As := by
  induction As with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.countP_cons] at hzero
    by_cases h : B.absId == absId
    · simp [h] at hzero
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hzero
      simp only [List.map_cons, h, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (List.cons B) (ih hzero)

private theorem updateAbsVals_self_of_uniqueAbsAt {Ω : State} {A : RegionAbs}
    (hfind : Ω.findAbs? A.absId = some A)
    (huniq : Ω.UniqueAbsAt A.absId) :
    Ω.updateAbsVals A.absId A.vals = Ω := by
  rcases Ω with ⟨env, As⟩
  simp only [State.findAbs?, State.UniqueAbsAt, State.updateAbsVals, State.mk.injEq, true_and] at hfind huniq ⊢
  induction As with
  | nil => simp at hfind
  | cons B Bs ih =>
    simp only [List.find?_cons, List.countP_cons, List.map_cons] at hfind huniq ⊢
    by_cases h : B.absId == A.absId
    · simp only [h, Option.some.injEq, ↓reduceIte] at hfind huniq ⊢
      subst hfind
      have hzero : Bs.countP (fun C => C.absId == B.absId) = 0 := by omega
      exact congrArg (List.cons B) (map_update_eq_self_of_countP_zero hzero)
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hfind huniq ⊢
      exact congrArg (List.cons B) (ih hfind huniq)

private theorem uniqueAbsAt_of_nodup_absId {Ω : State}
    (hnodup : (Ω.abs.map RegionAbs.absId).Nodup) (absId : AbsId) :
    Ω.UniqueAbsAt absId := by
  rcases Ω with ⟨env, As⟩
  simp only [State.UniqueAbsAt] at hnodup ⊢
  induction As with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    simp only [List.countP_cons]
    by_cases h : B.absId == absId
    · have hId : B.absId = absId := eq_of_beq h
      subst hId
      have hzero : Bs.countP (fun C => C.absId == B.absId) = 0 := by
        rw [List.countP_eq_zero]
        intro C hC hEq
        exact hnodup.1 ⟨C, hC, eq_of_beq hEq⟩
      simp [hzero]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hnodup.2

private def maxAbsIdBound (As : List RegionAbs) : Nat :=
  As.foldr (fun B acc => max (B.absId + 1) acc) 0

private theorem lt_maxAbsIdBound {As : List RegionAbs} {B : RegionAbs} (hB : B ∈ As) :
    B.absId < maxAbsIdBound As := by
  induction As with
  | nil => simp at hB
  | cons C Cs ih =>
    simp only [maxAbsIdBound, List.foldr_cons]
    rcases List.mem_cons.mp hB with rfl | hCs
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih hCs) (Nat.le_max_right _ _)

private theorem exists_freshAbsId (Ω : State) : ∃ freshId : AbsId, Ω.FreshAbsId freshId := by
  refine ⟨maxAbsIdBound Ω.abs, ?_⟩
  rintro ⟨B, hB, hEq⟩
  exact Nat.ne_of_lt (hEq ▸ lt_maxAbsIdBound hB) rfl

private theorem filter_ne_absId_of_not_mem {As : List RegionAbs} {absId : AbsId}
    (hnotMem : absId ∉ As.map RegionAbs.absId) :
    As.filter (fun C => C.absId != absId) = As := by
  rw [List.filter_eq_self]
  intro C hC
  simp only [bne_iff_ne, ne_eq]
  intro hEq
  exact hnotMem (hEq ▸ List.mem_map_of_mem hC)

private theorem findAbs?_of_split_not_mem (env : Env) {xs ys : List RegionAbs} {B : RegionAbs}
    (hnotMem : B.absId ∉ xs.map RegionAbs.absId) :
    ({ env := env, abs := xs ++ (B :: ys) } : State).findAbs? B.absId = some B := by
  simp only [State.findAbs?]
  induction xs with
  | nil => simp
  | cons C Cs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnotMem
    have hne : (C.absId == B.absId) = Bool.false := beq_false_of_ne (Ne.symm hnotMem.1)
    simp [List.cons_append, hne, ih hnotMem.2]

private theorem nodup_singleton {α : Type} (x : α) : [x].Nodup := by
  simp [List.Nodup]

private theorem move_abs_to_end (env : Env) {xs ys : List RegionAbs} {B : RegionAbs}
    (hnodup : ((xs ++ (B :: ys)).map RegionAbs.absId).Nodup) :
    StateRel { env := env, abs := xs ++ (B :: ys) } { env := env, abs := xs ++ ys ++ [B] } := by
  let Ω₁ : State := { env := env, abs := xs ++ (B :: ys) }
  obtain ⟨freshId, hfresh⟩ := exists_freshAbsId Ω₁
  let E : RegionAbs := { absId := freshId, regions := [], vals := [] }
  have hstep₁ : StateRel Ω₁ (Ω₁.pushAbs E) := StateRel.le_intro_empty_abs hfresh
  have hnodup_split : (xs.map RegionAbs.absId).Nodup ∧
      ((B :: ys).map RegionAbs.absId).Nodup ∧
      (∀ a ∈ xs.map RegionAbs.absId, ∀ b ∈ (B :: ys).map RegionAbs.absId, a ≠ b) := by
    rwa [List.map_append, List.nodup_append] at hnodup
  have hB_not_xs : B.absId ∉ xs.map RegionAbs.absId := fun hmem =>
    hnodup_split.2.2 B.absId hmem B.absId (by simp) rfl
  have hB_not_ys : B.absId ∉ ys.map RegionAbs.absId := by
    have hcons := hnodup_split.2.1
    simp only [List.map_cons, List.nodup_cons] at hcons
    exact hcons.1
  have hfind_B₁ : Ω₁.findAbs? B.absId = some B := findAbs?_of_split_not_mem env hB_not_xs
  have hfind_B₂ : (Ω₁.pushAbs E).findAbs? B.absId = some B :=
    State.findAbs?_pushAbs_of_some hfind_B₁ E
  have hfind_E₂ : (Ω₁.pushAbs E).findAbs? E.absId = some E :=
    State.findAbs?_pushAbs_self_join E hfresh
  have hne_BE : B.absId ≠ E.absId := fun hEq =>
    hfresh ⟨B, by simp [Ω₁], hEq⟩
  have hnodup₂ : ((Ω₁.pushAbs E).abs.map RegionAbs.absId).Nodup := by
    simp only [State.pushAbs_abs, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hnodup, nodup_singleton _, ?_⟩
    intro a ha b hb hEq
    simp only [List.mem_singleton] at hb
    subst hb hEq
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp ha
    exact hfresh ⟨C, hC, rfl⟩
  have hB_merged : ({ absId := B.absId, regions := B.regions ++ E.regions, vals := B.vals ++ E.vals } : RegionAbs) = B := by
    cases B; simp [E]
  have hmerge : MergeAbs B E B := by
    have hu := MergeAbs.union B E B.absId
    rwa [hB_merged] at hu
  have hrem_abs : (((Ω₁.pushAbs E).removeAbs B.absId).removeAbs E.absId).abs = xs ++ ys := by
    have hE_not_xs : freshId ∉ xs.map RegionAbs.absId := fun hmem => by
      obtain ⟨C, hC, hEq⟩ := List.mem_map.mp hmem
      exact hfresh ⟨C, by simp [Ω₁, hC], hEq⟩
    have hE_not_ys : freshId ∉ ys.map RegionAbs.absId := fun hmem => by
      obtain ⟨C, hC, hEq⟩ := List.mem_map.mp hmem
      exact hfresh ⟨C, by simp [Ω₁, hC], hEq⟩
    simp only [State.removeAbs, State.pushAbs_abs, Ω₁, E, List.filter_append, List.filter_cons,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne.mpr hne_BE.symm]
    rw [filter_ne_absId_of_not_mem hB_not_xs, filter_ne_absId_of_not_mem hB_not_ys,
        filter_ne_absId_of_not_mem hE_not_xs, filter_ne_absId_of_not_mem hE_not_ys]
    simp
  have hfresh_rem : (((Ω₁.pushAbs E).removeAbs B.absId).removeAbs E.absId).FreshAbsId B.absId := by
    rintro ⟨C, hC, hEq⟩
    rw [hrem_abs] at hC
    rcases List.mem_append.mp hC with hxs | hys
    · exact hB_not_xs (hEq ▸ List.mem_map_of_mem hxs)
    · exact hB_not_ys (hEq ▸ List.mem_map_of_mem hys)
  have hstep₂ : StateRel (Ω₁.pushAbs E) ((((Ω₁.pushAbs E).removeAbs B.absId).removeAbs E.absId).pushAbs B) :=
    StateRel.mergeAbs hfind_B₂ hfind_E₂ hne_BE hmerge
      (uniqueAbsAt_of_nodup_absId hnodup₂ B.absId)
      (uniqueAbsAt_of_nodup_absId hnodup₂ E.absId)
      hfresh_rem
      (by intro ℓ h₁ _; simp [E, RegionAbs.containsBorrowShrRes] at h₁)
      (by intro ℓ h₁ h₂; rw [h₁] at h₂; contradiction)
  have hend_eq : ((((Ω₁.pushAbs E).removeAbs B.absId).removeAbs E.absId).pushAbs B) =
      { env := env, abs := xs ++ ys ++ [B] } := by
    refine State.ext (fun _ => rfl) ?_
    rw [State.pushAbs_abs, hrem_abs]
  rw [hend_eq] at hstep₂
  exact StateRel.trans hstep₁ hstep₂

private theorem move_absList_past (env : Env) (xs ys : List RegionAbs) (A' : RegionAbs) (acc : List RegionAbs)
    (hnodup : ((xs ++ ys ++ (A' :: acc)).map RegionAbs.absId).Nodup) :
    StateRel { env := env, abs := xs ++ ys ++ (A' :: acc) }
      { env := env, abs := xs ++ (A' :: (acc ++ ys)) } := by
  induction ys generalizing acc with
  | nil =>
    simp only [List.append_nil]
    exact StateRel.refl _
  | cons C Cs ih =>
    have h_assoc₁ : xs ++ (C :: Cs) ++ (A' :: acc) = xs ++ (C :: (Cs ++ (A' :: acc))) := by
      simp [List.append_assoc]
    rw [h_assoc₁] at hnodup ⊢
    have hstep₁ := move_abs_to_end env hnodup
    have h_assoc₂ : xs ++ (Cs ++ (A' :: acc)) ++ [C] = xs ++ Cs ++ (A' :: (acc ++ [C])) := by
      simp [List.append_assoc]
    rw [h_assoc₂] at hstep₁
    have hperm : ((xs ++ Cs ++ (A' :: (acc ++ [C]))).map RegionAbs.absId).Perm
        ((xs ++ (C :: (Cs ++ (A' :: acc)))).map RegionAbs.absId) := by
      rw [← h_assoc₂]
      simp only [List.map_append, List.map_cons, List.map_nil]
      have hp := perm_append_singleton C.absId ((Cs ++ (A' :: acc)).map RegionAbs.absId)
      simpa [List.append_assoc] using hp.append_left (xs.map RegionAbs.absId)
    have hstep₂ := ih (acc ++ [C]) (hperm.nodup_iff.mpr hnodup)
    have h_assoc₃ : acc ++ [C] ++ Cs = acc ++ (C :: Cs) := by simp [List.append_assoc]
    rw [h_assoc₃] at hstep₂
    exact StateRel.trans hstep₁ hstep₂

private theorem split_abs_of_findAbs?_nodup {As : List RegionAbs} {A : RegionAbs}
    (hfind : As.find? (fun B => B.absId == A.absId) = some A)
    (hnodup : (As.map RegionAbs.absId).Nodup) :
    ∃ pre suf, As = pre ++ (A :: suf) ∧
      A.absId ∉ pre.map RegionAbs.absId ∧
      A.absId ∉ suf.map RegionAbs.absId := by
  induction As with
  | nil => simp at hfind
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.find?_cons] at hfind
    by_cases h : B.absId == A.absId
    · simp only [h, Option.some.injEq] at hfind
      subst hfind
      exact ⟨[], Bs, rfl, by simp, hnodup.1⟩
    · simp only [h] at hfind
      obtain ⟨pre, suf, rfl, hpre, hsuf⟩ := ih hfind hnodup.2
      have hne : A.absId ≠ B.absId := fun hEq => by
        rw [hEq, beq_self_eq_true] at h; contradiction
      exact ⟨B :: pre, suf, rfl, by simp [hne, hpre], hsuf⟩

private theorem containsLoan_eq_false_of_hasNoLoansOrBorrows {v : Val}
    (hv : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ =>
    simp [Val.hasNoLoansOrBorrows] at hv
  | left v _ ih | right v _ ih =>
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at hv
    simp [Val.containsLoan, ih₀ hv.1, ih₁ hv.2]

private theorem perm_dup_adj (v : Val) (pre mid suf : List Val) :
    (pre ++ (v :: mid) ++ (v :: suf)).Perm (pre ++ [v, v] ++ (mid ++ suf)) := by
  have hp := ((perm_append_singleton v mid).append_right suf).cons v
  simpa [List.append_assoc] using hp.append_left pre

/-- **Lemma E.4 (`Collapse.preserves_rel` / `collapse_le`, Appendix E.2, page 85 of arXiv:2404.02680)**:
    If `Ω ⇝ Ω'` (`Collapse Ω Ω'`), then for both projections `m ∈ {.left, .right}`,
    `StateRel (Ω.projMarked m) (Ω'.projMarked m)` (`proj_marked m Ω ≤ proj_marked m Ω'`). -/
theorem Collapse.preserves_rel {Ω Ω' : MarkedState} (hcol : Collapse Ω Ω') (m : JoinSide) :
    StateRel (Ω.projMarked m) (Ω'.projMarked m) := by
  cases hcol with
  | dupMutBorrow hA hmarks hvals huniq | dupMutLoan hA hmarks hvals huniq
  | dupSharedLoanSame hA hmarks hvals huniq =>
    exact collapse_dup_preserves_rel hA hmarks hvals huniq m
  | @dupSharedBorrow A m₀ m₁ ℓ pre mid suf hA hvals hloan huniq =>
    rw [MarkedState.projMarked_updateAbsVals]
    have hfind_m : (Ω.projMarked m).findAbs? (A.projMarked m).absId = some (A.projMarked m) := by
      simp [MarkedState.findAbs?_projMarked, hA]
    have huniq_m : (Ω.projMarked m).UniqueAbsAt A.absId :=
      (MarkedState.uniqueAbsAt_projMarked m Ω A.absId).mpr huniq
    let pre_s := pre.filterMap (MarkedVal.projMarked m)
    let mid_s := mid.filterMap (MarkedVal.projMarked m)
    let suf_s := suf.filterMap (MarkedVal.projMarked m)
    cases hk₀ : m.keepsMark m₀ <;> cases hk₁ : m.keepsMark m₁
    · have hrhs : (pre ++ [({ mark := joinMark m₀ m₁, val := .borrowShr ℓ } : MarkedVal)] ++ mid ++ suf).filterMap (MarkedVal.projMarked m) =
          (A.projMarked m).vals := by
        simp [MarkedRegionAbs.projMarked, hvals, MarkedVal.projMarked_eq_if_keepsMark,
          hk₀, hk₁, List.filterMap_append, List.append_assoc]
      rw [hrhs, ← MarkedRegionAbs.projMarked_absId m A,
          updateAbsVals_self_of_uniqueAbsAt hfind_m huniq_m]
      exact StateRel.refl _
    · have hrhs : (pre ++ [({ mark := joinMark m₀ m₁, val := .borrowShr ℓ } : MarkedVal)] ++ mid ++ suf).filterMap (MarkedVal.projMarked m) =
          pre_s ++ (.borrowShr ℓ :: (mid_s ++ suf_s)) := by
        simp [MarkedVal.projMarked_eq_if_keepsMark, hk₀, hk₁, pre_s, mid_s, suf_s,
          List.filterMap_append, List.append_assoc]
      have hlhs : (A.projMarked m).vals = pre_s ++ (mid_s ++ (.borrowShr ℓ :: suf_s)) := by
        simp [MarkedRegionAbs.projMarked, hvals, MarkedVal.projMarked_eq_if_keepsMark,
          hk₀, hk₁, pre_s, mid_s, suf_s, List.filterMap_append, List.append_assoc]
      rw [hrhs]
      refine StateRel.absPerm hfind_m ?_ huniq_m
      rw [hlhs]
      exact perm_mid_singleton (.borrowShr ℓ) pre_s mid_s suf_s
    · have hrhs : (pre ++ [({ mark := joinMark m₀ m₁, val := .borrowShr ℓ } : MarkedVal)] ++ mid ++ suf).filterMap (MarkedVal.projMarked m) =
          (A.projMarked m).vals := by
        simp [MarkedRegionAbs.projMarked, hvals, MarkedVal.projMarked_eq_if_keepsMark,
          hk₀, hk₁, List.filterMap_append, List.append_assoc]
      rw [hrhs, ← MarkedRegionAbs.projMarked_absId m A,
          updateAbsVals_self_of_uniqueAbsAt hfind_m huniq_m]
      exact StateRel.refl _
    · obtain ⟨h_loan, v_loan, hlook⟩ := hloan m hk₀ hk₁
      have hvals_m : (A.projMarked m).vals = pre_s ++ (.borrowShr ℓ :: mid_s) ++ (.borrowShr ℓ :: suf_s) := by
        simp [MarkedRegionAbs.projMarked, hvals, MarkedVal.projMarked_eq_if_keepsMark,
          hk₀, hk₁, pre_s, mid_s, suf_s, List.filterMap_append, List.append_assoc]
      have hperm : (A.projMarked m).vals.Perm (pre_s ++ [.borrowShr ℓ, .borrowShr ℓ] ++ (mid_s ++ suf_s)) := by
        rw [hvals_m]
        exact perm_dup_adj (.borrowShr ℓ) pre_s mid_s suf_s
      have hstep₁ : StateRel (Ω.projMarked m)
          ((Ω.projMarked m).updateAbsVals A.absId (pre_s ++ [.borrowShr ℓ, .borrowShr ℓ] ++ (mid_s ++ suf_s))) :=
        StateRel.absPerm hfind_m hperm huniq_m
      obtain ⟨h_loan', _, _, _, _, _, hloan', _⟩ :=
        StateRel.lookup_update_of_absPerm hfind_m hperm hlook huniq_m
      let A_mid : RegionAbs := { A.projMarked m with vals := pre_s ++ [.borrowShr ℓ, .borrowShr ℓ] ++ (mid_s ++ suf_s) }
      have hfind_mid : ((Ω.projMarked m).updateAbsVals A.absId A_mid.vals).findAbs? A_mid.absId = some A_mid :=
        findAbs?_updateAbsVals_self hfind_m A_mid.vals
      have hstep₂ := StateRel.absEndDupSharedBorrow
        (Ω_l := (Ω.projMarked m).updateAbsVals A.absId A_mid.vals)
        (A := A_mid) (ℓ := ℓ) (pre := pre_s) (suf := mid_s ++ suf_s)
        hfind_mid rfl ⟨h_loan', v_loan, hloan'⟩
        (uniqueAbsAt_updateAbsVals huniq_m A_mid.vals)
      simp only [MarkedRegionAbs.projMarked_absId, A_mid, updateAbsVals_idem] at hstep₂
      have hrhs : (pre ++ [({ mark := joinMark m₀ m₁, val := .borrowShr ℓ } : MarkedVal)] ++ mid ++ suf).filterMap (MarkedVal.projMarked m) =
          pre_s ++ [.borrowShr ℓ] ++ (mid_s ++ suf_s) := by
        simp [MarkedVal.projMarked_eq_if_keepsMark, hk₀, hk₁, pre_s, mid_s, suf_s,
          List.filterMap_append, List.append_assoc]
      rw [hrhs]
      exact StateRel.trans hstep₁ hstep₂
  | @dupSharedLoanSym A ℓ v₀ v₁ σ τ mv₀ mv₁ pre mid suf hA hmarks hvals hplain₀ hplain₁ hfresh_l hfresh_r hsize₀ hsize₁ hty₀ hty₁ huniq =>
    rw [MarkedState.projMarked_updateAbsVals]
    have hfind_m : (Ω.projMarked m).findAbs? (A.projMarked m).absId = some (A.projMarked m) := by
      simp [MarkedState.findAbs?_projMarked, hA]
    have huniq_m : (Ω.projMarked m).UniqueAbsAt A.absId :=
      (MarkedState.uniqueAbsAt_projMarked m Ω A.absId).mpr huniq
    let pre_m := pre.filterMap (MarkedVal.projMarked m)
    let mid_m := mid.filterMap (MarkedVal.projMarked m)
    let suf_m := suf.filterMap (MarkedVal.projMarked m)
    have hvals' : (pre ++ [MarkedVal.unmarked (.loanShr ℓ (.sym σ τ))] ++ mid ++ suf).filterMap (MarkedVal.projMarked m) =
        pre_m ++ (.loanShr ℓ (.sym σ τ) :: (mid_m ++ suf_m)) := by
      simp [pre_m, mid_m, suf_m, List.filterMap_append, List.append_assoc]
    rw [hvals']
    rcases hmarks with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases m
    · exact toSymbolic_in_abs hfind_m
        (by simp [MarkedRegionAbs.projMarked, hvals, pre_m, mid_m, suf_m, List.filterMap_append, List.filterMap_cons, List.append_assoc])
        hplain₀ hfresh_l huniq_m hsize₀ hty₀
    · have hstep₁ := toSymbolic_in_abs (ℓ := ℓ) (σ := σ) (τ := τ) (pre_m := pre_m ++ mid_m) (suf_m := suf_m) hfind_m
        (by simp [MarkedRegionAbs.projMarked, hvals, pre_m, mid_m, suf_m, List.filterMap_append, List.filterMap_cons, List.append_assoc])
        hplain₁ hfresh_r huniq_m hsize₁ hty₁
      let vs_mid := (pre_m ++ mid_m) ++ (.loanShr ℓ (.sym σ τ) :: suf_m)
      let A_mid : RegionAbs := { A.projMarked .right with vals := vs_mid }
      have hstep₂ : StateRel ((Ω.projMarked .right).updateAbsVals A.absId vs_mid)
          (((Ω.projMarked .right).updateAbsVals A.absId vs_mid).updateAbsVals A.absId
            (pre_m ++ (.loanShr ℓ (.sym σ τ) :: (mid_m ++ suf_m)))) :=
        StateRel.absPerm (A := A_mid) (findAbs?_updateAbsVals_self hfind_m vs_mid)
          (by simpa [A_mid, vs_mid, List.append_assoc] using perm_mid_singleton (.loanShr ℓ (.sym σ τ)) pre_m mid_m suf_m)
          (uniqueAbsAt_updateAbsVals huniq_m vs_mid)
      rw [updateAbsVals_idem] at hstep₂
      exact StateRel.trans hstep₁ hstep₂
    · have hstep₁ := toSymbolic_in_abs (ℓ := ℓ) (σ := σ) (τ := τ) (pre_m := pre_m ++ mid_m) (suf_m := suf_m) hfind_m
        (by simp [MarkedRegionAbs.projMarked, hvals, pre_m, mid_m, suf_m, List.filterMap_append, List.filterMap_cons, List.append_assoc])
        hplain₀ hfresh_l huniq_m hsize₀ hty₀
      let vs_mid := (pre_m ++ mid_m) ++ (.loanShr ℓ (.sym σ τ) :: suf_m)
      let A_mid : RegionAbs := { A.projMarked .left with vals := vs_mid }
      have hstep₂ : StateRel ((Ω.projMarked .left).updateAbsVals A.absId vs_mid)
          (((Ω.projMarked .left).updateAbsVals A.absId vs_mid).updateAbsVals A.absId
            (pre_m ++ (.loanShr ℓ (.sym σ τ) :: (mid_m ++ suf_m)))) :=
        StateRel.absPerm (A := A_mid) (findAbs?_updateAbsVals_self hfind_m vs_mid)
          (by simpa [A_mid, vs_mid, List.append_assoc] using perm_mid_singleton (.loanShr ℓ (.sym σ τ)) pre_m mid_m suf_m)
          (uniqueAbsAt_updateAbsVals huniq_m vs_mid)
      rw [updateAbsVals_idem] at hstep₂
      exact StateRel.trans hstep₁ hstep₂
    · exact toSymbolic_in_abs hfind_m
        (by simp [MarkedRegionAbs.projMarked, hvals, pre_m, mid_m, suf_m, List.filterMap_append, List.filterMap_cons, List.append_assoc])
        hplain₁ hfresh_r huniq_m hsize₁ hty₁
  | @mergeAbs A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    rw [MarkedState.projMarked_pushAbs, MarkedState.projMarked_removeAbs, MarkedState.projMarked_removeAbs]
    exact StateRel.mergeAbs (by simp [MarkedState.findAbs?_projMarked, hA₀])
      (by simp [MarkedState.findAbs?_projMarked, hA₁]) hne (hmerge.projMarked m)
      ((MarkedState.uniqueAbsAt_projMarked m Ω A₀.absId).mpr huniq₀)
      ((MarkedState.uniqueAbsAt_projMarked m Ω A₁.absId).mpr huniq₁)
      (by
        rw [← MarkedState.projMarked_removeAbs, ← MarkedState.projMarked_removeAbs,
            MarkedRegionAbs.projMarked_absId, MarkedState.freshAbsId_projMarked]
        exact hfreshAbs)
      (hnoDupShr m)
      (hnoDupMut m)
  | @clearEmptyAbs A hA hempty huniq =>
    rw [MarkedState.projMarked_removeAbs]
    have hA' : (Ω.projMarked m).findAbs? (A.projMarked m).absId = some (A.projMarked m) := by
      simp [MarkedState.findAbs?_projMarked, hA]
    exact StateRel.clearAbs hA' (by simp [MarkedRegionAbs.projMarked, hempty])
      ((MarkedState.uniqueAbsAt_projMarked m Ω A.absId).mpr huniq)
  | @unmarkedSharedLoan A side ℓ h_loan_l h_loan_r v_l v_r pre suf hA hvals hloan_l hloan_r hnodupAbs =>
    rw [MarkedState.projMarked_updateAbsVals]
    have hnodup_m : ((Ω.projMarked m).abs.map RegionAbs.absId).Nodup := by
      simpa [MarkedState.projMarked, List.map_map, Function.comp_def] using hnodupAbs
    have huniq_m : (Ω.projMarked m).UniqueAbsAt (A.projMarked m).absId :=
      uniqueAbsAt_of_nodup_absId hnodup_m (A.projMarked m).absId
    have hfind_m : (Ω.projMarked m).findAbs? (A.projMarked m).absId = some (A.projMarked m) := by
      simp [MarkedState.findAbs?_projMarked, hA]
    by_cases hm : m = side
    · subst hm
      have hrhs : (pre ++ [MarkedVal.unmarked (.borrowShr ℓ)] ++ suf).filterMap (MarkedVal.projMarked m) =
          (A.projMarked m).vals := by
        simp [MarkedRegionAbs.projMarked, hvals, MarkedVal.projMarked, MarkedVal.unmarked,
          List.filterMap_append, List.append_assoc]
      rw [hrhs, ← MarkedRegionAbs.projMarked_absId m A,
          updateAbsVals_self_of_uniqueAbsAt hfind_m huniq_m]
      exact StateRel.refl _
    · have hne : (side == m) = Bool.false := beq_false_of_ne (Ne.symm hm)
      let Ω_o := Ω.projMarked m
      let A_o := A.projMarked m
      let pre_o := pre.filterMap (MarkedVal.projMarked m)
      let suf_o := suf.filterMap (MarkedVal.projMarked m)
      have hvals_o : A_o.vals = pre_o ++ suf_o := by
        simp [A_o, MarkedRegionAbs.projMarked, hvals, MarkedVal.projMarked, hne,
          pre_o, suf_o, List.filterMap_append, List.append_assoc]
      have hloan_o : ∃ h_loan v_loan, Ω_o.lookup h_loan = some (.loanShr ℓ v_loan) := by
        cases m with
        | left => exact ⟨h_loan_l, v_l, hloan_l⟩
        | right => exact ⟨h_loan_r, v_r, hloan_r⟩
      obtain ⟨h_loan_o, v_o, hlook_o⟩ := hloan_o
      obtain ⟨As_pre, As_suf, habs_eq, hnot_pre, hnot_suf⟩ :=
        split_abs_of_findAbs?_nodup hfind_m hnodup_m
      obtain ⟨freshId, hfresh⟩ := exists_freshAbsId Ω_o
      let A_fresh : RegionAbs := { absId := freshId, regions := [], vals := [.borrowShr ℓ] }
      have hstep₁ : StateRel Ω_o (Ω_o.pushAbs A_fresh) :=
        StateRel.le_fresh_sharedBorrow_abs hlook_o hfresh
      have hfind_Ao₁ : (Ω_o.pushAbs A_fresh).findAbs? A_o.absId = some A_o :=
        State.findAbs?_pushAbs_of_some hfind_m A_fresh
      have hfind_Af₁ : (Ω_o.pushAbs A_fresh).findAbs? A_fresh.absId = some A_fresh :=
        State.findAbs?_pushAbs_self_join A_fresh hfresh
      have hne_fresh : A_o.absId ≠ A_fresh.absId := fun hEq =>
        hfresh ⟨A_o, by simp [Ω_o, A_o, habs_eq], hEq⟩
      have hnodup₁ : ((Ω_o.pushAbs A_fresh).abs.map RegionAbs.absId).Nodup := by
        simp only [State.pushAbs_abs, List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hnodup_m, nodup_singleton _, ?_⟩
        intro a ha b hb hEq
        simp only [List.mem_singleton] at hb
        subst hb hEq
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp ha
        exact hfresh ⟨C, hC, rfl⟩
      let A_merged : RegionAbs := { A_o with vals := A_o.vals ++ [.borrowShr ℓ] }
      have hmerge_eq :
          ({ absId := A_o.absId, regions := A_o.regions ++ A_fresh.regions, vals := A_o.vals ++ A_fresh.vals } : RegionAbs) = A_merged := by
        simp [A_fresh, A_merged]
      have hmerge : MergeAbs A_o A_fresh A_merged := by
        have hu := MergeAbs.union A_o A_fresh A_o.absId
        rwa [hmerge_eq] at hu
      have hrem_abs : (((Ω_o.pushAbs A_fresh).removeAbs A_o.absId).removeAbs A_fresh.absId).abs =
          As_pre ++ As_suf := by
        have hAf_not_pre : freshId ∉ As_pre.map RegionAbs.absId := fun hmem => by
          obtain ⟨C, hC, hEq⟩ := List.mem_map.mp hmem
          exact hfresh ⟨C, by simp [Ω_o, habs_eq, hC], hEq⟩
        have hAf_not_suf : freshId ∉ As_suf.map RegionAbs.absId := fun hmem => by
          obtain ⟨C, hC, hEq⟩ := List.mem_map.mp hmem
          exact hfresh ⟨C, by simp [Ω_o, habs_eq, hC], hEq⟩
        simp only [State.removeAbs, State.pushAbs_abs, Ω_o, A_o, habs_eq, A_fresh, List.filter_append,
          List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          bne_iff_ne.mpr hne_fresh.symm]
        rw [filter_ne_absId_of_not_mem hnot_pre, filter_ne_absId_of_not_mem hnot_suf,
            filter_ne_absId_of_not_mem hAf_not_pre, filter_ne_absId_of_not_mem hAf_not_suf]
        simp
      have hfresh_rem : (((Ω_o.pushAbs A_fresh).removeAbs A_o.absId).removeAbs A_fresh.absId).FreshAbsId A_merged.absId := by
        rintro ⟨C, hC, hEq⟩
        rw [hrem_abs] at hC
        rcases List.mem_append.mp hC with hpre | hsuf
        · exact hnot_pre (hEq ▸ List.mem_map_of_mem hpre)
        · exact hnot_suf (hEq ▸ List.mem_map_of_mem hsuf)
      have hstep₂ : StateRel (Ω_o.pushAbs A_fresh)
          ((((Ω_o.pushAbs A_fresh).removeAbs A_o.absId).removeAbs A_fresh.absId).pushAbs A_merged) :=
        StateRel.mergeAbs hfind_Ao₁ hfind_Af₁ hne_fresh hmerge
          (uniqueAbsAt_of_nodup_absId hnodup₁ A_o.absId)
          (uniqueAbsAt_of_nodup_absId hnodup₁ A_fresh.absId)
          hfresh_rem
          (by
            intro ℓ' h₁ h₂
            simp only [A_fresh, RegionAbs.containsBorrowShrRes, List.any_cons, List.any_nil,
              Bool.or_false, Val.containsBorrowShrRes, beq_iff_eq] at h₁
            subst ℓ'
            have hmem_bor : Val.borrowShr ℓ ∈ A_merged.vals := by simp [A_merged]
            have htrue : A_merged.containsBorrowShrRes ℓ = Bool.true :=
              List.any_eq_true.mpr ⟨.borrowShr ℓ, hmem_bor, by simp [Val.containsBorrowShrRes]⟩
            rw [htrue] at h₂; contradiction)
          (by
            intro ℓ' h₁ h₂
            obtain ⟨w, hw, hw_mut⟩ := List.any_eq_true.mp h₁
            have htrue : A_merged.containsLoanMut ℓ' = Bool.true :=
              List.any_eq_true.mpr ⟨w, List.mem_append_left _ hw, hw_mut⟩
            rw [htrue] at h₂; contradiction)
      let Ω₂ : State := { env := Ω_o.env, abs := As_pre ++ As_suf ++ [A_merged] }
      have hΩ₂_eq : ((((Ω_o.pushAbs A_fresh).removeAbs A_o.absId).removeAbs A_fresh.absId).pushAbs A_merged) = Ω₂ := by
        refine State.ext (fun _ => rfl) ?_
        rw [State.pushAbs_abs, hrem_abs]
      rw [hΩ₂_eq] at hstep₂
      let vals'_o := pre_o ++ (.borrowShr ℓ :: suf_o)
      let A_o' : RegionAbs := { A_o with vals := vals'_o }
      have hfind_merged : Ω₂.findAbs? A_merged.absId = some A_merged := by
        have hnot_pre_suf : A_merged.absId ∉ (As_pre ++ As_suf).map RegionAbs.absId := by
          rw [List.map_append, List.mem_append]
          exact not_or.mpr ⟨hnot_pre, hnot_suf⟩
        simpa [Ω₂, List.append_assoc] using findAbs?_of_split_not_mem Ω_o.env (xs := As_pre ++ As_suf) (ys := []) hnot_pre_suf
      have hnodup₂ : (Ω₂.abs.map RegionAbs.absId).Nodup := by
        have hp : (Ω₂.abs.map RegionAbs.absId).Perm (Ω_o.abs.map RegionAbs.absId) := by
          simp only [Ω₂, Ω_o, A_o, habs_eq, A_merged, List.map_append, List.map_cons, List.map_nil]
          have hp₀ := perm_append_singleton (A.projMarked m).absId (As_suf.map RegionAbs.absId)
          simpa [List.append_assoc] using hp₀.append_left (As_pre.map RegionAbs.absId)
        exact hp.nodup_iff.mpr hnodup_m
      have hperm_vals : A_merged.vals.Perm vals'_o := by
        simp only [A_merged, hvals_o, vals'_o, List.append_assoc]
        exact (perm_append_singleton (.borrowShr ℓ) suf_o).append_left pre_o
      have hstep₃ : StateRel Ω₂ (Ω₂.updateAbsVals A_merged.absId vals'_o) :=
        StateRel.absPerm hfind_merged hperm_vals (uniqueAbsAt_of_nodup_absId hnodup₂ A_merged.absId)
      have hzero_pre : As_pre.countP (fun C => C.absId == A_o.absId) = 0 := by
        rw [List.countP_eq_zero]; intro C hC hEq; exact hnot_pre (eq_of_beq hEq ▸ List.mem_map_of_mem hC)
      have hzero_suf : As_suf.countP (fun C => C.absId == A_o.absId) = 0 := by
        rw [List.countP_eq_zero]; intro C hC hEq; exact hnot_suf (eq_of_beq hEq ▸ List.mem_map_of_mem hC)
      have hΩ₃_eq : Ω₂.updateAbsVals A_merged.absId vals'_o = { env := Ω_o.env, abs := As_pre ++ As_suf ++ [A_o'] } := by
        refine State.ext (fun _ => rfl) ?_
        simp only [Ω₂, State.updateAbsVals, A_merged, List.map_append, List.map_singleton,
          beq_self_eq_true, ↓reduceIte]
        rw [map_update_eq_self_of_countP_zero hzero_pre, map_update_eq_self_of_countP_zero hzero_suf]
      rw [hΩ₃_eq] at hstep₃
      have hnodup₃ : (((As_pre ++ As_suf ++ [A_o']).map RegionAbs.absId)).Nodup := by
        simpa [Ω₂, A_merged, A_o'] using hnodup₂
      have hstep₄ := move_absList_past Ω_o.env As_pre As_suf A_o' [] hnodup₃
      simp only [List.nil_append] at hstep₄
      have htarget_eq : { env := Ω_o.env, abs := As_pre ++ (A_o' :: As_suf) } =
          Ω_o.updateAbsVals A.absId ((pre ++ [MarkedVal.unmarked (.borrowShr ℓ)] ++ suf).filterMap (MarkedVal.projMarked m)) := by
        have hrhs : (pre ++ [MarkedVal.unmarked (.borrowShr ℓ)] ++ suf).filterMap (MarkedVal.projMarked m) = vals'_o := by
          simp [MarkedVal.unmarked, MarkedVal.projMarked, pre_o, suf_o, vals'_o,
            List.filterMap_append, List.append_assoc]
        rw [hrhs, ← MarkedRegionAbs.projMarked_absId m A]
        refine State.ext (fun _ => rfl) ?_
        simp only [State.updateAbsVals, Ω_o, habs_eq, List.map_append, List.map_cons,
          beq_self_eq_true, ↓reduceIte]
        rw [map_update_eq_self_of_countP_zero hzero_pre, map_update_eq_self_of_countP_zero hzero_suf]
      rw [htarget_eq] at hstep₄
      exact StateRel.trans hstep₁ (StateRel.trans hstep₂ (StateRel.trans hstep₃ hstep₄))
  | @elimSharedLoan A side ℓ v pre suf hA hvals hv hnoBor hfreshLoan huniq =>
    rw [MarkedState.projMarked_updateAbsVals]
    have hfind_m : (Ω.projMarked m).findAbs? (A.projMarked m).absId = some (A.projMarked m) := by
      simp [MarkedState.findAbs?_projMarked, hA]
    have huniq_m : (Ω.projMarked m).UniqueAbsAt A.absId :=
      (MarkedState.uniqueAbsAt_projMarked m Ω A.absId).mpr huniq
    by_cases hm : m = side
    · subst hm
      let Ω_s := Ω.projMarked m
      let pre_s := pre.filterMap (MarkedVal.projMarked m)
      let suf_s := suf.filterMap (MarkedVal.projMarked m)
      have hvals_s : (A.projMarked m).vals = pre_s ++ (.loanShr ℓ v :: suf_s) := by
        simp [MarkedRegionAbs.projMarked, hvals, MarkedVal.projMarked, pre_s, suf_s,
          List.filterMap_append, List.append_assoc]
      have hfresh_ps : (Ω_s.updateAbsVals A.absId (pre_s ++ suf_s)).FreshLoan ℓ := by
        simpa [MarkedState.projMarked_updateAbsVals, Ω_s, pre_s, suf_s, List.filterMap_append] using hfreshLoan
      let Ω_mid := Ω_s.updateAbsVals A.absId (pre_s ++ (v :: suf_s))
      have hupd_mid : Ω_s.update (.abs A.absId pre_s.length) v = some Ω_mid := by
        have hfind_s : Ω_s.findAbs? A.absId = some (A.projMarked m) := by
          simpa [Ω_s, MarkedRegionAbs.projMarked_absId] using hfind_m
        simp only [State.update, hfind_s, hvals_s,
          length_lt_append_cons, ↓reduceIte, set_append_cons, Ω_mid]
      have hfresh_mid : Ω_mid.FreshLoan ℓ := by
        rintro (⟨id, w, hget, hcon⟩ | ⟨B, hB, hcon⟩)
        · exact hfresh_ps (Or.inl ⟨id, w, hget, hcon⟩)
        · simp only [Ω_mid, State.updateAbsVals, List.mem_map] at hB
          obtain ⟨C, hC, rfl⟩ := hB
          by_cases hC_id : C.absId == A.absId
          · simp only [hC_id, ↓reduceIte, RegionAbs.containsLoan, List.any_append,
              List.any_cons, Bool.or_eq_true] at hcon
            have hv_false := containsLoan_eq_false_of_hasNoLoansOrBorrows hv ℓ
            rw [hv_false] at hcon
            have hcon' : ({ C with vals := pre_s ++ suf_s } : RegionAbs).containsLoan ℓ = Bool.true := by
              simp only [RegionAbs.containsLoan, List.any_append, Bool.or_eq_true]
              rcases hcon with hpre | (hfalse | hsuf)
              · exact Or.inl hpre
              · contradiction
              · exact Or.inr hsuf
            have hmem' : ({ C with vals := pre_s ++ suf_s } : RegionAbs) ∈
                (Ω_s.updateAbsVals A.absId (pre_s ++ suf_s)).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨C, hC, by simp [hC_id]⟩
            exact hfresh_ps (Or.inr ⟨_, hmem', hcon'⟩)
          · simp only [hC_id, Bool.false_eq_true, ↓reduceIte] at hcon
            have hmem' : C ∈ (Ω_s.updateAbsVals A.absId (pre_s ++ suf_s)).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨C, hC, by simp [hC_id]⟩
            exact hfresh_ps (Or.inr ⟨C, hmem', hcon⟩)
      have hfind_s : Ω_s.findAbs? A.absId = some (A.projMarked m) := by
        simpa [Ω_s, MarkedRegionAbs.projMarked_absId] using hfind_m
      have hstep₁ : StateRel Ω_s Ω_mid :=
        StateRel.absEndSharedLoan (h := .abs A.absId pre_s.length) rfl
          (by simp only [State.lookup, hfind_s, hvals_s, getElem?_append_cons])
          hnoBor hupd_mid hfresh_mid
          (by simpa [Hole.UniqueAbsIn, Hole.absId?] using huniq_m)
      let A_mid : RegionAbs := { A.projMarked m with vals := pre_s ++ (v :: suf_s) }
      have hfind_mid : Ω_mid.findAbs? A_mid.absId = some A_mid :=
        findAbs?_updateAbsVals_self hfind_m A_mid.vals
      have hstep₂ := StateRel.absClearValue (Ω_l := Ω_mid) (A := A_mid) (v := v)
        (pre := pre_s) (suf := suf_s) hfind_mid hv
        (by simp [A_mid, List.append_assoc])
        (uniqueAbsAt_updateAbsVals huniq_m A_mid.vals)
      simp only [A_mid, MarkedRegionAbs.projMarked_absId, Ω_mid, updateAbsVals_idem] at hstep₂
      have hrhs : (pre ++ suf).filterMap (MarkedVal.projMarked m) = pre_s ++ suf_s := by
        simp [pre_s, suf_s, List.filterMap_append]
      rw [hrhs]
      exact StateRel.trans hstep₁ hstep₂
    · have hne : (side == m) = Bool.false := beq_false_of_ne (Ne.symm hm)
      have hrhs : (pre ++ suf).filterMap (MarkedVal.projMarked m) = (A.projMarked m).vals := by
        simp [MarkedRegionAbs.projMarked, hvals, MarkedVal.projMarked, hne,
          List.filterMap_append, List.append_assoc]
      rw [hrhs, ← MarkedRegionAbs.projMarked_absId m A,
          updateAbsVals_self_of_uniqueAbsAt hfind_m huniq_m]
      exact StateRel.refl _

alias collapse_le := Collapse.preserves_rel

/-- Multi-step collapse `Ω ⇝* Ω'` preserves `StateRel` on both projections `m ∈ {.left, .right}`. -/
theorem CollapseStar.preserves_rel {Ω Ω' : MarkedState} (hcol : CollapseStar Ω Ω') (m : JoinSide) :
    StateRel (Ω.projMarked m) (Ω'.projMarked m) := by
  induction hcol with
  | refl Ω => exact StateRel.refl (Ω.projMarked m)
  | step h₁ _ ih => exact StateRel.trans (h₁.preserves_rel m) ih

/-! ## 8. Theorem 5.1 (`join_collapse_le`, Section 5, page 25 & Appendix E.2, page 85) -/

/-- **Theorem 5.1 (`join_collapse_le`, Section 5, page 25 & Appendix E.2, page 85 of arXiv:2404.02680)**:
    If `⊢ Ω_l ⊔ Ω_r ⇝ Ω_j` (`JoinState Ω_l Ω_r Ω_j`), `Ω_j ⇝* Ω_c` (`CollapseStar Ω_j Ω_c`),
    and there is no marked value remaining in `Ω_c` (`Ω_c.hasNoMarks = Bool.true`), then
    `Ω_l ≤ Ω_c.toState` and `Ω_r ≤ Ω_c.toState` (`StateRel Ω_l Ω_c.toState ∧ StateRel Ω_r Ω_c.toState`). -/
theorem join_collapse_le {Ω_l Ω_r : State} {Ω_j Ω_c : MarkedState}
    (hjoin : JoinState Ω_l Ω_r Ω_j)
    (hcol : CollapseStar Ω_j Ω_c)
    (hnoMarks : Ω_c.hasNoMarks = Bool.true) :
    StateRel Ω_l Ω_c.toState ∧ StateRel Ω_r Ω_c.toState := by
  obtain ⟨hjoin_l, hjoin_r⟩ := hjoin.preserves_rel
  have hcol_l := hcol.preserves_rel .left
  have hcol_r := hcol.preserves_rel .right
  rw [MarkedState.projMarked_eq_toState_of_hasNoMarks hnoMarks .left] at hcol_l
  rw [MarkedState.projMarked_eq_toState_of_hasNoMarks hnoMarks .right] at hcol_r
  exact ⟨StateRel.trans hjoin_l hcol_l, StateRel.trans hjoin_r hcol_r⟩

end LeanDev.LLBCSharp
