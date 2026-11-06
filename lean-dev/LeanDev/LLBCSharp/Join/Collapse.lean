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
  | botLeft {Ω_l Ω_r : State} {h : Hole} {τ₀ : Ty} (τ : Ty) {v : Val} {As : List RegionAbs}
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnoOuter : v.hasOuterLoan = Bool.false)
      (htoAbs : ToAbs v As)
      (hfresh_l : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
      (hfresh_r : ∀ A ∈ As, Ω_r.FreshAbsId A.absId)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty_bot : EqUpToRegions τ₀ τ := by first | exact .refl _ | decide | assumption)
      (hty_v : EqUpToRegions v.ty τ := by first | exact .refl _ | decide | assumption) :
      JoinVal Ω_l Ω_r h (.bot τ₀) v (.bot τ) (As.map MarkedRegionAbs.markRight)

  /-- `Join-Other-Bottom` (Figure 45):
      `no outer loan ∈ v`, `⊢ v ≺_{to-abs} As`, and `h` not inside a borrowed value implies
      `Ω₀, Ω₁, Ω[.] ⊢ v ⊔ ⊥ ⇝ (⊥, As^l)`. -/
  | botRight {Ω_l Ω_r : State} {h : Hole} {v : Val} {τ₁ : Ty} (τ : Ty) {As : List RegionAbs}
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnoOuter : v.hasOuterLoan = Bool.false)
      (htoAbs : ToAbs v As)
      (hfresh_l : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
      (hfresh_r : ∀ A ∈ As, Ω_r.FreshAbsId A.absId)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty_v : EqUpToRegions v.ty τ := by first | exact .refl _ | decide | assumption)
      (hty_bot : EqUpToRegions τ₁ τ := by first | exact .refl _ | decide | assumption) :
      JoinVal Ω_l Ω_r h v (.bot τ₁) (.bot τ) (As.map MarkedRegionAbs.markLeft)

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
      (hsize : v₂.sizeof = τ.sizeof := by rfl)
      (hty : EqUpToRegions v₂.ty τ := by first | exact .refl _ | decide | assumption) :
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
      `(borrow^s ℓ₀ τ_b₀) ⊔ (borrow^s ℓ₁ τ_b₁) ⇝ (borrow^s ℓ₂ τ_b₂, A₀^l { borrow^s ℓ₀ τ₀, loan^s ℓ₂ σ₀ } ∪ A₁^r { borrow^s ℓ₁ τ₁, loan^s ℓ₂ σ₁ })`. -/
  | sharedBorrows {Ω_l Ω_r : State} {h h_loan₀ h_loan₁ : Hole} {ℓ₀ ℓ₁ : Loan} (ℓ₂ : Loan)
      {τ_b₀ τ_b₁ τ_b₂ : Ty} {v₀ v₁ : Val} (σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty)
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
      (huniq_loan₁ : h_loan₁.UniqueAbsIn Ω_r := by first | trivial | decide)
      (hty_b₀ : EqUpToRegions τ_b₀ τ_b₂ := by first | exact .refl _ | decide | assumption)
      (hty_b₁ : EqUpToRegions τ_b₁ τ_b₂ := by first | exact .refl _ | decide | assumption) :
      JoinVal Ω_l Ω_r h (.borrowShr ℓ₀ τ_b₀) (.borrowShr ℓ₁ τ_b₁) (.borrowShr ℓ₂ τ_b₂)
        [{ absId := absId₀
           regions := regions₀
           vals := [MarkedVal.left (.borrowShr ℓ₀ τ₀), MarkedVal.left (.loanShr ℓ₂ (.sym σ₀ τ₀))] },
         { absId := absId₁
           regions := regions₁
           vals := [MarkedVal.right (.borrowShr ℓ₁ τ₁), MarkedVal.right (.loanShr ℓ₂ (.sym σ₁ τ₁))] }]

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
      `(loan^s ℓ₀ v₀) ⊔ (loan^s ℓ₁ v₁) ⇝ (loan^s ℓ₂ σ, A { borrow^s ℓ₂ τ, (loan^s ℓ₀ v₀)^l, (loan^s ℓ₁ v₁)^r })`. -/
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
             [MarkedVal.unmarked (.borrowShr ℓ₂ τ),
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
      `v₀ ⊔ v₁ ⇝ (v₂, As)` at `h.step .borrowMut` implies
      `(borrow^m ℓ v₀) ⊔ (borrow^m ℓ v₁) ⇝ (borrow^m ℓ v₂, As)`. -/
  | sameMutBorrow {Ω_l Ω_r : State} {h : Hole} (ℓ : Loan) {v₀ v₁ v₂ : Val}
      {As : List MarkedRegionAbs}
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
      (hsize : v₂.sizeof = τ.sizeof := by rfl)
      (hty : EqUpToRegions v₂.ty τ := by first | exact .refl _ | decide | assumption) :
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
      {ℓ₀ ℓ₁ : Loan} (ℓ₂ : Loan) {τ_b₀ τ_b₁ τ_b₂ : Ty} {v₀_l v₁_l v₀_r v₁_r : Val} (σ : SymId) (τ : Ty)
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
      (huniq_loan₁_r : h_loan₁_r.UniqueAbsIn Ω_r := by first | trivial | decide)
      (hty_b₀ : EqUpToRegions τ_b₀ τ_b₂ := by first | exact .refl _ | decide | assumption)
      (hty_b₁ : EqUpToRegions τ_b₁ τ_b₂ := by first | exact .refl _ | decide | assumption)
      (hty₁_l : EqUpToRegions v₁_l.ty τ := by first | exact .refl _ | decide | assumption)
      (hty₀_r : EqUpToRegions v₀_r.ty τ := by first | exact .refl _ | decide | assumption) :
      JoinVal Ω_l Ω_r h (.borrowShr ℓ₀ τ_b₀) (.borrowShr ℓ₁ τ_b₁) (.borrowShr ℓ₂ τ_b₂)
        [{ absId := absId₀
           regions := regions₀
           vals :=
             [MarkedVal.left (.borrowShr ℓ₀ τ),
              MarkedVal.right (.borrowShr ℓ₁ τ),
              MarkedVal.unmarked (.loanShr ℓ₂ (.sym σ τ))] },
         { absId := absId₁
           regions := regions₁
           vals :=
             [MarkedVal.right (.borrowShr ℓ₀ τ),
              MarkedVal.left (.borrowShr ℓ₁ τ)] }]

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

private theorem Val.lookup_borrowShr_prepend_eq_none (ℓ : Loan) (τ : Ty) (δ : ValStep) (vh : ValHole) :
    (Val.borrowShr ℓ τ).lookup (Hole.ValHole.prepend δ vh) = none := by
  induction vh with
  | here => cases δ <;> rfl
  | step vh δ' ih => cases δ' <;> simp [Hole.ValHole.prepend, Val.lookup, ih]

private theorem Val.ty_of_update_same_ty {v v' w₀ w : Val} {vh : ValHole}
    (hlook : v.lookup vh = some w₀)
    (hupd : v.update vh w = some v')
    (hty : w.ty = w₀.ty) :
    v'.ty = v.ty := by
  induction vh generalizing w₀ w v' with
  | here =>
    simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
    rw [← hupd, hty, hlook]
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd <;>
      split at hlook <;> try contradiction
    all_goals
      rename_i hmatch
      cases hlook
      rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])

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
    {ℓ₀ ℓ₂ ℓ₁ : Loan} {τ_b : Ty} {v : Val}
    (hbor : Ω.lookup h = some (.borrowShr ℓ₀ τ_b))
    (hupd : Ω.update h (.borrowShr ℓ₂ τ_b) = some Ω')
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ₁ v)) :
    ∃ v', Ω'.lookup h_loan = some (.loanShr ℓ₁ v') ∧ v'.ty = v.ty := by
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
    have hval_look : (Val.loanShr ℓ₁ v).lookup vh = some (.borrowShr ℓ₀ τ_b) :=
      (State.lookup_append hloan vh).symm.trans hbor
    obtain ⟨u', hval_upd, hstate_upd⟩ := State.update_append_inv hloan vh hupd
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hnot_pref (Hole.isPrefixOf_refl _))
    · obtain ⟨v', rfl⟩ := Val.update_loanShr_prepend hval_upd
      exact ⟨v', State.lookup_of_update hstate_upd,
        Val.ty_of_update_same_ty (v := .loanShr ℓ₁ v) (v' := .loanShr ℓ₁ v') hval_look hval_upd rfl⟩
  · have hdisj : h.Disjoint h_loan := ⟨hnot_pref, hpref⟩
    exact ⟨v, (State.lookup_of_update_disjoint hdisj hupd).trans hloan, rfl⟩

private theorem borrowCongr_pushAbsList_of_not_insideAbs {Ω Ω₁ Ω' : State} {h : Hole}
    {ℓ : Loan} {τ₁ τ₂ : Ty} (As : List RegionAbs)
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd₁ : Ω.update h (.borrowShr ℓ τ₁) = some Ω₁)
    (hupd₂ : Ω.update h (.borrowShr ℓ τ₂) = some Ω')
    (hty : EqUpToRegions τ₁ τ₂) :
    StateRel (Ω₁.pushAbsList As) (Ω'.pushAbsList As) := by
  have hlook' : (Ω₁.pushAbsList As).lookup h = some (.borrowShr ℓ τ₁) := by
    rw [State.lookup_pushAbsList_of_not_insideAbs hnotAbs, State.lookup_of_update hupd₁]
  have hupd' : (Ω₁.pushAbsList As).update h (.borrowShr ℓ τ₂) = some (Ω'.pushAbsList As) := by
    apply State.update_pushAbsList_of_not_insideAbs hnotAbs _ As
    rwa [State.update_idem hupd₁]
  exact StateRel.borrowCongr (Or.inl ⟨rfl, rfl⟩) hlook' hupd' hty
    (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)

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
    (hsize : v₂.sizeof = τ.sizeof)
    (hty : EqUpToRegions v₂.ty τ) :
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
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) (eqUpToRegions_stateValTy_iff.mpr hty))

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
    (hsize : v₂.sizeof = τ.sizeof)
    (hty : EqUpToRegions v₂.ty τ) :
    StateRel Ω (((Ω'.pushAbsList As_m).pushAbs
      { absId := absId₀, regions := regions₀, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_mid τ] }).pushAbs
      { absId := absId₁, regions := regions₁, vals := [.borrowMut ℓ_mid (.ignored τ), .loanMut ℓ₄ τ] }) := by
  have hupd₀_eq : Ω.update h (.borrowMut ℓ₀ v₂) = some Ω'₀ := by
    simpa [State.update, hlook] using hupd₀
  have hlook₁ : (Ω'₀.pushAbsList As_m).lookup h = some (.borrowMut ℓ₀ v₂) := by
    rw [State.lookup_pushAbsList_of_not_insideAbs hnotAbs, State.lookup_of_update hupd₀_eq]
  obtain ⟨Ω_mid₀, hupd_mid₀, _⟩ := State.update_lookup_self hlook (.borrowMut ℓ_mid v₂)
  have hstep₁ := reborrow_mutBorrow_after_sub (regions := regions₀)
    hnotAbs hlook hupd₀ hupd_mid₀ ih hfreshLoan_mid hfreshAbs₀ hsize hty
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
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) (eqUpToRegions_stateValTy_iff.mpr hty))

private theorem sharedBorrowsPrecise_side {Ω Ω' : State} {h h_loan₀ h_loan₁ : Hole}
    {ℓ₀ ℓ₁ ℓ₂ : Loan} {τ_b₀ τ_b₂ : Ty} {v₀ v₁ : Val} {σ : SymId} {τ : Ty}
    {absId₀ absId₁ : AbsId} {regions₀ regions₁ : List RegionVar}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some (.borrowShr ℓ₀ τ_b₀))
    (hupd : Ω.update h (.borrowShr ℓ₂ τ_b₂) = some Ω')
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
    (huniq_loan₀ : h_loan₀.UniqueAbsIn Ω)
    (hty_b : EqUpToRegions τ_b₀ τ_b₂)
    (hty₁ : EqUpToRegions v₁.ty τ) :
    StateRel Ω ((Ω'.pushAbs
      { absId := absId₀, regions := regions₀, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ₂ (.sym σ τ)] }).pushAbs
      { absId := absId₁, regions := regions₁, vals := [.borrowShr ℓ₁ τ] }) := by
  let A₀ : RegionAbs := { absId := absId₀, regions := regions₀, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ₂ (.sym σ τ)] }
  let A₁ : RegionAbs := { absId := absId₁, regions := regions₁, vals := [.borrowShr ℓ₁ τ] }
  obtain ⟨Ω₁, hupd₁, _⟩ := State.update_lookup_self hlook (.borrowShr ℓ₂ τ_b₀)
  have hstep₁ := StateRel.reborrowSharedBorrow_sym (absId := absId₀) (regions := regions₀)
    hloan₀ hplain₀ hlook hfreshLoan hfreshSym hfreshAbs₀ hupd₁ hsize₀ hty₀
    huniq_loan₀ (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
  obtain ⟨v₁', hloan₁', hty₁_eq⟩ := State.lookup_loanShr_of_update_borrowShr hlook hupd₁ hloan₁
  have hstep₂ : StateRel (Ω₁.pushAbs A₀) ((Ω₁.pushAbs A₀).pushAbs A₁) :=
    StateRel.le_fresh_sharedBorrow_abs (State.lookup_pushAbs_of_lookup hloan₁' A₀)
      (State.FreshAbsId.pushAbs (A := A₀) (State.FreshAbsId.of_update_not_insideAbs hnotAbs hupd₁ hfreshAbs₁) hneAbs)
      (hty₁_eq ▸ hty₁)
  have hstep₃ := borrowCongr_pushAbsList_of_not_insideAbs [A₀, A₁] hnotAbs hupd₁ hupd hty_b
  simp only [State.pushAbsList_cons, State.pushAbsList_nil] at hstep₃
  exact StateRel.trans (StateRel.trans hstep₁ hstep₂) hstep₃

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

  | @botLeft Ω_l Ω_r h τ₀ τ v As hnotInBor hnoOuter htoAbs hfresh_l hfresh_r hsize hty_bot hty_v =>
    rw [MarkedRegionAbs.map_projMarked_right_map_markRight]
    exact ⟨StateRel.trans
             (StateRel.botCongr hlook_l hupd_l hty_bot (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs))
             (le_intro_marked_other htoAbs
               (fun A hA => State.FreshAbsId.of_update_not_insideAbs hnotAbs hupd_l (hfresh_l A hA)) .left),
           StateRel.le_moveValue_toAbs hlook_r hnoOuter hnotInBor hnotAbs hupd_r htoAbs hfresh_r hsize hty_v⟩

  | @botRight Ω_l Ω_r h v τ₁ τ As hnotInBor hnoOuter htoAbs hfresh_l hfresh_r hsize hty_v hty_bot =>
    rw [MarkedRegionAbs.map_projMarked_left_map_markLeft]
    exact ⟨StateRel.le_moveValue_toAbs hlook_l hnoOuter hnotInBor hnotAbs hupd_l htoAbs hfresh_l hsize hty_v,
           StateRel.trans
             (StateRel.botCongr hlook_r hupd_r hty_bot (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs))
             (le_intro_marked_other htoAbs
               (fun A hA => State.FreshAbsId.of_update_not_insideAbs hnotAbs hupd_r (hfresh_r A hA)) .right)⟩

  | @mutBorrows Ω_l Ω_r Ω'_l₀ Ω'_r₀ h ℓ₀ ℓ₁ ℓ₂ v₀ v₁ v₂ τ absId regions As
      _ _ _ hupd_l₀ hupd_r₀ hfreshLoan_l hfreshLoan_r hfreshAbs_l hfreshAbs_r hsize hty ih =>
    obtain ⟨ih_l, ih_r⟩ := ih hnotAbs
      (by simp [State.lookup, hlook_l]) (by simp [State.lookup, hlook_r]) hupd_l₀ hupd_r₀
    simp only [List.map_append, List.map_cons, List.map_nil, State.pushAbsList_append,
      State.pushAbsList_singleton, MarkedRegionAbs.projMarked, List.filterMap_cons,
      List.filterMap_nil, MarkedVal.projMarked_left_left, MarkedVal.projMarked_right_left,
      MarkedVal.projMarked_left_right, MarkedVal.projMarked_right_right,
      MarkedVal.projMarked_unmarked]
    exact ⟨reborrow_mutBorrow_after_sub hnotAbs hlook_l hupd_l₀ hupd_l ih_l hfreshLoan_l hfreshAbs_l hsize hty,
           reborrow_mutBorrow_after_sub hnotAbs hlook_r hupd_r₀ hupd_r ih_r hfreshLoan_r hfreshAbs_r hsize hty⟩

  | @sharedBorrows Ω_l Ω_r h h_loan₀ h_loan₁ ℓ₀ ℓ₁ ℓ₂ τ_b₀ τ_b₁ τ_b₂ v₀ v₁ σ₀ σ₁ τ₀ τ₁
      absId₀ absId₁ regions₀ regions₁
      hloan₀ hloan₁ hplain₀ hplain₁ hfreshLoan_l hfreshLoan_r hfreshSym₀ hfreshSym₁
      hfreshAbs₀_l hfreshAbs₀_r hfreshAbs₁_l hfreshAbs₁_r hneAbs hsize₀ hsize₁ hty₀ hty₁
      huniq_loan₀ huniq_loan₁ hty_b₀ hty_b₁ =>
    simp only [List.map_cons, List.map_nil, State.pushAbsList_cons, State.pushAbsList_nil,
      MarkedRegionAbs.projMarked, List.filterMap_cons, List.filterMap_nil,
      MarkedVal.projMarked_left_left, MarkedVal.projMarked_right_left,
      MarkedVal.projMarked_left_right, MarkedVal.projMarked_right_right]
    obtain ⟨Ω_l₁, hupd_l₁, _⟩ := State.update_lookup_self hlook_l (.borrowShr ℓ₂ τ_b₀)
    obtain ⟨Ω_r₁, hupd_r₁, _⟩ := State.update_lookup_self hlook_r (.borrowShr ℓ₂ τ_b₁)
    let A₀_l : RegionAbs := { absId := absId₀, regions := regions₀, vals := [.borrowShr ℓ₀ τ₀, .loanShr ℓ₂ (.sym σ₀ τ₀)] }
    let A₁_empty : RegionAbs := { absId := absId₁, regions := regions₁, vals := [] }
    let A₀_empty : RegionAbs := { absId := absId₀, regions := regions₀, vals := [] }
    let A₁_r : RegionAbs := { absId := absId₁, regions := regions₁, vals := [.borrowShr ℓ₁ τ₁, .loanShr ℓ₂ (.sym σ₁ τ₁)] }
    have hstep_l₁ := StateRel.reborrowSharedBorrow_sym (absId := absId₀) (regions := regions₀)
      hloan₀ hplain₀ hlook_l hfreshLoan_l hfreshSym₀ hfreshAbs₀_l hupd_l₁ hsize₀ hty₀
      huniq_loan₀ (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
    have hstep_l₂ : StateRel (Ω_l₁.pushAbs A₀_l) ((Ω_l₁.pushAbs A₀_l).pushAbs A₁_empty) :=
      StateRel.le_intro_empty_abs (State.FreshAbsId.pushAbs (State.FreshAbsId.of_update_not_insideAbs hnotAbs hupd_l₁ hfreshAbs₁_l) hneAbs)
    have hstep_l₃ := borrowCongr_pushAbsList_of_not_insideAbs [A₀_l, A₁_empty] hnotAbs hupd_l₁ hupd_l hty_b₀
    have hstep_r₁ : StateRel Ω_r (Ω_r.pushAbs A₀_empty) :=
      StateRel.le_intro_empty_abs hfreshAbs₀_r
    have hstep_r₂ := StateRel.reborrowSharedBorrow_sym (absId := absId₁) (regions := regions₁)
      (State.lookup_pushAbs_of_lookup hloan₁ A₀_empty) hplain₁
      ((State.lookup_pushAbs_of_not_insideAbs hnotAbs A₀_empty).trans hlook_r)
      (hfreshLoan_r.pushAbs rfl) (hfreshSym₁.pushAbs rfl)
      (State.FreshAbsId.pushAbs hfreshAbs₁_r hneAbs)
      (State.update_pushAbs_of_not_insideAbs hnotAbs hupd_r₁ A₀_empty) hsize₁ hty₁
      (Hole.UniqueAbsIn.pushAbs_of_lookup_freshAbsId huniq_loan₁ hloan₁ hfreshAbs₀_r)
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
    have hstep_r₃ := borrowCongr_pushAbsList_of_not_insideAbs [A₀_empty, A₁_r] hnotAbs hupd_r₁ hupd_r hty_b₁
    simp only [State.pushAbsList_cons, State.pushAbsList_nil] at hstep_l₃ hstep_r₃
    exact ⟨StateRel.trans (StateRel.trans hstep_l₁ hstep_l₂) hstep_l₃,
           StateRel.trans (StateRel.trans hstep_r₁ hstep_r₂) hstep_r₃⟩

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

  | @sharedLoanLeft Ω_l Ω_r Ω_r₀ h ℓ ℓ' v₀ v₁ v₂ As _ hcan₁ hfreshLoan_r hupd_r_init _ hnotLoanShr hnotStepShr ih =>
    have hupd_r₀ : Ω_r₀.update h v₂ = some Ω'_r := by rwa [State.update_idem hupd_r_init]
    obtain ⟨ih_l, ih_r⟩ := ih hnotAbs hlook_l (State.lookup_of_update hupd_r_init) hupd_l hupd_r₀
    exact ⟨ih_l, StateRel.trans (StateRel.freshSharedLoan hlook_r hfreshLoan_r hupd_r_init hnotLoanShr
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) hnotStepShr hcan₁) ih_r⟩

  | @sharedLoanRight Ω_l Ω_r Ω_l₀ h ℓ ℓ' v₀ v₀_shr v₂ As hcan₀ _ hfreshLoan_l hupd_l_init _ hnotLoanShr hnotStepShr ih =>
    have hupd_l₀ : Ω_l₀.update h v₂ = some Ω'_l := by rwa [State.update_idem hupd_l_init]
    obtain ⟨ih_l, ih_r⟩ := ih hnotAbs (State.lookup_of_update hupd_l_init) hlook_r hupd_l₀ hupd_r
    exact ⟨StateRel.trans (StateRel.freshSharedLoan hlook_l hfreshLoan_l hupd_l_init hnotLoanShr
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) hnotStepShr hcan₀) ih_l, ih_r⟩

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

  | sameMutBorrow h _ ih =>
    exact ih hnotAbs (by simp [State.lookup, hlook_l]) (by simp [State.lookup, hlook_r])
      (by simpa [State.update, hlook_l] using hupd_l) (by simpa [State.update, hlook_r] using hupd_r)

  | sameSharedLoan h _ _ _ ih =>
    exact ih hnotAbs (by simp [State.lookup, hlook_l]) (by simp [State.lookup, hlook_r])
      (by simpa [State.update, hlook_l] using hupd_l) (by simpa [State.update, hlook_r] using hupd_r)

  | @mutBorrowsPrecise Ω_l Ω_r Ω'_l₀ Ω'_r₀ h ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ v₀ v₁ v₂ τ absId₀ absId₁ regions₀ regions₁ As
      _ _ _ hupd_l₀ hupd_r₀ hfreshLoan₂_l hfreshLoan₃_r hfreshLoan₄_l hfreshLoan₄_r
      hneLoan_l hneLoan_r hfreshAbs₀_l hfreshAbs₀_r hfreshAbs₁_l hfreshAbs₁_r hneAbs hsize hty ih =>
    obtain ⟨ih_l, ih_r⟩ := ih hnotAbs
      (by simp [State.lookup, hlook_l]) (by simp [State.lookup, hlook_r]) hupd_l₀ hupd_r₀
    simp only [List.map_append, List.map_cons, List.map_nil, State.pushAbsList_append,
      State.pushAbsList_cons, State.pushAbsList_nil, MarkedRegionAbs.projMarked,
      List.filterMap_cons, List.filterMap_nil, MarkedVal.projMarked_left_left,
      MarkedVal.projMarked_right_left, MarkedVal.projMarked_left_right,
      MarkedVal.projMarked_right_right, MarkedVal.projMarked_unmarked]
    exact ⟨reborrow_mutBorrow_precise_after_sub hnotAbs hlook_l hupd_l₀ hupd_l ih_l
             hfreshLoan₂_l hfreshLoan₄_l hneLoan_l hfreshAbs₀_l hfreshAbs₁_l hneAbs hsize hty,
           reborrow_mutBorrow_precise_after_sub hnotAbs hlook_r hupd_r₀ hupd_r ih_r
             hfreshLoan₃_r hfreshLoan₄_r hneLoan_r hfreshAbs₀_r hfreshAbs₁_r hneAbs hsize hty⟩

  | @sharedBorrowsPrecise Ω_l Ω_r h h_loan₀_l h_loan₁_l h_loan₀_r h_loan₁_r ℓ₀ ℓ₁ ℓ₂
      τ_b₀ τ_b₁ τ_b₂ v₀_l v₁_l v₀_r v₁_r σ τ absId₀ absId₁ regions₀ regions₁
      hloan₀_l hloan₁_l hloan₀_r hloan₁_r hplain₀ hplain₁
      hfreshLoan_l hfreshLoan_r hfreshSym_l hfreshSym_r
      hfreshAbs₀_l hfreshAbs₀_r hfreshAbs₁_l hfreshAbs₁_r hneAbs hsize₀ hsize₁ hty₀ hty₁
      huniq_loan₀_l huniq_loan₁_r hty_b₀ hty_b₁ hty₁_l hty₀_r =>
    simp only [List.map_cons, List.map_nil, State.pushAbsList_cons, State.pushAbsList_nil,
      MarkedRegionAbs.projMarked, List.filterMap_cons, List.filterMap_nil,
      MarkedVal.projMarked_left_left, MarkedVal.projMarked_right_left,
      MarkedVal.projMarked_left_right, MarkedVal.projMarked_right_right,
      MarkedVal.projMarked_unmarked]
    exact ⟨sharedBorrowsPrecise_side hnotAbs hlook_l hupd_l hloan₀_l hloan₁_l hplain₀
             hfreshLoan_l hfreshSym_l hfreshAbs₀_l hfreshAbs₁_l hneAbs hsize₀ hty₀ huniq_loan₀_l hty_b₀ hty₁_l,
           sharedBorrowsPrecise_side hnotAbs hlook_r hupd_r hloan₁_r hloan₀_r hplain₁
             hfreshLoan_r hfreshSym_r hfreshAbs₀_r hfreshAbs₁_r hneAbs hsize₁ hty₁ huniq_loan₁_r hty_b₁ hty₀_r⟩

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

  /-- `MergeMarkedAbs-Shared`: cancels `{ mark := mark, val := borrow^s ℓ τ }` in `A₁` against
      `{ mark := mark, val := loan^s ℓ v }` in `A₀` carrying the same marker `mark`. -/
  | sharedCancel {A₀ A₁ A : MarkedRegionAbs} (mark : Option JoinSide)
      {ℓ : Loan} {τ : Ty} {v : Val} {pre₁ suf₁ : List MarkedVal}
      (hloan : ({ mark := mark, val := .loanShr ℓ v } : MarkedVal) ∈ A₀.vals)
      (hvals₁ : A₁.vals = pre₁ ++ [{ mark := mark, val := .borrowShr ℓ τ }] ++ suf₁)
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
  | @sharedCancel A₀ A₁ A mark ℓ τ v pre₁ suf₁ hloan hvals₁ _ ih =>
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
      `A ({ mark := m₀, val := borrow^s ℓ τ₀ }) ({ mark := m₁, val := borrow^s ℓ τ₁ }) ⇝
       A ({ mark := joinMark m₀ m₁, val := borrow^s ℓ τ₂ })`
      when `EqUpToRegions τ₀ τ₂`, `EqUpToRegions τ₁ τ₂`, and every projection `s` retaining both
      borrows (`s.keepsMark m₀ && s.keepsMark m₁`) contains a backing shared loan `loan^s ℓ _`. -/
  | dupSharedBorrow {Ω : MarkedState} {A : MarkedRegionAbs} (m₀ m₁ : Option JoinSide) {ℓ : Loan}
      {τ₀ τ₁ τ₂ : Ty} {pre mid suf : List MarkedVal}
      (hA : Ω.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [{ mark := m₀, val := .borrowShr ℓ τ₀ }] ++ mid ++
        [{ mark := m₁, val := .borrowShr ℓ τ₁ }] ++ suf)
      (hloan : ∀ s : JoinSide, s.keepsMark m₀ = Bool.true → s.keepsMark m₁ = Bool.true →
        ∃ h_loan v_loan, (Ω.projMarked s).lookup h_loan = some (.loanShr ℓ v_loan) := by
          intro s h₀ h₁; cases s <;> simp [JoinSide.keepsMark] at h₀ h₁)
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide)
      (hty₀ : EqUpToRegions τ₀ τ₂ := by first | exact .refl _ | decide | assumption)
      (hty₁ : EqUpToRegions τ₁ τ₂ := by first | exact .refl _ | decide | assumption) :
      Collapse Ω
        (Ω.updateAbsVals A.absId
          (pre ++ [{ mark := joinMark m₀ m₁, val := .borrowShr ℓ τ₂ }] ++ mid ++ suf))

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
      `A ({ mark := some side, val := borrow^s ℓ τ₀ }) ⇝ A (borrow^s ℓ τ)`
      when `loan^s ℓ _` is live in both projections of `Ω` (e.g. an unmarked shared loan in `Ω`). -/
  | unmarkedSharedLoan {Ω : MarkedState} {A : MarkedRegionAbs} (side : JoinSide) {ℓ : Loan}
      {τ₀ τ : Ty} {h_loan_l h_loan_r : Hole} {v_l v_r : Val} {pre suf : List MarkedVal}
      (hA : Ω.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [{ mark := some side, val := .borrowShr ℓ τ₀ }] ++ suf)
      (hloan_l : (Ω.projMarked .left).lookup h_loan_l = some (.loanShr ℓ v_l))
      (hloan_r : (Ω.projMarked .right).lookup h_loan_r = some (.loanShr ℓ v_r))
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide)
      (hty₀ : EqUpToRegions τ₀ τ := by first | exact .refl _ | decide | assumption)
      (hty_l : side = .right → EqUpToRegions v_l.ty τ := by intro h; first | cases h | exact .refl _ | decide | assumption)
      (hty_r : side = .left → EqUpToRegions v_r.ty τ := by intro h; first | cases h | exact .refl _ | decide | assumption) :
      Collapse Ω
        ((Ω.removeAbs A.absId).pushAbs
          { A with vals := pre ++ [MarkedVal.unmarked (.borrowShr ℓ τ)] ++ suf })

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

private theorem borrowCongr_in_abs {Ω : State} {A : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty}
    {pre_m suf_m : List Val}
    (hfind : Ω.findAbs? A.absId = some A)
    (hvals : A.vals = pre_m ++ (.borrowShr ℓ τ₁ :: suf_m))
    (huniq : Ω.UniqueAbsAt A.absId)
    (hty : EqUpToRegions τ₁ τ₂) :
    StateRel Ω (Ω.updateAbsVals A.absId (pre_m ++ (.borrowShr ℓ τ₂ :: suf_m))) :=
  StateRel.borrowCongr (ℓ := ℓ) (Or.inl ⟨rfl, rfl⟩)
    (h := .abs A.absId pre_m.length)
    (by simp only [State.lookup, hfind, hvals, getElem?_append_cons])
    (by simp only [State.update, hfind, hvals, length_lt_append_cons, ↓reduceIte, set_append_cons])
    hty
    (by simpa [Hole.UniqueAbsIn, Hole.absId?] using huniq)

private theorem removeAbs_updateAbsVals_self (Ω : State) (id : AbsId) (vals : List Val) :
    (Ω.updateAbsVals id vals).removeAbs id = Ω.removeAbs id := by
  refine State.ext (fun _ => rfl) ?_
  simp only [State.removeAbs, State.updateAbsVals]
  induction Ω.abs with
  | nil => rfl
  | cons B Bs ih =>
    by_cases h : B.absId = id <;> simpa [h] using ih

private theorem perm_dup_adj (v₀ v₁ : Val) (pre mid suf : List Val) :
    (pre ++ (v₀ :: mid) ++ (v₁ :: suf)).Perm (pre ++ [v₀, v₁] ++ (mid ++ suf)) := by
  simpa [List.append_assoc] using (((perm_append_singleton v₁ mid).append_right suf).cons v₀).append_left pre

private theorem freshAbsId_removeAbs (Ω : State) (id : AbsId) :
    (Ω.removeAbs id).FreshAbsId id := by
  rintro ⟨C, hC, rfl⟩
  exact absurd rfl (bne_iff_ne.mp (List.mem_filter.mp hC).2)

private theorem merge_fresh_right {Ω : State} {B : RegionAbs} {freshId : AbsId} {extra : List Val}
    (hfind : Ω.findAbs? B.absId = some B)
    (huniq : Ω.UniqueAbsAt B.absId)
    (hfresh : Ω.FreshAbsId freshId)
    (hstep₁ : StateRel Ω (Ω.pushAbs { absId := freshId, regions := [], vals := extra })) :
    StateRel Ω ((Ω.removeAbs B.absId).pushAbs { B with vals := B.vals ++ extra }) := by
  let F : RegionAbs := { absId := freshId, regions := [], vals := extra }
  let B' : RegionAbs := { B with vals := B.vals ++ extra }
  have hne : B.absId ≠ freshId := fun hEq =>
    hfresh ⟨B, List.mem_of_find?_eq_some hfind, hEq⟩
  have hrem : ((Ω.pushAbs F).removeAbs B.absId).removeAbs freshId = Ω.removeAbs B.absId := by
    refine State.ext (fun _ => rfl) ?_
    simp only [State.removeAbs, State.pushAbs_abs, F, List.filter_append, List.filter_cons,
      bne_iff_ne.mpr hne.symm, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, List.filter_nil,
      List.append_nil]
    rw [List.filter_eq_self]
    intro C hC
    exact bne_iff_ne.mpr fun hEq => hfresh ⟨C, (List.mem_filter.mp hC).1, hEq⟩
  have hstep₂ : StateRel (Ω.pushAbs F) ((((Ω.pushAbs F).removeAbs B.absId).removeAbs F.absId).pushAbs B') :=
    StateRel.mergeAbs
      (State.findAbs?_pushAbs_of_some hfind F)
      (State.findAbs?_pushAbs_self_join F hfresh)
      hne
      (by simpa [F, B'] using MergeAbs.union B F B.absId)
      (huniq.pushAbs_of_ne hne.symm)
      (State.UniqueAbsAt.pushAbs_of_freshAbsId hfresh)
      (by dsimp [F, B']; rw [hrem]; exact freshAbsId_removeAbs Ω B.absId)
      (by
        intro ℓ' h₁ h₂
        obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
        exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ hw) hw_con))
      (by
        intro ℓ' h₁ h₂
        obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
        exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_left _ hw) hw_con))
  dsimp [F] at hstep₂
  rw [hrem] at hstep₂
  exact StateRel.trans hstep₁ hstep₂

/-- **Lemma E.4 (`Collapse.preserves_rel` / `collapse_le`, Appendix E.2, page 85 of arXiv:2404.02680)**:
    If `Ω ⇝ Ω'` (`Collapse Ω Ω'`), then for both projections `m ∈ {.left, .right}`,
    `StateRel (Ω.projMarked m) (Ω'.projMarked m)` (`proj_marked m Ω ≤ proj_marked m Ω'`). -/
theorem Collapse.preserves_rel {Ω Ω' : MarkedState} (hcol : Collapse Ω Ω') (m : JoinSide) :
    StateRel (Ω.projMarked m) (Ω'.projMarked m) := by
  cases hcol with
  | dupMutBorrow hA hmarks hvals huniq | dupMutLoan hA hmarks hvals huniq
  | dupSharedLoanSame hA hmarks hvals huniq =>
    exact collapse_dup_preserves_rel hA hmarks hvals huniq m
  | @dupSharedBorrow A m₀ m₁ ℓ τ₀ τ₁ τ₂ pre mid suf hA hvals hloan huniq hty₀ hty₁ =>
    rw [MarkedState.projMarked_updateAbsVals]
    have hfind_m : (Ω.projMarked m).findAbs? (A.projMarked m).absId = some (A.projMarked m) := by
      simp [MarkedState.findAbs?_projMarked, hA]
    have huniq_m : (Ω.projMarked m).UniqueAbsAt A.absId :=
      (MarkedState.uniqueAbsAt_projMarked m Ω A.absId).mpr huniq
    let pre_s := pre.filterMap (MarkedVal.projMarked m)
    let mid_s := mid.filterMap (MarkedVal.projMarked m)
    let suf_s := suf.filterMap (MarkedVal.projMarked m)
    cases hk₀ : m.keepsMark m₀ <;> cases hk₁ : m.keepsMark m₁
    · have hrhs : (pre ++ [({ mark := joinMark m₀ m₁, val := .borrowShr ℓ τ₂ } : MarkedVal)] ++ mid ++ suf).filterMap (MarkedVal.projMarked m) =
          (A.projMarked m).vals := by
        simp [MarkedRegionAbs.projMarked, hvals, MarkedVal.projMarked_eq_if_keepsMark, hk₀, hk₁, List.filterMap_append, List.append_assoc]
      rw [hrhs, ← MarkedRegionAbs.projMarked_absId m A, State.updateAbsVals_self_of_findAbs? hfind_m (by simpa using huniq_m)]
      exact StateRel.refl _
    · have hrhs : (pre ++ [({ mark := joinMark m₀ m₁, val := .borrowShr ℓ τ₂ } : MarkedVal)] ++ mid ++ suf).filterMap (MarkedVal.projMarked m) =
          pre_s ++ (.borrowShr ℓ τ₂ :: (mid_s ++ suf_s)) := by
        simp [MarkedVal.projMarked_eq_if_keepsMark, hk₀, hk₁, pre_s, mid_s, suf_s, List.filterMap_append, List.append_assoc]
      rw [hrhs]
      have hperm : (A.projMarked m).vals.Perm (pre_s ++ (.borrowShr ℓ τ₁ :: (mid_s ++ suf_s))) := by
        simpa [MarkedRegionAbs.projMarked, hvals, MarkedVal.projMarked_eq_if_keepsMark, hk₀, hk₁,
          pre_s, mid_s, suf_s, List.filterMap_append, List.append_assoc] using perm_mid_singleton (.borrowShr ℓ τ₁) pre_s mid_s suf_s
      have hstep₁ := StateRel.absPerm hfind_m hperm (by simpa using huniq_m)
      let A_mid : RegionAbs := { A.projMarked m with vals := pre_s ++ (.borrowShr ℓ τ₁ :: (mid_s ++ suf_s)) }
      have hstep₂ := borrowCongr_in_abs (A := A_mid)
        (State.findAbs?_updateAbsVals_self hfind_m A_mid.vals) rfl (by simpa [A_mid] using huniq_m) hty₁
      simp only [MarkedRegionAbs.projMarked_absId, A_mid, State.updateAbsVals_updateAbsVals] at hstep₁ hstep₂
      exact StateRel.trans hstep₁ hstep₂
    · have hrhs : (pre ++ [({ mark := joinMark m₀ m₁, val := .borrowShr ℓ τ₂ } : MarkedVal)] ++ mid ++ suf).filterMap (MarkedVal.projMarked m) =
          pre_s ++ (.borrowShr ℓ τ₂ :: (mid_s ++ suf_s)) := by
        simp [MarkedVal.projMarked_eq_if_keepsMark, hk₀, hk₁, pre_s, mid_s, suf_s, List.filterMap_append, List.append_assoc]
      rw [hrhs, ← MarkedRegionAbs.projMarked_absId m A]
      exact borrowCongr_in_abs hfind_m
        (by simp [MarkedRegionAbs.projMarked, hvals, MarkedVal.projMarked_eq_if_keepsMark, hk₀, hk₁,
          pre_s, mid_s, suf_s, List.filterMap_append, List.append_assoc])
        (by simpa using huniq_m) hty₀
    · obtain ⟨h_loan, v_loan, hlook⟩ := hloan m hk₀ hk₁
      have hperm : (A.projMarked m).vals.Perm (pre_s ++ [.borrowShr ℓ τ₀, .borrowShr ℓ τ₁] ++ (mid_s ++ suf_s)) := by
        simpa [MarkedRegionAbs.projMarked, hvals, MarkedVal.projMarked_eq_if_keepsMark, hk₀, hk₁,
          pre_s, mid_s, suf_s, List.filterMap_append, List.append_assoc] using
            perm_dup_adj (.borrowShr ℓ τ₀) (.borrowShr ℓ τ₁) pre_s mid_s suf_s
      obtain ⟨h_loan', _, _, _, _, _, hloan', _⟩ :=
        StateRel.lookup_update_of_absPerm hfind_m hperm hlook (by simpa using huniq_m)
      have hstep₁ := StateRel.absPerm hfind_m hperm (by simpa using huniq_m)
      let A_mid : RegionAbs := { A.projMarked m with vals := pre_s ++ [.borrowShr ℓ τ₀, .borrowShr ℓ τ₁] ++ (mid_s ++ suf_s) }
      have hstep₂ := StateRel.absEndDupSharedBorrow
        (A := A_mid) (ℓ := ℓ) (τ₁ := τ₀) (τ₂ := τ₁) (pre := pre_s) (suf := mid_s ++ suf_s)
        (State.findAbs?_updateAbsVals_self hfind_m A_mid.vals) rfl ⟨h_loan', v_loan, hloan'⟩
        (by simpa [A_mid] using huniq_m)
      let A_mid₂ : RegionAbs := { A.projMarked m with vals := pre_s ++ (.borrowShr ℓ τ₀ :: (mid_s ++ suf_s)) }
      have hstep₃ := borrowCongr_in_abs (A := A_mid₂)
        (State.findAbs?_updateAbsVals_self hfind_m A_mid₂.vals) rfl (by simpa [A_mid₂] using huniq_m) hty₀
      simp only [MarkedRegionAbs.projMarked_absId, A_mid, A_mid₂, State.updateAbsVals_updateAbsVals,
        List.append_assoc, List.cons_append, List.nil_append] at hstep₁ hstep₂ hstep₃
      have hrhs : (pre ++ [({ mark := joinMark m₀ m₁, val := .borrowShr ℓ τ₂ } : MarkedVal)] ++ mid ++ suf).filterMap (MarkedVal.projMarked m) =
          pre_s ++ (.borrowShr ℓ τ₂ :: (mid_s ++ suf_s)) := by
        simp [MarkedVal.projMarked_eq_if_keepsMark, hk₀, hk₁, pre_s, mid_s, suf_s, List.filterMap_append, List.append_assoc]
      rw [hrhs]
      exact StateRel.trans (StateRel.trans hstep₁ hstep₂) hstep₃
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
    have step_after_mid : ∀ {u : Val},
        (A.projMarked m).vals = (pre_m ++ mid_m) ++ (.loanShr ℓ u :: suf_m) →
        u.isPlainVal = Bool.true → (Ω.projMarked m).FreshSym σ → u.sizeof = τ.sizeof → u.ty = τ →
        StateRel (Ω.projMarked m) ((Ω.projMarked m).updateAbsVals A.absId (pre_m ++ (.loanShr ℓ (.sym σ τ) :: (mid_m ++ suf_m)))) := by
      intro u hvals_u hp hf hsz hty
      let vs_mid := (pre_m ++ mid_m) ++ (.loanShr ℓ (.sym σ τ) :: suf_m)
      let A_mid : RegionAbs := { A.projMarked m with vals := vs_mid }
      have hstep₂ := StateRel.absPerm (A := A_mid) (State.findAbs?_updateAbsVals_self hfind_m vs_mid)
        (by simpa [A_mid, vs_mid, List.append_assoc] using perm_mid_singleton (.loanShr ℓ (.sym σ τ)) pre_m mid_m suf_m)
        (by simpa [A_mid] using huniq_m)
      simp only [A_mid, MarkedRegionAbs.projMarked_absId, State.updateAbsVals_updateAbsVals] at hstep₂
      exact StateRel.trans (toSymbolic_in_abs hfind_m hvals_u hp hf huniq_m hsz hty) hstep₂
    rcases hmarks with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases m
    · exact toSymbolic_in_abs hfind_m (by simp [MarkedRegionAbs.projMarked, MarkedVal.projMarked, MarkedVal.left, MarkedVal.right, hvals, pre_m, mid_m, suf_m, List.filterMap_append, List.append_assoc]) hplain₀ hfresh_l huniq_m hsize₀ hty₀
    · exact step_after_mid (by simp [MarkedRegionAbs.projMarked, MarkedVal.projMarked, MarkedVal.left, MarkedVal.right, hvals, pre_m, mid_m, suf_m, List.filterMap_append, List.append_assoc]) hplain₁ hfresh_r hsize₁ hty₁
    · exact step_after_mid (by simp [MarkedRegionAbs.projMarked, MarkedVal.projMarked, MarkedVal.left, MarkedVal.right, hvals, pre_m, mid_m, suf_m, List.filterMap_append, List.append_assoc]) hplain₀ hfresh_l hsize₀ hty₀
    · exact toSymbolic_in_abs hfind_m (by simp [MarkedRegionAbs.projMarked, MarkedVal.projMarked, MarkedVal.left, MarkedVal.right, hvals, pre_m, mid_m, suf_m, List.filterMap_append, List.append_assoc]) hplain₁ hfresh_r huniq_m hsize₁ hty₁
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
  | @unmarkedSharedLoan A side ℓ τ₀ τ h_loan_l h_loan_r v_l v_r pre suf hA hvals hloan_l hloan_r huniq hty₀ hty_l hty_r =>
    rw [MarkedState.projMarked_pushAbs, MarkedState.projMarked_removeAbs]
    let Ω_m := Ω.projMarked m
    let A_m := A.projMarked m
    have hfind_m : Ω_m.findAbs? A_m.absId = some A_m := by
      simp [Ω_m, A_m, MarkedState.findAbs?_projMarked, hA]
    have huniq_m : Ω_m.UniqueAbsAt A_m.absId :=
      (MarkedState.uniqueAbsAt_projMarked m Ω A.absId).mpr huniq
    by_cases hm : m = side
    · subst hm
      let pre_s := pre.filterMap (MarkedVal.projMarked m)
      let suf_s := suf.filterMap (MarkedVal.projMarked m)
      let A_m' : RegionAbs := { A_m with vals := pre_s ++ (.borrowShr ℓ τ :: suf_s) }
      let Ω_m' := Ω_m.updateAbsVals A_m.absId A_m'.vals
      have hstep₀ : StateRel Ω_m Ω_m' :=
        borrowCongr_in_abs hfind_m
          (by simp [A_m, MarkedRegionAbs.projMarked, hvals, MarkedVal.projMarked, pre_s, suf_s,
            List.filterMap_append, List.append_assoc]) huniq_m hty₀
      obtain ⟨freshId, _, hfresh'⟩ := Ω_m'.exists_fresh_absId_gt 0
      have hstep₁ : StateRel Ω_m' ((Ω_m'.removeAbs A_m'.absId).pushAbs { A_m' with vals := A_m'.vals ++ [] }) :=
        merge_fresh_right (State.findAbs?_updateAbsVals_self hfind_m A_m'.vals)
          (by simpa [Ω_m', A_m'] using huniq_m) hfresh' (StateRel.le_intro_empty_abs hfresh')
      simp only [List.append_nil, Ω_m', A_m', removeAbs_updateAbsVals_self] at hstep₁
      have hrhs : ({ A with vals := pre ++ [MarkedVal.unmarked (.borrowShr ℓ τ)] ++ suf }).projMarked m = A_m' := by
        simp [A_m', A_m, MarkedRegionAbs.projMarked, MarkedVal.projMarked, MarkedVal.unmarked,
          pre_s, suf_s, List.filterMap_append, List.append_assoc]
      rw [hrhs, ← MarkedRegionAbs.projMarked_absId m A]
      exact StateRel.trans hstep₀ hstep₁
    · obtain ⟨freshId, _, hfresh⟩ := Ω_m.exists_fresh_absId_gt 0
      have hne : (side == m) = Bool.false := beq_false_of_ne (Ne.symm hm)
      let pre_o := pre.filterMap (MarkedVal.projMarked m)
      let suf_o := suf.filterMap (MarkedVal.projMarked m)
      have hvals_o : A_m.vals = pre_o ++ suf_o := by
        simp [A_m, MarkedRegionAbs.projMarked, hvals, MarkedVal.projMarked, hne,
          pre_o, suf_o, List.filterMap_append, List.append_assoc]
      have hloan_o : ∃ h_loan v_loan, Ω_m.lookup h_loan = some (.loanShr ℓ v_loan) ∧ EqUpToRegions v_loan.ty τ := by
        cases m <;> cases side
        · exact absurd rfl hm
        · exact ⟨h_loan_l, v_l, hloan_l, hty_l rfl⟩
        · exact ⟨h_loan_r, v_r, hloan_r, hty_r rfl⟩
        · exact absurd rfl hm
      obtain ⟨h_loan_o, v_o, hlook_o, hty_o⟩ := hloan_o
      let B' : RegionAbs := { A_m with vals := A_m.vals ++ [.borrowShr ℓ τ] }
      have hstep₁ : StateRel Ω_m ((Ω_m.removeAbs A_m.absId).pushAbs B') :=
        merge_fresh_right hfind_m huniq_m hfresh (StateRel.le_fresh_sharedBorrow_abs hlook_o hfresh hty_o)
      have hfresh_rem : (Ω_m.removeAbs A_m.absId).FreshAbsId B'.absId :=
        freshAbsId_removeAbs Ω_m A_m.absId
      have hperm : B'.vals.Perm (pre_o ++ (.borrowShr ℓ τ :: suf_o)) := by
        simp only [B', hvals_o, List.append_assoc]
        exact (perm_append_singleton (.borrowShr ℓ τ) suf_o).append_left pre_o
      have hstep₂ := StateRel.absPerm
        (State.findAbs?_pushAbs_self_join B' hfresh_rem) hperm
        (State.UniqueAbsAt.pushAbs_of_freshAbsId hfresh_rem)
      rw [State.updateAbsVals_pushAbs_self B' _ hfresh_rem] at hstep₂
      have hrhs : ({ A with vals := pre ++ [MarkedVal.unmarked (.borrowShr ℓ τ)] ++ suf }).projMarked m =
          { B' with vals := pre_o ++ (.borrowShr ℓ τ :: suf_o) } := by
        simp [B', A_m, MarkedRegionAbs.projMarked, MarkedVal.unmarked, MarkedVal.projMarked,
          pre_o, suf_o, List.filterMap_append, List.append_assoc]
      rw [hrhs, ← MarkedRegionAbs.projMarked_absId m A]
      exact StateRel.trans hstep₁ hstep₂
  | @elimSharedLoan A side ℓ v pre suf hA hvals hv hnoBor hfreshLoan huniq =>
    rw [MarkedState.projMarked_updateAbsVals]
    have hfind_m : (Ω.projMarked m).findAbs? (A.projMarked m).absId = some (A.projMarked m) := by
      simp [MarkedState.findAbs?_projMarked, hA]
    have huniq_m : (Ω.projMarked m).UniqueAbsAt (A.projMarked m).absId :=
      (MarkedState.uniqueAbsAt_projMarked m Ω A.absId).mpr huniq
    by_cases hm : m = side
    · subst hm
      let Ω_s := Ω.projMarked m
      let pre_s := pre.filterMap (MarkedVal.projMarked m)
      let suf_s := suf.filterMap (MarkedVal.projMarked m)
      have hvals_s : (A.projMarked m).vals = pre_s ++ (.loanShr ℓ v :: suf_s) := by
        simp [MarkedRegionAbs.projMarked, hvals, MarkedVal.projMarked, pre_s, suf_s, List.filterMap_append, List.append_assoc]
      have hfresh_ps : (Ω_s.updateAbsVals A.absId (pre_s ++ suf_s)).FreshLoan ℓ := by
        simpa [MarkedState.projMarked_updateAbsVals, Ω_s, pre_s, suf_s, List.filterMap_append] using hfreshLoan
      let Ω_mid := Ω_s.updateAbsVals A.absId (pre_s ++ (v :: suf_s))
      have hfind_s : Ω_s.findAbs? A.absId = some (A.projMarked m) := hfind_m
      have hfresh_mid : Ω_mid.FreshLoan ℓ := by
        rintro (h_env | ⟨B, hB, hcon⟩)
        · exact hfresh_ps (Or.inl h_env)
        · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
          refine hfresh_ps (Or.inr ⟨if C.absId == A.absId then { C with vals := pre_s ++ suf_s } else C,
            List.mem_map_of_mem hC, ?_⟩)
          by_cases hC_id : C.absId == A.absId
          · simp only [hC_id, ↓reduceIte, RegionAbs.containsLoan, List.any_append, List.any_cons,
              Val.containsLoan_false_of_hasNoLoansOrBorrows hv ℓ] at hcon ⊢
            exact hcon
          · simpa [hC_id] using hcon
      have hstep₁ : StateRel Ω_s Ω_mid :=
        StateRel.absEndSharedLoan (h := .abs A.absId pre_s.length) (v := v) rfl
          (by simp only [State.lookup, hfind_s, hvals_s, getElem?_append_cons]) hnoBor
          (by simp only [State.update, hfind_s, hvals_s, length_lt_append_cons, ↓reduceIte, set_append_cons, Ω_mid])
          hfresh_mid (by simpa [Hole.UniqueAbsIn, Hole.absId?] using huniq_m)
      let A_mid : RegionAbs := { A.projMarked m with vals := pre_s ++ (v :: suf_s) }
      have hstep₂ := StateRel.absClearValue (Ω_l := Ω_mid) (A := A_mid) (v := v)
        (pre := pre_s) (suf := suf_s) (State.findAbs?_updateAbsVals_self hfind_m A_mid.vals) hv
        (by simp [A_mid, List.append_assoc]) (by simpa [A_mid, Ω_mid, Ω_s] using huniq_m)
      simp only [A_mid, MarkedRegionAbs.projMarked_absId, Ω_mid, State.updateAbsVals_updateAbsVals] at hstep₂
      simpa [pre_s, suf_s, List.filterMap_append] using StateRel.trans hstep₁ hstep₂
    · have hne : (side == m) = Bool.false := beq_false_of_ne (Ne.symm hm)
      have hrhs : (pre ++ suf).filterMap (MarkedVal.projMarked m) = (A.projMarked m).vals := by
        simp [MarkedRegionAbs.projMarked, hvals, MarkedVal.projMarked, hne, List.filterMap_append, List.append_assoc]
      rw [hrhs, ← MarkedRegionAbs.projMarked_absId m A, State.updateAbsVals_self_of_findAbs? hfind_m huniq_m]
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
