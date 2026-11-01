/-
  Call-Site Framing, Symbolic Branch Instantiation, Inductive Forward Simulation (`LLBC# → LLBC+ → LLBC`),
  and End-to-End Soundness of Symbolic Borrow Checking (`BorrowChecks` → `PL → LLBC`)
  (Section 4, Theorems 4.1 & 4.2, and Appendix D, Lemmas D.5, D.6, D.7 of arXiv:2404.02680).
-/
import LeanDev.LLBCSharp.HoleLemmas
import LeanDev.LLBCSharp.ReorgPreservation
import LeanDev.LLBCSharp.LLBCPlusPreservation
import LeanDev.LLBCSharp.SubstAndFrame
import LeanDev.LLBCSharp.Simulation
import LeanDev.LLBCSharp.Translation

namespace LeanDev.LLBCSharp

/-! ## 1. Value & Type Projection Helpers for Signature Instantiation (Figures 41–44) -/

/-- A borrow-free type (`τ.hasBorrows = false`) contains no region variables (`τ.containsRegion ρ = false`). -/
theorem Ty.containsRegion_false_of_hasBorrows_false {τ : Ty}
    (hnoBor : τ.hasBorrows = Bool.false) (ρ : RegionVar) :
    τ.containsRegion ρ = Bool.false := by
  induction τ with
  | bool | int | unit => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
    simp only [Ty.containsRegion, ih₀ hnoBor.1, ih₁ hnoBor.2, Bool.or_self]
  | ref _ _ | refMut _ _ =>
    simp [Ty.hasBorrows] at hnoBor

/-- Every plain value (`v.isPlainVal = true`) contains no borrows (`v.hasNoBorrows = true`). -/
theorem Val.hasNoBorrows_of_isPlainVal {v : Val}
    (hplain : v.isPlainVal = Bool.true) :
    v.hasNoBorrows = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih =>
    simp only [Val.isPlainVal] at hplain
    exact ih hplain
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    simp only [Val.hasNoBorrows, ih₀ hplain.1, ih₁ hplain.2, Bool.and_self]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

/-- Every plain value (`v.isPlainVal = true`) contains no loans or borrows (`v.hasNoLoansOrBorrows = true`). -/
theorem Val.hasNoLoansOrBorrows_of_isPlainVal {v : Val}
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
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

/-- Every plain value (`v.isPlainVal = true`) contains no borrows or `⊥` (`v.hasNoBorrowsOrBot = true`). -/
theorem Val.hasNoBorrowsOrBot_of_isPlainVal {v : Val}
    (hplain : v.isPlainVal = Bool.true) :
    v.hasNoBorrowsOrBot = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih =>
    simp only [Val.isPlainVal] at hplain
    exact ih hplain
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    simp only [Val.hasNoBorrowsOrBot, ih₀ hplain.1, ih₁ hplain.2, Bool.and_self]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

/-- Canonical list of active input borrows projected from argument `v` of parameter type `τ`
    for region `ρ` (`flattenProjInput (proj_input ρ (v : τ))`, Figure 41). -/
def projInputBorrows (ρ : RegionVar) : Val → Ty → List Val
  | .pair v₀ v₁, .pair τ₀ τ₁ => projInputBorrows ρ v₀ τ₀ ++ projInputBorrows ρ v₁ τ₁
  | .borrowShr ℓ, .ref ρ' _ => if ρ == ρ' then [.borrowShr ℓ] else []
  | .borrowMut ℓ _, .refMut ρ' τ => if ρ == ρ' then [.borrowMut ℓ (.ignored τ)] else []
  | _, _ => []

/-- Canonical list of active input borrows projected across a list of arguments `(argVals, paramTys)`. -/
def projInputsBorrows (ρ : RegionVar) : List Val → List Ty → List Val
  | v :: vs, τ :: τs => projInputBorrows ρ v τ ++ projInputsBorrows ρ vs τs
  | _, _ => []

theorem projInputBorrows_eq_nil_of_containsRegion_false {ρ : RegionVar} {v : Val} {τ : Ty}
    (hnoReg : τ.containsRegion ρ = Bool.false) :
    projInputBorrows ρ v τ = [] := by
  induction τ generalizing v with
  | bool | int | unit | sum _ _ =>
    cases v <;> rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
    cases v with
    | pair v₀ v₁ =>
      simp only [projInputBorrows, ih₀ hnoReg.1, ih₁ hnoReg.2, List.append_nil]
    | _ => rfl
  | ref ρ' τ₀ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
    cases v with
    | borrowShr ℓ => simp [projInputBorrows, hnoReg.1]
    | _ => rfl
  | refMut ρ' τ₀ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
    cases v with
    | borrowMut ℓ v₀ => simp [projInputBorrows, hnoReg.1]
    | _ => rfl

theorem ProjInput.flattenProjInput_eq_nil_of_containsRegion_false {ρ : RegionVar} {v v' : Val} {τ : Ty}
    (hproj : ProjInput ρ v τ v') (hnoReg : τ.containsRegion ρ = Bool.false) :
    v'.flattenProjInput = [] := by
  induction hproj with
  | ignore _ => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
    simp only [Val.flattenProjInput, ih₀ hnoReg.1, ih₁ hnoReg.2, List.append_nil]
  | shared _ =>
    simp [Ty.containsRegion] at hnoReg
  | «mut» _ =>
    simp [Ty.containsRegion] at hnoReg

/-- For any `WellTypedArg Ω regions v τ` and any `ProjInput ρ v τ v'`, the flattened active borrow
    list `v'.flattenProjInput` equals `projInputBorrows ρ v τ`. -/
theorem WellTypedArg.flattenProjInput_eq {Ω : State} {regions : List RegionVar} {ρ : RegionVar}
    {v v' : Val} {τ : Ty}
    (htyped : WellTypedArg Ω regions v τ)
    (hproj : ProjInput ρ v τ v') :
    v'.flattenProjInput = projInputBorrows ρ v τ := by
  induction htyped generalizing v' with
  | symbolic hnoBor _ _ _ =>
    have hnoReg := Ty.containsRegion_false_of_hasBorrows_false hnoBor ρ
    rw [hproj.flattenProjInput_eq_nil_of_containsRegion_false hnoReg,
        projInputBorrows_eq_nil_of_containsRegion_false hnoReg]
  | pair _ _ ih₀ ih₁ =>
    cases hproj with
    | ignore hnoReg =>
      simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
      simp only [Val.flattenProjInput, projInputBorrows,
        projInputBorrows_eq_nil_of_containsRegion_false hnoReg.1,
        projInputBorrows_eq_nil_of_containsRegion_false hnoReg.2, List.append_nil]
    | pair h₀ h₁ =>
      simp only [Val.flattenProjInput, projInputBorrows, ih₀ h₀, ih₁ h₁]
  | shared _ _ _ _ _ _ =>
    cases hproj with
    | ignore hnoReg =>
      simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
      simp [Val.flattenProjInput, projInputBorrows, hnoReg.1]
    | shared _ =>
      simp [Val.flattenProjInput, projInputBorrows]
  | «mut» _ _ _ _ _ =>
    cases hproj with
    | ignore hnoReg =>
      simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
      simp [Val.flattenProjInput, projInputBorrows, hnoReg.1]
    | «mut» _ =>
      simp [Val.flattenProjInput, projInputBorrows]

/-- Across a list of well-typed arguments, `ProjInputs` flattens to `projInputsBorrows`. -/
theorem ProjInputs.flatMap_flattenProjInput_eq {Ω : State} {regions : List RegionVar} {ρ : RegionVar}
    {vs vs' : List Val} {τs : List Ty}
    (htyped : List.Forall₂ (WellTypedArg Ω regions) vs τs)
    (hproj : ProjInputs ρ vs τs vs') :
    vs'.flatMap Val.flattenProjInput = projInputsBorrows ρ vs τs := by
  induction hproj with
  | nil => rfl
  | cons hhead htail ih =>
    cases htyped with
    | cons htyped_hd htyped_tl =>
      simp only [List.flatMap_cons, projInputsBorrows,
        htyped_hd.flattenProjInput_eq hhead, ih htyped_tl]

/-- Every `WellTypedArg Ω regions v τ` admits a `ProjInput ρ v τ v'` for every region `ρ`. -/
theorem WellTypedArg.exists_projInput {Ω : State} {regions : List RegionVar}
    {v : Val} {τ : Ty} (htyped : WellTypedArg Ω regions v τ) (ρ : RegionVar) :
    ∃ v', ProjInput ρ v τ v' := by
  induction htyped with
  | symbolic hnoBor _ _ _ =>
    exact ⟨.ignored _, .ignore (Ty.containsRegion_false_of_hasBorrows_false hnoBor ρ)⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨v'₀, h₀⟩ := ih₀
    obtain ⟨v'₁, h₁⟩ := ih₁
    exact ⟨.pair v'₀ v'₁, .pair h₀ h₁⟩
  | @shared ℓ ρ' τ₀ _ _ _ hnoBor _ _ _ _ =>
    by_cases h : ρ == ρ'
    · have heq := eq_of_beq h
      subst heq
      exact ⟨.borrowShr ℓ, .shared hnoBor⟩
    · have hnoReg : (Ty.ref ρ' τ₀).containsRegion ρ = Bool.false := by
        simp only [Ty.containsRegion, Bool.or_eq_false_iff]
        exact ⟨Bool.eq_false_iff.mpr h, Ty.containsRegion_false_of_hasBorrows_false hnoBor ρ⟩
      exact ⟨.ignored (.ref ρ' τ₀), .ignore hnoReg⟩
  | @«mut» ℓ v₀ ρ' τ₀ _ hnoBor hplain _ _ =>
    by_cases h : ρ == ρ'
    · have heq := eq_of_beq h
      subst heq
      exact ⟨.borrowMut ℓ (.ignored τ₀), .mut (Val.hasNoBorrows_of_isPlainVal hplain)⟩
    · have hnoReg : (Ty.refMut ρ' τ₀).containsRegion ρ = Bool.false := by
        simp only [Ty.containsRegion, Bool.or_eq_false_iff]
        exact ⟨Bool.eq_false_iff.mpr h, Ty.containsRegion_false_of_hasBorrows_false hnoBor ρ⟩
      exact ⟨.ignored (.refMut ρ' τ₀), .ignore hnoReg⟩

/-- Every `WellTypedArg` for a borrow-free type (`τ.hasBorrows = false`) is a plain value (`v.isPlainVal = true`). -/
theorem WellTypedArg.isPlainVal_of_hasBorrows_false {Ω : State} {regions : List RegionVar}
    {v : Val} {τ : Ty} (htyped : WellTypedArg Ω regions v τ)
    (hnoBor : τ.hasBorrows = Bool.false) :
    v.isPlainVal = Bool.true := by
  induction htyped with
  | symbolic _ hplain _ _ => exact hplain
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
    simp only [Val.isPlainVal, ih₀ hnoBor.1, ih₁ hnoBor.2, Bool.and_self]
  | shared _ _ _ _ _ _ => simp [Ty.hasBorrows] at hnoBor
  | «mut» _ _ _ _ _ => simp [Ty.hasBorrows] at hnoBor

/-- `InitExtern` for a borrow-free type (`τ.hasBorrows = false`) produces empty abstractions. -/
theorem InitExtern.eq_empty_of_hasBorrows_false {Ω : State} {τ : Ty} {A_ext : RegionVar → List Val}
    (hext : InitExtern Ω τ A_ext) (hnoBor : τ.hasBorrows = Bool.false) (ρ : RegionVar) :
    A_ext ρ = [] := by
  induction hext with
  | symbolic _ => rfl
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
    simp [ih₀ hnoBor.1, ih₁ hnoBor.2]
  | shared _ _ => simp [Ty.hasBorrows] at hnoBor
  | «mut» _ _ => simp [Ty.hasBorrows] at hnoBor

/-- `ProjOutput` preserves type size (`v_out.sizeof = τ.sizeof`). -/
theorem ProjOutput.sizeof_eq {Ω : State} {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v_out A_out) :
    v_out.sizeof = τ.sizeof := by
  induction hproj with
  | symbolic _ _ => rfl
  | pair _ _ _ ih₀ ih₁ => simp [Val.sizeof, Ty.sizeof, ih₀, ih₁]
  | shared _ _ _ => rfl
  | «mut» _ _ _ => rfl

/-! ## 2. Compositional Reborrow-to-External-Borrow Cancellation (`ReborrowExtSpec`, Lemmas D.6 & D.7) -/

/-- Specification relating:
    - `vals_reb`: values in the call-site reborrow abstraction `A_reborrow(ρ)`
    - `vals_ext`: external borrows in the callee's `A_ext(ρ)` (`init_extern`)
    - `vals_rem`: remaining values in `A_reborrow(ρ)` immediately after `MergeAbs` cancels `vals_ext`
    - `vals_in`: active input borrows `projInputBorrows ρ v τ` remaining after ending & clearing
      unreferenced shared reborrow loans in `vals_rem`
    (Figures 39, 41–44 & Lemmas D.6, D.7 of arXiv:2404.02680). -/
inductive ReborrowExtSpec : List Val → List Val → List Val → List Val → Prop where
  /-- Plain value or non-matching region: contributes nothing to `ρ`. -/
  | empty :
      ReborrowExtSpec [] [] [] []

  /-- Mutable borrow `borrow^m ℓ₀ v₀` reborrowed via `ℓ_ext`:
      `A_reborrow(ρ)` has `[borrow^m ℓ₀ _, loan^m ℓ_ext]`, `A_ext(ρ)` has `[borrow^m ℓ_ext _]`,
      and `MergeAbs.mutCancel` cancels `loan^m ℓ_ext` with `borrow^m ℓ_ext _`, leaving `[borrow^m ℓ₀ _]`. -/
  | mutBorrow (ℓ₀ ℓ_ext : Loan) (τ : Ty) :
      ReborrowExtSpec
        [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_ext τ]
        [.borrowMut ℓ_ext (.ignored τ)]
        [.borrowMut ℓ₀ (.ignored τ)]
        [.borrowMut ℓ₀ (.ignored τ)]

  /-- Shared borrow `borrow^s ℓ₀` reborrowed via `(ℓ_ext, σ_ext)`:
      `A_reborrow(ρ)` has `[borrow^s ℓ₀, loan^s ℓ_ext (σ_ext : τ)]`, `A_ext(ρ)` has `[borrow^s ℓ_ext]`,
      `MergeAbs.sharedCancel` removes `borrow^s ℓ_ext`, and `absEndSharedLoan` + `absClearValue`
      ends `loan^s ℓ_ext (σ_ext : τ)`, leaving `[borrow^s ℓ₀]`. -/
  | sharedBorrow (ℓ₀ ℓ_ext : Loan) (σ_ext : SymId) (τ : Ty) :
      ReborrowExtSpec
        [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)]
        [.borrowShr ℓ_ext]
        [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)]
        [.borrowShr ℓ₀]

  /-- Sequential composition across pair components or parameter lists. -/
  | append {reb₀ ext₀ rem₀ in₀ reb₁ ext₁ rem₁ in₁ : List Val}
      (h₀ : ReborrowExtSpec reb₀ ext₀ rem₀ in₀)
      (h₁ : ReborrowExtSpec reb₁ ext₁ rem₁ in₁) :
      ReborrowExtSpec (reb₀ ++ reb₁) (ext₀ ++ ext₁) (rem₀ ++ rem₁) (in₀ ++ in₁)

/-- `ReborrowExtSpec` cancels `vals_ext` in `A₁` against `vals_reb` in `A₀` via `MergeAbs`,
    reducing `vals_reb` to `vals_rem` and removing `vals_ext` before continuing with `hnext`. -/
theorem ReborrowExtSpec.mergeAbs_trans
    {vals_reb vals_ext vals_rem vals_in : List Val}
    (hspec : ReborrowExtSpec vals_reb vals_ext vals_rem vals_in)
    {A₀ A₁ A_target : RegionAbs}
    {pre₀ suf₀ pre₁ suf₁ : List Val}
    (hvals₀ : A₀.vals = pre₀ ++ vals_reb ++ suf₀)
    (hvals₁ : A₁.vals = pre₁ ++ vals_ext ++ suf₁)
    (hnext : MergeAbs
      { A₀ with vals := pre₀ ++ vals_rem ++ suf₀ }
      { A₁ with vals := pre₁ ++ suf₁ }
      A_target) :
    MergeAbs A₀ A₁ A_target := by
  induction hspec generalizing A₀ A₁ pre₀ suf₀ pre₁ suf₁ with
  | empty =>
    simp only [List.append_nil] at hvals₀ hvals₁ hnext
    have hA₀ : { A₀ with vals := pre₀ ++ suf₀ } = A₀ := by
      cases A₀; subst hvals₀; rfl
    have hA₁ : { A₁ with vals := pre₁ ++ suf₁ } = A₁ := by
      cases A₁; subst hvals₁; rfl
    rwa [hA₀, hA₁] at hnext
  | mutBorrow ℓ₀ ℓ_ext τ =>
    have hvals₀' : A₀.vals = (pre₀ ++ [.borrowMut ℓ₀ (.ignored τ)]) ++ [.loanMut ℓ_ext τ] ++ suf₀ := by
      simpa [List.append_assoc] using hvals₀
    exact MergeAbs.mutCancel hvals₀' hvals₁ (by simpa [List.append_assoc] using hnext)
  | sharedBorrow ℓ₀ ℓ_ext σ_ext τ =>
    have hloan : .loanShr ℓ_ext (.sym σ_ext τ) ∈ A₀.vals := by
      rw [hvals₀]
      simp
    have hA₀_eq : { A₀ with vals := pre₀ ++ [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)] ++ suf₀ } = A₀ := by
      cases A₀; subst hvals₀; rfl
    rw [hA₀_eq] at hnext
    exact MergeAbs.sharedCancel hloan hvals₁ hnext
  | @append reb₀ ext₀ rem₀ in₀ reb₁ ext₁ rem₁ in₁ _ _ ih₀ ih₁ =>
    have hvals₀' : A₀.vals = pre₀ ++ reb₀ ++ (reb₁ ++ suf₀) := by
      simpa [List.append_assoc] using hvals₀
    have hvals₁' : A₁.vals = pre₁ ++ ext₀ ++ (ext₁ ++ suf₁) := by
      simpa [List.append_assoc] using hvals₁
    apply ih₀ hvals₀' hvals₁'
    let A₀_mid : RegionAbs := { A₀ with vals := pre₀ ++ rem₀ ++ (reb₁ ++ suf₀) }
    let A₁_mid : RegionAbs := { A₁ with vals := pre₁ ++ (ext₁ ++ suf₁) }
    have hvals₀_mid : A₀_mid.vals = (pre₀ ++ rem₀) ++ reb₁ ++ suf₀ := by
      simp [A₀_mid, List.append_assoc]
    have hvals₁_mid : A₁_mid.vals = pre₁ ++ ext₁ ++ suf₁ := by
      simp [A₁_mid, List.append_assoc]
    exact ih₁ hvals₀_mid hvals₁_mid (by simpa [A₀_mid, A₁_mid, List.append_assoc] using hnext)

/-- Merging `A₀` (with `A₀.vals = vals_reb`) and `A₁` (with `A₁.vals = vals_out ++ vals_ext`)
    under `ReborrowExtSpec vals_reb vals_ext vals_rem vals_in` produces `vals_rem ++ vals_out`. -/
theorem ReborrowExtSpec.mergeAbs
    {vals_reb vals_ext vals_rem vals_in : List Val}
    (hspec : ReborrowExtSpec vals_reb vals_ext vals_rem vals_in)
    (A₀ A₁ : RegionAbs) (absId : AbsId) (vals_out : List Val)
    (hvals₀ : A₀.vals = vals_reb)
    (hvals₁ : A₁.vals = vals_out ++ vals_ext) :
    MergeAbs A₀ A₁
      { absId := absId
        regions := A₀.regions ++ A₁.regions
        vals := vals_rem ++ vals_out } := by
  have hvals₀' : A₀.vals = [] ++ vals_reb ++ [] := by simpa using hvals₀
  have hvals₁' : A₁.vals = vals_out ++ vals_ext ++ [] := by simpa using hvals₁
  have hunion := MergeAbs.union
    { A₀ with vals := [] ++ vals_rem ++ [] }
    { A₁ with vals := vals_out ++ [] }
    absId
  simpa using hspec.mergeAbs_trans hvals₀' hvals₁' hunion

theorem List.getElem?_append_middle {α : Type _} (pre suf : List α) (x : α) :
    (pre ++ [x] ++ suf)[pre.length]? = some x := by
  simp

theorem List.set_append_middle {α : Type _} (pre suf : List α) (x y : α) :
    (pre ++ [x] ++ suf).set pre.length y = pre ++ [y] ++ suf := by
  simp

/-- Ending a shared loan `.loanShr ℓ_ext (.sym σ_ext τ)` and clearing `.sym σ_ext τ` inside
    region abstraction `A` when `¬ Ω.containsBorrowShrRes ℓ_ext` and `ℓ_ext` becomes fresh. -/
theorem StateRel.absEndAndClearSharedLoanSym {Ω : State} {A : RegionAbs}
    {ℓ_ext : Loan} {σ_ext : SymId} {τ : Ty} {pre suf : List Val}
    (hA : Ω.findAbs? A.absId = some A)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hvals : A.vals = pre ++ [.loanShr ℓ_ext (.sym σ_ext τ)] ++ suf)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ_ext)
    (hfreshLoan : (Ω.updateAbsVals A.absId (pre ++ [.sym σ_ext τ] ++ suf)).FreshLoan ℓ_ext) :
    StateRel Ω (Ω.updateAbsVals A.absId (pre ++ suf)) := by
  let idx := pre.length
  have hidx_lt : idx < A.vals.length := by
    rw [hvals]
    simp [idx]
  have hget : A.vals[idx]? = some (.loanShr ℓ_ext (.sym σ_ext τ)) := by
    rw [hvals]
    exact List.getElem?_append_middle pre suf _
  have hset_eq : A.vals.set idx (.sym σ_ext τ) = pre ++ [.sym σ_ext τ] ++ suf := by
    rw [hvals]
    exact List.set_append_middle pre suf _ _
  have hlook : Ω.lookup (.abs A.absId idx) = some (.loanShr ℓ_ext (.sym σ_ext τ)) := by
    simp [State.lookup, hA, hget]
  have hupd : Ω.update (.abs A.absId idx) (.sym σ_ext τ) =
      some (Ω.updateAbsVals A.absId (pre ++ [.sym σ_ext τ] ++ suf)) := by
    simp [State.update, hA, hidx_lt, hset_eq]
  have hstep₁ : StateRel Ω (Ω.updateAbsVals A.absId (pre ++ [.sym σ_ext τ] ++ suf)) :=
    StateRel.absEndSharedLoan rfl hlook hnoBor hupd hfreshLoan huniq
  let A₁ : RegionAbs := { A with vals := pre ++ [.sym σ_ext τ] ++ suf }
  have hA₁ : (Ω.updateAbsVals A.absId (pre ++ [.sym σ_ext τ] ++ suf)).findAbs? A₁.absId = some A₁ :=
    State.findAbs?_updateAbsVals_self hA (pre ++ [.sym σ_ext τ] ++ suf)
  have huniq₁ : (Ω.updateAbsVals A.absId (pre ++ [.sym σ_ext τ] ++ suf)).UniqueAbsAt A₁.absId :=
    (State.uniqueAbsAt_updateAbsVals Ω A.absId (pre ++ [.sym σ_ext τ] ++ suf) A.absId).mpr huniq
  have hstep₂ : StateRel (Ω.updateAbsVals A.absId (pre ++ [.sym σ_ext τ] ++ suf))
      ((Ω.updateAbsVals A.absId (pre ++ [.sym σ_ext τ] ++ suf)).updateAbsVals A.absId (pre ++ suf)) :=
    StateRel.absClearValue (A := A₁) hA₁ rfl rfl huniq₁
  rw [State.updateAbsVals_updateAbsVals] at hstep₂
  exact StateRel.trans hstep₁ hstep₂

/-- Updating a region abstraction's value list from `pre ++ [.loanShr ℓ_ext (.sym σ_ext τ)] ++ suf`
    to `pre ++ suf` preserves `¬ Ω.containsBorrowShrRes ℓ` for every loan `ℓ`. -/
theorem State.not_containsBorrowShrRes_updateAbsVals_sublist {Ω : State} {A : RegionAbs}
    {vals' : List Val} (hA : Ω.findAbs? A.absId = some A)
    (hsub : ∀ v ∈ vals', v ∈ A.vals)
    {ℓ : Loan} (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) :
    ¬ (Ω.updateAbsVals A.absId vals').containsBorrowShrRes ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨B', hB', hcon⟩)
  · exact hnoBor (Or.inl ⟨id, v, hlook, hcon⟩)
  · simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases h : B.absId == A.absId
    · simp only [h, ↓reduceIte, RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcon
      obtain ⟨v, hv', hcon_v⟩ := hcon
      have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
      apply hnoBor (Or.inr ⟨A, hA_mem, ?_⟩)
      simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true]
      exact ⟨v, hsub v hv', hcon_v⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hcon
      exact hnoBor (Or.inr ⟨B, hB, hcon⟩)

theorem ReborrowExtSpec.subset_rem_of_in {vals_reb vals_ext vals_rem vals_in : List Val}
    (hspec : ReborrowExtSpec vals_reb vals_ext vals_rem vals_in) :
    ∀ v ∈ vals_in, v ∈ vals_rem := by
  induction hspec with
  | empty => intro _ h; nomatch h
  | mutBorrow _ _ _ => intro _ h; exact h
  | sharedBorrow _ _ _ _ =>
    intro v hv
    simp at hv
    subst hv
    simp
  | append _ _ ih₀ ih₁ =>
    intro v hv
    rcases List.mem_append.mp hv with hv₀ | hv₁
    · exact List.mem_append_left _ (ih₀ v hv₀)
    · exact List.mem_append_right _ (ih₁ v hv₁)

theorem ReborrowExtSpec.sublist_in_rem {vals_reb vals_ext vals_rem vals_in : List Val}
    (hspec : ReborrowExtSpec vals_reb vals_ext vals_rem vals_in) :
    List.Sublist vals_in vals_rem := by
  induction hspec with
  | empty => exact .slnil
  | mutBorrow _ _ _ => exact List.Sublist.refl _
  | sharedBorrow _ _ _ _ => exact .cons_cons _ (.cons _ .slnil)
  | append _ _ ih₀ ih₁ => exact ih₀.append ih₁

private theorem countP_le_of_sublist {α : Type _} (p : α → Bool) {l₁ l₂ : List α}
    (h : List.Sublist l₁ l₂) : l₁.countP p ≤ l₂.countP p := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.countP_cons]; split <;> omega
  | cons_cons a _ ih => simp only [List.countP_cons]; split <;> omega

private theorem containsLoan_of_containsBorrowShrRes_val {v : Val} {ℓ : Loan}
    (h : v.containsBorrowShrRes ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | lit _ | bot _ | sym _ _ | loanMut _ _ | ignored _ =>
    simp [Val.containsBorrowShrRes] at h
  | borrowShr ℓ' | borrowRes ℓ' =>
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

private theorem State.freshLoan_removeAbs_updateAbsVals_self {Ω : State} {absId : AbsId}
    {vals' : List Val} {ℓ : Loan}
    (hf : (Ω.removeAbs absId).FreshLoan ℓ) :
    ((Ω.updateAbsVals absId vals').removeAbs absId).FreshLoan ℓ := by
  rintro (⟨id, v, hid, hcon⟩ | ⟨B', hB', hcon⟩)
  · exact hf (Or.inl ⟨id, v, hid, hcon⟩)
  · simp only [State.removeAbs, State.updateAbsVals, List.mem_filter, List.mem_map] at hB'
    obtain ⟨⟨B, hB, rfl⟩, hne⟩ := hB'
    cases hEq : B.absId == absId with
    | true =>
      have habs : B.absId = absId := beq_iff_eq.mp hEq
      simp [habs] at hne
    | false =>
      simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
      have hneB : (B.absId != absId) = Bool.true := by
        simp [bne, hEq]
      exact hf (Or.inr ⟨B, List.mem_filter.mpr ⟨hB, hneB⟩, hcon⟩)

/-- Under `ReborrowExtSpec vals_reb vals_ext vals_rem vals_in`, if every shared loan `.loanShr ℓ v ∈ vals_rem`
    occurs nowhere outside `A` (`(Ω.removeAbs A.absId).FreshLoan ℓ`) and at most once in `A.vals`,
    then `pre ++ vals_rem ++ suf` refines to `pre ++ vals_in ++ suf` inside region abstraction `A` via `StateRel`. -/
theorem ReborrowExtSpec.clearSharedLoans {vals_reb vals_ext vals_rem vals_in : List Val}
    (hspec : ReborrowExtSpec vals_reb vals_ext vals_rem vals_in) :
    ∀ {Ω : State} {A : RegionAbs} {pre suf : List Val},
      Ω.findAbs? A.absId = some A →
      Ω.UniqueAbsAt A.absId →
      A.vals = pre ++ vals_rem ++ suf →
      (∀ ℓ v, .loanShr ℓ v ∈ vals_rem →
        (Ω.removeAbs A.absId).FreshLoan ℓ ∧
        A.vals.countP (fun u => u.containsLoan ℓ) ≤ 1) →
      StateRel Ω (Ω.updateAbsVals A.absId (pre ++ vals_in ++ suf)) := by
  induction hspec with
  | empty =>
    intro Ω A pre suf hA huniq hvals _
    apply StateRel.absPerm hA _ huniq
    rw [hvals]
  | mutBorrow ℓ₀ ℓ_ext τ =>
    intro Ω A pre suf hA huniq hvals _
    apply StateRel.absPerm hA _ huniq
    rw [hvals]
  | sharedBorrow ℓ₀ ℓ_ext σ_ext τ =>
    intro Ω A pre suf hA huniq hvals hfreshShr
    have hvals' : A.vals = (pre ++ [Val.borrowShr ℓ₀]) ++ [Val.loanShr ℓ_ext (.sym σ_ext τ)] ++ suf := by
      simpa [List.append_assoc] using hvals
    obtain ⟨hf_rem, hcnt⟩ := hfreshShr ℓ_ext (.sym σ_ext τ) (by simp)
    have hcnt' : ((pre ++ [Val.borrowShr ℓ₀]).countP (fun u => u.containsLoan ℓ_ext)) + 1 +
        (suf.countP (fun u => u.containsLoan ℓ_ext)) ≤ 1 := by
      rw [hvals'] at hcnt
      simp only [List.countP_append, List.countP_cons, List.countP_nil, Val.containsLoan,
        beq_self_eq_true, ↓reduceIte, Bool.true_or] at hcnt ⊢
      omega
    have hpre_zero : ∀ u ∈ pre ++ [Val.borrowShr ℓ₀], u.containsLoan ℓ_ext = Bool.false := by
      have hz : (pre ++ [Val.borrowShr ℓ₀]).countP (fun u => u.containsLoan ℓ_ext) = 0 := by omega
      intro u hu
      simpa using List.countP_eq_zero.mp hz u hu
    have hsuf_zero : ∀ u ∈ suf, u.containsLoan ℓ_ext = Bool.false := by
      have hz : suf.countP (fun u => u.containsLoan ℓ_ext) = 0 := by omega
      intro u hu
      simpa using List.countP_eq_zero.mp hz u hu
    have hnoBor_ext : ¬ Ω.containsBorrowShrRes ℓ_ext := by
      rintro (⟨id, v, hid, hcon⟩ | ⟨B, hB, hcon⟩)
      · exact hf_rem (Or.inl ⟨id, v, hid, containsLoan_of_containsBorrowShrRes_val hcon⟩)
      · by_cases hEq : B.absId == A.absId
        · have hBA : B = A := eq_of_mem_abs_of_uniqueAbsAt hA huniq hB (eq_of_beq hEq)
          subst hBA
          simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true, hvals'] at hcon
          obtain ⟨u, hu, hu_bor⟩ := hcon
          have hu_loan : u.containsLoan ℓ_ext = Bool.true := containsLoan_of_containsBorrowShrRes_val hu_bor
          rcases List.mem_append.mp hu with hpre_mid | hsuf
          · rcases List.mem_append.mp hpre_mid with hpre | hmid
            · rw [hpre_zero u hpre] at hu_loan; contradiction
            · simp at hmid; subst hmid; simp [Val.containsBorrowShrRes] at hu_bor
          · rw [hsuf_zero u hsuf] at hu_loan; contradiction
        · have hne_id : B.absId ≠ A.absId := fun h => hEq (beq_iff_eq.mpr h)
          refine hf_rem (Or.inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [hne_id]⟩,
            containsLoan_of_containsBorrowShrRes_abs hcon⟩)
    have hfresh_upd : (Ω.updateAbsVals A.absId ((pre ++ [Val.borrowShr ℓ₀]) ++ [Val.sym σ_ext τ] ++ suf)).FreshLoan ℓ_ext := by
      rintro (⟨id, v, hid, hcon⟩ | ⟨B', hB', hcon⟩)
      · exact hf_rem (Or.inl ⟨id, v, hid, hcon⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == A.absId
        · simp only [hEq, ↓reduceIte, RegionAbs.containsLoan, List.any_eq_true] at hcon
          obtain ⟨u, hu, hu_loan⟩ := hcon
          rcases List.mem_append.mp hu with hpre_mid | hsuf
          · rcases List.mem_append.mp hpre_mid with hpre | hmid
            · rw [hpre_zero u hpre] at hu_loan; contradiction
            · simp at hmid; subst hmid; simp [Val.containsLoan] at hu_loan
          · rw [hsuf_zero u hsuf] at hu_loan; contradiction
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          have hne_id : B.absId ≠ A.absId := fun h => hEq (beq_iff_eq.mpr h)
          exact hf_rem (Or.inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [hne_id]⟩, hcon⟩)
    have hstep := StateRel.absEndAndClearSharedLoanSym hA huniq hvals' hnoBor_ext hfresh_upd
    simpa [List.append_assoc] using hstep
  | @append reb₀ ext₀ rem₀ in₀ reb₁ ext₁ rem₁ in₁ h₀ h₁ ih₀ ih₁ =>
    intro Ω A pre suf hA huniq hvals hfreshShr
    have hvals₀ : A.vals = pre ++ rem₀ ++ (rem₁ ++ suf) := by
      simpa [List.append_assoc] using hvals
    have hfresh₀ : ∀ ℓ v, .loanShr ℓ v ∈ rem₀ →
        (Ω.removeAbs A.absId).FreshLoan ℓ ∧ A.vals.countP (fun u => u.containsLoan ℓ) ≤ 1 :=
      fun ℓ v hmem => hfreshShr ℓ v (List.mem_append_left rem₁ hmem)
    have hstep₀ := ih₀ hA huniq hvals₀ hfresh₀
    let vals_mid := pre ++ in₀ ++ (rem₁ ++ suf)
    let Ω_mid := Ω.updateAbsVals A.absId vals_mid
    let A_mid : RegionAbs := { A with vals := vals_mid }
    have hA_mid : Ω_mid.findAbs? A_mid.absId = some A_mid :=
      State.findAbs?_updateAbsVals_self hA vals_mid
    have huniq_mid : Ω_mid.UniqueAbsAt A_mid.absId :=
      (State.uniqueAbsAt_updateAbsVals Ω A.absId vals_mid A.absId).mpr huniq
    have hvals_mid : A_mid.vals = (pre ++ in₀) ++ rem₁ ++ suf := by
      simp [A_mid, vals_mid, List.append_assoc]
    have hfresh₁ : ∀ ℓ v, .loanShr ℓ v ∈ rem₁ →
        (Ω_mid.removeAbs A_mid.absId).FreshLoan ℓ ∧ A_mid.vals.countP (fun u => u.containsLoan ℓ) ≤ 1 := by
      intro ℓ v hmem
      obtain ⟨hf, hcnt⟩ := hfreshShr ℓ v (List.mem_append_right rem₀ hmem)
      refine ⟨State.freshLoan_removeAbs_updateAbsVals_self hf, ?_⟩
      have hsub : List.Sublist vals_mid A.vals := by
        rw [hvals₀]
        exact ((List.Sublist.refl pre).append h₀.sublist_in_rem).append (List.Sublist.refl (rem₁ ++ suf))
      exact Nat.le_trans (countP_le_of_sublist _ hsub) hcnt
    have hstep₁ := ih₁ hA_mid huniq_mid hvals_mid hfresh₁
    simp only [Ω_mid, A_mid, vals_mid, State.updateAbsVals_updateAbsVals, List.append_assoc] at hstep₀ hstep₁ ⊢
    exact StateRel.trans hstep₀ hstep₁

/-- **Post-Call Region Abstraction Merge Lemma (Part 2 of Lemmas D.6 & D.7)**:
    Given region abstractions `A_reb` (with `A_reb.vals = vals_reb`) and `A_final`
    (with `A_final.vals = vals_out ++ vals_ext`) in state `Ω` (`A_reb.absId ≠ A_final.absId`)
    related by `ReborrowExtSpec vals_reb vals_ext vals_rem vals_in`, merging `(A_reb, A_final)` into
    `absId_sig`, ending any unreferenced shared reborrow loans, and permuting `vals_in ++ vals_out`
    yields `A_sig` with `A_sig.vals = vals_in ++ vals_out` via `StateRel`. -/
theorem ReborrowExtSpec.mergeAndClearToSig
    {vals_reb vals_ext vals_rem vals_in : List Val}
    (hspec : ReborrowExtSpec vals_reb vals_ext vals_rem vals_in)
    {Ω : State} {A_reb A_final : RegionAbs} (absId_sig : AbsId) (vals_out : List Val)
    (hA_reb : Ω.findAbs? A_reb.absId = some A_reb)
    (hA_final : Ω.findAbs? A_final.absId = some A_final)
    (huniq_reb : Ω.UniqueAbsAt A_reb.absId)
    (huniq_final : Ω.UniqueAbsAt A_final.absId)
    (hne : A_reb.absId ≠ A_final.absId)
    (hvals_reb : A_reb.vals = vals_reb)
    (hvals_final : A_final.vals = vals_out ++ vals_ext)
    (hfresh_sig : ((Ω.removeAbs A_reb.absId).removeAbs A_final.absId).FreshAbsId absId_sig)
    (hnoDupShr : ∀ ℓ : Loan,
      A_final.containsBorrowShrRes ℓ = Bool.true →
      ({ absId := absId_sig, regions := A_reb.regions ++ A_final.regions, vals := vals_rem ++ vals_out } : RegionAbs).containsBorrowShrRes ℓ = Bool.false →
        ¬ ((Ω.removeAbs A_reb.absId).removeAbs A_final.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan,
      A_reb.containsLoanMut ℓ = Bool.true →
      ({ absId := absId_sig, regions := A_reb.regions ++ A_final.regions, vals := vals_rem ++ vals_out } : RegionAbs).containsLoanMut ℓ = Bool.false →
        ((Ω.removeAbs A_reb.absId).removeAbs A_final.absId).FreshLoan ℓ ∧
        ({ absId := absId_sig, regions := A_reb.regions ++ A_final.regions, vals := vals_rem ++ vals_out } : RegionAbs).containsLoan ℓ = Bool.false)
    (hfreshShr : ∀ ℓ v, .loanShr ℓ v ∈ vals_rem →
      ((Ω.removeAbs A_reb.absId).removeAbs A_final.absId).FreshLoan ℓ ∧
      (vals_rem ++ vals_out).countP (fun u => u.containsLoan ℓ) ≤ 1) :
    let Ω_rem := (Ω.removeAbs A_reb.absId).removeAbs A_final.absId
    let A_merged : RegionAbs :=
      { absId := absId_sig
        regions := A_reb.regions ++ A_final.regions
        vals := vals_rem ++ vals_out }
    StateRel Ω
      ((Ω_rem.pushAbs A_merged).updateAbsVals absId_sig (vals_in ++ vals_out)) := by
  intro Ω_rem A_merged
  have hmerge : MergeAbs A_reb A_final A_merged :=
    hspec.mergeAbs A_reb A_final absId_sig vals_out hvals_reb hvals_final
  have hstep₁ : StateRel Ω (Ω_rem.pushAbs A_merged) :=
    StateRel.mergeAbs hA_reb hA_final hne hmerge huniq_reb huniq_final hfresh_sig hnoDupShr hnoDupMut
  have hfind_merged : (Ω_rem.pushAbs A_merged).findAbs? A_merged.absId = some A_merged := by
    simp only [State.findAbs?, State.pushAbs]
    rw [List.find?_append]
    have hnone : Ω_rem.abs.find? (fun B => B.absId == A_merged.absId) = none := by
      rw [List.find?_eq_none]
      intro B hB hEq
      exact hfresh_sig ⟨B, hB, eq_of_beq hEq⟩
    simp [hnone]
  have huniq_merged : (Ω_rem.pushAbs A_merged).UniqueAbsAt A_merged.absId :=
    State.UniqueAbsAt.pushAbs_of_freshAbsId hfresh_sig
  have hvals_merged : A_merged.vals = [] ++ vals_rem ++ vals_out := rfl
  have hfreshShr' : ∀ ℓ v, .loanShr ℓ v ∈ vals_rem →
      ((Ω_rem.pushAbs A_merged).removeAbs A_merged.absId).FreshLoan ℓ ∧
      A_merged.vals.countP (fun u => u.containsLoan ℓ) ≤ 1 := by
    intro ℓ v hmem
    obtain ⟨hf, hcnt⟩ := hfreshShr ℓ v hmem
    refine ⟨?_, hcnt⟩
    rintro (⟨id, w, hid, hcon⟩ | ⟨B, hB, hcon⟩)
    · exact hf (Or.inl ⟨id, w, hid, hcon⟩)
    · simp only [State.removeAbs, State.pushAbs, List.mem_filter, List.mem_append, List.mem_singleton] at hB
      rcases hB with ⟨hB_rem | rfl, hne_id⟩
      · exact hf (Or.inr ⟨B, hB_rem, hcon⟩)
      · simp at hne_id
  have hstep₂ := hspec.clearSharedLoans hfind_merged huniq_merged hvals_merged hfreshShr'
  simpa using StateRel.trans hstep₁ hstep₂

/-! ## 3. Single-Value and Parameter-List Pre-Call Reborrowing (Lemmas D.6 & D.7, `frame_body_val`, `frame_body_params`) -/

-- FIXME: copied from Join.lean; move to shared file
theorem State.findAbs?_pushAbs_of_some {Ω : State} {absId : AbsId} {B : RegionAbs}
    (hfind : Ω.findAbs? absId = some B) (A : RegionAbs) :
    (Ω.pushAbs A).findAbs? absId = some B := by
  simp only [State.findAbs?] at hfind
  simp only [State.findAbs?, State.pushAbs, List.find?_append, hfind, Option.or]

theorem State.lookup_pushAbs_of_lookup {Ω : State} {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) (A : RegionAbs) :
    (Ω.pushAbs A).lookup h = some u := by
  induction h generalizing u with
  | id i => exact hlook
  | abs absId idx =>
    simp only [State.lookup] at hlook ⊢
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some B =>
      rw [hfind] at hlook
      rw [State.findAbs?_pushAbs_of_some hfind A]
      exact hlook
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook ⊢ <;> split at hlook <;> try contradiction
    all_goals rename_i hmatch; rw [ih hmatch]; exact hlook

theorem State.lookup_pushAbs_of_not_insideAbs {Ω : State} {h : Hole}
    (hnotAbs : h.insideAbs = Bool.false) (A : RegionAbs) :
    (Ω.pushAbs A).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup, ih hnotAbs]

theorem State.lookup_self_of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {v w : Val}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h w = some Ω') :
    Ω'.lookup h = some w := by
  obtain ⟨Ω'', hupd'', hlook''⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hlook w
  rw [hupd] at hupd''
  injection hupd'' with hEq
  rwa [hEq]

/-- Double mutable-borrow reborrow + symbolic conversion for a `WellTypedArg.mut` argument
    `borrow^m ℓ₀ v₀` at hole `h` (Lemma D.6, mutable borrow case):
    `Ω[borrow^m ℓ₀ v₀] ≤ Ω[borrow^m ℓ_in (σ_in : τ)],
      A_reb { borrow^m ℓ₀ _, loan^m ℓ_ext },
      A_in { borrow^m ℓ_ext _, loan^m ℓ_in }`
    together with `ReborrowExtSpec` for merging `A_reb` and `A_in`'s external borrow. -/
theorem StateRel.frame_mutBorrow_arg {Ω Ω₁ Ω₂ Ω₃ : State} {h : Hole}
    {ℓ₀ ℓ_ext ℓ_in : Loan} {v₀ : Val} {σ_in : SymId} {τ : Ty}
    {u₁ u₂ : Unnamed} {absId_reb absId_in : AbsId} {ρ : RegionVar}
    {r_reb r_in : List RegionVar}
    (hlook : Ω.lookup h = some (.borrowMut ℓ₀ v₀))
    (hnotAbs : h.insideAbs = Bool.false)
    (hplain : v₀.isPlainVal = Bool.true)
    (hsize : v₀.sizeof = τ.sizeof := by rfl)
    (hty : v₀.ty = τ := by first | rfl | assumption)
    (hfreshLoan_ext : Ω.FreshLoan ℓ_ext)
    (hupd₁ : Ω.update h (.borrowMut ℓ_ext v₀) = some Ω₁)
    (hfreshAnon₁ : Ω₁ (.unnamed u₁) = none)
    (hfreshAbs_reb : Ω₁.FreshAbsId absId_reb)
    (hfreshLoan_in :
      (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_ext τ] }).FreshLoan ℓ_in)
    (hupd₂ :
      (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_ext τ] }).update h (.borrowMut ℓ_in v₀) = some Ω₂)
    (hfreshAnon₂ : Ω₂ (.unnamed u₂) = none)
    (hfreshAbs_in : Ω₂.FreshAbsId absId_in)
    (hfreshSym_in :
      (Ω₂.pushAbs { absId := absId_in, regions := r_in, vals := [.borrowMut ℓ_ext (.ignored τ), .loanMut ℓ_in τ] }).FreshSym σ_in)
    (hupd₃ :
      (Ω₂.pushAbs { absId := absId_in, regions := r_in, vals := [.borrowMut ℓ_ext (.ignored τ), .loanMut ℓ_in τ] }).update (.step h .borrowMut) (.sym σ_in τ) = some Ω₃) :
    let A_reb : RegionAbs :=
      { absId := absId_reb, regions := r_reb, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_ext τ] }
    StateRel Ω Ω₃ ∧
    ReborrowExtSpec A_reb.vals [.borrowMut ℓ_ext (.ignored τ)]
      [.borrowMut ℓ₀ (.ignored τ)] (projInputBorrows ρ (.borrowMut ℓ₀ v₀) (.refMut ρ τ)) := by
  intro A_reb
  let A_in : RegionAbs :=
    { absId := absId_in, regions := r_in, vals := [.borrowMut ℓ_ext (.ignored τ), .loanMut ℓ_in τ] }
  have hstep₁ : StateRel Ω (Ω₁.pushAbs A_reb) :=
    StateRel.le_reborrow_mutBorrow_abs hlook hfreshLoan_ext hupd₁ hfreshAnon₁ hfreshAbs_reb hsize
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
  have hlook₂ : (Ω₁.pushAbs A_reb).lookup h = some (.borrowMut ℓ_ext v₀) := by
    rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
        State.lookup_self_of_update_not_insideAbs hnotAbs hlook hupd₁]
  have hstep₂ : StateRel (Ω₁.pushAbs A_reb) (Ω₂.pushAbs A_in) :=
    StateRel.le_reborrow_mutBorrow_abs hlook₂ hfreshLoan_in hupd₂ hfreshAnon₂ hfreshAbs_in hsize
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
  have hlook_step : (Ω₂.pushAbs A_in).lookup (.step h .borrowMut) = some v₀ := by
    have hlook_h : (Ω₂.pushAbs A_in).lookup h = some (.borrowMut ℓ_in v₀) := by
      rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
          State.lookup_self_of_update_not_insideAbs hnotAbs hlook₂ hupd₂]
    simp [State.lookup, hlook_h]
  have hstep₃ : StateRel (Ω₂.pushAbs A_in) Ω₃ :=
    StateRel.toSymbolic hlook_step hplain hfreshSym_in hupd₃ hsize hty
      (Hole.uniqueAbsIn_of_insideAbs_false (by simpa [Hole.insideAbs] using hnotAbs))
  refine ⟨StateRel.trans (StateRel.trans hstep₁ hstep₂) hstep₃, ?_⟩
  simp only [A_reb, projInputBorrows, beq_self_eq_true, ↓reduceIte]
  exact ReborrowExtSpec.mutBorrow ℓ₀ ℓ_ext τ

/-- Double shared-borrow reborrow for a `WellTypedArg.shared` argument `borrow^s ℓ₀` at hole `h`
    (Lemma D.6, shared borrow case):
    `Ω[borrow^s ℓ₀] ≤ Ω[borrow^s ℓ_in],
      A_reb { borrow^s ℓ₀, loan^s ℓ_ext (σ_ext : τ) },
      A_in { borrow^s ℓ_ext, loan^s ℓ_in (σ_in : τ) }`
    together with `ReborrowExtSpec` for merging `A_reb` and `A_in`'s external borrow. -/
theorem StateRel.frame_sharedBorrow_arg {Ω Ω₁ Ω₂ : State} {h_loan h : Hole}
    {ℓ₀ ℓ_ext ℓ_in : Loan} {v_shr : Val} {σ_ext σ_in : SymId} {τ : Ty}
    {absId_reb absId_in : AbsId} {ρ : RegionVar}
    {r_reb r_in : List RegionVar}
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ₀ v_shr))
    (hplain : v_shr.isPlainVal = Bool.true)
    (hlook : Ω.lookup h = some (.borrowShr ℓ₀))
    (hnotAbs : h.insideAbs = Bool.false)
    (hsize : v_shr.sizeof = τ.sizeof := by rfl)
    (hty : v_shr.ty = τ := by first | rfl | assumption)
    (hfreshLoan_ext : Ω.FreshLoan ℓ_ext)
    (hfreshSym_ext : Ω.FreshSym σ_ext)
    (hfreshAbs_reb : Ω.FreshAbsId absId_reb)
    (hupd₁ : Ω.update h (.borrowShr ℓ_ext) = some Ω₁)
    (hfreshLoan_in :
      (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)] }).FreshLoan ℓ_in)
    (hfreshSym_in :
      (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)] }).FreshSym σ_in)
    (hfreshAbs_in :
      (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)] }).FreshAbsId absId_in)
    (hupd₂ :
      (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)] }).update h (.borrowShr ℓ_in) = some Ω₂)
    (huniq_loan : h_loan.UniqueAbsIn Ω := by first | trivial | decide) :
    let A_reb : RegionAbs :=
      { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)] }
    let A_in : RegionAbs :=
      { absId := absId_in, regions := r_in, vals := [.borrowShr ℓ_ext, .loanShr ℓ_in (.sym σ_in τ)] }
    StateRel Ω (Ω₂.pushAbs A_in) ∧
    ReborrowExtSpec A_reb.vals [.borrowShr ℓ_ext]
      [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)]
      (projInputBorrows ρ (.borrowShr ℓ₀) (.ref ρ τ)) := by
  intro A_reb A_in
  have hstep₁ : StateRel Ω (Ω₁.pushAbs A_reb) :=
    StateRel.reborrowSharedBorrow_sym hloan hplain hlook hfreshLoan_ext hfreshSym_ext hfreshAbs_reb hupd₁
      hsize hty huniq_loan (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
  have hfresh₁ : Ω₁.FreshAbsId absId_reb := by
    have habs_eq := State.update_abs_eq_of_not_insideAbs hnotAbs hupd₁
    rintro ⟨B, hB, hEq⟩
    rw [habs_eq] at hB
    exact hfreshAbs_reb ⟨B, hB, hEq⟩
  have hfind_reb : (Ω₁.pushAbs A_reb).findAbs? absId_reb = some A_reb := by
    simp only [State.findAbs?, State.pushAbs]
    rw [List.find?_append]
    have hnone : Ω₁.abs.find? (fun B => B.absId == absId_reb) = none := by
      rw [List.find?_eq_none]
      intro B hB hEq
      exact hfresh₁ ⟨B, hB, eq_of_beq hEq⟩
    simp [hnone, A_reb]
  have huniq_reb : (Hole.abs absId_reb 1).UniqueAbsIn (Ω₁.pushAbs A_reb) :=
    State.UniqueAbsAt.pushAbs_of_freshAbsId (A := A_reb) hfresh₁
  have hloan_ext : (Ω₁.pushAbs A_reb).lookup (.abs absId_reb 1) = some (.loanShr ℓ_ext (.sym σ_ext τ)) := by
    simp [State.lookup, hfind_reb, A_reb]
  have hbor_ext : (Ω₁.pushAbs A_reb).lookup h = some (.borrowShr ℓ_ext) := by
    rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
        State.lookup_self_of_update_not_insideAbs hnotAbs hlook hupd₁]
  have hstep₂ : StateRel (Ω₁.pushAbs A_reb) (Ω₂.pushAbs A_in) :=
    StateRel.reborrowSharedBorrow_sym hloan_ext rfl hbor_ext hfreshLoan_in hfreshSym_in hfreshAbs_in hupd₂
      rfl rfl huniq_reb (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
  refine ⟨StateRel.trans hstep₁ hstep₂, ?_⟩
  simp only [A_reb, projInputBorrows, beq_self_eq_true, ↓reduceIte]
  exact ReborrowExtSpec.sharedBorrow ℓ₀ ℓ_ext σ_ext τ

/-- **Lemma D.6 (`frame_body_val`, Appendix D of arXiv:2404.02680)**:
    For any well-typed call argument `WellTypedArg Ω_ref regions v τ` and any `InitExtern Ω₀ τ A_ext`
    (with matching `ProjOutput Ω₀ τ v_param A_out_param`), there exist reborrow values `A_reb` and
    remaining values `A_rem` per region `ρ` such that `ReborrowExtSpec (A_reb ρ) (A_ext ρ) (A_rem ρ) (projInputBorrows ρ v τ)`
    holds for every region `ρ`. -/
theorem WellTypedArg.exists_reborrowExtSpec {Ω_ref : State} {regions : List RegionVar}
    {v : Val} {τ : Ty}
    (htyped : WellTypedArg Ω_ref regions v τ) :
    ∀ {Ω₀ : State} {A_ext : RegionVar → List Val},
      InitExtern Ω₀ τ A_ext →
      ∃ A_reb A_rem : RegionVar → List Val,
        ∀ ρ : RegionVar,
          ReborrowExtSpec (A_reb ρ) (A_ext ρ) (A_rem ρ) (projInputBorrows ρ v τ) := by
  induction htyped with
  | symbolic hnoBor _ _ _ =>
    intro Ω₀ A_ext hext
    refine ⟨fun _ => [], fun _ => [], fun ρ => ?_⟩
    have hnoReg := Ty.containsRegion_false_of_hasBorrows_false hnoBor ρ
    rw [hext.eq_empty_of_hasBorrows_false hnoBor ρ,
        projInputBorrows_eq_nil_of_containsRegion_false hnoReg]
    exact ReborrowExtSpec.empty
  | @pair v₀ v₁ τ₀ τ₁ _ _ ih₀ ih₁ =>
    intro Ω₀ A_ext hext
    cases hext with
    | symbolic hnoBor =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
      obtain ⟨A_reb₀, A_rem₀, hspec₀⟩ := ih₀ (InitExtern.symbolic (Ω := Ω₀) hnoBor.1)
      obtain ⟨A_reb₁, A_rem₁, hspec₁⟩ := ih₁ (InitExtern.symbolic (Ω := Ω₀) hnoBor.2)
      refine ⟨fun ρ => A_reb₀ ρ ++ A_reb₁ ρ, fun ρ => A_rem₀ ρ ++ A_rem₁ ρ, fun ρ => ?_⟩
      simpa [projInputBorrows] using ReborrowExtSpec.append (hspec₀ ρ) (hspec₁ ρ)
    | pair hext₀ hext₁ _ =>
      obtain ⟨A_reb₀, A_rem₀, hspec₀⟩ := ih₀ hext₀
      obtain ⟨A_reb₁, A_rem₁, hspec₁⟩ := ih₁ hext₁
      refine ⟨fun ρ => A_reb₀ ρ ++ A_reb₁ ρ, fun ρ => A_rem₀ ρ ++ A_rem₁ ρ, fun ρ => ?_⟩
      simpa [projInputBorrows] using ReborrowExtSpec.append (hspec₀ ρ) (hspec₁ ρ)
  | @shared ℓ₀ ρ₀ τ₀ _ _ _ _ _ _ _ _ =>
    intro Ω₀ A_ext hext
    cases hext with
    | symbolic hnoBor => simp [Ty.hasBorrows] at hnoBor
    | @shared _ _ ℓ_ext _ _ =>
      refine ⟨fun ρ => if ρ == ρ₀ then [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym 0 τ₀)] else [],
              fun ρ => if ρ == ρ₀ then [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym 0 τ₀)] else [],
              fun ρ => ?_⟩
      by_cases h : ρ == ρ₀
      · simp only [projInputBorrows, h, ↓reduceIte]
        exact ReborrowExtSpec.sharedBorrow ℓ₀ ℓ_ext 0 τ₀
      · simp only [projInputBorrows, h, Bool.false_eq_true, ↓reduceIte]
        exact ReborrowExtSpec.empty
  | @«mut» ℓ₀ v₀ ρ₀ τ₀ _ _ _ _ _ =>
    intro Ω₀ A_ext hext
    cases hext with
    | symbolic hnoBor => simp [Ty.hasBorrows] at hnoBor
    | @«mut» _ _ ℓ_ext _ _ =>
      refine ⟨fun ρ => if ρ == ρ₀ then [.borrowMut ℓ₀ (.ignored τ₀), .loanMut ℓ_ext τ₀] else [],
              fun ρ => if ρ == ρ₀ then [.borrowMut ℓ₀ (.ignored τ₀)] else [],
              fun ρ => ?_⟩
      by_cases h : ρ == ρ₀
      · simp only [projInputBorrows, h, ↓reduceIte]
        exact ReborrowExtSpec.mutBorrow ℓ₀ ℓ_ext τ₀
      · simp only [projInputBorrows, h, Bool.false_eq_true, ↓reduceIte]
        exact ReborrowExtSpec.empty

/-- **Lemma D.7 (`frame_body_params`, Appendix D of arXiv:2404.02680)**:
    Across a list of well-typed call arguments `List.Forall₂ (WellTypedArg Ω_ref regions) argVals paramTys`
    and `InitExternList Ω₀ paramTys A_ext`, there exist `A_reb` and `A_rem` per region `ρ` such that
    `ReborrowExtSpec (A_reb ρ) (A_ext ρ) (A_rem ρ) (projInputsBorrows ρ argVals paramTys)` holds
    for every region `ρ` (and hence equals `(A_in ρ).flatMap Val.flattenProjInput` for any `ProjInputs ρ argVals paramTys (A_in ρ)`). -/
theorem frame_body_params {Ω_ref Ω₀ : State} {regions : List RegionVar}
    {argVals : List Val} {paramTys : List Ty} {A_ext : RegionVar → List Val}
    (htyped : List.Forall₂ (WellTypedArg Ω_ref regions) argVals paramTys)
    (hext : InitExternList Ω₀ paramTys A_ext) :
    ∃ A_reb A_rem : RegionVar → List Val,
      ∀ ρ : RegionVar,
        ReborrowExtSpec (A_reb ρ) (A_ext ρ) (A_rem ρ) (projInputsBorrows ρ argVals paramTys) := by
  induction htyped generalizing A_ext with
  | nil =>
    cases hext with
    | nil =>
      exact ⟨fun _ => [], fun _ => [], fun _ => ReborrowExtSpec.empty⟩
  | cons hhead_typed _ ih =>
    cases hext with
    | cons hhead_ext htail_ext _ =>
      obtain ⟨A_reb_hd, A_rem_hd, hspec_hd⟩ := hhead_typed.exists_reborrowExtSpec hhead_ext
      obtain ⟨A_reb_tl, A_rem_tl, hspec_tl⟩ := ih htail_ext
      refine ⟨fun ρ => A_reb_hd ρ ++ A_reb_tl ρ, fun ρ => A_rem_hd ρ ++ A_rem_tl ρ, fun ρ => ?_⟩
      simpa [projInputsBorrows] using ReborrowExtSpec.append (hspec_hd ρ) (hspec_tl ρ)

/-! ## 4. Symbolic Branch Instantiation Helpers (`ifSymbolic` and `matchSymbolic`) -/

/-- If `v` contains no occurrences of `σ` (`v.containsSym σ = false`), then no subvalue looked up
    along any hole step path contains `σ`. -/
theorem State.containsSym_false_of_lookup_of_freshSym {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) :
    v.containsSym σ = Bool.false := by
  induction h generalizing v with
  | id id =>
    simp only [State.lookup] at hlook
    rcases Bool.eq_false_or_eq_true (v.containsSym σ) with htrue | hfalse
    · exfalso; exact hfresh (Or.inl ⟨id, v, hlook, htrue⟩)
    · exact hfalse
  | abs absId idx =>
    simp only [State.lookup] at hlook
    split at hlook <;> try contradiction
    rename_i A hA
    have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
    have hv_mem : v ∈ A.vals := List.mem_of_getElem? hlook
    rcases Bool.eq_false_or_eq_true (v.containsSym σ) with htrue | hfalse
    · exfalso
      apply hfresh (Or.inr ⟨A, hA_mem, ?_⟩)
      simp only [RegionAbs.containsSym, List.any_eq_true]
      exact ⟨v, hv_mem, htrue⟩
    · exact hfalse
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      have hp := ih hpair
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hp
      exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      have hp := ih hpair
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hp
      exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      cases hlook
      simpa [Val.containsSym] using ih hleft
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      cases hlook
      simpa [Val.containsSym] using ih hright
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      cases hlook
      simpa [Val.containsSym] using ih hbor
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      cases hlook
      simpa [Val.containsSym] using ih hloan

/-- Helper: map `f` commutes with `List.set` when `f` fixes all elements of `xs`. -/
theorem List.map_set_of_forall_eq {α : Type _} (f : α → α) (xs : List α)
    (hfix : ∀ x ∈ xs, f x = x) (idx : Nat) (u y : α) (hu : f u = y) :
    (xs.set idx u).map f = xs.set idx y := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.map_cons, hu]
      congr 1
      rw [List.map_congr_left (fun z hz => hfix z (.tail x hz))]
      simp
    | succ i =>
      simp only [List.set_cons_succ, List.map_cons, hfix x (.head xs),
        ih (fun z hz => hfix z (.tail x hz)) i]

/-- General hole-update substitution recovery lemma:
    if `σ` is fresh in `Ω`, `Ω.update h u_sym = some Ω_r`, and `Val.substSym σ w u_sym = u_w`,
    then `Ω.update h u_w = some (Ω_r.substSym σ w)`. -/
theorem State.substSym_of_update_aux {Ω Ω_r : State} {h : Hole} {u_sym u_w w : Val} {σ : SymId}
    (hfresh : Ω.FreshSym σ)
    (hupd : Ω.update h u_sym = some Ω_r)
    (hsub : Val.substSym σ w u_sym = u_w) :
    Ω.update h u_w = some (Ω_r.substSym σ w) := by
  induction h generalizing u_sym u_w Ω_r with
  | id id =>
    simp only [State.update, Option.some.injEq] at hupd ⊢
    subst hupd
    apply State.ext
    · intro id'
      simp only [State.set_apply, State.substSym_apply]
      by_cases h : id' == id
      · simp [h, hsub]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        cases hget : Ω id' with
        | none => rfl
        | some v' =>
          have hnot : v'.containsSym σ = Bool.false :=
            State.containsSym_false_of_lookup_of_freshSym hfresh (h := .id id') hget
          simp [Val.substSym_of_not_containsSym hnot w]
    · simp only [State.set_abs, State.substSym]
      symm
      apply List.map_substSym_eq_self
      intro A hA
      have hnot : A.containsSym σ = Bool.false := by
        rcases Bool.eq_false_or_eq_true (A.containsSym σ) with htrue | hfalse
        · exfalso; exact hfresh (Or.inr ⟨A, hA, htrue⟩)
        · exact hfalse
      exact RegionAbs.substSym_of_not_containsSym hnot w
  | abs absId idx =>
    simp only [State.update] at hupd ⊢
    split at hupd <;> try contradiction
    rename_i A hA
    split at hupd <;> try contradiction
    rename_i hlt
    simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd ⊢
    subst hupd
    have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
    have hnot_A : ∀ v' ∈ A.vals, Val.substSym σ w v' = v' := by
      intro v' hv'
      have hnot : v'.containsSym σ = Bool.false := by
        rcases Bool.eq_false_or_eq_true (v'.containsSym σ) with htrue | hfalse
        · exfalso
          apply hfresh (Or.inr ⟨A, hA_mem, ?_⟩)
          simp only [RegionAbs.containsSym, List.any_eq_true]
          exact ⟨v', hv', htrue⟩
        · exact hfalse
      exact Val.substSym_of_not_containsSym hnot w
    apply State.ext
    · intro id'
      simp only [State.updateAbsVals_apply, State.substSym_apply]
      cases hget : Ω id' with
      | none => rfl
      | some v' =>
        have hnot : v'.containsSym σ = Bool.false :=
          State.containsSym_false_of_lookup_of_freshSym hfresh (h := .id id') hget
        simp [Val.substSym_of_not_containsSym hnot w]
    · simp only [State.updateAbsVals, State.substSym, List.map_map]
      apply List.map_congr_left
      intro B hB
      simp only [Function.comp_apply]
      by_cases h : B.absId == absId
      · simp only [h, ↓reduceIte, RegionAbs.substSym]
        congr 1
        exact (List.map_set_of_forall_eq (Val.substSym σ w) A.vals hnot_A idx u_sym u_w hsub).symm
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        have hnot_abs : B.containsSym σ = Bool.false := by
          rcases Bool.eq_false_or_eq_true (B.containsSym σ) with htrue | hfalse
          · exfalso; exact hfresh (Or.inr ⟨B, hB, htrue⟩)
          · exact hfalse
        exact (RegionAbs.substSym_of_not_containsSym hnot_abs w).symm
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd ⊢
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hnot₁ : v₁.containsSym σ = Bool.false :=
        State.containsSym_false_of_lookup_of_freshSym hfresh (h := .step h₀ .snd)
          (by simp [State.lookup, hpair])
      exact ih hupd (by simp [Val.substSym, hsub, Val.substSym_of_not_containsSym hnot₁ w])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hnot₀ : v₀.containsSym σ = Bool.false :=
        State.containsSym_false_of_lookup_of_freshSym hfresh (h := .step h₀ .fst)
          (by simp [State.lookup, hpair])
      exact ih hupd (by simp [Val.substSym, hsub, Val.substSym_of_not_containsSym hnot₀ w])
    · split at hupd <;> try contradiction
      rename_i v₀ τ₁ hleft
      exact ih hupd (by simp [Val.substSym, hsub])
    · split at hupd <;> try contradiction
      rename_i v₀ τ₀ hright
      exact ih hupd (by simp [Val.substSym, hsub])
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hbor
      exact ih hupd (by simp [Val.substSym, hsub])
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloan
      exact ih hupd (by simp [Val.substSym, hsub])

/-- If `σ` is fresh in `Ω`, `Ω.update h (.sym σ τ) = some Ω_r`, and `w.sizeof = τ.sizeof`,
    then `Ω.update h w = some (Ω_r.substSym σ w)`. -/
theorem State.substSym_of_update_sym {Ω Ω_r : State} {h : Hole} {w : Val} {σ : SymId} {τ : Ty}
    (hfresh : Ω.FreshSym σ)
    (hupd : Ω.update h (.sym σ τ) = some Ω_r)
    (hsize : w.sizeof = τ.sizeof) :
    Ω.update h w = some (Ω_r.substSym σ w) := by
  apply State.substSym_of_update_aux hfresh hupd
  simp [Val.substSym, hsize]

/-- **Symbolic `if` Branch Instantiation Lemma (`ifSymbolic`)**:
    If `Ω_l` has boolean literal `.lit (.bool b)` at hole `h` and `Ω_r` is obtained by replacing
    `h` with `.sym σ .bool` (`σ` fresh in `Ω_l`), then `StateRel Ω_l (Ω_r.substSym σ (.lit (.bool b)))`. -/
theorem StateRel.of_substSym_bool {Ω_l Ω_r : State} {h : Hole} {b : Bool} {σ : SymId}
    (hfresh : Ω_l.FreshSym σ)
    (hlook : Ω_l.lookup h = some (.lit (.bool b)))
    (hupd : Ω_l.update h (.sym σ .bool) = some Ω_r)
    (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
    StateRel Ω_l (Ω_r.substSym σ (.lit (.bool b))) :=
  StateRel.of_update_self hlook (State.substSym_of_update_sym hfresh hupd rfl) huniq

/-- **Symbolic `match` Left-Branch Instantiation Lemma (`matchSymbolic`, `Left` case)**:
    If `Ω_l` has `.left v₀ τ₁` at hole `h` (with `v₀` plain and `v₀.sizeof = τ₀.sizeof`),
    `Ω_r` is obtained by replacing `h` with `.sym σ (.sum τ₀ τ₁)` (`σ` fresh in `Ω_l`),
    and `σ₀` is fresh in `Ω_l`, then `StateRel Ω_l (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁))`. -/
theorem StateRel.of_substSym_left {Ω_l Ω_r : State} {h : Hole} {v₀ : Val}
    {σ σ₀ : SymId} {τ₀ τ₁ : Ty}
    (hfresh : Ω_l.FreshSym σ)
    (hfresh₀ : Ω_l.FreshSym σ₀)
    (hlook : Ω_l.lookup h = some (.left v₀ τ₁))
    (hplain₀ : v₀.isPlainVal = Bool.true)
    (hsize₀ : v₀.sizeof = τ₀.sizeof := by rfl)
    (hty₀ : v₀.ty = τ₀ := by first | rfl | assumption)
    (hupd : Ω_l.update h (.sym σ (.sum τ₀ τ₁)) = some Ω_r)
    (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
    StateRel Ω_l (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁)) := by
  have hupd_sub : Ω_l.update (.step h .left) (.sym σ₀ τ₀) =
      some (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁)) := by
    simp only [State.update, hlook]
    exact State.substSym_of_update_sym hfresh hupd rfl
  have hlook_sub : Ω_l.lookup (.step h .left) = some v₀ := by
    simp [State.lookup, hlook]
  exact StateRel.toSymbolic hlook_sub hplain₀ hfresh₀ hupd_sub hsize₀ hty₀ huniq

/-- **Symbolic `match` Right-Branch Instantiation Lemma (`matchSymbolic`, `Right` case)**:
    If `Ω_l` has `.right v₁ τ₀` at hole `h` (with `v₁` plain and `v₁.sizeof = τ₁.sizeof`),
    `Ω_r` is obtained by replacing `h` with `.sym σ (.sum τ₀ τ₁)` (`σ` fresh in `Ω_l`),
    and `σ₁` is fresh in `Ω_l`, then `StateRel Ω_l (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀))`. -/
theorem StateRel.of_substSym_right {Ω_l Ω_r : State} {h : Hole} {v₁ : Val}
    {σ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hfresh : Ω_l.FreshSym σ)
    (hfresh₁ : Ω_l.FreshSym σ₁)
    (hlook : Ω_l.lookup h = some (.right v₁ τ₀))
    (hplain₁ : v₁.isPlainVal = Bool.true)
    (hsize₁ : v₁.sizeof = τ₁.sizeof := by rfl)
    (hty₁ : v₁.ty = τ₁ := by first | rfl | assumption)
    (hupd : Ω_l.update h (.sym σ (.sum τ₀ τ₁)) = some Ω_r)
    (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
    StateRel Ω_l (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)) := by
  have hupd_sub : Ω_l.update (.step h .right) (.sym σ₁ τ₁) =
      some (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)) := by
    simp only [State.update, hlook]
    exact State.substSym_of_update_sym hfresh hupd rfl
  have hlook_sub : Ω_l.lookup (.step h .right) = some v₁ := by
    simp [State.lookup, hlook]
  exact StateRel.toSymbolic hlook_sub hplain₁ hfresh₁ hupd_sub hsize₁ hty₁ huniq

/-! ## 5. Inductive Forward Simulation (`LLBC# → LLBC+ → LLBC`, Lemma D.5 & Theorem 4.1) -/

/-- Conclusion of Lemma D.5 (`SimStepOutcome prog n Ω_l s S`):
    either `s` diverges at fuel `n`, or `s` panics at fuel `n`, or `s` terminates at fuel `n`
    with a non-panic outcome `r` in a state `Ω₁_l` refining some branch `(r, Ω₁_r) ∈ S`. -/
def SimStepOutcome (prog : Prog) (n : Nat) (Ω_l : State) (s : Stmt)
    (S : List (Outcome × State)) : Prop :=
  StepEvalStmt .llbcPlus prog n Ω_l s .div ∨
  (∃ Ω₁_l, StepEvalStmt .llbcPlus prog n Ω_l s (.done .panic Ω₁_l)) ∨
  (∃ r Ω₁_l Ω₁_r,
    r ≠ .panic ∧
    StepEvalStmt .llbcPlus prog n Ω_l s (.done r Ω₁_l) ∧
    StateRel Ω₁_l Ω₁_r ∧
    (r, Ω₁_r) ∈ S)

/-- Monotonicity of `SimStepOutcome` with respect to branch-list inclusion (`S₁ ⊆ S₂`). -/
theorem SimStepOutcome.mono_branches {prog : Prog} {n : Nat} {Ω_l : State} {s : Stmt}
    {S₁ S₂ : List (Outcome × State)}
    (h : SimStepOutcome prog n Ω_l s S₁)
    (hsub : ∀ res ∈ S₁, res ∈ S₂) :
    SimStepOutcome prog n Ω_l s S₂ := by
  rcases h with hdiv | hpanic | ⟨r, Ω₁_l, Ω₁_r, hr, heval, hrel, hmem⟩
  · exact Or.inl hdiv
  · exact Or.inr (Or.inl hpanic)
  · exact Or.inr (Or.inr ⟨r, Ω₁_l, Ω₁_r, hr, heval, hrel, hsub (r, Ω₁_r) hmem⟩)

/-- Prepending `ReorgStar .llbcPlus Ω₀_l Ω₁_l` preserves `SimStepOutcome` at fuel `k + 1`. -/
theorem SimStepOutcome.of_reorgStar {prog : Prog} {k : Nat} {Ω₀_l Ω₁_l : State} {s : Stmt}
    {S : List (Outcome × State)}
    (hreorg : ReorgStar .llbcPlus Ω₀_l Ω₁_l)
    (h : SimStepOutcome prog (k + 1) Ω₁_l s S) :
    SimStepOutcome prog (k + 1) Ω₀_l s S := by
  rcases h with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr, heval, hrel, hmem⟩
  · exact Or.inl (hdiv.reorgStar hreorg)
  · exact Or.inr (Or.inl ⟨Ω₂_l, hpanic.reorgStar hreorg⟩)
  · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr, heval.reorgStar hreorg, hrel, hmem⟩)

/-- **Theorem C.4 (`StepEvalStmt.preserves_rel`, Appendix C of arXiv:2404.02680)**:
    Combining Lemma C.1 (`EvalOp.preserves_rel`, `EvalRval.preserves_rel`),
    Lemma C.2 (`AssignSwapVar.preserves_rel`, `AssignWrite.preserves_rel`),
    and Lemma C.3 (`Reorg.preserves_rel`), step-indexed statement evaluation
    `StepEvalStmt .llbcPlus` preserves `StateRel`. -/
theorem StepEvalStmt.preserves_rel
    (hhyp : RvalEdgeCaseHyp) (hreorg : ReorgEdgeCaseHyp)
    {prog : Prog} {n : Nat} {Ω_l Ω_r : State} {s : Stmt} {res_r : StepResult}
    (hΩ_l : Ω_l.isConcrete)
    (hΩ_wf : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (heval : StepEvalStmt .llbcPlus prog n Ω_r s res_r) :
    ∃ res_l, StepEvalStmt .llbcPlus prog n Ω_l s res_l ∧ StepResultRel res_l res_r :=
  StepEvalStmt.preserves_rel_of_reorg hhyp (Reorg.preserves_rel hreorg) hΩ_l hΩ_wf hrel heval

/-- **Divergence Preservation (`Diverges.preserves_rel`, Appendix C of arXiv:2404.02680)**:
    If `StateRel Ω_l Ω_r` and `s` diverges from `Ω_r` in `LLBC+`, then `s` diverges from `Ω_l` in `LLBC+`. -/
theorem Diverges.preserves_rel
    (hhyp : RvalEdgeCaseHyp) (hreorg : ReorgEdgeCaseHyp)
    {prog : Prog} {Ω_l Ω_r : State} {s : Stmt}
    (hΩ_l : Ω_l.isConcrete)
    (hΩ_wf : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hdiv : Diverges .llbcPlus prog Ω_r s) :
    Diverges .llbcPlus prog Ω_l s := by
  intro n
  obtain ⟨res_l, heval_l, hres_rel⟩ := StepEvalStmt.preserves_rel hhyp hreorg hΩ_l hΩ_wf hrel (hdiv n)
  cases hres_rel with
  | div => exact heval_l

/-- Branch lookup lemma for `SymEvalLoopCont`: every branch `(r₀, Ω₁_r) ∈ S_body` is handled
    by the corresponding loop continuation rule in `SymEvalLoopCont prog S_body s S`. -/
theorem SymEvalLoopCont.mem_cases {prog : Prog} {S_body S : List (Outcome × State)} {s : Stmt}
    (hcont : SymEvalLoopCont prog S_body s S)
    {r₀ : Outcome} {Ω₁_r : State} (hmem : (r₀, Ω₁_r) ∈ S_body) :
    (r₀ = .brk 0 ∧ (.unit, Ω₁_r) ∈ S) ∨
    (∃ i, r₀ = .brk (i + 1) ∧ (.brk i, Ω₁_r) ∈ S) ∨
    (r₀ = .cont 0 ∧ ∃ S_loop, SymEvalStmt prog Ω₁_r (.loop s) S_loop ∧ ∀ res ∈ S_loop, res ∈ S) ∨
    (∃ i, r₀ = .cont (i + 1) ∧ (.cont i, Ω₁_r) ∈ S) ∨
    (r₀ = .panic ∧ (.panic, Ω₁_r) ∈ S) ∨
    (r₀ = .ret ∧ (.ret, Ω₁_r) ∈ S) := by
  induction S_body generalizing S with
  | nil => nomatch hmem
  | cons hd tl ih =>
    cases hcont with
    | consBreakInner hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact Or.inl ⟨rfl, List.mem_cons_self⟩
      · rcases ih hrest htl with ⟨h₁, h₂⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, S_loop, h₂, h₃⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩
        · exact Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h₁, S_loop, h₂, fun res hres => List.mem_cons_of_mem _ (h₃ res hres)⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
    | @consBreakOuter i₀ _ _ _ _ hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact Or.inr (Or.inl ⟨i₀, rfl, List.mem_cons_self⟩)
      · rcases ih hrest htl with ⟨h₁, h₂⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, S_loop, h₂, h₃⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩
        · exact Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h₁, S_loop, h₂, fun res hres => List.mem_cons_of_mem _ (h₃ res hres)⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
    | consContinueInner hloop hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact Or.inr (Or.inr (Or.inl ⟨rfl, _, hloop, fun _ hres => List.mem_append_left _ hres⟩))
      · rcases ih hrest htl with ⟨h₁, h₂⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, S_loop, h₂, h₃⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨h₁, List.mem_append_right _ h₂⟩
        · exact Or.inr (Or.inl ⟨i, h₁, List.mem_append_right _ h₂⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h₁, S_loop, h₂, fun res hres => List.mem_append_right _ (h₃ res hres)⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h₁, List.mem_append_right _ h₂⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, List.mem_append_right _ h₂⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, List.mem_append_right _ h₂⟩))))
    | @consContinueOuter i₀ _ _ _ _ hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i₀, rfl, List.mem_cons_self⟩)))
      · rcases ih hrest htl with ⟨h₁, h₂⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, S_loop, h₂, h₃⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩
        · exact Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h₁, S_loop, h₂, fun res hres => List.mem_cons_of_mem _ (h₃ res hres)⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
    | consPanic hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, List.mem_cons_self⟩))))
      · rcases ih hrest htl with ⟨h₁, h₂⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, S_loop, h₂, h₃⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩
        · exact Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h₁, S_loop, h₂, fun res hres => List.mem_cons_of_mem _ (h₃ res hres)⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
    | consReturn hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, List.mem_cons_self⟩))))
      · rcases ih hrest htl with ⟨h₁, h₂⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, S_loop, h₂, h₃⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩
        · exact Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h₁, S_loop, h₂, fun res hres => List.mem_cons_of_mem _ (h₃ res hres)⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))

/-- Modular preservation hypotheses for single-step `LLBC# → LLBC+` operations, reorganization,
    and call-site framing (proved in `ReorgPreservation`, `LLBCPlusPreservation`, and `SubstAndFrame`). -/
structure SimPreservationHyp (prog : Prog) : Prop where
  /-- `Reorg` preservation (Lemma D.4): reorganizing `Ω_r` in `LLBC#` simulates by `ReorgStar .llbcPlus` from `Ω_l`. -/
  reorg_preserves :
    ∀ {Ω_l Ω_r Ω₁_r : State},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      Reorg .llbcSharp Ω_r Ω₁_r →
      ∃ Ω₁_l, ReorgStar .llbcPlus Ω_l Ω₁_l ∧ StateRel Ω₁_l Ω₁_r

  /-- Concrete `ifTrue` condition preservation. -/
  ifTrue_preserves :
    ∀ {Ω_l Ω_r Ω'_r : State} {op : Operand},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      EvalOp .llbcSharp Ω_r op .true Ω'_r →
      ∃ Ω₁_l Ω'_l,
        ReorgStar .llbcPlus Ω_l Ω₁_l ∧
        EvalOp .llbcPlus Ω₁_l op .true Ω'_l ∧
        StateRel Ω'_l Ω'_r

  /-- Concrete `ifFalse` condition preservation. -/
  ifFalse_preserves :
    ∀ {Ω_l Ω_r Ω'_r : State} {op : Operand},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      EvalOp .llbcSharp Ω_r op .false Ω'_r →
      ∃ Ω₁_l Ω'_l,
        ReorgStar .llbcPlus Ω_l Ω₁_l ∧
        EvalOp .llbcPlus Ω₁_l op .false Ω'_l ∧
        StateRel Ω'_l Ω'_r

  /-- Symbolic `ifSymbolic` condition preservation and branch instantiation. -/
  ifSymbolic_preserves :
    ∀ {Ω_l Ω_r Ω'_r : State} {op : Operand} {v : Val} {σ : SymId},
      Ω_l.isConcrete →
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      EvalOp .llbcSharp Ω_r op v Ω'_r →
      v.stripLoans = .sym σ .bool →
      ∃ Ω₁_l Ω'_l,
        ReorgStar .llbcPlus Ω_l Ω₁_l ∧
        ((EvalOp .llbcPlus Ω₁_l op .true Ω'_l ∧ StateRel Ω'_l (Ω'_r.substSym σ .true)) ∨
         (EvalOp .llbcPlus Ω₁_l op .false Ω'_l ∧ StateRel Ω'_l (Ω'_r.substSym σ .false)))

  /-- Concrete `matchSum` place-read preservation. -/
  matchSum_preserves :
    ∀ {Ω_l Ω_r : State} {p : Place} {s₀ s₁ s : Stmt} {v_r : Val},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      ReadPlace Ω_r .imm p v_r →
      MatchBranch v_r s₀ s₁ s →
      ∃ Ω₁_l v_l,
        ReorgStar .llbcPlus Ω_l Ω₁_l ∧
        ReadPlace Ω₁_l .imm p v_l ∧
        MatchBranch v_l s₀ s₁ s ∧
        StateRel Ω₁_l Ω_r

  /-- Symbolic `matchSymbolic` place-read preservation and sum branch instantiation. -/
  matchSymbolic_preserves :
    ∀ {Ω_l Ω_r : State} {p : Place} {v_r : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt},
      Ω_l.isConcrete →
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      ReadPlace Ω_r .imm p v_r →
      v_r.stripLoans = .sym σ (.sum τ₀ τ₁) →
      Ω_r.FreshSym σ₀ →
      Ω_r.FreshSym σ₁ →
      ∃ Ω₁_l v_l,
        ReorgStar .llbcPlus Ω_l Ω₁_l ∧
        ReadPlace Ω₁_l .imm p v_l ∧
        ((MatchBranch v_l s₀ s₁ s₀ ∧ StateRel Ω₁_l (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁))) ∨
         (MatchBranch v_l s₀ s₁ s₁ ∧ StateRel Ω₁_l (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀))))

  /-- `output` preservation. -/
  output_preserves :
    ∀ {Ω_l Ω_r : State} {p : Place} {v_r v'_r : Val},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      ReadPlace Ω_r .imm p v_r →
      CopyVal .llbcSharp Ω_r v_r v'_r →
      ∃ Ω₁_l v_l v'_l,
        ReorgStar .llbcPlus Ω_l Ω₁_l ∧
        ReadPlace Ω₁_l .imm p v_l ∧
        CopyVal .llbcPlus Ω₁_l v_l v'_l ∧
        StateRel Ω₁_l Ω_r

  /-- `assign` preservation. -/
  assign_preserves :
    ∀ {Ω_l Ω_r Ω'_r Ω''_r : State} {p : Place} {rv : Rval} {h_r : Hole} {v_r v_p_r : Val} {u_r : Unnamed},
      Ω_l.isConcrete →
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      EvalRval .llbcSharp Ω_r rv v_r Ω'_r →
      ResolvePlace Ω'_r .mut p h_r →
      Ω'_r.lookup h_r = some v_p_r →
      v_p_r.canOverwriteInAssign = Bool.true →
      Ω'_r.update h_r v_r = some Ω''_r →
      Ω''_r (.unnamed u_r) = none →
      v_p_r.sizeof = p.ty.sizeof →
      v_r.sizeof = p.ty.sizeof →
      ∃ Ω₁_l Ω'_l Ω''_l h_l v_l v_p_l u_l,
        ReorgStar .llbcPlus Ω_l Ω₁_l ∧
        EvalRval .llbcPlus Ω₁_l rv v_l Ω'_l ∧
        ResolvePlace Ω'_l .mut p h_l ∧
        Ω'_l.lookup h_l = some v_p_l ∧
        v_p_l.canOverwriteInAssign = Bool.true ∧
        Ω'_l.update h_l v_l = some Ω''_l ∧
        Ω''_l (.unnamed u_l) = none ∧
        v_p_l.sizeof = p.ty.sizeof ∧
        v_l.sizeof = p.ty.sizeof ∧
        StateRel (Ω''_l.set (.unnamed u_l) v_p_l) (Ω''_r.set (.unnamed u_r) v_p_r)

  /-- `callSymbolic` framing and instantiation bridge (Lemmas D.5, D.6, D.7):
      given a borrow-checked callee `fd` (`BorrowChecks prog fd`) and an inductive simulation hypothesis
      at fuel `k` for `(fd.shiftVars _).body`, executing `call dest fnName args` in `LLBC+` at fuel `k + 1`
      satisfies `SimStepOutcome`. -/
  callSymbolic_preserves :
    ∀ {k : Nat} {Ω_l Ω₀_r Ω_n Ω_abs Ω'_r : State}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl} {argVals : List Val}
      {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed},
      BorrowChecks prog fd →
      (∀ {Ω_body_l Ω_body_r : State} {s_body : Stmt} {S_body : List (Outcome × State)},
        Ω_body_l.isConcrete →
        Ω_body_l.WF →
        StateRel Ω_body_l Ω_body_r →
        SymEvalStmt prog Ω_body_r s_body S_body →
        SimStepOutcome prog k Ω_body_l s_body S_body) →
      Ω_l.isConcrete →
      Ω_l.WF →
      StateRel Ω_l Ω₀_r →
      prog.findFun? fnName = some fd →
      EvalArgs .llbcSharp Ω₀_r args argVals Ω_n →
      InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out →
      Ω_abs = Ω_n.pushAbsList As →
      ResolvePlace Ω_abs .mut dest h →
      Ω_abs.lookup h = some v_p →
      v_p.canOverwriteInAssign = Bool.true →
      Ω_abs.update h v_out = some Ω'_r →
      Ω'_r (.unnamed u) = none →
      v_p.sizeof = dest.ty.sizeof →
      v_out.sizeof = dest.ty.sizeof →
      SimStepOutcome prog (k + 1) Ω_l (.call dest fnName args) [(.unit, Ω'_r.set (.unnamed u) v_p)]

/-- Constructs `SimPreservationHyp prog` from `RvalEdgeCaseHyp` (Appendix C Lemma C.1),
    `ReorgEdgeCaseHyp` (Appendix C Lemma C.3), and the three symbolic-instantiation / call-framing
    bridges (`ifSymbolic_preserves`, `matchSymbolic_preserves`, `callSymbolic_preserves`),
    discharging all six concrete preservation obligations via `Reorg.preserves_rel`,
    `EvalOp.preserves_rel`, `ValStateRel.lit_inv`, `ReadPlace.matchBranch_preserves_rel`,
    `ReadPlace.copy_preserves_rel`, `EvalRval.preserves_rel`, and `AssignWrite.preserves_rel`. -/
theorem SimPreservationHyp.of_symbolic {prog : Prog}
    (hrval : RvalEdgeCaseHyp)
    (hreorg : ReorgEdgeCaseHyp)
    (hifSym :
      ∀ {Ω_l Ω_r Ω'_r : State} {op : Operand} {v : Val} {σ : SymId},
        Ω_l.isConcrete →
        Ω_l.WF →
        StateRel Ω_l Ω_r →
        EvalOp .llbcSharp Ω_r op v Ω'_r →
        v.stripLoans = .sym σ .bool →
        ∃ Ω₁_l Ω'_l,
          ReorgStar .llbcPlus Ω_l Ω₁_l ∧
          ((EvalOp .llbcPlus Ω₁_l op .true Ω'_l ∧ StateRel Ω'_l (Ω'_r.substSym σ .true)) ∨
           (EvalOp .llbcPlus Ω₁_l op .false Ω'_l ∧ StateRel Ω'_l (Ω'_r.substSym σ .false))))
    (hmatchSym :
      ∀ {Ω_l Ω_r : State} {p : Place} {v_r : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt},
        Ω_l.isConcrete →
        Ω_l.WF →
        StateRel Ω_l Ω_r →
        ReadPlace Ω_r .imm p v_r →
        v_r.stripLoans = .sym σ (.sum τ₀ τ₁) →
        Ω_r.FreshSym σ₀ →
        Ω_r.FreshSym σ₁ →
        ∃ Ω₁_l v_l,
          ReorgStar .llbcPlus Ω_l Ω₁_l ∧
          ReadPlace Ω₁_l .imm p v_l ∧
          ((MatchBranch v_l s₀ s₁ s₀ ∧ StateRel Ω₁_l (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁))) ∨
           (MatchBranch v_l s₀ s₁ s₁ ∧ StateRel Ω₁_l (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)))))
    (hcallSym :
      ∀ {k : Nat} {Ω_l Ω₀_r Ω_n Ω_abs Ω'_r : State}
        {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl} {argVals : List Val}
        {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed},
        BorrowChecks prog fd →
        (∀ {Ω_body_l Ω_body_r : State} {s_body : Stmt} {S_body : List (Outcome × State)},
          Ω_body_l.isConcrete →
          Ω_body_l.WF →
          StateRel Ω_body_l Ω_body_r →
          SymEvalStmt prog Ω_body_r s_body S_body →
          SimStepOutcome prog k Ω_body_l s_body S_body) →
        Ω_l.isConcrete →
        Ω_l.WF →
        StateRel Ω_l Ω₀_r →
        prog.findFun? fnName = some fd →
        EvalArgs .llbcSharp Ω₀_r args argVals Ω_n →
        InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out →
        Ω_abs = Ω_n.pushAbsList As →
        ResolvePlace Ω_abs .mut dest h →
        Ω_abs.lookup h = some v_p →
        v_p.canOverwriteInAssign = Bool.true →
        Ω_abs.update h v_out = some Ω'_r →
        Ω'_r (.unnamed u) = none →
        v_p.sizeof = dest.ty.sizeof →
        v_out.sizeof = dest.ty.sizeof →
        SimStepOutcome prog (k + 1) Ω_l (.call dest fnName args) [(.unit, Ω'_r.set (.unnamed u) v_p)]) :
    SimPreservationHyp prog where
  reorg_preserves := fun {Ω_l Ω_r _} hΩ_wf hrel hreorg_r => by
    obtain ⟨Ω₁_l, hreorg_l, hrel₁⟩ := Reorg.preserves_rel hreorg hΩ_wf hrel hreorg_r.to_llbcPlus
    exact ⟨Ω₁_l, .step hreorg_l (.refl Ω₁_l), hrel₁⟩
  ifTrue_preserves := fun {Ω_l _ _ _} hΩ_wf hrel hcond => by
    obtain ⟨v_l, Ω'_l, hcond_l, hval_rel⟩ :=
      EvalOp.preserves_rel hrval hΩ_wf hrel (EvalOp.llbcPlus_iff_llbcSharp.mpr hcond)
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    exact ⟨Ω_l, Ω'_l, .refl Ω_l, hcond_l, hrel'⟩
  ifFalse_preserves := fun {Ω_l _ _ _} hΩ_wf hrel hcond => by
    obtain ⟨v_l, Ω'_l, hcond_l, hval_rel⟩ :=
      EvalOp.preserves_rel hrval hΩ_wf hrel (EvalOp.llbcPlus_iff_llbcSharp.mpr hcond)
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    exact ⟨Ω_l, Ω'_l, .refl Ω_l, hcond_l, hrel'⟩
  ifSymbolic_preserves := hifSym
  matchSum_preserves := fun {Ω_l _ _ _ _ _ _} hΩ_wf hrel hread hbranch => by
    obtain ⟨v_l, hread_l, hbranch_l⟩ := ReadPlace.matchBranch_preserves_rel hrval hΩ_wf hrel hread hbranch
    exact ⟨Ω_l, v_l, .refl Ω_l, hread_l, hbranch_l, hrel⟩
  matchSymbolic_preserves := hmatchSym
  output_preserves := fun {Ω_l _ _ _ _} hΩ_wf hrel hread hcopy => by
    obtain ⟨v_l, v'_l, hread_l, hcopy_l, _⟩ :=
      ReadPlace.copy_preserves_rel hrval hΩ_wf hrel hread (CopyVal.llbcPlus_iff_llbcSharp.mpr hcopy)
    exact ⟨Ω_l, v_l, v'_l, .refl Ω_l, hread_l, hcopy_l, hrel⟩
  assign_preserves := fun {Ω_l _ _ _ _ _ _ _ _ _} hΩ_l hΩ_wf hrel hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v => by
    obtain ⟨v_l, Ω'_l, hrv_l, hval_rel⟩ :=
      EvalRval.preserves_rel hrval hΩ_l hΩ_wf hrel (EvalRval.llbcPlus_iff_llbcSharp.mpr hrv)
    have hwrite_r : AssignWrite _ _ _ _ :=
      ⟨_, _, _, _, hres, hlook, hoverwrite, hupd, hfresh, rfl, hsize_p, hsize_v⟩
    obtain ⟨_, ⟨h_l, v_p_l, Ω''_l, u_l, hres_l, hlook_l, hover_l, hupd_l, hfresh_l, rfl, hsize_p_l, hsize_v_l⟩, hrel_out⟩ :=
      AssignWrite.preserves_rel hval_rel hwrite_r hrv.canBeRval_true
    exact ⟨Ω_l, Ω'_l, Ω''_l, h_l, v_l, v_p_l, u_l, .refl Ω_l, hrv_l, hres_l, hlook_l, hover_l,
      hupd_l, hfresh_l, hsize_p_l, hsize_v_l, hrel_out⟩
  callSymbolic_preserves := hcallSym

/-! ### 5A. Proof of `ifSymbolic_preserves` -/

private def Val.unsharedSymCount (σ : SymId) : Val → Nat
  | .sym σ' _ => if σ == σ' then 1 else 0
  | .left v _ | .right v _ | .borrowMut _ v => v.unsharedSymCount σ
  | .pair v₀ v₁ => v₀.unsharedSymCount σ + v₁.unsharedSymCount σ
  | .loanShr _ _ | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ignored _ => 0


private theorem Val.unsharedSymCount_le_totalSymCount (σ : SymId) (v : Val) :
    v.unsharedSymCount σ ≤ v.countSym σ := by
  induction v <;> simp only [Val.unsharedSymCount, Val.countSym] <;> omega

private theorem Val.containsSym_eq_false_iff_totalSymCount_eq_zero (σ : SymId) (v : Val) :
    v.containsSym σ = Bool.false ↔ v.countSym σ = 0 := by
  induction v with
  | sym σ' _ =>
    simp only [Val.containsSym, Val.countSym]
    by_cases h : σ == σ' <;> simp [h]
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.containsSym, Val.countSym]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.containsSym, Val.countSym] using ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff, Val.countSym, ih₀, ih₁]
    omega

private theorem Val.totalSymCount_eq_zero_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (σ : SymId) :
    v.countSym σ = 0 :=
  (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mp
    (Val.containsSym_false_of_isAnonClearable hv σ)

private theorem Val.unsharedSymCount_substLoan (σ : SymId) (ℓ₁ ℓ₀ : Loan) (v : Val) :
    (v.substLoan ℓ₁ ℓ₀).unsharedSymCount σ = v.unsharedSymCount σ := by
  induction v <;> simp_all [Val.substLoan, Val.unsharedSymCount]

private theorem Val.totalSymCount_substLoan (σ : SymId) (ℓ₁ ℓ₀ : Loan) (v : Val) :
    (v.substLoan ℓ₁ ℓ₀).countSym σ = v.countSym σ := by
  induction v <;> simp_all [Val.substLoan, Val.countSym]

private def State.varUnsharedSymCount (Ω : State) (x : Var) (σ : SymId) : Nat :=
  match Ω (.var x) with
  | some v => v.unsharedSymCount σ
  | none => 0

private def State.idTotalSymCount (Ω : State) (id : Ident) (σ : SymId) : Nat :=
  match Ω id with
  | some v => v.countSym σ
  | none => 0

private theorem State.freshSym_iff_counts_zero (Ω : State) (σ : SymId) :
    Ω.FreshSym σ ↔
      (∀ id : Ident, Ω.idTotalSymCount id σ = 0) ∧
      (∀ A ∈ Ω.abs, A.containsSym σ = Bool.false) := by
  constructor
  · intro hfresh
    refine ⟨fun id => ?_, fun A hA => ?_⟩
    · simp only [State.idTotalSymCount]
      cases hget : Ω id with
      | none => rfl
      | some v =>
        exact (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mp
          (State.containsSym_false_of_lookup_of_freshSym hfresh (h := .id id) hget)
    · rcases Bool.eq_false_or_eq_true (A.containsSym σ) with htrue | hfalse
      · exfalso; exact hfresh (Or.inr ⟨A, hA, htrue⟩)
      · exact hfalse
  · rintro ⟨hid, habs⟩ (⟨id, v, hget, hcon⟩ | ⟨A, hA, hcon⟩)
    · have hz := hid id
      simp only [State.idTotalSymCount, hget] at hz
      have hfalse := (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mpr hz
      rw [hfalse] at hcon; contradiction
    · rw [habs A hA] at hcon; contradiction

private theorem State.lookup_id_totalSymCount_le {Ω : State} {h : Hole} {id₀ : Ident} {u : Val}
    (hroot : h.root = .id id₀) (hlook : Ω.lookup h = some u) (σ : SymId) :
    u.countSym σ ≤ Ω.idTotalSymCount id₀ σ := by
  induction h generalizing u with
  | id id =>
    injection hroot with hEq; subst hEq
    simp [State.lookup] at hlook
    simp [State.idTotalSymCount, hlook]
  | abs _ _ => cases hroot
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have h := ih hroot hpair; simp only [Val.countSym] at h; omega
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have h := ih hroot hpair; simp only [Val.countSym] at h; omega
    · split at hlook <;> try contradiction
      rename_i v₀ _ hleft; cases hlook
      simpa [Val.countSym] using ih hroot hleft
    · split at hlook <;> try contradiction
      rename_i v₀ _ hright; cases hlook
      simpa [Val.countSym] using ih hroot hright
    · split at hlook <;> try contradiction
      rename_i _ v₀ hbor; cases hlook
      simpa [Val.countSym] using ih hroot hbor
    · split at hlook <;> try contradiction
      rename_i _ v₀ hloan; cases hlook
      simpa [Val.countSym] using ih hroot hloan

private theorem State.lookup_var_unshared_add_total_le {Ω : State} {h : Hole} {x₀ : Var} {u : Val}
    (hroot : h.root = .id (.var x₀)) (hlook : Ω.lookup h = some u) (σ : SymId) :
    Ω.varUnsharedSymCount x₀ σ + u.countSym σ ≤
      Ω.idTotalSymCount (.var x₀) σ + u.unsharedSymCount σ := by
  induction h generalizing u with
  | id id =>
    injection hroot with hEq; subst hEq
    simp only [State.lookup] at hlook
    simp only [State.varUnsharedSymCount, State.idTotalSymCount, hlook]
    omega
  | abs _ _ => cases hroot
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have h := ih hroot hpair
      have hle := Val.unsharedSymCount_le_totalSymCount σ v₁
      simp only [Val.countSym, Val.unsharedSymCount] at h
      omega
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have h := ih hroot hpair
      have hle := Val.unsharedSymCount_le_totalSymCount σ v₀
      simp only [Val.countSym, Val.unsharedSymCount] at h
      omega
    · split at hlook <;> try contradiction
      rename_i v₀ _ hleft; cases hlook
      simpa [Val.countSym, Val.unsharedSymCount] using ih hroot hleft
    · split at hlook <;> try contradiction
      rename_i v₀ _ hright; cases hlook
      simpa [Val.countSym, Val.unsharedSymCount] using ih hroot hright
    · split at hlook <;> try contradiction
      rename_i _ v₀ hbor; cases hlook
      simpa [Val.countSym, Val.unsharedSymCount] using ih hroot hbor
    · split at hlook <;> try contradiction
      rename_i _ v₀ hloan; cases hlook
      have h := ih hroot hloan
      simp only [Val.countSym, Val.unsharedSymCount] at h
      omega

private theorem State.lookup_var_unshared_le_of_not_insideShared {Ω : State} {h : Hole} {x₀ : Var} {u : Val}
    (hroot : h.root = .id (.var x₀))
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook : Ω.lookup h = some u) (σ : SymId) :
    u.unsharedSymCount σ ≤ Ω.varUnsharedSymCount x₀ σ := by
  induction h generalizing u with
  | id id =>
    injection hroot with hEq; subst hEq
    simp only [State.lookup] at hlook
    simp [State.varUnsharedSymCount, hlook]
  | abs _ _ => cases hroot
  | step h₀ δ ih =>
    simp only [Hole.insideSharedValue, Bool.or_eq_false_iff] at hnotShr
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have h := ih hroot hnotShr.2 hpair
      simp only [Val.unsharedSymCount] at h; omega
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have h := ih hroot hnotShr.2 hpair
      simp only [Val.unsharedSymCount] at h; omega
    · split at hlook <;> try contradiction
      rename_i v₀ _ hleft; cases hlook
      simpa [Val.unsharedSymCount] using ih hroot hnotShr.2 hleft
    · split at hlook <;> try contradiction
      rename_i v₀ _ hright; cases hlook
      simpa [Val.unsharedSymCount] using ih hroot hnotShr.2 hright
    · split at hlook <;> try contradiction
      rename_i _ v₀ hbor; cases hlook
      simpa [Val.unsharedSymCount] using ih hroot hnotShr.2 hbor
    · simp [ValStep.isShared] at hnotShr

private theorem State.update_id_symCounts {Ω Ω' : State} {h : Hole} {id₀ : Ident} {u w : Val}
    (hroot : h.root = .id id₀)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') (σ : SymId) :
    Ω'.abs = Ω.abs ∧
    (∀ id : Ident, id ≠ id₀ → Ω' id = Ω id) ∧
    Ω'.idTotalSymCount id₀ σ + u.countSym σ = Ω.idTotalSymCount id₀ σ + w.countSym σ ∧
    (∀ x₀ : Var, id₀ = .var x₀ →
      (h.insideSharedValue = Bool.false →
        Ω'.varUnsharedSymCount x₀ σ + u.unsharedSymCount σ =
          Ω.varUnsharedSymCount x₀ σ + w.unsharedSymCount σ) ∧
      (h.insideSharedValue = Bool.true →
        Ω'.varUnsharedSymCount x₀ σ = Ω.varUnsharedSymCount x₀ σ)) := by
  induction h generalizing u w Ω' with
  | id id =>
    injection hroot with hEq; subst hEq
    simp only [State.lookup] at hlook
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    refine ⟨rfl, fun id hne => State.set_ne Ω w hne, ?_, ?_⟩
    · simp [State.idTotalSymCount, hlook, Nat.add_comm]
    · intro x₀ hEq; subst hEq
      simp [Hole.insideSharedValue, State.varUnsharedSymCount, hlook, Nat.add_comm]
  | abs _ _ => cases hroot
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> simp only [State.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      rw [hpair] at hupd
      obtain ⟨habs, hne, htot, hunsh⟩ := ih hroot hpair hupd
      refine ⟨habs, hne, ?_, fun x₀ hx₀ => ?_⟩
      · simp only [Val.countSym] at htot; omega
      · obtain ⟨hf, ht⟩ := hunsh x₀ hx₀
        simp only [Hole.insideSharedValue, ValStep.isShared, Bool.false_or]
        refine ⟨fun hns => ?_, ht⟩
        have hf' := hf hns
        simp only [Val.unsharedSymCount] at hf'; omega
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      rw [hpair] at hupd
      obtain ⟨habs, hne, htot, hunsh⟩ := ih hroot hpair hupd
      refine ⟨habs, hne, ?_, fun x₀ hx₀ => ?_⟩
      · simp only [Val.countSym] at htot; omega
      · obtain ⟨hf, ht⟩ := hunsh x₀ hx₀
        simp only [Hole.insideSharedValue, ValStep.isShared, Bool.false_or]
        refine ⟨fun hns => ?_, ht⟩
        have hf' := hf hns
        simp only [Val.unsharedSymCount] at hf'; omega
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      rw [hleft] at hupd
      obtain ⟨habs, hne, htot, hunsh⟩ := ih hroot hleft hupd
      refine ⟨habs, hne, by simpa [Val.countSym] using htot, fun x₀ hx₀ => ?_⟩
      obtain ⟨hf, ht⟩ := hunsh x₀ hx₀
      simpa [Hole.insideSharedValue, ValStep.isShared, Val.unsharedSymCount] using ⟨hf, ht⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      rw [hright] at hupd
      obtain ⟨habs, hne, htot, hunsh⟩ := ih hroot hright hupd
      refine ⟨habs, hne, by simpa [Val.countSym] using htot, fun x₀ hx₀ => ?_⟩
      obtain ⟨hf, ht⟩ := hunsh x₀ hx₀
      simpa [Hole.insideSharedValue, ValStep.isShared, Val.unsharedSymCount] using ⟨hf, ht⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      rw [hbor] at hupd
      obtain ⟨habs, hne, htot, hunsh⟩ := ih hroot hbor hupd
      refine ⟨habs, hne, by simpa [Val.countSym] using htot, fun x₀ hx₀ => ?_⟩
      obtain ⟨hf, ht⟩ := hunsh x₀ hx₀
      simpa [Hole.insideSharedValue, ValStep.isShared, Val.unsharedSymCount] using ⟨hf, ht⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      rw [hloan] at hupd
      obtain ⟨habs, hne, htot, hunsh⟩ := ih hroot hloan hupd
      refine ⟨habs, hne, by simpa [Val.countSym] using htot, fun x₀ hx₀ => ?_⟩
      obtain ⟨hf, ht⟩ := hunsh x₀ hx₀
      simp only [Hole.insideSharedValue, ValStep.isShared, Bool.true_or, Bool.true_eq_false]
      refine ⟨fun h => False.elim (absurd h (by decide)), fun _ => ?_⟩
      cases hns : h₀.insideSharedValue
      · have hf' := hf hns
        simpa [Val.unsharedSymCount] using hf'
      · exact ht hns

private theorem State.lookup_abs_containsSym_false {Ω : State} {h : Hole} {absId₀ : AbsId} {idx₀ : Nat}
    {u : Val} {σ : SymId}
    (hroot : h.root = .abs absId₀ idx₀)
    (habs : ∀ A ∈ Ω.abs, A.containsSym σ = Bool.false)
    (hlook : Ω.lookup h = some u) :
    u.containsSym σ = Bool.false := by
  induction h generalizing u with
  | id _ => cases hroot
  | abs absId idx =>
    simp only [State.lookup] at hlook
    split at hlook <;> try contradiction
    rename_i A hA
    have hno := habs A (List.mem_of_find?_eq_some hA)
    simp only [RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hno
    exact hno u (List.mem_of_getElem? hlook)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; cases hlook
      have hp' := ih hroot hp; simp only [Val.containsSym, Bool.or_eq_false_iff] at hp'; exact hp'.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; cases hlook
      have hp' := ih hroot hp; simp only [Val.containsSym, Bool.or_eq_false_iff] at hp'; exact hp'.2
    · split at hlook <;> try contradiction
      rename_i v₀ _ hl; cases hlook; simpa [Val.containsSym] using ih hroot hl
    · split at hlook <;> try contradiction
      rename_i v₀ _ hr; cases hlook; simpa [Val.containsSym] using ih hroot hr
    · split at hlook <;> try contradiction
      rename_i _ v₀ hb; cases hlook; simpa [Val.containsSym] using ih hroot hb
    · split at hlook <;> try contradiction
      rename_i _ v₀ hl; cases hlook; simpa [Val.containsSym] using ih hroot hl

private theorem State.update_abs_env_and_sym {Ω Ω' : State} {h : Hole} {absId₀ : AbsId} {idx₀ : Nat} {w : Val}
    (hroot : h.root = .abs absId₀ idx₀)
    (hupd : Ω.update h w = some Ω') :
    (∀ id : Ident, Ω' id = Ω id) ∧
    (∀ σ : SymId, (∀ A ∈ Ω.abs, A.containsSym σ = Bool.false) →
      w.containsSym σ = Bool.false →
      ∀ A' ∈ Ω'.abs, A'.containsSym σ = Bool.false) := by
  induction h generalizing w Ω' with
  | id _ => cases hroot
  | abs absId idx =>
    injection hroot with ha hi; subst ha hi
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd; subst hupd
      refine ⟨fun _ => rfl, fun σ habs hw B' hB' => ?_⟩
      simp only [State.updateAbsVals, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      by_cases hEq : B.absId == absId
      · simp only [hEq, ↓reduceIte, RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true]
        intro u hu
        rcases List.mem_or_eq_of_mem_set hu with huA | rfl
        · have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hfind
          have hA_no := habs A hA_mem
          simp only [RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no
          exact hA_no u huA
        · exact hw
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
        exact habs B hB
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      obtain ⟨henv, habs'⟩ := ih hroot hupd
      refine ⟨henv, fun σ habs hw => habs' σ habs ?_⟩
      have hp := State.lookup_abs_containsSym_false (h := h₀) hroot habs hpair
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hp
      simp [Val.containsSym, hw, hp.2]
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      obtain ⟨henv, habs'⟩ := ih hroot hupd
      refine ⟨henv, fun σ habs hw => habs' σ habs ?_⟩
      have hp := State.lookup_abs_containsSym_false (h := h₀) hroot habs hpair
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hp
      simp [Val.containsSym, hp.1, hw]
    · split at hupd <;> try contradiction
      obtain ⟨henv, habs'⟩ := ih hroot hupd
      exact ⟨henv, fun σ habs hw => habs' σ habs (by simpa [Val.containsSym] using hw)⟩
    · split at hupd <;> try contradiction
      obtain ⟨henv, habs'⟩ := ih hroot hupd
      exact ⟨henv, fun σ habs hw => habs' σ habs (by simpa [Val.containsSym] using hw)⟩
    · split at hupd <;> try contradiction
      obtain ⟨henv, habs'⟩ := ih hroot hupd
      exact ⟨henv, fun σ habs hw => habs' σ habs (by simpa [Val.containsSym] using hw)⟩
    · split at hupd <;> try contradiction
      obtain ⟨henv, habs'⟩ := ih hroot hupd
      exact ⟨henv, fun σ habs hw => habs' σ habs (by simpa [Val.containsSym] using hw)⟩

private theorem ToAbs.containsSym_false_of_val {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) {σ : SymId} (hv : v.containsSym σ = Bool.false) :
    ∀ A ∈ As, A.containsSym σ = Bool.false := by
  induction hto with
  | empty _ => intro _ h; nomatch h
  | plain _ _ _ =>
    intro A hA; simp at hA; subst hA
    simp [RegionAbs.containsSym, hv]
  | sumLeft _ ih | sumRight _ ih =>
    exact ih (by simpa [Val.containsSym] using hv)
  | pair _ _ _ ihl ihr =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hv
    intro A hA
    rcases List.mem_append.mp hA with hl | hr
    · exact ihl hv.1 A hl
    · exact ihr hv.2 A hr
  | sharedBorrow _ _ _ | mutLoan _ _ _ _ =>
    intro A hA; simp at hA; subst hA
    simp [RegionAbs.containsSym, Val.containsSym]
  | sharedLoan _ _ _ _ _ =>
    intro A hA; simp at hA; subst hA
    simpa [RegionAbs.containsSym, Val.containsSym] using hv
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [Val.containsSym] at hv
    intro A hA; simp at hA; subst hA
    simp only [RegionAbs.containsSym, List.any_cons, Val.containsSym, Bool.false_or, List.any_eq_false, Bool.not_eq_true]
    intro w hw
    rw [List.mem_flatMap] at hw
    obtain ⟨B, hB, hwB⟩ := hw
    have hB_no := ih hv B hB
    simp only [RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hB_no
    exact hB_no w hwB

private theorem MergeAbs.containsSym_false {A₀ A₁ A : RegionAbs}
    (hmerge : MergeAbs A₀ A₁ A) {σ : SymId}
    (h₀ : A₀.containsSym σ = Bool.false)
    (h₁ : A₁.containsSym σ = Bool.false) :
    A.containsSym σ = Bool.false := by
  induction hmerge with
  | union _ _ _ =>
    simp only [RegionAbs.containsSym, List.any_append, Bool.or_eq_false_iff]
    exact ⟨h₀, h₁⟩
  | mutCancel hvals₀ hvals₁ _ ih =>
    apply ih
    · simp only [RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at h₀ ⊢
      intro u hu
      apply h₀ u; rw [hvals₀]
      rcases List.mem_append.mp hu with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
    · simp only [RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at h₁ ⊢
      intro u hu
      apply h₁ u; rw [hvals₁]
      rcases List.mem_append.mp hu with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
  | sharedCancel _ hvals₁ _ ih =>
    apply ih h₀
    simp only [RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at h₁ ⊢
    intro u hu
    apply h₁ u; rw [hvals₁]
    rcases List.mem_append.mp hu with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs

private def UnsharedSymUnique (Ω : State) : Prop :=
  ∀ (x : Var) (σ : SymId),
    1 ≤ Ω.varUnsharedSymCount x σ →
      Ω.idTotalSymCount (.var x) σ = 1 ∧
      (∀ id : Ident, id ≠ .var x → Ω.idTotalSymCount id σ = 0) ∧
      (∀ A ∈ Ω.abs, A.containsSym σ = Bool.false)

private theorem UnsharedSymUnique.of_isConcrete {Ω : State} (hΩ : Ω.isConcrete) :
    UnsharedSymUnique Ω := by
  intro x σ hpos
  cases hget : Ω (.var x) with
  | none => simp [State.varUnsharedSymCount, hget] at hpos
  | some v =>
    simp only [State.varUnsharedSymCount, hget] at hpos
    have hconc := hΩ.2 (.var x) v hget
    have hz : v.countSym σ = 0 :=
      (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mp
        (Val.containsSym_eq_false_of_isConcrete hconc σ)
    have hle := Val.unsharedSymCount_le_totalSymCount σ v
    omega

private theorem UnsharedSymUnique.of_env_eq_and_abs_sub {Ω₁ Ω₂ : State}
    (hu : UnsharedSymUnique Ω₁)
    (henv : ∀ id : Ident, Ω₂ id = Ω₁ id)
    (habs : ∀ σ : SymId, (∀ A ∈ Ω₁.abs, A.containsSym σ = Bool.false) →
      ∀ A' ∈ Ω₂.abs, A'.containsSym σ = Bool.false) :
    UnsharedSymUnique Ω₂ := by
  intro x σ hpos
  have hunsh_eq : Ω₂.varUnsharedSymCount x σ = Ω₁.varUnsharedSymCount x σ := by
    simp [State.varUnsharedSymCount, henv (.var x)]
  rw [hunsh_eq] at hpos
  obtain ⟨htot, hother, habs₁⟩ := hu x σ hpos
  refine ⟨?_, fun id hne => ?_, habs σ habs₁⟩
  · simpa [State.idTotalSymCount, henv (.var x)] using htot
  · simpa [State.idTotalSymCount, henv id] using hother id hne

private theorem UnsharedSymUnique.of_single_update_same_counts {Ω₁ Ω₂ : State} {h : Hole} {u w : Val}
    (hu : UnsharedSymUnique Ω₁)
    (hlook : Ω₁.lookup h = some u)
    (hupd : Ω₁.update h w = some Ω₂)
    (htot_eq : ∀ σ, w.countSym σ = u.countSym σ)
    (hunsh_le : ∀ σ, w.unsharedSymCount σ ≤ u.unsharedSymCount σ)
    (habs_con : ∀ σ, u.containsSym σ = Bool.false → w.containsSym σ = Bool.false) :
    UnsharedSymUnique Ω₂ := by
  rcases hroot_cases : h.root with id₀ | ⟨absId₀, idx₀⟩
  · intro x σ hpos
    obtain ⟨habs_eq, hne_id, htot_id, hunsh_var⟩ := State.update_id_symCounts hroot_cases hlook hupd σ
    have hpos₁ : 1 ≤ Ω₁.varUnsharedSymCount x σ := by
      by_cases hx : id₀ = .var x
      · obtain ⟨hf, ht⟩ := hunsh_var x hx
        cases hns : h.insideSharedValue
        · have hf' := hf hns; have hle := hunsh_le σ; omega
        · have ht' := ht hns; omega
      · have heq := hne_id (.var x) (Ne.symm hx)
        simpa [State.varUnsharedSymCount, heq] using hpos
    obtain ⟨htot₁, hother₁, habs₁⟩ := hu x σ hpos₁
    refine ⟨?_, fun id hne => ?_, by rwa [habs_eq]⟩
    · by_cases hx : id₀ = .var x
      · subst hx; have heq := htot_eq σ; omega
      · simpa [State.idTotalSymCount, hne_id (.var x) (Ne.symm hx)] using htot₁
    · by_cases hid : id = id₀
      · rw [hid] at hne ⊢
        have hz := hother₁ id₀ hne
        have heq := htot_eq σ
        omega
      · simpa [State.idTotalSymCount, hne_id id hid] using hother₁ id hne
  · obtain ⟨henv, habs_upd⟩ := State.update_abs_env_and_sym hroot_cases hupd
    apply UnsharedSymUnique.of_env_eq_and_abs_sub hu henv
    intro σ habs₁
    have hfresh_fake : u.containsSym σ = Bool.false :=
      State.lookup_abs_containsSym_false hroot_cases habs₁ hlook
    exact habs_upd σ habs₁ (habs_con σ hfresh_fake)

private theorem RewriteBorrowShr.preserves_unsharedSymUnique {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hu : UnsharedSymUnique Ω₁) :
    UnsharedSymUnique Ω₂ := by
  induction hrew with
  | refl => exact hu
  | step _ hlook hupd _ ih =>
    exact UnsharedSymUnique.of_single_update_same_counts ih hlook hupd
      (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ _ => rfl)

private theorem RewriteBorrowShrRes.preserves_unsharedSymUnique {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hu : UnsharedSymUnique Ω₁) :
    UnsharedSymUnique Ω₂ := by
  induction hrew with
  | refl => exact hu
  | stepShr _ hlook hupd _ ih =>
    exact UnsharedSymUnique.of_single_update_same_counts ih hlook hupd
      (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ _ => rfl)
  | stepRes _ hlook hupd _ ih =>
    exact UnsharedSymUnique.of_single_update_same_counts ih hlook hupd
      (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ _ => rfl)

private theorem RewriteBorrowShr.symCounts_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (σ : SymId) :
    (∀ x : Var, Ω₂.varUnsharedSymCount x σ = Ω₁.varUnsharedSymCount x σ) ∧
    (∀ id : Ident, Ω₂.idTotalSymCount id σ = Ω₁.idTotalSymCount id σ) ∧
    ((∀ A ∈ Ω₁.abs, A.containsSym σ = Bool.false) → ∀ A' ∈ Ω₂.abs, A'.containsSym σ = Bool.false) := by
  induction hrew with
  | refl => exact ⟨fun _ => rfl, fun _ => rfl, fun h => h⟩
  | @step Ω_m Ω_n hr_h _ hr_look hr_upd _ ih =>
    obtain ⟨ih_u, ih_t, ih_a⟩ := ih
    rcases hrr : hr_h.root with id₀ | ⟨_, _⟩
    · obtain ⟨habs_eq, hne_id, htot_id, hunsh_v⟩ := State.update_id_symCounts hrr hr_look hr_upd σ
      refine ⟨fun x => ?_, fun id => ?_, fun h => ?_⟩
      · rw [← ih_u x]
        by_cases hx : id₀ = .var x
        · obtain ⟨hf, ht⟩ := hunsh_v x hx
          cases hns : hr_h.insideSharedValue
          · have hf' := hf hns; simp only [Val.unsharedSymCount] at hf'; omega
          · exact ht hns
        · simp [State.varUnsharedSymCount, hne_id (.var x) (Ne.symm hx)]
      · rw [← ih_t id]
        by_cases hid : id = id₀
        · subst hid; simp only [Val.countSym] at htot_id; omega
        · simp [State.idTotalSymCount, hne_id id hid]
      · rw [habs_eq]; exact ih_a h
    · obtain ⟨henv, habs_upd⟩ := State.update_abs_env_and_sym hrr hr_upd
      refine ⟨fun x => ?_, fun id => ?_, fun h => habs_upd σ (ih_a h) rfl⟩
      · rw [← ih_u x]; simp [State.varUnsharedSymCount, henv (.var x)]
      · rw [← ih_t id]; simp [State.idTotalSymCount, henv id]

private theorem RewriteBorrowShrRes.symCounts_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (σ : SymId) :
    (∀ x : Var, Ω₂.varUnsharedSymCount x σ = Ω₁.varUnsharedSymCount x σ) ∧
    (∀ id : Ident, Ω₂.idTotalSymCount id σ = Ω₁.idTotalSymCount id σ) ∧
    ((∀ A ∈ Ω₁.abs, A.containsSym σ = Bool.false) → ∀ A' ∈ Ω₂.abs, A'.containsSym σ = Bool.false) := by
  induction hrew with
  | refl => exact ⟨fun _ => rfl, fun _ => rfl, fun h => h⟩
  | @stepShr Ω_m Ω_n hr_h _ hr_look hr_upd _ ih | @stepRes Ω_m Ω_n hr_h _ hr_look hr_upd _ ih =>
    obtain ⟨ih_u, ih_t, ih_a⟩ := ih
    rcases hrr : hr_h.root with id₀ | ⟨_, _⟩
    · obtain ⟨habs_eq, hne_id, htot_id, hunsh_v⟩ := State.update_id_symCounts hrr hr_look hr_upd σ
      refine ⟨fun x => ?_, fun id => ?_, fun h => ?_⟩
      · rw [← ih_u x]
        by_cases hx : id₀ = .var x
        · obtain ⟨hf, ht⟩ := hunsh_v x hx
          cases hns : hr_h.insideSharedValue
          · have hf' := hf hns; simp only [Val.unsharedSymCount] at hf'; omega
          · exact ht hns
        · simp [State.varUnsharedSymCount, hne_id (.var x) (Ne.symm hx)]
      · rw [← ih_t id]
        by_cases hid : id = id₀
        · subst hid; simp only [Val.countSym] at htot_id; omega
        · simp [State.idTotalSymCount, hne_id id hid]
      · rw [habs_eq]; exact ih_a h
    · obtain ⟨henv, habs_upd⟩ := State.update_abs_env_and_sym hrr hr_upd
      refine ⟨fun x => ?_, fun id => ?_, fun h => habs_upd σ (ih_a h) rfl⟩
      · rw [← ih_u x]; simp [State.varUnsharedSymCount, henv (.var x)]
      · rw [← ih_t id]; simp [State.idTotalSymCount, henv id]

private theorem RewriteBorrowShrList.symCounts_eq {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (σ : SymId) :
    (∀ x : Var, Ω₂.varUnsharedSymCount x σ = Ω₁.varUnsharedSymCount x σ) ∧
    (∀ id : Ident, Ω₂.idTotalSymCount id σ = Ω₁.idTotalSymCount id σ) ∧
    ((∀ A ∈ Ω₁.abs, A.containsSym σ = Bool.false) → ∀ A' ∈ Ω₂.abs, A'.containsSym σ = Bool.false) := by
  induction hrew with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl, fun h => h⟩
  | cons hhead _ ih =>
    obtain ⟨h₁_u, h₁_t, h₁_a⟩ := hhead.symCounts_eq σ
    obtain ⟨ih_u, ih_t, ih_a⟩ := ih
    exact ⟨fun x => (ih_u x).trans (h₁_u x),
      fun id => (ih_t id).trans (h₁_t id),
      fun h => ih_a (h₁_a h)⟩

private theorem SharedReborrowVal.containsSym_false_of_not_freshSym
    {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    {σ : SymId} (hv : v.containsSym σ = Bool.false) (hnf : ¬ Ω.FreshSym σ) :
    v_k.containsSym σ = Bool.false ∧ v_f.containsSym σ = Bool.false := by
  induction h with
  | lit _ | borrowShr _ => exact ⟨rfl, rfl⟩
  | @sym _ σ' _ _ hfs _ _ =>
    have hne : σ ≠ σ' := fun hEq => hnf (hEq ▸ hfs)
    exact ⟨hv, by simp [Val.containsSym, beq_false_of_ne hne]⟩
  | left _ _ ih | right _ _ ih =>
    obtain ⟨hk, hf⟩ := ih (by simpa [Val.containsSym] using hv)
    exact ⟨by simpa [Val.containsSym] using hk, by simpa [Val.containsSym] using hf⟩
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hv
    obtain ⟨hk₁, hf₁⟩ := ih₁ hv.1
    obtain ⟨hk₂, hf₂⟩ := ih₂ hv.2
    exact ⟨by simp [Val.containsSym, hk₁, hk₂], by simp [Val.containsSym, hf₁, hf₂]⟩
  | loanShr_keep _ ih =>
    obtain ⟨hk, hf⟩ := ih (by simpa [Val.containsSym] using hv)
    exact ⟨by simpa [Val.containsSym] using hk, hf⟩
  | loanShr_fresh _ ih =>
    obtain ⟨hk, hf⟩ := ih (by simpa [Val.containsSym] using hv)
    exact ⟨hk, by simpa [Val.containsSym] using hf⟩
  | loanShr_split_keep _ ih =>
    obtain ⟨hk, hf⟩ := ih (by simpa [Val.containsSym] using hv)
    exact ⟨by simpa [Val.containsSym] using hk, by simpa [Val.containsSym] using hf⟩
  | loanShr_split_fresh _ ih =>
    obtain ⟨hk, hf⟩ := ih (by simpa [Val.containsSym] using hv)
    exact ⟨by simpa [Val.containsSym] using hk, by simpa [Val.containsSym] using hf⟩

private theorem State.symCounts_of_update_loanShr {Ω_a Ω₁ : State} {h_loan : Hole}
    {ℓ₀ ℓ' : Loan} {v w : Val}
    (hlook : Ω_a.lookup h_loan = some (.loanShr ℓ₀ v))
    (hupd : Ω_a.update h_loan (.loanShr ℓ' w) = some Ω₁) (σ : SymId) :
    (∀ x : Var, Ω₁.varUnsharedSymCount x σ = Ω_a.varUnsharedSymCount x σ) ∧
    (v.containsSym σ = Bool.false → w.containsSym σ = Bool.false →
      (∀ id : Ident, Ω₁.idTotalSymCount id σ = Ω_a.idTotalSymCount id σ) ∧
      ((∀ A ∈ Ω_a.abs, A.containsSym σ = Bool.false) → ∀ A' ∈ Ω₁.abs, A'.containsSym σ = Bool.false)) := by
  rcases hrl : h_loan.root with id₀ | ⟨_, _⟩
  · obtain ⟨habs_eq, hne_id, htot_id, hunsh_v⟩ := State.update_id_symCounts hrl hlook hupd σ
    refine ⟨fun x => ?_, fun hv_no hw_no => ⟨fun id => ?_, fun h => by rwa [habs_eq]⟩⟩
    · by_cases hx : id₀ = .var x
      · obtain ⟨hf, ht⟩ := hunsh_v x hx
        cases hns : h_loan.insideSharedValue
        · have hf' := hf hns; simp only [Val.unsharedSymCount] at hf'; omega
        · exact ht hns
      · simp [State.varUnsharedSymCount, hne_id (.var x) (Ne.symm hx)]
    · by_cases hid : id = id₀
      · subst hid
        have hvz := (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mp hv_no
        have hwz := (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ w).mp hw_no
        simp only [Val.countSym, hvz, hwz] at htot_id
        omega
      · simp [State.idTotalSymCount, hne_id id hid]
  · obtain ⟨henv, habs_upd⟩ := State.update_abs_env_and_sym hrl hupd
    refine ⟨fun x => by simp [State.varUnsharedSymCount, henv (.var x)],
            fun _ hw_no => ⟨fun id => by simp [State.idTotalSymCount, henv id],
              fun h => habs_upd σ h (by simpa [Val.containsSym] using hw_no)⟩⟩

private theorem State.lookup_loanShr_containsSym_false_of_unsharedSymUnique
    {Ω : State} (hu : UnsharedSymUnique Ω)
    {x : Var} {σ : SymId} (hpos : 1 ≤ Ω.varUnsharedSymCount x σ)
    {h_loan : Hole} {ℓ₀ : Loan} {v : Val}
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ₀ v)) :
    v.containsSym σ = Bool.false := by
  obtain ⟨htot_x, hother, habs⟩ := hu x σ hpos
  rw [Val.containsSym_eq_false_iff_totalSymCount_eq_zero]
  rcases hroot : h_loan.root with id₀ | ⟨absId₀, idx₀⟩
  · by_cases hx : id₀ = .var x
    · subst hx
      have hle := State.lookup_var_unshared_add_total_le hroot hloan σ
      simp only [Val.countSym, Val.unsharedSymCount] at hle
      omega
    · have hle := State.lookup_id_totalSymCount_le hroot hloan σ
      have hz := hother id₀ hx
      simp only [Val.countSym] at hle
      omega
  · have hno := State.lookup_abs_containsSym_false hroot habs hloan
    simpa [Val.countSym] using
      (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ (.loanShr ℓ₀ v)).mp hno

private theorem UnsharedSymUnique.of_moveLike {Ω_a Ω_mid : State} {h₀ : Hole} {v₀ w_hole w_anon : Val}
    {u : Unnamed}
    (hu : UnsharedSymUnique Ω_a)
    (hlook : Ω_a.lookup h₀ = some v₀)
    (hupd : Ω_a.update h₀ w_hole = some Ω_mid)
    (hw_hole : ∀ σ, w_hole.countSym σ = 0)
    (hw_anon : ∀ σ, w_anon.countSym σ = v₀.countSym σ) :
    UnsharedSymUnique (Ω_mid.set (.unnamed u) w_anon) := by
  intro x σ hpos
  have hx_eq : (Ω_mid.set (.unnamed u) w_anon) (.var x) = Ω_mid (.var x) := by
    simp [State.set_apply]
  have hpos_mid : 1 ≤ Ω_mid.varUnsharedSymCount x σ := by
    simpa [State.varUnsharedSymCount, hx_eq] using hpos
  have hw_unsh : w_hole.unsharedSymCount σ = 0 := by
    have hle := Val.unsharedSymCount_le_totalSymCount σ w_hole
    have hz := hw_hole σ
    omega
  rcases hroot : h₀.root with id₀ | ⟨absId₀, idx₀⟩
  · obtain ⟨habs_eq, hne_id, htot_id, hunsh_var⟩ := State.update_id_symCounts hroot hlook hupd σ
    have hpos_a : 1 ≤ Ω_a.varUnsharedSymCount x σ := by
      by_cases hx : id₀ = .var x
      · obtain ⟨hf, ht⟩ := hunsh_var x hx
        cases hns : h₀.insideSharedValue
        · have hf' := hf hns; omega
        · have ht' := ht hns; omega
      · simpa [State.varUnsharedSymCount, hne_id (.var x) (Ne.symm hx)] using hpos_mid
    obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
    have hle_mid : Ω_mid.varUnsharedSymCount x σ ≤ Ω_mid.idTotalSymCount (.var x) σ := by
      simp only [State.varUnsharedSymCount, State.idTotalSymCount]
      cases Ω_mid (.var x) with
      | none => exact Nat.zero_le 0
      | some vx => exact Val.unsharedSymCount_le_totalSymCount σ vx
    have hv₀_zero : v₀.countSym σ = 0 ∧ Ω_mid.idTotalSymCount (.var x) σ = 1 := by
      by_cases hx : id₀ = .var x
      · subst hx
        have hwz := hw_hole σ
        omega
      · have hz_id₀ := hother_a id₀ hx
        have hle_v₀ := State.lookup_id_totalSymCount_le hroot hlook σ
        have htot_mid : Ω_mid.idTotalSymCount (.var x) σ = 1 := by
          simpa [State.idTotalSymCount, hne_id (.var x) (Ne.symm hx)] using htot_a
        exact ⟨by omega, htot_mid⟩
    refine ⟨?_, fun id hne => ?_, by simpa [State.set_abs, habs_eq] using habs_a⟩
    · simpa [State.idTotalSymCount, hx_eq] using hv₀_zero.2
    · by_cases hu_eq : id = .unnamed u
      · subst hu_eq
        simp [State.idTotalSymCount, hw_anon σ, hv₀_zero.1]
      · have hset_ne : (Ω_mid.set (.unnamed u) w_anon) id = Ω_mid id := State.set_ne _ _ hu_eq
        rw [State.idTotalSymCount, hset_ne, ← State.idTotalSymCount]
        by_cases hid₀ : id = id₀
        · rw [hid₀] at hne ⊢
          have hz_id₀ := hother_a id₀ hne
          have hwz := hw_hole σ
          omega
        · simpa [State.idTotalSymCount, hne_id id hid₀] using hother_a id hne
  · obtain ⟨henv, habs_upd⟩ := State.update_abs_env_and_sym hroot hupd
    have hpos_a : 1 ≤ Ω_a.varUnsharedSymCount x σ := by
      simpa [State.varUnsharedSymCount, henv (.var x)] using hpos_mid
    obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
    have hv₀_no := State.lookup_abs_containsSym_false hroot habs_a hlook
    have hv₀_zero : v₀.countSym σ = 0 :=
      (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v₀).mp hv₀_no
    have hw_no : w_hole.containsSym σ = Bool.false :=
      (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ w_hole).mpr (hw_hole σ)
    refine ⟨?_, fun id hne => ?_, by simpa [State.set_abs] using habs_upd σ habs_a hw_no⟩
    · simpa [State.idTotalSymCount, hx_eq, henv (.var x)] using htot_a
    · by_cases hu_eq : id = .unnamed u
      · subst hu_eq
        simp [State.idTotalSymCount, hw_anon σ, hv₀_zero]
      · simpa [State.idTotalSymCount, State.set_ne _ _ hu_eq, henv id] using hother_a id hne

private theorem UnsharedSymUnique.set_unnamed {Ω : State} {u : Unnamed} {w : Val}
    (hu : UnsharedSymUnique Ω)
    (hw : ∀ σ, w.countSym σ = 0) :
    UnsharedSymUnique (Ω.set (.unnamed u) w) := by
  intro x σ hpos
  have hx_eq : (Ω.set (.unnamed u) w) (.var x) = Ω (.var x) := by simp [State.set_apply]
  have hpos_a : 1 ≤ Ω.varUnsharedSymCount x σ := by
    simpa [State.varUnsharedSymCount, hx_eq] using hpos
  obtain ⟨htot, hother, habs⟩ := hu x σ hpos_a
  refine ⟨by simpa [State.idTotalSymCount, hx_eq] using htot, fun id hne => ?_, by simpa [State.set_abs] using habs⟩
  by_cases hu_eq : id = .unnamed u
  · subst hu_eq; simp [State.idTotalSymCount, hw σ]
  · simpa [State.idTotalSymCount, State.set_ne _ _ hu_eq] using hother id hne

private theorem UnsharedSymUnique.of_stateRel {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (hu : UnsharedSymUnique Ω_l) :
    UnsharedSymUnique Ω_r := by
  induction hrel with
  | refl => exact hu
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hu)
  | @toSymbolic Ω_a Ω_b h₀ v₀ σ₀ τ₀ hlook _ hfresh hupd _ _ _ =>
    obtain ⟨hid_zero, habs_zero⟩ := (State.freshSym_iff_counts_zero Ω_a σ₀).mp hfresh
    rcases hroot : h₀.root with id₀ | ⟨absId₀, idx₀⟩
    · intro x σ hpos
      obtain ⟨habs_eq, hne_id, htot_id, hunsh_var⟩ := State.update_id_symCounts hroot hlook hupd σ
      by_cases hσ : σ = σ₀
      · subst hσ
        have hv₀_z : v₀.countSym σ = 0 := by
          have hle := State.lookup_id_totalSymCount_le hroot hlook σ
          have hz := hid_zero id₀; omega
        have hv₀_uz : v₀.unsharedSymCount σ = 0 := by
          have hle := Val.unsharedSymCount_le_totalSymCount σ v₀; omega
        have hx_eq : id₀ = .var x := by
          by_cases hx : id₀ = .var x
          · exact hx
          · have hz := hid_zero (.var x)
            have hle := Val.unsharedSymCount_le_totalSymCount σ
            have heq := hne_id (.var x) (Ne.symm hx)
            simp only [State.varUnsharedSymCount, heq] at hpos
            simp only [State.idTotalSymCount] at hz
            cases hgx : Ω_a (.var x) with
            | none => simp [hgx] at hpos
            | some vx => simp only [hgx] at hpos hz; have := hle vx; omega
        subst hx_eq
        have hz_x := hid_zero (.var x)
        have htot_sym : (Val.sym σ τ₀).countSym σ = 1 := by simp [Val.countSym]
        refine ⟨by omega, fun id hne => ?_, by rwa [habs_eq]⟩
        simpa [State.idTotalSymCount, hne_id id hne] using hid_zero id
      · have hsym_z : (Val.sym σ₀ τ₀).countSym σ = 0 := by
          simp [Val.countSym, beq_false_of_ne hσ]
        have hsym_uz : (Val.sym σ₀ τ₀).unsharedSymCount σ = 0 := by
          simp [Val.unsharedSymCount, beq_false_of_ne hσ]
        have hpos_a : 1 ≤ Ω_a.varUnsharedSymCount x σ := by
          by_cases hx : id₀ = .var x
          · obtain ⟨hf, ht⟩ := hunsh_var x hx
            cases hns : h₀.insideSharedValue
            · have hf' := hf hns; omega
            · have ht' := ht hns; omega
          · simpa [State.varUnsharedSymCount, hne_id (.var x) (Ne.symm hx)] using hpos
        obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
        have hle_b : Ω_b.varUnsharedSymCount x σ ≤ Ω_b.idTotalSymCount (.var x) σ := by
          simp only [State.varUnsharedSymCount, State.idTotalSymCount]
          cases Ω_b (.var x) with
          | none => exact Nat.zero_le 0
          | some vx => exact Val.unsharedSymCount_le_totalSymCount σ vx
        refine ⟨?_, fun id hne => ?_, by rwa [habs_eq]⟩
        · by_cases hx : id₀ = .var x
          · subst hx; omega
          · simpa [State.idTotalSymCount, hne_id (.var x) (Ne.symm hx)] using htot_a
        · by_cases hid₀ : id = id₀
          · rw [hid₀] at hne ⊢; have hz := hother_a id₀ hne; omega
          · simpa [State.idTotalSymCount, hne_id id hid₀] using hother_a id hne
    · obtain ⟨henv, habs_upd⟩ := State.update_abs_env_and_sym hroot hupd
      intro x σ hpos
      have hpos_a : 1 ≤ Ω_a.varUnsharedSymCount x σ := by
        simpa [State.varUnsharedSymCount, henv (.var x)] using hpos
      obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
      have hne_σ : σ ≠ σ₀ := by
        intro hEq; subst hEq
        have hz := hid_zero (.var x)
        have hle : Ω_a.varUnsharedSymCount x σ ≤ Ω_a.idTotalSymCount (.var x) σ := by
          simp only [State.varUnsharedSymCount, State.idTotalSymCount]
          cases Ω_a (.var x) with
          | none => exact Nat.zero_le 0
          | some vx => exact Val.unsharedSymCount_le_totalSymCount σ vx
        omega
      have hw_no : (Val.sym σ₀ τ₀).containsSym σ = Bool.false := by
        simp [Val.containsSym, beq_false_of_ne hne_σ]
      refine ⟨?_, fun id hne => ?_, habs_upd σ habs_a hw_no⟩
      · simpa [State.idTotalSymCount, henv (.var x)] using htot_a
      · simpa [State.idTotalSymCount, henv id] using hother_a id hne
  | moveValue hlook _ _ _ hupd _ _ =>
    exact UnsharedSymUnique.of_moveLike hu hlook hupd (fun _ => rfl) (fun _ => rfl)
  | @toAbs Ω_a u v As hlook htoAbs _ _ =>
    intro x σ hpos
    have hx_eq : ((Ω_a.erase (.unnamed u)).pushAbsList As) (.var x) = Ω_a (.var x) := by
      simp [State.pushAbsList_apply, State.erase_apply]
    have hpos_a : 1 ≤ Ω_a.varUnsharedSymCount x σ := by
      simpa [State.varUnsharedSymCount, hx_eq] using hpos
    obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
    have hv_zero : v.countSym σ = 0 := by
      have hz := hother_a (.unnamed u) (by nofun)
      simpa [State.idTotalSymCount, hlook] using hz
    have hv_no : v.containsSym σ = Bool.false :=
      (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mpr hv_zero
    refine ⟨?_, fun id hne => ?_, ?_⟩
    · simpa [State.idTotalSymCount, hx_eq] using htot_a
    · by_cases hid_u : id = .unnamed u
      · subst hid_u; simp [State.idTotalSymCount, State.pushAbsList_apply, State.erase_apply]
      · simp [State.idTotalSymCount, State.pushAbsList_apply, State.erase_apply, hid_u]
        simpa [State.idTotalSymCount] using hother_a id hne
    · intro A hA
      simp only [State.pushAbsList, State.erase, List.mem_append] at hA
      rcases hA with hA_old | hA_new
      · exact habs_a A hA_old
      · exact htoAbs.containsSym_false_of_val hv_no A hA_new
  | @mergeAbs Ω_a A₀ A₁ A hA₀ hA₁ _ hmerge _ _ _ _ _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B hB
    simp only [State.pushAbs, State.removeAbs, List.mem_append, List.mem_singleton, List.mem_filter] at hB
    rcases hB with ⟨⟨hB_in, _⟩, _⟩ | rfl
    · exact habs B hB_in
    · exact hmerge.containsSym_false
        (habs A₀ (List.mem_of_find?_eq_some hA₀))
        (habs A₁ (List.mem_of_find?_eq_some hA₁))
  | clearAbs _ _ _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B hB
    simp only [State.removeAbs, List.mem_filter] at hB
    exact habs B hB.1
  | freshMutLoan hlook _ hupd _ _ _ _ =>
    exact UnsharedSymUnique.of_moveLike hu hlook hupd (fun _ => rfl) (fun _ => rfl)
  | freshSharedLoan hlook _ hupd _ _ _ =>
    exact UnsharedSymUnique.of_single_update_same_counts hu hlook hupd
      (fun _ => rfl) (fun _ => Nat.zero_le _) (fun _ h => by simpa [Val.containsSym] using h)
  | reborrowMutBorrow hlook _ hupd _ _ _ =>
    have hu_mid := UnsharedSymUnique.of_single_update_same_counts hu hlook hupd
      (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ h => by simpa [Val.containsSym] using h)
    exact hu_mid.set_unnamed (fun _ => rfl)
  | freshSharedBorrow _ _ =>
    exact hu.set_unnamed (fun _ => rfl)
  | @reborrowSharedLoan Ω_a Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh _ _ _ hlook hpart _ _ hupd _ hrew _ _ _ _ _ _ _ hrewSplits =>
    intro x σ hpos
    obtain ⟨hrew_u, hrew_t, hrew_a⟩ := hrew.symCounts_eq σ
    obtain ⟨hrewS_u, hrewS_t, hrewS_a⟩ := hrewSplits.symCounts_eq σ
    obtain ⟨hupd_u, hupd_ta⟩ := State.symCounts_of_update_loanShr hlook hupd σ
    have hpos_a : 1 ≤ Ω_a.varUnsharedSymCount x σ := by
      change 1 ≤ Ω₃.varUnsharedSymCount x σ at hpos
      rw [hrewS_u x, hrew_u x, hupd_u x] at hpos
      exact hpos
    obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
    have hnf : ¬ Ω_a.FreshSym σ := fun hf => by
      have hz := (State.freshSym_iff_counts_zero Ω_a σ).mp hf |>.1 (.var x)
      omega
    have hv_no := State.lookup_loanShr_containsSym_false_of_unsharedSymUnique hu hpos_a hlook
    obtain ⟨hkeep_no, hfresh_no⟩ := hpart.containsSym_false_of_not_freshSym hv_no hnf
    obtain ⟨hupd_t, hupd_a⟩ := hupd_ta hv_no hfresh_no
    refine ⟨?_, fun id hne => ?_, ?_⟩
    · change Ω₃.idTotalSymCount (.var x) σ = 1
      rw [hrewS_t (.var x), hrew_t (.var x), hupd_t (.var x), htot_a]
    · change Ω₃.idTotalSymCount id σ = 0
      rw [hrewS_t id, hrew_t id, hupd_t id, hother_a id hne]
    · intro B hB
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact hrewS_a (hrew_a (hupd_a habs_a)) B hB
      · simp [RegionAbs.containsSym, Val.containsSym, hkeep_no]
  | @absEndSharedLoan Ω_a Ω_b h_abs ℓ v hinAbs hlook _ hupd _ _ =>
    rcases hroot : h_abs.root with id₀ | ⟨absId₀, idx₀⟩
    · have hnotAbs : ∀ h₀ : Hole, h₀.root = .id id₀ → h₀.insideAbs = Bool.false := by
        intro h₀ hr
        induction h₀ with
        | id _ => rfl
        | abs _ _ => cases hr
        | step _ _ ih_h => exact ih_h hr
      rw [hnotAbs h_abs hroot] at hinAbs; contradiction
    · obtain ⟨henv, habs_upd⟩ := State.update_abs_env_and_sym hroot hupd
      refine UnsharedSymUnique.of_env_eq_and_abs_sub hu henv ?_
      intro σ habs_a
      have hno := State.lookup_abs_containsSym_false hroot habs_a hlook
      exact habs_upd σ habs_a (by simpa [Val.containsSym] using hno)
  | @absEndDupSharedBorrow Ω_a A ℓ pre suf hA hvals _ _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B' hB'
    simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == A.absId
    · have hA_no := habs A (List.mem_of_find?_eq_some hA)
      simp only [hEq, ↓reduceIte, RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no ⊢
      intro u hu'
      apply hA_no u; rw [hvals]
      rcases List.mem_append.mp hu' with hp_b | hs
      · rcases List.mem_append.mp hp_b with hp | hb
        · exact List.mem_append_left _ (List.mem_append_left _ hp)
        · simp at hb; subst hb; simp
      · exact List.mem_append_right _ hs
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact habs B hB
  | @reborrowSharedBorrow Ω_a Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh _ _ _ hloan hpart _ _ hupd hrew _ _ _ _ _ _ hrewSplits =>
    intro x σ hpos
    obtain ⟨hrew_u, hrew_t, hrew_a⟩ := hrew.symCounts_eq σ
    obtain ⟨hrewS_u, hrewS_t, hrewS_a⟩ := hrewSplits.symCounts_eq σ
    obtain ⟨hupd_u, hupd_ta⟩ := State.symCounts_of_update_loanShr hloan hupd σ
    have hpos_a : 1 ≤ Ω_a.varUnsharedSymCount x σ := by
      change 1 ≤ Ω₃.varUnsharedSymCount x σ at hpos
      rw [hrewS_u x, hrew_u x, hupd_u x] at hpos
      exact hpos
    obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
    have hnf : ¬ Ω_a.FreshSym σ := fun hf => by
      have hz := (State.freshSym_iff_counts_zero Ω_a σ).mp hf |>.1 (.var x)
      omega
    have hv_no := State.lookup_loanShr_containsSym_false_of_unsharedSymUnique hu hpos_a hloan
    obtain ⟨hkeep_no, hfresh_no⟩ := hpart.containsSym_false_of_not_freshSym hv_no hnf
    obtain ⟨hupd_t, hupd_a⟩ := hupd_ta hv_no hkeep_no
    refine ⟨?_, fun id hne => ?_, ?_⟩
    · change Ω₃.idTotalSymCount (.var x) σ = 1
      rw [hrewS_t (.var x), hrew_t (.var x), hupd_t (.var x), htot_a]
    · change Ω₃.idTotalSymCount id σ = 0
      rw [hrewS_t id, hrew_t id, hupd_t id, hother_a id hne]
    · intro B hB
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact hrewS_a (hrew_a (hupd_a habs_a)) B hB
      · simp [RegionAbs.containsSym, Val.containsSym, hfresh_no]
  | @absClearValue Ω_a A v pre suf hA _ hvals _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B' hB'
    simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == A.absId
    · have hA_no := habs A (List.mem_of_find?_eq_some hA)
      simp only [hEq, ↓reduceIte, RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no ⊢
      intro u hu'; apply hA_no u; rw [hvals]
      rcases List.mem_append.mp hu' with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact habs B hB
  | @absDeconstructPair Ω_a A v₀ v₁ pre suf hA hvals _ _ _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B' hB'
    simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == A.absId
    · have hA_no := habs A (List.mem_of_find?_eq_some hA)
      have hp_no : (Val.pair v₀ v₁).containsSym σ = Bool.false := by
        simp only [RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no
        exact hA_no (.pair v₀ v₁) (by rw [hvals]; simp)
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hp_no
      simp only [hEq, ↓reduceIte, RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no ⊢
      intro u hu'
      rcases List.mem_append.mp hu' with hp_v | hs
      · rcases List.mem_append.mp hp_v with hp | hv
        · exact hA_no u (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp))
        · simp at hv; rcases hv with rfl | rfl; exact hp_no.1; exact hp_no.2
      · exact hA_no u (by rw [hvals]; exact List.mem_append_right _ hs)
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact habs B hB
  | @absDeconstructSum Ω_a A w v τ pre suf hA hw hvals _ _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B' hB'
    simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == A.absId
    · have hA_no := habs A (List.mem_of_find?_eq_some hA)
      have hw_no : w.containsSym σ = Bool.false := by
        simp only [RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no
        exact hA_no w (by rw [hvals]; simp)
      have hv_no : v.containsSym σ = Bool.false := by
        rcases hw with rfl | rfl <;> simpa [Val.containsSym] using hw_no
      simp only [hEq, ↓reduceIte, RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no ⊢
      intro u hu'
      rcases List.mem_append.mp hu' with hp_v | hs
      · rcases List.mem_append.mp hp_v with hp | hv
        · exact hA_no u (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp))
        · simp at hv; subst hv; exact hv_no
      · exact hA_no u (by rw [hvals]; exact List.mem_append_right _ hs)
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact habs B hB
  | anonValue _ hclear =>
    exact hu.set_unnamed (Val.totalSymCount_eq_zero_of_isAnonClearable hclear)
  | @absPerm Ω_a A vals' hA hperm _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B' hB'
    simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == A.absId
    · have hA_no := habs A (List.mem_of_find?_eq_some hA)
      simp only [hEq, ↓reduceIte, RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no ⊢
      intro u hu'
      exact hA_no u (hperm.mem_iff.mpr hu')
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact habs B hB
  | @substLoan Ω_a ℓ_new ℓ_old _ _ =>
    intro x σ hpos
    have hunsh_eq : (Ω_a.substLoan ℓ_new ℓ_old).varUnsharedSymCount x σ = Ω_a.varUnsharedSymCount x σ := by
      simp only [State.varUnsharedSymCount, State.substLoan_apply]
      cases Ω_a (.var x) <;> simp [Val.unsharedSymCount_substLoan]
    rw [hunsh_eq] at hpos
    obtain ⟨htot, hother, habs⟩ := hu x σ hpos
    refine ⟨?_, fun id hne => ?_, ?_⟩
    · simp only [State.idTotalSymCount, State.substLoan_apply] at htot ⊢
      cases hgx : Ω_a (.var x) with
      | none => simp [hgx] at htot
      | some vx => simp only [hgx] at htot ⊢; simpa [Val.totalSymCount_substLoan] using htot
    · simp only [State.idTotalSymCount, State.substLoan_apply]
      have hz := hother id hne
      simp only [State.idTotalSymCount] at hz
      cases hgid : Ω_a id with
      | none => rfl
      | some vid => simp only [hgid] at hz ⊢; simpa [Val.totalSymCount_substLoan] using hz
    · intro B' hB'
      simp only [State.substLoan, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      have hB_no := habs B hB
      simp only [RegionAbs.substLoan, RegionAbs.containsSym, List.any_map, List.any_eq_false, Bool.not_eq_true] at hB_no ⊢
      intro u huB
      simp only [Function.comp_apply, Val.containsSym_eq_false_iff_totalSymCount_eq_zero,
        Val.totalSymCount_substLoan]
      exact (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ u).mp (hB_no u huB)

private theorem CopyVal.eq_sym_and_freshSym_of_stripLoans_sym {m : SymMode} {Ω : State}
    {v v' : Val} {σ : SymId} {τ : Ty}
    (hcopy : CopyVal m Ω v v')
    (hsym : v'.stripLoans = .sym σ τ) :
    v' = .sym σ τ ∧ Ω.FreshSym σ := by
  induction hcopy with
  | scalar l => simp [Val.stripLoans] at hsym
  | sharedBorrow ℓ => simp [Val.stripLoans] at hsym
  | sharedLoan _ ih => exact ih hsym
  | sumLeft _ _ => simp [Val.stripLoans] at hsym
  | sumRight _ _ => simp [Val.stripLoans] at hsym
  | pair _ _ _ _ _ => simp [Val.stripLoans] at hsym
  | sym _ hfresh =>
    simp only [Val.stripLoans, Val.sym.injEq] at hsym
    rcases hsym with ⟨rfl, rfl⟩
    exact ⟨rfl, hfresh⟩

private theorem EvalOp.eq_sym_and_freshSym_of_stripLoans_sym {m : SymMode} {Ω Ω' : State}
    {op : Operand} {v : Val} {σ : SymId} {τ : Ty}
    (hu : UnsharedSymUnique Ω)
    (heval : EvalOp m Ω op v Ω')
    (hsym : v.stripLoans = .sym σ τ) :
    v = .sym σ τ ∧ Ω'.FreshSym σ := by
  cases heval with
  | const l => simp [Val.stripLoans] at hsym
  | sumLeft _ => simp [Val.stripLoans] at hsym
  | sumRight _ => simp [Val.stripLoans] at hsym
  | pair _ _ _ => simp [Val.stripLoans] at hsym
  | copy _ hcopy =>
    exact hcopy.eq_sym_and_freshSym_of_stripLoans_sym hsym
  | @move _ _ p h _ hres hlook hvalid hupd _ =>
    have hv_eq : v = .sym σ τ := by
      cases v <;> simp_all [Val.canTakeMutBor, Val.canMove, Val.stripLoans]
    subst hv_eq
    obtain ⟨hroot, _, hnotShr, _, _⟩ := hres.root_and_flags_of_ne_imm (by decide)
    have hpos : 1 ≤ Ω.varUnsharedSymCount p.rootVar σ := by
      have hle := State.lookup_var_unshared_le_of_not_insideShared hroot hnotShr hlook σ
      simpa [Val.unsharedSymCount] using hle
    obtain ⟨htot_x, hother, habs⟩ := hu p.rootVar σ hpos
    obtain ⟨habs_eq, hne_id, htot_upd, _⟩ := State.update_id_symCounts hroot hlook hupd σ
    refine ⟨rfl, (State.freshSym_iff_counts_zero Ω' σ).mpr ⟨fun id => ?_, by rwa [habs_eq]⟩⟩
    by_cases hx : id = .var p.rootVar
    · subst hx
      simp only [Val.countSym, beq_self_eq_true, ↓reduceIte] at htot_upd
      omega
    · simpa [State.idTotalSymCount, hne_id id hx] using hother id hx

private theorem ifSymbolic_preserves (hrval : RvalEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {op : Operand} {v : Val} {σ : SymId}
    (hΩ_l : Ω_l.isConcrete)
    (hΩ_wf : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (heval : EvalOp .llbcSharp Ω_r op v Ω'_r)
    (hsym : v.stripLoans = .sym σ .bool) :
    ∃ Ω₁_l Ω'_l,
      ReorgStar .llbcPlus Ω_l Ω₁_l ∧
      ((EvalOp .llbcPlus Ω₁_l op .true Ω'_l ∧ StateRel Ω'_l (Ω'_r.substSym σ .true)) ∨
       (EvalOp .llbcPlus Ω₁_l op .false Ω'_l ∧ StateRel Ω'_l (Ω'_r.substSym σ .false))) := by
  have hu_r : UnsharedSymUnique Ω_r :=
    UnsharedSymUnique.of_stateRel hrel (UnsharedSymUnique.of_isConcrete hΩ_l)
  obtain ⟨rfl, hfresh'_r⟩ := heval.eq_sym_and_freshSym_of_stripLoans_sym hu_r hsym
  obtain ⟨v_l, Ω'_l, heval_l, hval_rel⟩ :=
    EvalOp.preserves_rel hrval hΩ_wf hrel (EvalOp.llbcPlus_iff_llbcSharp.mpr heval)
  have hv_conc : v_l.isConcrete = Bool.true :=
    (EvalOp.to_llbc_of_isConcrete hΩ_l heval_l).1
  obtain ⟨b, rfl, hrel'⟩ := ValStateRel.bool_inv_of_sym_bool_of_isConcrete hval_rel hv_conc
  refine ⟨Ω_l, Ω'_l, .refl Ω_l, ?_⟩
  cases b
  · right
    rw [State.substSym_of_freshSym hfresh'_r .false]
    exact ⟨heval_l, hrel'⟩
  · left
    rw [State.substSym_of_freshSym hfresh'_r .true]
    exact ⟨heval_l, hrel'⟩

/-! ### 5B. Proof of `matchSymbolic_preserves` -/

private theorem State.AllUniqueAbs.of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hu : Ω.AllUniqueAbs) (hupd : Ω.update h w = some Ω') :
    Ω'.AllUniqueAbs := by
  unfold State.AllUniqueAbs at hu ⊢
  rwa [State.abs_map_absId_update hupd]

private theorem RewriteBorrowShr.preserves_allUniqueAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hu : Ω₁.AllUniqueAbs) :
    Ω₂.AllUniqueAbs := by
  induction hrew with
  | refl => exact hu
  | step _ _ hupd _ ih => exact ih.of_update hupd

private theorem RewriteBorrowShrRes.preserves_allUniqueAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hu : Ω₁.AllUniqueAbs) :
    Ω₂.AllUniqueAbs := by
  induction hrew with
  | refl => exact hu
  | stepShr _ _ hupd _ ih => exact ih.of_update hupd
  | stepRes _ _ hupd _ ih => exact ih.of_update hupd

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

private theorem State.AllUniqueAbs.of_stateRel {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (hu : Ω_l.AllUniqueAbs) :
    Ω_r.AllUniqueAbs :=
  hrel.preserves_allUniqueAbs hu


private theorem RegionAbs.containsSym_eq_false_iff_totalSymCount_eq_zero (σ : SymId) (A : RegionAbs) :
    A.containsSym σ = Bool.false ↔ A.countSym σ = 0 := by
  simp only [RegionAbs.containsSym, RegionAbs.countSym, List.any_eq_false, Bool.not_eq_true,
    list_sum_eq_zero_iff, List.mem_map]
  constructor
  · rintro h _ ⟨v, hv, rfl⟩
    exact (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mp (h v hv)
  · intro h v hv
    exact (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mpr (h (v.countSym σ) ⟨v, hv, rfl⟩)

private theorem State.forall_abs_containsSym_false_iff_absTotalSymCount_eq_zero (Ω : State) (σ : SymId) :
    (∀ A ∈ Ω.abs, A.containsSym σ = Bool.false) ↔ Ω.absCountSym σ = 0 := by
  simp only [State.absCountSym, list_sum_eq_zero_iff, List.mem_map]
  constructor
  · rintro h _ ⟨A, hA, rfl⟩
    exact (RegionAbs.containsSym_eq_false_iff_totalSymCount_eq_zero σ A).mp (h A hA)
  · intro h A hA
    exact (RegionAbs.containsSym_eq_false_iff_totalSymCount_eq_zero σ A).mpr (h (A.countSym σ) ⟨A, hA, rfl⟩)

private theorem State.freshSym_iff_total_counts_zero (Ω : State) (σ : SymId) :
    Ω.FreshSym σ ↔
      (∀ id : Ident, Ω.idTotalSymCount id σ = 0) ∧
      Ω.absCountSym σ = 0 := by
  rw [State.freshSym_iff_counts_zero, State.forall_abs_containsSym_false_iff_absTotalSymCount_eq_zero]

private theorem list_set_map_sum_add {α : Type _} (f : α → Nat) (xs : List α) {idx : Nat} {u : α}
    (hget : xs[idx]? = some u) (w : α) :
    ((xs.set idx w).map f).sum + f u = (xs.map f).sum + f w := by
  induction xs generalizing idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at hget
      have h := ih hget
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

private theorem State.absTotalSymCount_updateAbsVals_add {Ω : State} {absId : AbsId} {A : RegionAbs}
    (huniq : Ω.UniqueAbsAt absId)
    (hfind : Ω.findAbs? absId = some A)
    (vals' : List Val) (σ : SymId) :
    (Ω.updateAbsVals absId vals').absCountSym σ + A.countSym σ =
      Ω.absCountSym σ + (vals'.map (Val.countSym σ)).sum := by
  rcases Ω with ⟨env, xs⟩
  simp only [State.UniqueAbsAt, State.findAbs?, State.updateAbsVals, State.absCountSym] at huniq hfind ⊢
  induction xs with
  | nil => simp at hfind
  | cons B Bs ih =>
    rw [List.find?_cons] at hfind
    rw [List.countP_cons] at huniq
    simp only [List.map_cons, List.sum_cons]
    cases hEq : B.absId == absId
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hfind huniq ⊢
      have h := ih huniq hfind
      omega
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hfind huniq ⊢
      subst hfind
      have hzero : Bs.countP (fun C => C.absId == absId) = 0 := by omega
      rw [List.countP_eq_zero] at hzero
      have hBs_eq : Bs.map (fun C => if C.absId == absId then { C with vals := vals' } else C) = Bs := by
        calc
          Bs.map (fun C => if C.absId == absId then { C with vals := vals' } else C)
            = Bs.map id := by
              apply List.map_congr_left
              intro C hC
              have hne : (C.absId == absId) = Bool.false :=
                Bool.not_eq_true _ |>.mp (hzero C hC)
              simp [hne]
          _ = Bs := List.map_id Bs
      rw [hBs_eq]
      simp only [RegionAbs.countSym]
      omega

private theorem State.lookup_abs_totalSymCount_le {Ω : State} {h : Hole} {absId₀ : AbsId} {idx₀ : Nat} {u : Val}
    (hroot : h.root = .abs absId₀ idx₀) (hlook : Ω.lookup h = some u) (σ : SymId) :
    u.countSym σ ≤ Ω.absCountSym σ := by
  have hmem_le : ∀ { α : Type _ } (f : α → Nat) {x : α} {xs : List α}, x ∈ xs → f x ≤ (xs.map f).sum := by
    intro α f x xs hmem
    induction xs with
    | nil => nomatch hmem
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · omega
      · have := ih htl; omega
  induction h generalizing u with
  | id _ => cases hroot
  | abs absId idx =>
    simp only [State.lookup] at hlook
    split at hlook <;> try contradiction
    rename_i A hA
    have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
    have hu_mem : u ∈ A.vals := List.mem_of_getElem? hlook
    exact Nat.le_trans (hmem_le (Val.countSym σ) hu_mem)
      (hmem_le (RegionAbs.countSym σ) hA_mem)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; cases hlook; have h := ih hroot hp; simp only [Val.countSym] at h; omega
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; cases hlook; have h := ih hroot hp; simp only [Val.countSym] at h; omega
    · split at hlook <;> try contradiction
      rename_i v₀ _ hl; cases hlook; simpa [Val.countSym] using ih hroot hl
    · split at hlook <;> try contradiction
      rename_i v₀ _ hr; cases hlook; simpa [Val.countSym] using ih hroot hr
    · split at hlook <;> try contradiction
      rename_i _ v₀ hb; cases hlook; simpa [Val.countSym] using ih hroot hb
    · split at hlook <;> try contradiction
      rename_i _ v₀ hl; cases hlook; simpa [Val.countSym] using ih hroot hl

private theorem State.update_abs_symCounts {Ω Ω' : State} {h : Hole} {absId₀ : AbsId} {idx₀ : Nat} {u w : Val}
    (hroot : h.root = .abs absId₀ idx₀)
    (huniq : h.UniqueAbsIn Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') (σ : SymId) :
    (∀ id : Ident, Ω' id = Ω id) ∧
    Ω'.absCountSym σ + u.countSym σ = Ω.absCountSym σ + w.countSym σ := by
  induction h generalizing u w Ω' with
  | id _ => cases hroot
  | abs absId idx =>
    injection hroot with ha hi; subst ha hi
    simp only [Hole.UniqueAbsIn, Hole.absId?] at huniq
    simp only [State.lookup, State.update] at hlook hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook hupd
      have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook).1
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd
      subst hupd
      refine ⟨fun _ => rfl, ?_⟩
      have hset := list_set_map_sum_add (Val.countSym σ) A.vals hlook w
      have habs := State.absTotalSymCount_updateAbsVals_add huniq hfind (A.vals.set idx w) σ
      simp only [RegionAbs.countSym] at habs
      omega
  | step h₀ δ ih =>
    have huniq₀ : h₀.UniqueAbsIn Ω := huniq
    cases δ <;> simp only [State.lookup] at hlook <;> simp only [State.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; cases hlook; rw [hp] at hupd
      obtain ⟨henv, habs⟩ := ih hroot huniq₀ hp hupd
      exact ⟨henv, by simp only [Val.countSym] at habs; omega⟩
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; cases hlook; rw [hp] at hupd
      obtain ⟨henv, habs⟩ := ih hroot huniq₀ hp hupd
      exact ⟨henv, by simp only [Val.countSym] at habs; omega⟩
    · split at hlook <;> try contradiction
      rename_i v₀ _ hl; cases hlook; rw [hl] at hupd
      obtain ⟨henv, habs⟩ := ih hroot huniq₀ hl hupd
      exact ⟨henv, by simpa [Val.countSym] using habs⟩
    · split at hlook <;> try contradiction
      rename_i v₀ _ hr; cases hlook; rw [hr] at hupd
      obtain ⟨henv, habs⟩ := ih hroot huniq₀ hr hupd
      exact ⟨henv, by simpa [Val.countSym] using habs⟩
    · split at hlook <;> try contradiction
      rename_i _ v₀ hb; cases hlook; rw [hb] at hupd
      obtain ⟨henv, habs⟩ := ih hroot huniq₀ hb hupd
      exact ⟨henv, by simpa [Val.countSym] using habs⟩
    · split at hlook <;> try contradiction
      rename_i _ v₀ hl; cases hlook; rw [hl] at hupd
      obtain ⟨henv, habs⟩ := ih hroot huniq₀ hl hupd
      exact ⟨henv, by simpa [Val.countSym] using habs⟩

private def GlobalSymUnique (Ω : State) : Prop :=
  ∀ σ : SymId,
    (∀ id : Ident, Ω.idTotalSymCount id σ ≤ 1) ∧
    (∀ id₁ id₂ : Ident, id₁ ≠ id₂ → Ω.idTotalSymCount id₁ σ = 0 ∨ Ω.idTotalSymCount id₂ σ = 0) ∧
    Ω.absCountSym σ ≤ 1 ∧
    (∀ id : Ident, Ω.idTotalSymCount id σ = 0 ∨ Ω.absCountSym σ = 0)

private theorem GlobalSymUnique.of_isConcrete {Ω : State} (hΩ : Ω.isConcrete) :
    GlobalSymUnique Ω := by
  intro σ
  have hid : ∀ id : Ident, Ω.idTotalSymCount id σ = 0 := by
    intro id
    simp only [State.idTotalSymCount]
    cases hget : Ω id with
    | none => rfl
    | some v =>
      exact (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mp
        (Val.containsSym_eq_false_of_isConcrete (hΩ.2 id v hget) σ)
  have habs : Ω.absCountSym σ = 0 := by simp [State.absCountSym, hΩ.1]
  exact ⟨fun id => by rw [hid id]; omega,
    fun id₁ _ _ => Or.inl (hid id₁),
    by rw [habs]; omega,
    fun id => Or.inl (hid id)⟩

private theorem GlobalSymUnique.of_counts_le {Ω₁ Ω₂ : State}
    (hg : GlobalSymUnique Ω₁)
    (hid : ∀ σ id, Ω₂.idTotalSymCount id σ ≤ Ω₁.idTotalSymCount id σ)
    (habs : ∀ σ, Ω₂.absCountSym σ ≤ Ω₁.absCountSym σ) :
    GlobalSymUnique Ω₂ := by
  intro σ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hg σ
  refine ⟨fun id => Nat.le_trans (hid σ id) (h₁ id),
    fun id₁ id₂ hne => ?_,
    Nat.le_trans (habs σ) h₃,
    fun id => ?_⟩
  · rcases h₂ id₁ id₂ hne with hz | hz
    · left; have := hid σ id₁; omega
    · right; have := hid σ id₂; omega
  · rcases h₄ id with hz | hz
    · left; have := hid σ id; omega
    · right; have := habs σ; omega

private theorem GlobalSymUnique.of_single_update_le {Ω₁ Ω₂ : State} {h : Hole} {u w : Val}
    (hg : GlobalSymUnique Ω₁)
    (huniq : h.UniqueAbsIn Ω₁)
    (hlook : Ω₁.lookup h = some u)
    (hupd : Ω₁.update h w = some Ω₂)
    (hle : ∀ σ, w.countSym σ ≤ u.countSym σ) :
    GlobalSymUnique Ω₂ := by
  apply GlobalSymUnique.of_counts_le hg
  · intro σ id
    rcases hroot : h.root with id₀ | ⟨absId₀, idx₀⟩
    · obtain ⟨_, hne_id, htot, _⟩ := State.update_id_symCounts hroot hlook hupd σ
      by_cases hEq : id = id₀
      · subst hEq; have := hle σ; omega
      · simp [State.idTotalSymCount, hne_id id hEq]
    · obtain ⟨henv, _⟩ := State.update_abs_symCounts hroot huniq hlook hupd σ
      simp [State.idTotalSymCount, henv id]
  · intro σ
    rcases hroot : h.root with id₀ | ⟨absId₀, idx₀⟩
    · obtain ⟨habs_eq, _, _, _⟩ := State.update_id_symCounts hroot hlook hupd σ
      simp [State.absCountSym, habs_eq]
    · obtain ⟨_, habs_tot⟩ := State.update_abs_symCounts hroot huniq hlook hupd σ
      have := hle σ; omega

private theorem GlobalSymUnique.of_single_update_freshSym {Ω₁ Ω₂ : State} {h : Hole} {u w : Val} {σ₀ : SymId}
    (hg : GlobalSymUnique Ω₁)
    (huniq : h.UniqueAbsIn Ω₁)
    (hlook : Ω₁.lookup h = some u)
    (hupd : Ω₁.update h w = some Ω₂)
    (hfresh : Ω₁.FreshSym σ₀)
    (hw₀ : w.countSym σ₀ ≤ 1)
    (hw_ne : ∀ σ, σ ≠ σ₀ → w.countSym σ ≤ u.countSym σ) :
    GlobalSymUnique Ω₂ := by
  intro σ
  by_cases hσ : σ = σ₀
  · subst hσ
    obtain ⟨hid_z, habs_z⟩ := (State.freshSym_iff_total_counts_zero Ω₁ σ).mp hfresh
    rcases hroot : h.root with id₀ | ⟨absId₀, idx₀⟩
    · obtain ⟨habs_eq, hne_id, htot, _⟩ := State.update_id_symCounts hroot hlook hupd σ
      have hu_z : u.countSym σ = 0 := by
        have hle := State.lookup_id_totalSymCount_le hroot hlook σ
        have hz := hid_z id₀; omega
      have hid₀_le : Ω₂.idTotalSymCount id₀ σ ≤ 1 := by
        have hz := hid_z id₀; omega
      have hother_z : ∀ id, id ≠ id₀ → Ω₂.idTotalSymCount id σ = 0 := by
        intro id hne; simpa [State.idTotalSymCount, hne_id id hne] using hid_z id
      have habs₂_z : Ω₂.absCountSym σ = 0 := by
        simpa [State.absCountSym, habs_eq] using habs_z
      refine ⟨fun id => ?_, fun id₁ id₂ hne => ?_, by omega, fun _ => Or.inr habs₂_z⟩
      · by_cases hEq : id = id₀
        · subst hEq; exact hid₀_le
        · rw [hother_z id hEq]; omega
      · by_cases h₁ : id₁ = id₀
        · subst h₁; exact Or.inr (hother_z id₂ (Ne.symm hne))
        · exact Or.inl (hother_z id₁ h₁)
    · obtain ⟨henv, habs_tot⟩ := State.update_abs_symCounts hroot huniq hlook hupd σ
      have hu_z : u.countSym σ = 0 := by
        have hle := State.lookup_abs_totalSymCount_le hroot hlook σ
        omega
      have hid₂_z : ∀ id, Ω₂.idTotalSymCount id σ = 0 := by
        intro id; simpa [State.idTotalSymCount, henv id] using hid_z id
      refine ⟨fun id => by rw [hid₂_z id]; omega,
        fun id₁ _ _ => Or.inl (hid₂_z id₁),
        by omega,
        fun id => Or.inl (hid₂_z id)⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hg σ
    have hle := hw_ne σ hσ
    have hid_le : ∀ id, Ω₂.idTotalSymCount id σ ≤ Ω₁.idTotalSymCount id σ := by
      intro id
      rcases hroot : h.root with id₀ | ⟨absId₀, idx₀⟩
      · obtain ⟨_, hne_id, htot, _⟩ := State.update_id_symCounts hroot hlook hupd σ
        by_cases hEq : id = id₀
        · subst hEq; omega
        · simp [State.idTotalSymCount, hne_id id hEq]
      · obtain ⟨henv, _⟩ := State.update_abs_symCounts hroot huniq hlook hupd σ
        simp [State.idTotalSymCount, henv id]
    have habs_le : Ω₂.absCountSym σ ≤ Ω₁.absCountSym σ := by
      rcases hroot : h.root with id₀ | ⟨absId₀, idx₀⟩
      · obtain ⟨habs_eq, _, _, _⟩ := State.update_id_symCounts hroot hlook hupd σ
        simp [State.absCountSym, habs_eq]
      · obtain ⟨_, habs_tot⟩ := State.update_abs_symCounts hroot huniq hlook hupd σ
        omega
    refine ⟨fun id => Nat.le_trans (hid_le id) (h₁ id),
      fun id₁ id₂ hne => ?_,
      Nat.le_trans habs_le h₃,
      fun id => ?_⟩
    · rcases h₂ id₁ id₂ hne with hz | hz
      · left; have := hid_le id₁; omega
      · right; have := hid_le id₂; omega
    · rcases h₄ id with hz | hz
      · left; have := hid_le id; omega
      · right; omega

private theorem GlobalSymUnique.of_moveLike {Ω_a Ω_mid : State} {h₀ : Hole} {v₀ w_hole w_anon : Val}
    {u : Unnamed}
    (hg : GlobalSymUnique Ω_a)
    (hnotAbs : h₀.insideAbs = Bool.false)
    (hlook : Ω_a.lookup h₀ = some v₀)
    (hupd : Ω_a.update h₀ w_hole = some Ω_mid)
    (hfreshAnon : Ω_mid (.unnamed u) = none)
    (hw_hole : ∀ σ, w_hole.countSym σ = 0)
    (hw_anon : ∀ σ, w_anon.countSym σ = v₀.countSym σ) :
    GlobalSymUnique (Ω_mid.set (.unnamed u) w_anon) := by
  obtain ⟨id₀, hroot⟩ := Hole.root_eq_id_of_not_insideAbs hnotAbs
  have hne_u : Ident.unnamed u ≠ id₀ := by
    intro hEq
    obtain ⟨v_r, hv_r⟩ := State.update_root_id_isSome hupd (hEq ▸ hroot)
    rw [hfreshAnon] at hv_r; simp at hv_r
  intro σ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hg σ
  obtain ⟨habs_eq, hne_id, htot_id, _⟩ := State.update_id_symCounts hroot hlook hupd σ
  have hwz := hw_hole σ
  have hwa := hw_anon σ
  have hv₀_le : v₀.countSym σ ≤ Ω_a.idTotalSymCount id₀ σ :=
    State.lookup_id_totalSymCount_le hroot hlook σ
  have hid₀_le₁ : Ω_a.idTotalSymCount id₀ σ ≤ 1 := h₁ id₀
  have hset_u : (Ω_mid.set (.unnamed u) w_anon).idTotalSymCount (.unnamed u) σ = v₀.countSym σ := by
    simp [State.idTotalSymCount, hwa]
  have hset_id₀ : (Ω_mid.set (.unnamed u) w_anon).idTotalSymCount id₀ σ + v₀.countSym σ =
      Ω_a.idTotalSymCount id₀ σ := by
    have heq := State.set_ne Ω_mid w_anon hne_u.symm
    simp only [State.idTotalSymCount, heq]
    simp only [State.idTotalSymCount] at htot_id ⊢
    omega
  have hset_other : ∀ id, id ≠ .unnamed u → id ≠ id₀ →
      (Ω_mid.set (.unnamed u) w_anon).idTotalSymCount id σ = Ω_a.idTotalSymCount id σ := by
    intro id hnu hnid₀
    simp [State.idTotalSymCount, State.set_ne _ _ hnu, hne_id id hnid₀]
  have habs_set : (Ω_mid.set (.unnamed u) w_anon).absCountSym σ = Ω_a.absCountSym σ := by
    simp [State.absCountSym, habs_eq]
  refine ⟨fun id => ?_, fun id₁ id₂ hne => ?_, by rw [habs_set]; exact h₃, fun id => ?_⟩
  · by_cases hu₁ : id = .unnamed u
    · subst id; omega
    · by_cases hid₁ : id = id₀
      · subst id; omega
      · rw [hset_other id hu₁ hid₁]; exact h₁ id
  · by_cases hu₁ : id₁ = .unnamed u
    · subst id₁
      by_cases hid₂ : id₂ = id₀
      · subst id₂; omega
      · rcases h₂ id₀ id₂ (Ne.symm hid₂) with hz | hz
        · left; omega
        · right; rw [hset_other id₂ hne.symm hid₂]; exact hz
    · by_cases hu₂ : id₂ = .unnamed u
      · subst id₂
        by_cases hid₁ : id₁ = id₀
        · subst id₁; omega
        · rcases h₂ id₁ id₀ hid₁ with hz | hz
          · left; rw [hset_other id₁ hu₁ hid₁]; exact hz
          · right; omega
      · by_cases hid₁ : id₁ = id₀
        · subst id₁
          rcases h₂ id₀ id₂ hne with hz | hz
          · left; omega
          · right; rw [hset_other id₂ hu₂ hne.symm]; exact hz
        · by_cases hid₂ : id₂ = id₀
          · subst id₂
            rcases h₂ id₁ id₀ hne with hz | hz
            · left; rw [hset_other id₁ hu₁ hne]; exact hz
            · right; omega
          · rcases h₂ id₁ id₂ hne with hz | hz
            · left; rw [hset_other id₁ hu₁ hid₁]; exact hz
            · right; rw [hset_other id₂ hu₂ hid₂]; exact hz
  · rw [habs_set]
    by_cases hu₁ : id = .unnamed u
    · subst id
      rcases h₄ id₀ with hz | hz
      · left; omega
      · right; exact hz
    · by_cases hid₁ : id = id₀
      · subst id
        rcases h₄ id₀ with hz | hz
        · left; omega
        · right; exact hz
      · rw [hset_other id hu₁ hid₁]; exact h₄ id

private theorem flatMap_vals_totalSymCount_sum (σ : SymId) (As : List RegionAbs) :
    ((As.flatMap RegionAbs.vals).map (Val.countSym σ)).sum =
      (As.map (RegionAbs.countSym σ)).sum := by
  induction As with
  | nil => rfl
  | cons A tl ih =>
    simp [List.map_append, List.sum_append, RegionAbs.countSym, ih]

private theorem ToAbs.totalSymCount_le {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) (σ : SymId) :
    (As.map (RegionAbs.countSym σ)).sum ≤ v.countSym σ := by
  induction hto with
  | empty _ => simp
  | plain _ _ _ => simp [RegionAbs.countSym]
  | sumLeft _ ih | sumRight _ ih => simpa [Val.countSym] using ih
  | pair _ _ _ ihl ihr =>
    simp only [List.map_append, List.sum_append, Val.countSym]
    omega
  | sharedBorrow _ _ _ | mutLoan _ _ _ _ =>
    simp [RegionAbs.countSym, Val.countSym]
  | sharedLoan _ _ _ _ _ =>
    simp [RegionAbs.countSym, Val.countSym]
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      RegionAbs.countSym, List.map_cons, Val.countSym, Nat.zero_add,
      flatMap_vals_totalSymCount_sum]
    exact ih

private theorem MergeAbs.totalSymCount_eq {A₀ A₁ A : RegionAbs}
    (hmerge : MergeAbs A₀ A₁ A) (σ : SymId) :
    A.countSym σ = A₀.countSym σ + A₁.countSym σ := by
  induction hmerge with
  | union _ _ _ =>
    simp [RegionAbs.countSym, List.map_append, List.sum_append]
  | mutCancel hvals₀ hvals₁ _ ih =>
    rw [ih]
    simp [RegionAbs.countSym, hvals₀, hvals₁, List.map_append, List.sum_append, Val.countSym]
  | sharedCancel _ hvals₁ _ ih =>
    rw [ih]
    simp [RegionAbs.countSym, hvals₁, List.map_append, List.sum_append, Val.countSym]

private theorem list_removeAbs_sum_add_le (xs : List RegionAbs) {B : RegionAbs}
    (hB : B ∈ xs) (σ : SymId) :
    ((xs.filter (fun C => C.absId != B.absId)).map (RegionAbs.countSym σ)).sum + B.countSym σ ≤
      (xs.map (RegionAbs.countSym σ)).sum := by
  induction xs with
  | nil => nomatch hB
  | cons hd tl ih =>
    have hflt_le : ∀ ys : List RegionAbs,
        ((ys.filter (fun C => C.absId != B.absId)).map (RegionAbs.countSym σ)).sum ≤
          (ys.map (RegionAbs.countSym σ)).sum := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys' ihy =>
        cases h : (y.absId != B.absId) <;> simp [h] <;> omega
    rcases List.mem_cons.mp hB with rfl | htl
    · simp only [bne_self_eq_false, List.filter_cons_of_neg, Bool.false_eq_true, not_false_eq_true,
        List.map_cons, List.sum_cons]
      have := hflt_le tl; omega
    · have hih := ih htl
      cases hkeep : hd.absId != B.absId <;> simp [hkeep] <;> omega

private theorem SharedReborrowVal.totalSymCount_cases {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (σ : SymId) :
    (Ω.FreshSym σ → v.countSym σ = 0 →
      v_k.countSym σ = 0 ∧ v_f.countSym σ ≤ 1) ∧
    (¬ Ω.FreshSym σ →
      v_k.countSym σ + v_f.countSym σ = v.countSym σ) := by
  induction h with
  | lit _ | borrowShr _ =>
    simp [Val.countSym]
  | @sym v₀ σ' τ _ hfs _ _ =>
    refine ⟨fun _ hvz => ⟨hvz, ?_⟩, fun hnf => ?_⟩
    · simp only [Val.countSym]; split <;> omega
    · have hne : σ ≠ σ' := fun hEq => hnf (hEq ▸ hfs)
      simp [Val.countSym, beq_false_of_ne hne]
  | left _ _ ih | right _ _ ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    exact ⟨fun hf hvz => by simpa [Val.countSym] using ih₁ hf (by simpa [Val.countSym] using hvz),
      fun hnf => by simpa [Val.countSym] using ih₂ hnf⟩
  | @pair a a_k a_f b b_k b_f _ _ _ _ hdisj iha ihb =>
    obtain ⟨iha₁, iha₂⟩ := iha
    obtain ⟨ihb₁, ihb₂⟩ := ihb
    refine ⟨fun hf hvz => ?_, fun hnf => ?_⟩
    · simp only [Val.countSym] at hvz
      obtain ⟨hak, haf⟩ := iha₁ hf (by omega)
      obtain ⟨hbk, hbf⟩ := ihb₁ hf (by omega)
      refine ⟨by simp [Val.countSym, hak, hbk], ?_⟩
      simp only [Val.countSym]
      rcases hdisj σ with ha_no | hb_no
      · have haz := (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ a_f).mp ha_no
        omega
      · have hbz := (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ b_f).mp hb_no
        omega
    · have ha_eq := iha₂ hnf
      have hb_eq := ihb₂ hnf
      simp only [Val.countSym]
      omega
  | loanShr_keep _ ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    exact ⟨fun hf hvz => by simpa [Val.countSym] using ih₁ hf (by simpa [Val.countSym] using hvz),
      fun hnf => by simpa [Val.countSym] using ih₂ hnf⟩
  | loanShr_fresh _ ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    exact ⟨fun hf hvz => by simpa [Val.countSym] using ih₁ hf (by simpa [Val.countSym] using hvz),
      fun hnf => by simpa [Val.countSym] using ih₂ hnf⟩
  | loanShr_split_keep _ ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    exact ⟨fun hf hvz => by simpa [Val.countSym] using ih₁ hf (by simpa [Val.countSym] using hvz),
      fun hnf => by simpa [Val.countSym] using ih₂ hnf⟩
  | loanShr_split_fresh _ ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    exact ⟨fun hf hvz => by simpa [Val.countSym] using ih₁ hf (by simpa [Val.countSym] using hvz),
      fun hnf => by simpa [Val.countSym] using ih₂ hnf⟩

private theorem RewriteBorrowShr.totalSymCounts_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hu₁ : Ω₁.AllUniqueAbs) (σ : SymId) :
    (∀ id : Ident, Ω₂.idTotalSymCount id σ = Ω₁.idTotalSymCount id σ) ∧
    Ω₂.absCountSym σ = Ω₁.absCountSym σ := by
  induction hrew with
  | refl => exact ⟨fun _ => rfl, rfl⟩
  | @step Ω_m Ω_n hr_h hprev hr_look hr_upd _ ih =>
    obtain ⟨ih_id, ih_abs⟩ := ih
    have hu_m := hprev.preserves_allUniqueAbs hu₁
    rcases hrr : hr_h.root with id₀ | ⟨absId₀, idx₀⟩
    · obtain ⟨habs_eq, hne_id, htot_id, _⟩ := State.update_id_symCounts hrr hr_look hr_upd σ
      refine ⟨fun id => ?_, ?_⟩
      · rw [← ih_id id]
        by_cases hid : id = id₀
        · subst hid; simp only [Val.countSym] at htot_id; omega
        · simp [State.idTotalSymCount, hne_id id hid]
      · rw [← ih_abs]; simp [State.absCountSym, habs_eq]
    · obtain ⟨henv, habs_tot⟩ := State.update_abs_symCounts hrr (hu_m.uniqueAbsIn hr_h) hr_look hr_upd σ
      refine ⟨fun id => ?_, ?_⟩
      · rw [← ih_id id]; simp [State.idTotalSymCount, henv id]
      · simp only [Val.countSym] at habs_tot; omega

private theorem RewriteBorrowShrRes.totalSymCounts_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hu₁ : Ω₁.AllUniqueAbs) (σ : SymId) :
    (∀ id : Ident, Ω₂.idTotalSymCount id σ = Ω₁.idTotalSymCount id σ) ∧
    Ω₂.absCountSym σ = Ω₁.absCountSym σ := by
  induction hrew with
  | refl => exact ⟨fun _ => rfl, rfl⟩
  | @stepShr Ω_m Ω_n hr_h hprev hr_look hr_upd _ ih | @stepRes Ω_m Ω_n hr_h hprev hr_look hr_upd _ ih =>
    obtain ⟨ih_id, ih_abs⟩ := ih
    have hu_m := hprev.preserves_allUniqueAbs hu₁
    rcases hrr : hr_h.root with id₀ | ⟨absId₀, idx₀⟩
    · obtain ⟨habs_eq, hne_id, htot_id, _⟩ := State.update_id_symCounts hrr hr_look hr_upd σ
      refine ⟨fun id => ?_, ?_⟩
      · rw [← ih_id id]
        by_cases hid : id = id₀
        · subst hid; simp only [Val.countSym] at htot_id; omega
        · simp [State.idTotalSymCount, hne_id id hid]
      · rw [← ih_abs]; simp [State.absCountSym, habs_eq]
    · obtain ⟨henv, habs_tot⟩ := State.update_abs_symCounts hrr (hu_m.uniqueAbsIn hr_h) hr_look hr_upd σ
      refine ⟨fun id => ?_, ?_⟩
      · rw [← ih_id id]; simp [State.idTotalSymCount, henv id]
      · simp only [Val.countSym] at habs_tot; omega

private theorem RewriteBorrowShrList.totalSymCounts_eq {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hu₁ : Ω₁.AllUniqueAbs) (σ : SymId) :
    (∀ id : Ident, Ω₂.idTotalSymCount id σ = Ω₁.idTotalSymCount id σ) ∧
    Ω₂.absCountSym σ = Ω₁.absCountSym σ := by
  induction hrew with
  | nil => exact ⟨fun _ => rfl, rfl⟩
  | cons hhead _ ih =>
    obtain ⟨h₁_id, h₁_abs⟩ := hhead.totalSymCounts_eq hu₁ σ
    obtain ⟨ih_id, ih_abs⟩ := ih (hhead.preserves_allUniqueAbs hu₁)
    exact ⟨fun id => (ih_id id).trans (h₁_id id), ih_abs.trans h₁_abs⟩

private theorem GlobalSymUnique.of_sharedReborrow_step {Ω_a Ω₁ Ω₂ : State}
    {h_loan : Hole} {ℓ₀ ℓ_h ℓ_b ℓ_a : Loan} {v w_hole w_abs : Val}
    {absId : AbsId} {regions : List RegionVar}
    (hg : GlobalSymUnique Ω_a)
    (hu_a : Ω_a.AllUniqueAbs)
    (hlook : Ω_a.lookup h_loan = some (.loanShr ℓ₀ v))
    (hupd : Ω_a.update h_loan (.loanShr ℓ_h w_hole) = some Ω₁)
    (hrew_eq : ∀ σ, (∀ id, Ω₂.idTotalSymCount id σ = Ω₁.idTotalSymCount id σ) ∧
      Ω₂.absCountSym σ = Ω₁.absCountSym σ)
    (hcases : ∀ σ,
      (Ω_a.FreshSym σ → v.countSym σ = 0 →
        w_hole.countSym σ + w_abs.countSym σ ≤ 1) ∧
      (¬ Ω_a.FreshSym σ →
        w_hole.countSym σ + w_abs.countSym σ = v.countSym σ)) :
    GlobalSymUnique (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ_b, .loanShr ℓ_a w_abs] }) := by
  let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ_b, .loanShr ℓ_a w_abs] }
  intro σ
  obtain ⟨hrew_id, hrew_abs⟩ := hrew_eq σ
  obtain ⟨hfr_case, hnfr_case⟩ := hcases σ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hg σ
  have hpush_id : ∀ id, (Ω₂.pushAbs A_new).idTotalSymCount id σ = Ω₁.idTotalSymCount id σ :=
    fun id => hrew_id id
  have hpush_abs : (Ω₂.pushAbs A_new).absCountSym σ = Ω₁.absCountSym σ + w_abs.countSym σ := by
    have hpush_abs₀ : (Ω₂.pushAbs A_new).absCountSym σ = Ω₂.absCountSym σ + w_abs.countSym σ := by
      simp [State.absCountSym, State.pushAbs, List.map_append, List.sum_append,
        A_new, RegionAbs.countSym, Val.countSym]
    rw [hpush_abs₀, hrew_abs]
  rcases hroot : h_loan.root with id₀ | ⟨absId₀, idx₀⟩
  · obtain ⟨habs_eq, hne_id, htot_id, _⟩ := State.update_id_symCounts hroot hlook hupd σ
    simp only [Val.countSym] at htot_id
    have habs₁ : Ω₁.absCountSym σ = Ω_a.absCountSym σ := by
      simp [State.absCountSym, habs_eq]
    have hv_le : v.countSym σ ≤ Ω_a.idTotalSymCount id₀ σ := by
      simpa [Val.countSym] using State.lookup_id_totalSymCount_le hroot hlook σ
    by_cases hfs : Ω_a.FreshSym σ
    · obtain ⟨hid_z, habs_z⟩ := (State.freshSym_iff_total_counts_zero Ω_a σ).mp hfs
      have hv_z : v.countSym σ = 0 := by have := hid_z id₀; omega
      have hsum_le := hfr_case hfs hv_z
      have hid₀_z := hid_z id₀
      have hother_z : ∀ id, id ≠ id₀ → (Ω₂.pushAbs A_new).idTotalSymCount id σ = 0 := by
        intro id hne; rw [hpush_id id]; simpa [State.idTotalSymCount, hne_id id hne] using hid_z id
      refine ⟨fun id => ?_, fun id₁ id₂ hne => ?_, by rw [hpush_abs, habs₁, habs_z]; omega, fun id => ?_⟩
      · by_cases hEq : id = id₀
        · subst id; rw [hpush_id id₀]; omega
        · rw [hother_z id hEq]; omega
      · by_cases he₁ : id₁ = id₀
        · subst id₁; exact Or.inr (hother_z id₂ (Ne.symm hne))
        · exact Or.inl (hother_z id₁ he₁)
      · by_cases he : id = id₀
        · subst id; rw [hpush_id id₀, hpush_abs, habs₁, habs_z]; omega
        · exact Or.inl (hother_z id he)
    · have hsum_eq := hnfr_case hfs
      have hid₀_le₁ := h₁ id₀
      refine ⟨fun id => ?_, fun id₁ id₂ hne => ?_, ?_, fun id => ?_⟩
      · rw [hpush_id id]
        by_cases hEq : id = id₀
        · subst id; omega
        · simpa [State.idTotalSymCount, hne_id id hEq] using h₁ id
      · rw [hpush_id id₁, hpush_id id₂]
        by_cases he₁ : id₁ = id₀
        · subst id₁
          have hne' : (Ω₁.idTotalSymCount id₂ σ) = Ω_a.idTotalSymCount id₂ σ := by
            simp [State.idTotalSymCount, hne_id id₂ (Ne.symm hne)]
          rw [hne']
          rcases h₂ id₀ id₂ hne with hz | hz
          · left; omega
          · right; exact hz
        · by_cases he₂ : id₂ = id₀
          · subst id₂
            have hne' : (Ω₁.idTotalSymCount id₁ σ) = Ω_a.idTotalSymCount id₁ σ := by
              simp [State.idTotalSymCount, hne_id id₁ he₁]
            rw [hne']
            rcases h₂ id₁ id₀ he₁ with hz | hz
            · left; exact hz
            · right; omega
          · simpa [State.idTotalSymCount, hne_id id₁ he₁, hne_id id₂ he₂] using h₂ id₁ id₂ hne
      · rw [hpush_abs, habs₁]
        rcases h₄ id₀ with hz | hz <;> omega
      · rw [hpush_id id, hpush_abs, habs₁]
        by_cases he : id = id₀
        · subst id
          rcases h₄ id₀ with hz | hz <;> omega
        · have heq_id : Ω₁.idTotalSymCount id σ = Ω_a.idTotalSymCount id σ := by
            simp [State.idTotalSymCount, hne_id id he]
          rw [heq_id]
          rcases h₂ id id₀ he with hz | hz
          · exact Or.inl hz
          · rcases h₄ id with hz' | hz'
            · exact Or.inl hz'
            · right; omega
  · obtain ⟨henv, habs_tot⟩ := State.update_abs_symCounts hroot (hu_a.uniqueAbsIn h_loan) hlook hupd σ
    simp only [Val.countSym] at habs_tot
    have hid₁_eq : ∀ id, (Ω₂.pushAbs A_new).idTotalSymCount id σ = Ω_a.idTotalSymCount id σ := by
      intro id; rw [hpush_id id]; simp [State.idTotalSymCount, henv id]
    have hv_le : v.countSym σ ≤ Ω_a.absCountSym σ := by
      simpa [Val.countSym] using State.lookup_abs_totalSymCount_le hroot hlook σ
    by_cases hfs : Ω_a.FreshSym σ
    · obtain ⟨hid_z, habs_z⟩ := (State.freshSym_iff_total_counts_zero Ω_a σ).mp hfs
      have hv_z : v.countSym σ = 0 := by omega
      have hsum_le := hfr_case hfs hv_z
      refine ⟨fun id => by rw [hid₁_eq id, hid_z id]; omega,
        fun id₁ _ _ => Or.inl (by rw [hid₁_eq id₁, hid_z id₁]),
        by rw [hpush_abs]; omega,
        fun id => Or.inl (by rw [hid₁_eq id, hid_z id])⟩
    · have hsum_eq := hnfr_case hfs
      refine ⟨fun id => by rw [hid₁_eq id]; exact h₁ id,
        fun id₁ id₂ hne => by rw [hid₁_eq id₁, hid₁_eq id₂]; exact h₂ id₁ id₂ hne,
        by rw [hpush_abs]; omega,
        fun id => ?_⟩
      rw [hid₁_eq id, hpush_abs]
      rcases h₄ id with hz | hz
      · exact Or.inl hz
      · right; omega

private theorem GlobalSymUnique.of_stateRel {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (hu : Ω_l.AllUniqueAbs) (hg : GlobalSymUnique Ω_l) :
    GlobalSymUnique Ω_r := by
  induction hrel with
  | refl => exact hg
  | @trans Ω_a Ω_m _ h₁ _ ih₁ ih₂ =>
    exact ih₂ (hu.of_stateRel h₁) (ih₁ hu hg)
  | @toSymbolic Ω_a Ω_b h₀ v₀ σ₀ τ₀ hlook _ hfresh hupd _ _ huniq =>
    refine GlobalSymUnique.of_single_update_freshSym hg huniq hlook hupd hfresh
      (by simp [Val.countSym]) (fun σ hne => ?_)
    simp [Val.countSym, beq_false_of_ne hne]
  | moveValue hlook _ _ hnotInAbs hupd hfresh _ =>
    exact GlobalSymUnique.of_moveLike hg hnotInAbs hlook hupd hfresh (fun _ => rfl) (fun _ => rfl)
  | @toAbs Ω_a u v As hlook htoAbs _ _ =>
    intro σ
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hg σ
    have hv_eq : Ω_a.idTotalSymCount (.unnamed u) σ = v.countSym σ := by
      simp [State.idTotalSymCount, hlook]
    have hAs_le := htoAbs.totalSymCount_le σ
    have hid_er : ∀ id, ((Ω_a.erase (.unnamed u)).pushAbsList As).idTotalSymCount id σ =
        if id = .unnamed u then 0 else Ω_a.idTotalSymCount id σ := by
      intro id
      by_cases hEq : id = .unnamed u
      · subst hEq; simp [State.idTotalSymCount, State.pushAbsList_apply, State.erase_apply]
      · simp [State.idTotalSymCount, State.pushAbsList_apply, State.erase_apply, hEq]
    have habs_push : ((Ω_a.erase (.unnamed u)).pushAbsList As).absCountSym σ =
        Ω_a.absCountSym σ + (As.map (RegionAbs.countSym σ)).sum := by
      simp [State.absCountSym, State.pushAbsList, List.map_append, List.sum_append]
    have hu_le₁ := h₁ (.unnamed u)
    refine ⟨fun id => ?_, fun id₁ id₂ hne => ?_, ?_, fun id => ?_⟩
    · rw [hid_er id]; split
      · omega
      · exact h₁ id
    · rw [hid_er id₁, hid_er id₂]
      split
      · exact Or.inl rfl
      · split
        · exact Or.inr rfl
        · exact h₂ id₁ id₂ hne
    · rw [habs_push]
      rcases h₄ (.unnamed u) with hz | hz <;> omega
    · rw [hid_er id, habs_push]
      split
      · exact Or.inl rfl
      · rename_i hne_u
        rcases h₂ id (.unnamed u) hne_u with hz | hz
        · exact Or.inl hz
        · rcases h₄ id with hz' | hz'
          · exact Or.inl hz'
          · right; omega
  | @mergeAbs Ω_a A₀ A₁ A hA₀ hA₁ hne hmerge _ _ _ _ _ =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    have hmem₀ : A₀ ∈ Ω_a.abs := List.mem_of_find?_eq_some hA₀
    have hmem₁ : A₁ ∈ (Ω_a.removeAbs A₀.absId).abs := by
      simp only [State.removeAbs, List.mem_filter]
      exact ⟨List.mem_of_find?_eq_some hA₁, bne_iff_ne.mpr hne.symm⟩
    have hle₀ := list_removeAbs_sum_add_le Ω_a.abs hmem₀ σ
    have hle₁ := list_removeAbs_sum_add_le (Ω_a.removeAbs A₀.absId).abs hmem₁ σ
    have hmer := hmerge.totalSymCount_eq σ
    simp only [State.absCountSym, State.pushAbs, State.removeAbs, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hle₁ ⊢
    omega
  | @clearAbs Ω_a A _ _ _ =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    simp only [State.absCountSym, State.removeAbs]
    induction Ω_a.abs with
    | nil => simp
    | cons hd tl ih => cases h : (hd.absId != A.absId) <;> simp [h] <;> omega
  | freshMutLoan hlook _ hupd hfreshAnon _ _ hnotInAbs =>
    exact GlobalSymUnique.of_moveLike hg hnotInAbs hlook hupd hfreshAnon (fun _ => rfl) (fun _ => rfl)
  | freshSharedLoan hlook _ hupd _ huniq _ =>
    exact GlobalSymUnique.of_single_update_le hg huniq hlook hupd (fun _ => Nat.le_refl _)
  | @reborrowMutBorrow _ _ _ _ _ _ _ u hlook _ hupd _ _ huniq =>
    have hg₁ := GlobalSymUnique.of_single_update_le hg huniq hlook hupd (fun _ => Nat.le_refl _)
    refine GlobalSymUnique.of_counts_le hg₁ (fun σ id => ?_) (fun _ => Nat.le_refl _)
    by_cases hEq : id = .unnamed u
    · subst id; simp [State.idTotalSymCount, Val.countSym]
    · simp [State.idTotalSymCount, State.set_ne _ _ hEq]
  | @freshSharedBorrow _ _ _ _ u _ _ =>
    refine GlobalSymUnique.of_counts_le hg (fun σ id => ?_) (fun _ => Nat.le_refl _)
    by_cases hEq : id = .unnamed u
    · subst id; simp [State.idTotalSymCount, Val.countSym]
    · simp [State.idTotalSymCount, State.set_ne _ _ hEq]
  | @reborrowSharedLoan Ω_a Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh _ _ _ hlook hpart _ _ hupd _ hrew _ _ _ _ _ _ _ hrewSplits =>
    have hu₁ := hu.of_update hupd
    have hu₂ := hrew.preserves_allUniqueAbs hu₁
    refine GlobalSymUnique.of_sharedReborrow_step hg hu hlook hupd
      (fun σ => ⟨fun id => ((hrewSplits.totalSymCounts_eq hu₂ σ).1 id).trans ((hrew.totalSymCounts_eq hu₁ σ).1 id),
        (hrewSplits.totalSymCounts_eq hu₂ σ).2.trans (hrew.totalSymCounts_eq hu₁ σ).2⟩) (fun σ => ?_)
    obtain ⟨hc₁, hc₂⟩ := hpart.totalSymCount_cases σ
    exact ⟨fun hf hvz => by obtain ⟨hk, hfr⟩ := hc₁ hf hvz; omega,
      fun hnf => by have := hc₂ hnf; omega⟩
  | absEndSharedLoan _ hlook _ hupd _ huniq =>
    exact GlobalSymUnique.of_single_update_le hg huniq hlook hupd (fun _ => Nat.le_refl _)
  | @absEndDupSharedBorrow Ω_a A ℓ pre suf hA hvals _ huniq =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    have habs := State.absTotalSymCount_updateAbsVals_add huniq hA (pre ++ [.borrowShr ℓ] ++ suf) σ
    simp only [RegionAbs.countSym, hvals, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Val.countSym] at habs
    omega
  | @reborrowSharedBorrow Ω_a Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh _ _ _ hloan hpart _ _ hupd hrew _ _ _ _ _ _ hrewSplits =>
    have hu₁ := hu.of_update hupd
    have hu₂ := hrew.preserves_allUniqueAbs hu₁
    refine GlobalSymUnique.of_sharedReborrow_step hg hu hloan hupd
      (fun σ => ⟨fun id => ((hrewSplits.totalSymCounts_eq hu₂ σ).1 id).trans ((hrew.totalSymCounts_eq hu₁ σ).1 id),
        (hrewSplits.totalSymCounts_eq hu₂ σ).2.trans (hrew.totalSymCounts_eq hu₁ σ).2⟩) (fun σ => ?_)
    obtain ⟨hc₁, hc₂⟩ := hpart.totalSymCount_cases σ
    exact ⟨fun hf hvz => by obtain ⟨hk, hfr⟩ := hc₁ hf hvz; omega,
      fun hnf => by have := hc₂ hnf; omega⟩
  | @absClearValue Ω_a A v pre suf hA _ hvals huniq =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    have habs := State.absTotalSymCount_updateAbsVals_add huniq hA (pre ++ suf) σ
    simp only [RegionAbs.countSym, hvals, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at habs
    omega
  | @absDeconstructPair Ω_a A v₀ v₁ pre suf hA hvals _ _ huniq =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    have habs := State.absTotalSymCount_updateAbsVals_add huniq hA (pre ++ [v₀, v₁] ++ suf) σ
    simp only [RegionAbs.countSym, hvals, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Val.countSym] at habs
    omega
  | @absDeconstructSum Ω_a A w v τ pre suf hA hw hvals _ huniq =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    have habs := State.absTotalSymCount_updateAbsVals_add huniq hA (pre ++ [v] ++ suf) σ
    have hw_eq : w.countSym σ = v.countSym σ := by
      rcases hw with rfl | rfl <;> rfl
    simp only [RegionAbs.countSym, hvals, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hw_eq] at habs
    omega
  | @anonValue _ u _ _ hclear =>
    refine GlobalSymUnique.of_counts_le hg (fun σ id => ?_) (fun _ => Nat.le_refl _)
    by_cases hEq : id = .unnamed u
    · subst id; simp [State.idTotalSymCount, Val.totalSymCount_eq_zero_of_isAnonClearable hclear]
    · simp [State.idTotalSymCount, State.set_ne _ _ hEq]
  | @absPerm Ω_a A vals' hA hperm huniq =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    have habs := State.absTotalSymCount_updateAbsVals_add huniq hA vals' σ
    have hperm_sum : (vals'.map (Val.countSym σ)).sum = A.countSym σ := by
      have hp := hperm.map (Val.countSym σ)
      have hsum : ∀ {xs ys : List Nat}, xs.Perm ys → xs.sum = ys.sum := by
        intro xs ys h
        induction h with
        | nil => rfl
        | cons _ _ ih => simp [ih]
        | swap _ _ _ => simp; omega
        | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      exact (hsum hp).symm
    omega
  | @substLoan Ω_a ℓ_new ℓ_old _ _ =>
    apply GlobalSymUnique.of_counts_le hg
    · intro σ id
      simp only [State.idTotalSymCount, State.substLoan_apply]
      cases Ω_a id <;> simp [Val.totalSymCount_substLoan]
    · intro σ
      have hfn : (RegionAbs.countSym σ ∘ RegionAbs.substLoan ℓ_new ℓ_old) = RegionAbs.countSym σ := by
        funext B
        simp [RegionAbs.countSym, RegionAbs.substLoan, List.map_map, Function.comp_def,
          Val.totalSymCount_substLoan]
      simp [State.absCountSym, State.substLoan, List.map_map, hfn]

private def Val.isSymFree : Val → Bool
  | .sym _ _ => Bool.false
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ignored _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.isSymFree
  | .pair v₀ v₁ => v₀.isSymFree && v₁.isSymFree

private theorem Val.isSymFree_of_isConcrete {v : Val} (h : v.isConcrete = Bool.true) :
    v.isSymFree = Bool.true := by
  induction v <;> simp_all [Val.isConcrete, Val.isSymFree]

private theorem Val.isSymFree_of_isAnonClearable {v : Val} (h : v.isAnonClearable = Bool.true) :
    v.isSymFree = Bool.true := by
  induction v <;> simp_all [Val.isAnonClearable, Val.isSymFree]

private theorem Val.containsSym_eq_false_of_isSymFree {v : Val} (h : v.isSymFree = Bool.true) (σ : SymId) :
    v.containsSym σ = Bool.false := by
  induction v with
  | sym _ _ => simp [Val.isSymFree] at h
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isSymFree, Bool.and_eq_true] at h
    simp [Val.containsSym, ih₀ h.1, ih₁ h.2]

private theorem Val.totalSymCount_eq_zero_of_isSymFree {v : Val} (h : v.isSymFree = Bool.true) (σ : SymId) :
    v.countSym σ = 0 :=
  (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mp (Val.containsSym_eq_false_of_isSymFree h σ)

private theorem Val.substLoan_eq_self_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true)
    (ℓ_new ℓ_old : Loan) :
    v.substLoan ℓ_new ℓ_old = v := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left _ _ ih => simp [Val.substLoan, ih h]
  | right _ _ ih => simp [Val.substLoan, ih h]
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.substLoan, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at h

private inductive ValCoarsen : Val → Val → Prop where
  | toSym {v : Val} {σ : SymId} {τ : Ty}
      (hplain : v.isPlainVal = Bool.true)
      (hsf : v.isSymFree = Bool.true)
      (hsize : v.sizeof = τ.sizeof)
      (hty : v.ty = τ) :
      ValCoarsen v (.sym σ τ)
  | lit (l : Lit) : ValCoarsen (.lit l) (.lit l)
  | bot (τ : Ty) : ValCoarsen (.bot τ) (.bot τ)
  | ignored (τ : Ty) : ValCoarsen (.ignored τ) (.ignored τ)
  | loanMut (ℓ : Loan) (τ : Ty) : ValCoarsen (.loanMut ℓ τ) (.loanMut ℓ τ)
  | borrowShr (ℓ : Loan) : ValCoarsen (.borrowShr ℓ) (.borrowShr ℓ)
  | borrowRes (ℓ : Loan) : ValCoarsen (.borrowRes ℓ) (.borrowRes ℓ)
  | left {v_m v_a : Val} (τ₁ : Ty) (h : ValCoarsen v_m v_a) :
      ValCoarsen (.left v_m τ₁) (.left v_a τ₁)
  | right {v_m v_a : Val} (τ₀ : Ty) (h : ValCoarsen v_m v_a) :
      ValCoarsen (.right v_m τ₀) (.right v_a τ₀)
  | pair {a_m a_a b_m b_a : Val} (ha : ValCoarsen a_m a_a) (hb : ValCoarsen b_m b_a) :
      ValCoarsen (.pair a_m b_m) (.pair a_a b_a)
  | borrowMut (ℓ : Loan) {v_m v_a : Val} (h : ValCoarsen v_m v_a) :
      ValCoarsen (.borrowMut ℓ v_m) (.borrowMut ℓ v_a)
  | loanShr (ℓ : Loan) {v_m v_a : Val} (h : ValCoarsen v_m v_a) :
      ValCoarsen (.loanShr ℓ v_m) (.loanShr ℓ v_a)

private theorem ValCoarsen.refl_of_isSymFree {v : Val} (hsf : v.isSymFree = Bool.true) :
    ValCoarsen v v := by
  induction v with
  | sym _ _ => simp [Val.isSymFree] at hsf
  | lit l => exact .lit l
  | bot τ => exact .bot τ
  | ignored τ => exact .ignored τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | borrowShr ℓ => exact .borrowShr ℓ
  | borrowRes ℓ => exact .borrowRes ℓ
  | left _ τ₁ ih => exact .left τ₁ (ih hsf)
  | right _ τ₀ ih => exact .right τ₀ (ih hsf)
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isSymFree, Bool.and_eq_true] at hsf
    exact .pair (ih₀ hsf.1) (ih₁ hsf.2)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hsf)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hsf)

private theorem ValCoarsen.isSymFree_left {v_m v_a : Val} (hc : ValCoarsen v_m v_a) :
    v_m.isSymFree = Bool.true := by
  induction hc with
  | toSym _ hsf _ _ => exact hsf
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ | borrowRes _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | pair _ _ iha ihb => simp [Val.isSymFree, iha, ihb]

private theorem ValCoarsen.ty_eq {v_m v_a : Val} (hc : ValCoarsen v_m v_a) :
    v_m.ty = v_a.ty := by
  induction hc with
  | toSym _ _ _ hty => exact hty
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ | borrowRes _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.ty, ih]
  | pair _ _ iha ihb => simp [Val.ty, iha, ihb]

private theorem ValCoarsen.sizeof_eq {v_m v_a : Val} (hc : ValCoarsen v_m v_a) :
    v_m.sizeof = v_a.sizeof := by
  rw [← Val.sizeof_ty v_m, ← Val.sizeof_ty v_a, hc.ty_eq]

private theorem ValCoarsen.isPlainVal_eq {v_m v_a : Val} (hc : ValCoarsen v_m v_a) :
    v_m.isPlainVal = v_a.isPlainVal := by
  induction hc with
  | toSym hplain _ _ _ => exact hplain
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ | borrowRes _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.isPlainVal, ih]
  | pair _ _ iha ihb => simp [Val.isPlainVal, iha, ihb]

private theorem ValCoarsen.isEnvVal_eq {v_m v_a : Val} (hc : ValCoarsen v_m v_a) :
    v_m.isEnvVal = v_a.isEnvVal := by
  induction hc with
  | toSym hplain _ _ _ => exact Val.isEnvVal_of_isPlainVal hplain
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ | borrowRes _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.isEnvVal, ih]
  | pair _ _ iha ihb => simp [Val.isEnvVal, iha, ihb]

private theorem Val.plain_props {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasOuterLoan = Bool.false ∧
    v.hasNoLoansOrBorrows = Bool.true ∧
    v.hasNoBorrows = Bool.true ∧
    v.hasNoBorrowsOrBot = Bool.true ∧
    v.allLoansShr = [] ∧
    (∀ ℓ, v.containsLoan ℓ = Bool.false ∧
          v.containsLoanShr ℓ = Bool.false ∧
          v.containsLoanMut ℓ = Bool.false ∧
          v.containsBorrowMut ℓ = Bool.false ∧
          v.containsBorrowShrRes ℓ = Bool.false ∧
          v.countBorrowMut ℓ = 0) := by
  induction v with
  | lit _ =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | sym _ _ =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | left _ _ ih | right _ _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih h
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅, ha₆⟩ := iha h.1
    obtain ⟨hb₁, hb₂, hb₃, hb₄, hb₅, hb₆⟩ := ihb h.2
    refine ⟨by simp [Val.hasOuterLoan, ha₁, hb₁],
      by simp [Val.hasNoLoansOrBorrows, ha₂, hb₂],
      by simp [Val.hasNoBorrows, ha₃, hb₃],
      by simp [Val.hasNoBorrowsOrBot, ha₄, hb₄],
      by simp [Val.allLoansShr, ha₅, hb₅],
      fun ℓ => ?_⟩
    obtain ⟨ca₁, ca₂, ca₃, ca₄, ca₅, ca₆⟩ := ha₆ ℓ
    obtain ⟨cb₁, cb₂, cb₃, cb₄, cb₅, cb₆⟩ := hb₆ ℓ
    exact ⟨by simp [Val.containsLoan, ca₁, cb₁],
      by simp [Val.containsLoanShr, ca₂, cb₂],
      by simp [Val.containsLoanMut, ca₃, cb₃],
      by simp [Val.containsBorrowMut, ca₄, cb₄],
      by simp [Val.containsBorrowShrRes, ca₅, cb₅],
      by simp [Val.countBorrowMut, ca₆, cb₆]⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at h

private theorem ValCoarsen.invariants {v_m v_a : Val} (hc : ValCoarsen v_m v_a) :
    v_m.hasOuterLoan = v_a.hasOuterLoan ∧
    v_m.hasNoLoansOrBorrows = v_a.hasNoLoansOrBorrows ∧
    v_m.hasNoBorrows = v_a.hasNoBorrows ∧
    v_m.hasNoBorrowsOrBot = v_a.hasNoBorrowsOrBot ∧
    v_m.allLoansShr = v_a.allLoansShr ∧
    (∀ ℓ, v_m.containsLoan ℓ = v_a.containsLoan ℓ ∧
          v_m.containsLoanShr ℓ = v_a.containsLoanShr ℓ ∧
          v_m.containsLoanMut ℓ = v_a.containsLoanMut ℓ ∧
          v_m.containsBorrowMut ℓ = v_a.containsBorrowMut ℓ ∧
          v_m.containsBorrowShrRes ℓ = v_a.containsBorrowShrRes ℓ ∧
          v_m.countBorrowMut ℓ = v_a.countBorrowMut ℓ) := by
  induction hc with
  | toSym hplain _ _ _ =>
    exact Val.plain_props hplain
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ | borrowRes _ =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | left _ _ ih | right _ _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  | pair _ _ iha ihb =>
    obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅, ha₆⟩ := iha
    obtain ⟨hb₁, hb₂, hb₃, hb₄, hb₅, hb₆⟩ := ihb
    refine ⟨by simp [Val.hasOuterLoan, ha₁, hb₁],
      by simp [Val.hasNoLoansOrBorrows, ha₂, hb₂],
      by simp [Val.hasNoBorrows, ha₃, hb₃],
      by simp [Val.hasNoBorrowsOrBot, ha₄, hb₄],
      by simp [Val.allLoansShr, ha₅, hb₅],
      fun ℓ => ?_⟩
    obtain ⟨ca₁, ca₂, ca₃, ca₄, ca₅, ca₆⟩ := ha₆ ℓ
    obtain ⟨cb₁, cb₂, cb₃, cb₄, cb₅, cb₆⟩ := hb₆ ℓ
    exact ⟨by simp [Val.containsLoan, ca₁, cb₁],
      by simp [Val.containsLoanShr, ca₂, cb₂],
      by simp [Val.containsLoanMut, ca₃, cb₃],
      by simp [Val.containsBorrowMut, ca₄, cb₄],
      by simp [Val.containsBorrowShrRes, ca₅, cb₅],
      by simp [Val.countBorrowMut, ca₆, cb₆]⟩
  | borrowMut ℓ _ ih =>
    obtain ⟨_, _, _, _, h₅, h₆⟩ := ih
    refine ⟨rfl, rfl, rfl, rfl, h₅, fun ℓ' => ?_⟩
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := h₆ ℓ'
    exact ⟨by simp [Val.containsLoan, c₁], c₂, c₃,
      by simp [Val.containsBorrowMut, c₄], c₅,
      by simp [Val.countBorrowMut, c₆]⟩
  | loanShr ℓ _ ih =>
    obtain ⟨_, _, h₃, h₄, h₅, h₆⟩ := ih
    refine ⟨rfl, rfl, h₃, h₄, by simp [Val.allLoansShr, h₅], fun ℓ' => ?_⟩
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := h₆ ℓ'
    exact ⟨by simp [Val.containsLoan, c₁],
      by simp [Val.containsLoanShr, c₂], c₃, c₄, c₅, c₆⟩

private theorem ValCoarsen.substLoan {v_m v_a : Val} (hc : ValCoarsen v_m v_a)
    (ℓ_new ℓ_old : Loan) :
    ValCoarsen (v_m.substLoan ℓ_new ℓ_old) (v_a.substLoan ℓ_new ℓ_old) := by
  induction hc with
  | toSym hplain hsf hsize hty =>
    rw [Val.substLoan_eq_self_of_isPlainVal hplain]
    exact .toSym hplain hsf hsize hty
  | lit l => exact .lit l
  | bot τ => exact .bot τ
  | ignored τ => exact .ignored τ
  | loanMut _ τ => exact .loanMut _ τ
  | borrowShr _ => exact .borrowShr _
  | borrowRes _ => exact .borrowRes _
  | left τ₁ _ ih => exact .left τ₁ ih
  | right τ₀ _ ih => exact .right τ₀ ih
  | pair _ _ iha ihb => exact .pair iha ihb
  | borrowMut _ _ ih => exact .borrowMut _ ih
  | loanShr _ _ ih => exact .loanShr _ ih

private structure AbsCoarsen (A_m A_a : RegionAbs) : Prop where
  absId_eq : A_m.absId = A_a.absId
  regions_eq : A_m.regions = A_a.regions
  vals_rel : List.Forall₂ ValCoarsen A_m.vals A_a.vals

private theorem list_forall₂_any_eq {α β : Type _} {R : α → β → Prop}
    {f : α → Bool} {g : β → Bool} {xs : List α} {ys : List β}
    (hrel : List.Forall₂ R xs ys) (hfg : ∀ {x y}, R x y → f x = g y) :
    xs.any f = ys.any g := by
  induction hrel with
  | nil => rfl
  | cons hr _ ih => simp [hfg hr, ih]

private theorem list_forall₂_sum_eq {α β : Type _} {R : α → β → Prop}
    {f : α → Nat} {g : β → Nat} {xs : List α} {ys : List β}
    (hrel : List.Forall₂ R xs ys) (hfg : ∀ {x y}, R x y → f x = g y) :
    (xs.map f).sum = (ys.map g).sum := by
  induction hrel with
  | nil => rfl
  | cons hr _ ih => simp [hfg hr, ih]

private theorem AbsCoarsen.invariants {A_m A_a : RegionAbs} (hc : AbsCoarsen A_m A_a) (ℓ : Loan) :
    A_m.containsLoan ℓ = A_a.containsLoan ℓ ∧
    A_m.containsLoanShr ℓ = A_a.containsLoanShr ℓ ∧
    A_m.containsLoanMut ℓ = A_a.containsLoanMut ℓ ∧
    A_m.containsBorrowMut ℓ = A_a.containsBorrowMut ℓ ∧
    A_m.containsBorrowShrRes ℓ = A_a.containsBorrowShrRes ℓ ∧
    A_m.countBorrowMut ℓ = A_a.countBorrowMut ℓ :=
  ⟨list_forall₂_any_eq hc.vals_rel (fun hr => (hr.invariants.2.2.2.2.2 ℓ).1),
   list_forall₂_any_eq hc.vals_rel (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.1),
   list_forall₂_any_eq hc.vals_rel (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.2.1),
   list_forall₂_any_eq hc.vals_rel (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.2.2.1),
   list_forall₂_any_eq hc.vals_rel (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.2.2.2.1),
   list_forall₂_sum_eq hc.vals_rel (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.2.2.2.2)⟩

private def OptValCoarsen : Option Val → Option Val → Prop
  | none, none => True
  | some v_m, some v_a => ValCoarsen v_m v_a
  | _, _ => False

private structure StateCoarsen (Ω_m Ω_a : State) : Prop where
  env_rel : ∀ id : Ident, OptValCoarsen (Ω_m id) (Ω_a id)
  abs_rel : List.Forall₂ AbsCoarsen Ω_m.abs Ω_a.abs

private theorem StateCoarsen.refl_of_isConcrete {Ω : State} (hΩ : Ω.isConcrete) :
    StateCoarsen Ω Ω := by
  refine ⟨fun id => ?_, ?_⟩
  · cases hget : Ω id with
    | none => trivial
    | some v => exact ValCoarsen.refl_of_isSymFree (Val.isSymFree_of_isConcrete (hΩ.2 id v hget))
  · rw [hΩ.1]; exact .nil

private theorem StateCoarsen.none_iff {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a) (id : Ident) :
    Ω_m id = none ↔ Ω_a id = none := by
  have h := hc.env_rel id
  cases hm : Ω_m id <;> cases ha : Ω_a id <;> simp_all [OptValCoarsen]

private theorem StateCoarsen.get_of_right {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    {id : Ident} {v_a : Val} (hget : Ω_a id = some v_a) :
    ∃ v_m, Ω_m id = some v_m ∧ ValCoarsen v_m v_a := by
  have h := hc.env_rel id
  rw [hget] at h
  cases hget_m : Ω_m id with
  | none => rw [hget_m] at h; cases h
  | some v_m => rw [hget_m] at h; exact ⟨v_m, rfl, h⟩

private theorem StateCoarsen.get_of_left {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    {id : Ident} {v_m : Val} (hget : Ω_m id = some v_m) :
    ∃ v_a, Ω_a id = some v_a ∧ ValCoarsen v_m v_a := by
  have h := hc.env_rel id
  rw [hget] at h
  cases hget_a : Ω_a id with
  | none => rw [hget_a] at h; cases h
  | some v_a => rw [hget_a] at h; exact ⟨v_a, rfl, h⟩

private theorem StateCoarsen.findAbs?_of_right {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    {absId : AbsId} {A_a : RegionAbs} (hfind : Ω_a.findAbs? absId = some A_a) :
    ∃ A_m, Ω_m.findAbs? absId = some A_m ∧ AbsCoarsen A_m A_a := by
  rcases Ω_m with ⟨env_m, abs_m⟩
  rcases Ω_a with ⟨env_a, abs_a⟩
  have habs : List.Forall₂ AbsCoarsen abs_m abs_a := hc.abs_rel
  clear hc
  simp only [State.findAbs?] at hfind ⊢
  induction habs with
  | nil => simp at hfind
  | @cons B_m B_a tl_m tl_a hB _ ih =>
    rw [List.find?_cons] at hfind ⊢
    rw [hB.absId_eq]
    cases hEq : B_a.absId == absId
    · simp only [hEq] at hfind ⊢; exact ih hfind
    · simp only [hEq, Option.some.injEq] at hfind ⊢
      subst hfind; exact ⟨B_m, rfl, hB⟩

private theorem StateCoarsen.map_absId_eq {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a) :
    Ω_m.abs.map RegionAbs.absId = Ω_a.abs.map RegionAbs.absId := by
  rcases Ω_m with ⟨_, abs_m⟩; rcases Ω_a with ⟨_, abs_a⟩
  have habs : List.Forall₂ AbsCoarsen abs_m abs_a := hc.abs_rel
  clear hc
  simp only
  induction habs with
  | nil => rfl
  | cons hB _ ih => simp [hB.absId_eq, ih]

private theorem StateCoarsen.freshAbsId_iff {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a) (absId : AbsId) :
    Ω_m.FreshAbsId absId ↔ Ω_a.FreshAbsId absId := by
  have heq := hc.map_absId_eq
  simp only [State.FreshAbsId, State.containsAbsId]
  constructor <;> intro hf ⟨B, hB, hId⟩ <;> apply hf
  · have hmem : absId ∈ Ω_a.abs.map RegionAbs.absId := hId ▸ List.mem_map_of_mem hB
    rw [← heq] at hmem
    obtain ⟨C, hC, hCId⟩ := List.mem_map.mp hmem
    exact ⟨C, hC, hCId⟩
  · have hmem : absId ∈ Ω_m.abs.map RegionAbs.absId := hId ▸ List.mem_map_of_mem hB
    rw [heq] at hmem
    obtain ⟨C, hC, hCId⟩ := List.mem_map.mp hmem
    exact ⟨C, hC, hCId⟩

private theorem StateCoarsen.uniqueAbsAt_iff {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a) (absId : AbsId) :
    Ω_m.UniqueAbsAt absId ↔ Ω_a.UniqueAbsAt absId := by
  have hcnt : Ω_m.abs.countP (fun B => B.absId == absId) = Ω_a.abs.countP (fun B => B.absId == absId) := by
    rcases Ω_m with ⟨_, abs_m⟩; rcases Ω_a with ⟨_, abs_a⟩
    have habs : List.Forall₂ AbsCoarsen abs_m abs_a := hc.abs_rel
    clear hc
    simp only
    induction habs with
    | nil => rfl
    | cons hB _ ih => simp [List.countP_cons, hB.absId_eq, ih]
  simp [State.UniqueAbsAt, hcnt]

private theorem StateCoarsen.uniqueAbsIn_iff {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a) (h : Hole) :
    h.UniqueAbsIn Ω_m ↔ h.UniqueAbsIn Ω_a := by
  unfold Hole.UniqueAbsIn
  cases h.absId? with
  | none => exact Iff.rfl
  | some a => exact hc.uniqueAbsAt_iff a

private theorem list_forall₂_exists_iff {α β : Type _} {R : α → β → Prop}
    {P : α → Prop} {Q : β → Prop} {xs : List α} {ys : List β}
    (hrel : List.Forall₂ R xs ys) (hPQ : ∀ {x y}, R x y → (P x ↔ Q y)) :
    (∃ x ∈ xs, P x) ↔ (∃ y ∈ ys, Q y) := by
  induction hrel with
  | nil => simp
  | cons hr _ ih =>
    simp only [List.mem_cons, exists_eq_or_imp, hPQ hr, ih]

private theorem StateCoarsen.loan_invariants {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a) (ℓ : Loan) :
    (Ω_m.containsLoan ℓ ↔ Ω_a.containsLoan ℓ) ∧
    (Ω_m.FreshLoan ℓ ↔ Ω_a.FreshLoan ℓ) ∧
    (Ω_m.containsLoanShr ℓ ↔ Ω_a.containsLoanShr ℓ) ∧
    (Ω_m.containsLoanMut ℓ ↔ Ω_a.containsLoanMut ℓ) ∧
    (Ω_m.containsBorrowMut ℓ ↔ Ω_a.containsBorrowMut ℓ) ∧
    (Ω_m.containsBorrowShrRes ℓ ↔ Ω_a.containsBorrowShrRes ℓ) ∧
    Ω_m.absCountBorrowMut ℓ = Ω_a.absCountBorrowMut ℓ ∧
    (Ω_m.ValidSubstLoan ℓ ↔ Ω_a.ValidSubstLoan ℓ) := by
  have henv_iff : ∀ (f : Val → Bool),
      (∀ {v_m v_a}, ValCoarsen v_m v_a → f v_m = f v_a) →
      ((∃ id v, Ω_m id = some v ∧ f v = Bool.true) ↔ (∃ id v, Ω_a id = some v ∧ f v = Bool.true)) := by
    intro f hf
    constructor
    · rintro ⟨id, v_m, hget_m, hfm⟩
      obtain ⟨v_a, hget_a, hvc⟩ := hc.get_of_left hget_m
      exact ⟨id, v_a, hget_a, hf hvc ▸ hfm⟩
    · rintro ⟨id, v_a, hget_a, hfa⟩
      obtain ⟨v_m, hget_m, hvc⟩ := hc.get_of_right hget_a
      exact ⟨id, v_m, hget_m, (hf hvc).symm ▸ hfa⟩
  have habs_iff : ∀ (f : RegionAbs → Bool),
      (∀ {A_m A_a}, AbsCoarsen A_m A_a → f A_m = f A_a) →
      ((∃ A ∈ Ω_m.abs, f A = Bool.true) ↔ (∃ A ∈ Ω_a.abs, f A = Bool.true)) := by
    intro f hf
    exact list_forall₂_exists_iff hc.abs_rel (fun hr => by rw [hf hr])
  have hcl : Ω_m.containsLoan ℓ ↔ Ω_a.containsLoan ℓ :=
    or_congr
      (henv_iff (Val.containsLoan ℓ) (fun hr => (hr.invariants.2.2.2.2.2 ℓ).1))
      (habs_iff (RegionAbs.containsLoan ℓ) (fun hr => (hr.invariants ℓ).1))
  have hcls : Ω_m.containsLoanShr ℓ ↔ Ω_a.containsLoanShr ℓ :=
    or_congr
      (henv_iff (Val.containsLoanShr ℓ) (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.1))
      (habs_iff (RegionAbs.containsLoanShr ℓ) (fun hr => (hr.invariants ℓ).2.1))
  have hclm : Ω_m.containsLoanMut ℓ ↔ Ω_a.containsLoanMut ℓ :=
    or_congr
      (henv_iff (Val.containsLoanMut ℓ) (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.2.1))
      (habs_iff (RegionAbs.containsLoanMut ℓ) (fun hr => (hr.invariants ℓ).2.2.1))
  have hcbm : Ω_m.containsBorrowMut ℓ ↔ Ω_a.containsBorrowMut ℓ :=
    or_congr
      (henv_iff (Val.containsBorrowMut ℓ) (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.2.2.1))
      (habs_iff (RegionAbs.containsBorrowMut ℓ) (fun hr => (hr.invariants ℓ).2.2.2.1))
  have hcbsr : Ω_m.containsBorrowShrRes ℓ ↔ Ω_a.containsBorrowShrRes ℓ :=
    or_congr
      (henv_iff (Val.containsBorrowShrRes ℓ) (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.2.2.2.1))
      (habs_iff (RegionAbs.containsBorrowShrRes ℓ) (fun hr => (hr.invariants ℓ).2.2.2.2.1))
  have hacnt : Ω_m.absCountBorrowMut ℓ = Ω_a.absCountBorrowMut ℓ :=
    list_forall₂_sum_eq hc.abs_rel (fun hr => (hr.invariants ℓ).2.2.2.2.2)
  have hamo : Ω_m.AtMostOneBorrowMut ℓ ↔ Ω_a.AtMostOneBorrowMut ℓ := by
    have he₁ : (∀ id v, Ω_m id = some v → v.countBorrowMut ℓ ≤ 1) ↔
        (∀ id v, Ω_a id = some v → v.countBorrowMut ℓ ≤ 1) := by
      constructor <;> intro h id v hget
      · obtain ⟨v_m, hgm, hvc⟩ := hc.get_of_right hget
        rw [← (hvc.invariants.2.2.2.2.2 ℓ).2.2.2.2.2]
        exact h id v_m hgm
      · obtain ⟨v_a, hga, hvc⟩ := hc.get_of_left hget
        rw [(hvc.invariants.2.2.2.2.2 ℓ).2.2.2.2.2]
        exact h id v_a hga
    have he₂ : (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω_m id₁ = some v₁ → Ω_m id₂ = some v₂ →
        v₁.containsBorrowMut ℓ = Bool.true → v₂.containsBorrowMut ℓ = Bool.false) ↔
        (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω_a id₁ = some v₁ → Ω_a id₂ = some v₂ →
        v₁.containsBorrowMut ℓ = Bool.true → v₂.containsBorrowMut ℓ = Bool.false) := by
      constructor <;> intro h id₁ id₂ v₁ v₂ hne hg₁ hg₂ hb₁
      · obtain ⟨u₁, hgu₁, hvc₁⟩ := hc.get_of_right hg₁
        obtain ⟨u₂, hgu₂, hvc₂⟩ := hc.get_of_right hg₂
        rw [← (hvc₂.invariants.2.2.2.2.2 ℓ).2.2.2.1]
        exact h id₁ id₂ u₁ u₂ hne hgu₁ hgu₂ ((hvc₁.invariants.2.2.2.2.2 ℓ).2.2.2.1.symm ▸ hb₁)
      · obtain ⟨u₁, hgu₁, hvc₁⟩ := hc.get_of_left hg₁
        obtain ⟨u₂, hgu₂, hvc₂⟩ := hc.get_of_left hg₂
        rw [(hvc₂.invariants.2.2.2.2.2 ℓ).2.2.2.1]
        exact h id₁ id₂ u₁ u₂ hne hgu₁ hgu₂ ((hvc₁.invariants.2.2.2.2.2 ℓ).2.2.2.1 ▸ hb₁)
    have hex_bm := henv_iff (Val.containsBorrowMut ℓ) (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.2.2.1)
    simp only [State.AtMostOneBorrowMut, he₁, he₂, hacnt, hex_bm]
  have hfl : Ω_m.FreshLoan ℓ ↔ Ω_a.FreshLoan ℓ := not_congr hcl
  have hvsl : Ω_m.ValidSubstLoan ℓ ↔ Ω_a.ValidSubstLoan ℓ := by
    simp only [State.ValidSubstLoan, hclm, hamo, hcls, hcbsr, hcbm]
  exact ⟨hcl, hfl, hcls, hclm, hcbm, hcbsr, hacnt, hvsl⟩

private theorem StateCoarsen.set {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    (id : Ident) {w_m w_a : Val} (hw : ValCoarsen w_m w_a) :
    StateCoarsen (Ω_m.set id w_m) (Ω_a.set id w_a) := by
  refine ⟨fun id' => ?_, hc.abs_rel⟩
  simp only [State.set_apply]
  split
  · exact hw
  · exact hc.env_rel id'

private theorem StateCoarsen.erase {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a) (id : Ident) :
    StateCoarsen (Ω_m.erase id) (Ω_a.erase id) := by
  refine ⟨fun id' => ?_, hc.abs_rel⟩
  simp only [State.erase_apply]
  split
  · trivial
  · exact hc.env_rel id'

private theorem StateCoarsen.pushAbs {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    {A_m A_a : RegionAbs} (hA : AbsCoarsen A_m A_a) :
    StateCoarsen (Ω_m.pushAbs A_m) (Ω_a.pushAbs A_a) :=
  ⟨hc.env_rel, hc.abs_rel.append (.cons hA .nil)⟩

private theorem StateCoarsen.pushAbsList {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    {As_m As_a : List RegionAbs} (hAs : List.Forall₂ AbsCoarsen As_m As_a) :
    StateCoarsen (Ω_m.pushAbsList As_m) (Ω_a.pushAbsList As_a) :=
  ⟨hc.env_rel, hc.abs_rel.append hAs⟩

private theorem StateCoarsen.removeAbs {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a) (absId : AbsId) :
    StateCoarsen (Ω_m.removeAbs absId) (Ω_a.removeAbs absId) := by
  refine ⟨hc.env_rel, ?_⟩
  rcases Ω_m with ⟨_, abs_m⟩; rcases Ω_a with ⟨_, abs_a⟩
  have habs : List.Forall₂ AbsCoarsen abs_m abs_a := hc.abs_rel
  clear hc
  simp only [State.removeAbs]
  induction habs with
  | nil => exact .nil
  | @cons B_m B_a _ _ hB _ ih =>
    rw [List.filter_cons, List.filter_cons, hB.absId_eq]
    cases B_a.absId != absId
    · exact ih
    · exact .cons hB ih

private theorem StateCoarsen.updateAbsVals {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    (absId : AbsId) {vals_m vals_a : List Val} (hvals : List.Forall₂ ValCoarsen vals_m vals_a) :
    StateCoarsen (Ω_m.updateAbsVals absId vals_m) (Ω_a.updateAbsVals absId vals_a) := by
  refine ⟨hc.env_rel, ?_⟩
  rcases Ω_m with ⟨_, abs_m⟩; rcases Ω_a with ⟨_, abs_a⟩
  have habs : List.Forall₂ AbsCoarsen abs_m abs_a := hc.abs_rel
  clear hc
  simp only [State.updateAbsVals]
  induction habs with
  | nil => exact .nil
  | @cons B_m B_a _ _ hB _ ih =>
    simp only [List.map_cons, hB.absId_eq]
    split
    · exact .cons ⟨rfl, hB.regions_eq, hvals⟩ ih
    · exact .cons hB ih

private theorem list_forall₂_getElem?_of_right {α β : Type _} {R : α → β → Prop}
    {xs : List α} {ys : List β} (hrel : List.Forall₂ R xs ys)
    {idx : Nat} {y : β} (hget : ys[idx]? = some y) :
    ∃ x, xs[idx]? = some x ∧ R x y := by
  induction hrel generalizing idx with
  | nil => simp at hget
  | cons hr _ ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget; exact ⟨_, rfl, hr⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hget ⊢
      exact ih hget

private theorem list_forall₂_set {α β : Type _} {R : α → β → Prop}
    {xs : List α} {ys : List β} (hrel : List.Forall₂ R xs ys)
    (idx : Nat) {x : α} {y : β} (hxy : R x y) :
    List.Forall₂ R (xs.set idx x) (ys.set idx y) := by
  induction hrel generalizing idx with
  | nil => exact .nil
  | cons hr htl ih =>
    cases idx with
    | zero => exact .cons hxy htl
    | succ i => exact .cons hr (ih i)

private theorem StateCoarsen.lookup_of_right {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    {h : Hole} {v_a : Val} (hlook : Ω_a.lookup h = some v_a) :
    ∃ v_m, Ω_m.lookup h = some v_m ∧ ValCoarsen v_m v_a := by
  induction h generalizing v_a with
  | id i => exact hc.get_of_right hlook
  | abs absId idx =>
    simp only [State.lookup] at hlook ⊢
    cases hfind : Ω_a.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A_a =>
      simp only [hfind] at hlook
      obtain ⟨A_m, hfind_m, hAbs⟩ := hc.findAbs?_of_right hfind
      simp only [hfind_m]
      exact list_forall₂_getElem?_of_right hAbs.vals_rel hlook
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook ⊢
    · split at hlook <;> try contradiction
      rename_i a_a b_a hp; injection hlook with hEq; subst hEq
      obtain ⟨u_m, hu_m, huvc⟩ := ih hp
      cases huvc with
      | pair ha _ => simp [hu_m]; exact ha
    · split at hlook <;> try contradiction
      rename_i a_a b_a hp; injection hlook with hEq; subst hEq
      obtain ⟨u_m, hu_m, huvc⟩ := ih hp
      cases huvc with
      | pair _ hb => simp [hu_m]; exact hb
    · split at hlook <;> try contradiction
      rename_i a_a _ hl; injection hlook with hEq; subst hEq
      obtain ⟨u_m, hu_m, huvc⟩ := ih hl
      cases huvc with
      | left _ ha => simp [hu_m]; exact ha
    · split at hlook <;> try contradiction
      rename_i a_a _ hr; injection hlook with hEq; subst hEq
      obtain ⟨u_m, hu_m, huvc⟩ := ih hr
      cases huvc with
      | right _ ha => simp [hu_m]; exact ha
    · split at hlook <;> try contradiction
      rename_i _ a_a hb; injection hlook with hEq; subst hEq
      obtain ⟨u_m, hu_m, huvc⟩ := ih hb
      cases huvc with
      | borrowMut _ ha => simp [hu_m]; exact ha
    · split at hlook <;> try contradiction
      rename_i _ a_a hl; injection hlook with hEq; subst hEq
      obtain ⟨u_m, hu_m, huvc⟩ := ih hl
      cases huvc with
      | loanShr _ ha => simp [hu_m]; exact ha

private theorem StateCoarsen.update_of_right {Ω_m Ω_a Ω'_a : State} (hc : StateCoarsen Ω_m Ω_a)
    {h : Hole} {w_m w_a : Val} (hupd : Ω_a.update h w_a = some Ω'_a) (hw : ValCoarsen w_m w_a) :
    ∃ Ω'_m, Ω_m.update h w_m = some Ω'_m ∧ StateCoarsen Ω'_m Ω'_a := by
  induction h generalizing w_m w_a Ω'_a with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    exact ⟨Ω_m.set i w_m, rfl, hc.set i hw⟩
  | abs absId idx =>
    simp only [State.update] at hupd ⊢
    cases hfind : Ω_a.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A_a =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      rename_i hlt
      simp only [Option.some.injEq] at hupd
      subst hupd
      obtain ⟨A_m, hfind_m, hAbs⟩ := hc.findAbs?_of_right hfind
      have hlen : A_m.vals.length = A_a.vals.length := hAbs.vals_rel.length_eq
      simp only [hfind_m, hlen ▸ hlt, ↓reduceIte]
      exact ⟨_, rfl, hc.updateAbsVals absId (list_forall₂_set hAbs.vals_rel idx hw)⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd ⊢
    · split at hupd <;> try contradiction
      rename_i a_a b_a hp
      obtain ⟨u_m, hu_m, huvc⟩ := hc.lookup_of_right hp
      cases huvc with
      | pair _ hb => simp only [hu_m]; exact ih hupd (.pair hw hb)
    · split at hupd <;> try contradiction
      rename_i a_a b_a hp
      obtain ⟨u_m, hu_m, huvc⟩ := hc.lookup_of_right hp
      cases huvc with
      | pair ha _ => simp only [hu_m]; exact ih hupd (.pair ha hw)
    · split at hupd <;> try contradiction
      rename_i a_a τ₁ hl
      obtain ⟨u_m, hu_m, huvc⟩ := hc.lookup_of_right hl
      cases huvc with
      | left _ _ => simp only [hu_m]; exact ih hupd (.left τ₁ hw)
    · split at hupd <;> try contradiction
      rename_i a_a τ₀ hr
      obtain ⟨u_m, hu_m, huvc⟩ := hc.lookup_of_right hr
      cases huvc with
      | right _ _ => simp only [hu_m]; exact ih hupd (.right τ₀ hw)
    · split at hupd <;> try contradiction
      rename_i ℓ a_a hb
      obtain ⟨u_m, hu_m, huvc⟩ := hc.lookup_of_right hb
      cases huvc with
      | borrowMut _ _ => simp only [hu_m]; exact ih hupd (.borrowMut ℓ hw)
    · split at hupd <;> try contradiction
      rename_i ℓ a_a hl
      obtain ⟨u_m, hu_m, huvc⟩ := hc.lookup_of_right hl
      cases huvc with
      | loanShr _ _ => simp only [hu_m]; exact ih hupd (.loanShr ℓ hw)

private theorem StateCoarsen.update {Ω_m Ω'_m Ω_a Ω'_a : State} (hc : StateCoarsen Ω_m Ω_a)
    {h : Hole} {w_m w_a : Val}
    (hupd_m : Ω_m.update h w_m = some Ω'_m)
    (hupd_a : Ω_a.update h w_a = some Ω'_a)
    (hw : ValCoarsen w_m w_a) :
    StateCoarsen Ω'_m Ω'_a := by
  obtain ⟨Ω''_m, hupd'', hc'⟩ := hc.update_of_right hupd_a hw
  rw [hupd_m] at hupd''
  injection hupd'' with hEq
  exact hEq ▸ hc'

private theorem StateCoarsen.substLoan {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    (ℓ_new ℓ_old : Loan) :
    StateCoarsen (Ω_m.substLoan ℓ_new ℓ_old) (Ω_a.substLoan ℓ_new ℓ_old) := by
  refine ⟨fun id => ?_, ?_⟩
  · simp only [State.substLoan_apply]
    have h := hc.env_rel id
    cases hm : Ω_m id <;> cases ha : Ω_a id <;> simp_all [OptValCoarsen]
    exact h.substLoan ℓ_new ℓ_old
  · rcases Ω_m with ⟨_, abs_m⟩; rcases Ω_a with ⟨_, abs_a⟩
    have habs : List.Forall₂ AbsCoarsen abs_m abs_a := hc.abs_rel
    clear hc
    simp only [State.substLoan]
    induction habs with
    | nil => exact .nil
    | @cons B_m B_a _ _ hB _ ih =>
      simp only [List.map_cons]
      refine .cons ⟨hB.absId_eq, hB.regions_eq, ?_⟩ ih
      simp only [RegionAbs.substLoan]
      have hvr := hB.vals_rel
      clear hB ih
      rcases B_m with ⟨_, _, vm⟩; rcases B_a with ⟨_, _, va⟩
      simp only at hvr ⊢
      induction hvr with
      | nil => exact .nil
      | cons hr _ ihv => exact .cons (hr.substLoan ℓ_new ℓ_old) ihv

private theorem SharedReborrowVal.refl_of_plain_symFree (Ω : State) {v : Val}
    (hplain : v.isPlainVal = Bool.true) (hsf : v.isSymFree = Bool.true) :
    SharedReborrowVal Ω v v v [] := by
  induction v with
  | lit l => exact .lit l
  | left _ τ ih => exact .left τ (ih hplain hsf)
  | right _ τ ih => exact .right τ (ih hplain hsf)
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Val.isSymFree, Bool.and_eq_true] at hplain hsf
    exact .pair (iha hplain.1 hsf.1) (ihb hplain.2 hsf.2)
      (fun σ => Or.inl (Val.containsSym_eq_false_of_isSymFree hsf.1 σ))
  | sym _ _ => simp [Val.isSymFree] at hsf
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

private theorem SharedReborrowVal.lift_valCoarsen (Ω_m : State) {Ω_a : State}
    {v_m v_a v_k_a v_f_a : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω_a v_a v_k_a v_f_a splits)
    (hvc : ValCoarsen v_m v_a) :
    ∃ v_k_m v_f_m,
      SharedReborrowVal Ω_m v_m v_k_m v_f_m splits ∧
      ValCoarsen v_k_m v_k_a ∧
      ValCoarsen v_f_m v_f_a := by
  induction hpart generalizing v_m with
  | lit l =>
    cases hvc with
    | lit _ => exact ⟨.lit l, .lit l, .lit l, .lit l, .lit l⟩
  | borrowShr ℓ =>
    cases hvc with
    | borrowShr _ => exact ⟨.borrowShr ℓ, .borrowShr ℓ, .borrowShr ℓ, .borrowShr ℓ, .borrowShr ℓ⟩
  | sym hplain _ hsize hty =>
    have hplain_m : v_m.isPlainVal = Bool.true := hvc.isPlainVal_eq.trans hplain
    have hsf_m : v_m.isSymFree = Bool.true := hvc.isSymFree_left
    exact ⟨v_m, v_m,
      SharedReborrowVal.refl_of_plain_symFree Ω_m hplain_m hsf_m,
      hvc,
      .toSym hplain_m hsf_m (hvc.sizeof_eq.trans hsize) (hvc.ty_eq.trans hty)⟩
  | left τ _ ih =>
    cases hvc with
    | left _ hvc₀ =>
      obtain ⟨vk, vf, hp, hck, hcf⟩ := ih hvc₀
      exact ⟨.left vk τ, .left vf τ, .left τ hp, .left τ hck, .left τ hcf⟩
  | right τ _ ih =>
    cases hvc with
    | right _ hvc₀ =>
      obtain ⟨vk, vf, hp, hck, hcf⟩ := ih hvc₀
      exact ⟨.right vk τ, .right vf τ, .right τ hp, .right τ hck, .right τ hcf⟩
  | pair _ _ _ iha ihb =>
    cases hvc with
    | pair hva hvb =>
      obtain ⟨ak, af, hpa, hcak, hcaf⟩ := iha hva
      obtain ⟨bk, bf, hpb, hcbk, hcbf⟩ := ihb hvb
      exact ⟨.pair ak bk, .pair af bf,
        .pair hpa hpb (fun σ => Or.inl (Val.containsSym_eq_false_of_isSymFree hcaf.isSymFree_left σ)),
        .pair hcak hcbk,
        .pair hcaf hcbf⟩
  | @loanShr_keep ℓ _ _ _ _ _ ih =>
    cases hvc with
    | loanShr _ hvc₀ =>
      obtain ⟨vk, vf, hp, hck, hcf⟩ := ih hvc₀
      exact ⟨.loanShr ℓ vk, vf, .loanShr_keep hp, .loanShr ℓ hck, hcf⟩
  | @loanShr_fresh ℓ _ _ _ _ _ ih =>
    cases hvc with
    | loanShr _ hvc₀ =>
      obtain ⟨vk, vf, hp, hck, hcf⟩ := ih hvc₀
      exact ⟨vk, .loanShr ℓ vf, .loanShr_fresh hp, hck, .loanShr ℓ hcf⟩
  | @loanShr_split_keep ℓ_a ℓ_r _ _ _ _ _ ih =>
    cases hvc with
    | loanShr _ hvc₀ =>
      obtain ⟨vk, vf, hp, hck, hcf⟩ := ih hvc₀
      exact ⟨.loanShr ℓ_a vk, .loanShr ℓ_r vf, .loanShr_split_keep hp, .loanShr ℓ_a hck, .loanShr ℓ_r hcf⟩
  | @loanShr_split_fresh ℓ_a ℓ_r _ _ _ _ _ ih =>
    cases hvc with
    | loanShr _ hvc₀ =>
      obtain ⟨vk, vf, hp, hck, hcf⟩ := ih hvc₀
      exact ⟨.loanShr ℓ_r vk, .loanShr ℓ_a vf, .loanShr_split_fresh hp, .loanShr ℓ_r hck, .loanShr ℓ_a hcf⟩

private theorem list_forall₂_flatMap_vals {As_m As_a : List RegionAbs}
    (hrel : List.Forall₂ AbsCoarsen As_m As_a) :
    List.Forall₂ ValCoarsen (As_m.flatMap RegionAbs.vals) (As_a.flatMap RegionAbs.vals) := by
  induction hrel with
  | nil => exact .nil
  | cons hA _ ih => exact hA.vals_rel.append ih

private theorem list_forall₂_map_absId {As_m As_a : List RegionAbs}
    (hrel : List.Forall₂ AbsCoarsen As_m As_a) :
    As_m.map RegionAbs.absId = As_a.map RegionAbs.absId := by
  induction hrel with
  | nil => rfl
  | cons hA _ ih => simp [hA.absId_eq, ih]

private theorem ToAbs.lift_valCoarsen {v_m v_a : Val} {As_a : List RegionAbs}
    (hto : ToAbs v_a As_a) (hvc : ValCoarsen v_m v_a) :
    ∃ As_m, ToAbs v_m As_m ∧ List.Forall₂ AbsCoarsen As_m As_a := by
  induction hto generalizing v_m with
  | empty hplain =>
    exact ⟨[], .empty (hvc.invariants.2.1.trans hplain), .nil⟩
  | plain absId regions hplain =>
    exact ⟨[{ absId := absId, regions := regions, vals := [v_m] }],
      .plain absId regions (hvc.isPlainVal_eq.trans hplain),
      .cons ⟨rfl, rfl, .cons hvc .nil⟩ .nil⟩
  | sumLeft _ ih =>
    cases hvc with
    | left _ hvc₀ =>
      obtain ⟨As_m, hto_m, hAs⟩ := ih hvc₀
      exact ⟨As_m, .sumLeft hto_m, hAs⟩
  | sumRight _ ih =>
    cases hvc with
    | right _ hvc₀ =>
      obtain ⟨As_m, hto_m, hAs⟩ := ih hvc₀
      exact ⟨As_m, .sumRight hto_m, hAs⟩
  | pair _ _ hdisj ihl ihr =>
    cases hvc with
    | pair hvl hvr =>
      obtain ⟨As_lm, hto_lm, hAs_l⟩ := ihl hvl
      obtain ⟨As_rm, hto_rm, hAs_r⟩ := ihr hvr
      have hdisj_m : ∀ id ∈ As_lm.map RegionAbs.absId, id ∉ As_rm.map RegionAbs.absId := by
        rw [list_forall₂_map_absId hAs_l, list_forall₂_map_absId hAs_r]
        exact hdisj
      exact ⟨As_lm ++ As_rm, .pair hto_lm hto_rm hdisj_m, hAs_l.append hAs_r⟩
  | sharedBorrow absId regions ℓ =>
    cases hvc with
    | borrowShr _ =>
      exact ⟨[{ absId := absId, regions := regions, vals := [.borrowShr ℓ] }],
        .sharedBorrow absId regions ℓ,
        .cons ⟨rfl, rfl, .cons (.borrowShr ℓ) .nil⟩ .nil⟩
  | sharedLoan absId regions ℓ _ henv =>
    cases hvc with
    | loanShr _ hvc₀ =>
      exact ⟨[{ absId := absId, regions := regions, vals := [.loanShr ℓ _] }],
        .sharedLoan absId regions ℓ _ (hvc₀.isEnvVal_eq.trans henv),
        .cons ⟨rfl, rfl, .cons (.loanShr ℓ hvc₀) .nil⟩ .nil⟩
  | mutLoan absId regions ℓ τ =>
    cases hvc with
    | loanMut _ _ =>
      exact ⟨[{ absId := absId, regions := regions, vals := [.loanMut ℓ τ] }],
        .mutLoan absId regions ℓ τ,
        .cons ⟨rfl, rfl, .cons (.loanMut ℓ τ) .nil⟩ .nil⟩
  | @mutBorrow ℓ _ As absId regions τ hnoBorBot _ hnotMem hsize hty ih =>
    cases hvc with
    | borrowMut _ hvc₀ =>
      obtain ⟨As_m, hto_m, hAs⟩ := ih hvc₀
      have hnotMem_m : absId ∉ As_m.map RegionAbs.absId := by
        rw [list_forall₂_map_absId hAs]; exact hnotMem
      exact ⟨[{ absId := absId, regions := regions,
                vals := .borrowMut ℓ (.ignored τ) :: As_m.flatMap RegionAbs.vals }],
        .mutBorrow absId regions (hvc₀.invariants.2.2.2.1.trans hnoBorBot) hto_m hnotMem_m
          (hvc₀.sizeof_eq.trans hsize) (hvc₀.ty_eq.trans hty),
        .cons ⟨rfl, rfl, .cons (.borrowMut ℓ (.ignored τ)) (list_forall₂_flatMap_vals hAs)⟩ .nil⟩

private theorem list_forall₂_append_inv_right {α β : Type _} {R : α → β → Prop}
    {xs : List α} {ys₁ ys₂ : List β} (hrel : List.Forall₂ R xs (ys₁ ++ ys₂)) :
    ∃ xs₁ xs₂, xs = xs₁ ++ xs₂ ∧ List.Forall₂ R xs₁ ys₁ ∧ List.Forall₂ R xs₂ ys₂ := by
  induction ys₁ generalizing xs with
  | nil => exact ⟨[], xs, rfl, .nil, hrel⟩
  | cons y tl ih =>
    cases hrel with
    | cons hr htl =>
      obtain ⟨xs₁, xs₂, rfl, h₁, h₂⟩ := ih htl
      exact ⟨_ :: xs₁, xs₂, rfl, .cons hr h₁, h₂⟩

private theorem list_forall₂_mem_of_right {α β : Type _} {R : α → β → Prop}
    {xs : List α} {ys : List β} (hrel : List.Forall₂ R xs ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, R x y := by
  induction hrel with
  | nil => nomatch hy
  | cons hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | htl
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, hrx⟩ := ih htl
      exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩

private theorem list_forall₂_perm_of_right {α β : Type _} {R : α → β → Prop}
    {xs : List α} {ys ys' : List β} (hrel : List.Forall₂ R xs ys) (hp : ys.Perm ys') :
    ∃ xs', xs.Perm xs' ∧ List.Forall₂ R xs' ys' := by
  induction hp generalizing xs with
  | nil =>
    cases hrel
    exact ⟨[], .nil, .nil⟩
  | cons _ _ ih =>
    cases hrel with
    | cons hr htl =>
      obtain ⟨xs', hpx, hrx⟩ := ih htl
      exact ⟨_ :: xs', .cons _ hpx, .cons hr hrx⟩
  | swap _ _ _ =>
    cases hrel with
    | cons hr₁ htl₁ =>
      cases htl₁ with
      | cons hr₂ htl₂ =>
        exact ⟨_ :: _ :: _, .swap _ _ _, .cons hr₂ (.cons hr₁ htl₂)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨xs₁, hp₁, hr₁⟩ := ih₁ hrel
    obtain ⟨xs₂, hp₂, hr₂⟩ := ih₂ hr₁
    exact ⟨xs₂, hp₁.trans hp₂, hr₂⟩

private theorem MergeAbs.lift_absCoarsen {A₀_m A₀ A₁_m A₁ A : RegionAbs}
    (hmerge : MergeAbs A₀ A₁ A)
    (hc₀ : AbsCoarsen A₀_m A₀)
    (hc₁ : AbsCoarsen A₁_m A₁) :
    ∃ A_m, MergeAbs A₀_m A₁_m A_m ∧ AbsCoarsen A_m A := by
  induction hmerge generalizing A₀_m A₁_m with
  | union _ _ absId =>
    refine ⟨{ absId := absId, regions := A₀_m.regions ++ A₁_m.regions, vals := A₀_m.vals ++ A₁_m.vals },
      .union A₀_m A₁_m absId,
      ⟨rfl, by simp [hc₀.regions_eq, hc₁.regions_eq], hc₀.vals_rel.append hc₁.vals_rel⟩⟩
  | @mutCancel _ _ _ ℓ τ _ _ _ _ hvals₀ hvals₁ _ ih =>
    have hr₀ := hc₀.vals_rel
    rw [hvals₀, List.append_assoc] at hr₀
    obtain ⟨pre₀_m, mid_suf₀_m, hA₀_eq, hpre₀, hms₀⟩ := list_forall₂_append_inv_right hr₀
    cases hms₀ with
    | @cons _ _ suf₀_m _ hlm hsuf₀ =>
      cases hlm with
      | loanMut _ _ =>
        have hr₁ := hc₁.vals_rel
        rw [hvals₁, List.append_assoc] at hr₁
        obtain ⟨pre₁_m, mid_suf₁_m, hA₁_eq, hpre₁, hms₁⟩ := list_forall₂_append_inv_right hr₁
        cases hms₁ with
        | @cons _ _ suf₁_m _ hbm hsuf₁ =>
          cases hbm with
          | borrowMut _ hign =>
            cases hign with
            | ignored _ =>
              obtain ⟨A_m, hm_m, hcA⟩ := @ih
                { A₀_m with vals := pre₀_m ++ suf₀_m }
                { A₁_m with vals := pre₁_m ++ suf₁_m }
                ⟨hc₀.absId_eq, hc₀.regions_eq, hpre₀.append hsuf₀⟩
                ⟨hc₁.absId_eq, hc₁.regions_eq, hpre₁.append hsuf₁⟩
              have h₀' : A₀_m.vals = pre₀_m ++ [.loanMut ℓ τ] ++ suf₀_m := by
                simpa [List.append_assoc] using hA₀_eq
              have h₁' : A₁_m.vals = pre₁_m ++ [.borrowMut ℓ (.ignored τ)] ++ suf₁_m := by
                simpa [List.append_assoc] using hA₁_eq
              exact ⟨A_m, .mutCancel h₀' h₁' hm_m, hcA⟩
  | sharedCancel hloan hvals₁ _ ih =>
    obtain ⟨u_loan, hu_mem, hul_vc⟩ := list_forall₂_mem_of_right hc₀.vals_rel hloan
    cases hul_vc with
    | loanShr ℓ _ =>
      have hr₁ := hc₁.vals_rel
      rw [hvals₁, List.append_assoc] at hr₁
      obtain ⟨pre₁_m, mid_suf₁_m, hA₁_eq, hpre₁, hms₁⟩ := list_forall₂_append_inv_right hr₁
      cases hms₁ with
      | @cons _ _ suf₁_m _ hbs hsuf₁ =>
        cases hbs with
        | borrowShr _ =>
          obtain ⟨A_m, hm_m, hcA⟩ := @ih A₀_m { A₁_m with vals := pre₁_m ++ suf₁_m }
            hc₀ ⟨hc₁.absId_eq, hc₁.regions_eq, hpre₁.append hsuf₁⟩
          refine ⟨A_m, .sharedCancel hu_mem ?_ hm_m, hcA⟩
          simpa [List.append_assoc] using hA₁_eq

private theorem RewriteBorrowShr.lift_stateCoarsen {ℓ₀ ℓ₁ : Loan} {Ω₁_m Ω₁_a Ω₂_a : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁_a Ω₂_a) (hc₁ : StateCoarsen Ω₁_m Ω₁_a) :
    ∃ Ω₂_m, RewriteBorrowShr ℓ₀ ℓ₁ Ω₁_m Ω₂_m ∧ StateCoarsen Ω₂_m Ω₂_a := by
  induction hrew with
  | refl => exact ⟨Ω₁_m, .refl Ω₁_m, hc₁⟩
  | step _ hlook hupd huniq ih =>
    obtain ⟨Ω_mm, hrew_m, hc_m⟩ := ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc_m.lookup_of_right hlook
    cases huvc with
    | borrowShr _ =>
      obtain ⟨Ω'_m, hupd_m, hc'_m⟩ := hc_m.update_of_right hupd (.borrowShr ℓ₁)
      exact ⟨Ω'_m, .step hrew_m hlook_m hupd_m ((hc_m.uniqueAbsIn_iff _).mpr huniq), hc'_m⟩

private theorem RewriteBorrowShrRes.lift_stateCoarsen {ℓ₀ ℓ₁ : Loan} {Ω₁_m Ω₁_a Ω₂_a : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁_a Ω₂_a) (hc₁ : StateCoarsen Ω₁_m Ω₁_a) :
    ∃ Ω₂_m, RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁_m Ω₂_m ∧ StateCoarsen Ω₂_m Ω₂_a := by
  induction hrew with
  | refl => exact ⟨Ω₁_m, .refl Ω₁_m, hc₁⟩
  | stepShr _ hlook hupd huniq ih =>
    obtain ⟨Ω_mm, hrew_m, hc_m⟩ := ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc_m.lookup_of_right hlook
    cases huvc with
    | borrowShr _ =>
      obtain ⟨Ω'_m, hupd_m, hc'_m⟩ := hc_m.update_of_right hupd (.borrowShr ℓ₁)
      exact ⟨Ω'_m, .stepShr hrew_m hlook_m hupd_m ((hc_m.uniqueAbsIn_iff _).mpr huniq), hc'_m⟩
  | stepRes _ hlook hupd huniq ih =>
    obtain ⟨Ω_mm, hrew_m, hc_m⟩ := ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc_m.lookup_of_right hlook
    cases huvc with
    | borrowRes _ =>
      obtain ⟨Ω'_m, hupd_m, hc'_m⟩ := hc_m.update_of_right hupd (.borrowRes ℓ₁)
      exact ⟨Ω'_m, .stepRes hrew_m hlook_m hupd_m ((hc_m.uniqueAbsIn_iff _).mpr huniq), hc'_m⟩

private theorem RewriteBorrowShrList.lift_stateCoarsen {splits : List (Loan × Loan)} {Ω₁_m Ω₁_a Ω₂_a : State}
    (hrew : RewriteBorrowShrList splits Ω₁_a Ω₂_a) (hc₁ : StateCoarsen Ω₁_m Ω₁_a) :
    ∃ Ω₂_m, RewriteBorrowShrList splits Ω₁_m Ω₂_m ∧ StateCoarsen Ω₂_m Ω₂_a := by
  induction hrew generalizing Ω₁_m with
  | nil => exact ⟨Ω₁_m, .nil Ω₁_m, hc₁⟩
  | cons hhead _ ih =>
    obtain ⟨Ω_mid_m, hhead_m, hc_mid⟩ := hhead.lift_stateCoarsen hc₁
    obtain ⟨Ω₂_m, htail_m, hc₂⟩ := ih hc_mid
    exact ⟨Ω₂_m, .cons hhead_m htail_m, hc₂⟩

private theorem StateRel.factor_stateCoarsen {Ω_a Ω_b : State}
    (hrel : StateRel Ω_a Ω_b) :
    ∀ {Ω_m : State}, StateCoarsen Ω_m Ω_a →
      ∃ Ω'_m, StateRel Ω_m Ω'_m ∧ StateCoarsen Ω'_m Ω_b := by
  induction hrel with
  | refl =>
    intro Ω_m hc
    exact ⟨Ω_m, .refl Ω_m, hc⟩
  | trans _ _ ih₁ ih₂ =>
    intro Ω_m hc
    obtain ⟨Ω₁_m, hr₁, hc₁⟩ := ih₁ hc
    obtain ⟨Ω₂_m, hr₂, hc₂⟩ := ih₂ hc₁
    exact ⟨Ω₂_m, .trans hr₁ hr₂, hc₂⟩
  | @toSymbolic _ _ h _ σ τ hlook hplain _ hupd hsize hty huniq =>
    intro Ω_m hc
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.lookup_of_right hlook
    have huniq_m : h.UniqueAbsIn Ω_m := (hc.uniqueAbsIn_iff h).mpr huniq
    have hupd_m : Ω_m.update h v_m = some Ω_m :=
      State.update_self_of_lookup_uniqueAbsIn huniq_m hlook_m
    have hvc_sym : ValCoarsen v_m (.sym σ τ) :=
      .toSym (hvc.isPlainVal_eq.trans hplain) hvc.isSymFree_left
        (hvc.sizeof_eq.trans hsize) (hvc.ty_eq.trans hty)
    exact ⟨Ω_m, .refl Ω_m, hc.update hupd_m hupd hvc_sym⟩
  | @moveValue _ _ h _ u τ hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize =>
    intro Ω_m hc
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.lookup_of_right hlook
    obtain ⟨Ω₁_m, hupd_m, hc₁⟩ := hc.update_of_right hupd (.bot τ)
    have hfresh_m : Ω₁_m (.unnamed u) = none := (hc₁.none_iff _).mpr hfresh
    exact ⟨Ω₁_m.set (.unnamed u) v_m,
      .moveValue hlook_m (hvc.invariants.1.trans hnoOuter) hnotInBor hnotInAbs hupd_m hfresh_m
        (hvc.sizeof_eq.trans hsize),
      hc₁.set (.unnamed u) hvc⟩
  | @toAbs _ u _ _ hlook htoAbs _ hfresh =>
    intro Ω_m hc
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.get_of_right hlook
    obtain ⟨As_m, hto_m, hAs⟩ := htoAbs.lift_valCoarsen hvc
    have hfresh_m : ∀ A ∈ As_m, Ω_m.FreshAbsId A.absId := by
      intro A hA
      have hmem : A.absId ∈ As_m.map RegionAbs.absId := List.mem_map_of_mem hA
      rw [list_forall₂_map_absId hAs] at hmem
      obtain ⟨B, hB, hBId⟩ := List.mem_map.mp hmem
      rw [← hBId]
      exact (hc.freshAbsId_iff B.absId).mpr (hfresh B hB)
    exact ⟨(Ω_m.erase (.unnamed u)).pushAbsList As_m,
      .toAbs hlook_m hto_m hto_m.nodup_absId hfresh_m,
      (hc.erase (.unnamed u)).pushAbsList hAs⟩
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    intro Ω_m hc
    obtain ⟨A₀_m, hA₀_m, hc₀⟩ := hc.findAbs?_of_right hA₀
    obtain ⟨A₁_m, hA₁_m, hc₁⟩ := hc.findAbs?_of_right hA₁
    obtain ⟨A_m, hmerge_m, hcA⟩ := hmerge.lift_absCoarsen hc₀ hc₁
    have hne_m : A₀_m.absId ≠ A₁_m.absId := by rw [hc₀.absId_eq, hc₁.absId_eq]; exact hne
    have huniq₀_m : Ω_m.UniqueAbsAt A₀_m.absId := by
      rw [hc₀.absId_eq]; exact (hc.uniqueAbsAt_iff _).mpr huniq₀
    have huniq₁_m : Ω_m.UniqueAbsAt A₁_m.absId := by
      rw [hc₁.absId_eq]; exact (hc.uniqueAbsAt_iff _).mpr huniq₁
    have hc_rem : StateCoarsen ((Ω_m.removeAbs A₀_m.absId).removeAbs A₁_m.absId)
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId) := by
      rw [hc₀.absId_eq, hc₁.absId_eq]
      exact (hc.removeAbs A₀.absId).removeAbs A₁.absId
    have hfreshAbs_m : ((Ω_m.removeAbs A₀_m.absId).removeAbs A₁_m.absId).FreshAbsId A_m.absId := by
      rw [hcA.absId_eq]; exact (hc_rem.freshAbsId_iff _).mpr hfreshAbs
    have hnoDupShr_m : ∀ ℓ : Loan,
        A₁_m.containsBorrowShrRes ℓ = Bool.true → A_m.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((Ω_m.removeAbs A₀_m.absId).removeAbs A₁_m.absId).containsLoanShr ℓ := by
      intro ℓ h₁ h₂ hls
      rw [(hc₁.invariants ℓ).2.2.2.2.1] at h₁
      rw [(hcA.invariants ℓ).2.2.2.2.1] at h₂
      exact hnoDupShr ℓ h₁ h₂ ((hc_rem.loan_invariants ℓ).2.2.1.mp hls)
    have hnoDupMut_m : ∀ ℓ : Loan,
        A₀_m.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
          ((Ω_m.removeAbs A₀_m.absId).removeAbs A₁_m.absId).FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false := by
      intro ℓ h₁ h₂
      rw [(hc₀.invariants ℓ).2.2.1] at h₁
      rw [(hcA.invariants ℓ).2.2.1] at h₂
      obtain ⟨hfl, hcl⟩ := hnoDupMut ℓ h₁ h₂
      exact ⟨(hc_rem.loan_invariants ℓ).2.1.mpr hfl, (hcA.invariants ℓ).1.trans hcl⟩
    refine ⟨((Ω_m.removeAbs A₀_m.absId).removeAbs A₁_m.absId).pushAbs A_m,
      .mergeAbs ?_ ?_ hne_m hmerge_m huniq₀_m huniq₁_m hfreshAbs_m hnoDupShr_m hnoDupMut_m,
      hc_rem.pushAbs hcA⟩
    · rwa [hc₀.absId_eq]
    · rwa [hc₁.absId_eq]
  | @clearAbs _ A hA hempty huniq =>
    intro Ω_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.findAbs?_of_right hA
    have hempty_m : A_m.vals = [] :=
      List.eq_nil_of_length_eq_zero (hcA.vals_rel.length_eq.trans (by simp [hempty]))
    have huniq_m : Ω_m.UniqueAbsAt A_m.absId := by
      rw [hcA.absId_eq]; exact (hc.uniqueAbsAt_iff _).mpr huniq
    refine ⟨Ω_m.removeAbs A_m.absId, .clearAbs ?_ hempty_m huniq_m, ?_⟩
    · rwa [hcA.absId_eq]
    · rw [hcA.absId_eq]; exact hc.removeAbs A.absId
  | @freshMutLoan _ _ h _ ℓ τ u hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    intro Ω_m hc
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.lookup_of_right hlook
    obtain ⟨Ω₁_m, hupd_m, hc₁⟩ := hc.update_of_right hupd (.loanMut ℓ τ)
    exact ⟨Ω₁_m.set (.unnamed u) (.borrowMut ℓ v_m),
      .freshMutLoan hlook_m ((hc.loan_invariants ℓ).2.1.mpr hfreshLoan) hupd_m
        ((hc₁.none_iff _).mpr hfreshAnon) (hvc.sizeof_eq.trans hsize) hnotInShr hnotInAbs,
      hc₁.set (.unnamed u) (.borrowMut ℓ hvc)⟩
  | @freshSharedLoan _ _ h _ ℓ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr =>
    intro Ω_m hc
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.lookup_of_right hlook
    obtain ⟨Ω'_m, hupd_m, hc'⟩ := hc.update_of_right hupd (.loanShr ℓ hvc)
    have hnotLoanShr_m : ∀ ℓ₀ w, v_m ≠ .loanShr ℓ₀ w := by
      rintro ℓ₀ w rfl
      cases hvc with
      | toSym hplain _ _ _ => simp [Val.isPlainVal] at hplain
      | loanShr _ _ => exact hnotLoanShr ℓ₀ _ rfl
    exact ⟨Ω'_m,
      .freshSharedLoan hlook_m ((hc.loan_invariants ℓ).2.1.mpr hfreshLoan) hupd_m hnotLoanShr_m
        ((hc.uniqueAbsIn_iff h).mpr huniq) hnotStepShr,
      hc'⟩
  | @reborrowMutBorrow _ _ h ℓ₀ ℓ₁ _ τ u hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    intro Ω_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | borrowMut _ hvc =>
      obtain ⟨Ω₁_m, hupd_m, hc₁⟩ := hc.update_of_right hupd (.borrowMut ℓ₁ hvc)
      exact ⟨Ω₁_m.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)),
        .reborrowMutBorrow hlook_m ((hc.loan_invariants ℓ₁).2.1.mpr hfreshLoan) hupd_m
          ((hc₁.none_iff _).mpr hfreshAnon) (hvc.sizeof_eq.trans hsize)
          ((hc.uniqueAbsIn_iff h).mpr huniq),
        hc₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))⟩
  | @freshSharedBorrow _ _ ℓ _ u hlook hfreshAnon =>
    intro Ω_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | loanShr _ _ =>
      exact ⟨Ω_m.set (.unnamed u) (.borrowShr ℓ),
        .freshSharedBorrow hlook_m ((hc.none_iff _).mpr hfreshAnon),
        hc.set (.unnamed u) (.borrowShr ℓ)⟩
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    intro Ω_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | loanShr _ hvc =>
      rename_i v_m
      obtain ⟨v_k_m, v_f_m, hpart_m, hck, hcf⟩ := hpart.lift_valCoarsen Ω_m hvc
      obtain ⟨Ω₁_m, hupd_m, hc₁⟩ := hc.update_of_right hupd (.loanShr ℓ₁ hcf)
      have hall_eq : v_m.allLoansShr = v.allLoansShr := hvc.invariants.2.2.2.2.1
      have huniqInner_m : ∀ Ω_c, Ω_m.update h_loan (.lit .unit) = some Ω_c →
          ∀ ℓ' ∈ v_m.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' := by
        intro Ω_cm hupd_cm ℓ' hmem'
        obtain ⟨Ω_ca, hupd_ca, _⟩ := State.update_lookup_self hlook (.lit .unit)
        have hc_c := hc.update hupd_cm hupd_ca (.lit .unit)
        rw [hall_eq] at hmem'
        obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_ca hupd_ca ℓ' hmem'
        exact ⟨fun h => h₁ ((hc_c.loan_invariants ℓ').2.2.1.mp h),
          fun h => h₂ ((hc_c.loan_invariants ℓ').2.2.2.1.mp h),
          fun h => h₃ ((hc_c.loan_invariants ℓ').2.2.2.2.1.mp h)⟩
      have hfreshSplits_m : ∀ p ∈ splits, Ω_m.FreshLoan p.2 :=
        fun p hp => (hc.loan_invariants p.2).2.1.mpr (hfreshSplits p hp)
      rcases hnoMut with rfl | hnoMut_r
      · obtain ⟨Ω₃_m, hrewSplits_m, hc₃⟩ := hrewSplits.lift_stateCoarsen hc₁
        refine ⟨Ω₃_m.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_k_m] },
          .reborrowSharedLoan hlook_m hpart_m ((hc.loan_invariants ℓ₁).2.1.mpr hfreshLoan)
            ((hc.freshAbsId_iff absId).mpr hfreshAbs) hupd_m
            (fun h => hnoLoanShr ((hc₁.loan_invariants ℓ₀).2.2.1.mp h))
            (.refl Ω₁_m) (Or.inl rfl) (hall_eq ▸ hnodupInner) huniqInner_m
            ((hc.uniqueAbsIn_iff h_loan).mpr huniq) hfreshSplits_m hneSplits hnodupSplits hrewSplits_m,
          hc₃.pushAbs ⟨rfl, rfl, .cons (.borrowShr ℓ₁) (.cons (.loanShr ℓ₀ hck) .nil)⟩⟩
      · obtain ⟨Ω₂_m, hrew_m, hc₂⟩ := hrew.lift_stateCoarsen hc₁
        obtain ⟨Ω₃_m, hrewSplits_m, hc₃⟩ := hrewSplits.lift_stateCoarsen hc₂
        have hnoMut_m : ¬ Ω₂_m.containsBorrowShrRes ℓ₀ → Ω₂_m.FreshLoan ℓ₀ := by
          intro hnb
          exact (hc₂.loan_invariants ℓ₀).2.1.mpr
            (hnoMut_r (fun hb => hnb ((hc₂.loan_invariants ℓ₀).2.2.2.2.2.1.mpr hb)))
        refine ⟨Ω₃_m.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_k_m] },
          .reborrowSharedLoan hlook_m hpart_m ((hc.loan_invariants ℓ₁).2.1.mpr hfreshLoan)
            ((hc.freshAbsId_iff absId).mpr hfreshAbs) hupd_m
            (fun h => hnoLoanShr ((hc₁.loan_invariants ℓ₀).2.2.1.mp h))
            hrew_m (Or.inr hnoMut_m) (hall_eq ▸ hnodupInner) huniqInner_m
            ((hc.uniqueAbsIn_iff h_loan).mpr huniq) hfreshSplits_m hneSplits hnodupSplits hrewSplits_m,
          hc₃.pushAbs ⟨rfl, rfl, .cons (.borrowShr ℓ₁) (.cons (.loanShr ℓ₀ hck) .nil)⟩⟩
  | @absEndSharedLoan _ _ h ℓ _ hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    intro Ω_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | loanShr _ hvc =>
      obtain ⟨Ω'_m, hupd_m, hc'⟩ := hc.update_of_right hupd hvc
      exact ⟨Ω'_m,
        .absEndSharedLoan hinAbs hlook_m
          (fun hb => hnoBor ((hc.loan_invariants ℓ).2.2.2.2.2.1.mp hb))
          hupd_m ((hc'.loan_invariants ℓ).2.1.mpr hfreshLoan)
          ((hc.uniqueAbsIn_iff h).mpr huniq),
        hc'⟩
  | @absEndDupSharedBorrow _ A ℓ pre suf hA hvals hloan huniq =>
    intro Ω_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.findAbs?_of_right hA
    have hr := hcA.vals_rel
    rw [hvals, List.append_assoc] at hr
    obtain ⟨pre_m, mid_suf_m, hAm_eq, hpre, hms⟩ := list_forall₂_append_inv_right hr
    cases hms with
    | cons hbs₁ hms' =>
      cases hbs₁ with
      | borrowShr _ =>
        cases hms' with
        | @cons _ _ suf_m _ hbs₂ hsuf =>
          cases hbs₂ with
          | borrowShr _ =>
            obtain ⟨h_l, v_l, hlook_l⟩ := hloan
            obtain ⟨u_lm, hlook_lm, hulvc⟩ := hc.lookup_of_right hlook_l
            cases hulvc with
            | loanShr _ _ =>
              have huniq_m : Ω_m.UniqueAbsAt A_m.absId := by
                rw [hcA.absId_eq]; exact (hc.uniqueAbsAt_iff _).mpr huniq
              have hvals_m : A_m.vals = pre_m ++ [.borrowShr ℓ, .borrowShr ℓ] ++ suf_m := by
                simpa [List.append_assoc] using hAm_eq
              refine ⟨Ω_m.updateAbsVals A_m.absId (pre_m ++ [.borrowShr ℓ] ++ suf_m),
                .absEndDupSharedBorrow ?_ hvals_m ⟨h_l, _, hlook_lm⟩ huniq_m, ?_⟩
              · rwa [hcA.absId_eq]
              · rw [hcA.absId_eq]
                exact hc.updateAbsVals A.absId ((hpre.append (.cons (.borrowShr ℓ) .nil)).append hsuf)
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    intro Ω_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hloan
    cases huvc with
    | loanShr _ hvc =>
      rename_i v_m
      obtain ⟨v_k_m, v_f_m, hpart_m, hck, hcf⟩ := hpart.lift_valCoarsen Ω_m hvc
      obtain ⟨Ω₁_m, hupd_m, hc₁⟩ := hc.update_of_right hupd (.loanShr ℓ₀ hck)
      obtain ⟨Ω₂_m, hrew_m, hc₂⟩ := hrew.lift_stateCoarsen hc₁
      obtain ⟨Ω₃_m, hrewSplits_m, hc₃⟩ := hrewSplits.lift_stateCoarsen hc₂
      have hall_eq : v_m.allLoansShr = v.allLoansShr := hvc.invariants.2.2.2.2.1
      have huniqInner_m : ∀ Ω_c, Ω_m.update h_loan (.lit .unit) = some Ω_c →
          ∀ ℓ' ∈ v_m.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' := by
        intro Ω_cm hupd_cm ℓ' hmem'
        obtain ⟨Ω_ca, hupd_ca, _⟩ := State.update_lookup_self hloan (.lit .unit)
        have hc_c := hc.update hupd_cm hupd_ca (.lit .unit)
        rw [hall_eq] at hmem'
        obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_ca hupd_ca ℓ' hmem'
        exact ⟨fun h => h₁ ((hc_c.loan_invariants ℓ').2.2.1.mp h),
          fun h => h₂ ((hc_c.loan_invariants ℓ').2.2.2.1.mp h),
          fun h => h₃ ((hc_c.loan_invariants ℓ').2.2.2.2.1.mp h)⟩
      have hfreshSplits_m : ∀ p ∈ splits, Ω_m.FreshLoan p.2 :=
        fun p hp => (hc.loan_invariants p.2).2.1.mpr (hfreshSplits p hp)
      exact ⟨Ω₃_m.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_f_m] },
        .reborrowSharedBorrow hlook_m hpart_m ((hc.loan_invariants ℓ₁).2.1.mpr hfreshLoan)
          ((hc.freshAbsId_iff absId).mpr hfreshAbs) hupd_m hrew_m (hall_eq ▸ hnodupInner) huniqInner_m
          ((hc.uniqueAbsIn_iff h_loan).mpr huniq) hfreshSplits_m hneSplits hnodupSplits hrewSplits_m,
        hc₃.pushAbs ⟨rfl, rfl, .cons (.borrowShr ℓ₀) (.cons (.loanShr ℓ₁ hcf) .nil)⟩⟩
  | @absClearValue _ A v pre suf hA hplain hvals huniq =>
    intro Ω_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.findAbs?_of_right hA
    have hr := hcA.vals_rel
    rw [hvals, List.append_assoc] at hr
    obtain ⟨pre_m, mid_suf_m, hAm_eq, hpre, hms⟩ := list_forall₂_append_inv_right hr
    cases hms with
    | @cons v_m _ suf_m _ hvc hsuf =>
      have huniq_m : Ω_m.UniqueAbsAt A_m.absId := by
        rw [hcA.absId_eq]; exact (hc.uniqueAbsAt_iff _).mpr huniq
      have hvals_m : A_m.vals = pre_m ++ [v_m] ++ suf_m := by
        simpa [List.append_assoc] using hAm_eq
      refine ⟨Ω_m.updateAbsVals A_m.absId (pre_m ++ suf_m),
        .absClearValue ?_ (hvc.invariants.2.1.trans hplain) hvals_m huniq_m, ?_⟩
      · rwa [hcA.absId_eq]
      · rw [hcA.absId_eq]; exact hc.updateAbsVals A.absId (hpre.append hsuf)
  | @absDeconstructPair _ A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    intro Ω_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.findAbs?_of_right hA
    have hr := hcA.vals_rel
    rw [hvals, List.append_assoc] at hr
    obtain ⟨pre_m, mid_suf_m, hAm_eq, hpre, hms⟩ := list_forall₂_append_inv_right hr
    cases hms with
    | @cons _ _ suf_m _ hpvc hsuf =>
      cases hpvc with
      | @pair v₀_m _ v₁_m _ hvc₀ hvc₁ =>
        have huniq_m : Ω_m.UniqueAbsAt A_m.absId := by
          rw [hcA.absId_eq]; exact (hc.uniqueAbsAt_iff _).mpr huniq
        have hvals_m : A_m.vals = pre_m ++ [.pair v₀_m v₁_m] ++ suf_m := by
          simpa [List.append_assoc] using hAm_eq
        refine ⟨Ω_m.updateAbsVals A_m.absId (pre_m ++ [v₀_m, v₁_m] ++ suf_m),
          .absDeconstructPair ?_ hvals_m (hvc₀.invariants.2.2.1.trans hplain₀) (hvc₁.invariants.2.2.1.trans hplain₁) huniq_m,
          ?_⟩
        · rwa [hcA.absId_eq]
        · rw [hcA.absId_eq]
          exact hc.updateAbsVals A.absId ((hpre.append (.cons hvc₀ (.cons hvc₁ .nil))).append hsuf)
  | @absDeconstructSum _ A w v τ pre suf hA hw hvals hplain huniq =>
    intro Ω_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.findAbs?_of_right hA
    have hr := hcA.vals_rel
    rw [hvals, List.append_assoc] at hr
    obtain ⟨pre_m, mid_suf_m, hAm_eq, hpre, hms⟩ := list_forall₂_append_inv_right hr
    cases hms with
    | @cons _ _ suf_m _ hwvc hsuf =>
      have huniq_m : Ω_m.UniqueAbsAt A_m.absId := by
        rw [hcA.absId_eq]; exact (hc.uniqueAbsAt_iff _).mpr huniq
      rcases hw with rfl | rfl
      · cases hwvc with
        | @left v_m _ _ hvc =>
          have hvals_m : A_m.vals = pre_m ++ [.left v_m τ] ++ suf_m := by
            simpa [List.append_assoc] using hAm_eq
          refine ⟨Ω_m.updateAbsVals A_m.absId (pre_m ++ [v_m] ++ suf_m),
            .absDeconstructSum ?_ (Or.inl rfl) hvals_m (hvc.invariants.2.2.1.trans hplain) huniq_m, ?_⟩
          · rwa [hcA.absId_eq]
          · rw [hcA.absId_eq]
            exact hc.updateAbsVals A.absId ((hpre.append (.cons hvc .nil)).append hsuf)
      · cases hwvc with
        | @right v_m _ _ hvc =>
          have hvals_m : A_m.vals = pre_m ++ [.right v_m τ] ++ suf_m := by
            simpa [List.append_assoc] using hAm_eq
          refine ⟨Ω_m.updateAbsVals A_m.absId (pre_m ++ [v_m] ++ suf_m),
            .absDeconstructSum ?_ (Or.inr rfl) hvals_m (hvc.invariants.2.2.1.trans hplain) huniq_m, ?_⟩
          · rwa [hcA.absId_eq]
          · rw [hcA.absId_eq]
            exact hc.updateAbsVals A.absId ((hpre.append (.cons hvc .nil)).append hsuf)
  | @anonValue _ u v hfreshAnon hclear =>
    intro Ω_m hc
    exact ⟨Ω_m.set (.unnamed u) v,
      .anonValue ((hc.none_iff _).mpr hfreshAnon) hclear,
      hc.set (.unnamed u) (ValCoarsen.refl_of_isSymFree (Val.isSymFree_of_isAnonClearable hclear))⟩
  | @absPerm _ A vals' hA hperm huniq =>
    intro Ω_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.findAbs?_of_right hA
    obtain ⟨vals'_m, hperm_m, hvals'⟩ := list_forall₂_perm_of_right hcA.vals_rel hperm
    have huniq_m : Ω_m.UniqueAbsAt A_m.absId := by
      rw [hcA.absId_eq]; exact (hc.uniqueAbsAt_iff _).mpr huniq
    refine ⟨Ω_m.updateAbsVals A_m.absId vals'_m, .absPerm ?_ hperm_m huniq_m, ?_⟩
    · rwa [hcA.absId_eq]
    · rw [hcA.absId_eq]; exact hc.updateAbsVals A.absId hvals'
  | @substLoan _ ℓ_new ℓ_old hfresh hvalid =>
    intro Ω_m hc
    exact ⟨Ω_m.substLoan ℓ_new ℓ_old,
      .substLoan ((hc.loan_invariants ℓ_new).2.1.mpr hfresh) ((hc.loan_invariants ℓ_old).2.2.2.2.2.2.2.mpr hvalid),
      hc.substLoan ℓ_new ℓ_old⟩

private theorem State.freshSym_of_update_zero {Ω Ω' : State} {h : Hole} {u w : Val} {σ : SymId}
    (hu : Ω.AllUniqueAbs)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (hfresh : Ω.FreshSym σ)
    (hw : w.countSym σ = 0) :
    Ω'.FreshSym σ := by
  obtain ⟨hid_z, habs_z⟩ := (State.freshSym_iff_total_counts_zero Ω σ).mp hfresh
  rw [State.freshSym_iff_total_counts_zero]
  rcases hroot : h.root with id₀ | ⟨absId₀, idx₀⟩
  · obtain ⟨habs_eq, hne_id, htot_id, _⟩ := State.update_id_symCounts hroot hlook hupd σ
    refine ⟨fun id => ?_, by simpa [State.absCountSym, habs_eq] using habs_z⟩
    by_cases hEq : id = id₀
    · subst id; have hz := hid_z id₀; omega
    · simpa [State.idTotalSymCount, hne_id id hEq] using hid_z id
  · obtain ⟨henv, habs_tot⟩ := State.update_abs_symCounts hroot (hu.uniqueAbsIn h) hlook hupd σ
    exact ⟨fun id => by simpa [State.idTotalSymCount, henv id] using hid_z id, by omega⟩

private theorem StateRel.of_valCoarsen_at_hole {v_m v' : Val}
    (hvc : ValCoarsen v_m v') :
    ∀ {Ω Ω' : State} {h : Hole},
      Ω.AllUniqueAbs →
      Ω.lookup h = some v_m →
      Ω.update h v' = some Ω' →
      (∀ σ, v'.countSym σ ≤ 1) →
      (∀ σ, 1 ≤ v'.countSym σ → Ω.FreshSym σ) →
      StateRel Ω Ω' := by
  induction hvc with
  | @toSym v_m σ τ hplain _ hsize hty =>
    intro Ω Ω' h hu hlook hupd _ hf
    have hfs : Ω.FreshSym σ := hf σ (by simp [Val.countSym])
    exact .toSymbolic hlook hplain hfs hupd hsize hty (hu.uniqueAbsIn h)
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ | borrowRes _ =>
    intro Ω Ω' h hu hlook hupd _ _
    have hself := State.update_self_of_lookup_uniqueAbsIn (hu.uniqueAbsIn h) hlook
    rw [hself] at hupd; injection hupd with hEq; exact hEq ▸ .refl Ω
  | left τ₁ _ ih =>
    intro Ω Ω' h hu hlook hupd hcnt hf
    exact ih hu (h := .step h .left)
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
      (fun σ => by simpa [Val.countSym] using hcnt σ)
      (fun σ hp => hf σ (by simpa [Val.countSym] using hp))
  | right τ₀ _ ih =>
    intro Ω Ω' h hu hlook hupd hcnt hf
    exact ih hu (h := .step h .right)
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
      (fun σ => by simpa [Val.countSym] using hcnt σ)
      (fun σ hp => hf σ (by simpa [Val.countSym] using hp))
  | borrowMut ℓ _ ih =>
    intro Ω Ω' h hu hlook hupd hcnt hf
    exact ih hu (h := .step h .borrowMut)
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
      (fun σ => by simpa [Val.countSym] using hcnt σ)
      (fun σ hp => hf σ (by simpa [Val.countSym] using hp))
  | loanShr ℓ _ ih =>
    intro Ω Ω' h hu hlook hupd hcnt hf
    exact ih hu (h := .step h .loanShr)
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
      (fun σ => by simpa [Val.countSym] using hcnt σ)
      (fun σ hp => hf σ (by simpa [Val.countSym] using hp))
  | @pair a_m a' b_m b' _ hb iha ihb =>
    intro Ω Ω' h hu hlook hupd hcnt hf
    obtain ⟨Ω₁, hupd₁, hlook₁⟩ := State.update_lookup_self hlook (.pair a' b_m)
    have hr₁ : StateRel Ω Ω₁ := iha hu (h := .step h .fst)
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd₁])
      (fun σ => by have := hcnt σ; simp only [Val.countSym] at this; omega)
      (fun σ hp => hf σ (by simp only [Val.countSym]; omega))
    have hu₁ : Ω₁.AllUniqueAbs := hu.of_update hupd₁
    have hupd₂ : Ω₁.update (.step h .snd) b' = some Ω' := by
      simp only [State.update, hlook₁]
      rw [State.update_idem hupd₁ (.pair a' b')]
      exact hupd
    have hr₂ : StateRel Ω₁ Ω' := ihb hu₁ (h := .step h .snd)
      (by simp [State.lookup, hlook₁])
      hupd₂
      (fun σ => by have := hcnt σ; simp only [Val.countSym] at this; omega)
      (fun σ hp => by
        have hle := hcnt σ
        simp only [Val.countSym] at hle
        have haz : a'.countSym σ = 0 := by omega
        have hbz : b_m.countSym σ = 0 :=
          Val.totalSymCount_eq_zero_of_isSymFree hb.isSymFree_left σ
        have hfs : Ω.FreshSym σ := hf σ (by simp only [Val.countSym]; omega)
        exact State.freshSym_of_update_zero hu hlook hupd₁ hfs
          (by simp [Val.countSym, haz, hbz]))
    exact .trans hr₁ hr₂

private theorem StateCoarsen.absTotalSymCount_left_zero {Ω_m Ω_a : State}
    (hc : StateCoarsen Ω_m Ω_a) (σ : SymId) :
    Ω_m.absCountSym σ = 0 := by
  rcases Ω_m with ⟨_, abs_m⟩; rcases Ω_a with ⟨_, abs_a⟩
  have habs : List.Forall₂ AbsCoarsen abs_m abs_a := hc.abs_rel
  clear hc
  simp only [State.absCountSym]
  induction habs with
  | nil => rfl
  | @cons B_m B_a _ _ hB _ ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_zero]
    have hvr := hB.vals_rel
    clear hB ih
    rcases B_m with ⟨_, _, vm⟩; rcases B_a with ⟨_, _, va⟩
    simp only [RegionAbs.countSym] at hvr ⊢
    induction hvr with
    | nil => rfl
    | cons hr _ ihv =>
      simp [Val.totalSymCount_eq_zero_of_isSymFree hr.isSymFree_left σ, ihv]

private theorem StateRel.of_stateCoarsen_env {Ω_mid Ω' : State}
    (hc : StateCoarsen Ω_mid Ω')
    (hu_mid : Ω_mid.AllUniqueAbs)
    (hg' : GlobalSymUnique Ω') :
    StateRel Ω_mid { env := Ω'.env, abs := Ω_mid.abs } := by
  let Ω_env : State := { env := Ω'.env, abs := Ω_mid.abs }
  let ks : List Ident := (Iris.Std.FiniteMap.toList (M := StateF) Ω_mid.env).map Prod.fst
  have hmain : ∀ (l : List Ident) (Ω : State),
      Ω.abs = Ω_mid.abs →
      (∀ id, Ω id = Ω_mid id ∨ Ω id = Ω' id) →
      (∀ id, id ∉ l → Ω id = Ω' id) →
      StateRel Ω Ω_env := by
    intro l
    induction l with
    | nil =>
      intro Ω habs _ hdone
      have heq : Ω = Ω_env := State.ext (fun id => hdone id (by simp)) habs
      exact heq ▸ .refl Ω
    | cons k tl ih =>
      intro Ω habs hchoice hdone
      by_cases hk : Ω k = Ω' k
      · refine ih Ω habs hchoice (fun id hnotMem => ?_)
        by_cases hEq : id = k
        · subst id; exact hk
        · exact hdone id (by simp [List.mem_cons, hEq, hnotMem])
      · have hΩk_mid : Ω k = Ω_mid k := by
          rcases hchoice k with h | h
          · exact h
          · exact False.elim (hk h)
        cases hmid_k : Ω_mid k with
        | none =>
          have h'k : Ω' k = none := (hc.none_iff k).mp hmid_k
          rw [hmid_k] at hΩk_mid
          exact False.elim (hk (hΩk_mid.trans h'k.symm))
        | some v_m =>
          obtain ⟨v', h'k, hvc⟩ := hc.get_of_left hmid_k
          have hΩk : Ω k = some v_m := hΩk_mid.trans hmid_k
          have hu_Ω : Ω.AllUniqueAbs := by
            unfold State.AllUniqueAbs at hu_mid ⊢
            rwa [habs]
          have hr₁ : StateRel Ω (Ω.set k v') :=
            StateRel.of_valCoarsen_at_hole hvc (h := .id k) hu_Ω hΩk rfl
              (fun σ => by
                have hle := (hg' σ).1 k
                simpa [State.idTotalSymCount, h'k] using hle)
              (fun σ hpos => by
                rw [State.freshSym_iff_total_counts_zero]
                have habs_z : Ω.absCountSym σ = 0 := by
                  simpa [State.absCountSym, habs] using hc.absTotalSymCount_left_zero σ
                refine ⟨fun id => ?_, habs_z⟩
                by_cases hEq : id = k
                · subst id
                  simp [State.idTotalSymCount, hΩk,
                    Val.totalSymCount_eq_zero_of_isSymFree hvc.isSymFree_left σ]
                · rcases hchoice id with hid_m | hid_'
                  · simp only [State.idTotalSymCount, hid_m]
                    cases hm : Ω_mid id with
                    | none => rfl
                    | some um =>
                      obtain ⟨_, _, um_vc⟩ := hc.get_of_left hm
                      exact Val.totalSymCount_eq_zero_of_isSymFree um_vc.isSymFree_left σ
                  · have hk_pos : 1 ≤ Ω'.idTotalSymCount k σ := by
                      simpa [State.idTotalSymCount, h'k] using hpos
                    rcases (hg' σ).2.1 id k hEq with hz | hz
                    · simpa [State.idTotalSymCount, hid_'] using hz
                    · omega)
          have hr₂ : StateRel (Ω.set k v') Ω_env := by
            refine ih (Ω.set k v') habs (fun id => ?_) (fun id hnotMem => ?_)
            · by_cases hEq : id = k
              · subst id; right; simp [h'k]
              · rw [State.set_ne _ _ hEq]; exact hchoice id
            · by_cases hEq : id = k
              · subst id; simp [h'k]
              · rw [State.set_ne _ _ hEq]
                exact hdone id (by simp [List.mem_cons, hEq, hnotMem])
          exact .trans hr₁ hr₂
  refine hmain ks Ω_mid rfl (fun _ => Or.inl rfl) (fun id hnotMem => ?_)
  cases hm : Ω_mid id with
  | none => exact ((hc.none_iff id).mp hm).symm
  | some vm =>
    have hmem_pair : (id, vm) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω_mid.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mpr hm
    exact False.elim (hnotMem (List.mem_map_of_mem (f := Prod.fst) hmem_pair))

private theorem list_getElem?_append_middle {α : Type _} (xs : List α) (y : α) (ys : List α) :
    (xs ++ y :: ys)[xs.length]? = some y := by
  simp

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

private theorem State.allUniqueAbs_of_map_absId_eq {Ω₁ Ω₂ : State}
    (hu₂ : Ω₂.AllUniqueAbs)
    (heq : Ω₁.abs.map RegionAbs.absId = Ω₂.abs.map RegionAbs.absId) :
    Ω₁.AllUniqueAbs := by
  unfold State.AllUniqueAbs at hu₂ ⊢
  rwa [heq]

private theorem forall₂_valCoarsen_left_sum_zero {vs_m vs' : List Val}
    (h : List.Forall₂ ValCoarsen vs_m vs') (σ : SymId) :
    (vs_m.map (Val.countSym σ)).sum = 0 := by
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    simp [Val.totalSymCount_eq_zero_of_isSymFree hr.isSymFree_left σ, ih]

private theorem forall₂_absCoarsen_left_sum_zero {as_m as' : List RegionAbs}
    (h : List.Forall₂ AbsCoarsen as_m as') (σ : SymId) :
    (as_m.map (RegionAbs.countSym σ)).sum = 0 := by
  induction h with
  | nil => rfl
  | @cons B_m B_a _ _ hB _ ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_zero, RegionAbs.countSym]
    exact forall₂_valCoarsen_left_sum_zero hB.vals_rel σ

private theorem StateRel.of_stateCoarsen_abs_vals
    (env' : Env) (pre' rest_m rest' : List RegionAbs)
    (absId : AbsId) (regions : List RegionVar)
    (hrest : List.Forall₂ AbsCoarsen rest_m rest')
    (hu' : State.AllUniqueAbs { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := [] } :: rest' })
    {vals_todo_m vals_todo' : List Val}
    (hvals : List.Forall₂ ValCoarsen vals_todo_m vals_todo') :
    ∀ (vals_done' : List Val),
      GlobalSymUnique { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := vals_done' ++ vals_todo' } :: rest' } →
      StateRel
        { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := vals_done' ++ vals_todo_m } :: rest_m }
        { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := vals_done' ++ vals_todo' } :: rest_m } := by
  induction hvals with
  | nil =>
    intro vals_done' _
    exact .refl _
  | @cons v_m v' vtl_m vtl' hvc hvtl ih =>
    intro vals_done' hg_full
    let A_before : RegionAbs := { absId := absId, regions := regions, vals := vals_done' ++ v_m :: vtl_m }
    let A_after  : RegionAbs := { absId := absId, regions := regions, vals := vals_done' ++ v' :: vtl_m }
    let Ω_before : State := { env := env', abs := pre' ++ A_before :: rest_m }
    let Ω_after  : State := { env := env', abs := pre' ++ A_after :: rest_m }
    have hmap_rest : rest_m.map RegionAbs.absId = rest'.map RegionAbs.absId := by
      clear ih hg_full hu'
      induction hrest with
      | nil => rfl
      | cons hB _ ihr => simp [hB.absId_eq, ihr]
    have hu_before : Ω_before.AllUniqueAbs := by
      refine State.allUniqueAbs_of_map_absId_eq hu' ?_
      simp [Ω_before, A_before, List.map_append, hmap_rest]
    have huniq_abs : Ω_before.UniqueAbsAt absId := hu_before.uniqueAbsAt absId
    simp only [State.UniqueAbsAt, Ω_before, A_before, List.countP_append, List.countP_cons,
      beq_self_eq_true, ↓reduceIte] at huniq_abs
    have hpre_z : pre'.countP (fun B => B.absId == absId) = 0 := by omega
    have hrest_z : rest_m.countP (fun B => B.absId == absId) = 0 := by omega
    have hfind_before : Ω_before.findAbs? absId = some A_before := by
      simp only [State.findAbs?, Ω_before, List.find?_append,
        list_find?_eq_none_of_countP_zero _ hpre_z, Option.none_or, List.find?_cons]
      simp [A_before]
    let idx := vals_done'.length
    have hget_idx : A_before.vals[idx]? = some v_m :=
      list_getElem?_append_middle vals_done' v_m vtl_m
    have hlt_idx : idx < A_before.vals.length := (List.getElem?_eq_some_iff.mp hget_idx).1
    have hlook_before : Ω_before.lookup (.abs absId idx) = some v_m := by
      simp [State.lookup, hfind_before, hget_idx]
    have hupd_before : Ω_before.update (.abs absId idx) v' = some Ω_after := by
      simp only [State.update, hfind_before, hlt_idx, ↓reduceIte, Option.some.injEq]
      simp only [State.updateAbsVals, Ω_before, Ω_after, State.mk.injEq, true_and,
        List.map_append, List.map_cons, list_map_ite_eq_self_of_countP_zero hpre_z,
        list_map_ite_eq_self_of_countP_zero hrest_z]
      simp [A_before, A_after, idx]
    have hvtl_m_z : ∀ σ, (vtl_m.map (Val.countSym σ)).sum = 0 :=
      forall₂_valCoarsen_left_sum_zero hvtl
    have hrest_m_z : ∀ σ, (rest_m.map (RegionAbs.countSym σ)).sum = 0 :=
      forall₂_absCoarsen_left_sum_zero hrest
    have hr₁ : StateRel Ω_before Ω_after := by
      refine StateRel.of_valCoarsen_at_hole hvc hu_before hlook_before hupd_before
        (fun σ => ?_) (fun σ hpos => ?_)
      · have habs_le := (hg_full σ).2.2.1
        simp only [State.absCountSym, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, RegionAbs.countSym] at habs_le
        omega
      · obtain ⟨_, _, habs_le, hid_or_abs⟩ := hg_full σ
        simp only [State.absCountSym, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, RegionAbs.countSym] at habs_le hid_or_abs
        rw [State.freshSym_iff_total_counts_zero]
        refine ⟨fun id => ?_, ?_⟩
        · rcases hid_or_abs id with hz | hz
          · exact hz
          · omega
        · simp only [State.absCountSym, Ω_before, A_before, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons, RegionAbs.countSym,
            Val.totalSymCount_eq_zero_of_isSymFree hvc.isSymFree_left σ,
            hvtl_m_z σ, hrest_m_z σ]
          omega
    have hg_next : GlobalSymUnique
        { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := (vals_done' ++ [v']) ++ vtl' } :: rest' } := by
      simpa [List.append_assoc] using hg_full
    have hr₂ := ih (vals_done' ++ [v']) hg_next
    have hr₂' : StateRel Ω_after
        { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := vals_done' ++ v' :: vtl' } :: rest_m } := by
      simpa [Ω_after, A_after, List.append_assoc] using hr₂
    exact .trans hr₁ hr₂'

private theorem StateRel.of_stateCoarsen_abs
    (env' : Env) {todo_m todo' : List RegionAbs}
    (habs : List.Forall₂ AbsCoarsen todo_m todo') :
    ∀ (pre' : List RegionAbs),
      State.AllUniqueAbs { env := env', abs := pre' ++ todo' } →
      GlobalSymUnique { env := env', abs := pre' ++ todo' } →
      StateRel { env := env', abs := pre' ++ todo_m } { env := env', abs := pre' ++ todo' } := by
  induction habs with
  | nil =>
    intro pre' _ _
    exact .refl _
  | @cons A_m A' rest_m rest' hA hrest ih =>
    intro pre' hu' hg'
    rcases A_m with ⟨absId_m, regions_m, vals_m⟩
    rcases A' with ⟨absId', regions', vals'⟩
    have hid_eq : absId_m = absId' := hA.absId_eq
    have hreg_eq : regions_m = regions' := hA.regions_eq
    have hvals_rel : List.Forall₂ ValCoarsen vals_m vals' := hA.vals_rel
    subst hid_eq hreg_eq
    have hu_empty : State.AllUniqueAbs
        { env := env', abs := pre' ++ { absId := absId_m, regions := regions_m, vals := [] } :: rest' } := by
      refine State.allUniqueAbs_of_map_absId_eq hu' ?_
      simp [List.map_append]
    have hr₁ : StateRel
        { env := env', abs := pre' ++ { absId := absId_m, regions := regions_m, vals := vals_m } :: rest_m }
        { env := env', abs := pre' ++ { absId := absId_m, regions := regions_m, vals := vals' } :: rest_m } :=
      StateRel.of_stateCoarsen_abs_vals env' pre' rest_m rest' absId_m regions_m hrest hu_empty hvals_rel [] hg'
    have hu_next : State.AllUniqueAbs
        { env := env', abs := (pre' ++ [{ absId := absId_m, regions := regions_m, vals := vals' }]) ++ rest' } := by
      simpa [List.append_assoc] using hu'
    have hg_next : GlobalSymUnique
        { env := env', abs := (pre' ++ [{ absId := absId_m, regions := regions_m, vals := vals' }]) ++ rest' } := by
      simpa [List.append_assoc] using hg'
    have hr₂ := ih (pre' ++ [{ absId := absId_m, regions := regions_m, vals := vals' }]) hu_next hg_next
    have hr₂' : StateRel
        { env := env', abs := pre' ++ { absId := absId_m, regions := regions_m, vals := vals' } :: rest_m }
        { env := env', abs := pre' ++ { absId := absId_m, regions := regions_m, vals := vals' } :: rest' } := by
      simpa [List.append_assoc] using hr₂
    exact .trans hr₁ hr₂'

private theorem StateRel.of_stateCoarsen {Ω_mid Ω' : State}
    (hc : StateCoarsen Ω_mid Ω')
    (hu_mid : Ω_mid.AllUniqueAbs)
    (hg' : GlobalSymUnique Ω') :
    StateRel Ω_mid Ω' := by
  have hr_env : StateRel Ω_mid { env := Ω'.env, abs := Ω_mid.abs } :=
    StateRel.of_stateCoarsen_env hc hu_mid hg'
  have hu' : Ω'.AllUniqueAbs :=
    State.allUniqueAbs_of_map_absId_eq hu_mid hc.map_absId_eq.symm
  rcases Ω' with ⟨env', abs'⟩
  have hr_abs : StateRel { env := env', abs := Ω_mid.abs } { env := env', abs := abs' } :=
    StateRel.of_stateCoarsen_abs env' hc.abs_rel [] hu' hg'
  exact .trans hr_env hr_abs

private theorem ResolvePlace.lift_stateCoarsen {Ω_m Ω_a : State}
    (hc : StateCoarsen Ω_m Ω_a)
    {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω_a k p h) :
    ResolvePlace Ω_m k p h := by
  refine @ResolvePlace.rec Ω_a
    (fun k p h _ => ResolvePlace Ω_m k p h)
    (fun k p h _ => ResolvePlaceIn Ω_m k p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom
    have hdom_m : Ω_m.inDom x := by
      simp only [State.inDom, Option.isSome_iff_ne_none, Ne, hc.none_iff (.var x)] at hdom ⊢
      exact hdom
    exact .base hdom_m
  · intro k p h₀ v₀ v₁ _ hlook ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | pair _ _ => exact .projPairFst ih hlook_m
  · intro k p h₀ v₀ v₁ _ hlook hfst ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | pair ha _ => exact .projPairSnd ih hlook_m (ha.sizeof_eq.trans hfst)
  · intro k p h₀ v₀ τ₁ _ hlook ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | left _ _ => exact .projSumLeft ih hlook_m
  · intro k p h₀ v₀ τ₀ _ hlook ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | right _ _ => exact .projSumRight ih hlook_m
  · intro k p h₀ ℓ v₀ hk _ hlook ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | borrowMut _ _ => exact .derefMutBorrow hk ih hlook_m
  · intro p h₀ h_loan ℓ v₀ _ hlook hloan ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | borrowShr _ =>
      obtain ⟨ul_m, hloan_m, hulvc⟩ := hc.lookup_of_right hloan
      cases hulvc with
      | loanShr _ _ => exact .derefSharedBorrow ih hlook_m hloan_m
  · intro k p h₀ _ ih
    exact .sub ih
  · intro p h₀ ℓ v₀ _ hlook ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | loanShr _ _ => exact .sharedLoan ih hlook_m

private theorem Val.stripLoans_eq_self_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.stripLoans = v := by
  cases v <;> simp_all [Val.isPlainVal, Val.stripLoans]

private theorem ValCoarsen.stripLoans_hole_of_sym {Ω_mid Ω_r : State}
    {h : Hole} {u_mid u_r : Val} {σ : SymId} {τ : Ty}
    (hlook_mid : Ω_mid.lookup h = some u_mid)
    (hlook_r : Ω_r.lookup h = some u_r)
    (hvc : ValCoarsen u_mid u_r)
    (hsym : u_r.stripLoans = .sym σ τ) :
    ∃ h_sym : Hole,
      Ω_mid.lookup h_sym = some u_mid.stripLoans ∧
      Ω_r.lookup h_sym = some (.sym σ τ) ∧
      u_mid.stripLoans.isPlainVal = Bool.true ∧
      u_mid.stripLoans.isSymFree = Bool.true ∧
      u_mid.stripLoans.ty = τ := by
  induction u_r generalizing h u_mid with
  | loanShr ℓ u'_r ih =>
    simp only [Val.stripLoans] at hsym
    cases hvc with
    | @loanShr _ u'_mid _ hvc' =>
      simp only [Val.stripLoans]
      exact ih (h := .step h .loanShr)
        (by simp [State.lookup, hlook_mid])
        (by simp [State.lookup, hlook_r])
        hvc' hsym
  | sym σ' τ' =>
    simp only [Val.stripLoans, Val.sym.injEq] at hsym
    rcases hsym with ⟨rfl, rfl⟩
    cases hvc with
    | toSym hplain hsf _ hty =>
      have hstrip := Val.stripLoans_eq_self_of_isPlainVal hplain
      rw [hstrip]
      exact ⟨h, hlook_mid, hlook_r, hplain, hsf, hty⟩
  | lit _ | left _ _ | right _ _ | pair _ _ | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.stripLoans] at hsym

private theorem Val.sum_inv_of_plain_symFree {u : Val} {τ₀ τ₁ : Ty}
    (hplain : u.isPlainVal = Bool.true)
    (hsf : u.isSymFree = Bool.true)
    (hty : u.ty = .sum τ₀ τ₁) :
    (∃ u₀, u = .left u₀ τ₁ ∧ u₀.isPlainVal = Bool.true ∧ u₀.isSymFree = Bool.true ∧
      u₀.sizeof = τ₀.sizeof ∧ u₀.ty = τ₀) ∨
    (∃ u₁, u = .right u₁ τ₀ ∧ u₁.isPlainVal = Bool.true ∧ u₁.isSymFree = Bool.true ∧
      u₁.sizeof = τ₁.sizeof ∧ u₁.ty = τ₁) := by
  cases u with
  | lit l => cases l <;> simp [Val.ty] at hty
  | left u₀ τ₁' =>
    simp only [Val.ty, Ty.sum.injEq] at hty
    rcases hty with ⟨hu₀_ty, rfl⟩
    exact Or.inl ⟨u₀, rfl, hplain, hsf, by rw [← u₀.sizeof_ty, hu₀_ty], hu₀_ty⟩
  | right u₁ τ₀' =>
    simp only [Val.ty, Ty.sum.injEq] at hty
    rcases hty with ⟨rfl, hu₁_ty⟩
    exact Or.inr ⟨u₁, rfl, hplain, hsf, by rw [← u₁.sizeof_ty, hu₁_ty], hu₁_ty⟩
  | pair _ _ => simp [Val.ty] at hty
  | sym _ _ => simp [Val.isSymFree] at hsf
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

private theorem StateCoarsen.stateRel_substSym_at_hole
    {Ω_mid Ω_r : State} {h_sym : Hole} {σ σ_new : SymId} {τ : Ty} {w_mid w_sym : Val}
    (hc : StateCoarsen Ω_mid Ω_r)
    (hu_mid : Ω_mid.AllUniqueAbs)
    (hu_r : Ω_r.AllUniqueAbs)
    (hg_r : GlobalSymUnique Ω_r)
    (hlook_mid : Ω_mid.lookup h_sym = some w_mid)
    (hlook_r : Ω_r.lookup h_sym = some (.sym σ τ))
    (hfresh_new : Ω_r.FreshSym σ_new)
    (hw_vc : ValCoarsen w_mid w_sym)
    (hw_size : w_sym.sizeof = τ.sizeof)
    (hw_cnt₀ : w_sym.countSym σ_new ≤ 1)
    (hw_cnt_ne : ∀ σ', σ' ≠ σ_new → w_sym.countSym σ' = 0) :
    StateRel Ω_mid (Ω_r.substSym σ w_sym) := by
  obtain ⟨Ω_clean, hupd_clean, _⟩ := State.update_lookup_self hlook_r (.lit .unit)
  have hclean_fresh : Ω_clean.FreshSym σ := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hg_r σ
    rw [State.freshSym_iff_total_counts_zero]
    rcases hroot : h_sym.root with id₀ | ⟨absId₀, idx₀⟩
    · obtain ⟨habs_eq, hne_id, htot_id, _⟩ := State.update_id_symCounts hroot hlook_r hupd_clean σ
      simp only [Val.countSym, beq_self_eq_true, ↓reduceIte] at htot_id
      have hid₀_le₁ := h₁ id₀
      have hid₀_eq₁ : Ω_r.idTotalSymCount id₀ σ = 1 := by omega
      have hclean_id₀ : Ω_clean.idTotalSymCount id₀ σ = 0 := by omega
      refine ⟨fun id => ?_, ?_⟩
      · by_cases hEq : id = id₀
        · subst id; exact hclean_id₀
        · rcases h₂ id id₀ hEq with hz | hz
          · simpa [State.idTotalSymCount, hne_id id hEq] using hz
          · omega
      · rcases h₄ id₀ with hz | hz
        · omega
        · simpa [State.absCountSym, habs_eq] using hz
    · obtain ⟨henv, habs_tot⟩ := State.update_abs_symCounts hroot (hu_r.uniqueAbsIn h_sym) hlook_r hupd_clean σ
      simp only [Val.countSym, beq_self_eq_true, ↓reduceIte] at habs_tot
      have habs_eq₁ : Ω_r.absCountSym σ = 1 := by omega
      refine ⟨fun id => ?_, by omega⟩
      rcases h₄ id with hz | hz
      · simpa [State.idTotalSymCount, henv id] using hz
      · omega
  have hclean_to_r : Ω_clean.update h_sym (.sym σ τ) = some Ω_r := by
    rw [State.update_idem hupd_clean (.sym σ τ)]
    exact State.update_self_of_lookup_uniqueAbsIn (hu_r.uniqueAbsIn h_sym) hlook_r
  have hupd_subst : Ω_r.update h_sym w_sym = some (Ω_r.substSym σ w_sym) := by
    rw [← State.update_idem hupd_clean w_sym]
    exact State.substSym_of_update_sym hclean_fresh hclean_to_r hw_size
  have hupd_mid : Ω_mid.update h_sym w_mid = some Ω_mid :=
    State.update_self_of_lookup_uniqueAbsIn (hu_mid.uniqueAbsIn h_sym) hlook_mid
  have hc_subst : StateCoarsen Ω_mid (Ω_r.substSym σ w_sym) :=
    hc.update hupd_mid hupd_subst hw_vc
  have hg_subst : GlobalSymUnique (Ω_r.substSym σ w_sym) :=
    GlobalSymUnique.of_single_update_freshSym hg_r (hu_r.uniqueAbsIn h_sym)
      hlook_r hupd_subst hfresh_new hw_cnt₀
      (fun σ' hne => by rw [hw_cnt_ne σ' hne]; omega)
  exact StateRel.of_stateCoarsen hc_subst hu_mid hg_subst

private theorem matchSymbolic_preserves (hrval : RvalEdgeCaseHyp)
    {Ω_l Ω_r : State} {p : Place} {v_r : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
    (hΩ_l : Ω_l.isConcrete)
    (hΩ_wf : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hread : ReadPlace Ω_r .imm p v_r)
    (hsym : v_r.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hfresh₀ : Ω_r.FreshSym σ₀)
    (hfresh₁ : Ω_r.FreshSym σ₁) :
    ∃ Ω₁_l v_l,
      ReorgStar .llbcPlus Ω_l Ω₁_l ∧
      ReadPlace Ω₁_l .imm p v_l ∧
      ((MatchBranch v_l s₀ s₁ s₀ ∧ StateRel Ω₁_l (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁))) ∨
       (MatchBranch v_l s₀ s₁ s₁ ∧ StateRel Ω₁_l (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)))) := by
  have hu_l : Ω_l.AllUniqueAbs := State.AllUniqueAbs.of_isConcrete hΩ_l
  have hg_l : GlobalSymUnique Ω_l := GlobalSymUnique.of_isConcrete hΩ_l
  have hu_r : Ω_r.AllUniqueAbs := hu_l.of_stateRel hrel
  have hg_r : GlobalSymUnique Ω_r := GlobalSymUnique.of_stateRel hrel hu_l hg_l
  obtain ⟨Ω_mid, hrel_mid, hc_mid⟩ :=
    hrel.factor_stateCoarsen (StateCoarsen.refl_of_isConcrete hΩ_l)
  have hu_mid : Ω_mid.AllUniqueAbs := hu_l.of_stateRel hrel_mid
  cases hread with
  | @mk h_read hres_r hlook_r hsize_r =>
    have hres_mid : ResolvePlace Ω_mid .imm p h_read :=
      ResolvePlace.lift_stateCoarsen hc_mid hres_r
    obtain ⟨v_mid, hlook_mid, hvc_read⟩ := hc_mid.lookup_of_right hlook_r
    have hread_mid : ReadPlace Ω_mid .imm p v_mid :=
      .mk hres_mid hlook_mid (hvc_read.sizeof_eq.trans hsize_r)
    obtain ⟨h_sym, hlook_sym_mid, hlook_sym_r, hplain_s, hsf_s, hty_s⟩ :=
      ValCoarsen.stripLoans_hole_of_sym hlook_mid hlook_r hvc_read hsym
    rcases Val.sum_inv_of_plain_symFree hplain_s hsf_s hty_s with
      ⟨u₀, hstrip_eq, hu₀_plain, hu₀_sf, hu₀_size, hu₀_ty⟩ |
      ⟨u₁, hstrip_eq, hu₁_plain, hu₁_sf, hu₁_size, hu₁_ty⟩
    · rw [hstrip_eq] at hlook_sym_mid
      have hbranch_mid : MatchBranch v_mid s₀ s₁ s₀ := Or.inl ⟨u₀, τ₁, hstrip_eq, rfl⟩
      obtain ⟨v_l, hread_l, hbranch_l⟩ :=
        ReadPlace.matchBranch_preserves_rel hrval hΩ_wf hrel_mid hread_mid hbranch_mid
      have hrel_subst : StateRel Ω_mid (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁)) :=
        hc_mid.stateRel_substSym_at_hole hu_mid hu_r hg_r hlook_sym_mid hlook_sym_r hfresh₀
          (.left τ₁ (.toSym hu₀_plain hu₀_sf hu₀_size hu₀_ty))
          (by simp [Val.sizeof, Ty.sizeof])
          (by simp [Val.countSym])
          (fun σ' hne => by simp [Val.countSym, beq_false_of_ne hne])
      exact ⟨Ω_l, v_l, .refl Ω_l, hread_l, Or.inl ⟨hbranch_l, .trans hrel_mid hrel_subst⟩⟩
    · rw [hstrip_eq] at hlook_sym_mid
      have hbranch_mid : MatchBranch v_mid s₀ s₁ s₁ := Or.inr ⟨u₁, τ₀, hstrip_eq, rfl⟩
      obtain ⟨v_l, hread_l, hbranch_l⟩ :=
        ReadPlace.matchBranch_preserves_rel hrval hΩ_wf hrel_mid hread_mid hbranch_mid
      have hrel_subst : StateRel Ω_mid (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)) :=
        hc_mid.stateRel_substSym_at_hole hu_mid hu_r hg_r hlook_sym_mid hlook_sym_r hfresh₁
          (.right τ₀ (.toSym hu₁_plain hu₁_sf hu₁_size hu₁_ty))
          (by simp [Val.sizeof, Ty.sizeof])
          (by simp [Val.countSym])
          (fun σ' hne => by simp [Val.countSym, beq_false_of_ne hne])
      exact ⟨Ω_l, v_l, .refl Ω_l, hread_l, Or.inr ⟨hbranch_l, .trans hrel_mid hrel_subst⟩⟩

/-! ### 5C. Proof of `callSymbolic_preserves` -/

private theorem ValCoarsen.canTakeMutBor_eq {v_m v_a : Val} (hc : ValCoarsen v_m v_a) :
    v_m.canTakeMutBor = v_a.canTakeMutBor := by
  induction hc with
  | toSym hplain _ _ _ => exact Val.canTakeMutBor_of_isPlainVal hplain
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ | borrowRes _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [Val.canTakeMutBor, ih]
  | pair _ _ iha ihb =>
    simp [Val.canTakeMutBor, iha, ihb]

private theorem ValCoarsen.canOverwriteInAssign_eq {v_m v_a : Val} (hc : ValCoarsen v_m v_a) :
    v_m.canOverwriteInAssign = v_a.canOverwriteInAssign := by
  simp [Val.canOverwriteInAssign, hc.invariants.1]

private theorem Val.copy_self_of_plain_symFree {v : Val}
    (hplain : v.isPlainVal = Bool.true)
    (hsf : v.isSymFree = Bool.true) :
    v.copy = some v := by
  induction v with
  | lit _ => rfl
  | left _ _ ih => simp [Val.copy, ih hplain hsf]
  | right _ _ ih => simp [Val.copy, ih hplain hsf]
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Val.isSymFree, Bool.and_eq_true] at hplain hsf
    simp [Val.copy, ih₀ hplain.1 hsf.1, ih₁ hplain.2 hsf.2]
  | sym _ _ => simp [Val.isSymFree] at hsf
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

private theorem CopyVal.lift_stateCoarsen {m : SymMode} (Ω_m : State) {Ω_a : State}
    {v_m v_a v'_a : Val}
    (hvc : ValCoarsen v_m v_a)
    (hcopy : CopyVal m Ω_a v_a v'_a) :
    ∃ v'_m, CopyVal .llbc Ω_m v_m v'_m ∧ ValCoarsen v'_m v'_a := by
  induction hcopy generalizing v_m with
  | scalar l =>
    cases hvc with
    | lit _ => exact ⟨.lit l, .scalar l, .lit l⟩
  | sharedBorrow ℓ =>
    cases hvc with
    | borrowShr _ => exact ⟨.borrowShr ℓ, .sharedBorrow ℓ, .borrowShr ℓ⟩
  | sharedLoan _ ih =>
    cases hvc with
    | loanShr _ hvc₀ =>
      obtain ⟨v'_m, hc_m, hvc'⟩ := ih hvc₀
      exact ⟨v'_m, .sharedLoan hc_m, hvc'⟩
  | @sumLeft _ _ τ₁ _ ih =>
    cases hvc with
    | left _ hvc₀ =>
      obtain ⟨v'_m, hc_m, hvc'⟩ := ih hvc₀
      exact ⟨.left v'_m τ₁, .sumLeft hc_m, .left τ₁ hvc'⟩
  | @sumRight _ _ τ₀ _ ih =>
    cases hvc with
    | right _ hvc₀ =>
      obtain ⟨v'_m, hc_m, hvc'⟩ := ih hvc₀
      exact ⟨.right v'_m τ₀, .sumRight hc_m, .right τ₀ hvc'⟩
  | pair _ _ _ ih₀ ih₁ =>
    cases hvc with
    | pair hvc₀ hvc₁ =>
      obtain ⟨v'₀_m, hc₀_m, hvc'₀⟩ := ih₀ hvc₀
      obtain ⟨v'₁_m, hc₁_m, hvc'₁⟩ := ih₁ hvc₁
      exact ⟨.pair v'₀_m v'₁_m,
        .pair hc₀_m hc₁_m (fun σ _ => Val.containsSym_eq_false_of_isSymFree hvc'₁.isSymFree_left σ),
        .pair hvc'₀ hvc'₁⟩
  | sym _ _ =>
    cases hvc with
    | toSym hplain hsf hsize hty =>
      exact ⟨v_m, CopyVal.llbc_iff_copy.mpr (Val.copy_self_of_plain_symFree hplain hsf),
        .toSym hplain hsf hsize hty⟩

private theorem ReadPlace.lift_stateCoarsen {Ω_m Ω_a : State}
    (hc : StateCoarsen Ω_m Ω_a)
    {k : Cap} {p : Place} {v_a : Val}
    (hread : ReadPlace Ω_a k p v_a) :
    ∃ v_m, ReadPlace Ω_m k p v_m ∧ ValCoarsen v_m v_a := by
  cases hread with
  | mk hres hlook hsize =>
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.lookup_of_right hlook
    exact ⟨v_m, .mk (ResolvePlace.lift_stateCoarsen hc hres) hlook_m (hvc.sizeof_eq.trans hsize), hvc⟩

private theorem EvalOp.preserves_unique_and_symUnique {m : SymMode} {Ω₀ Ω₁ : State}
    {op : Operand} {v : Val}
    (heval : EvalOp m Ω₀ op v Ω₁)
    (hu₀ : Ω₀.AllUniqueAbs)
    (hg₀ : GlobalSymUnique Ω₀) :
    Ω₁.AllUniqueAbs ∧ GlobalSymUnique Ω₁ := by
  induction heval with
  | move _ hlook _ hupd _ =>
    exact ⟨hu₀.of_update hupd,
      GlobalSymUnique.of_single_update_le hg₀ (hu₀.uniqueAbsIn _) hlook hupd
        (fun _ => by simp [Val.countSym])⟩
  | copy _ _ | const _ => exact ⟨hu₀, hg₀⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hu₀ hg₀
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨hu₁, hg₁⟩ := ih₀ hu₀ hg₀
    exact ih₁ hu₁ hg₁

private theorem EvalArgs.preserves_unique_and_symUnique {m : SymMode} {Ω₀ Ω_n : State}
    {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω₀ ops vs Ω_n)
    (hu₀ : Ω₀.AllUniqueAbs)
    (hg₀ : GlobalSymUnique Ω₀) :
    Ω_n.AllUniqueAbs ∧ GlobalSymUnique Ω_n := by
  induction hargs with
  | nil _ => exact ⟨hu₀, hg₀⟩
  | cons hhead _ ih =>
    obtain ⟨hu₁, hg₁⟩ := hhead.preserves_unique_and_symUnique hu₀ hg₀
    exact ih hu₁ hg₁

private theorem EvalOp.lift_stateCoarsen {m : SymMode} {Ω_m Ω_a Ω'_a : State}
    {op : Operand} {v_a : Val}
    (hc : StateCoarsen Ω_m Ω_a)
    (heval : EvalOp m Ω_a op v_a Ω'_a) :
    ∃ v_m Ω'_m, EvalOp .llbc Ω_m op v_m Ω'_m ∧ ValCoarsen v_m v_a ∧ StateCoarsen Ω'_m Ω'_a := by
  induction heval generalizing Ω_m with
  | @move _ _ p h _ hres hlook hvalid hupd hsize =>
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.lookup_of_right hlook
    obtain ⟨Ω'_m, hupd_m, hc'⟩ := hc.update_of_right hupd (.bot p.ty)
    exact ⟨v_m, Ω'_m,
      .move (ResolvePlace.lift_stateCoarsen hc hres) hlook_m
        (hvc.canTakeMutBor_eq.trans hvalid) hupd_m (hvc.sizeof_eq.trans hsize),
      hvc, hc'⟩
  | copy hread hcopy =>
    obtain ⟨v₀_m, hread_m, hvc₀⟩ := ReadPlace.lift_stateCoarsen hc hread
    obtain ⟨v'_m, hcopy_m, hvc'⟩ := CopyVal.lift_stateCoarsen Ω_m hvc₀ hcopy
    exact ⟨v'_m, Ω_m, .copy hread_m hcopy_m, hvc', hc⟩
  | const l =>
    exact ⟨.lit l, Ω_m, .const l, .lit l, hc⟩
  | sumLeft _ ih =>
    obtain ⟨v_m, Ω'_m, heval_m, hvc, hc'⟩ := ih hc
    exact ⟨.left v_m _, Ω'_m, .sumLeft heval_m, .left _ hvc, hc'⟩
  | sumRight _ ih =>
    obtain ⟨v_m, Ω'_m, heval_m, hvc, hc'⟩ := ih hc
    exact ⟨.right v_m _, Ω'_m, .sumRight heval_m, .right _ hvc, hc'⟩
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨v₀_m, Ω₁_m, heval₀_m, hvc₀, hc₁⟩ := ih₀ hc
    obtain ⟨v₁_m, Ω₂_m, heval₁_m, hvc₁, hc₂⟩ := ih₁ hc₁
    exact ⟨.pair v₀_m v₁_m, Ω₂_m,
      .pair heval₀_m heval₁_m
        (fun σ _ _ => Val.containsSym_eq_false_of_isSymFree hvc₁.isSymFree_left σ),
      .pair hvc₀ hvc₁, hc₂⟩

private theorem EvalArgs.lift_stateCoarsen {m : SymMode} {Ω_m Ω_a Ω'_a : State}
    {ops : List Operand} {vs_a : List Val}
    (hc : StateCoarsen Ω_m Ω_a)
    (hargs : EvalArgs m Ω_a ops vs_a Ω'_a) :
    ∃ vs_m Ω'_m,
      EvalArgs .llbc Ω_m ops vs_m Ω'_m ∧
      List.Forall₂ ValCoarsen vs_m vs_a ∧
      StateCoarsen Ω'_m Ω'_a := by
  induction hargs generalizing Ω_m with
  | nil _ => exact ⟨[], Ω_m, .nil Ω_m, .nil, hc⟩
  | cons hhead _ ih =>
    obtain ⟨v_m, Ω₁_m, hhead_m, hvc, hc₁⟩ := EvalOp.lift_stateCoarsen hc hhead
    obtain ⟨vs_m, Ω₂_m, htail_m, hvcs, hc₂⟩ := ih hc₁
    exact ⟨v_m :: vs_m, Ω₂_m, .cons hhead_m htail_m, .cons hvc hvcs, hc₂⟩

private theorem WellTypedArg.lift_stateCoarsen {Ω_m Ω_a : State} {regions : List RegionVar}
    {v_m v_a : Val} {τ : Ty}
    (hc : StateCoarsen Ω_m Ω_a)
    (hvc : ValCoarsen v_m v_a)
    (htyped : WellTypedArg Ω_a regions v_a τ) :
    WellTypedArg Ω_m regions v_m τ := by
  induction htyped generalizing v_m with
  | symbolic hnoBor hplain hsize hty =>
    exact .symbolic hnoBor (hvc.isPlainVal_eq.trans hplain)
      (hvc.sizeof_eq.trans hsize) (hvc.ty_eq.trans hty)
  | pair _ _ ih₀ ih₁ =>
    cases hvc with
    | pair hvc₀ hvc₁ => exact .pair (ih₀ hvc₀) (ih₁ hvc₁)
  | shared hmem hnoBor hloan hplain hsize hty =>
    cases hvc with
    | borrowShr _ =>
      obtain ⟨u_m, hloan_m, huvc⟩ := hc.lookup_of_right hloan
      cases huvc with
      | loanShr _ hv_shr =>
        exact .shared hmem hnoBor hloan_m (hv_shr.isPlainVal_eq.trans hplain)
          (hv_shr.sizeof_eq.trans hsize) (hv_shr.ty_eq.trans hty)
  | «mut» hmem hnoBor hplain hsize hty =>
    cases hvc with
    | borrowMut _ hvc₀ =>
      exact .mut hmem hnoBor (hvc₀.isPlainVal_eq.trans hplain)
        (hvc₀.sizeof_eq.trans hsize) (hvc₀.ty_eq.trans hty)

private theorem WellTypedArg.forall₂_lift_stateCoarsen {Ω_m Ω_a : State} {regions : List RegionVar}
    {vs_m vs_a : List Val} {paramTys : List Ty}
    (hc : StateCoarsen Ω_m Ω_a)
    (hvcs : List.Forall₂ ValCoarsen vs_m vs_a)
    (htyped : List.Forall₂ (WellTypedArg Ω_a regions) vs_a paramTys) :
    List.Forall₂ (WellTypedArg Ω_m regions) vs_m paramTys := by
  induction hvcs generalizing paramTys with
  | nil =>
    cases htyped
    exact .nil
  | cons hvc _ ih =>
    cases htyped with
    | cons hhd htl => exact .cons (WellTypedArg.lift_stateCoarsen hc hvc hhd) (ih htl)

private theorem projInputBorrows_eq_of_valCoarsen {Ω_a : State} {regions : List RegionVar}
    {v_m v_a : Val} {τ : Ty} (ρ : RegionVar)
    (hvc : ValCoarsen v_m v_a)
    (htyped : WellTypedArg Ω_a regions v_a τ) :
    projInputBorrows ρ v_m τ = projInputBorrows ρ v_a τ := by
  induction htyped generalizing v_m with
  | symbolic hnoBor _ _ _ =>
    have hnoReg := Ty.containsRegion_false_of_hasBorrows_false hnoBor ρ
    rw [projInputBorrows_eq_nil_of_containsRegion_false hnoReg,
        projInputBorrows_eq_nil_of_containsRegion_false hnoReg]
  | pair _ _ ih₀ ih₁ =>
    cases hvc with
    | pair hvc₀ hvc₁ => simp [projInputBorrows, ih₀ hvc₀, ih₁ hvc₁]
  | shared _ _ _ _ _ _ =>
    cases hvc with
    | borrowShr _ => rfl
  | «mut» _ _ _ _ _ =>
    cases hvc with
    | borrowMut _ _ => rfl

private theorem projInputsBorrows_eq_of_forall₂_valCoarsen {Ω_a : State} {regions : List RegionVar}
    {vs_m vs_a : List Val} {paramTys : List Ty} (ρ : RegionVar)
    (hvcs : List.Forall₂ ValCoarsen vs_m vs_a)
    (htyped : List.Forall₂ (WellTypedArg Ω_a regions) vs_a paramTys) :
    projInputsBorrows ρ vs_m paramTys = projInputsBorrows ρ vs_a paramTys := by
  induction hvcs generalizing paramTys with
  | nil =>
    cases htyped
    rfl
  | cons hvc _ ih =>
    cases htyped with
    | cons hhd htl =>
      simp [projInputsBorrows, projInputBorrows_eq_of_valCoarsen ρ hvc hhd, ih htl]

private theorem State.set_eq_union_singleton (Ω : State) (id : Ident) (v : Val) :
    Ω.set id v = Ω.union (State.empty.set id v) := by
  apply State.ext
  · intro i
    simp only [State.set_apply, State.union_apply, State.empty_apply]
    by_cases hEq : i == id
    · simp [hEq]
    · simp [hEq]
  · simp [State.empty]

private theorem EvalOp.set_var_of_none {Ω₀ Ω₁ : State} {op : Operand} {w : Val}
    (heval : EvalOp .llbc Ω₀ op w Ω₁)
    (hsf : w.isSymFree = Bool.true)
    {x : Var} (hnone : Ω₀ (.var x) = none) (v : Val) :
    EvalOp .llbc (Ω₀.set (.var x) v) op w (Ω₁.set (.var x) v) := by
  have hdisj : (State.empty.set (.var x) v).Disjoint Ω₀ := by
    refine ⟨fun id => ?_, fun a => Or.inl (State.FreshAbsId.of_abs_nil rfl a)⟩
    by_cases hEq : id = .var x
    · subst id; exact Or.inr hnone
    · left; simp [State.set_ne _ _ hEq]
  rw [State.set_eq_union_singleton Ω₀ (.var x) v, State.set_eq_union_singleton Ω₁ (.var x) v]
  exact heval.frame hdisj (fun σ hcon =>
    by rw [Val.containsSym_eq_false_of_isSymFree hsf σ] at hcon; cases hcon)

private theorem EvalArgs.set_var_of_none {Ω₀ Ω_n : State} {ops : List Operand} {ws : List Val}
    (hargs : EvalArgs .llbc Ω₀ ops ws Ω_n)
    (hsf : ∀ w ∈ ws, w.isSymFree = Bool.true)
    {x : Var} (hnone : Ω₀ (.var x) = none) (v : Val) :
    EvalArgs .llbc (Ω₀.set (.var x) v) ops ws (Ω_n.set (.var x) v) := by
  induction hargs with
  | nil _ => exact .nil _
  | @cons _ Ω₁ _ _ _ _ _ hhead _ ih =>
    have hnone₁ : Ω₁ (.var x) = none := (hhead.var_none_iff x).mpr hnone
    exact .cons
      (hhead.set_var_of_none (hsf _ List.mem_cons_self) hnone v)
      (ih (fun w hw => hsf w (List.mem_cons_of_mem _ hw)) hnone₁)

private theorem EvalArgs.to_passArgs_bindVars {Ω₀ Ω_n : State}
    {params : List (Var × Ty)} {args : List Operand} {vs : List Val}
    (hargs : EvalArgs .llbc Ω₀ args vs Ω_n)
    (hsf : ∀ w ∈ vs, w.isSymFree = Bool.true)
    (hsize : List.Forall₂ (fun v τ => v.sizeof = τ.sizeof) vs (params.map Prod.snd))
    (hfresh : ∀ x ∈ params.map Prod.fst, Ω₀ (.var x) = none)
    (hnodup : (params.map Prod.fst).Nodup) :
    PassArgs .llbcPlus Ω₀ params args (Ω_n.bindVars ((params.map Prod.fst).zip vs)) := by
  induction params generalizing Ω₀ Ω_n args vs with
  | nil =>
    cases hsize
    cases hargs
    exact .nil _
  | cons p params' ih =>
    rcases p with ⟨x, τ⟩
    simp only [List.map_cons, List.nodup_cons] at hsize hfresh hnodup
    cases hsize with
    | @cons v _ vs' _ hsize_hd hsize_tl =>
      cases hargs with
      | @cons _ Ω₁ _ op ops' _ _ hop htail =>
        have hnone₁ : Ω₁ (.var x) = none :=
          (hop.var_none_iff x).mpr (hfresh x List.mem_cons_self)
        have htail_set : EvalArgs .llbc (Ω₁.set (.var x) v) ops' vs' (Ω_n.set (.var x) v) :=
          htail.set_var_of_none (fun w hw => hsf w (List.mem_cons_of_mem _ hw)) hnone₁ v
        have hfresh' : ∀ y ∈ params'.map Prod.fst, (Ω₁.set (.var x) v) (.var y) = none := by
          intro y hy
          have hne : Ident.var y ≠ .var x := fun hEq => by
            injection hEq with hxy; exact hnodup.1 (hxy ▸ hy)
          rw [State.set_ne _ _ hne]
          exact (hop.var_none_iff y).mpr (hfresh y (List.mem_cons_of_mem _ hy))
        have hpass_tl := ih htail_set (fun w hw => hsf w (List.mem_cons_of_mem _ hw))
          hsize_tl hfresh' hnodup.2
        exact .cons hop.of_llbc_mode hnone₁ hpass_tl hsize_hd

private theorem State.bindVars_var_none_of_not_mem {Ω : State} {binds : List (Var × Val)} {y : Var}
    (hnotMem : y ∉ binds.map Prod.fst) (hnone : Ω (.var y) = none) :
    (Ω.bindVars binds) (.var y) = none := by
  induction binds generalizing Ω with
  | nil => exact hnone
  | cons b tl ih =>
    rcases b with ⟨x, v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnotMem
    have hne : Ident.var y ≠ .var x := fun hEq => by injection hEq with hxy; exact hnotMem.1 hxy
    exact ih hnotMem.2 (by rw [State.set_ne _ _ hne]; exact hnone)

private theorem State.set_comm_ne (Ω : State) {id₁ id₂ : Ident} (hne : id₁ ≠ id₂) (v₁ v₂ : Val) :
    (Ω.set id₁ v₁).set id₂ v₂ = (Ω.set id₂ v₂).set id₁ v₁ := by
  apply State.ext
  · intro i
    by_cases h₁ : i = id₁
    · subst i; simp [State.set_apply, beq_false_of_ne hne]
    · by_cases h₂ : i = id₂
      · subst i; simp [State.set_apply, beq_false_of_ne hne.symm]
      · simp [State.set_apply, beq_false_of_ne h₁, beq_false_of_ne h₂]
  · rfl

private theorem State.bindBotVars_set_var_comm {Ω : State} {locals : List (Var × Ty)}
    {x : Var} (hnotMem : x ∉ locals.map Prod.fst) (v : Val) :
    (Ω.set (.var x) v).bindBotVars locals = (Ω.bindBotVars locals).set (.var x) v := by
  induction locals generalizing Ω with
  | nil => rfl
  | cons l tl ih =>
    rcases l with ⟨y, τ⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnotMem
    have hne : Ident.var x ≠ .var y := fun hEq => by injection hEq with hxy; exact hnotMem.1 hxy
    simp only [State.bindBotVars, State.set_comm_ne Ω hne v (.bot τ)]
    exact ih hnotMem.2

private theorem InitVars.of_bindBotVars {Ω : State} {vars : List (Var × Ty)}
    (hfresh : ∀ x ∈ vars.map Prod.fst, Ω (.var x) = none)
    (hnodup : (vars.map Prod.fst).Nodup) :
    InitVars Ω vars (Ω.bindBotVars vars) := by
  induction vars generalizing Ω with
  | nil => exact .nil Ω
  | cons v tl ih =>
    rcases v with ⟨x, τ⟩
    simp only [List.map_cons, List.nodup_cons] at hfresh hnodup
    refine .cons (hfresh x List.mem_cons_self) (ih ?_ hnodup.2)
    intro y hy
    have hne : Ident.var y ≠ .var x := fun hEq => by
      injection hEq with hxy; exact hnodup.1 (hxy ▸ hy)
    rw [State.set_ne _ _ hne]
    exact hfresh y (List.mem_cons_of_mem _ hy)

/-! #### Chunk 2: `ExtBorrowInv`, `CallFrameSubst`, and Call-Body Framing -/

private def Val.closedUnder (S : Loan → Prop) : Val → Prop
  | .lit _ | .bot _ | .sym _ _ | .ignored _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ => True
  | .left v _ | .right v _ => v.closedUnder S
  | .pair v₀ v₁ => v₀.closedUnder S ∧ v₁.closedUnder S
  | .borrowMut ℓ₁ u | .loanShr ℓ₁ u =>
      (S ℓ₁ → ∀ ℓ₂, u.containsLoan ℓ₂ = Bool.true → S ℓ₂) ∧ u.closedUnder S

private def State.ClosedFor (S : Loan → Prop) (Ω : State) : Prop :=
  (∀ x w ℓ', Ω (.var x) = some w → w.containsLoan ℓ' = Bool.true → S ℓ') ∧
  (∀ id w, Ω id = some w → w.closedUnder S) ∧
  (∀ A ∈ Ω.abs, ∀ w ∈ A.vals, w.closedUnder S)

private def ExtBorrowInv (ℓ : Loan) (Ω : State) : Prop :=
  (Ω.containsBorrowMut ℓ ∨ Ω.containsBorrowShrRes ℓ) ∧
  ¬ Ω.containsLoanMut ℓ ∧
  ¬ Ω.containsLoanShr ℓ ∧
  ∃ S : Loan → Prop, ¬ S ℓ ∧ Ω.ClosedFor S

private theorem Val.closedUnder_of_hasNoLoansOrBorrows {v : Val} {S : Loan → Prop}
    (h : v.hasNoLoansOrBorrows = Bool.true) :
    v.closedUnder S := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => trivial
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ =>
    simp [Val.hasNoLoansOrBorrows] at h

private theorem Val.containsBorrowShrRes_eq_false_of_containsLoan_false {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  cases hb : v.containsBorrowShrRes ℓ
  · rfl
  · rw [containsLoan_of_containsBorrowShrRes_val hb] at h; cases h

private theorem Val.containsLoanMut_eq_false_of_containsLoan_false {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) :
    v.containsLoanMut ℓ = Bool.false := by
  cases hb : v.containsLoanMut ℓ
  · rfl
  · rw [Val.containsLoan_of_containsLoanMut hb] at h; cases h

private theorem Val.containsLoanShr_eq_false_of_containsLoan_false {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) :
    v.containsLoanShr ℓ = Bool.false := by
  cases hb : v.containsLoanShr ℓ
  · rfl
  · rw [Val.containsLoan_of_containsLoanShr hb] at h; cases h

private theorem Val.closedUnder_congr {v : Val} {S S' : Loan → Prop}
    (hagree : ∀ ℓ', v.containsLoan ℓ' = Bool.true → (S' ℓ' ↔ S ℓ'))
    (hclosed : v.closedUnder S) :
    v.closedUnder S' := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ | loanMut _ _ | borrowShr _ | borrowRes _ => trivial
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

private theorem State.ClosedFor.congr {Ω : State} {S S' : Loan → Prop}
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

private theorem State.containsLoan_of_lookup_val {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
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

private theorem State.containsLoanMut_of_lookup_val {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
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

private theorem ExtBorrowInv.containsLoan {ℓ : Loan} {Ω : State} (hinv : ExtBorrowInv ℓ Ω) :
    Ω.containsLoan ℓ := by
  rcases hinv.1 with hbm | hbs
  · exact State.containsLoan_of_containsBorrowMut hbm
  · rcases hbs with ⟨id, v, hid, hv⟩ | ⟨A, hA, hAb⟩
    · exact Or.inl ⟨id, v, hid, containsLoan_of_containsBorrowShrRes_val hv⟩
    · exact Or.inr ⟨A, hA, containsLoan_of_containsBorrowShrRes_abs hAb⟩

private theorem ExtBorrowInv.not_freshLoan {ℓ : Loan} {Ω : State} (hinv : ExtBorrowInv ℓ Ω) :
    ¬ Ω.FreshLoan ℓ :=
  fun hf => hf hinv.containsLoan

private theorem State.ClosedFor.lookup_closedUnder {S : Loan → Prop} {Ω : State}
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

private theorem State.ClosedFor.resolvePlace_loans {S : Loan → Prop} {Ω : State}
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
  · intro _ h₀ h_loan ℓ₀ v₀ _ hlook₀ hloan ih v ℓ' hlook hcon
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

private theorem ResolvePlace.not_insideAbs_of_ne_imm {Ω : State} {k : Cap} {p : Place} {h : Hole}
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
  · intro _ _ _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)
  · intro _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)

private theorem State.ClosedFor.of_update {S S' : Loan → Prop} {Ω Ω' : State} {h : Hole} {v w : Val}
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

private theorem State.update_not_containsLoanMut {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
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

private theorem State.update_not_containsLoanShr {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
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

private theorem State.containsBorrowMut_of_lookup_val {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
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

private theorem State.containsBorrowShrRes_of_lookup_val {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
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

private theorem State.update_borrows_of_uniqueAbsIn {Ω Ω' : State} {h : Hole} {v w : Val} (ℓ : Loan)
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

private theorem ExtBorrowInv.of_update_preserve {ℓ : Loan} {Ω Ω' : State} {h : Hole} {v w : Val}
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

private theorem State.ClosedFor.set_unnamed {S : Loan → Prop} {Ω : State} {u : Unnamed} {w : Val}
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

private theorem State.set_not_containsLoanMut {Ω : State} {id : Ident} {w : Val} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) (hw : w.containsLoanMut ℓ = Bool.false) :
    ¬ (Ω.set id w).containsLoanMut ℓ := by
  rintro (⟨id', u, hid', hcon⟩ | ⟨A, hA, hcon⟩)
  · by_cases hEq : id' = id
    · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
      subst hid'; rw [hw] at hcon; cases hcon
    · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', u, hid', hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.set_not_containsLoanShr {Ω : State} {id : Ident} {w : Val} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (hw : w.containsLoanShr ℓ = Bool.false) :
    ¬ (Ω.set id w).containsLoanShr ℓ := by
  rintro (⟨id', u, hid', hcon⟩ | ⟨A, hA, hcon⟩)
  · by_cases hEq : id' = id
    · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
      subst hid'; rw [hw] at hcon; cases hcon
    · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', u, hid', hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.set_borrows_of_none {Ω : State} {id : Ident} {w : Val} {ℓ : Loan}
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

private theorem State.ClosedFor.erase_unnamed {S : Loan → Prop} {Ω : State} {u : Unnamed}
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

private theorem State.erase_not_containsLoanMut {Ω : State} {id : Ident} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) :
    ¬ (Ω.erase id).containsLoanMut ℓ := by
  rintro (⟨id', u, hid', hcon⟩ | ⟨A, hA, hcon⟩)
  · by_cases hEq : id' = id
    · subst hEq; simp [State.erase_apply] at hid'
    · simp only [State.erase_apply, beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at hid'
      exact hno (Or.inl ⟨id', u, hid', hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.erase_not_containsLoanShr {Ω : State} {id : Ident} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) :
    ¬ (Ω.erase id).containsLoanShr ℓ := by
  rintro (⟨id', u, hid', hcon⟩ | ⟨A, hA, hcon⟩)
  · by_cases hEq : id' = id
    · subst hEq; simp [State.erase_apply] at hid'
    · simp only [State.erase_apply, beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at hid'
      exact hno (Or.inl ⟨id', u, hid', hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.ClosedFor.pushAbs {S : Loan → Prop} {Ω : State} {A : RegionAbs}
    (hclosed : Ω.ClosedFor S) (hA : ∀ w ∈ A.vals, w.closedUnder S) :
    (Ω.pushAbs A).ClosedFor S := by
  refine ⟨hclosed.1, hclosed.2.1, ?_⟩
  intro B hB w hw
  simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
  rcases hB with hB | rfl
  · exact hclosed.2.2 B hB w hw
  · exact hA w hw

private theorem State.ClosedFor.pushAbsList {S : Loan → Prop} {Ω : State} {As : List RegionAbs}
    (hclosed : Ω.ClosedFor S) (hAs : ∀ A ∈ As, ∀ w ∈ A.vals, w.closedUnder S) :
    (Ω.pushAbsList As).ClosedFor S := by
  refine ⟨hclosed.1, hclosed.2.1, ?_⟩
  intro B hB w hw
  simp only [State.pushAbsList, List.mem_append] at hB
  rcases hB with hB | hB
  · exact hclosed.2.2 B hB w hw
  · exact hAs B hB w hw

private theorem State.pushAbsList_not_containsLoanMut {Ω : State} {As : List RegionAbs} {ℓ : Loan}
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

private theorem State.pushAbsList_not_containsLoanShr {Ω : State} {As : List RegionAbs} {ℓ : Loan}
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

private theorem State.pushAbsList_borrows {Ω : State} {As : List RegionAbs} {ℓ : Loan} :
    (Ω.containsBorrowMut ℓ → (Ω.pushAbsList As).containsBorrowMut ℓ) ∧
    (Ω.containsBorrowShrRes ℓ → (Ω.pushAbsList As).containsBorrowShrRes ℓ) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨id', u, hid', hcon⟩ | ⟨B, hB, hcon⟩)
    · exact Or.inl ⟨id', u, hid', hcon⟩
    · exact Or.inr ⟨B, List.mem_append_left _ hB, hcon⟩
  · rintro (⟨id', u, hid', hcon⟩ | ⟨B, hB, hcon⟩)
    · exact Or.inl ⟨id', u, hid', hcon⟩
    · exact Or.inr ⟨B, List.mem_append_left _ hB, hcon⟩

private theorem State.ClosedFor.removeAbs {S : Loan → Prop} {Ω : State} {absId : AbsId}
    (hclosed : Ω.ClosedFor S) :
    (Ω.removeAbs absId).ClosedFor S := by
  refine ⟨hclosed.1, hclosed.2.1, ?_⟩
  intro B hB w hw
  simp only [State.removeAbs, List.mem_filter] at hB
  exact hclosed.2.2 B hB.1 w hw

private theorem State.removeAbs_not_containsLoanMut {Ω : State} {absId : AbsId} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) :
    ¬ (Ω.removeAbs absId).containsLoanMut ℓ := by
  rintro (⟨id', u, hid', hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hno (Or.inl ⟨id', u, hid', hcon⟩)
  · simp only [State.removeAbs, List.mem_filter] at hB
    exact hno (Or.inr ⟨B, hB.1, hcon⟩)

private theorem State.removeAbs_not_containsLoanShr {Ω : State} {absId : AbsId} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) :
    ¬ (Ω.removeAbs absId).containsLoanShr ℓ := by
  rintro (⟨id', u, hid', hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hno (Or.inl ⟨id', u, hid', hcon⟩)
  · simp only [State.removeAbs, List.mem_filter] at hB
    exact hno (Or.inr ⟨B, hB.1, hcon⟩)

private theorem State.ClosedFor.updateAbsVals {S : Loan → Prop} {Ω : State} {absId : AbsId} {vals' : List Val}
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

private theorem State.updateAbsVals_not_containsLoanMut {Ω : State} {absId : AbsId} {vals' : List Val} {ℓ : Loan}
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

private theorem State.updateAbsVals_not_containsLoanShr {Ω : State} {absId : AbsId} {vals' : List Val} {ℓ : Loan}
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

private theorem ToAbs.ext_props {v : Val} {As : List RegionAbs} (hto : ToAbs v As) :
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
  | sharedBorrow absId regions ℓ₀ =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A hA w hw ℓ' hcon; simp at hA; subst hA; simp at hw; subst hw; exact hcon
    · intro A hA w hw ℓ' hcon; simp at hA; subst hA; simp at hw; subst hw; exact hcon
    · intro S _ A hA w hw; simp at hA; subst hA; simp at hw; subst hw; trivial
    · intro ℓ' hcon; simp [Val.containsBorrowMut] at hcon
    · intro ℓ' hcon
      exact ⟨{ absId := absId, regions := regions, vals := [.borrowShr ℓ₀] },
        List.mem_singleton_self _, by simp [RegionAbs.containsBorrowShrRes, hcon]⟩
  | sharedLoan absId regions ℓ₀ v₀ _ =>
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

private theorem MergeAbs.ext_props {A₀ A₁ A : RegionAbs} {ℓ : Loan}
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
  | @sharedCancel A₀ A₁ A ℓ_c v pre₁ suf₁ hloan hvals₁ _ ih =>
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

private theorem SharedReborrowVal.ext_props {Ω_a : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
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
  | borrowShr _ =>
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

private theorem RewriteBorrowShr.ext_preserve {ℓ ℓ₀ ℓ₁ : Loan} {S : Loan → Prop} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω_a Ω_b)
    (hinv : ExtBorrowInv ℓ Ω_a)
    (hS : ¬ S ℓ ∧ Ω_a.ClosedFor S)
    (hne₀ : ℓ ≠ ℓ₀) (_hne₁ : ℓ ≠ ℓ₁)
    (hS₀₁ : S ℓ₀ → S ℓ₁) :
    ExtBorrowInv ℓ Ω_b ∧ Ω_b.ClosedFor S := by
  induction hrew with
  | refl => exact ⟨hinv, hS.2⟩
  | @step Ω₁ Ω₂ h _ hlook hupd huniq ih =>
    obtain ⟨hinv₁, hcl₁⟩ := ih
    have hsub : (∀ ℓ', (Val.borrowShr ℓ₀).containsLoan ℓ' = Bool.true → S ℓ') →
        ∀ ℓ', (Val.borrowShr ℓ₁).containsLoan ℓ' = Bool.true → S ℓ' := by
      intro h₀ ℓ' h₁
      have hEq : ℓ' = ℓ₁ := eq_of_beq h₁
      subst hEq
      exact hS₀₁ (h₀ ℓ₀ (beq_self_eq_true ℓ₀))
    have hcl₂ : Ω₂.ClosedFor S :=
      State.ClosedFor.of_update (w := .borrowShr ℓ₁) hcl₁ hlook hupd trivial (fun _ _ => Iff.rfl) hsub
    refine ⟨ExtBorrowInv.of_update_preserve hinv₁ ⟨hS.1, hcl₁⟩ hS.1 huniq hlook hupd trivial
      (fun _ _ => Iff.rfl) hsub rfl rfl
      (fun h => by simp [Val.containsBorrowMut] at h)
      (fun h => by simp [Val.containsBorrowShrRes, beq_false_of_ne hne₀] at h), hcl₂⟩

private theorem RewriteBorrowShrRes.ext_preserve {ℓ ℓ₀ ℓ₁ : Loan} {S : Loan → Prop} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω_a Ω_b)
    (hinv : ExtBorrowInv ℓ Ω_a)
    (hS : ¬ S ℓ ∧ Ω_a.ClosedFor S)
    (hne₀ : ℓ ≠ ℓ₀) (_hne₁ : ℓ ≠ ℓ₁)
    (hS₀₁ : S ℓ₀ → S ℓ₁) :
    ExtBorrowInv ℓ Ω_b ∧ Ω_b.ClosedFor S := by
  induction hrew with
  | refl => exact ⟨hinv, hS.2⟩
  | @stepShr Ω₁ Ω₂ h _ hlook hupd huniq ih =>
    obtain ⟨hinv₁, hcl₁⟩ := ih
    have hsub : (∀ ℓ', (Val.borrowShr ℓ₀).containsLoan ℓ' = Bool.true → S ℓ') →
        ∀ ℓ', (Val.borrowShr ℓ₁).containsLoan ℓ' = Bool.true → S ℓ' := by
      intro h₀ ℓ' h₁
      have hEq : ℓ' = ℓ₁ := eq_of_beq h₁
      subst hEq
      exact hS₀₁ (h₀ ℓ₀ (beq_self_eq_true ℓ₀))
    have hcl₂ : Ω₂.ClosedFor S :=
      State.ClosedFor.of_update (w := .borrowShr ℓ₁) hcl₁ hlook hupd trivial (fun _ _ => Iff.rfl) hsub
    refine ⟨ExtBorrowInv.of_update_preserve hinv₁ ⟨hS.1, hcl₁⟩ hS.1 huniq hlook hupd trivial
      (fun _ _ => Iff.rfl) hsub rfl rfl
      (fun h => by simp [Val.containsBorrowMut] at h)
      (fun h => by simp [Val.containsBorrowShrRes, beq_false_of_ne hne₀] at h), hcl₂⟩
  | @stepRes Ω₁ Ω₂ h _ hlook hupd huniq ih =>
    obtain ⟨hinv₁, hcl₁⟩ := ih
    have hsub : (∀ ℓ', (Val.borrowRes ℓ₀).containsLoan ℓ' = Bool.true → S ℓ') →
        ∀ ℓ', (Val.borrowRes ℓ₁).containsLoan ℓ' = Bool.true → S ℓ' := by
      intro h₀ ℓ' h₁
      have hEq : ℓ' = ℓ₁ := eq_of_beq h₁
      subst hEq
      exact hS₀₁ (h₀ ℓ₀ (beq_self_eq_true ℓ₀))
    have hcl₂ : Ω₂.ClosedFor S :=
      State.ClosedFor.of_update (w := .borrowRes ℓ₁) hcl₁ hlook hupd trivial (fun _ _ => Iff.rfl) hsub
    refine ⟨ExtBorrowInv.of_update_preserve hinv₁ ⟨hS.1, hcl₁⟩ hS.1 huniq hlook hupd trivial
      (fun _ _ => Iff.rfl) hsub rfl rfl
      (fun h => by simp [Val.containsBorrowMut] at h)
      (fun h => by simp [Val.containsBorrowShrRes, beq_false_of_ne hne₀] at h), hcl₂⟩

private theorem RewriteBorrowShrList.ext_preserve {ℓ : Loan} {splits : List (Loan × Loan)} {S : Loan → Prop}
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

private theorem mem_splits_fst_eq_of_nodup_snd {splits : List (Loan × Loan)}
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

private theorem Val.substLoan_containsLoan_inv {ℓ_new ℓ_old ℓ' : Loan} {v : Val}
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
  | loanMut ℓ₀ _ | borrowShr ℓ₀ | borrowRes ℓ₀ =>
    exact ⟨ℓ₀, beq_self_eq_true ℓ₀, eq_of_beq hc⟩
  | borrowMut ℓ₀ v₀ ih | loanShr ℓ₀ v₀ ih =>
    simp only [Val.substLoan, Val.containsLoan, Bool.or_eq_true] at hc
    rcases hc with hEq | hv
    · exact ⟨ℓ₀, by simp [Val.containsLoan], eq_of_beq hEq⟩
    · obtain ⟨ℓ'', h, hEq⟩ := ih hv; exact ⟨ℓ'', by simp [Val.containsLoan, h], hEq⟩

private theorem Val.substLoan_ext_props {ℓ ℓ_new ℓ_old : Loan} {S : Loan → Prop} {v : Val}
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
  | borrowShr ℓ₀ | borrowRes ℓ₀ =>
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

private theorem ExtBorrowInv.of_stateRel {ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrel : StateRel Ω₁ Ω₂) (hinv : ExtBorrowInv ℓ Ω₁) :
    ExtBorrowInv ℓ Ω₂ := by
  induction hrel with
  | refl => exact hinv
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hinv)
  | @toSymbolic Ω_a Ω_b h v σ τ hlook hplain _ hupd _ _ huniq =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hno := Val.containsLoan_eq_false_of_hasNoLoansOrBorrows (Val.hasNoLoansOrBorrows_of_isPlainVal hplain)
    exact ExtBorrowInv.of_update_preserve hinv ⟨hS_not, hS_cl⟩ hS_not huniq hlook hupd trivial
      (fun _ _ => Iff.rfl) (fun _ _ hc => by simp [Val.containsLoan] at hc) rfl rfl
      (fun hc => by rw [Val.containsBorrowMut_eq_false_of_containsLoan_false (hno ℓ)] at hc; cases hc)
      (fun hc => by rw [Val.containsBorrowShrRes_eq_false_of_containsLoan_false (hno ℓ)] at hc; cases hc)
  | @moveValue Ω_a Ω_mid h v u τ hlook _ _ hnotInAbs hupd hfresh _ =>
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
  | @toAbs Ω_a u v As hlook htoAbs _ _ =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    obtain ⟨hto_lm, hto_ls, hto_cl, hto_bm, hto_bs⟩ := htoAbs.ext_props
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
  | @mergeAbs Ω_a A₀ A₁ A hA₀ hA₁ _ hmerge huniq₀ huniq₁ _ _ _ =>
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
    obtain ⟨hm_mem, hm_bm, hm_bs⟩ := hmerge.ext_props hnlm₀ hnls₀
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
  | @clearAbs Ω_a A hA hempty huniq =>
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
  | @freshMutLoan Ω_a Ω_mid h v ℓ_new τ u hlook hfreshLoan hupd hfreshAnon _ _ hnotInAbs =>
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
  | @freshSharedLoan Ω_a Ω_b h v ℓ_new hlook hfreshLoan hupd _ huniq _ =>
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
  | @reborrowMutBorrow Ω_a Ω_mid h ℓ₀ ℓ₁ v τ u hlook hfreshLoan hupd hfreshAnon _ huniq =>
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
  | @freshSharedBorrow Ω_a h ℓ₀ v u hlook hfreshAnon =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    obtain ⟨hbm_set, hbs_set⟩ := State.set_borrows_of_none (w := .borrowShr ℓ₀) (ℓ := ℓ) hfreshAnon
    exact ⟨hinv.1.imp hbm_set hbs_set,
      State.set_not_containsLoanMut hinv.2.1 rfl,
      State.set_not_containsLoanShr hinv.2.2.1 rfl,
      ⟨S, hS_not, hS_cl.set_unnamed trivial⟩⟩
  | @reborrowSharedLoan Ω_a Ω_mid Ω₂ Ω_end h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hlook hpart hfreshLoan _ hupd _ hrew _ _ _ huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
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
        (As := [{ absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }]) (ℓ := ℓ)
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
  | @absEndSharedLoan Ω_a Ω_b h ℓ₀ v _ hlook _ hupd _ huniq =>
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
  | @absEndDupSharedBorrow Ω_a A ℓ₀ pre suf hA hvals _ huniq =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hmemA : A ∈ Ω_a.abs := List.mem_of_find?_eq_some hA
    have hsub : ∀ w ∈ pre ++ [.borrowShr ℓ₀] ++ suf, w ∈ A.vals := by
      intro w hw; rw [hvals]; simp at hw ⊢
      rcases hw with hw | rfl | hw
      · exact Or.inl hw
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hw)
    have hfind' := State.findAbs?_updateAbsVals_self hA (pre ++ [.borrowShr ℓ₀] ++ suf)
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
        have hcon' : ({ A with vals := pre ++ [.borrowShr ℓ₀] ++ suf } : RegionAbs).containsBorrowMut ℓ = Bool.true := by
          simp only [RegionAbs.containsBorrowMut, hvals, List.any_append, List.any_cons, List.any_nil,
            Val.containsBorrowMut, Bool.or_false] at hcon ⊢
          exact hcon
        exact Or.inl (Or.inr ⟨_, hmem', hcon'⟩)
      · exact Or.inl (Or.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hEq]⟩, hcon⟩)
    · exact Or.inr (Or.inl ⟨id', w, hid', hcon⟩)
    · by_cases hEq : B.absId = A.absId
      · have hBA := eq_of_mem_abs_of_uniqueAbsAt hA huniq hB hEq
        subst B
        have hcon' : ({ A with vals := pre ++ [.borrowShr ℓ₀] ++ suf } : RegionAbs).containsBorrowShrRes ℓ = Bool.true := by
          simp only [RegionAbs.containsBorrowShrRes, hvals, List.any_append, List.any_cons, List.any_nil,
            Val.containsBorrowShrRes, Bool.or_false, Bool.or_eq_true] at hcon ⊢
          rcases hcon with (h₁ | h₂ | h₂) | h₃
          · exact Or.inl (Or.inl h₁)
          · exact Or.inl (Or.inr h₂)
          · exact Or.inl (Or.inr h₂)
          · exact Or.inr h₃
        exact Or.inr (Or.inr ⟨_, hmem', hcon'⟩)
      · exact Or.inr (Or.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hEq]⟩, hcon⟩)
  | @reborrowSharedBorrow Ω_a Ω_mid Ω₂ Ω_end h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hloan hpart hfreshLoan _ hupd hrew _ _ huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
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
        (As := [{ absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }]) (ℓ := ℓ)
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
  | @absClearValue Ω_a A v pre suf hA hplain hvals huniq =>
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
  | @absDeconstructPair Ω_a A v₀ v₁ pre suf hA hvals _ _ huniq =>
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
  | @absDeconstructSum Ω_a A w₀ v τ pre suf hA hw hvals _ huniq =>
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
  | @anonValue Ω_a u v hfreshAnon hclear =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hnlb := Val.hasNoLoansOrBorrows_of_isAnonClearable hclear
    have hno := Val.containsLoan_eq_false_of_hasNoLoansOrBorrows hnlb
    obtain ⟨hbm_set, hbs_set⟩ := State.set_borrows_of_none (w := v) (ℓ := ℓ) hfreshAnon
    exact ⟨hinv.1.imp hbm_set hbs_set,
      State.set_not_containsLoanMut hinv.2.1 (Val.containsLoanMut_eq_false_of_containsLoan_false (hno ℓ)),
      State.set_not_containsLoanShr hinv.2.2.1 (Val.containsLoanShr_eq_false_of_containsLoan_false (hno ℓ)),
      ⟨S, hS_not, hS_cl.set_unnamed (Val.closedUnder_of_hasNoLoansOrBorrows hnlb)⟩⟩
  | @absPerm Ω_a A vals' hA hperm huniq =>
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
  | @substLoan Ω_a ℓ_new ℓ_old hfresh hvalid =>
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

private theorem Val.canEndMutBor_of_lookup' {v u : Val} {vh : ValHole}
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

private theorem Val.lookup_prepend_none_of_loanMut {ℓ₀ : Loan} {τ : Ty} (δ₀ : ValStep) (vh' : ValHole) :
    (Val.loanMut ℓ₀ τ).lookup (Hole.ValHole.prepend δ₀ vh') = none := by
  induction vh' with
  | here => cases δ₀ <;> rfl
  | step vh' δ ih => cases δ <;> simp [Hole.ValHole.prepend, Val.lookup, ih]

private theorem Val.lookup_prepend_none_of_borrowRes {ℓ₀ : Loan} (δ₀ : ValStep) (vh' : ValHole) :
    (Val.borrowRes ℓ₀).lookup (Hole.ValHole.prepend δ₀ vh') = none := by
  induction vh' with
  | here => cases δ₀ <;> rfl
  | step vh' δ ih => cases δ <;> simp [Hole.ValHole.prepend, Val.lookup, ih]

private theorem Hole.disjoint_of_endMutBorrow {Ω : State} {h_loan h_borrow : Hole} {ℓ₀ : Loan} {τ : Ty} {v : Val}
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

private theorem Hole.disjoint_of_activateReserved {Ω : State} {h_loan h_borrow : Hole} {ℓ₀ : Loan} {v : Val}
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ₀))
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

private theorem ReleaseAbsVals.ext_preserve {ℓ : Loan} {S : Loan → Prop} {Ω₀ Ω₁ : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω₀ vs Ω₁)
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
  | @plain _ _ v rest hplain _ ih =>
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
  | @sharedBorrow Ω_a _ ℓ₀ rest u hfresh _ ih =>
    obtain ⟨hbm_set, hbs_set⟩ := State.set_borrows_of_none (w := .borrowShr ℓ₀) (ℓ := ℓ) hfresh
    apply ih _ (State.set_not_containsLoanMut hnlm rfl) (State.set_not_containsLoanShr hnls rfl)
      (fun w hw => hvs_nl w (List.mem_cons_of_mem _ hw)) (hcl.set_unnamed trivial)
    rcases hbor with (h | ⟨w, hw, hc⟩) | (h | ⟨w, hw, hc⟩)
    · exact Or.inl (Or.inl (hbm_set h))
    · rcases List.mem_cons.mp hw with rfl | hw
      · simp [Val.containsBorrowMut] at hc
      · exact Or.inl (Or.inr ⟨w, hw, hc⟩)
    · exact Or.inr (Or.inl (hbs_set h))
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inl (Or.inl ⟨.unnamed u, .borrowShr ℓ₀, by simp, hc⟩))
      · exact Or.inr (Or.inr ⟨w, hw, hc⟩)
  | @mutBorrow Ω_a _ ℓ₀ v' rest u σ τ hfreshAnon _ _ _ _ hv' ih =>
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

private theorem ExtBorrowInv.of_reorg {m : SymMode} {ℓ : Loan} {Ω₁ Ω₂ : State}
    (hreorg : Reorg m Ω₁ Ω₂) (hinv : ExtBorrowInv ℓ Ω₁) :
    ExtBorrowInv ℓ Ω₂ := by
  induction hreorg with
  | none => exact hinv
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hinv)
  | @endMutBorrow Ω_a Ω_mid Ω_b h_loan h_borrow ℓ₀ τ v hloan hbor _ hnotInAbs hvalid hupd₁ hupd₂ _ _ huniq =>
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
  | @endSharedReservedBorrow Ω_a Ω_b h h_loan ℓ₀ v v' hlook hv _ hnotInAbs hloan hupd =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    have hne₀ : ℓ ≠ ℓ₀ := fun hEq =>
      hinv.2.2.1 (State.containsLoanShr_of_lookup_val hloan (by simp [Val.containsLoanShr, hEq]))
    have huniq : h.UniqueAbsIn Ω_a := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
    exact ExtBorrowInv.of_update_preserve hinv ⟨hS_not, hS_cl⟩ hS_not huniq hlook hupd trivial
      (fun _ _ => Iff.rfl) (fun _ _ hc => by simp [Val.containsLoan] at hc) rfl rfl
      (fun hc => by rcases hv with rfl | rfl <;> simp [Val.containsBorrowMut] at hc)
      (fun hc => by rcases hv with rfl | rfl <;> simp [Val.containsBorrowShrRes, beq_false_of_ne hne₀] at hc)
  | @endSharedLoan Ω_a Ω_b h ℓ₀ v hlook _ hupd _ huniq =>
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
  | @activateReserved Ω_a _ _ Ω₃ Ω_b h_loan h_borrow ℓ₀ τ v hloan hbor hloanNotAbs hborNotAbs hvalid _ _ _ _ hupd₁ hupd₂ _ =>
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
  | @expandPair Ω_a Ω_b h σ σ₀ σ₁ τ₀ τ₁ _ hlook _ _ _ hupd huniq =>
    obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
    exact ExtBorrowInv.of_update_preserve hinv ⟨hS_not, hS_cl⟩ hS_not huniq hlook hupd ⟨trivial, trivial⟩
      (fun _ _ => Iff.rfl) (fun _ _ hc => by simp [Val.containsLoan] at hc) rfl rfl
      (fun hc => by simp [Val.containsBorrowMut] at hc)
      (fun hc => by simp [Val.containsBorrowShrRes] at hc)
  | @endAbstraction Ω_a Ω_b A _ hA hrel huniq =>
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

private theorem CopyVal.ext_props {m : SymMode} {Ω : State} {v v' : Val}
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

private theorem ExtBorrowInv.of_evalOp_closed {m : SymMode} {ℓ : Loan} {S : Loan → Prop}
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

private theorem ExtBorrowInv.of_evalOp {m : SymMode} {ℓ : Loan} {Ω₁ Ω₂ : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₁ op v Ω₂) (hinv : ExtBorrowInv ℓ Ω₁) :
    ExtBorrowInv ℓ Ω₂ := by
  obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
  exact (ExtBorrowInv.of_evalOp_closed heval hinv hS_not hS_cl).1

private theorem ExtBorrowInv.of_evalArgs_closed {m : SymMode} {ℓ : Loan} {S : Loan → Prop}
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

private theorem ExtBorrowInv.of_evalArgs {m : SymMode} {ℓ : Loan}
    {Ω₁ Ω₂ : State} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω₁ ops vs Ω₂) (hinv : ExtBorrowInv ℓ Ω₁) :
    ExtBorrowInv ℓ Ω₂ := by
  obtain ⟨S, hS_not, hS_cl⟩ := hinv.2.2.2
  exact (ExtBorrowInv.of_evalArgs_closed hargs hinv hS_not hS_cl).1

private theorem ExtBorrowInv.of_evalRval_closed {m : SymMode} {ℓ : Loan}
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

private theorem ExtBorrowInv.of_evalRval {m : SymMode} {ℓ : Loan}
    {Ω₁ Ω₂ : State} {rv : Rval} {v : Val}
    (hrv : EvalRval m Ω₁ rv v Ω₂) (hinv : ExtBorrowInv ℓ Ω₁) :
    ExtBorrowInv ℓ Ω₂ :=
  (ExtBorrowInv.of_evalRval_closed hrv hinv).1

private theorem Val.substSym_ext_props {σ : SymId} {w u : Val} {ℓ : Loan} {S : Loan → Prop}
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
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ | borrowRes _ =>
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

private theorem ExtBorrowInv.of_substSym {ℓ : Loan} {Ω : State} {σ : SymId} {w : Val}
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

private theorem ExtBorrowInv.of_set_unnamed {ℓ : Loan} {S : Loan → Prop} {Ω : State} {u : Unnamed} {w : Val}
    (hinv : ExtBorrowInv ℓ Ω) (hS_not : ¬ S ℓ) (hcl : Ω.ClosedFor S)
    (hfresh : Ω (.unnamed u) = none) (hw_cl : w.closedUnder S)
    (hw_nlm : w.containsLoanMut ℓ = Bool.false) (hw_nls : w.containsLoanShr ℓ = Bool.false) :
    ExtBorrowInv ℓ (Ω.set (.unnamed u) w) := by
  obtain ⟨hbm, hbs⟩ := State.set_borrows_of_none (w := w) (ℓ := ℓ) hfresh
  exact ⟨hinv.1.imp hbm hbs,
    State.set_not_containsLoanMut hinv.2.1 hw_nlm,
    State.set_not_containsLoanShr hinv.2.2.1 hw_nls,
    ⟨S, hS_not, hcl.set_unnamed hw_cl⟩⟩

private theorem ProjInput.flatten_ext_props {ρ : RegionVar} {v : Val} {τ : Ty} {v' : Val}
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

private theorem ProjInputs.flatMap_ext_props {ρ : RegionVar} {vs : List Val} {τs : List Ty} {vs' : List Val}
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

private theorem ProjOutput.ext_props {Ω : State} {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val}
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

private theorem ExtBorrowInv.of_symEvalStmt {prog : Prog} {ℓ : Loan}
    {Ω : State} {s : Stmt} {S_out : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s S_out) (hinv : ExtBorrowInv ℓ Ω) :
    ∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S_out → ExtBorrowInv ℓ Ω' := by
  refine (@SymEvalStmt.rec prog
    (fun Ω s S_out _ =>
      ExtBorrowInv ℓ Ω → ∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S_out → ExtBorrowInv ℓ Ω')
    (fun S₀ s₁ S_out _ =>
      ∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S_out →
        ∃ r₀ Ω₀, (r₀, Ω₀) ∈ S₀ ∧ (ExtBorrowInv ℓ Ω₀ → ExtBorrowInv ℓ Ω'))
    (fun S_body s S_out _ =>
      ∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S_out →
        ∃ r₀ Ω₀, (r₀, Ω₀) ∈ S_body ∧ (ExtBorrowInv ℓ Ω₀ → ExtBorrowInv ℓ Ω'))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    Ω s S_out heval) hinv
  · -- reorg
    intro Ω₀ Ω₁ s S_out hreorg _ ih hinv₀ r Ω' hmem
    exact ih (hinv₀.of_reorg hreorg) hmem
  · -- skip
    intro Ω₀ hinv₀ r Ω' hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact hinv₀
  · -- seq
    intro Ω₀ s₀ s₁ S₀ S_out _ _ ih₀ ih_cont hinv₀ r Ω' hmem
    obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_cont hmem
    exact hstep (ih₀ hinv₀ hmem₀)
  · -- ifTrue
    intro Ω₀ Ω₁ op s₀ s₁ S_out hcond _ ih hinv₀ r Ω' hmem
    exact ih (hinv₀.of_evalOp hcond) hmem
  · -- ifFalse
    intro Ω₀ Ω₁ op s₀ s₁ S_out hcond _ ih hinv₀ r Ω' hmem
    exact ih (hinv₀.of_evalOp hcond) hmem
  · -- ifSymbolic
    intro Ω₀ Ω₁ op v σ s₀ s₁ S₀ S₁ hcond _ _ _ ih₀ ih₁ hinv₀ r Ω' hmem
    have hinv₁ := hinv₀.of_evalOp hcond
    rcases List.mem_append.mp hmem with hmem₀ | hmem₁
    · exact ih₀ (hinv₁.of_substSym rfl) hmem₀
    · exact ih₁ (hinv₁.of_substSym rfl) hmem₁
  · -- matchSum
    intro Ω₀ p s₀ s₁ s v S_out _ _ _ ih hinv₀ r Ω' hmem
    exact ih hinv₀ hmem
  · -- matchSymbolic
    intro Ω₀ p v σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ _ _ _ _ _ _ ih₀ ih₁ hinv₀ r Ω' hmem
    rcases List.mem_append.mp hmem with hmem₀ | hmem₁
    · exact ih₀ (hinv₀.of_substSym rfl) hmem₀
    · exact ih₁ (hinv₀.of_substSym rfl) hmem₁
  · -- output
    intro Ω₀ p v v' _ _ hinv₀ r Ω' hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact hinv₀
  · -- assign
    intro Ω₀ Ω₁ Ω₂ p rv h v v_p u hrv hres hlook _ hupd hfresh _ _ hinv₀ r Ω' hmem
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
    intro Ω₀ hinv₀ r Ω' hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, rfl⟩; exact hinv₀
  · -- panic
    intro Ω₀ hinv₀ r Ω' hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, rfl⟩; exact hinv₀
  · -- brk
    intro Ω₀ i hinv₀ r Ω' hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, rfl⟩; exact hinv₀
  · -- cont
    intro Ω₀ i hinv₀ r Ω' hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, rfl⟩; exact hinv₀
  · -- loop
    intro Ω₀ s S_body S_out _ _ ih_body ih_cont hinv₀ r Ω' hmem
    obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_cont hmem
    exact hstep (ih_body hinv₀ hmem₀)
  · -- callSymbolic
    intro Ω₀ Ω_n Ω_abs Ω₁ dest fnName args fd argVals As v_out v_p h u
      _ hargs hinst habs hres hlook _ hupd hfresh _ _ hinv₀ r Ω' hmem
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
    intro Ω₀ s S₀ S_out _ _ hback ih hinv₀ r Ω' hmem
    obtain ⟨Ω_m, hmem₀, hrel⟩ := hback r Ω' hmem
    exact (ih hinv₀ hmem₀).of_stateRel hrel
  · -- loopFixpoint
    intro Ω₀ Ω_inv s S_body S_exit S_out hinit _ _ hexit _ ih_body ih_cont hinv₀ r Ω' hmem
    obtain ⟨r₀, Ω₁, hmem_e, hstep⟩ := ih_cont hmem
    exact hstep (ih_body (hinv₀.of_stateRel hinit) (hexit r₀ Ω₁ hmem_e))
  · -- SymEvalCont.nil
    intro s₁ r Ω' hmem; simp at hmem
  · -- SymEvalCont.consUnit
    intro Ω₀ rest S₁ S_rest s₁ _ _ ih₁ ih_rest r Ω' hmem
    rcases List.mem_append.mp hmem with hmem₁ | hmem_rest
    · exact ⟨.unit, Ω₀, List.mem_cons_self .., fun hinv₀ => ih₁ hinv₀ hmem₁⟩
    · obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_rest hmem_rest
      exact ⟨r₀, Ω_m, List.mem_cons_of_mem _ hmem₀, hstep⟩
  · -- SymEvalCont.consNonUnit
    intro r₁ Ω₀ rest S_rest s₁ _ _ ih_rest r Ω' hmem
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨r₁, Ω₀, List.mem_cons_self .., id⟩
    · obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_rest htail
      exact ⟨r₀, Ω_m, List.mem_cons_of_mem _ hmem₀, hstep⟩
  · -- SymEvalLoopCont.nil
    intro s r Ω' hmem; simp at hmem
  · -- SymEvalLoopCont.consBreakInner
    intro Ω₀ rest S_rest s _ ih_rest r Ω' hmem
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.brk 0, Ω₀, List.mem_cons_self .., id⟩
    · obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_rest htail
      exact ⟨r₀, Ω_m, List.mem_cons_of_mem _ hmem₀, hstep⟩
  · -- SymEvalLoopCont.consBreakOuter
    intro i Ω₀ rest S_rest s _ ih_rest r Ω' hmem
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.brk (i + 1), Ω₀, List.mem_cons_self .., id⟩
    · obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_rest htail
      exact ⟨r₀, Ω_m, List.mem_cons_of_mem _ hmem₀, hstep⟩
  · -- SymEvalLoopCont.consContinueInner
    intro Ω₀ rest S_loop S_rest s _ _ ih_loop ih_rest r Ω' hmem
    rcases List.mem_append.mp hmem with hmem_loop | hmem_rest
    · exact ⟨.cont 0, Ω₀, List.mem_cons_self .., fun hinv₀ => ih_loop hinv₀ hmem_loop⟩
    · obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_rest hmem_rest
      exact ⟨r₀, Ω_m, List.mem_cons_of_mem _ hmem₀, hstep⟩
  · -- SymEvalLoopCont.consContinueOuter
    intro i Ω₀ rest S_rest s _ ih_rest r Ω' hmem
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.cont (i + 1), Ω₀, List.mem_cons_self .., id⟩
    · obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_rest htail
      exact ⟨r₀, Ω_m, List.mem_cons_of_mem _ hmem₀, hstep⟩
  · -- SymEvalLoopCont.consPanic
    intro Ω₀ rest S_rest s _ ih_rest r Ω' hmem
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.panic, Ω₀, List.mem_cons_self .., id⟩
    · obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_rest htail
      exact ⟨r₀, Ω_m, List.mem_cons_of_mem _ hmem₀, hstep⟩
  · -- SymEvalLoopCont.consReturn
    intro Ω₀ rest S_rest s _ ih_rest r Ω' hmem
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.ret, Ω₀, List.mem_cons_self .., id⟩
    · obtain ⟨r₀, Ω_m, hmem₀, hstep⟩ := ih_rest htail
      exact ⟨r₀, Ω_m, List.mem_cons_of_mem _ hmem₀, hstep⟩












theorem MergeAbs.containsLoanShr_of_cancelled_shared {A₀ A₁ A : RegionAbs} {ℓ : Loan}
    (hm : MergeAbs A₀ A₁ A)
    (h1 : A₁.containsBorrowShrRes ℓ = Bool.true)
    (hA : A.containsBorrowShrRes ℓ = Bool.false) :
    A₀.containsLoanShr ℓ = Bool.true := by
  induction hm with
  | union B₀ B₁ _ =>
    simp only [RegionAbs.containsBorrowShrRes, List.any_append, Bool.or_eq_false_iff] at hA
    unfold RegionAbs.containsBorrowShrRes at h1; rw [hA.2] at h1; cases h1
  | @mutCancel B₀ B₁ B ℓ' τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have hc : ({ B₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowShrRes ℓ = true := by
      simp only [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, List.any_cons, List.any_nil,
        Val.containsBorrowShrRes, Bool.or_false] at h1 ⊢
      exact h1
    have h₀ := ih hc hA
    simp only [RegionAbs.containsLoanShr, hvals₀, List.any_append, List.any_cons, List.any_nil,
      Val.containsLoanShr, Bool.or_false] at h₀ ⊢
    exact h₀
  | @sharedCancel B₀ B₁ B ℓ' v pre₁ suf₁ hloan hvals₁ _ ih =>
    by_cases hEq : ℓ == ℓ'
    · simp only [RegionAbs.containsLoanShr, List.any_eq_true]
      exact ⟨.loanShr ℓ' v, hloan, by simp [Val.containsLoanShr, hEq]⟩
    · have hc : ({ B₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowShrRes ℓ = true := by
        simp only [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowShrRes, hEq, Bool.or_false] at h1 ⊢
        exact h1
      exact ih hc hA

structure CallFrameSubst (sub : IdSubst) (Ω_init Ω_f : State) : Prop where
  inj : sub.Injective
  var_eq : sub.var = id
  freshSym : ∀ σ : SymId, Ω_f.FreshSym (sub.sym σ)
  freshAbsId : ∀ absId : AbsId, Ω_f.FreshAbsId (sub.absId absId)
  freshUnnamed : ∀ u : Unnamed, Ω_f (.unnamed (sub.unnamed u)) = none
  disj_var : ∀ x : Var, Ω_f (.var x) = none ∨ Ω_init (.var x) = none
  extBorrow : ∀ ℓ : Loan, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω_init
  noLoanShr_f_of_borrowMut : ∀ ℓ : Loan, Ω_init.containsBorrowMut ℓ = true → ¬ Ω_f.containsLoanShr (sub.loan ℓ)
  noLoanMut_f_of_borrowShrRes : ∀ ℓ : Loan, Ω_init.containsBorrowShrRes ℓ = true → ¬ Ω_f.containsLoanMut (sub.loan ℓ)
  noBorrowMut_f : ∀ ℓ : Loan, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ¬ Ω_f.containsBorrowMut (sub.loan ℓ)
  noBorrowShrRes_f_of_borrowMut : ∀ ℓ : Loan, Ω_init.containsBorrowMut ℓ = true → ¬ Ω_f.containsBorrowShrRes (sub.loan ℓ)

theorem CallFrameSubst.disjoint {sub : IdSubst} {Ω_init Ω_f Ω₁ : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hdom : ∀ x : Var, Ω₁ (.var x) = none ↔ Ω_init (.var x) = none) :
    Ω_f.Disjoint (Ω₁.applySubst sub) := by
  refine ⟨fun id' => ?_, fun absId' => ?_⟩
  · cases id' with
    | var x =>
      rcases hcall.disj_var x with hf | hl
      · exact Or.inl hf
      · right
        have h₁ : Ω₁ (.var x) = none := (hdom x).mpr hl
        have h := Ω₁.applySubst_apply hcall.inj (.var x)
        simp only [IdSubst.applyIdent, hcall.var_eq, id_eq, h₁, Option.map_none] at h
        exact h
    | unnamed u' =>
      cases hget : (Ω₁.applySubst sub) (.unnamed u') with
      | none => exact Or.inr rfl
      | some w =>
        obtain ⟨i₀, _, hi₀, _, _⟩ := State.applySubst_apply_of_some hcall.inj hget
        cases i₀ with
        | var x₀ => simp [IdSubst.applyIdent] at hi₀
        | unnamed u₀ =>
          simp only [IdSubst.applyIdent, Ident.unnamed.injEq] at hi₀
          subst hi₀
          exact Or.inl (hcall.freshUnnamed u₀)
  · by_cases hex : ∃ A ∈ Ω₁.abs, sub.absId A.absId = absId'
    · obtain ⟨A, _, rfl⟩ := hex
      exact Or.inl (hcall.freshAbsId A.absId)
    · right
      rintro ⟨A', hA', hEq⟩
      simp only [State.applySubst_abs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      exact hex ⟨A, hA, hEq⟩
theorem CallFrameSubst.freshLoan_of_fresh {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} (hf : Ω.FreshLoan ℓ) : Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · exact False.elim (ExtBorrowInv.not_freshLoan (hinv ℓ hnot) hf)

theorem CallFrameSubst.freshLoan_of_loanMut {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} (hf : Ω.containsLoanMut ℓ = true) : Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · have hf_false := (hinv ℓ hnot).2.1
    rw [hf] at hf_false
    contradiction

theorem CallFrameSubst.not_containsLoanShr_f_of_loanShr {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} (hf : Ω.containsLoanShr ℓ = true) : ¬ Ω_f.containsLoanShr (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact State.not_containsLoanShr_of_freshLoan hnot
  · have hf_false := (hinv ℓ hnot).2.2.1
    rw [hf] at hf_false
    contradiction

theorem CallFrameSubst.not_containsLoanMut_f_of_loanShr {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} (hf : Ω.containsLoanShr ℓ = true) : ¬ Ω_f.containsLoanMut (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact State.not_containsLoanMut_of_freshLoan hnot
  · have hf_false := (hinv ℓ hnot).2.2.1
    rw [hf] at hf_false
    contradiction

theorem CallFrameSubst.not_containsBorrowMut_f_of_loanShr {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} (hf : Ω.containsLoanShr ℓ = true) : ¬ Ω_f.containsBorrowMut (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact State.not_containsBorrowMut_of_freshLoan hnot
  · have hf_false := (hinv ℓ hnot).2.2.1
    rw [hf] at hf_false
    contradiction

theorem CallFrameSubst.not_containsBorrowShrRes_f_of_loanShr {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} (hf : Ω.containsLoanShr ℓ = true) : ¬ Ω_f.containsBorrowShrRes (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact State.not_containsBorrowShrRes_of_freshLoan hnot
  · have hf_false := (hinv ℓ hnot).2.2.1
    rw [hf] at hf_false
    contradiction


theorem CallFrameSubst.not_containsLoanShr_f_of_borrowMut {sub : IdSubst} {Ω_init Ω_f : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f) {ℓ : Loan} (h : Ω_init.containsBorrowMut ℓ = true) :
    ¬ Ω_f.containsLoanShr (sub.loan ℓ) := by
  exact hcall.noLoanShr_f_of_borrowMut ℓ h

theorem CallFrameSubst.not_containsLoanMut_f_of_borrowShrRes {sub : IdSubst} {Ω_init Ω_f : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f) {ℓ : Loan} (h : Ω_init.containsBorrowShrRes ℓ = true) :
    ¬ Ω_f.containsLoanMut (sub.loan ℓ) := by
  exact hcall.noLoanMut_f_of_borrowShrRes ℓ h

theorem CallFrameSubst.not_containsBorrowMut_f {sub : IdSubst} {Ω_init Ω_f : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f) (ℓ : Loan) :
    ¬ Ω_f.containsBorrowMut (sub.loan ℓ) := by
  by_cases h : Ω_f.FreshLoan (sub.loan ℓ)
  · exact State.not_containsBorrowMut_of_freshLoan h
  · exact hcall.noBorrowMut_f ℓ h

theorem CallFrameSubst.not_containsBorrowShrRes_f_of_borrowMut {sub : IdSubst} {Ω_init Ω_f : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f) (ℓ : Loan) (h_mut : Ω_init.containsBorrowMut ℓ = true) :
    ¬ Ω_f.containsBorrowShrRes (sub.loan ℓ) := by
  by_cases hfresh : Ω_f.FreshLoan (sub.loan ℓ)
  · exact State.not_containsBorrowShrRes_of_freshLoan hfresh
  · exact hcall.noBorrowShrRes_f_of_borrowMut ℓ h_mut



theorem CallFrameSubst.freshLoan_of_abs_loanMut {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} {A : RegionAbs} (hA : Ω.findAbs? A.absId = some A) (hf : A.containsLoanMut ℓ = true) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · exact False.elim ((hinv ℓ hnot).2.1 (Or.inr ⟨A, List.mem_of_find?_eq_some hA, hf⟩))

theorem CallFrameSubst.freshLoan_of_abs_loanShr {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} {A : RegionAbs} (hA : Ω.findAbs? A.absId = some A) (hf : A.containsLoanShr ℓ = true) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · exact False.elim ((hinv ℓ hnot).2.2.1 (Or.inr ⟨A, List.mem_of_find?_eq_some hA, hf⟩))

theorem CallFrameSubst.freshLoan_of_env_loanMut {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} {id : Ident} {v : Val} (hid : Ω id = some v) (hf : v.containsLoanMut ℓ = true) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · exact False.elim ((hinv ℓ hnot).2.1 (Or.inl ⟨id, v, hid, hf⟩))

theorem CallFrameSubst.freshLoan_of_env_loanShr {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} {id : Ident} {v : Val} (hid : Ω id = some v) (hf : v.containsLoanShr ℓ = true) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · exact False.elim ((hinv ℓ hnot).2.2.1 (Or.inl ⟨id, v, hid, hf⟩))



theorem CallFrameSubst.freshLoan_of_lookup_loanMut {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} {h : Hole} {v : Val} (hlook : Ω.lookup h = some v) (hf : v.containsLoanMut ℓ = true) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · exact False.elim ((hinv ℓ hnot).2.1 (State.containsLoanMut_of_lookup_val hlook hf))

theorem CallFrameSubst.freshLoan_of_lookup_loanShr {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} {h : Hole} {v : Val} (hlook : Ω.lookup h = some v) (hf : v.containsLoanShr ℓ = true) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · exact False.elim ((hinv ℓ hnot).2.2.1 (State.containsLoanShr_of_lookup_val hlook hf))


theorem CallFrameSubst.freshLoan_of_lookup_loanMut_exact {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} {h : Hole} {v : Val} {τ : Ty} (hlook : Ω.lookup h = some (.loanMut ℓ τ)) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  apply hcall.freshLoan_of_lookup_loanMut hinv hlook
  simp [Val.containsLoanMut]

theorem CallFrameSubst.freshLoan_of_lookup_loanShr_exact {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} {h : Hole} {v : Val} (hlook : Ω.lookup h = some (.loanShr ℓ v)) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  apply hcall.freshLoan_of_lookup_loanShr hinv hlook
  simp [Val.containsLoanShr]


theorem CallFrameSubst.freshLoan_of_applySubst {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} (hfresh : (Ω.applySubst sub).FreshLoan (sub.loan ℓ)) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  have hf : Ω.FreshLoan ℓ := mt (State.containsLoan_applySubst_iff hcall.inj Ω ℓ).mpr hfresh
  exact hcall.freshLoan_of_fresh hinv hf


theorem CallFrameSubst.freshLoan_of_validSubstLoan {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} (hvalid : Ω.ValidSubstLoan ℓ) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · have hc := hinv ℓ hnot
    rcases hvalid with ⟨hlm, _⟩ | ⟨hls, _⟩
    · exact False.elim (hc.2.1 hlm)
    · exact False.elim (hc.2.2.1 hls)

macro "solve_borrow_f" : tactic => `(tactic| (
  first
  | apply CallFrameSubst.freshLoan_of_fresh <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_loanMut <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_abs_loanMut <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_abs_loanShr <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_env_loanMut <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_env_loanShr <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_lookup_loanMut_exact <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_lookup_loanShr_exact <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_applySubst <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_validSubstLoan <;> solve_by_elim
  | apply CallFrameSubst.not_containsLoanShr_f_of_loanShr <;> solve_by_elim
  | apply CallFrameSubst.not_containsLoanMut_f_of_loanShr <;> solve_by_elim
  | apply CallFrameSubst.not_containsBorrowMut_f_of_loanShr <;> solve_by_elim
  | apply CallFrameSubst.not_containsBorrowShrRes_f_of_loanShr <;> solve_by_elim
  | apply CallFrameSubst.not_containsLoanShr_f_of_borrowMut <;> solve_by_elim
  | apply CallFrameSubst.not_containsLoanMut_f_of_borrowShrRes <;> solve_by_elim
  | apply CallFrameSubst.not_containsBorrowMut_f <;> solve_by_elim
  | apply CallFrameSubst.not_containsBorrowShrRes_f <;> solve_by_elim
))

-- FIXME: Adapted from Hole.uniqueAbsIn_frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem Hole.uniqueAbsIn_frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f Ω_a : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f) {h : Hole} (huniq : h.UniqueAbsIn Ω_a) :
    (h.applySubst sub).UniqueAbsIn (Ω_f.union (Ω_a.applySubst sub)) := by
  unfold Hole.UniqueAbsIn at huniq ⊢
  rw [Hole.absId?_applySubst]
  cases ha : h.absId? with
  | none => trivial
  | some a =>
    rw [ha] at huniq
    simp only [Option.map_some]
    rw [State.uniqueAbsAt_union_right (havoid.freshAbsId a)]
    exact (State.uniqueAbsAt_applySubst havoid.inj Ω_a a).mpr huniq

-- FIXME: Adapted from SharedReborrowVal.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem SharedReborrowVal.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {Ω_a : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω_a v v_k v_f splits) :
    SharedReborrowVal (Ω_f.union (Ω_a.applySubst sub))
      (v.applySubst sub) (v_k.applySubst sub) (v_f.applySubst sub)
      (splits.map (fun p => (sub.loan p.1, sub.loan p.2))) := by
  have hinj := havoid.inj
  induction h with
  | lit l => exact .lit l
  | borrowShr ℓ => exact .borrowShr (sub.loan ℓ)
  | sym hplain hfresh hsize hty =>
    exact .sym (by simpa using hplain)
      (State.FreshSym.union (havoid.freshSym _) (hfresh.applySubst hinj))
      (by simpa using hsize) (by simp [hty])
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | @pair a a_k a_f b b_k b_f _ _ _ _ hdisj ih₁ ih₂ =>
    rw [List.map_append]
    refine .pair ih₁ ih₂ (fun σ' => ?_)
    by_cases hcon : (a_f.applySubst sub).containsSym σ' = Bool.true
    · obtain ⟨σ, rfl, hσ⟩ := Val.containsSym_of_applySubst hcon
      rcases hdisj σ with h₁ | h₂
      · rw [h₁] at hσ; cases hσ
      · right; rwa [Val.containsSym_applySubst hinj.sym]
    · left; exact Bool.not_eq_true _ |>.mp hcon
  | loanShr_keep _ ih => exact .loanShr_keep ih
  | loanShr_fresh _ ih => exact .loanShr_fresh ih
  | loanShr_split_keep _ ih => exact .loanShr_split_keep ih
  | loanShr_split_fresh _ ih => exact .loanShr_split_fresh ih

-- FIXME: Adapted from RewriteBorrowShr.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem RewriteBorrowShr.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {ℓ₀ ℓ₁ : Loan} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω_a Ω_b)
    (hdom : ∀ x : Var, Ω_a (.var x) = none ↔ Ω_l (.var x) = none) :
    RewriteBorrowShr (sub.loan ℓ₀) (sub.loan ℓ₁)
      (Ω_f.union (Ω_a.applySubst sub)) (Ω_f.union (Ω_b.applySubst sub)) := by
  have hinj := havoid.inj
  induction hrew with
  | refl => exact .refl _
  | @step Ω_mid Ω_next h hprev hlook hupd huniq ih =>
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hprev.eq_none_iff (.var x)).symm.trans (hdom x)
    have hdisj := havoid.disjoint hdom_mid
    have hlook_sub : (Ω_mid.applySubst sub).lookup (h.applySubst sub) =
        some (.borrowShr (sub.loan ℓ₀)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub := State.update_applySubst hinj hupd
    exact .step ih (State.lookup_union_right hdisj hlook_sub)
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)

-- FIXME: Adapted from RewriteBorrowShrRes.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem RewriteBorrowShrRes.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {ℓ₀ ℓ₁ : Loan} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω_a Ω_b)
    (hdom : ∀ x : Var, Ω_a (.var x) = none ↔ Ω_l (.var x) = none) :
    RewriteBorrowShrRes (sub.loan ℓ₀) (sub.loan ℓ₁)
      (Ω_f.union (Ω_a.applySubst sub)) (Ω_f.union (Ω_b.applySubst sub)) := by
  have hinj := havoid.inj
  induction hrew with
  | refl => exact .refl _
  | @stepShr Ω_mid Ω_next h hprev hlook hupd huniq ih =>
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hprev.eq_none_iff (.var x)).symm.trans (hdom x)
    have hdisj := havoid.disjoint hdom_mid
    have hlook_sub : (Ω_mid.applySubst sub).lookup (h.applySubst sub) =
        some (.borrowShr (sub.loan ℓ₀)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub := State.update_applySubst hinj hupd
    exact .stepShr ih (State.lookup_union_right hdisj hlook_sub)
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @stepRes Ω_mid Ω_next h hprev hlook hupd huniq ih =>
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hprev.eq_none_iff (.var x)).symm.trans (hdom x)
    have hdisj := havoid.disjoint hdom_mid
    have hlook_sub : (Ω_mid.applySubst sub).lookup (h.applySubst sub) =
        some (.borrowRes (sub.loan ℓ₀)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub := State.update_applySubst hinj hupd
    exact .stepRes ih (State.lookup_union_right hdisj hlook_sub)
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)

theorem RewriteBorrowShrList.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {splits : List (Loan × Loan)} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShrList splits Ω_a Ω_b)
    (hdom : ∀ x : Var, Ω_a (.var x) = none ↔ Ω_l (.var x) = none) :
    RewriteBorrowShrList (splits.map (fun p => (sub.loan p.1, sub.loan p.2)))
      (Ω_f.union (Ω_a.applySubst sub)) (Ω_f.union (Ω_b.applySubst sub)) := by
  induction hrew with
  | nil => exact .nil _
  | cons hhead _ ih =>
    exact .cons (hhead.frame_applySubst_of_callFrame havoid hdom)
      (ih (fun x => (hhead.eq_none_iff (.var x)).symm.trans (hdom x)))

-- FIXME: Adapted from StateRel.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem StateRel.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {Ω₁ Ω₂ : State} (hrel : StateRel Ω₁ Ω₂)
    (hdom : ∀ x : Var, Ω₁ (.var x) = none ↔ Ω_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₁) :
    StateRel (Ω_f.union (Ω₁.applySubst sub)) (Ω_f.union (Ω₂.applySubst sub)) := by
  have hinj := havoid.inj
  induction hrel with
  | refl Ω =>
    exact StateRel.refl _
  | @trans Ω_a Ω_mid Ω_b h₁ _ ih₁ ih₂ =>
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (h₁.var_eq_none_iff x).symm.trans (hdom x)
    exact StateRel.trans (ih₁ hdom hinv) (ih₂ hdom_mid (fun ℓ hnot => ExtBorrowInv.of_stateRel h₁ (hinv ℓ hnot)))
  | @toSymbolic Ω_a Ω_b h v σ τ hlook hplain hfresh hupd hsize hty huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (.sym (sub.sym σ) τ) =
        some (Ω_b.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfresh_u := State.FreshSym.union (havoid.freshSym σ) (hfresh.applySubst hinj)
    exact StateRel.toSymbolic hlook_u (by simp [hplain]) hfresh_u hupd_u (by simp [hsize]) (by simp [hty])
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @moveValue Ω_a Ω_mid h v u τ hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (.bot τ) =
        some (Ω_mid.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfresh_sub : (Ω_mid.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfresh] using Ω_mid.applySubst_apply hinj (.unnamed u)
    have hfresh_u : (Ω_f.union (Ω_mid.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfresh_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    exact StateRel.moveValue hlook_u (by simp [hnoOuter]) (by simp [hnotInBor]) (by simp [hnotInAbs])
      hupd_u hfresh_u (by simp [hsize])
  | @toAbs Ω_a u v As hlook htoAbs hnodup hfresh =>
    have hlook_sub : (Ω_a.applySubst sub) (.unnamed (sub.unnamed u)) = some (v.applySubst sub) := by
      simpa [IdSubst.applyIdent, hlook] using Ω_a.applySubst_apply hinj (.unnamed u)
    have hlook_u : (Ω_f.union (Ω_a.applySubst sub)) (.unnamed (sub.unnamed u)) = some (v.applySubst sub) :=
      State.union_apply_of_right_some hlook_sub
    rw [State.applySubst_pushAbsList, State.applySubst_erase hinj, IdSubst.applyIdent,
      State.union_pushAbsList_right, State.union_erase_right (havoid.freshUnnamed u)]
    refine StateRel.toAbs hlook_u (htoAbs.applySubst hinj) ?_ ?_
    · have hcomp : RegionAbs.absId ∘ RegionAbs.applySubst sub = sub.absId ∘ RegionAbs.absId := rfl
      rw [List.map_map, hcomp, ← List.map_map]
      exact nodup_map_of_injective hinj.absId hnodup
    · intro A' hA'
      rw [List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      exact State.FreshAbsId.union (havoid.freshAbsId A.absId) ((hfresh A hA).applySubst hinj)
  | @mergeAbs Ω_a A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    have hA₀_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A₀.absId) = some (A₀.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA₀]; rfl
    have hA₁_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A₁.absId) = some (A₁.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA₁]; rfl
    have hA₀_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A₀.applySubst sub).absId = some (A₀.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A₀.absId)]
      exact hA₀_sub
    have hA₁_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A₁.applySubst sub).absId = some (A₁.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A₁.absId)]
      exact hA₁_sub
    have huniq₀_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A₀.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A₀.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A₀.absId).mpr huniq₀
    have huniq₁_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A₁.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A₁.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A₁.absId).mpr huniq₁
    have hrem_eq :
        (((Ω_f.union (Ω_a.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId) =
          Ω_f.union (((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId).applySubst sub) := by
      rw [RegionAbs.applySubst_absId, RegionAbs.applySubst_absId,
        State.union_removeAbs_right (havoid.freshAbsId A₀.absId),
        State.union_removeAbs_right (havoid.freshAbsId A₁.absId),
        State.applySubst_removeAbs hinj.absId, State.applySubst_removeAbs hinj.absId]
    have hfreshAbs_u :
        (((Ω_f.union (Ω_a.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshAbsId
          (A.applySubst sub).absId := by
      rw [hrem_eq, RegionAbs.applySubst_absId]
      exact State.FreshAbsId.union (havoid.freshAbsId A.absId) (hfreshAbs.applySubst hinj)
    have hnoDupShr_u : ∀ ℓ' : Loan,
        (A₁.applySubst sub).containsBorrowShrRes ℓ' = Bool.true →
        (A.applySubst sub).containsBorrowShrRes ℓ' = Bool.false →
          ¬ (((Ω_f.union (Ω_a.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).containsLoanShr ℓ' := by
      intro ℓ' h₁ h₂
      obtain ⟨ℓ, rfl, hb₁⟩ := RegionAbs.containsBorrowShrRes_of_applySubst h₁
      rw [RegionAbs.containsBorrowShrRes_applySubst hinj.loan] at h₂
      rw [hrem_eq]
      have hA₀_ls : A₀.containsLoanShr ℓ = true := MergeAbs.containsLoanShr_of_cancelled_shared hmerge hb₁ h₂
      have hfresh_l : Ω_f.FreshLoan (sub.loan ℓ) := CallFrameSubst.freshLoan_of_abs_loanShr havoid hinv hA₀ hA₀_ls
      exact State.not_containsLoanShr_union
        (State.not_containsLoanShr_of_freshLoan hfresh_l)
        (State.not_containsLoanShr_applySubst hinj (hnoDupShr ℓ hb₁ h₂))
    have hnoDupMut_u : ∀ ℓ' : Loan,
        (A₀.applySubst sub).containsLoanMut ℓ' = Bool.true →
        (A.applySubst sub).containsLoanMut ℓ' = Bool.false →
          (((Ω_f.union (Ω_a.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshLoan ℓ' ∧
          (A.applySubst sub).containsLoan ℓ' = Bool.false := by
      intro ℓ' h₁ h₂
      obtain ⟨ℓ, rfl, hlm₀⟩ := RegionAbs.containsLoanMut_of_applySubst h₁
      rw [RegionAbs.containsLoanMut_applySubst hinj.loan] at h₂
      obtain ⟨hf, hA⟩ := hnoDupMut ℓ hlm₀ h₂
      rw [hrem_eq]
      exact ⟨State.FreshLoan.union (by solve_borrow_f) (hf.applySubst hinj),
        by rwa [RegionAbs.containsLoan_applySubst hinj.loan]⟩
    rw [State.applySubst_pushAbs, State.applySubst_removeAbs hinj.absId, State.applySubst_removeAbs hinj.absId,
      State.union_pushAbs_right,
      ← State.union_removeAbs_right (havoid.freshAbsId A₁.absId),
      ← State.union_removeAbs_right (havoid.freshAbsId A₀.absId)]
    exact StateRel.mergeAbs hA₀_u hA₁_u (fun h => hne (hinj.absId h)) (hmerge.applySubst sub)
      huniq₀_u huniq₁_u hfreshAbs_u hnoDupShr_u hnoDupMut_u
  | @clearAbs Ω_a A hA hempty huniq =>
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_removeAbs hinj.absId, ← State.union_removeAbs_right (havoid.freshAbsId A.absId)]
    exact StateRel.clearAbs hA_u (by simp [RegionAbs.applySubst, hempty]) huniq_u
  | @freshMutLoan Ω_a Ω_mid h v ℓ τ u hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (.loanMut (sub.loan ℓ) τ) =
        some (Ω_mid.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hfreshAnon_sub : (Ω_mid.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω_mid.applySubst_apply hinj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω_mid.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    exact StateRel.freshMutLoan hlook_u hfreshLoan_u hupd_u hfreshAnon_u (by simp [hsize])
      (by simp [hnotInShr]) (by simp [hnotInAbs])
  | @freshSharedLoan Ω_a Ω_b h v ℓ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (.loanShr (sub.loan ℓ) (v.applySubst sub)) =
        some (Ω_b.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hnotLoanShr_u : ∀ ℓ₀ w, v.applySubst sub ≠ .loanShr ℓ₀ w := by
      intro ℓ₀ w heq; cases v <;> simp [Val.applySubst] at heq; exact hnotLoanShr _ _ rfl
    have hnotStepShr_u : ∀ h', h.applySubst sub ≠ .step h' .loanShr := by
      intro h' heq
      cases h with
      | id _ | abs _ _ => simp [Hole.applySubst] at heq
      | step h₀ δ =>
        simp only [Hole.applySubst, Hole.step.injEq] at heq
        exact hnotStepShr h₀ (heq.2 ▸ rfl)
    exact StateRel.freshSharedLoan hlook_u hfreshLoan_u hupd_u hnotLoanShr_u
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq) hnotStepShr_u
  | @reborrowMutBorrow Ω_a Ω_mid h ℓ₀ ℓ₁ v τ u hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) =
        some (.borrowMut (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (.borrowMut (sub.loan ℓ₁) (v.applySubst sub)) =
        some (Ω_mid.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hfreshAnon_sub : (Ω_mid.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω_mid.applySubst_apply hinj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω_mid.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    exact StateRel.reborrowMutBorrow hlook_u hfreshLoan_u hupd_u hfreshAnon_u (by simp [hsize])
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @freshSharedBorrow Ω_a h ℓ v u hlook hfreshAnon =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) =
        some (.loanShr (sub.loan ℓ) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hfreshAnon_sub : (Ω_a.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω_a.applySubst_apply hinj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω_a.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    exact StateRel.freshSharedBorrow hlook_u hfreshAnon_u
  | @reborrowSharedLoan Ω_a Ω_mid Ω₂ Ω_end h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h_loan.applySubst sub)
        (.loanShr (sub.loan ℓ₁) (v_fresh.applySubst sub)) =
        some (Ω_mid.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hfreshAbs_u := State.FreshAbsId.union (havoid.freshAbsId absId) (hfreshAbs.applySubst hinj)
    have hnoLoanShr_u := State.not_containsLoanShr_union
      (State.not_containsLoanShr_of_freshLoan (CallFrameSubst.freshLoan_of_lookup_loanShr_exact havoid hinv hlook))
      (State.not_containsLoanShr_applySubst hinj hnoLoanShr)
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (State.update_eq_none_iff hlook hupd (.var x)).trans (hdom x)
    have hrew_u := hrew.frame_applySubst_of_callFrame havoid hdom_mid
    have hdom₂ : ∀ x : Var, Ω₂ (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hrew.eq_none_iff (.var x)).symm.trans (hdom_mid x)
    have hrewSplits_u := hrewSplits.frame_applySubst_of_callFrame havoid hdom₂
    have hnoMut_u : Ω_f.union (Ω_mid.applySubst sub) = Ω_f.union (Ω₂.applySubst sub) ∨
        (¬ (Ω_f.union (Ω₂.applySubst sub)).containsBorrowShrRes (sub.loan ℓ₀) →
          (Ω_f.union (Ω₂.applySubst sub)).FreshLoan (sub.loan ℓ₀)) := by
      rcases hnoMut with rfl | hfn
      · left; rfl
      · right
        intro hnoBor_u
        have hnoBor_end : ¬ Ω₂.containsBorrowShrRes ℓ₀ := by
          intro hb
          have hb_sub : (Ω₂.applySubst sub).containsBorrowShrRes (sub.loan ℓ₀) :=
            (Ω₂.containsBorrowShrRes_applySubst_iff hinj ℓ₀).mpr hb
          apply hnoBor_u
          rcases hb_sub with ⟨id, w, hid, hw⟩ | ⟨B, hB, hBw⟩
          · exact Or.inl ⟨id, w, State.union_apply_of_right_some hid, hw⟩
          · exact Or.inr ⟨B, List.mem_append_right _ hB, hBw⟩
        have hfresh_end : Ω₂.FreshLoan ℓ₀ := hfn hnoBor_end
        exact State.FreshLoan.union (by solve_borrow_f) (hfresh_end.applySubst hinj)
    have hnodupInner_u : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]
      exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner_u : ∀ Ω_c', (Ω_f.union (Ω_a.applySubst sub)).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      have hupd_c_u := State.update_union_right hdisj hlook_sub hupd_c_sub
      rw [hupd_c_u] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      rw [Val.allLoansShr_applySubst, List.mem_map] at hmem'
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := hmem'
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      have h_contains : v.containsLoanShr ℓ_in = true := (Val.mem_allLoansShr_iff (v := v) (ℓ := ℓ_in)).mp hmem_in
      have h_look_contains : (.loanShr ℓ₀ v : Val).containsLoanShr ℓ_in = true := by
        simp only [Val.containsLoanShr, h_contains, Bool.or_true]
      have hfresh_l : Ω_f.FreshLoan (sub.loan ℓ_in) := CallFrameSubst.freshLoan_of_lookup_loanShr havoid hinv hlook h_look_contains
      exact ⟨State.not_containsLoanShr_union
          (State.not_containsLoanShr_of_freshLoan hfresh_l)
          (State.not_containsLoanShr_applySubst hinj h₁),
        State.not_containsLoanMut_union
          (State.not_containsLoanMut_of_freshLoan hfresh_l)
          (State.not_containsLoanMut_applySubst hinj h₂),
        State.not_containsBorrowMut_union
          (State.not_containsBorrowMut_of_freshLoan hfresh_l)
          (State.not_containsBorrowMut_applySubst hinj h₃)⟩
    have hfreshSplits_u : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        (Ω_f.union (Ω_a.applySubst sub)).FreshLoan p.2 := by
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨p₀, hp₀, rfl⟩ := hp
      have hfresh₀ : Ω_a.FreshLoan p₀.2 := hfreshSplits p₀ hp₀
      exact State.FreshLoan.union (by solve_borrow_f) (hfresh₀.applySubst hinj)
    have hneSplits_u : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        p.2 ≠ sub.loan ℓ₁ := by
      intro p hp hEq
      rw [List.mem_map] at hp
      obtain ⟨p₀, hp₀, rfl⟩ := hp
      exact hneSplits p₀ hp₀ (hinj.loan hEq)
    have hnodupSplits_u : ((splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd).Nodup := by
      have hcomp : Prod.snd ∘ (fun p : Loan × Loan => (sub.loan p.1, sub.loan p.2)) = sub.loan ∘ Prod.snd := rfl
      rw [List.map_map, hcomp, ← List.map_map]
      exact nodup_map_of_injective hinj.loan hnodupSplits
    rw [State.applySubst_pushAbs, State.union_pushAbs_right]
    exact StateRel.reborrowSharedLoan hlook_u (hpart.frame_applySubst_of_callFrame havoid)
      hfreshLoan_u hfreshAbs_u hupd_u hnoLoanShr_u hrew_u
      hnoMut_u hnodupInner_u huniqInner_u
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
      hfreshSplits_u hneSplits_u hnodupSplits_u hrewSplits_u
  | @absEndSharedLoan Ω_a Ω_b h ℓ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) =
        some (.loanShr (sub.loan ℓ) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (v.applySubst sub) =
        some (Ω_b.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hnoBor_u := State.not_containsBorrowShrRes_union
      (State.not_containsBorrowShrRes_of_freshLoan (CallFrameSubst.freshLoan_of_lookup_loanShr_exact havoid hinv hlook))
      (State.not_containsBorrowShrRes_applySubst hinj hnoBor)
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    exact StateRel.absEndSharedLoan (by simp [hinAbs]) hlook_u hnoBor_u hupd_u hfreshLoan_u
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @absEndDupSharedBorrow Ω_a A ℓ pre suf hA hvals hloan huniq =>
    have hdisj := havoid.disjoint hdom
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.borrowShr (sub.loan ℓ), .borrowShr (sub.loan ℓ)] ++
        suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, Val.applySubst]
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hloan_u : ∃ h_l' v_l', (Ω_f.union (Ω_a.applySubst sub)).lookup h_l' = some (.loanShr (sub.loan ℓ) v_l') :=
      ⟨h_l.applySubst sub, v_l.applySubst sub,
        State.lookup_union_right hdisj (State.lookup_applySubst_of_eq hinj hlook_l)⟩
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    have hstep := StateRel.absEndDupSharedBorrow hA_u hvals' hloan_u huniq_u
    simpa [RegionAbs.applySubst, Val.applySubst, List.map_append] using hstep
  | @reborrowSharedBorrow Ω_a Ω_mid Ω₂ Ω_end h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hdisj := havoid.disjoint hdom
    have hloan_sub : (Ω_a.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hloan]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h_loan.applySubst sub)
        (.loanShr (sub.loan ℓ₀) (v_keep.applySubst sub)) =
        some (Ω_mid.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hloan_u := State.lookup_union_right hdisj hloan_sub
    have hupd_u := State.update_union_right hdisj hloan_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hfreshAbs_u := State.FreshAbsId.union (havoid.freshAbsId absId) (hfreshAbs.applySubst hinj)
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (State.update_eq_none_iff hloan hupd (.var x)).trans (hdom x)
    have hrew_u := hrew.frame_applySubst_of_callFrame havoid hdom_mid
    have hdom₂ : ∀ x : Var, Ω₂ (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hrew.eq_none_iff (.var x)).symm.trans (hdom_mid x)
    have hrewSplits_u := hrewSplits.frame_applySubst_of_callFrame havoid hdom₂
    have hnodupInner_u : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]
      exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner_u : ∀ Ω_c', (Ω_f.union (Ω_a.applySubst sub)).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      have hupd_c_u := State.update_union_right hdisj hloan_sub hupd_c_sub
      rw [hupd_c_u] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      rw [Val.allLoansShr_applySubst, List.mem_map] at hmem'
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := hmem'
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      have h_contains : v.containsLoanShr ℓ_in = true := (Val.mem_allLoansShr_iff (v := v) (ℓ := ℓ_in)).mp hmem_in
      have h_look_contains : (.loanShr ℓ₀ v : Val).containsLoanShr ℓ_in = true := by
        simp only [Val.containsLoanShr, h_contains, Bool.or_true]
      have hfresh_l : Ω_f.FreshLoan (sub.loan ℓ_in) := CallFrameSubst.freshLoan_of_lookup_loanShr havoid hinv hloan h_look_contains
      exact ⟨State.not_containsLoanShr_union
          (State.not_containsLoanShr_of_freshLoan hfresh_l)
          (State.not_containsLoanShr_applySubst hinj h₁),
        State.not_containsLoanMut_union
          (State.not_containsLoanMut_of_freshLoan hfresh_l)
          (State.not_containsLoanMut_applySubst hinj h₂),
        State.not_containsBorrowMut_union
          (State.not_containsBorrowMut_of_freshLoan hfresh_l)
          (State.not_containsBorrowMut_applySubst hinj h₃)⟩
    have hfreshSplits_u : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        (Ω_f.union (Ω_a.applySubst sub)).FreshLoan p.2 := by
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨p₀, hp₀, rfl⟩ := hp
      have hfresh₀ : Ω_a.FreshLoan p₀.2 := hfreshSplits p₀ hp₀
      exact State.FreshLoan.union (by solve_borrow_f) (hfresh₀.applySubst hinj)
    have hneSplits_u : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        p.2 ≠ sub.loan ℓ₁ := by
      intro p hp hEq
      rw [List.mem_map] at hp
      obtain ⟨p₀, hp₀, rfl⟩ := hp
      exact hneSplits p₀ hp₀ (hinj.loan hEq)
    have hnodupSplits_u : ((splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd).Nodup := by
      have hcomp : Prod.snd ∘ (fun p : Loan × Loan => (sub.loan p.1, sub.loan p.2)) = sub.loan ∘ Prod.snd := rfl
      rw [List.map_map, hcomp, ← List.map_map]
      exact nodup_map_of_injective hinj.loan hnodupSplits
    rw [State.applySubst_pushAbs, State.union_pushAbs_right]
    exact StateRel.reborrowSharedBorrow hloan_u (hpart.frame_applySubst_of_callFrame havoid)
      hfreshLoan_u hfreshAbs_u hupd_u hrew_u hnodupInner_u huniqInner_u
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
      hfreshSplits_u hneSplits_u hnodupSplits_u hrewSplits_u
  | @absClearValue Ω_a A v pre suf hA hplain hvals huniq =>
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [v.applySubst sub] ++ suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals]
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    have hstep := StateRel.absClearValue hA_u (by simp [hplain]) hvals' huniq_u
    simpa [RegionAbs.applySubst, List.map_append] using hstep
  | @absDeconstructPair Ω_a A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.pair (v₀.applySubst sub) (v₁.applySubst sub)] ++
        suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, Val.applySubst]
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    have hstep := StateRel.absDeconstructPair hA_u hvals' (by simp [hplain₀]) (by simp [hplain₁]) huniq_u
    simpa [RegionAbs.applySubst, List.map_append] using hstep
  | @absDeconstructSum Ω_a A w v τ pre suf hA hw hvals hplain huniq =>
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have hw' : w.applySubst sub = .left (v.applySubst sub) τ ∨
        w.applySubst sub = .right (v.applySubst sub) τ := by
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [w.applySubst sub] ++ suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals]
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    have hstep := StateRel.absDeconstructSum hA_u hw' hvals' (by simp [hplain]) huniq_u
    simpa [RegionAbs.applySubst, List.map_append] using hstep
  | @anonValue Ω_a u v hfreshAnon hclear =>
    have hfreshAnon_sub : (Ω_a.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω_a.applySubst_apply hinj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω_a.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    exact StateRel.anonValue hfreshAnon_u (by simp [hclear])
  | @absPerm Ω_a A vals' hA hperm huniq =>
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    exact StateRel.absPerm hA_u (hperm.map (Val.applySubst sub)) huniq_u
  | @substLoan Ω_a ℓ_new ℓ_old hfresh hvalid =>
    rw [← State.substLoan_applySubst hinj, ← State.union_substLoan_right (by solve_borrow_f)]
    exact StateRel.substLoan
      (State.FreshLoan.union (by solve_borrow_f) (hfresh.applySubst hinj))
      ((hvalid.applySubst hinj).union_of_freshLoan (by solve_borrow_f))

-- FIXME: Adapted from CopyVal.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem CopyVal.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') :
    CopyVal m (Ω_f.union (Ω.applySubst sub)) (v.applySubst sub) (v'.applySubst sub) := by
  induction hcopy with
  | scalar l => exact CopyVal.scalar l
  | sharedBorrow ℓ => exact CopyVal.sharedBorrow (sub.loan ℓ)
  | sharedLoan _ ih => exact CopyVal.sharedLoan ih
  | sumLeft _ ih => exact CopyVal.sumLeft ih
  | sumRight _ ih => exact CopyVal.sumRight ih
  | pair _ _ hdisj ih₀ ih₁ =>
    refine CopyVal.pair ih₀ ih₁ (fun σ' hv₀' => ?_)
    obtain ⟨σ, rfl, hv₀⟩ := Val.containsSym_of_applySubst hv₀'
    rw [Val.containsSym_applySubst havoid.inj.sym]
    exact hdisj σ hv₀
  | @sym σ σ' τ hm hfresh =>
    exact CopyVal.sym hm (State.FreshSym.union (havoid.freshSym σ') (hfresh.applySubst havoid.inj))

-- FIXME: Adapted from EvalOp.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem EvalOp.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {m : SymMode} {Ω₀ Ω₁ : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₀ op v Ω₁)
    (hdom : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₀) :
    EvalOp m (Ω_f.union (Ω₀.applySubst sub)) op (v.applySubst sub) (Ω_f.union (Ω₁.applySubst sub)) := by
  induction heval with
  | move hres hlook hvalid hupd hsize =>
    have hdisj := havoid.disjoint hdom
    have hres_sub := hres.applySubst_idVar havoid.inj havoid.var_eq
    have hlook_sub := State.lookup_applySubst_of_eq havoid.inj hlook
    have hupd_sub := State.update_applySubst havoid.inj hupd
    simp only [Val.applySubst] at hupd_sub
    exact EvalOp.move (hres_sub.frame_left hdisj) (State.lookup_union_right hdisj hlook_sub)
      (by simpa using hvalid) (State.update_union_right hdisj hlook_sub hupd_sub)
      (by simpa using hsize)
  | copy hread hcopy =>
    have hdisj := havoid.disjoint hdom
    have hread_sub := hread.applySubst_idVar havoid.inj havoid.var_eq
    exact EvalOp.copy (hread_sub.frame_left hdisj) (hcopy.frame_applySubst_of_callFrame havoid)
  | const l =>
    exact EvalOp.const l
  | sumLeft _ ih =>
    exact EvalOp.sumLeft (ih hdom hinv)
  | sumRight _ ih =>
    exact EvalOp.sumRight (ih hdom hinv)
  | @pair Ω₀ Ω₁ Ω₂ op₀ op₁ v₀ v₁ heval₀ _ hdisj_sym ih₀ ih₁ =>
    refine EvalOp.pair (ih₀ hdom hinv) (ih₁ (fun x => (heval₀.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp heval₀ (hinv ℓ hnot))) ?_
    intro σ' hv₀' hno'
    obtain ⟨σ, rfl, hv₀⟩ := Val.containsSym_of_applySubst hv₀'
    have hno : ∀ id w, Ω₁ id = some w → w.containsSym σ = Bool.false := by
      intro id w hid
      have happ : (Ω₁.applySubst sub) (sub.applyIdent id) = some (w.applySubst sub) := by
        simp [State.applySubst_apply havoid.inj, hid]
      rw [← Val.containsSym_applySubst havoid.inj.sym]
      exact hno' (sub.applyIdent id) (w.applySubst sub) (State.union_apply_of_right_some happ)
    rw [Val.containsSym_applySubst havoid.inj.sym]
    exact hdisj_sym σ hv₀ hno

-- FIXME: Adapted from SharedLoanStep.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem SharedLoanStep.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {Ω : State} {v v' : Val} {ℓ : Loan}
    (hstep : SharedLoanStep Ω v v' ℓ)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω) :
    SharedLoanStep (Ω_f.union (Ω.applySubst sub)) (v.applySubst sub) (v'.applySubst sub) (sub.loan ℓ) := by
  rcases hstep with ⟨v'', rfl, rfl⟩ | ⟨hne, hfresh, rfl⟩
  · exact Or.inl ⟨v''.applySubst sub, rfl, rfl⟩
  · refine Or.inr ⟨?_, State.FreshLoan.union (by solve_borrow_f) (hfresh.applySubst havoid.inj), rfl⟩
    intro ℓ₀ v'' heq
    cases v <;> simp [Val.applySubst] at heq
    rename_i ℓ₁ w
    exact hne ℓ₁ w rfl

-- FIXME: Adapted from EvalRval.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem EvalRval.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {m : SymMode} {Ω₀ Ω₁ : State} {rv : Rval} {v : Val}
    (heval : EvalRval m Ω₀ rv v Ω₁)
    (hdom : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₀) :
    EvalRval m (Ω_f.union (Ω₀.applySubst sub)) rv (v.applySubst sub) (Ω_f.union (Ω₁.applySubst sub)) := by
  induction heval with
  | op heval =>
    exact EvalRval.op (heval.frame_applySubst_of_callFrame havoid hdom hinv)
  | mutBorrow hres hlook hvalid hfresh hupd hsize =>
    have hdisj := havoid.disjoint hdom
    have hres_sub := hres.applySubst_idVar havoid.inj havoid.var_eq
    have hlook_sub := State.lookup_applySubst_of_eq havoid.inj hlook
    have hupd_sub := State.update_applySubst havoid.inj hupd
    simp only [Val.applySubst] at hupd_sub
    exact EvalRval.mutBorrow (hres_sub.frame_left hdisj) (State.lookup_union_right hdisj hlook_sub)
      (by simpa using hvalid)
      (State.FreshLoan.union (by solve_borrow_f) (hfresh.applySubst havoid.inj))
      (State.update_union_right hdisj hlook_sub hupd_sub) (by simpa using hsize)
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    have hdisj := havoid.disjoint hdom
    have hres_sub := hres.applySubst_idVar havoid.inj havoid.var_eq
    have hlook_sub := State.lookup_applySubst_of_eq havoid.inj hlook
    have hupd_sub := State.update_applySubst havoid.inj hupd
    exact EvalRval.sharedBorrow (hres_sub.frame_left hdisj) (State.lookup_union_right hdisj hlook_sub)
      (by simpa using hvalid) (hloan.frame_applySubst_of_callFrame havoid hinv)
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | reservedBorrow hres hlook hvalid hloan hupd =>
    have hdisj := havoid.disjoint hdom
    have hres_sub := hres.applySubst_idVar havoid.inj havoid.var_eq
    have hlook_sub := State.lookup_applySubst_of_eq havoid.inj hlook
    have hupd_sub := State.update_applySubst havoid.inj hupd
    exact EvalRval.reservedBorrow (hres_sub.frame_left hdisj) (State.lookup_union_right hdisj hlook_sub)
      (by simpa using hvalid) (hloan.frame_applySubst_of_callFrame havoid hinv)
      (State.update_union_right hdisj hlook_sub hupd_sub)
  | unOpNeg heval =>
    exact EvalRval.unOpNeg (heval.frame_applySubst_of_callFrame havoid hdom hinv)
  | unOpNot heval =>
    exact EvalRval.unOpNot (heval.frame_applySubst_of_callFrame havoid hdom hinv)
  | binOpAdd heval₀ heval₁ =>
    exact EvalRval.binOpAdd (heval₀.frame_applySubst_of_callFrame havoid hdom hinv)
      (heval₁.frame_applySubst_of_callFrame havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp heval₀ (hinv ℓ hnot)))
  | binOpSub heval₀ heval₁ =>
    exact EvalRval.binOpSub (heval₀.frame_applySubst_of_callFrame havoid hdom hinv)
      (heval₁.frame_applySubst_of_callFrame havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp heval₀ (hinv ℓ hnot)))
  | binOpMul heval₀ heval₁ =>
    exact EvalRval.binOpMul (heval₀.frame_applySubst_of_callFrame havoid hdom hinv)
      (heval₁.frame_applySubst_of_callFrame havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp heval₀ (hinv ℓ hnot)))
  | binOpLe heval₀ heval₁ =>
    exact EvalRval.binOpLe (heval₀.frame_applySubst_of_callFrame havoid hdom hinv)
      (heval₁.frame_applySubst_of_callFrame havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp heval₀ (hinv ℓ hnot)))
  | binOpEq heval₀ heval₁ =>
    exact EvalRval.binOpEq (heval₀.frame_applySubst_of_callFrame havoid hdom hinv)
      (heval₁.frame_applySubst_of_callFrame havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp heval₀ (hinv ℓ hnot)))
  | unOpNegSym hm heval hfresh =>
    exact EvalRval.unOpNegSym hm (heval.frame_applySubst_of_callFrame havoid hdom hinv)
      (State.FreshSym.union (havoid.freshSym _) (hfresh.applySubst havoid.inj))
  | unOpNotSym hm heval hfresh =>
    exact EvalRval.unOpNotSym hm (heval.frame_applySubst_of_callFrame havoid hdom hinv)
      (State.FreshSym.union (havoid.freshSym _) (hfresh.applySubst havoid.inj))
  | binOpArithSym hm hbop heval₀ heval₁ hv₀ hv₁ hsym hfresh =>
    exact EvalRval.binOpArithSym hm hbop
      (heval₀.frame_applySubst_of_callFrame havoid hdom hinv)
      (heval₁.frame_applySubst_of_callFrame havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp heval₀ (hinv ℓ hnot)))
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym)
      (State.FreshSym.union (havoid.freshSym _) (hfresh.applySubst havoid.inj))
  | binOpCmpSym hm hbop heval₀ heval₁ hv₀ hv₁ hsym hfresh =>
    exact EvalRval.binOpCmpSym hm hbop
      (heval₀.frame_applySubst_of_callFrame havoid hdom hinv)
      (heval₁.frame_applySubst_of_callFrame havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp heval₀ (hinv ℓ hnot)))
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym)
      (State.FreshSym.union (havoid.freshSym _) (hfresh.applySubst havoid.inj))

-- FIXME: Adapted from EvalArgs.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem EvalArgs.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {m : SymMode} {Ω₀ Ω₁ : State} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω₀ ops vs Ω₁)
    (hdom : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₀) :
    EvalArgs m (Ω_f.union (Ω₀.applySubst sub)) ops (vs.map (Val.applySubst sub)) (Ω_f.union (Ω₁.applySubst sub)) := by
  induction hargs with
  | nil Ω =>
    exact EvalArgs.nil (Ω_f.union (Ω.applySubst sub))
  | cons hhead _ ih =>
    exact EvalArgs.cons (hhead.frame_applySubst_of_callFrame havoid hdom hinv)
      (ih (fun x => (hhead.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp hhead (hinv ℓ hnot)))

-- FIXME: Adapted from ReleaseAbsVals.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem ReleaseAbsVals.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {Ω₀ Ω₁ : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω₀ vs Ω₁) :
    ReleaseAbsVals (Ω_f.union (Ω₀.applySubst sub)) (vs.map (Val.applySubst sub)) (Ω_f.union (Ω₁.applySubst sub)) := by
  induction hrel with
  | nil Ω =>
    exact ReleaseAbsVals.nil (Ω_f.union (Ω.applySubst sub))
  | plain hplain _ ih =>
    exact ReleaseAbsVals.plain (by simpa using hplain) ih
  | @sharedBorrow Ω Ω' ℓ vs u hfresh _ ih =>
    have hfresh_sub : (Ω.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfresh] using Ω.applySubst_apply havoid.inj (.unnamed u)
    have hfresh_u : (Ω_f.union (Ω.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfresh_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set havoid.inj, IdSubst.applyIdent, State.union_set_right] at ih
    exact ReleaseAbsVals.sharedBorrow hfresh_u ih
  | @mutBorrow Ω Ω' ℓ v' vs u σ τ hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hfreshAnon_sub : (Ω.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω.applySubst_apply havoid.inj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    have hfreshSym_u := State.FreshSym.union (havoid.freshSym σ) (hfreshSym.applySubst havoid.inj)
    rw [State.applySubst_set havoid.inj, IdSubst.applyIdent, State.union_set_right] at ih
    exact ReleaseAbsVals.mutBorrow hfreshAnon_u hfreshSym_u ih
      (by simpa using hsize) (by simp [hty]) (by simpa using hv')

-- FIXME: Adapted from Reorg.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem Reorg.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {m : SymMode} {Ω₀ Ω₁ : State}
    (hreorg : Reorg m Ω₀ Ω₁)
    (hdom : ∀ x : Var, Ω₀ (.var x) = Option.none ↔ Ω_l (.var x) = Option.none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₀) :
    Reorg m (Ω_f.union (Ω₀.applySubst sub)) (Ω_f.union (Ω₁.applySubst sub)) := by
  have hinj := havoid.inj
  induction hreorg with
  | @endMutBorrow Ω Ω_mid Ω' h_loan h_borrow ℓ τ v hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq =>
    have hdisj := havoid.disjoint hdom
    have hloan_sub := State.lookup_applySubst_of_eq hinj hloan
    have hbor_sub := State.lookup_applySubst_of_eq hinj hbor
    have hupd₁_sub := State.update_applySubst hinj hupd₁
    have hupd₂_sub := State.update_applySubst hinj hupd₂
    have hdisj_loan := Hole.DisjointFrom.of_lookup_right hdisj hloan_sub
    exact Reorg.endMutBorrow (State.lookup_union_right hdisj hloan_sub)
      (State.lookup_union_right hdisj hbor_sub) (by simpa using hnotInBor)
      (by simpa using hnotInAbs) (by simpa using hvalid)
      (State.update_union_right hdisj hbor_sub hupd₁_sub)
      (State.update_union_right_of_disjointFrom hdisj_loan hupd₂_sub)
      (by simpa using hsize) (by simpa using hplain_abs)
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @endSharedReservedBorrow Ω Ω' h h_loan ℓ v v' hlook hv hnotInBor hnotInAbs hloan hupd =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hloan_sub := State.lookup_applySubst_of_eq hinj hloan
    have hupd_sub := State.update_applySubst hinj hupd
    have hv' : v.applySubst sub = .borrowShr (sub.loan ℓ) ∨
        v.applySubst sub = .borrowRes (sub.loan ℓ) := by
      rcases hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact Reorg.endSharedReservedBorrow (State.lookup_union_right hdisj hlook_sub) hv'
      (by simpa using hnotInBor) (by simpa using hnotInAbs)
      (State.lookup_union_right hdisj hloan_sub)
      (State.update_union_right hdisj hlook_sub hupd_sub)
  | @endSharedLoan Ω Ω' h ℓ v hlook hnoBor hupd hfres_abs huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hnoBor_u : ¬ (Ω_f.union (Ω.applySubst sub)).containsBorrowShrRes (sub.loan ℓ) :=
      State.not_containsBorrowShrRes_union
        (State.not_containsBorrowShrRes_of_freshLoan (CallFrameSubst.freshLoan_of_lookup_loanShr_exact havoid hinv hlook))
        (State.not_containsBorrowShrRes_applySubst hinj hnoBor)
    exact Reorg.endSharedLoan (State.lookup_union_right hdisj hlook_sub) hnoBor_u
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (fun hin => State.FreshLoan.union (by solve_borrow_f) ((hfres_abs (by simpa using hin)).applySubst hinj))
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @activateReserved Ω Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ v hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    have hdisj := havoid.disjoint hdom
    have hloan_sub := State.lookup_applySubst_of_eq hinj hloan
    have hbor_sub := State.lookup_applySubst_of_eq hinj hbor
    have hclear₁_sub := State.update_applySubst hinj hclear₁
    have hclear₂_sub := State.update_applySubst hinj hclear₂
    have hupd₁_sub := State.update_applySubst hinj hupd₁
    have hupd₂_sub := State.update_applySubst hinj hupd₂
    have hdisj_loan := Hole.DisjointFrom.of_lookup_right hdisj hloan_sub
    exact Reorg.activateReserved (State.lookup_union_right hdisj hloan_sub)
      (State.lookup_union_right hdisj hbor_sub) (by simpa using hloanNotAbs)
      (by simpa using hborNotAbs) (by simpa using hvalid) (by simpa using hnotInShr)
      (State.update_union_right hdisj hbor_sub hclear₁_sub)
      (State.update_union_right_of_disjointFrom hdisj_loan hclear₂_sub)
      (State.FreshLoan.union (by solve_borrow_f) (hnoLoan.applySubst hinj))
      (State.update_union_right hdisj hbor_sub hupd₁_sub)
      (State.update_union_right_of_disjointFrom hdisj_loan hupd₂_sub) (by simpa using hsize)
  | @expandPair Ω Ω' h σ σ₀ σ₁ τ₀ τ₁ hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hfresh₀_u := State.FreshSym.union (havoid.freshSym σ₀) (hfresh₀.applySubst hinj)
    have hfresh₁_u := State.FreshSym.union (havoid.freshSym σ₁) (hfresh₁.applySubst hinj)
    have hne' : sub.sym σ₀ ≠ sub.sym σ₁ := fun heq => hne (hinj.sym heq)
    exact Reorg.expandPair hm (State.lookup_union_right hdisj hlook_sub) hfresh₀_u hfresh₁_u hne'
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @endAbstraction Ω Ω' A hm hA hrel huniq =>
    have hA_sub : (Ω.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have hrel_u := hrel.frame_applySubst_of_callFrame havoid
    have huniq_u : (Ω_f.union (Ω.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω A.absId).mpr huniq
    rw [State.applySubst_removeAbs hinj.absId, ← State.union_removeAbs_right (havoid.freshAbsId A.absId)] at hrel_u
    exact Reorg.endAbstraction hm hA_u hrel_u huniq_u
  | seq h₁ _ ih₁ ih₂ =>
    exact Reorg.seq (ih₁ hdom hinv) (ih₂ (fun x => (h₁.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_reorg h₁ (hinv ℓ hnot)))
  | none Ω =>
    exact Reorg.none (Ω_f.union (Ω.applySubst sub))

-- FIXME: Adapted from ProjOutput.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem ProjOutput.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f Ω : State}
    {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v A)
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω) :
    ProjOutput (Ω_f.union (Ω.applySubst sub)) τ (v.applySubst sub)
      (fun ρ => (A ρ).map (Val.applySubst sub)) := by
  have hinj := havoid.inj
  induction hproj with
  | @symbolic τ σ hnoBor hfresh =>
    exact ProjOutput.symbolic hnoBor
      (State.FreshSym.union (havoid.freshSym σ) (hfresh.applySubst hinj))
  | pair h₀ _ hdisj ih₀ ih₁ =>
    have hp := ProjOutput.pair ih₀ ih₁ (hdisj.applySubst hinj h₀)
    simpa [Val.applySubst, List.map_append] using hp
  | @shared ρ τ σ ℓ hnoBor hfreshSym hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.loanShr ℓ (Val.sym σ τ)] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.loanShr (sub.loan ℓ) (Val.sym (sub.sym σ) τ)] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact ProjOutput.shared hnoBor
      (State.FreshSym.union (havoid.freshSym σ) (hfreshSym.applySubst hinj))
      (State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj))
  | @«mut» ρ τ σ ℓ hnoBor hfreshSym hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.loanMut ℓ τ] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.loanMut (sub.loan ℓ) τ] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact ProjOutput.mut hnoBor
      (State.FreshSym.union (havoid.freshSym σ) (hfreshSym.applySubst hinj))
      (State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj))

-- FIXME: Adapted from InstSig.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem InstSig.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f Ω : State}
    {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out)
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    (hdom : ∀ x : Var, Ω (.var x) = none ↔ Ω_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω) :
    InstSig (Ω_f.union (Ω.applySubst sub)) regions paramTys (argVals.map (Val.applySubst sub))
      retTy (As.map (RegionAbs.applySubst sub)) (v_out.applySubst sub) := by
  have hinj := havoid.inj
  have hdisj := havoid.disjoint hdom
  cases hinst with
  | @mk A_in A_out absIds v_out hlen hnodupAbs hfreshAbs htyped hin hout hshrValid hdisjOut =>
    have hlen' : (absIds.map sub.absId).length = regions.length := by simp [hlen]
    have hnodup' : (absIds.map sub.absId).Nodup := nodup_map_of_injective hinj.absId hnodupAbs
    have hfreshAbs' : ∀ a ∈ absIds.map sub.absId, (Ω_f.union (Ω.applySubst sub)).FreshAbsId a := by
      intro a ha
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact State.FreshAbsId.union (havoid.freshAbsId a₀) ((hfreshAbs a₀ ha₀).applySubst hinj)
    have htyped' : List.Forall₂ (WellTypedArg (Ω_f.union (Ω.applySubst sub)) regions)
        (argVals.map (Val.applySubst sub)) paramTys := by
      clear hin hshrValid hdisjOut
      induction htyped with
      | nil => exact List.Forall₂.nil
      | cons hhead _ ih =>
        exact List.Forall₂.cons ((hhead.applySubst hinj).frame_left hdisj) ih
    have hin' : ∀ ρ ∈ regions, ProjInputs ρ (argVals.map (Val.applySubst sub)) paramTys
        ((A_in ρ).map (Val.applySubst sub)) :=
      fun ρ hρ => (hin ρ hρ).applySubst sub
    have hout' := hout.frame_applySubst_of_callFrame havoid hinv
    have hshrValid' : ∀ v' ∈ argVals.map (Val.applySubst sub), ∀ ℓ',
        v'.containsBorrowShrRes ℓ' = Bool.true →
        ∃ h' v_shr', (Ω_f.union (Ω.applySubst sub)).lookup h' = some (.loanShr ℓ' v_shr') := by
      intro v' hv' ℓ' hbor'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
      obtain ⟨ℓ, rfl⟩ := containsBorrowShrRes_image_loan sub v hbor'
      have hbor : v.containsBorrowShrRes ℓ = Bool.true := by
        rwa [← Val.containsBorrowShrRes_applySubst hinj.loan v ℓ]
      obtain ⟨h, v_shr, hlook⟩ := hshrValid v hv ℓ hbor
      exact ⟨h.applySubst sub, v_shr.applySubst sub,
        State.lookup_union_right hdisj (State.lookup_applySubst_of_eq hinj hlook)⟩
    have hmk := InstSig.mk hlen' hnodup' hfreshAbs' htyped' hin' hout' hshrValid'
      (InstSig.disjOut_applySubst hinj.loan hdisjOut)
    have hvals : ∀ ρ, ((A_in ρ).map (Val.applySubst sub)).flatMap Val.flattenProjInput ++
        (A_out ρ).map (Val.applySubst sub) =
        ((A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ).map (Val.applySubst sub) := by
      intro ρ
      rw [flatMap_flattenProjInput_applySubst, List.map_append]
    have hmap_eq : (((absIds.map sub.absId).zip regions).map (fun (a, ρ) =>
        { absId := a
          regions := [ρ]
          vals := ((A_in ρ).map (Val.applySubst sub)).flatMap Val.flattenProjInput ++
            (A_out ρ).map (Val.applySubst sub) : RegionAbs })) =
      ((absIds.zip regions).map (fun (a, ρ) =>
        { absId := a
          regions := [ρ]
          vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ : RegionAbs })).map
        (RegionAbs.applySubst sub) := by
      simp only [hvals]
      exact zip_map_abs_applySubst sub absIds regions
        (fun ρ => (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ)
    rwa [hmap_eq] at hmk

-- FIXME: Adapted from SymEvalStmt.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem SymEvalStmt.frame_applySubst_of_callFrame {sub : IdSubst} {prog : Prog} {Ω_l Ω_f Ω : State}
    {s : Stmt} {S : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s S)
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    (hdom : ∀ x : Var, Ω (.var x) = none ↔ Ω_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω) :
    SymEvalStmt prog (Ω_f.union (Ω.applySubst sub)) s
      (S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  refine @SymEvalStmt.rec prog
    (fun Ω s S _ =>
      (∀ x : Var, Ω (.var x) = none ↔ Ω_l (.var x) = none) →
      (∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω) →
      SymEvalStmt prog (Ω_f.union (Ω.applySubst sub)) s
        (S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))))
    (fun S₀ s₁ S _ =>
      (∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S₀ → ∀ x : Var, Ω' (.var x) = none ↔ Ω_l (.var x) = none) →
      (∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S₀ → ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω') →
      SymEvalCont prog (S₀.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))) s₁
        (S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))))
    (fun S_body s S _ =>
      (∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S_body → ∀ x : Var, Ω' (.var x) = none ↔ Ω_l (.var x) = none) →
      (∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S_body → ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω') →
      SymEvalLoopCont prog (S_body.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))) s
        (S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    Ω s S heval hdom hinv
  · -- reorg
    intro Ω₀ Ω₁ s S hreorg _ ih hdom₀ hinv₀
    exact SymEvalStmt.reorg (hreorg.frame_applySubst_of_callFrame havoid hdom₀ hinv₀)
      (ih (fun x => (hreorg.var_none_iff x).trans (hdom₀ x)) (fun ℓ hnot => ExtBorrowInv.of_reorg hreorg (hinv₀ ℓ hnot)))
  · -- skip
    intro Ω hdom hinv
    exact SymEvalStmt.skip (Ω_f.union (Ω.applySubst sub))
  · -- seq
    intro Ω s₀ s₁ S₀ S heval₀ _ ih₀ ih_cont hdom₀ hinv₀
    exact SymEvalStmt.seq (ih₀ hdom₀ hinv₀)
      (ih_cont (fun hmem x => (heval₀.var_none_iff hmem x).trans (hdom₀ x)) (fun hmem ℓ hnot => ExtBorrowInv.of_symEvalStmt heval₀ (hinv₀ ℓ hnot) hmem))
  · -- ifTrue
    intro Ω Ω' op s₀ s₁ S hcond _ ih hdom₀ hinv₀
    exact SymEvalStmt.ifTrue (hcond.frame_applySubst_of_callFrame havoid hdom₀ hinv₀)
      (ih (fun x => (hcond.var_none_iff x).trans (hdom₀ x)) (fun ℓ hnot => (hinv₀ ℓ hnot).of_evalOp hcond))
  · -- ifFalse
    intro Ω Ω' op s₀ s₁ S hcond _ ih hdom₀ hinv₀
    exact SymEvalStmt.ifFalse (hcond.frame_applySubst_of_callFrame havoid hdom₀ hinv₀)
      (ih (fun x => (hcond.var_none_iff x).trans (hdom₀ x)) (fun ℓ hnot => (hinv₀ ℓ hnot).of_evalOp hcond))
  · -- ifSymbolic
    intro Ω Ω' op v σ s₀ s₁ S₀ S₁ hcond hsym _ _ ih₀ ih₁ hdom₀ hinv₀
    have hsym' : (v.applySubst sub).stripLoans = .sym (sub.sym σ) .bool := by
      rw [Val.stripLoans_applySubst, hsym]; rfl
    have hdom' : ∀ x : Var, Ω' (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hcond.var_none_iff x).trans (hdom₀ x)
    have hinv' : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω' := fun ℓ hnot => (hinv₀ ℓ hnot).of_evalOp hcond
    have ih₀' := ih₀ (fun x => (State.substSym_apply_eq_none_iff Ω' σ .true (.var x)).trans (hdom' x)) (fun ℓ hnot => ExtBorrowInv.of_substSym (by rfl) (hinv' ℓ hnot))
    have ih₁' := ih₁ (fun x => (State.substSym_apply_eq_none_iff Ω' σ .false (.var x)).trans (hdom' x)) (fun ℓ hnot => ExtBorrowInv.of_substSym (by rfl) (hinv' ℓ hnot))
    have heq₀ : Ω_f.union ((Ω'.substSym σ .true).applySubst sub) =
        (Ω_f.union (Ω'.applySubst sub)).substSym (sub.sym σ) .true := by
      rw [← State.substSym_applySubst hinj, ← State.union_substSym_right (havoid.freshSym σ)]
      rfl
    have heq₁ : Ω_f.union ((Ω'.substSym σ .false).applySubst sub) =
        (Ω_f.union (Ω'.applySubst sub)).substSym (sub.sym σ) .false := by
      rw [← State.substSym_applySubst hinj, ← State.union_substSym_right (havoid.freshSym σ)]
      rfl
    rw [heq₀] at ih₀'
    rw [heq₁] at ih₁'
    rw [List.map_append]
    exact SymEvalStmt.ifSymbolic (hcond.frame_applySubst_of_callFrame havoid hdom₀ hinv₀) hsym' ih₀' ih₁'
  · -- matchSum
    intro Ω p s₀ s₁ s v S hread hbranch _ ih hdom₀ hinv₀
    have hdisj := havoid.disjoint hdom₀
    exact SymEvalStmt.matchSum
      ((hread.applySubst_idVar hinj hvar).frame_left hdisj)
      (hbranch.applySubst_idVar sub)
      (ih hdom₀ hinv₀)
  · -- matchSymbolic
    intro Ω p v σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ hread hsym hfresh₀ hfresh₁ _ _ ih₀ ih₁ hdom₀ hinv₀
    have hdisj := havoid.disjoint hdom₀
    have hsym' : (v.applySubst sub).stripLoans = .sym (sub.sym σ) (.sum τ₀ τ₁) := by
      rw [Val.stripLoans_applySubst, hsym]; rfl
    have ih₀' := ih₀ (fun x => (State.substSym_apply_eq_none_iff Ω σ (.left (.sym σ₀ τ₀) τ₁) (.var x)).trans (hdom₀ x)) (fun ℓ hnot => ExtBorrowInv.of_substSym (by rfl) (hinv₀ ℓ hnot))
    have ih₁' := ih₁ (fun x => (State.substSym_apply_eq_none_iff Ω σ (.right (.sym σ₁ τ₁) τ₀) (.var x)).trans (hdom₀ x)) (fun ℓ hnot => ExtBorrowInv.of_substSym (by rfl) (hinv₀ ℓ hnot))
    have heq₀ : Ω_f.union ((Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)).applySubst sub) =
        (Ω_f.union (Ω.applySubst sub)).substSym (sub.sym σ) (.left (.sym (sub.sym σ₀) τ₀) τ₁) := by
      rw [← State.substSym_applySubst hinj, ← State.union_substSym_right (havoid.freshSym σ)]
      rfl
    have heq₁ : Ω_f.union ((Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)).applySubst sub) =
        (Ω_f.union (Ω.applySubst sub)).substSym (sub.sym σ) (.right (.sym (sub.sym σ₁) τ₁) τ₀) := by
      rw [← State.substSym_applySubst hinj, ← State.union_substSym_right (havoid.freshSym σ)]
      rfl
    rw [heq₀] at ih₀'
    rw [heq₁] at ih₁'
    rw [List.map_append]
    exact SymEvalStmt.matchSymbolic
      ((hread.applySubst_idVar hinj hvar).frame_left hdisj)
      hsym'
      (State.FreshSym.union (havoid.freshSym σ₀) (hfresh₀.applySubst hinj))
      (State.FreshSym.union (havoid.freshSym σ₁) (hfresh₁.applySubst hinj))
      ih₀' ih₁'
  · -- output
    intro Ω p v v' hread hcopy hdom₀ hinv₀
    have hdisj := havoid.disjoint hdom₀
    exact SymEvalStmt.output
      ((hread.applySubst_idVar hinj hvar).frame_left hdisj)
      (hcopy.frame_applySubst_of_callFrame havoid)
  · -- assign
    intro Ω Ω' Ω'' p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v hdom₀ hinv₀
    have hrv_u := hrv.frame_applySubst_of_callFrame havoid hdom₀ hinv₀
    have hdom' : ∀ x : Var, Ω' (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hrv.var_none_iff x).trans (hdom₀ x)
    have hdisj' := havoid.disjoint hdom'
    have hres_u := (hres.applySubst_idVar hinj hvar).frame_left hdisj'
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hfresh_sub : (Ω''.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω''.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    have hfresh_u : (Ω_f.union (Ω''.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [State.union_apply, havoid.freshUnnamed u, hfresh_sub]
    simp only [List.map, State.applySubst_set hinj, IdSubst.applyIdent_unnamed]
    rw [State.union_set_right]
    exact SymEvalStmt.assign hrv_u hres_u
      (State.lookup_union_right hdisj' hlook_sub) (by simpa using hoverwrite)
      (State.update_union_right hdisj' hlook_sub hupd_sub) hfresh_u
      (by simpa using hsize_p) (by simpa using hsize_v)
  · -- ret
    intro Ω _ _
    exact SymEvalStmt.ret (Ω_f.union (Ω.applySubst sub))
  · -- panic
    intro Ω _ _
    exact SymEvalStmt.panic (Ω_f.union (Ω.applySubst sub))
  · -- brk
    intro Ω i _ _
    exact SymEvalStmt.brk (Ω_f.union (Ω.applySubst sub)) i
  · -- cont
    intro Ω i _ _
    exact SymEvalStmt.cont (Ω_f.union (Ω.applySubst sub)) i
  · -- loop
    intro Ω s S_body S hbody _ ih_body ih_cont hdom₀ hinv₀
    exact SymEvalStmt.loop (ih_body hdom₀ hinv₀)
      (ih_cont (fun hmem x => (hbody.var_none_iff hmem x).trans (hdom₀ x)) (fun hmem ℓ hnot => ExtBorrowInv.of_symEvalStmt hbody (hinv₀ ℓ hnot) hmem))
  · -- callSymbolic
    intro Ω₀ Ω_n Ω_abs Ω' dest fnName args fd argVals As v_out v_p h u
      hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v hdom₀ hinv₀
    have hargs_u := hargs.frame_applySubst_of_callFrame havoid hdom₀ hinv₀
    have hdom_n : ∀ x : Var, Ω_n (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hargs.var_none_iff x).trans (hdom₀ x)
    have hinv_n : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω_n :=
      fun ℓ hnot => ExtBorrowInv.of_evalArgs hargs (hinv₀ ℓ hnot)
    have hinst_u := hinst.frame_applySubst_of_callFrame havoid hdom_n hinv_n
    have habs_u : Ω_f.union (Ω_abs.applySubst sub) =
        (Ω_f.union (Ω_n.applySubst sub)).pushAbsList (As.map (RegionAbs.applySubst sub)) := by
      rw [habs, State.applySubst_pushAbsList, State.union_pushAbsList_right]
    have hdom_abs : ∀ x : Var, Ω_abs (.var x) = none ↔ Ω_l (.var x) = none := by
      intro x; rw [habs, State.pushAbsList_apply]; exact hdom_n x
    have hdisj_abs := havoid.disjoint hdom_abs
    have hres_u := (hres.applySubst_idVar hinj hvar).frame_left hdisj_abs
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hfresh_sub : (Ω'.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω'.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    have hfresh_u : (Ω_f.union (Ω'.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [State.union_apply, havoid.freshUnnamed u, hfresh_sub]
    simp only [List.map, State.applySubst_set hinj, IdSubst.applyIdent_unnamed]
    rw [State.union_set_right]
    exact SymEvalStmt.callSymbolic hfd hargs_u hinst_u habs_u hres_u
      (State.lookup_union_right hdisj_abs hlook_sub) (by simpa using hoverwrite)
      (State.update_union_right hdisj_abs hlook_sub hupd_sub) hfresh_u
      (by simpa using hsize_p) (by simpa using hsize_v)
  · -- join
    intro Ω s S₀ S heval₀ hjoin hback ih hdom₀ hinv₀
    refine SymEvalStmt.join (ih hdom₀ hinv₀) ?_ ?_
    · intro r Ω₀' hmem₀
      obtain ⟨⟨r', Ω₀⟩, hmem₀_orig, hEq⟩ := List.mem_map.mp hmem₀
      cases hEq
      obtain ⟨Ω₁, hmem₁, hrel⟩ := hjoin r Ω₀ hmem₀_orig
      have hdom_b : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none :=
        fun x => (heval₀.var_none_iff hmem₀_orig x).trans (hdom₀ x)
      exact ⟨Ω_f.union (Ω₁.applySubst sub),
        List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub))) hmem₁,
        hrel.frame_applySubst_of_callFrame havoid hdom_b (fun ℓ hnot => ExtBorrowInv.of_symEvalStmt heval₀ (hinv₀ ℓ hnot) hmem₀_orig)⟩
    · intro r Ω₁' hmem₁
      obtain ⟨⟨r', Ω₁⟩, hmem₁_orig, hEq⟩ := List.mem_map.mp hmem₁
      cases hEq
      obtain ⟨Ω₀, hmem₀, hrel⟩ := hback r Ω₁ hmem₁_orig
      have hdom_b : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none :=
        fun x => (heval₀.var_none_iff hmem₀ x).trans (hdom₀ x)
      exact ⟨Ω_f.union (Ω₀.applySubst sub),
        List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub))) hmem₀,
        hrel.frame_applySubst_of_callFrame havoid hdom_b (fun ℓ hnot => ExtBorrowInv.of_symEvalStmt heval₀ (hinv₀ ℓ hnot) hmem₀)⟩
  · -- loopFixpoint
    intro Ω₀ Ω_inv s S_body S_exit S hinit hbody hinv_loop hexit _ ih_body ih_cont hdom₀ hinv₀
    have hdom_inv : ∀ x : Var, Ω_inv (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hinit.var_eq_none_iff x).symm.trans (hdom₀ x)
    refine SymEvalStmt.loopFixpoint
      (hinit.frame_applySubst_of_callFrame havoid hdom₀ hinv₀)
      (ih_body hdom_inv (fun ℓ hnot => ExtBorrowInv.of_stateRel hinit (hinv₀ ℓ hnot))) ?_ ?_
      (ih_cont (fun hmem x => (hbody.var_none_iff (hexit _ _ hmem) x).trans (hdom_inv x)) (fun hmem ℓ hnot => ExtBorrowInv.of_symEvalStmt hbody (ExtBorrowInv.of_stateRel hinit (hinv₀ ℓ hnot)) (hexit _ _ hmem)))
    · intro r Ω' hmem
      obtain ⟨⟨r', Ω_b⟩, hmem_b, hEq⟩ := List.mem_map.mp hmem
      cases hEq
      rcases hinv_loop r Ω_b hmem_b with ⟨rfl, hrel⟩ | hex
      · have hdom_b : ∀ x : Var, Ω_b (.var x) = none ↔ Ω_l (.var x) = none :=
          fun x => (hbody.var_none_iff hmem_b x).trans (hdom_inv x)
        exact Or.inl ⟨rfl, hrel.frame_applySubst_of_callFrame havoid hdom_b (fun ℓ hnot => ExtBorrowInv.of_symEvalStmt hbody (ExtBorrowInv.of_stateRel hinit (hinv₀ ℓ hnot)) hmem_b)⟩
      · exact Or.inr (List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub))) hex)
    · intro r Ω' hmem
      obtain ⟨⟨r', Ω_e⟩, hmem_e, hEq⟩ := List.mem_map.mp hmem
      cases hEq
      exact List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub))) (hexit r Ω_e hmem_e)
  · -- SymEvalCont.nil
    intro s₁ _ _
    exact SymEvalCont.nil s₁
  · -- SymEvalCont.consUnit
    intro Ω rest S₁ S_rest s₁ _ _ ih₁ ih_rest hdom_list hinv_list
    rw [List.map_append]
    exact SymEvalCont.consUnit
      (ih₁ (hdom_list (List.mem_cons_self ..)) (hinv_list (List.mem_cons_self ..)))
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)) (fun hmem => hinv_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalCont.consNonUnit
    intro r Ω rest S_rest s₁ hr _ ih_rest hdom_list hinv_list
    exact SymEvalCont.consNonUnit hr
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)) (fun hmem => hinv_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.nil
    intro s _ _
    exact SymEvalLoopCont.nil s
  · -- SymEvalLoopCont.consBreakInner
    intro Ω rest S_rest s _ ih_rest hdom_list hinv_list
    exact SymEvalLoopCont.consBreakInner
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)) (fun hmem => hinv_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.consBreakOuter
    intro i Ω rest S_rest s _ ih_rest hdom_list hinv_list
    exact SymEvalLoopCont.consBreakOuter
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)) (fun hmem => hinv_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.consContinueInner
    intro Ω rest S_loop S_rest s _ _ ih_loop ih_rest hdom_list hinv_list
    rw [List.map_append]
    exact SymEvalLoopCont.consContinueInner
      (ih_loop (hdom_list (List.mem_cons_self ..)) (hinv_list (List.mem_cons_self ..)))
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)) (fun hmem => hinv_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.consContinueOuter
    intro i Ω rest S_rest s _ ih_rest hdom_list hinv_list
    exact SymEvalLoopCont.consContinueOuter
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)) (fun hmem => hinv_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.consPanic
    intro Ω rest S_rest s _ ih_rest hdom_list hinv_list
    exact SymEvalLoopCont.consPanic
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)) (fun hmem => hinv_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.consReturn
    intro Ω rest S_rest s _ ih_rest hdom_list hinv_list
    exact SymEvalLoopCont.consReturn
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)) (fun hmem => hinv_list (List.mem_cons_of_mem _ hmem)))


private theorem List.forall₂_sizeof_eq_of_valCoarsen {vs_m vs_a : List Val} {tys : List Ty}
    (hvcs : List.Forall₂ ValCoarsen vs_m vs_a)
    (hsize : List.Forall₂ (fun v τ => v.sizeof = τ.sizeof) vs_a tys) :
    List.Forall₂ (fun v τ => v.sizeof = τ.sizeof) vs_m tys := by
  induction hvcs generalizing tys with
  | nil =>
    cases hsize
    exact .nil
  | cons hvc _ ih =>
    cases hsize with
    | cons h h_tl =>
      exact .cons (hvc.sizeof_eq.trans h) (ih h_tl)

private theorem List.forall₂_valCoarsen_isSymFree {vs_m vs_a : List Val}
    (hvcs : List.Forall₂ ValCoarsen vs_m vs_a) (w : Val) (hw : w ∈ vs_m) :
    w.isSymFree = Bool.true := by
  induction hvcs with
  | nil => contradiction
  | cons hvc hvcs' ih =>
    cases hw with
    | head _ => exact hvc.isSymFree_left
    | tail _ h_tl => exact ih h_tl

private theorem concrete_args_preserves
    (hrval_pres : RvalEdgeCaseHyp)
    {Ω_l Ω₀_r Ω_n : State} {args : List Operand} {argVals : List Val}
    {params : List (Var × Ty)}
    (hΩ_l : Ω_l.isConcrete)
    (hΩ_wf : Ω_l.WF)
    (hrel₀ : StateRel Ω_l Ω₀_r)
    (hargs : EvalArgs .llbcSharp Ω₀_r args argVals Ω_n)
    (hsize : List.Forall₂ (fun v τ => v.sizeof = τ.sizeof) argVals (params.map Prod.snd))
    (hfresh : ∀ x ∈ params.map Prod.fst, Ω₀_r (.var x) = none)
    (hnodup : (params.map Prod.fst).Nodup) :
    ∃ Ω_n_l vs_m Ω_n_mid,
      PassArgs .llbcPlus Ω_l params args Ω_n_l ∧
      List.Forall₂ ValCoarsen vs_m argVals ∧
      StateRel Ω_n_l (Ω_n_mid.bindVars ((params.map Prod.fst).zip vs_m)) ∧
      StateCoarsen Ω_n_mid Ω_n := by
  obtain ⟨Ω_mid, hrel_mid, hc₀⟩ := hrel₀.factor_stateCoarsen (StateCoarsen.refl_of_isConcrete hΩ_l)
  have hargs_coarse := EvalArgs.lift_stateCoarsen hc₀ hargs
  obtain ⟨vs_m, Ω_n_mid, hargs_mid, hvcs, hc_n⟩ := hargs_coarse
  have hsf : ∀ w ∈ vs_m, w.isSymFree = Bool.true := fun w hw => List.forall₂_valCoarsen_isSymFree hvcs w hw
  have hsize_m : List.Forall₂ (fun v τ => v.sizeof = τ.sizeof) vs_m (params.map Prod.snd) :=
    List.forall₂_sizeof_eq_of_valCoarsen hvcs hsize
  have hfresh_mid : ∀ x ∈ params.map Prod.fst, Ω_mid (.var x) = none := by
    intro x hx
    exact (hc₀.none_iff (.var x)).mpr (hfresh x hx)
  have hpass_mid := EvalArgs.to_passArgs_bindVars hargs_mid hsf hsize_m hfresh_mid hnodup
  obtain ⟨Ω_n_l, hpass_l, hrel_n⟩ := PassArgs.preserves_rel hrval_pres hΩ_wf hrel_mid hpass_mid
  exact ⟨Ω_n_l, vs_m, Ω_n_mid, hpass_l, hvcs, hrel_n, hc_n⟩












def IdSubst.callFrame (B : Nat) : IdSubst where
  loan := fun ℓ => 2 * ℓ + B
  sym := fun σ => 2 * σ + B
  absId := fun a => 2 * a + B
  unnamed := fun u => 2 * u + B
  var := id

theorem IdSubst.callFrame_inj (B : Nat) : (IdSubst.callFrame B).Injective where
  loan _ _ h := Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)
  sym _ _ h := Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)
  absId _ _ h := Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)
  unnamed _ _ h := Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)
  var _ _ h := h

private theorem WellTypedArg.of_stateCoarsen_valCoarsen
    {Ω_m Ω_a : State} {regions : List RegionVar} {v_m v_a : Val} {τ : Ty}
    (hc : StateCoarsen Ω_m Ω_a)
    (hvc : ValCoarsen v_m v_a)
    (ht : WellTypedArg Ω_a regions v_a τ) :
    WellTypedArg Ω_m regions v_m τ := by
  induction ht generalizing v_m with
  | symbolic hnoBor _ _ _ =>
    exact .symbolic hnoBor (by rwa [hvc.isPlainVal_eq]) (by rwa [hvc.sizeof_eq]) (by rwa [hvc.ty_eq])
  | pair _ _ ih₀ ih₁ =>
    cases hvc with
    | pair hvc₀ hvc₁ =>
      exact .pair (ih₀ hvc₀) (ih₁ hvc₁)
  | shared hmem hnoBor hloan _ _ _ =>
    cases hvc with
    | borrowShr ℓ =>
      obtain ⟨u_m, hlook_m, hvc_u⟩ := hc.lookup_of_right hloan
      cases hvc_u with
      | loanShr _ hvc_shr =>
        exact .shared hmem hnoBor hlook_m (by rwa [hvc_shr.isPlainVal_eq]) (by rwa [hvc_shr.sizeof_eq]) (by rwa [hvc_shr.ty_eq])
  | «mut» hmem hnoBor _ _ _ =>
    cases hvc with
    | borrowMut ℓ hvc₀ =>
      exact .mut hmem hnoBor (by rwa [hvc₀.isPlainVal_eq]) (by rwa [hvc₀.sizeof_eq]) (by rwa [hvc₀.ty_eq])

private theorem WellTypedArg.forall₂_of_stateCoarsen_valCoarsen
    {Ω_m Ω_a : State} {regions : List RegionVar} {vs_m vs_a : List Val} {paramTys : List Ty}
    (hc : StateCoarsen Ω_m Ω_a)
    (hvcs : List.Forall₂ ValCoarsen vs_m vs_a)
    (hts : List.Forall₂ (WellTypedArg Ω_a regions) vs_a paramTys) :
    List.Forall₂ (WellTypedArg Ω_m regions) vs_m paramTys := by
  induction hvcs generalizing paramTys with
  | nil =>
    cases hts
    exact .nil
  | cons hvc hvcs ih =>
    cases hts with
    | cons ht hts =>
      exact .cons (WellTypedArg.of_stateCoarsen_valCoarsen hc hvc ht) (ih hts)

private theorem ProjInput.of_valCoarsen
    {ρ : RegionVar} {v_m v_a v' : Val} {τ : Ty}
    (hvc : ValCoarsen v_m v_a)
    (hp : ProjInput ρ v_a τ v') :
    ProjInput ρ v_m τ v' := by
  induction hp generalizing v_m with
  | ignore hnoReg => exact .ignore hnoReg
  | pair _ _ ih₀ ih₁ =>
    cases hvc with
    | pair hvc₀ hvc₁ =>
      exact .pair (ih₀ hvc₀) (ih₁ hvc₁)
  | shared hnoBor =>
    cases hvc with
    | borrowShr ℓ =>
      exact .shared hnoBor
  | «mut» =>
    cases hvc with
    | borrowMut ℓ hvc₀ =>
      have h := hvc₀.invariants.2.2.1
      exact .mut (by rwa [h])

private theorem ProjInputs.of_valCoarsen
    {ρ : RegionVar} {vs_m vs_a : List Val} {paramTys : List Ty} {ps : List Val}
    (hvcs : List.Forall₂ ValCoarsen vs_m vs_a)
    (hps : ProjInputs ρ vs_a paramTys ps) :
    ProjInputs ρ vs_m paramTys ps := by
  induction hvcs generalizing ps paramTys with
  | nil =>
    cases hps
    exact .nil
  | cons hvc hvcs ih =>
    cases hps with
    | cons hp hps =>
      exact .cons (ProjInput.of_valCoarsen hvc hp) (ih hps)

private theorem instSig_pullback_coarsen_shrValid
    {Ω_n_mid Ω_n : State} {argVals vs_m : List Val}
    (hvcs : List.Forall₂ ValCoarsen vs_m argVals)
    (hc_n : StateCoarsen Ω_n_mid Ω_n)
    (hshrValid : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true →
      ∃ h v_shr, Ω_n.lookup h = some (.loanShr ℓ v_shr)) :
    ∀ v ∈ vs_m, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ h v_shr, Ω_n_mid.lookup h = some (.loanShr ℓ v_shr) := by
  induction hvcs with
  | nil =>
    intro _ h
    cases h
  | cons hvc hvcs ih =>
    intro v hv ℓ hshr
    cases hv with
    | head _ =>
      have hvc_shr : _ = _ := (hvc.invariants.2.2.2.2.2 ℓ).2.2.2.2.1
      rw [hvc_shr] at hshr
      obtain ⟨h, v_shr_a, hlook⟩ := hshrValid _ (.head _) ℓ hshr
      obtain ⟨v_shr_m, hlook_m, hvc_shr_look⟩ := hc_n.lookup_of_right hlook
      cases hvc_shr_look with
      | loanShr _ hvc_shr_inner =>
        exact ⟨h, _, hlook_m⟩
    | tail _ ht =>
      apply ih (fun v hv ℓ hshr => hshrValid v (.tail _ hv) ℓ hshr) v ht ℓ hshr

private theorem instSig_pullback_coarsen_disjOut
    {argVals vs_m : List Val} {v_out : Val}
    (hvcs : List.Forall₂ ValCoarsen vs_m argVals)
    (hdisjOut : ∀ v ∈ argVals, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false) :
    ∀ v ∈ vs_m, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false := by
  induction hvcs with
  | nil => intro _ hv; cases hv
  | cons hvc _ ih =>
    intro v hv ℓ hout_l
    cases hv with
    | head _ =>
      rw [(hvc.invariants.2.2.2.2.2 ℓ).1]
      exact hdisjOut _ (.head _) ℓ hout_l
    | tail _ ht =>
      exact ih (fun w hw => hdisjOut w (.tail _ hw)) v ht ℓ hout_l

private theorem instSig_pullback_coarsen
    {Ω_n_mid Ω_n : State} {regions : List RegionVar} {paramTys : List Ty} {argVals vs_m : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω_n regions paramTys argVals retTy As v_out)
    (hvcs : List.Forall₂ ValCoarsen vs_m argVals)
    (hc_n : StateCoarsen Ω_n_mid Ω_n) :
    ∃ (A_in A_out : RegionVar → List Val) (absIds : List AbsId),
      As = (absIds.zip regions).map (fun (id, ρ) => { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ }) ∧
      absIds.length = regions.length ∧
      absIds.Nodup ∧
      (∀ id ∈ absIds, Ω_n_mid.FreshAbsId id) ∧
      List.Forall₂ (WellTypedArg Ω_n_mid regions) vs_m paramTys ∧
      (∀ ρ ∈ regions, ProjInputs ρ vs_m paramTys (A_in ρ)) ∧
      ProjOutput Ω_n retTy v_out A_out ∧
      (∀ v ∈ vs_m, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ h v_shr, Ω_n_mid.lookup h = some (.loanShr ℓ v_shr)) ∧
      (∀ v ∈ vs_m, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false) := by
  cases hinst with
  | mk hlen hnodupAbs hfreshAbs htyped hin hout hshrValid hdisjOut =>
    refine ⟨_, _, _, rfl, hlen, hnodupAbs, ?_, ?_, ?_, hout, ?_, ?_⟩
    · intro id hid
      rw [StateCoarsen.freshAbsId_iff hc_n]
      exact hfreshAbs id hid
    · exact WellTypedArg.forall₂_of_stateCoarsen_valCoarsen hc_n hvcs htyped
    · intro ρ hρ
      exact ProjInputs.of_valCoarsen hvcs (hin ρ hρ)
    · exact instSig_pullback_coarsen_shrValid hvcs hc_n hshrValid
    · exact instSig_pullback_coarsen_disjOut hvcs hdisjOut

theorem exists_freshOddLoan (Ω : State) : ∃ ℓ, Ω.FreshLoan ℓ ∧ ℓ % 2 = 1 := by
  let ℓ := Ω.maxLoan
  have h_mod := Nat.mod_two_eq_zero_or_one ℓ
  rcases h_mod with h_mod | h_mod
  · refine ⟨ℓ + 1, State.freshLoan_of_maxLoan_lt (by omega), ?_⟩
    rw [Nat.add_mod, h_mod]
  · refine ⟨ℓ + 2, State.freshLoan_of_maxLoan_lt (by omega), ?_⟩
    rw [Nat.add_mod, h_mod]

theorem exists_freshOddSym (Ω : State) : ∃ σ, Ω.FreshSym σ ∧ σ % 2 = 1 := by
  let σ := Ω.maxSym
  have h_mod := Nat.mod_two_eq_zero_or_one σ
  rcases h_mod with h_mod | h_mod
  · refine ⟨σ + 1, State.freshSym_of_maxSym_lt (by omega), ?_⟩
    rw [Nat.add_mod, h_mod]
  · refine ⟨σ + 2, State.freshSym_of_maxSym_lt (by omega), ?_⟩
    rw [Nat.add_mod, h_mod]

theorem exists_freshAbsId (Ω : State) : ∃ id, Ω.FreshAbsId id := by
  refine ⟨Ω.maxAbsId + 1, State.freshAbsId_of_maxAbsId_lt (by omega)⟩

theorem exists_freshUnnamed (Ω : State) : ∃ u, Ω (.unnamed u) = none := by
  refine ⟨Ω.maxUnnamed + 1, Ω.unnamed_eq_none_of_maxUnnamed_lt (by omega)⟩

theorem State.FreshLoan.pushAbs_custom {Ω : State} {ℓ : Loan} {A : RegionAbs}
    (hfresh : Ω.FreshLoan ℓ) (hA : ∀ v ∈ A.vals, v.containsLoan ℓ = Bool.false) :
    (Ω.pushAbs A).FreshLoan ℓ := by
  rintro (⟨id, w, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hfresh (Or.inl ⟨id, w, hlook, hcon⟩)
  · rcases List.mem_append.mp hB with hB | hB
    · exact hfresh (Or.inr ⟨B, hB, hcon⟩)
    · rcases List.mem_singleton.mp hB with rfl
      simp only [RegionAbs.containsLoan, List.any_eq_true] at hcon
      rcases hcon with ⟨v, hv_mem, hv_con⟩
      have := hA v hv_mem
      rw [hv_con] at this
      contradiction

theorem State.FreshSym.pushAbs_custom {Ω : State} {σ : SymId} {A : RegionAbs}
    (hfresh : Ω.FreshSym σ) (hA : ∀ v ∈ A.vals, v.containsSym σ = Bool.false) :
    (Ω.pushAbs A).FreshSym σ := by
  rintro (⟨id, w, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hfresh (Or.inl ⟨id, w, hlook, hcon⟩)
  · rcases List.mem_append.mp hB with hB | hB
    · exact hfresh (Or.inr ⟨B, hB, hcon⟩)
    · rcases List.mem_singleton.mp hB with rfl
      simp only [RegionAbs.containsSym, List.any_eq_true] at hcon
      rcases hcon with ⟨v, hv_mem, hv_con⟩
      have := hA v hv_mem
      rw [hv_con] at this
      contradiction

theorem WellTypedArg.ty_eq_of_hasBorrows_false {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (hwt : WellTypedArg Ω regions v τ) (hnoBor : τ.hasBorrows = Bool.false) : v.ty = τ := by
  induction hwt with
  | symbolic _ _ _ hty => exact hty
  | pair _ _ ih₀ ih₁ => 
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
    simp [Val.ty, ih₀ hnoBor.1, ih₁ hnoBor.2]
  | shared => exact False.elim (Bool.noConfusion hnoBor)
  | «mut» => exact False.elim (Bool.noConfusion hnoBor)

theorem StateRel.frame_arg_symbolic
    {Ω : State} {regions : List RegionVar}
    {v_m : Val} {τ : Ty} {σ : SymId}
    {sub : IdSubst}
    {h : Hole}
    (hwt : WellTypedArg Ω regions v_m τ)
    (hsf_m : v_m.isSymFree = Bool.true)
    (hnoBor : τ.hasBorrows = Bool.false)
    (hfreshSym : Ω.FreshSym (sub.sym σ))
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some v_m) :
    ∃ (Ω_end : State),
      StateRel Ω Ω_end ∧
      Ω_end.lookup h = some (.sym (sub.sym σ) τ) ∧
      ∀ ρ, ReborrowExtSpec [] []
        (projInputBorrows ρ v_m τ) (projInputBorrows ρ v_m τ) := by
  have hplain : v_m.isPlainVal = Bool.true := WellTypedArg.isPlainVal_of_hasBorrows_false hwt hnoBor
  have hsize : v_m.sizeof = τ.sizeof := WellTypedArg.sizeof_eq hwt
  have hty : v_m.ty = τ := WellTypedArg.ty_eq_of_hasBorrows_false hwt hnoBor
  have huniq : h.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotAbs
  obtain ⟨Ω_end, hupd, _⟩ := State.update_lookup_self hlook (.sym (sub.sym σ) τ)
  refine ⟨Ω_end, ?_, ?_, ?_⟩
  · exact StateRel.toSymbolic hlook hplain hfreshSym hupd hsize hty huniq
  · exact State.lookup_self_of_update_not_insideAbs hnotAbs hlook hupd
  · intro ρ
    have hproj_bor_empty : projInputBorrows ρ v_m _ = [] := projInputBorrows_eq_nil_of_containsRegion_false (Ty.containsRegion_false_of_hasBorrows_false hnoBor ρ)
    simp [hproj_bor_empty]
    exact ReborrowExtSpec.empty

theorem StateRel.frame_arg_mut
    {Ω : State} {regions : List RegionVar}
    {τ : Ty} {h : Hole}
    {ℓ₀ : Loan} {v₀ : Val} {ρ : RegionVar}
    {ℓ_ext ℓ_in : Loan} {σ_in : SymId}
    (hwt : WellTypedArg Ω regions (.borrowMut ℓ₀ v₀) (.refMut ρ τ))
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some (.borrowMut ℓ₀ v₀))
    (hfreshLoan_ext : Ω.FreshLoan ℓ_ext)
    (hfreshLoan_in : Ω.FreshLoan ℓ_in)
    (hfreshSym_in : Ω.FreshSym σ_in)
    (hneq_ext_in : ℓ_ext ≠ ℓ_in) :
    ∃ (Ω_end : State) (A_reb _A_in : RegionVar → List Val),
      StateRel Ω Ω_end ∧
      Ω_end.lookup h = some (.borrowMut ℓ_in (.sym σ_in τ)) ∧
      ∀ ρ', ReborrowExtSpec (A_reb ρ') (if ρ' == ρ then [.borrowMut ℓ_ext (.ignored τ)] else [])
        (projInputBorrows ρ' (.borrowMut ℓ₀ v₀) (.refMut ρ τ)) (projInputBorrows ρ' (.borrowMut ℓ₀ v₀) (.refMut ρ τ)) := by
  have ⟨hplain, hsize, hty⟩ : v₀.isPlainVal = Bool.true ∧ v₀.sizeof = τ.sizeof ∧ v₀.ty = τ := by
    cases hwt with
    | symbolic hnoBor => exact False.elim (Bool.noConfusion hnoBor)
    | «mut» _ _ hplain hsize hty => exact ⟨hplain, hsize, hty⟩
  obtain ⟨Ω₁, hupd₁, hlook₁⟩ := State.update_lookup_self hlook (.borrowMut ℓ_ext v₀)
  have ⟨u₁, hfreshAnon₁⟩ := exists_freshUnnamed Ω₁
  have ⟨absId_reb, hfreshAbs_reb⟩ := exists_freshAbsId Ω₁
  let A_reb : RegionAbs := { absId := absId_reb, regions := [ρ], vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_ext τ] }
  have hneq_in_0 : ℓ_in ≠ ℓ₀ := by
    intro heq
    have hcon : (Val.borrowMut ℓ₀ v₀).containsLoan ℓ_in = Bool.true := by simp [Val.containsLoan, heq]
    have := State.containsLoan_of_lookup_val hlook hcon
    exact False.elim (hfreshLoan_in this)
  have hnoLoan_v₀ : v₀.containsLoan ℓ_in = Bool.false := by
    cases eq : v₀.containsLoan ℓ_in
    · rfl
    · have hcon : (Val.borrowMut ℓ₀ v₀).containsLoan ℓ_in = Bool.true := by simp [Val.containsLoan, eq]
      have := State.containsLoan_of_lookup_val hlook hcon
      exact False.elim (hfreshLoan_in this)
  have hfreshLoan_in' : (Ω₁.pushAbs A_reb).FreshLoan ℓ_in := by
    apply State.FreshLoan.pushAbs_custom (A := A_reb)
    · exact State.FreshLoan.of_update hfreshLoan_in hupd₁ (by simp [Val.containsLoan, beq_false_of_ne hneq_ext_in.symm, hnoLoan_v₀])
    · intro v hv
      change v ∈ [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_ext τ] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · simp [Val.containsLoan, beq_false_of_ne hneq_in_0]
      · simp [Val.containsLoan, beq_false_of_ne hneq_ext_in.symm]
  have hlook₂ : (Ω₁.pushAbs A_reb).lookup h = some (.borrowMut ℓ_ext v₀) := by
    rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
        State.lookup_self_of_update_not_insideAbs hnotAbs hlook hupd₁]
  obtain ⟨Ω₂, hupd₂, hlook₂'⟩ := State.update_lookup_self hlook₂ (.borrowMut ℓ_in v₀)
  have ⟨u₂, hfreshAnon₂⟩ := exists_freshUnnamed Ω₂
  have ⟨absId_in, hfreshAbs_in⟩ := exists_freshAbsId Ω₂
  let A_in : RegionAbs := { absId := absId_in, regions := [ρ], vals := [.borrowMut ℓ_ext (.ignored τ), .loanMut ℓ_in τ] }
  have hnoSym_v₀ : v₀.containsSym σ_in = Bool.false := by
    have hnot := State.containsSym_false_of_lookup_of_freshSym hfreshSym_in hlook
    simp [Val.containsSym] at hnot
    exact hnot
  have hfreshSym_in' : (Ω₂.pushAbs A_in).FreshSym σ_in := by
    apply State.FreshSym.pushAbs_custom (A := A_in)
    · have hf₁ := State.FreshSym.of_update hfreshSym_in hupd₁ (by exact hnoSym_v₀)
      have hf₂ := State.FreshSym.pushAbs_custom (A := A_reb) hf₁ (by
        intro v hv
        change v ∈ [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_ext τ] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · rfl
        · rfl)
      exact State.FreshSym.of_update hf₂ hupd₂ hnoSym_v₀
    · intro v hv
      change v ∈ [.borrowMut ℓ_ext (.ignored τ), .loanMut ℓ_in τ] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · rfl
      · simp [Val.containsSym]
  have hlook_h : (Ω₂.pushAbs A_in).lookup h = some (.borrowMut ℓ_in v₀) := by
    rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
        State.lookup_self_of_update_not_insideAbs hnotAbs hlook₂ hupd₂]
  obtain ⟨Ω₃, hupd₃_h, hlook₃'⟩ := State.update_lookup_self hlook_h (.borrowMut ℓ_in (.sym σ_in τ))
  have hupd₃ : (Ω₂.pushAbs A_in).update (.step h .borrowMut) (.sym σ_in τ) = some Ω₃ := by
    simp [State.update, hlook_h, hupd₃_h]
  have ⟨hrel, hspec⟩ := StateRel.frame_mutBorrow_arg (ρ := ρ) hlook hnotAbs hplain hsize hty
    hfreshLoan_ext hupd₁ hfreshAnon₁ hfreshAbs_reb
    hfreshLoan_in' hupd₂ hfreshAnon₂ hfreshAbs_in hfreshSym_in' hupd₃
  refine ⟨Ω₃, fun ρ' => if ρ' == ρ then A_reb.vals else [], fun ρ' => if ρ' == ρ then A_in.vals else [], ?_, ?_, ?_⟩
  · exact hrel
  · exact State.lookup_self_of_update_not_insideAbs (by simpa [Hole.insideAbs] using hnotAbs) hlook_h hupd₃_h
  · intro ρ'
    by_cases h_eq : ρ' = ρ
    · cases h_eq
      simpa [projInputBorrows, A_reb] using hspec
    · have hbeq : (ρ' == ρ) = Bool.false := beq_false_of_ne h_eq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, projInputBorrows]
      exact ReborrowExtSpec.empty

theorem StateRel.frame_arg_shared
    {Ω : State}
    {τ : Ty} {h : Hole}
    {ℓ₀ : Loan} {ρ : RegionVar}
    {ℓ_ext ℓ_in : Loan} {σ_ext σ_in : SymId}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some (.borrowShr ℓ₀))
    (huniq : Ω.AllUniqueAbs)
    (h_loan_ex : ∃ h_loan v_shr, Ω.lookup h_loan = some (.loanShr ℓ₀ v_shr) ∧ v_shr.isPlainVal = Bool.true ∧ v_shr.sizeof = τ.sizeof ∧ v_shr.ty = τ ∧ h_loan.UniqueAbsIn Ω)
    (hfreshLoan_ext : Ω.FreshLoan ℓ_ext)
    (hfreshSym_ext : Ω.FreshSym σ_ext)
    (hfreshLoan_in : Ω.FreshLoan ℓ_in)
    (hfreshSym_in : Ω.FreshSym σ_in)
    (hneq_ext_in_l : ℓ_ext ≠ ℓ_in)
    (hneq_ext_in_s : σ_ext ≠ σ_in) :
    ∃ (Ω_end : State) (A_reb _A_in : RegionVar → List Val),
      StateRel Ω Ω_end ∧
      Ω_end.lookup h = some (.borrowShr ℓ_in) ∧
      ∀ ρ', ReborrowExtSpec (A_reb ρ') (if ρ' == ρ then [.borrowShr ℓ_ext] else [])
        (A_reb ρ') (projInputBorrows ρ' (.borrowShr ℓ₀) (.ref ρ τ)) := by
  rcases h_loan_ex with ⟨h_loan, v_shr, hloan, hplain, hsize, hty, _⟩
  obtain ⟨Ω₁, hupd₁, hlook₁⟩ := State.update_lookup_self hlook (.borrowShr ℓ_ext)
  have ⟨absId_reb, hfreshAbs_reb⟩ := exists_freshAbsId Ω
  let A_reb : RegionAbs := { absId := absId_reb, regions := [ρ], vals := [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)] }
  have hneq_in_0 : ℓ_in ≠ ℓ₀ := by
    intro heq
    have hcon : (Val.borrowShr ℓ₀).containsLoan ℓ_in = Bool.true := by simp [Val.containsLoan, heq]
    have := State.containsLoan_of_lookup_val hlook hcon
    exact False.elim (hfreshLoan_in this)
  have hfreshLoan_in' : (Ω₁.pushAbs A_reb).FreshLoan ℓ_in := by
    apply State.FreshLoan.pushAbs_custom (A := A_reb)
    · exact State.FreshLoan.of_update hfreshLoan_in hupd₁ (by simp [Val.containsLoan, beq_false_of_ne hneq_ext_in_l.symm])
    · intro v hv
      change v ∈ [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · simp [Val.containsLoan, beq_false_of_ne hneq_in_0]
      · simp [Val.containsLoan, beq_false_of_ne hneq_ext_in_l.symm]
  have hfreshSym_in' : (Ω₁.pushAbs A_reb).FreshSym σ_in := by
    apply State.FreshSym.pushAbs_custom (A := A_reb)
    · exact State.FreshSym.of_update hfreshSym_in hupd₁ (by simp [Val.containsSym])
    · intro v hv
      change v ∈ [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · simp [Val.containsSym]
      · simp [Val.containsSym, beq_false_of_ne hneq_ext_in_s.symm]
  have ⟨absId_in, hfreshAbs_in⟩ := exists_freshAbsId (Ω₁.pushAbs A_reb)
  have hlook₂ : (Ω₁.pushAbs A_reb).lookup h = some (.borrowShr ℓ_ext) := by
    rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
        State.lookup_self_of_update_not_insideAbs hnotAbs hlook hupd₁]
  obtain ⟨Ω₂, hupd₂, hlook₂'⟩ := State.update_lookup_self hlook₂ (.borrowShr ℓ_in)
  let A_in : RegionAbs := { absId := absId_in, regions := [ρ], vals := [.borrowShr ℓ_ext, .loanShr ℓ_in (.sym σ_in τ)] }
  have ⟨hrel, hspec⟩ := StateRel.frame_sharedBorrow_arg (r_in := [ρ]) (ρ := ρ) hloan hplain hlook hnotAbs hsize hty
    hfreshLoan_ext hfreshSym_ext hfreshAbs_reb hupd₁ hfreshLoan_in' hfreshSym_in' hfreshAbs_in hupd₂ (State.AllUniqueAbs.uniqueAbsIn huniq h_loan)
  refine ⟨Ω₂.pushAbs A_in, fun ρ' => if ρ' == ρ then A_reb.vals else [], fun ρ' => if ρ' == ρ then A_in.vals else [], ?_, ?_, ?_⟩
  · exact hrel
  · rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs]
    exact State.lookup_self_of_update_not_insideAbs hnotAbs hlook₂ hupd₂
  · intro ρ'
    by_cases h_eq : ρ' = ρ
    · cases h_eq
      simpa [projInputBorrows, A_reb] using hspec
    · have hbeq : (ρ' == ρ) = Bool.false := beq_false_of_ne h_eq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, projInputBorrows]
      exact ReborrowExtSpec.empty
























theorem WellTypedArg.mono_lookup {Ω Ω' : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (hwt : WellTypedArg Ω regions v τ)
    (hmono : ∀ ℓ v_shr h_loan, v.containsBorrowShrRes ℓ = Bool.true → v_shr.isPlainVal = Bool.true →
      Ω.lookup h_loan = some (.loanShr ℓ v_shr) → Ω'.lookup h_loan = some (.loanShr ℓ v_shr)) :
    WellTypedArg Ω' regions v τ := by
  induction hwt with
  | symbolic hnoBor hplain hsize hty => exact .symbolic hnoBor hplain hsize hty
  | pair _ _ ih₀ ih₁ =>
    exact .pair
      (ih₀ (fun ℓ v_shr h_loan h_in hplain hlook => hmono ℓ v_shr h_loan (by simp [Val.containsBorrowShrRes, h_in]) hplain hlook))
      (ih₁ (fun ℓ v_shr h_loan h_in hplain hlook => hmono ℓ v_shr h_loan (by simp [Val.containsBorrowShrRes, h_in]) hplain hlook))
  | shared hmem hnoBor hlook hplain hsize hty =>
    exact .shared hmem hnoBor (hmono _ _ _ (by simp [Val.containsBorrowShrRes]) hplain hlook) hplain hsize hty
  | «mut» hmem hnoBor hplain hsize hty => exact .mut hmem hnoBor hplain hsize hty

private theorem AbsMap.containsLoan_append_iff {A₀ A₁ : RegionVar → List Val} {ℓ : Loan} :
    AbsMap.containsLoan (fun ρ => A₀ ρ ++ A₁ ρ) ℓ ↔
      AbsMap.containsLoan A₀ ℓ ∨ AbsMap.containsLoan A₁ ℓ := by
  constructor
  · rintro ⟨ρ, w, hw, hcon⟩
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact Or.inl ⟨ρ, w, hw₀, hcon⟩
    · exact Or.inr ⟨ρ, w, hw₁, hcon⟩
  · rintro (⟨ρ, w, hw₀, hcon⟩ | ⟨ρ, w, hw₁, hcon⟩)
    · exact ⟨ρ, w, List.mem_append_left _ hw₀, hcon⟩
    · exact ⟨ρ, w, List.mem_append_right _ hw₁, hcon⟩

private theorem AbsMap.containsSym_append_iff {A₀ A₁ : RegionVar → List Val} {σ : SymId} :
    AbsMap.containsSym (fun ρ => A₀ ρ ++ A₁ ρ) σ ↔
      AbsMap.containsSym A₀ σ ∨ AbsMap.containsSym A₁ σ := by
  constructor
  · rintro ⟨ρ, w, hw, hcon⟩
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact Or.inl ⟨ρ, w, hw₀, hcon⟩
    · exact Or.inr ⟨ρ, w, hw₁, hcon⟩
  · rintro (⟨ρ, w, hw₀, hcon⟩ | ⟨ρ, w, hw₁, hcon⟩)
    · exact ⟨ρ, w, List.mem_append_left _ hw₀, hcon⟩
    · exact ⟨ρ, w, List.mem_append_right _ hw₁, hcon⟩

private theorem InitExtern.not_containsSym {Ω : State} {τ : Ty} {A_ext : RegionVar → List Val}
    (hext : InitExtern Ω τ A_ext) (σ : SymId) :
    ¬ AbsMap.containsSym A_ext σ := by
  induction hext with
  | symbolic _ =>
    rintro ⟨_, _, hw, _⟩; nomatch hw
  | pair _ _ _ ih₀ ih₁ =>
    rintro ⟨ρ, w, hw, hcon⟩
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact ih₀ ⟨ρ, w, hw₀, hcon⟩
    · exact ih₁ ⟨ρ, w, hw₁, hcon⟩
  | shared _ _ =>
    rintro ⟨_, _, hw, hcon⟩
    dsimp only at hw
    split at hw <;> simp_all [Val.containsSym]
  | «mut» _ _ =>
    rintro ⟨_, _, hw, hcon⟩
    dsimp only at hw
    split at hw <;> simp_all [Val.containsSym]

private theorem InitExtern.pair_inv {Ω : State} {τ₀ τ₁ : Ty} {A_ext : RegionVar → List Val}
    (hext : InitExtern Ω (.pair τ₀ τ₁) A_ext) :
    ∃ A_ext₀ A_ext₁ : RegionVar → List Val,
      A_ext = (fun ρ => A_ext₀ ρ ++ A_ext₁ ρ) ∧
      InitExtern Ω τ₀ A_ext₀ ∧
      InitExtern Ω τ₁ A_ext₁ ∧
      DisjAbsLoan A_ext₀ A_ext₁ := by
  cases hext with
  | symbolic hnoBor =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
    exact ⟨fun _ => [], fun _ => [], rfl, .symbolic hnoBor.1, .symbolic hnoBor.2,
      fun _ ⟨_, _, hw, _⟩ => by nomatch hw⟩
  | pair h₀ h₁ hdisj =>
    exact ⟨_, _, rfl, h₀, h₁, hdisj⟩

private theorem WellTypedArg.pair_inv_of_isSymFree {Ω : State} {regions : List RegionVar}
    {v_m : Val} {τ₀ τ₁ : Ty}
    (hwt : WellTypedArg Ω regions v_m (.pair τ₀ τ₁))
    (hsf : v_m.isSymFree = Bool.true) :
    ∃ v_m₀ v_m₁,
      v_m = .pair v_m₀ v_m₁ ∧
      WellTypedArg Ω regions v_m₀ τ₀ ∧
      WellTypedArg Ω regions v_m₁ τ₁ ∧
      v_m₀.isSymFree = Bool.true ∧
      v_m₁.isSymFree = Bool.true := by
  cases hwt with
  | pair h₀ h₁ =>
    simp only [Val.isSymFree, Bool.and_eq_true] at hsf
    exact ⟨_, _, rfl, h₀, h₁, hsf.1, hsf.2⟩
  | symbolic hnoBor hplain _ hty =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
    cases v_m with
    | lit l => cases l <;> simp [Val.ty] at hty
    | sym _ _ => simp [Val.isSymFree] at hsf
    | left _ _ | right _ _ => simp [Val.ty] at hty
    | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
      simp [Val.isPlainVal] at hplain
    | pair v_m₀ v_m₁ =>
      simp only [Val.ty, Ty.pair.injEq] at hty
      simp only [Val.isPlainVal, Val.isSymFree, Bool.and_eq_true] at hplain hsf
      exact ⟨v_m₀, v_m₁, rfl,
        .symbolic hnoBor.1 hplain.1 (by rw [← hty.1, Val.sizeof_ty]) hty.1,
        .symbolic hnoBor.2 hplain.2 (by rw [← hty.2, Val.sizeof_ty]) hty.2,
        hsf.1, hsf.2⟩

private theorem Val.containsLoanShr_false_of_isPlainVal {v : Val}
    (hplain : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih => exact ih hplain
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    simp [Val.containsLoanShr, ih₀ hplain.1, ih₁ hplain.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

private theorem WellTypedArg.containsLoanShr_false {Ω : State} {regions : List RegionVar}
    {v : Val} {τ : Ty} (hwt : WellTypedArg Ω regions v τ) (ℓ : Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction hwt with
  | symbolic _ hplain _ _ => exact Val.containsLoanShr_false_of_isPlainVal hplain ℓ
  | pair _ _ ih₀ ih₁ => simp [Val.containsLoanShr, ih₀, ih₁]
  | shared _ _ _ _ _ _ => rfl
  | «mut» _ _ hplain _ _ => exact Val.containsLoanShr_false_of_isPlainVal hplain ℓ

private theorem Hole.disjoint_step_fst_snd (h : Hole) :
    (Hole.step h .fst).Disjoint (Hole.step h .snd) := by
  refine ⟨?_, ?_⟩
  · rintro (heq | hpre)
    · cases heq
    · exact Hole.not_step_isPrefixOf_of_isPrefixOf .fst (Hole.isPrefixOf_refl h) hpre
  · rintro (heq | hpre)
    · cases heq
    · exact Hole.not_step_isPrefixOf_of_isPrefixOf .snd (Hole.isPrefixOf_refl h) hpre

private theorem State.lookup_pair_of_lookup_fst_snd {Ω : State} {h : Hole} {u₀ u₁ : Val}
    (hfst : Ω.lookup (.step h .fst) = some u₀)
    (hsnd : Ω.lookup (.step h .snd) = some u₁) :
    Ω.lookup h = some (.pair u₀ u₁) := by
  simp only [State.lookup] at hfst hsnd
  split at hfst <;> try contradiction
  rename_i w₀ w₁ hlook
  rw [hlook] at hsnd
  cases hfst
  cases hsnd
  exact hlook

private theorem Hole.disjoint_loanShr_step_fst {Ω : State} {regions : List RegionVar}
    {h h_loan : Hole} {v_m₀ v_m₁ v_shr : Val} {τ₀ : Ty} {ℓ : Loan}
    (hlook : Ω.lookup h = some (.pair v_m₀ v_m₁))
    (hwt₀ : WellTypedArg Ω regions v_m₀ τ₀)
    (hbor : v_m₁.containsBorrowShrRes ℓ = Bool.true)
    (hplain_shr : v_shr.isPlainVal = Bool.true)
    (hlook_loan : Ω.lookup h_loan = some (.loanShr ℓ v_shr)) :
    h_loan.Disjoint (.step h .fst) := by
  have hlook_fst : Ω.lookup (.step h .fst) = some v_m₀ := by
    simp [State.lookup, hlook]
  refine ⟨?_, ?_⟩
  · rintro (rfl | hpre)
    · rw [hlook_fst] at hlook_loan
      injection hlook_loan with hEq
      have hcon : v_m₀.containsLoanShr ℓ = Bool.true := by rw [hEq]; simp [Val.containsLoanShr]
      rw [hwt₀.containsLoanShr_false ℓ] at hcon
      contradiction
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hpre
      rw [State.lookup_append hlook_loan vh] at hlook
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hlook
      · rw [Val.lookup_prepend] at hlook
        cases δ₀ <;> simp [Val.lookup] at hlook
        have hp := Val.isPlainVal_of_lookup hplain_shr hlook
        simp only [Val.isPlainVal, Bool.and_eq_true] at hp
        rw [Val.containsBorrowShrRes_false_of_isPlainVal hp.2 ℓ] at hbor
        contradiction
  · intro hpre
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hpre
    rw [State.lookup_append hlook_fst vh] at hlook_loan
    have hno := Val.containsLoanShr_false_of_lookup hlook_loan (hwt₀.containsLoanShr_false ℓ)
    simp [Val.containsLoanShr] at hno

theorem Hole.insideAbs_eq_of_isPrefixOf {h₁ h₂ : Hole} (h : h₁.IsPrefixOf h₂) :
    h₁.insideAbs = h₂.insideAbs := by
  induction h₂ with
  | id _ => cases h; rfl
  | abs _ _ => cases h; rfl
  | step h₂ δ ih =>
    rcases h with rfl | hpre
    · rfl
    · exact (ih hpre).trans (by rfl)

theorem Hole.Disjoint.of_insideAbs_neq {h₁ h₂ : Hole} (h₁_abs : h₁.insideAbs = Bool.true) (h₂_abs : h₂.insideAbs = Bool.false) :
    h₁.Disjoint h₂ := by
  constructor
  · intro hpre
    have heq := Hole.insideAbs_eq_of_isPrefixOf hpre
    rw [h₁_abs, h₂_abs] at heq
    contradiction
  · intro hpre
    have heq := Hole.insideAbs_eq_of_isPrefixOf hpre
    rw [h₁_abs, h₂_abs] at heq
    contradiction

inductive AbsDelta (regions : List RegionVar) :
    (RegionVar → List Val) → (RegionVar → List Val) → (RegionVar → List Val) → List RegionAbs → Prop where
  | empty :
      AbsDelta regions (fun _ => []) (fun _ => []) (fun _ => []) []
  | single {ρ : RegionVar} (hρ : ρ ∈ regions) (A_r A_io : RegionAbs) (v_ext v_out : List Val)
      (hr : A_r.regions = []) (hio : A_io.regions = [])
      (hvals_io : A_io.vals = v_ext ++ v_out) :
      AbsDelta regions
        (fun ρ' => if ρ' == ρ then A_r.vals else [])
        (fun ρ' => if ρ' == ρ then v_ext else [])
        (fun ρ' => if ρ' == ρ then v_out else [])
        [A_r, A_io]
  | append {r₀ r₁ e₀ e₁ o₀ o₁ : RegionVar → List Val} {As₀ As₁ : List RegionAbs}
      (d₀ : AbsDelta regions r₀ e₀ o₀ As₀)
      (d₁ : AbsDelta regions r₁ e₁ o₁ As₁) :
      AbsDelta regions
        (fun ρ => r₀ ρ ++ r₁ ρ)
        (fun ρ => e₀ ρ ++ e₁ ρ)
        (fun ρ => o₀ ρ ++ o₁ ρ)
        (As₀ ++ As₁)

theorem StateRel.frame_single_arg
    {Ω : State} {regions : List RegionVar}
    {v_m : Val} {τ : Ty} {v_param : Val} {A_out A_ext : RegionVar → List Val}
    {sub : IdSubst}
    {h : Hole}
    (hwt : WellTypedArg Ω regions v_m τ)
    (hsf_m : v_m.isSymFree = Bool.true)
    (hext : InitExtern State.empty τ A_ext)
    (hproj : ProjOutput State.empty τ v_param A_out)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some v_m)
    (huniq : Ω.AllUniqueAbs)
    (hdisjExtParams : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → v_param.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A_out ℓ)
    (hfreshLoan_ext : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → Ω.FreshLoan (sub.loan ℓ))
    (hfreshSym_ext : ∀ σ, AbsMap.containsSym A_ext σ → Ω.FreshSym (sub.sym σ))
    (hfreshLoan_out : ∀ ℓ, v_param.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A_out ℓ → Ω.FreshLoan (sub.loan ℓ))
    (hfreshSym_out : ∀ σ, v_param.containsSym σ = Bool.true ∨ AbsMap.containsSym A_out σ → Ω.FreshSym (sub.sym σ))
    (hsubInj : sub.Injective)
    (hneq_ext_in_l : ∀ ℓ_ext ℓ_in, AbsMap.containsLoan A_ext ℓ_ext → v_param.containsLoan ℓ_in = Bool.true ∨ AbsMap.containsLoan A_out ℓ_in → sub.loan ℓ_ext ≠ sub.loan ℓ_in)
    (hneq_ext_in_s : ∀ σ_ext σ_in, AbsMap.containsSym A_ext σ_ext → v_param.containsSym σ_in = Bool.true ∨ AbsMap.containsSym A_out σ_in → sub.sym σ_ext ≠ sub.sym σ_in)
    (hsub_sym_even : ∀ σ, (sub.sym σ) % 2 = 0)
    :
    ∃ (Ω_end : State) (A_reb A_in : RegionVar → List Val) (As_new : List RegionAbs),
      StateRel Ω Ω_end ∧
      Ω_end.lookup h = some (v_param.applySubst sub) ∧
      (∀ h', h'.Disjoint h → ((Ω.lookup h').isSome = Bool.true ∨ h'.insideAbs = Bool.false) → Ω_end.lookup h' = Ω.lookup h') ∧
      (∀ ℓ, ¬ AbsMap.containsLoan A_ext ℓ → v_param.containsLoan ℓ = Bool.false → ¬ AbsMap.containsLoan A_out ℓ → Ω.FreshLoan (sub.loan ℓ) → Ω_end.FreshLoan (sub.loan ℓ)) ∧
      (∀ σ, ¬ AbsMap.containsSym A_ext σ → v_param.containsSym σ = Bool.false → ¬ AbsMap.containsSym A_out σ → Ω.FreshSym (sub.sym σ) → Ω_end.FreshSym (sub.sym σ)) ∧
      (∀ ρ', ReborrowExtSpec (A_reb ρ') ((A_ext ρ').map (Val.applySubst sub)) (A_in ρ') (projInputBorrows ρ' v_m τ)) ∧
      Ω_end.abs = Ω.abs ++ As_new ∧
      AbsDelta regions A_reb (fun ρ => (A_ext ρ).map (Val.applySubst sub)) (fun ρ => (A_out ρ).map (Val.applySubst sub)) As_new ∧
      (∀ ρ' w σ, w ∈ A_reb ρ' → w.containsSym σ = Bool.true → σ % 2 = 1) := by
  induction hproj generalizing v_m h Ω A_ext with
  | @symbolic _ σ hnoBor_m hfreshSym_out' =>
    have hplain_m : v_m.isPlainVal = Bool.true := WellTypedArg.isPlainVal_of_hasBorrows_false hwt hnoBor_m
    have hsize_m : v_m.sizeof = _ := WellTypedArg.sizeof_eq hwt
    have hty_m : v_m.ty = _ := WellTypedArg.ty_eq_of_hasBorrows_false hwt hnoBor_m
    have huniq_m : h.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotAbs
    have hfreshSym : Ω.FreshSym (sub.sym σ) := hfreshSym_out _ (by left; simp [Val.containsSym])
    obtain ⟨Ω_end, hupd, hlook_end⟩ := State.update_lookup_self hlook ((Val.sym σ _).applySubst sub)
    refine ⟨Ω_end, fun _ => [], fun _ => [], [], ?_, hlook_end, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ hw _ => nomatch hw⟩
    · exact StateRel.toSymbolic hlook hplain_m hfreshSym (by simpa [Val.applySubst] using hupd) hsize_m hty_m huniq_m
    · intro h' hd _
      exact State.lookup_of_update_disjoint hd.symm hupd
    · intro ℓ _ _ _ hf
      exact State.FreshLoan.of_update hf hupd (by simp [Val.containsLoan, Val.applySubst])
    · intro σ' _ hnoSym _ hf
      exact State.FreshSym.of_update hf hupd (by
        simp [Val.containsSym, Val.applySubst]
        intro heq
        have hseq : σ' = σ := hsubInj.sym heq
        subst hseq
        simp [Val.containsSym] at hnoSym)
    · intro ρ
      have hproj_bor_empty : projInputBorrows ρ v_m _ = [] := projInputBorrows_eq_nil_of_containsRegion_false (Ty.containsRegion_false_of_hasBorrows_false hnoBor_m ρ)
      have hA_ext_empty : A_ext ρ = [] := InitExtern.eq_empty_of_hasBorrows_false hext hnoBor_m ρ
      simp [hproj_bor_empty, hA_ext_empty]
      apply ReborrowExtSpec.empty
    · simp [State.update_abs_eq_of_not_insideAbs hnotAbs hupd]
    · have hA_ext_eq : (fun ρ => (A_ext ρ).map (Val.applySubst sub)) = (fun _ => []) := by
        funext ρ; simp [InitExtern.eq_empty_of_hasBorrows_false hext hnoBor_m ρ]
      rw [hA_ext_eq]
      exact AbsDelta.empty
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ hproj₀ hproj₁ hdisj ih₀ ih₁ =>
    obtain ⟨v_m₀, v_m₁, rfl, hwt₀, hwt₁, hsf₀, hsf₁⟩ := WellTypedArg.pair_inv_of_isSymFree hwt hsf_m
    obtain ⟨A_ext₀, A_ext₁, rfl, hext₀, hext₁, hdisj_ext⟩ := InitExtern.pair_inv hext
    have hlook_fst : Ω.lookup (.step h .fst) = some v_m₀ := by
      simp [State.lookup, hlook]
    have hlook_snd : Ω.lookup (.step h .snd) = some v_m₁ := by
      simp [State.lookup, hlook]
    have hdisjExt₀ : ∀ ℓ, AbsMap.containsLoan A_ext₀ ℓ → v₀.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A₀ ℓ := by
      intro ℓ h₀
      obtain ⟨hval, hout⟩ := hdisjExtParams ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inl h₀))
      simp only [Val.containsLoan, Bool.or_eq_false_iff, AbsMap.containsLoan_append_iff, not_or] at hval hout
      exact ⟨hval.1, hout.1⟩
    have hfreshLoan_ext₀ : ∀ ℓ, AbsMap.containsLoan A_ext₀ ℓ → Ω.FreshLoan (sub.loan ℓ) :=
      fun ℓ h₀ => hfreshLoan_ext ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inl h₀))
    have hfreshSym_ext₀ : ∀ σ, AbsMap.containsSym A_ext₀ σ → Ω.FreshSym (sub.sym σ) :=
      fun σ h₀ => hfreshSym_ext σ (AbsMap.containsSym_append_iff.mpr (Or.inl h₀))
    have hfreshLoan_out₀ : ∀ ℓ, v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ → Ω.FreshLoan (sub.loan ℓ) := by
      intro ℓ h₀
      apply hfreshLoan_out ℓ
      rcases h₀ with h₀ | h₀
      · exact Or.inl (by simp [Val.containsLoan, h₀])
      · exact Or.inr (AbsMap.containsLoan_append_iff.mpr (Or.inl h₀))
    have hfreshSym_out₀ : ∀ σ, v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ → Ω.FreshSym (sub.sym σ) := by
      intro σ h₀
      apply hfreshSym_out σ
      rcases h₀ with h₀ | h₀
      · exact Or.inl (by simp [Val.containsSym, h₀])
      · exact Or.inr (AbsMap.containsSym_append_iff.mpr (Or.inl h₀))
    have hneq_ext_in_l₀ : ∀ ℓ_ext ℓ_in, AbsMap.containsLoan A_ext₀ ℓ_ext →
        v₀.containsLoan ℓ_in = Bool.true ∨ AbsMap.containsLoan A₀ ℓ_in → sub.loan ℓ_ext ≠ sub.loan ℓ_in := by
      intro ℓ_ext ℓ_in hext_l hin_l
      apply hneq_ext_in_l ℓ_ext ℓ_in (AbsMap.containsLoan_append_iff.mpr (Or.inl hext_l))
      rcases hin_l with hin_l | hin_l
      · exact Or.inl (by simp [Val.containsLoan, hin_l])
      · exact Or.inr (AbsMap.containsLoan_append_iff.mpr (Or.inl hin_l))
    have hneq_ext_in_s₀ : ∀ σ_ext σ_in, AbsMap.containsSym A_ext₀ σ_ext →
        v₀.containsSym σ_in = Bool.true ∨ AbsMap.containsSym A₀ σ_in → sub.sym σ_ext ≠ sub.sym σ_in :=
      fun σ_ext _ hcon _ => False.elim (hext₀.not_containsSym σ_ext hcon)
    obtain ⟨Ω_mid, A_reb₀, A_in₀, As₀, hrel₀, hlook_mid_fst, hdisj_mid, hfreshLoan_mid, hfreshSym_mid, hspec₀, habs₀, hdelta₀, hodd₀⟩ :=
      ih₀ (h := .step h .fst) hwt₀ hsf₀ hext₀ hnotAbs hlook_fst huniq hdisjExt₀ hfreshLoan_ext₀ hfreshSym_ext₀
        hfreshLoan_out₀ hfreshSym_out₀ hneq_ext_in_l₀ hneq_ext_in_s₀
    have hwt₁_mid : WellTypedArg Ω_mid regions v_m₁ τ₁ := by
      refine hwt₁.mono_lookup (fun ℓ v_shr h_loan hbor hplain_shr hlook_loan => ?_)
      have hd_loan := Hole.disjoint_loanShr_step_fst hlook hwt₀ hbor hplain_shr hlook_loan
      rw [hdisj_mid h_loan hd_loan (Or.inl (by simp [hlook_loan]))]
      exact hlook_loan
    have hlook_mid_snd : Ω_mid.lookup (.step h .snd) = some v_m₁ := by
      rw [hdisj_mid (.step h .snd) (Hole.disjoint_step_fst_snd h).symm (Or.inl (by simp [hlook_snd]))]
      exact hlook_snd
    have huniq_mid : Ω_mid.AllUniqueAbs := huniq.of_stateRel hrel₀
    have hdisjExt₁ : ∀ ℓ, AbsMap.containsLoan A_ext₁ ℓ → v₁.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A₁ ℓ := by
      intro ℓ h₁
      obtain ⟨hval, hout⟩ := hdisjExtParams ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inr h₁))
      simp only [Val.containsLoan, Bool.or_eq_false_iff, AbsMap.containsLoan_append_iff, not_or] at hval hout
      exact ⟨hval.2, hout.2⟩
    have hfreshLoan_ext₁ : ∀ ℓ, AbsMap.containsLoan A_ext₁ ℓ → Ω_mid.FreshLoan (sub.loan ℓ) := by
      intro ℓ h₁
      have hnoExt₀ : ¬ AbsMap.containsLoan A_ext₀ ℓ := fun h₀ => hdisj_ext ℓ h₀ h₁
      obtain ⟨hval, hout⟩ := hdisjExtParams ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inr h₁))
      simp only [Val.containsLoan, Bool.or_eq_false_iff, AbsMap.containsLoan_append_iff, not_or] at hval hout
      exact hfreshLoan_mid ℓ hnoExt₀ hval.1 hout.1
        (hfreshLoan_ext ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inr h₁)))
    have hfreshSym_ext₁ : ∀ σ, AbsMap.containsSym A_ext₁ σ → Ω_mid.FreshSym (sub.sym σ) :=
      fun σ h₁ => False.elim (hext₁.not_containsSym σ h₁)
    have hfreshLoan_out₁ : ∀ ℓ, v₁.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₁ ℓ → Ω_mid.FreshLoan (sub.loan ℓ) := by
      intro ℓ h₁
      have h_in_pair : (v₀.pair v₁).containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan (fun ρ => A₀ ρ ++ A₁ ρ) ℓ := by
        rcases h₁ with h₁ | h₁
        · exact Or.inl (by simp [Val.containsLoan, h₁])
        · exact Or.inr (AbsMap.containsLoan_append_iff.mpr (Or.inr h₁))
      have hnoExt₀ : ¬ AbsMap.containsLoan A_ext₀ ℓ := by
        intro h₀
        obtain ⟨hval, hout⟩ := hdisjExtParams ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inl h₀))
        rcases h_in_pair with h_in | h_in
        · rw [hval] at h_in; contradiction
        · exact hout h_in
      have hnoVal₀ : v₀.containsLoan ℓ = Bool.false := by
        cases hEq : v₀.containsLoan ℓ
        · rfl
        · obtain ⟨hval₁, hout₁⟩ := hdisj.2 ℓ (Or.inl hEq)
          rcases h₁ with h₁ | h₁
          · rw [hval₁] at h₁; contradiction
          · exact False.elim (hout₁ h₁)
      have hnoOut₀ : ¬ AbsMap.containsLoan A₀ ℓ := by
        intro h₀
        obtain ⟨hval₁, hout₁⟩ := hdisj.2 ℓ (Or.inr h₀)
        rcases h₁ with h₁ | h₁
        · rw [hval₁] at h₁; contradiction
        · exact hout₁ h₁
      exact hfreshLoan_mid ℓ hnoExt₀ hnoVal₀ hnoOut₀ (hfreshLoan_out ℓ h_in_pair)
    have hfreshSym_out₁ : ∀ σ, v₁.containsSym σ = Bool.true ∨ AbsMap.containsSym A₁ σ → Ω_mid.FreshSym (sub.sym σ) := by
      intro σ h₁
      have h_in_pair : (v₀.pair v₁).containsSym σ = Bool.true ∨ AbsMap.containsSym (fun ρ => A₀ ρ ++ A₁ ρ) σ := by
        rcases h₁ with h₁ | h₁
        · exact Or.inl (by simp [Val.containsSym, h₁])
        · exact Or.inr (AbsMap.containsSym_append_iff.mpr (Or.inr h₁))
      have hnoVal₀ : v₀.containsSym σ = Bool.false := by
        cases hEq : v₀.containsSym σ
        · rfl
        · obtain ⟨hval₁, hout₁⟩ := hdisj.1 σ (Or.inl hEq)
          rcases h₁ with h₁ | h₁
          · rw [hval₁] at h₁; contradiction
          · exact False.elim (hout₁ h₁)
      have hnoOut₀ : ¬ AbsMap.containsSym A₀ σ := by
        intro h₀
        obtain ⟨hval₁, hout₁⟩ := hdisj.1 σ (Or.inr h₀)
        rcases h₁ with h₁ | h₁
        · rw [hval₁] at h₁; contradiction
        · exact hout₁ h₁
      exact hfreshSym_mid σ (hext₀.not_containsSym σ) hnoVal₀ hnoOut₀ (hfreshSym_out σ h_in_pair)
    have hneq_ext_in_l₁ : ∀ ℓ_ext ℓ_in, AbsMap.containsLoan A_ext₁ ℓ_ext →
        v₁.containsLoan ℓ_in = Bool.true ∨ AbsMap.containsLoan A₁ ℓ_in → sub.loan ℓ_ext ≠ sub.loan ℓ_in := by
      intro ℓ_ext ℓ_in hext_l hin_l
      apply hneq_ext_in_l ℓ_ext ℓ_in (AbsMap.containsLoan_append_iff.mpr (Or.inr hext_l))
      rcases hin_l with hin_l | hin_l
      · exact Or.inl (by simp [Val.containsLoan, hin_l])
      · exact Or.inr (AbsMap.containsLoan_append_iff.mpr (Or.inr hin_l))
    have hneq_ext_in_s₁ : ∀ σ_ext σ_in, AbsMap.containsSym A_ext₁ σ_ext →
        v₁.containsSym σ_in = Bool.true ∨ AbsMap.containsSym A₁ σ_in → sub.sym σ_ext ≠ sub.sym σ_in :=
      fun σ_ext _ hcon _ => False.elim (hext₁.not_containsSym σ_ext hcon)
    obtain ⟨Ω_end, A_reb₁, A_in₁, As₁, hrel₁, hlook_end_snd, hdisj_end, hfreshLoan_end, hfreshSym_end, hspec₁, habs₁, hdelta₁, hodd₁⟩ :=
      ih₁ (h := .step h .snd) hwt₁_mid hsf₁ hext₁ hnotAbs hlook_mid_snd huniq_mid hdisjExt₁ hfreshLoan_ext₁ hfreshSym_ext₁
        hfreshLoan_out₁ hfreshSym_out₁ hneq_ext_in_l₁ hneq_ext_in_s₁
    have hlook_end_fst : Ω_end.lookup (.step h .fst) = some (v₀.applySubst sub) := by
      rw [hdisj_end (.step h .fst) (Hole.disjoint_step_fst_snd h) (Or.inl (by simp [hlook_mid_fst]))]
      exact hlook_mid_fst
    refine ⟨Ω_end, fun ρ => A_reb₀ ρ ++ A_reb₁ ρ, fun ρ => A_in₀ ρ ++ A_in₁ ρ, As₀ ++ As₁,
      StateRel.trans hrel₀ hrel₁,
      State.lookup_pair_of_lookup_fst_snd hlook_end_fst hlook_end_snd,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h' hd hcond
      have hd_fst : h'.Disjoint (.step h .fst) := hd.step_right .fst
      have hd_snd : h'.Disjoint (.step h .snd) := hd.step_right .snd
      have hmid_eq : Ω_mid.lookup h' = Ω.lookup h' := hdisj_mid h' hd_fst hcond
      have hcond_mid : (Ω_mid.lookup h').isSome = Bool.true ∨ h'.insideAbs = Bool.false := by
        rcases hcond with hsome | hnotAbs'
        · exact Or.inl (by rwa [hmid_eq])
        · exact Or.inr hnotAbs'
      rw [hdisj_end h' hd_snd hcond_mid, hmid_eq]
    · intro ℓ hnoExt hnoVal hnoOut hf
      simp only [AbsMap.containsLoan_append_iff, not_or] at hnoExt hnoOut
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hnoVal
      exact hfreshLoan_end ℓ hnoExt.2 hnoVal.2 hnoOut.2
        (hfreshLoan_mid ℓ hnoExt.1 hnoVal.1 hnoOut.1 hf)
    · intro σ hnoExt hnoVal hnoOut hf
      simp only [AbsMap.containsSym_append_iff, not_or] at hnoExt hnoOut
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hnoVal
      exact hfreshSym_end σ hnoExt.2 hnoVal.2 hnoOut.2
        (hfreshSym_mid σ hnoExt.1 hnoVal.1 hnoOut.1 hf)
    · intro ρ'
      simpa [projInputBorrows, List.map_append] using ReborrowExtSpec.append (hspec₀ ρ') (hspec₁ ρ')
    · rw [habs₁, habs₀, List.append_assoc]
    · simpa [List.map_append] using AbsDelta.append hdelta₀ hdelta₁
    · intro ρ' w σ hw hcon
      rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact hodd₀ ρ' w σ hw₀ hcon
      · exact hodd₁ ρ' w σ hw₁ hcon


  | @shared ρ_shr τ_shr σ_shr ℓ_shr hnoBor hfreshSym_out' hfreshLoan_out' =>
    cases hwt with
    | symbolic hnoBor_m => exact False.elim (by simp [Ty.hasBorrows] at hnoBor_m)
    | shared hmem_m hnoBor_m hloan_m hplain_m hsize_m hty_m =>
      rename_i ℓ₀ h_loan v_shr
      cases hext with
      | symbolic hnoBor_ext => exact False.elim (by simp [Ty.hasBorrows] at hnoBor_ext)
      | shared hnoBor_ext hfreshLoan_ext' =>
        rename_i ℓ_ext
        let ℓ_in := sub.loan ℓ_shr
        let σ_in := sub.sym σ_shr
        have huniq_loan : h_loan.UniqueAbsIn Ω := huniq.uniqueAbsIn h_loan
        have hfreshLoan_ext'' : Ω.FreshLoan (sub.loan ℓ_ext) := hfreshLoan_ext ℓ_ext ⟨ρ_shr, .borrowShr ℓ_ext, by simp, by simp [Val.containsLoan]⟩
        obtain ⟨σ_ext_val, hfreshSym_ext'', hodd_ext⟩ := exists_freshOddSym Ω
        have hfreshLoan_in : Ω.FreshLoan ℓ_in := hfreshLoan_out ℓ_shr (by left; simp [Val.containsLoan])
        have hfreshSym_in : Ω.FreshSym σ_in := hfreshSym_out σ_shr (Or.inr ⟨ρ_shr, .loanShr ℓ_shr (.sym σ_shr τ_shr), by simp, by simp [Val.containsSym]⟩)
        have hneq_ext_in_l' : sub.loan ℓ_ext ≠ ℓ_in := hneq_ext_in_l ℓ_ext ℓ_shr ⟨ρ_shr, .borrowShr ℓ_ext, by simp, by simp [Val.containsLoan]⟩ (by left; simp [Val.containsLoan])
        have hneq_ext_in_s' : σ_ext_val ≠ σ_in := by
          intro heq
          have hev : σ_in % 2 = 0 := hsub_sym_even σ_shr
          rw [← heq, hodd_ext] at hev
          contradiction

        obtain ⟨Ω₁, hupd₁, hlook₁⟩ := State.update_lookup_self hlook (.borrowShr (sub.loan ℓ_ext))
        have ⟨absId_reb, hfreshAbs_reb⟩ := exists_freshAbsId Ω
        let A_reb : RegionAbs := { absId := absId_reb, regions := [], vals := [.borrowShr ℓ₀, .loanShr (sub.loan ℓ_ext) (.sym σ_ext_val τ_shr)] }
        have hneq_in_0 : ℓ_in ≠ ℓ₀ := by
          intro heq
          have hcon : (Val.borrowShr ℓ₀).containsLoan ℓ_in = Bool.true := by simp [Val.containsLoan, heq]
          have := State.containsLoan_of_lookup_val hlook hcon
          exact False.elim (hfreshLoan_in this)

        have hfreshLoan_in' : (Ω₁.pushAbs A_reb).FreshLoan ℓ_in := by
          apply State.FreshLoan.pushAbs_custom (A := A_reb)
          · exact State.FreshLoan.of_update hfreshLoan_in hupd₁ (by simp [Val.containsLoan, beq_false_of_ne hneq_ext_in_l'.symm])
          · intro v' hv'
            change v' ∈ [.borrowShr ℓ₀, .loanShr (sub.loan ℓ_ext) (.sym σ_ext_val τ_shr)] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · simp [Val.containsLoan, beq_false_of_ne hneq_in_0]
            · simp [Val.containsLoan, beq_false_of_ne hneq_ext_in_l'.symm]

        have hfreshSym_in' : (Ω₁.pushAbs A_reb).FreshSym σ_in := by
          apply State.FreshSym.pushAbs_custom (A := A_reb)
          · exact State.FreshSym.of_update hfreshSym_in hupd₁ (by simp [Val.containsSym])
          · intro v' hv'
            change v' ∈ [.borrowShr ℓ₀, .loanShr (sub.loan ℓ_ext) (.sym σ_ext_val τ_shr)] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · simp [Val.containsSym]
            · simp [Val.containsSym, beq_false_of_ne hneq_ext_in_s'.symm]

        have ⟨absId_in, hfreshAbs_in⟩ := exists_freshAbsId (Ω₁.pushAbs A_reb)
        have hlook₂ : (Ω₁.pushAbs A_reb).lookup h = some (.borrowShr (sub.loan ℓ_ext)) := by
          rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
              State.lookup_self_of_update_not_insideAbs (by simpa using hnotAbs) hlook hupd₁]

        obtain ⟨Ω₂, hupd₂, hlook₂'⟩ := State.update_lookup_self hlook₂ (.borrowShr ℓ_in)
        let A_in_abs : RegionAbs := { absId := absId_in, regions := [], vals := [.borrowShr (sub.loan ℓ_ext), .loanShr ℓ_in (.sym σ_in τ_shr)] }

        have ⟨hrel, hspec⟩ := StateRel.frame_sharedBorrow_arg (r_in := []) (ρ := ρ_shr) hloan_m hplain_m hlook hnotAbs hsize_m hty_m
          hfreshLoan_ext'' hfreshSym_ext'' hfreshAbs_reb hupd₁ hfreshLoan_in' hfreshSym_in' hfreshAbs_in hupd₂ huniq_loan

        refine ⟨Ω₂.pushAbs A_in_abs, fun ρ' => if ρ' == ρ_shr then A_reb.vals else [], fun ρ' => if ρ' == ρ_shr then A_reb.vals else [], [A_reb, A_in_abs], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact hrel
        · rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs]
          exact State.lookup_self_of_update_not_insideAbs (by simpa [Hole.insideAbs] using hnotAbs) hlook₂ hupd₂
        · intro h' hd hcond
          have hl1 : (Ω₁.pushAbs A_reb).lookup h' = Ω.lookup h' := by
            rcases hcond with hlook' | hnotAbs'
            · have hlook₁ : Ω₁.lookup h' = Ω.lookup h' := State.lookup_of_update_disjoint hd.symm hupd₁
              cases hv : Ω.lookup h'
              · simp [hv] at hlook'
              · rw [hv] at hlook₁
                exact State.lookup_pushAbs_of_lookup hlook₁ A_reb
            · rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs']
              exact State.lookup_of_update_disjoint hd.symm hupd₁
          have hl2 : (Ω₂.pushAbs A_in_abs).lookup h' = (Ω₁.pushAbs A_reb).lookup h' := by
            rcases hcond with hlook' | hnotAbs'
            · have hlook₂_h' : Ω₂.lookup h' = (Ω₁.pushAbs A_reb).lookup h' := State.lookup_of_update_disjoint hd.symm hupd₂
              cases hv : Ω.lookup h'
              · simp [hv] at hlook'
              · rw [hl1, hv] at hlook₂_h' ⊢
                exact State.lookup_pushAbs_of_lookup hlook₂_h' A_in_abs
            · rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs']
              exact State.lookup_of_update_disjoint hd.symm hupd₂
          rw [hl2, hl1]
        · intro ℓ_new hnoExt hnoParam _ hf
          have hneq_ext : sub.loan ℓ_new ≠ sub.loan ℓ_ext := by
            intro heq
            have : ℓ_new = ℓ_ext := hsubInj.loan heq
            subst this
            revert hnoExt
            simp [AbsMap.containsLoan, Val.containsLoan]
          have hneq_in : sub.loan ℓ_new ≠ ℓ_in := by
            intro heq
            have : ℓ_new = ℓ_shr := hsubInj.loan heq
            subst this
            revert hnoParam
            simp [Val.containsLoan]
          have hneq_0 : sub.loan ℓ_new ≠ ℓ₀ := by
            intro heq
            have hcon : (Val.borrowShr ℓ₀).containsLoan (sub.loan ℓ_new) = Bool.true := by simp [Val.containsLoan, heq]
            have := State.containsLoan_of_lookup_val hlook hcon
            exact False.elim (hf this)
          have hf₁ := State.FreshLoan.of_update hf hupd₁ (by simp [Val.containsLoan, beq_false_of_ne hneq_ext])
          have hf_reb := State.FreshLoan.pushAbs_custom (A := A_reb) hf₁ (by
            intro v' hv'
            change v' ∈ [.borrowShr ℓ₀, .loanShr (sub.loan ℓ_ext) (.sym σ_ext_val τ_shr)] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · simp [Val.containsLoan, beq_false_of_ne hneq_0]
            · simp [Val.containsLoan, beq_false_of_ne hneq_ext]
          )
          have hf₂ := State.FreshLoan.of_update hf_reb hupd₂ (by simp [Val.containsLoan, beq_false_of_ne hneq_in])
          exact State.FreshLoan.pushAbs_custom (A := A_in_abs) hf₂ (by
            intro v' hv'
            change v' ∈ [.borrowShr (sub.loan ℓ_ext), .loanShr ℓ_in (.sym σ_in τ_shr)] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · simp [Val.containsLoan, beq_false_of_ne hneq_ext]
            · simp [Val.containsLoan, beq_false_of_ne hneq_in]
          )
        · intro σ_new _ _ hnoOut hf
          have hneq_ext : sub.sym σ_new ≠ σ_ext_val := by
            intro heq
            have hev := hsub_sym_even σ_new
            rw [heq, hodd_ext] at hev
            contradiction
          have hneq_in : sub.sym σ_new ≠ σ_in := by
            intro heq
            have : σ_new = σ_shr := hsubInj.sym heq
            subst this
            exact hnoOut ⟨ρ_shr, .loanShr ℓ_shr (.sym σ_new τ_shr), by simp, by simp [Val.containsSym]⟩
          have hf₁ := State.FreshSym.of_update hf hupd₁ (by simp [Val.containsSym])
          have hf_reb := State.FreshSym.pushAbs_custom (A := A_reb) hf₁ (by
            intro v' hv'
            change v' ∈ [.borrowShr ℓ₀, .loanShr (sub.loan ℓ_ext) (.sym σ_ext_val τ_shr)] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · rfl
            · simp [Val.containsSym, beq_false_of_ne hneq_ext]
          )
          have hf₂ := State.FreshSym.of_update hf_reb hupd₂ (by simp [Val.containsSym])
          exact State.FreshSym.pushAbs_custom (A := A_in_abs) hf₂ (by
            intro v' hv'
            change v' ∈ [.borrowShr (sub.loan ℓ_ext), .loanShr ℓ_in (.sym σ_in τ_shr)] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · rfl
            · simp [Val.containsSym, beq_false_of_ne hneq_in]
          )
        · intro ρ'
          by_cases h_eq : ρ' = ρ_shr
          · cases h_eq
            simp [Val.applySubst]
            simpa [projInputBorrows, A_reb] using hspec
          · have hbeq : (ρ' == ρ_shr) = Bool.false := beq_false_of_ne h_eq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, projInputBorrows]
            exact ReborrowExtSpec.empty
        · simp [State.pushAbs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd₂,
            State.update_abs_eq_of_not_insideAbs hnotAbs hupd₁]
        · have hext_eq : (fun ρ => List.map (Val.applySubst sub) (if ρ == ρ_shr then [Val.borrowShr ℓ_ext] else [])) =
              (fun ρ' => if ρ' == ρ_shr then [Val.borrowShr (sub.loan ℓ_ext)] else []) := by
            funext ρ'; split <;> rfl
          have hout_eq : (fun ρ => List.map (Val.applySubst sub) (if ρ == ρ_shr then [Val.loanShr ℓ_shr (Val.sym σ_shr τ_shr)] else [])) =
              (fun ρ' => if ρ' == ρ_shr then [Val.loanShr ℓ_in (Val.sym σ_in τ_shr)] else []) := by
            funext ρ'; split <;> rfl
          rw [hext_eq, hout_eq]
          exact AbsDelta.single hmem_m A_reb A_in_abs [.borrowShr (sub.loan ℓ_ext)] [.loanShr ℓ_in (.sym σ_in τ_shr)] rfl rfl rfl
        · intro ρ' w σ hw hcon
          dsimp only [A_reb] at hw
          split at hw
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · simp [Val.containsSym] at hcon
            · simp only [Val.containsSym, beq_iff_eq] at hcon
              subst hcon; exact hodd_ext
          · nomatch hw
  | @«mut» ρ_mut τ_mut σ_mut ℓ_mut hnoBor hfreshSym_out' hfreshLoan_out' =>
    cases hwt with
    | symbolic hnoBor_m => exact False.elim (by simp [Ty.hasBorrows] at hnoBor_m)
    | «mut» hmem_m hnoBor_m hplain_m hsize_m hty_m =>
      rename_i ℓ₀ v₀
      cases hext with
      | symbolic hnoBor_ext => exact False.elim (by simp [Ty.hasBorrows] at hnoBor_ext)
      | «mut» hnoBor_ext hfreshLoan_ext' =>
        rename_i ℓ_ext
        let ℓ_in := sub.loan ℓ_mut
        let σ_in := sub.sym σ_mut
        have hplain : v₀.isPlainVal = Bool.true := hplain_m
        have hsize : v₀.sizeof = τ_mut.sizeof := hsize_m
        have hty : v₀.ty = τ_mut := hty_m
        have hfreshLoan_ext'' : Ω.FreshLoan (sub.loan ℓ_ext) := hfreshLoan_ext ℓ_ext ⟨ρ_mut, .borrowMut ℓ_ext (.ignored τ_mut), by simp [InitExtern.mut], by simp [Val.containsLoan]⟩
        have hfreshLoan_in : Ω.FreshLoan ℓ_in := hfreshLoan_out ℓ_mut (by left; simp [Val.containsLoan])
        have hfreshSym_in : Ω.FreshSym σ_in := hfreshSym_out σ_mut (by left; simp [Val.containsSym])
        have hneq_ext_in_l' : sub.loan ℓ_ext ≠ ℓ_in := hneq_ext_in_l ℓ_ext ℓ_mut ⟨ρ_mut, .borrowMut ℓ_ext (.ignored τ_mut), by simp [InitExtern.mut], by simp [Val.containsLoan]⟩ (by left; simp [Val.containsLoan])

        obtain ⟨Ω₁, hupd₁, hlook₁⟩ := State.update_lookup_self hlook (.borrowMut (sub.loan ℓ_ext) v₀)
        have ⟨u₁, hfreshAnon₁⟩ := exists_freshUnnamed Ω₁
        have ⟨absId_reb, hfreshAbs_reb⟩ := exists_freshAbsId Ω₁
        let A_reb : RegionAbs := { absId := absId_reb, regions := [], vals := [.borrowMut ℓ₀ (.ignored τ_mut), .loanMut (sub.loan ℓ_ext) τ_mut] }
        have hneq_in_0 : ℓ_in ≠ ℓ₀ := by
          intro heq
          have hcon : (Val.borrowMut ℓ₀ v₀).containsLoan ℓ_in = Bool.true := by simp [Val.containsLoan, heq]
          have := State.containsLoan_of_lookup_val hlook hcon
          exact False.elim (hfreshLoan_in this)
        have hnoLoan_v₀ : v₀.containsLoan ℓ_in = Bool.false := by
          cases eq : v₀.containsLoan ℓ_in
          · rfl
          · have hcon : (Val.borrowMut ℓ₀ v₀).containsLoan ℓ_in = Bool.true := by simp [Val.containsLoan, eq]
            have := State.containsLoan_of_lookup_val hlook hcon
            exact False.elim (hfreshLoan_in this)
        have hfreshLoan_in' : (Ω₁.pushAbs A_reb).FreshLoan ℓ_in := by
          apply State.FreshLoan.pushAbs_custom (A := A_reb)
          · exact State.FreshLoan.of_update hfreshLoan_in hupd₁ (by simp [Val.containsLoan, beq_false_of_ne hneq_ext_in_l'.symm, hnoLoan_v₀])
          · intro v' hv'
            change v' ∈ [.borrowMut ℓ₀ (.ignored τ_mut), .loanMut (sub.loan ℓ_ext) τ_mut] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · simp [Val.containsLoan, beq_false_of_ne hneq_in_0]
            · simp [Val.containsLoan, beq_false_of_ne hneq_ext_in_l'.symm]
        have hlook₂ : (Ω₁.pushAbs A_reb).lookup h = some (.borrowMut (sub.loan ℓ_ext) v₀) := by
          rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
              State.lookup_self_of_update_not_insideAbs (by simpa using hnotAbs) hlook hupd₁]
        obtain ⟨Ω₂, hupd₂, hlook₂'⟩ := State.update_lookup_self hlook₂ (.borrowMut ℓ_in v₀)
        have ⟨u₂, hfreshAnon₂⟩ := exists_freshUnnamed Ω₂
        have ⟨absId_in, hfreshAbs_in⟩ := exists_freshAbsId Ω₂
        let A_in_abs : RegionAbs := { absId := absId_in, regions := [], vals := [.borrowMut (sub.loan ℓ_ext) (.ignored τ_mut), .loanMut ℓ_in τ_mut] }
        have hnoSym_v₀ : v₀.containsSym σ_in = Bool.false := by
          have hnot := State.containsSym_false_of_lookup_of_freshSym hfreshSym_in hlook
          simp [Val.containsSym] at hnot
          exact hnot
        have hfreshSym_in' : (Ω₂.pushAbs A_in_abs).FreshSym σ_in := by
          apply State.FreshSym.pushAbs_custom (A := A_in_abs)
          · have hf₁ := State.FreshSym.of_update hfreshSym_in hupd₁ (by exact hnoSym_v₀)
            have hf₂ := State.FreshSym.pushAbs_custom (A := A_reb) hf₁ (by
              intro v' hv'
              change v' ∈ [.borrowMut ℓ₀ (.ignored τ_mut), .loanMut (sub.loan ℓ_ext) τ_mut] at hv'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
              rcases hv' with rfl | rfl
              · rfl
              · rfl)
            exact State.FreshSym.of_update hf₂ hupd₂ hnoSym_v₀
          · intro v' hv'
            change v' ∈ [.borrowMut (sub.loan ℓ_ext) (.ignored τ_mut), .loanMut ℓ_in τ_mut] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · rfl
            · simp [Val.containsSym]
        have hlook_h : (Ω₂.pushAbs A_in_abs).lookup h = some (.borrowMut ℓ_in v₀) := by
          rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
              State.lookup_self_of_update_not_insideAbs (by simpa using hnotAbs) hlook₂ hupd₂]
        obtain ⟨Ω₃, hupd₃_h, hlook₃'⟩ := State.update_lookup_self hlook_h (.borrowMut ℓ_in (.sym σ_in τ_mut))
        have hupd₃ : (Ω₂.pushAbs A_in_abs).update (.step h .borrowMut) (.sym σ_in τ_mut) = some Ω₃ := by
          simp [State.update, hlook_h, hupd₃_h]
        have ⟨hrel, hspec⟩ := StateRel.frame_mutBorrow_arg (ρ := ρ_mut) hlook hnotAbs hplain hsize hty
          hfreshLoan_ext'' hupd₁ hfreshAnon₁ hfreshAbs_reb
          hfreshLoan_in' hupd₂ hfreshAnon₂ hfreshAbs_in hfreshSym_in' hupd₃
        refine ⟨Ω₃, fun ρ' => if ρ' == ρ_mut then A_reb.vals else [], fun ρ' => projInputBorrows ρ' (.borrowMut ℓ₀ v₀) (.refMut ρ_mut τ_mut), [A_reb, A_in_abs], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact hrel
        · exact State.lookup_self_of_update_not_insideAbs (by simpa [Hole.insideAbs] using hnotAbs) hlook_h hupd₃_h
        · intro h' hd hcond
          have hl1 : (Ω₁.pushAbs A_reb).lookup h' = Ω.lookup h' := by
            rcases hcond with hlook' | hnotAbs'
            · have hlook₁ : Ω₁.lookup h' = Ω.lookup h' := State.lookup_of_update_disjoint hd.symm hupd₁
              cases hv : Ω.lookup h'
              · simp [hv] at hlook'
              · rw [hv] at hlook₁
                exact State.lookup_pushAbs_of_lookup hlook₁ A_reb
            · rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs']
              exact State.lookup_of_update_disjoint hd.symm hupd₁
          have hl2 : (Ω₂.pushAbs A_in_abs).lookup h' = (Ω₁.pushAbs A_reb).lookup h' := by
            rcases hcond with hlook' | hnotAbs'
            · have hlook₂ : Ω₂.lookup h' = (Ω₁.pushAbs A_reb).lookup h' := State.lookup_of_update_disjoint hd.symm hupd₂
              cases hv : Ω.lookup h'
              · simp [hv] at hlook'
              · rw [hl1, hv] at hlook₂ ⊢
                exact State.lookup_pushAbs_of_lookup hlook₂ A_in_abs
            · rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs']
              exact State.lookup_of_update_disjoint hd.symm hupd₂
          have hl3 : Ω₃.lookup h' = (Ω₂.pushAbs A_in_abs).lookup h' := by
            exact State.lookup_of_update_disjoint hd.symm hupd₃_h
          rw [hl3, hl2, hl1]
        · intro ℓ_new hnoExt hnoParam _ hf
          have hneq_ext : sub.loan ℓ_new ≠ sub.loan ℓ_ext := by
            intro heq
            have : ℓ_new = ℓ_ext := hsubInj.loan heq
            subst this
            revert hnoExt
            simp [AbsMap.containsLoan, Val.containsLoan]
          have hneq_in : sub.loan ℓ_new ≠ ℓ_in := by
            intro heq
            have : ℓ_new = ℓ_mut := hsubInj.loan heq
            subst this
            revert hnoParam
            simp [Val.containsLoan]
          have hno_v₀ : v₀.containsLoan (sub.loan ℓ_new) = Bool.false := by
            cases eq : v₀.containsLoan (sub.loan ℓ_new)
            · rfl
            · have hcon : (Val.borrowMut ℓ₀ v₀).containsLoan (sub.loan ℓ_new) = Bool.true := by simp [Val.containsLoan, eq]
              have := State.containsLoan_of_lookup_val hlook hcon
              exact False.elim (hf this)
          have hneq_0 : sub.loan ℓ_new ≠ ℓ₀ := by
            intro heq
            have hcon : (Val.borrowMut ℓ₀ v₀).containsLoan (sub.loan ℓ_new) = Bool.true := by simp [Val.containsLoan, heq]
            have := State.containsLoan_of_lookup_val hlook hcon
            exact False.elim (hf this)
          have hf₁ := State.FreshLoan.of_update hf hupd₁ (by simp [Val.containsLoan, beq_false_of_ne hneq_ext, hno_v₀])
          have hf_reb := State.FreshLoan.pushAbs_custom (A := A_reb) hf₁ (by
            intro v' hv'
            change v' ∈ [.borrowMut ℓ₀ (.ignored τ_mut), .loanMut (sub.loan ℓ_ext) τ_mut] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · simp [Val.containsLoan, beq_false_of_ne hneq_0]
            · simp [Val.containsLoan, beq_false_of_ne hneq_ext]
          )
          have hf₂ := State.FreshLoan.of_update hf_reb hupd₂ (by simp [Val.containsLoan, beq_false_of_ne hneq_in, hno_v₀])
          have hf_in := State.FreshLoan.pushAbs_custom (A := A_in_abs) hf₂ (by
            intro v' hv'
            change v' ∈ [.borrowMut (sub.loan ℓ_ext) (.ignored τ_mut), .loanMut ℓ_in τ_mut] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · simp [Val.containsLoan, beq_false_of_ne hneq_ext]
            · simp [Val.containsLoan, beq_false_of_ne hneq_in]
          )
          exact State.FreshLoan.of_update hf_in hupd₃_h (by simp [Val.containsLoan, beq_false_of_ne hneq_in])
        · intro σ_new _ hnoParam _ hf
          have hneq_in : sub.sym σ_new ≠ σ_in := by
            intro heq
            have : σ_new = σ_mut := hsubInj.sym heq
            subst this
            revert hnoParam
            simp [Val.containsSym]
          have hno_v₀ : v₀.containsSym (sub.sym σ_new) = Bool.false := by
            have hnot := State.containsSym_false_of_lookup_of_freshSym hf hlook
            simp [Val.containsSym] at hnot
            exact hnot
          have hf₁ := State.FreshSym.of_update hf hupd₁ hno_v₀
          have hf_reb := State.FreshSym.pushAbs_custom (A := A_reb) hf₁ (by
            intro v' hv'
            change v' ∈ [.borrowMut ℓ₀ (.ignored τ_mut), .loanMut (sub.loan ℓ_ext) τ_mut] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · rfl
            · rfl
          )
          have hf₂ := State.FreshSym.of_update hf_reb hupd₂ hno_v₀
          have hf_in := State.FreshSym.pushAbs_custom (A := A_in_abs) hf₂ (by
            intro v' hv'
            change v' ∈ [.borrowMut (sub.loan ℓ_ext) (.ignored τ_mut), .loanMut ℓ_in τ_mut] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · rfl
            · rfl
          )
          exact State.FreshSym.of_update hf_in hupd₃_h (by simp [Val.containsSym, beq_false_of_ne hneq_in])
        · intro ρ'
          by_cases h_eq : ρ' = ρ_mut
          · cases h_eq
            simp [Val.applySubst]
            simpa [projInputBorrows, A_reb] using hspec
          · have hbeq : (ρ' == ρ_mut) = Bool.false := beq_false_of_ne h_eq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, projInputBorrows]
            exact ReborrowExtSpec.empty
        · simp [State.pushAbs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd₃_h,
            State.update_abs_eq_of_not_insideAbs hnotAbs hupd₂,
            State.update_abs_eq_of_not_insideAbs hnotAbs hupd₁]
        · have hext_eq : (fun ρ => List.map (Val.applySubst sub) (if ρ == ρ_mut then [Val.borrowMut ℓ_ext (Val.ignored τ_mut)] else [])) =
              (fun ρ' => if ρ' == ρ_mut then [Val.borrowMut (sub.loan ℓ_ext) (Val.ignored τ_mut)] else []) := by
            funext ρ'; split <;> rfl
          have hout_eq : (fun ρ => List.map (Val.applySubst sub) (if ρ == ρ_mut then [Val.loanMut ℓ_mut τ_mut] else [])) =
              (fun ρ' => if ρ' == ρ_mut then [Val.loanMut ℓ_in τ_mut] else []) := by
            funext ρ'; split <;> rfl
          rw [hext_eq, hout_eq]
          exact AbsDelta.single hmem_m A_reb A_in_abs [.borrowMut (sub.loan ℓ_ext) (.ignored τ_mut)] [.loanMut ℓ_in τ_mut] rfl rfl rfl
        · intro ρ' w σ hw hcon
          dsimp only [A_reb] at hw
          split at hw
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl <;> simp [Val.containsSym] at hcon
          · nomatch hw

private theorem StateRel.frame_single_arg_var
    {Ω : State} {regions : List RegionVar}
    {x : Var} {v_m : Val} {τ : Ty} {v_param : Val} {A_out A_ext : RegionVar → List Val}
    {sub : IdSubst}
    (hwt : WellTypedArg Ω regions v_m τ)
    (hsf_m : v_m.isSymFree = Bool.true)
    (hext : InitExtern State.empty τ A_ext)
    (hproj : ProjOutput State.empty τ v_param A_out)
    (hlook : Ω (.var x) = some v_m)
    (huniq : Ω.AllUniqueAbs)
    (hdisjExtParams : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → v_param.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A_out ℓ)
    (hfreshLoan_ext : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → Ω.FreshLoan (sub.loan ℓ))
    (hfreshSym_ext : ∀ σ, AbsMap.containsSym A_ext σ → Ω.FreshSym (sub.sym σ))
    (hfreshLoan_out : ∀ ℓ, v_param.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A_out ℓ → Ω.FreshLoan (sub.loan ℓ))
    (hfreshSym_out : ∀ σ, v_param.containsSym σ = Bool.true ∨ AbsMap.containsSym A_out σ → Ω.FreshSym (sub.sym σ))
    (hsubInj : sub.Injective)
    (hneq_ext_in_l : ∀ ℓ_ext ℓ_in, AbsMap.containsLoan A_ext ℓ_ext → v_param.containsLoan ℓ_in = Bool.true ∨ AbsMap.containsLoan A_out ℓ_in → sub.loan ℓ_ext ≠ sub.loan ℓ_in)
    (hneq_ext_in_s : ∀ σ_ext σ_in, AbsMap.containsSym A_ext σ_ext → v_param.containsSym σ_in = Bool.true ∨ AbsMap.containsSym A_out σ_in → sub.sym σ_ext ≠ sub.sym σ_in)
    (hsub_sym_even : ∀ σ, (sub.sym σ) % 2 = 0) :
    ∃ (A_reb A_in : RegionVar → List Val) (As_new : List RegionAbs),
      let Ω_end := (Ω.set (.var x) (v_param.applySubst sub)).pushAbsList As_new
      StateRel Ω Ω_end ∧
      (∀ ℓ, ¬ AbsMap.containsLoan A_ext ℓ → v_param.containsLoan ℓ = Bool.false → ¬ AbsMap.containsLoan A_out ℓ → Ω.FreshLoan (sub.loan ℓ) → Ω_end.FreshLoan (sub.loan ℓ)) ∧
      (∀ σ, ¬ AbsMap.containsSym A_ext σ → v_param.containsSym σ = Bool.false → ¬ AbsMap.containsSym A_out σ → Ω.FreshSym (sub.sym σ) → Ω_end.FreshSym (sub.sym σ)) ∧
      (∀ ρ', ReborrowExtSpec (A_reb ρ') ((A_ext ρ').map (Val.applySubst sub)) (A_in ρ') (projInputBorrows ρ' v_m τ)) ∧
      AbsDelta regions A_reb (fun ρ => (A_ext ρ).map (Val.applySubst sub)) (fun ρ => (A_out ρ).map (Val.applySubst sub)) As_new ∧
      (∀ ρ' w σ, w ∈ A_reb ρ' → w.containsSym σ = Bool.true → σ % 2 = 1) := by
  obtain ⟨Ω_end, A_reb, A_in, As_new, hrel, hlook_end, hdisj, hfl, hfs, hspec, habs, hdelta, hodd⟩ :=
    StateRel.frame_single_arg (h := .id (.var x)) hwt hsf_m hext hproj rfl hlook huniq
      hdisjExtParams hfreshLoan_ext hfreshSym_ext hfreshLoan_out hfreshSym_out
      hsubInj hneq_ext_in_l hneq_ext_in_s hsub_sym_even
  have hΩ_eq : Ω_end = (Ω.set (.var x) (v_param.applySubst sub)).pushAbsList As_new := by
    apply State.ext
    · intro id
      by_cases hid : id = .var x
      · subst hid
        simpa [State.lookup] using hlook_end
      · have hd : (Hole.id id).Disjoint (.id (.var x)) :=
          Hole.disjoint_of_ne_root (by simpa [Hole.root] using hid)
        have h_eq := hdisj (.id id) hd (Or.inr rfl)
        simpa [State.lookup, State.set_ne _ _ hid] using h_eq
    · exact habs
  subst hΩ_eq
  exact ⟨A_reb, A_in, As_new, hrel, hfl, hfs, hspec, hdelta, hodd⟩

private theorem State.pushAbsList_nil (Ω : State) : Ω.pushAbsList [] = Ω := by
  cases Ω; simp [State.pushAbsList]

private theorem State.pushAbsList_append (Ω : State) (As₀ As₁ : List RegionAbs) :
    (Ω.pushAbsList As₀).pushAbsList As₁ = Ω.pushAbsList (As₀ ++ As₁) := by
  cases Ω; simp [State.pushAbsList, List.append_assoc]

private theorem State.bindVars_pushAbsList_comm (Ω : State) (vars : List (Var × Val)) (As : List RegionAbs) :
    (Ω.pushAbsList As).bindVars vars = (Ω.bindVars vars).pushAbsList As := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, v⟩
    exact ih (Ω.set (.var x) v)

private theorem State.lookup_pushAbsList_of_lookup {Ω : State} {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) (As : List RegionAbs) :
    (Ω.pushAbsList As).lookup h = some u := by
  induction As generalizing Ω with
  | nil => simpa [State.pushAbsList_nil] using hlook
  | cons A As ih =>
    have h₁ : (Ω.pushAbs A).lookup h = some u := State.lookup_pushAbs_of_lookup hlook A
    simpa [State.pushAbsList, State.pushAbs] using ih h₁

private theorem WellTypedArg.of_set_var_pushAbsList {Ω : State} {regions : List RegionVar}
    {x : Var} {v_m w v : Val} {τ₀ τ : Ty} (As : List RegionAbs)
    (hlook_x : Ω (.var x) = some v_m)
    (hwt_x : WellTypedArg Ω regions v_m τ₀)
    (hwt : WellTypedArg Ω regions v τ) :
    WellTypedArg ((Ω.set (.var x) w).pushAbsList As) regions v τ := by
  refine hwt.mono_lookup (fun ℓ v_shr h_loan _ _ hlook_loan => ?_)
  apply State.lookup_pushAbsList_of_lookup
  have hne : h_loan.root ≠ .id (.var x) := by
    intro hroot
    obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
    rw [hroot, Hole.ofRoot] at h_eq
    have hlook_x' : Ω.lookup (.id (.var x)) = some v_m := hlook_x
    rw [h_eq, State.lookup_append hlook_x' vh] at hlook_loan
    have hno := Val.containsLoanShr_false_of_lookup hlook_loan (hwt_x.containsLoanShr_false ℓ)
    simp [Val.containsLoanShr] at hno
  rw [State.lookup_set_ne_root Ω w hne]
  exact hlook_loan

private theorem StateRel.frame_params_list
    {Ω : State} {regions : List RegionVar}
    {xs : List Var} {vs_m : List Val} {τs : List Ty} {paramVals : List Val}
    {A_ext A_out : RegionVar → List Val}
    {sub : IdSubst}
    (hlen_x : xs.length = vs_m.length)
    (hnodup_x : xs.Nodup)
    (hwt : List.Forall₂ (WellTypedArg Ω regions) vs_m τs)
    (hsf_m : ∀ w ∈ vs_m, w.isSymFree = Bool.true)
    (hext : InitExternList State.empty τs A_ext)
    (hproj : ProjOutputList State.empty τs paramVals A_out)
    (hlook : ∀ p ∈ xs.zip vs_m, Ω (.var p.1) = some p.2)
    (huniq : Ω.AllUniqueAbs)
    (hdisjExtParams : ∀ ℓ, AbsMap.containsLoan A_ext ℓ →
      (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMap.containsLoan A_out ℓ)
    (hfreshLoan_ext : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → Ω.FreshLoan (sub.loan ℓ))
    (hfreshLoan_out : ∀ ℓ, (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.true ∨ AbsMap.containsLoan A_out ℓ → Ω.FreshLoan (sub.loan ℓ))
    (hfreshSym_out : ∀ σ, (paramVals.any (fun v => v.containsSym σ)) = Bool.true ∨ AbsMap.containsSym A_out σ → Ω.FreshSym (sub.sym σ))
    (hsubInj : sub.Injective)
    (hsub_sym_even : ∀ σ, (sub.sym σ) % 2 = 0) :
    ∃ (A_reb A_in : RegionVar → List Val) (As_all : List RegionAbs),
      let Ω_end := (Ω.bindVars (xs.zip (paramVals.map (Val.applySubst sub)))).pushAbsList As_all
      StateRel Ω Ω_end ∧
      (∀ ρ', ReborrowExtSpec (A_reb ρ') ((A_ext ρ').map (Val.applySubst sub)) (A_in ρ') (projInputsBorrows ρ' vs_m τs)) ∧
      AbsDelta regions A_reb (fun ρ => (A_ext ρ).map (Val.applySubst sub)) (fun ρ => (A_out ρ).map (Val.applySubst sub)) As_all ∧
      (∀ ρ' w σ, w ∈ A_reb ρ' → w.containsSym σ = Bool.true → σ % 2 = 1) := by
  induction hproj generalizing Ω xs vs_m A_ext with
  | nil =>
    cases hext
    cases hwt
    cases xs with
    | cons _ _ => simp at hlen_x
    | nil =>
      refine ⟨fun _ => [], fun _ => [], [], ?_, fun _ => .empty, .empty, fun _ _ _ hw _ => nomatch hw⟩
      simp [State.bindVars, State.pushAbsList_nil, StateRel.refl]
  | @cons τ τs' v_param paramVals' A_out_hd A_out_tl hproj_hd hproj_tl hdisj_out ih =>
    cases hext with
    | @cons _ _ A_ext_hd A_ext_tl hext_hd hext_tl hdisj_ext =>
      cases hwt with
      | @cons v_m _ vs_m' _ hwt_hd hwt_tl =>
        cases xs with
        | nil => simp at hlen_x
        | cons x xs' =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen_x
          simp only [List.nodup_cons] at hnodup_x
          have hlook_x : Ω (.var x) = some v_m := hlook (x, v_m) List.mem_cons_self
          have hsf_hd : v_m.isSymFree = Bool.true := hsf_m v_m List.mem_cons_self
          have hdisj_hd : ∀ ℓ, AbsMap.containsLoan A_ext_hd ℓ →
              v_param.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A_out_hd ℓ := by
            intro ℓ hℓ
            obtain ⟨h1, h2⟩ := hdisjExtParams ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inl hℓ))
            simp only [List.any_cons, Bool.or_eq_false_iff] at h1
            exact ⟨h1.1, fun ho => h2 (AbsMap.containsLoan_append_iff.mpr (Or.inl ho))⟩
          have hfl_ext_hd : ∀ ℓ, AbsMap.containsLoan A_ext_hd ℓ → Ω.FreshLoan (sub.loan ℓ) :=
            fun ℓ hℓ => hfreshLoan_ext ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inl hℓ))
          have hfs_ext_hd : ∀ σ, AbsMap.containsSym A_ext_hd σ → Ω.FreshSym (sub.sym σ) :=
            fun σ hσ => False.elim (hext_hd.not_containsSym σ hσ)
          have hfl_out_hd : ∀ ℓ, v_param.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A_out_hd ℓ → Ω.FreshLoan (sub.loan ℓ) := by
            rintro ℓ (hv | ho)
            · exact hfreshLoan_out ℓ (Or.inl (by simp [hv]))
            · exact hfreshLoan_out ℓ (Or.inr (AbsMap.containsLoan_append_iff.mpr (Or.inl ho)))
          have hfs_out_hd : ∀ σ, v_param.containsSym σ = Bool.true ∨ AbsMap.containsSym A_out_hd σ → Ω.FreshSym (sub.sym σ) := by
            rintro σ (hv | ho)
            · exact hfreshSym_out σ (Or.inl (by simp [hv]))
            · exact hfreshSym_out σ (Or.inr (AbsMap.containsSym_append_iff.mpr (Or.inl ho)))
          have hneq_l_hd : ∀ ℓ_ext ℓ_in, AbsMap.containsLoan A_ext_hd ℓ_ext →
              v_param.containsLoan ℓ_in = Bool.true ∨ AbsMap.containsLoan A_out_hd ℓ_in → sub.loan ℓ_ext ≠ sub.loan ℓ_in := by
            intro ℓ_ext ℓ_in hℓ_e hℓ_i hEq
            have := hsubInj.loan hEq; subst this
            obtain ⟨h1, h2⟩ := hdisj_hd ℓ_ext hℓ_e
            rcases hℓ_i with hv | ho
            · rw [h1] at hv; contradiction
            · exact h2 ho
          have hneq_s_hd : ∀ σ_ext σ_in, AbsMap.containsSym A_ext_hd σ_ext →
              v_param.containsSym σ_in = Bool.true ∨ AbsMap.containsSym A_out_hd σ_in → sub.sym σ_ext ≠ sub.sym σ_in :=
            fun σ_ext _ hσ _ => False.elim (hext_hd.not_containsSym σ_ext hσ)
          obtain ⟨A_reb_hd, A_in_hd, As_hd, hrel_hd, hfl_hd, hfs_hd, hspec_hd, hdelta_hd, hodd_hd⟩ :=
            StateRel.frame_single_arg_var hwt_hd hsf_hd hext_hd hproj_hd hlook_x huniq
              hdisj_hd hfl_ext_hd hfs_ext_hd hfl_out_hd hfs_out_hd hsubInj hneq_l_hd hneq_s_hd hsub_sym_even
          let Ω₁ := (Ω.set (.var x) (v_param.applySubst sub)).pushAbsList As_hd
          have huniq₁ : Ω₁.AllUniqueAbs := huniq.of_stateRel hrel_hd
          have hwt_tl₁ : List.Forall₂ (WellTypedArg Ω₁ regions) vs_m' τs' :=
            hwt_tl.imp (fun {_ _} => WellTypedArg.of_set_var_pushAbsList As_hd hlook_x hwt_hd)
          have hlook₁ : ∀ p ∈ xs'.zip vs_m', Ω₁ (.var p.1) = some p.2 := by
            intro p hp
            have hx_ne : Ident.var p.1 ≠ .var x := fun hEq => by
              injection hEq with hEq'; subst hEq'
              exact hnodup_x.1 (List.of_mem_zip hp).1
            have h₁ : (Ω.set (.var x) (v_param.applySubst sub)) (.var p.1) = some p.2 := by
              rw [State.set_ne _ _ hx_ne]
              exact hlook p (List.mem_cons_of_mem _ hp)
            exact State.lookup_pushAbsList_of_lookup (h := .id (.var p.1)) h₁ As_hd
          have hdisj_tl : ∀ ℓ, AbsMap.containsLoan A_ext_tl ℓ →
              (paramVals'.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMap.containsLoan A_out_tl ℓ := by
            intro ℓ hℓ
            obtain ⟨h1, h2⟩ := hdisjExtParams ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inr hℓ))
            simp only [List.any_cons, Bool.or_eq_false_iff] at h1
            exact ⟨h1.2, fun ho => h2 (AbsMap.containsLoan_append_iff.mpr (Or.inr ho))⟩
          have hfl_ext_tl : ∀ ℓ, AbsMap.containsLoan A_ext_tl ℓ → Ω₁.FreshLoan (sub.loan ℓ) := by
            intro ℓ hℓ
            obtain ⟨h1, h2⟩ := hdisjExtParams ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inr hℓ))
            simp only [List.any_cons, Bool.or_eq_false_iff] at h1
            exact hfl_hd ℓ (fun h_hd => hdisj_ext ℓ h_hd hℓ) h1.1
              (fun ho => h2 (AbsMap.containsLoan_append_iff.mpr (Or.inl ho)))
              (hfreshLoan_ext ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inr hℓ)))
          have hfl_out_tl : ∀ ℓ, (paramVals'.any (fun v => v.containsLoan ℓ)) = Bool.true ∨ AbsMap.containsLoan A_out_tl ℓ → Ω₁.FreshLoan (sub.loan ℓ) := by
            intro ℓ hℓ
            have hnot_ext_hd : ¬ AbsMap.containsLoan A_ext_hd ℓ := by
              intro h_ext
              obtain ⟨h1, h2⟩ := hdisjExtParams ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inl h_ext))
              simp only [List.any_cons, Bool.or_eq_false_iff] at h1
              rcases hℓ with hv | ho
              · rw [h1.2] at hv; contradiction
              · exact h2 (AbsMap.containsLoan_append_iff.mpr (Or.inr ho))
            have hnot_v_hd : v_param.containsLoan ℓ = Bool.false := by
              cases hc : v_param.containsLoan ℓ; rfl
              obtain ⟨h1, h2⟩ := hdisj_out.2 ℓ (Or.inl hc)
              rcases hℓ with hv | ho
              · rw [h1] at hv; contradiction
              · exact False.elim (h2 ho)
            have hnot_o_hd : ¬ AbsMap.containsLoan A_out_hd ℓ := by
              intro ho_hd
              obtain ⟨h1, h2⟩ := hdisj_out.2 ℓ (Or.inr ho_hd)
              rcases hℓ with hv | ho
              · rw [h1] at hv; contradiction
              · exact h2 ho
            refine hfl_hd ℓ hnot_ext_hd hnot_v_hd hnot_o_hd (hfreshLoan_out ℓ ?_)
            rcases hℓ with hv | ho
            · exact Or.inl (by simp [hv])
            · exact Or.inr (AbsMap.containsLoan_append_iff.mpr (Or.inr ho))
          have hfs_out_tl : ∀ σ, (paramVals'.any (fun v => v.containsSym σ)) = Bool.true ∨ AbsMap.containsSym A_out_tl σ → Ω₁.FreshSym (sub.sym σ) := by
            intro σ hσ
            have hnot_v_hd : v_param.containsSym σ = Bool.false := by
              cases hc : v_param.containsSym σ; rfl
              obtain ⟨h1, h2⟩ := hdisj_out.1 σ (Or.inl hc)
              rcases hσ with hv | ho
              · rw [h1] at hv; contradiction
              · exact False.elim (h2 ho)
            have hnot_o_hd : ¬ AbsMap.containsSym A_out_hd σ := by
              intro ho_hd
              obtain ⟨h1, h2⟩ := hdisj_out.1 σ (Or.inr ho_hd)
              rcases hσ with hv | ho
              · rw [h1] at hv; contradiction
              · exact h2 ho
            refine hfs_hd σ (hext_hd.not_containsSym σ) hnot_v_hd hnot_o_hd (hfreshSym_out σ ?_)
            rcases hσ with hv | ho
            · exact Or.inl (by simp [hv])
            · exact Or.inr (AbsMap.containsSym_append_iff.mpr (Or.inr ho))
          obtain ⟨A_reb_tl, A_in_tl, As_tl, hrel_tl, hspec_tl, hdelta_tl, hodd_tl⟩ :=
            ih hlen_x hnodup_x.2 hwt_tl₁ (fun w hw => hsf_m w (List.mem_cons_of_mem _ hw))
              hext_tl hlook₁ huniq₁ hdisj_tl hfl_ext_tl hfl_out_tl hfs_out_tl
          refine ⟨fun ρ => A_reb_hd ρ ++ A_reb_tl ρ, fun ρ => A_in_hd ρ ++ A_in_tl ρ, As_hd ++ As_tl, ?_, ?_, ?_, ?_⟩
          · rw [State.bindVars_pushAbsList_comm, State.pushAbsList_append] at hrel_tl
            exact StateRel.trans hrel_hd hrel_tl
          · intro ρ'
            simp only [List.map_append, projInputsBorrows]
            exact ReborrowExtSpec.append (hspec_hd ρ') (hspec_tl ρ')
          · have hext_map : (fun ρ => (A_ext_hd ρ ++ A_ext_tl ρ).map (Val.applySubst sub)) =
                (fun ρ => (A_ext_hd ρ).map (Val.applySubst sub) ++ (A_ext_tl ρ).map (Val.applySubst sub)) := by
              funext ρ; simp
            have hout_map : (fun ρ => (A_out_hd ρ ++ A_out_tl ρ).map (Val.applySubst sub)) =
                (fun ρ => (A_out_hd ρ).map (Val.applySubst sub) ++ (A_out_tl ρ).map (Val.applySubst sub)) := by
              funext ρ; simp
            rw [hext_map, hout_map]
            exact AbsDelta.append hdelta_hd hdelta_tl
          · intro ρ' w σ hw hcon
            rcases List.mem_append.mp hw with hw₀ | hw₁
            · exact hodd_hd ρ' w σ hw₀ hcon
            · exact hodd_tl ρ' w σ hw₁ hcon

private theorem State.bindBotVars_append (Ω : State) (xs ys : List (Var × Ty)) :
    Ω.bindBotVars (xs ++ ys) = (Ω.bindBotVars xs).bindBotVars ys := by
  induction xs generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    exact ih (Ω.set (.var x) (.bot τ))

private theorem State.bindBotVars_var_none_of_not_mem {Ω : State} {vars : List (Var × Ty)} {y : Var}
    (hnotMem : y ∉ vars.map Prod.fst) (hnone : Ω (.var y) = none) :
    (Ω.bindBotVars vars) (.var y) = none := by
  induction vars generalizing Ω with
  | nil => exact hnone
  | cons b tl ih =>
    rcases b with ⟨x, τ⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnotMem
    have hne : Ident.var y ≠ .var x := fun hEq => by injection hEq with hxy; exact hnotMem.1 hxy
    exact ih hnotMem.2 (by rw [State.set_ne _ _ hne]; exact hnone)

private theorem DropVars.of_bindBotVars {Ω_l Ω_r : State} {vars : List (Var × Ty)}
    (hrel : StateRel Ω_l (Ω_r.bindBotVars vars))
    (hfresh : ∀ x ∈ vars.map Prod.fst, Ω_r (.var x) = none)
    (hnodup : (vars.map Prod.fst).Nodup) :
    ∃ Ω'_l, DropVars .llbcPlus Ω_l vars Ω'_l ∧ StateRel Ω'_l Ω_r := by
  induction vars generalizing Ω_l Ω_r with
  | nil =>
    exact ⟨Ω_l, .nil Ω_l, hrel⟩
  | cons hd xs ih =>
    rcases hd with ⟨x, τ⟩
    simp only [List.map_cons, List.nodup_cons] at hfresh hnodup
    have hx_not_mem : x ∉ xs.map Prod.fst := hnodup.1
    have hx_none_r : Ω_r (.var x) = none := hfresh x List.mem_cons_self
    let Ω'_r := Ω_r.bindBotVars xs
    have hx_none_r' : Ω'_r (.var x) = none :=
      State.bindBotVars_var_none_of_not_mem hx_not_mem hx_none_r
    have hcomm : (Ω_r.set (.var x) (.bot τ)).bindBotVars xs = Ω'_r.set (.var x) (.bot τ) :=
      State.bindBotVars_set_var_comm hx_not_mem (.bot τ)
    simp only [State.bindBotVars] at hrel
    rw [hcomm] at hrel
    have hx_r : (Ω'_r.set (.var x) (.bot τ)) (.var x) = some (.bot τ) :=
      State.set_self Ω'_r (.var x) (.bot τ)
    have hdom_r : (Ω'_r.set (.var x) (.bot τ)).inDom x := by simp [State.inDom, hx_r]
    have hres_l : ResolvePlace Ω_l .mut (.var x τ) (.id (.var x)) :=
      .base ((hrel.inDom_iff x).mpr hdom_r)
    obtain ⟨v_p_l, hlook_l, href⟩ :=
      hrel.lookup_refinesAtHole (h := .id (.var x)) (x := x) rfl rfl hx_r
    have hx_l : Ω_l (.var x) = some v_p_l := hlook_l
    have hnoOuter_l : v_p_l.hasOuterLoan = Bool.false := href.2.1 rfl
    have hoverwrite_l : v_p_l.canOverwriteInAssign = Bool.true := by
      simpa [Val.canOverwriteInAssign] using hnoOuter_l
    have hsize_p_l : v_p_l.sizeof = τ.sizeof := href.1
    obtain ⟨bound, hbound⟩ := hrel.exists_bound_renameVarToUnnamed x
    let u_l : Unnamed := max bound (max Ω_l.maxUnnamed (Ω'_r.set (.var x) (.bot τ)).maxUnnamed) + 1
    have hu_l_fresh : (Ω_l.set (.var x) (.bot τ)) (.unnamed u_l) = none := by
      rw [State.set_ne _ _ (fun h => Ident.noConfusion h)]
      exact Ω_l.unnamed_eq_none_of_maxUnnamed_lt (by omega)
    have hu_l_none_r' : Ω'_r (.unnamed u_l) = none := by
      rw [← State.set_ne Ω'_r (.bot τ) (fun h : Ident.unnamed u_l = .var x => Ident.noConfusion h)]
      exact (Ω'_r.set (.var x) (.bot τ)).unnamed_eq_none_of_maxUnnamed_lt (by omega)
    have hrel_u_l := hbound u_l (by omega)
    rw [State.renameVarToUnnamed_eq_erase_set hx_l,
        State.renameVarToUnnamed_eq_erase_set hx_r,
        State.erase_set_of_none hx_none_r'] at hrel_u_l
    have hrel_erase : StateRel (Ω'_r.set (.unnamed u_l) (.bot τ)) Ω'_r := by
      have her := StateRel.erase_unnamed_of_hasNoLoansOrBorrows
        (State.set_self Ω'_r (.unnamed u_l) (.bot τ)) rfl
      rwa [State.erase_set_of_none hu_l_none_r'] at her
    have hrel_step : StateRel
        (((Ω_l.set (.var x) (.bot τ)).set (.unnamed u_l) v_p_l).erase (.var x)) Ω'_r := by
      rw [State.erase_set_comm _ _ (fun h => Ident.noConfusion h), State.erase_set_self]
      exact StateRel.trans hrel_u_l hrel_erase
    obtain ⟨Ω₂_l, hdrop_l, hrel₂⟩ :=
      ih hrel_step (fun y hy => hfresh y (List.mem_cons_of_mem _ hy)) hnodup.2
    exact ⟨Ω₂_l, .cons hres_l hlook_l hoverwrite_l rfl hu_l_fresh hdrop_l hsize_p_l, hrel₂⟩

private theorem ProjOutput.canTakeMutBor {Ω : State} {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v_out A_out) :
    v_out.canTakeMutBor = Bool.true := by
  induction hproj with
  | symbolic _ _ => rfl
  | pair _ _ _ ih₀ ih₁ => simp [Val.canTakeMutBor, ih₀, ih₁]
  | shared _ _ _ => rfl
  | «mut» _ _ _ => rfl

private theorem PopReturn.of_set_retVar_preserves_rel
    {Ω₄_l Ω_abs Ω'_r : State} {retVar : Var} {retTy : Ty} {dest : Place}
    {v_out v_p : Val} {h : Hole} {u : Unnamed}
    (hrel : StateRel Ω₄_l (Ω_abs.set (.var retVar) v_out))
    (hnone : Ω_abs (.var retVar) = none)
    (hvalid : v_out.canTakeMutBor = Bool.true)
    (hsize_ret : v_out.sizeof = retTy.sizeof)
    (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
    (hupd : Ω_abs.update h v_out = some Ω'_r)
    (hfresh : Ω'_r (.unnamed u) = none)
    (hsize_p : v_p.sizeof = dest.ty.sizeof)
    (hsize_v : v_out.sizeof = dest.ty.sizeof) :
    ∃ Ω₅_l, PopReturn .llbcPlus Ω₄_l retVar retTy dest Ω₅_l ∧
      StateRel Ω₅_l (Ω'_r.set (.unnamed u) v_p) := by
  let Ω₀_r := Ω_abs.set (.var retVar) v_out
  let Ω₁_r := Ω₀_r.set (.var retVar) (.bot retTy)
  have hdom_r : Ω₀_r.inDom retVar := by simp [Ω₀_r, State.inDom]
  have hlook_ret : Ω₀_r.lookup (.id (.var retVar)) = some v_out :=
    State.set_self Ω_abs (.var retVar) v_out
  have hmove_r : EvalOp .llbcPlus Ω₀_r (.move (.var retVar retTy)) v_out Ω₁_r :=
    EvalOp.move (ResolvePlace.base hdom_r) hlook_ret hvalid rfl hsize_ret
  have herase_eq : Ω₁_r.erase (.var retVar) = Ω_abs := by
    rw [State.erase_set_self, State.erase_set_of_none hnone]
  have hpop_r : PopReturn .llbcPlus Ω₀_r retVar retTy dest (Ω'_r.set (.unnamed u) v_p) := by
    refine PopReturn.mk (h := h) hmove_r ?_ ?_ hoverwrite ?_ hfresh hsize_p hsize_v
    · rwa [herase_eq]
    · rwa [herase_eq]
    · rwa [herase_eq]
  exact PopReturn.preserves_rel hrel hpop_r

private theorem WellTypedArg.forall₂_sizeof_eq {Ω : State} {regions : List RegionVar}
    {vs : List Val} {tys : List Ty}
    (htyped : List.Forall₂ (WellTypedArg Ω regions) vs tys) :
    List.Forall₂ (fun v τ => v.sizeof = τ.sizeof) vs tys := by
  induction htyped with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.sizeof_eq ih

private theorem FunDecl.shiftVars_var_fresh {Ω_l : State} (fd : FunDecl) (x : Var)
    (hx : x ∈ (fd.shiftVars Ω_l.freshVarShift).retVar ::
      ((fd.shiftVars Ω_l.freshVarShift).params.map Prod.fst ++
       (fd.shiftVars Ω_l.freshVarShift).locals.map Prod.fst)) :
    Ω_l (.var x) = none := by
  simp only [FunDecl.shiftVars_retVar, FunDecl.shiftVars_params, FunDecl.shiftVars_locals,
    List.map_map, List.mem_cons, List.mem_append, List.mem_map, Function.comp_apply] at hx
  rcases hx with rfl | ⟨⟨y, _⟩, _, rfl⟩ | ⟨⟨y, _⟩, _, rfl⟩ <;>
    exact State.freshVarShift_fresh Ω_l _

private theorem callSymbolic_phase1
    (hrval_pres : RvalEdgeCaseHyp)
    {Ω_l Ω₀_r Ω_n : State} {args : List Operand} {fd : FunDecl} {argVals : List Val}
    {As : List RegionAbs} {v_out : Val}
    (hΩ_l : Ω_l.isConcrete)
    (hΩ_wf : Ω_l.WF)
    (hrel₀ : StateRel Ω_l Ω₀_r)
    (hargs : EvalArgs .llbcSharp Ω₀_r args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (hnodupVars : ((fd.shiftVars Ω_l.freshVarShift).retVar ::
      ((fd.shiftVars Ω_l.freshVarShift).params.map Prod.fst ++
       (fd.shiftVars Ω_l.freshVarShift).locals.map Prod.fst)).Nodup) :
    let fd' := fd.shiftVars Ω_l.freshVarShift
    ∃ Ω₁_l Ω₂_l vs_m Ω_n_mid,
      PassArgs .llbcPlus Ω_l fd'.params args Ω₁_l ∧
      InitVars Ω₁_l ((fd'.retVar, fd'.retTy) :: fd'.locals) Ω₂_l ∧
      Ω₂_l.isConcrete ∧
      Ω₂_l.WF ∧
      List.Forall₂ ValCoarsen vs_m argVals ∧
      (∀ w ∈ vs_m, w.isSymFree = Bool.true) ∧
      StateCoarsen Ω_n_mid Ω_n ∧
      StateRel Ω₂_l (((Ω_n_mid.bindVars ((fd'.params.map Prod.fst).zip vs_m)).bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy)) ∧
      (∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst),
        Ω_n_mid (.var x) = none ∧ Ω_n (.var x) = none) := by
  intro fd'
  have hfresh₀ : ∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst),
      Ω₀_r (.var x) = none := fun x hx =>
    (hrel₀.var_eq_none_iff x).mp (FunDecl.shiftVars_var_fresh fd x hx)
  have hfresh_n : ∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst),
      Ω_n (.var x) = none := fun x hx =>
    (hargs.var_none_iff x).mpr (hfresh₀ x hx)
  have hsize_args : List.Forall₂ (fun v τ => v.sizeof = τ.sizeof) argVals (fd'.params.map Prod.snd) := by
    cases hinst with
    | mk _ _ _ htyped _ _ _ _ =>
      rw [FunDecl.shiftVars_params_snd]
      exact WellTypedArg.forall₂_sizeof_eq htyped
  have hnodup_rest : (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst).Nodup :=
    (List.nodup_cons.mp hnodupVars).2
  have hnodup_params : (fd'.params.map Prod.fst).Nodup :=
    (List.nodup_append.mp hnodup_rest).1
  obtain ⟨Ω₁_l, vs_m, Ω_n_mid, hpass_l, hvcs, hrel₁, hc_n⟩ :=
    concrete_args_preserves hrval_pres hΩ_l hΩ_wf hrel₀ hargs hsize_args
      (fun x hx => hfresh₀ x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))) hnodup_params
  have hfresh_mid : ∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst),
      Ω_n_mid (.var x) = none := fun x hx =>
    (hc_n.none_iff (.var x)).mpr (hfresh_n x hx)
  have hnot_ret : fd'.retVar ∉ fd'.params.map Prod.fst ∧ fd'.retVar ∉ fd'.locals.map Prod.fst := by
    have h := (List.nodup_cons.mp hnodupVars).1
    exact ⟨fun hm => h (List.mem_append_left _ hm), fun hm => h (List.mem_append_right _ hm)⟩
  have hdisj_pl : ∀ x ∈ fd'.locals.map Prod.fst, x ∉ fd'.params.map Prod.fst :=
    fun x hx hm => (List.nodup_append.mp hnodup_rest).2.2 x hm x hx rfl
  let Ω_bind_p := Ω_n_mid.bindVars ((fd'.params.map Prod.fst).zip vs_m)
  have hfresh_init : ∀ x ∈ (((fd'.retVar, fd'.retTy) :: fd'.locals).map Prod.fst), Ω_bind_p (.var x) = none := by
    intro x hx
    simp only [List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hx_loc
    · refine State.bindVars_var_none_of_not_mem (fun hm => ?_) (hfresh_mid fd'.retVar List.mem_cons_self)
      obtain ⟨⟨_, _⟩, hzip, rfl⟩ := List.mem_map.mp hm
      exact hnot_ret.1 (List.of_mem_zip hzip).1
    · refine State.bindVars_var_none_of_not_mem (fun hm => ?_)
        (hfresh_mid x (List.mem_cons_of_mem _ (List.mem_append_right _ hx_loc)))
      obtain ⟨⟨_, _⟩, hzip, rfl⟩ := List.mem_map.mp hm
      exact hdisj_pl _ hx_loc (List.of_mem_zip hzip).1
  have hnodup_init : (((fd'.retVar, fd'.retTy) :: fd'.locals).map Prod.fst).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    exact ⟨ hnot_ret.2, (List.nodup_append.mp hnodup_rest).2.1 ⟩
  have hinit_r := InitVars.of_bindBotVars hfresh_init hnodup_init
  obtain ⟨Ω₂_l, hinit_l, hrel₂⟩ := InitVars.preserves_rel hrel₁ hinit_r
  have hcomm_ret : (Ω_bind_p.set (.var fd'.retVar) (.bot fd'.retTy)).bindBotVars fd'.locals =
      (Ω_bind_p.bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy) :=
    State.bindBotVars_set_var_comm hnot_ret.2 (.bot fd'.retTy)
  simp only [State.bindBotVars] at hrel₂
  rw [hcomm_ret] at hrel₂
  have hΩ₁_l : Ω₁_l.isConcrete := (hpass_l.to_llbc_of_isConcrete hΩ_l).1
  have hΩ₁_wf : Ω₁_l.WF := hpass_l.preserves_wf hΩ_wf
  exact ⟨Ω₁_l, Ω₂_l, vs_m, Ω_n_mid, hpass_l, hinit_l, hinit_l.isConcrete hΩ₁_l,
    hinit_l.preserves_wf hΩ₁_wf, hvcs, fun w hw => List.forall₂_valCoarsen_isSymFree hvcs w hw,
    hc_n, hrel₂, fun x hx => ⟨hfresh_mid x hx, hfresh_n x hx⟩⟩

private theorem StateRel.pushEmptyAbs {Ω : State} (absId : AbsId) (regions : List RegionVar)
    (hfresh : Ω.FreshAbsId absId) :
    StateRel Ω (Ω.pushAbs { absId := absId, regions := regions, vals := [] }) := by
  obtain ⟨u, hu⟩ := exists_freshUnnamed Ω
  have hstep₁ : StateRel Ω (Ω.set (.unnamed u) (.lit .unit)) :=
    StateRel.anonValue hu rfl
  let A₁ : RegionAbs := { absId := absId, regions := regions, vals := [.lit .unit] }
  have hstep₂ : StateRel (Ω.set (.unnamed u) (.lit .unit))
      (((Ω.set (.unnamed u) (.lit .unit)).erase (.unnamed u)).pushAbs A₁) :=
    StateRel.toAbs (State.set_self Ω (.unnamed u) (.lit .unit))
      (ToAbs.plain absId regions rfl) (by simp)
      (by intro A hA; simp at hA; subst hA; exact hfresh)
  rw [State.erase_set_of_none hu] at hstep₂
  have hfind₁ : (Ω.pushAbs A₁).findAbs? absId = some A₁ :=
    State.findAbs?_pushAbs_self hfresh
  have huniq₁ : (Ω.pushAbs A₁).UniqueAbsAt absId :=
    State.UniqueAbsAt.pushAbs_of_freshAbsId (A := A₁) hfresh
  have hstep₃ : StateRel (Ω.pushAbs A₁) ((Ω.pushAbs A₁).updateAbsVals absId []) :=
    StateRel.absClearValue (A := A₁) (v := .lit .unit) (pre := []) (suf := [])
      hfind₁ rfl rfl huniq₁
  rw [State.updateAbsVals_pushAbs_self A₁ [] hfresh] at hstep₃
  exact StateRel.trans (StateRel.trans hstep₁ hstep₂) hstep₃

private theorem StateRel.mergeAbs_union {Ω : State} {A₀ A₁ : RegionAbs} (absId : AbsId)
    (hA₀ : Ω.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (huniq₀ : Ω.UniqueAbsAt A₀.absId)
    (huniq₁ : Ω.UniqueAbsAt A₁.absId)
    (hfresh : ((Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId absId) :
    StateRel Ω (((Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs
      { absId := absId, regions := A₀.regions ++ A₁.regions, vals := A₀.vals ++ A₁.vals }) := by
  refine StateRel.mergeAbs hA₀ hA₁ hne (MergeAbs.union A₀ A₁ absId) huniq₀ huniq₁ hfresh ?_ ?_
  · intro ℓ h₁ h₂
    simp only [RegionAbs.containsBorrowShrRes, List.any_append] at h₁ h₂
    rw [h₁, Bool.or_true] at h₂
    contradiction
  · intro ℓ h₁ h₂
    simp only [RegionAbs.containsLoanMut, List.any_append] at h₁ h₂
    rw [h₁, Bool.true_or] at h₂
    contradiction

private theorem State.FreshAbsId.removeAbs_self (Ω : State) (absId : AbsId) :
    (Ω.removeAbs absId).FreshAbsId absId := by
  rintro ⟨B, hB, hEq⟩
  simp only [State.removeAbs, List.mem_filter, bne_iff_ne] at hB
  exact hB.2 hEq

private theorem State.FreshAbsId.removeAbs_of_fresh {Ω : State} {id₁ id₂ : AbsId}
    (hfresh : Ω.FreshAbsId id₁) :
    (Ω.removeAbs id₂).FreshAbsId id₁ := by
  rintro ⟨B, hB, hEq⟩
  simp only [State.removeAbs, List.mem_filter] at hB
  exact hfresh ⟨B, hB.1, hEq⟩

private theorem State.UniqueAbsAt.pushAbs_ne {Ω : State} {id : AbsId} {A : RegionAbs}
    (huniq : Ω.UniqueAbsAt id) (hne : A.absId ≠ id) :
    (Ω.pushAbs A).UniqueAbsAt id := by
  simp only [State.UniqueAbsAt, State.pushAbs, List.countP_append, List.countP_cons,
    List.countP_nil, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  exact huniq

private theorem StateRel.merge_pushed_to_back {Ω : State} {A₀ A₁ : RegionAbs}
    (hA₀ : Ω.findAbs? A₀.absId = some A₀)
    (huniq₀ : Ω.UniqueAbsAt A₀.absId)
    (hfresh₁ : Ω.FreshAbsId A₁.absId)
    (hreg₁ : A₁.regions = []) :
    StateRel (Ω.pushAbs A₁)
      ((Ω.removeAbs A₀.absId).pushAbs { A₀ with vals := A₀.vals ++ A₁.vals }) := by
  have hne : A₀.absId ≠ A₁.absId := fun hEq =>
    hfresh₁ ⟨A₀, List.mem_of_find?_eq_some hA₀, hEq⟩
  have hfind₀ : (Ω.pushAbs A₁).findAbs? A₀.absId = some A₀ :=
    State.findAbs?_pushAbs_of_some hA₀ A₁
  have hfind₁ : (Ω.pushAbs A₁).findAbs? A₁.absId = some A₁ :=
    State.findAbs?_pushAbs_self hfresh₁
  have huniq₀' : (Ω.pushAbs A₁).UniqueAbsAt A₀.absId :=
    huniq₀.pushAbs_ne hne.symm
  have huniq₁' : (Ω.pushAbs A₁).UniqueAbsAt A₁.absId :=
    State.UniqueAbsAt.pushAbs_of_freshAbsId hfresh₁
  have hrem_eq : ((Ω.pushAbs A₁).removeAbs A₀.absId).removeAbs A₁.absId = Ω.removeAbs A₀.absId := by
    rw [State.removeAbs_comm, State.removeAbs_pushAbs_self hfresh₁]
  have hfresh₀ : (((Ω.pushAbs A₁).removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A₀.absId := by
    rw [hrem_eq]
    exact State.FreshAbsId.removeAbs_self Ω A₀.absId
  have hstep := StateRel.mergeAbs_union A₀.absId hfind₀ hfind₁ hne huniq₀' huniq₁' hfresh₀
  have hA_eq : ({ absId := A₀.absId, regions := A₀.regions ++ A₁.regions, vals := A₀.vals ++ A₁.vals } : RegionAbs) =
      { A₀ with vals := A₀.vals ++ A₁.vals } := by
    cases A₀; simp [hreg₁]
  rwa [hrem_eq, hA_eq] at hstep

private theorem StateRel.moveAbsToBack {Ω : State} {A : RegionAbs}
    (hA : Ω.findAbs? A.absId = some A)
    (huniq : Ω.UniqueAbsAt A.absId) :
    StateRel Ω ((Ω.removeAbs A.absId).pushAbs A) := by
  obtain ⟨b, hb⟩ := exists_freshAbsId Ω
  let B : RegionAbs := { absId := b, regions := [], vals := [] }
  have hstep₁ : StateRel Ω (Ω.pushAbs B) := StateRel.pushEmptyAbs b [] hb
  have hstep₂ := StateRel.merge_pushed_to_back (A₁ := B) hA huniq hb rfl
  have hA_eq : { A with vals := A.vals ++ B.vals } = A := by
    cases A; simp [B]
  rw [hA_eq] at hstep₂
  exact StateRel.trans hstep₁ hstep₂

private theorem State.findAbs?_of_nodup_split {Ω : State} {pre suf : List RegionAbs} {A : RegionAbs}
    (huniq : Ω.AllUniqueAbs)
    (habs : Ω.abs = pre ++ A :: suf) :
    Ω.findAbs? A.absId = some A ∧
    (Ω.removeAbs A.absId).abs = pre ++ suf := by
  have hnodup : ((pre ++ A :: suf).map RegionAbs.absId).Nodup := habs ▸ huniq
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnodup
  rcases hnodup with ⟨_, ⟨hnot_suf, _⟩, hdisj⟩
  have hnot_pre : ∀ B ∈ pre, (B.absId == A.absId) = Bool.false := fun B hB =>
    beq_false_of_ne (fun hEq => hdisj B.absId (List.mem_map_of_mem hB) A.absId List.mem_cons_self hEq)
  have hnot_suf' : ∀ B ∈ suf, (B.absId == A.absId) = Bool.false := fun B hB =>
    beq_false_of_ne (fun hEq => hnot_suf (hEq ▸ List.mem_map_of_mem hB))
  constructor
  · simp only [State.findAbs?, habs, List.find?_append, List.find?_cons, beq_self_eq_true]
    have hnone : pre.find? (fun B => B.absId == A.absId) = none :=
      List.find?_eq_none.mpr (fun B hB hEq => by rw [hnot_pre B hB] at hEq; contradiction)
    simp [hnone]
  · simp only [State.removeAbs, habs, List.filter_append, List.filter_cons, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    have hf_pre : pre.filter (fun B => B.absId != A.absId) = pre :=
      List.filter_eq_self.mpr (fun B hB => by simp [bne, hnot_pre B hB])
    have hf_suf : suf.filter (fun B => B.absId != A.absId) = suf :=
      List.filter_eq_self.mpr (fun B hB => by simp [bne, hnot_suf' B hB])
    rw [hf_pre, hf_suf]

private theorem State.updateAbsVals_of_nodup_split {Ω : State} {pre suf : List RegionAbs}
    {A : RegionAbs} (vals' : List Val)
    (huniq : Ω.AllUniqueAbs)
    (habs : Ω.abs = pre ++ A :: suf) :
    (Ω.updateAbsVals A.absId vals').abs = pre ++ { A with vals := vals' } :: suf := by
  have hnodup : ((pre ++ A :: suf).map RegionAbs.absId).Nodup := habs ▸ huniq
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnodup
  rcases hnodup with ⟨_, ⟨hnot_suf, _⟩, hdisj⟩
  have hnot_pre : ∀ B ∈ pre, (B.absId == A.absId) = Bool.false := fun B hB =>
    beq_false_of_ne (fun hEq => hdisj B.absId (List.mem_map_of_mem hB) A.absId List.mem_cons_self hEq)
  have hnot_suf' : ∀ B ∈ suf, (B.absId == A.absId) = Bool.false := fun B hB =>
    beq_false_of_ne (fun hEq => hnot_suf (hEq ▸ List.mem_map_of_mem hB))
  simp only [State.updateAbsVals, habs, List.map_append, List.map_cons, beq_self_eq_true, ↓reduceIte]
  have hm_pre : pre.map (fun (B : RegionAbs) => if B.absId == A.absId then { B with vals := vals' } else B) = pre :=
    (List.map_congr_left (g := id) (fun B hB => by simp [hnot_pre B hB])).trans (List.map_id pre)
  have hm_suf : suf.map (fun (B : RegionAbs) => if B.absId == A.absId then { B with vals := vals' } else B) = suf :=
    (List.map_congr_left (g := id) (fun B hB => by simp [hnot_suf' B hB])).trans (List.map_id suf)
  rw [hm_pre, hm_suf]

private theorem StateRel.moveAbs_at {Ω : State} {pre suf : List RegionAbs} {A : RegionAbs}
    (huniq : Ω.AllUniqueAbs)
    (habs : Ω.abs = pre ++ A :: suf) :
    StateRel Ω { Ω with abs := pre ++ suf ++ [A] } := by
  obtain ⟨hfind, hrem⟩ := State.findAbs?_of_nodup_split huniq habs
  have hstep := StateRel.moveAbsToBack hfind (huniq.uniqueAbsAt A.absId)
  have heq : (Ω.removeAbs A.absId).pushAbs A = { Ω with abs := pre ++ suf ++ [A] } :=
    State.ext (fun _ => rfl) (by simp [State.pushAbs, hrem])
  rwa [heq] at hstep

private theorem StateRel.abs_perm_aux {todo : List RegionAbs} {Ω : State} {post pre : List RegionAbs}
    (huniq : Ω.AllUniqueAbs)
    (habs : Ω.abs = post ++ pre)
    (hperm : post.Perm todo) :
    StateRel Ω { Ω with abs := pre ++ todo } := by
  induction todo generalizing Ω post pre with
  | nil =>
    rw [List.perm_nil] at hperm
    subst hperm
    simp only [List.nil_append, List.append_nil] at habs ⊢
    have heq : { Ω with abs := pre } = Ω := State.ext (fun _ => rfl) habs.symm
    rw [heq]
    exact StateRel.refl Ω
  | cons A todo' ih =>
    have hmem : A ∈ post := hperm.mem_iff.mpr List.mem_cons_self
    obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hmem
    have habs' : Ω.abs = p₁ ++ A :: (p₂ ++ pre) := by
      simpa [List.append_assoc] using habs
    have hstep₁ : StateRel Ω { Ω with abs := p₁ ++ (p₂ ++ pre) ++ [A] } :=
      StateRel.moveAbs_at huniq habs'
    let Ω' : State := { Ω with abs := (p₁ ++ p₂) ++ (pre ++ [A]) }
    have hΩ'_eq : { Ω with abs := p₁ ++ (p₂ ++ pre) ++ [A] } = Ω' := by
      simp [Ω', List.append_assoc]
    rw [hΩ'_eq] at hstep₁
    have huniq' : Ω'.AllUniqueAbs := huniq.of_stateRel hstep₁
    have hperm' : (p₁ ++ p₂).Perm todo' :=
      ((List.perm_middle.symm).trans hperm).cons_inv
    have hstep₂ := ih huniq' rfl hperm'
    have hfinal : { Ω' with abs := (pre ++ [A]) ++ todo' } = { Ω with abs := pre ++ (A :: todo') } := by
      simp [Ω', List.append_assoc]
    rw [hfinal] at hstep₂
    exact StateRel.trans hstep₁ hstep₂

private theorem StateRel.abs_perm {Ω : State} {abs' : List RegionAbs}
    (huniq : Ω.AllUniqueAbs)
    (hperm : Ω.abs.Perm abs') :
    StateRel Ω { Ω with abs := abs' } := by
  simpa using StateRel.abs_perm_aux (pre := []) (post := Ω.abs) huniq (by simp) hperm

private theorem StateRel.pushAbs_to_updateAbsVals {Ω : State} {A₀ A₁ : RegionAbs}
    (hA₀ : Ω.findAbs? A₀.absId = some A₀)
    (huniq : Ω.AllUniqueAbs)
    (hfresh₁ : Ω.FreshAbsId A₁.absId)
    (hreg₁ : A₁.regions = []) :
    StateRel (Ω.pushAbs A₁) (Ω.updateAbsVals A₀.absId (A₀.vals ++ A₁.vals)) := by
  have hstep₁ := StateRel.merge_pushed_to_back hA₀ (huniq.uniqueAbsAt A₀.absId) hfresh₁ hreg₁
  obtain ⟨pre, suf, habs⟩ := List.append_of_mem (List.mem_of_find?_eq_some hA₀)
  obtain ⟨_, hrem⟩ := State.findAbs?_of_nodup_split huniq habs
  have hupd_abs := State.updateAbsVals_of_nodup_split (A₀.vals ++ A₁.vals) huniq habs
  let A₀' : RegionAbs := { A₀ with vals := A₀.vals ++ A₁.vals }
  let Ω_back := (Ω.removeAbs A₀.absId).pushAbs A₀'
  have huniq_back : Ω_back.AllUniqueAbs := (huniq.pushAbs hfresh₁).of_stateRel hstep₁
  have hperm : Ω_back.abs.Perm (Ω.updateAbsVals A₀.absId (A₀.vals ++ A₁.vals)).abs := by
    simp only [Ω_back, State.pushAbs, hrem, hupd_abs, List.append_assoc]
    exact List.Perm.append_left pre (List.perm_append_singleton A₀' suf)
  have hstep₂ := StateRel.abs_perm huniq_back hperm
  have heq : { Ω_back with abs := (Ω.updateAbsVals A₀.absId (A₀.vals ++ A₁.vals)).abs } =
      Ω.updateAbsVals A₀.absId (A₀.vals ++ A₁.vals) := by
    ext id <;> rfl
  rw [heq] at hstep₂
  exact StateRel.trans hstep₁ hstep₂

private theorem State.AllUniqueAbs.of_pushAbs {Ω : State} {A : RegionAbs}
    (huniq : (Ω.pushAbs A).AllUniqueAbs) :
    Ω.AllUniqueAbs ∧ Ω.FreshAbsId A.absId := by
  simp only [State.AllUniqueAbs, State.pushAbs, List.map_append, List.map_cons, List.map_nil,
    List.nodup_append, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
    and_self, true_and] at huniq
  refine ⟨huniq.1, ?_⟩
  rintro ⟨B, hB, hEq⟩
  exact huniq.2 B.absId (List.mem_map_of_mem hB) A.absId List.mem_cons_self hEq

private theorem State.findAbs?_pushAbsList_of_some {Ω : State} {id : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? id = some A) (As : List RegionAbs) :
    (Ω.pushAbsList As).findAbs? id = some A := by
  simp only [State.findAbs?] at hA
  simp only [State.findAbs?, State.pushAbsList, List.find?_append, hA, Option.or]

private theorem State.updateAbsVals_pushAbsList_of_some {Ω : State} {A₀ : RegionAbs}
    {As : List RegionAbs} (vals' : List Val)
    (hA₀ : Ω.findAbs? A₀.absId = some A₀)
    (huniq : (Ω.pushAbsList As).AllUniqueAbs) :
    (Ω.pushAbsList As).updateAbsVals A₀.absId vals' =
      (Ω.updateAbsVals A₀.absId vals').pushAbsList As := by
  obtain ⟨p₁, p₂, habs⟩ := List.append_of_mem (List.mem_of_find?_eq_some hA₀)
  have huniq₀ : Ω.AllUniqueAbs := by
    simp only [State.AllUniqueAbs, State.pushAbsList, List.map_append, List.nodup_append] at huniq
    exact huniq.1
  have habs_push : (Ω.pushAbsList As).abs = p₁ ++ A₀ :: (p₂ ++ As) := by
    simp [State.pushAbsList, habs, List.append_assoc]
  have h₁ := State.updateAbsVals_of_nodup_split vals' huniq habs_push
  have h₂ := State.updateAbsVals_of_nodup_split vals' huniq₀ habs
  refine State.ext (fun _ => rfl) ?_
  rw [h₁]
  simp [State.pushAbsList, h₂, List.append_assoc]

private theorem StateRel.absorb_head_abs {Ω : State} {A₀ A₁ : RegionAbs}
    {As_todo : List RegionAbs} {vals' : List Val}
    (huniq : (Ω.pushAbsList (A₁ :: As_todo)).AllUniqueAbs)
    (hA₀ : Ω.findAbs? A₀.absId = some A₀)
    (hreg₁ : A₁.regions = [])
    (hperm : (A₀.vals ++ A₁.vals).Perm vals') :
    StateRel (Ω.pushAbsList (A₁ :: As_todo))
      ((Ω.updateAbsVals A₀.absId vals').pushAbsList As_todo) := by
  have habs : (Ω.pushAbsList (A₁ :: As_todo)).abs = Ω.abs ++ A₁ :: As_todo := rfl
  have hstep₁ : StateRel (Ω.pushAbsList (A₁ :: As_todo)) ((Ω.pushAbsList As_todo).pushAbs A₁) :=
    StateRel.moveAbs_at huniq habs
  obtain ⟨huniq_todo, hfresh₁⟩ := (huniq.of_stateRel hstep₁).of_pushAbs
  have hA₀_todo : (Ω.pushAbsList As_todo).findAbs? A₀.absId = some A₀ :=
    State.findAbs?_pushAbsList_of_some hA₀ As_todo
  have hstep₂ := StateRel.pushAbs_to_updateAbsVals hA₀_todo huniq_todo hfresh₁ hreg₁
  let Ω_upd := (Ω.pushAbsList As_todo).updateAbsVals A₀.absId (A₀.vals ++ A₁.vals)
  have hfind_upd : Ω_upd.findAbs? A₀.absId = some { A₀ with vals := A₀.vals ++ A₁.vals } :=
    State.findAbs?_updateAbsVals_self hA₀_todo (A₀.vals ++ A₁.vals)
  have huniq_upd : Ω_upd.UniqueAbsAt A₀.absId :=
    ((huniq.of_stateRel hstep₁).of_stateRel hstep₂).uniqueAbsAt A₀.absId
  have hstep₃ := StateRel.absPerm (A := { A₀ with vals := A₀.vals ++ A₁.vals })
    hfind_upd hperm huniq_upd
  simp only [Ω_upd, State.updateAbsVals_updateAbsVals] at hstep₃
  rw [State.updateAbsVals_pushAbsList_of_some vals' hA₀ huniq_todo] at hstep₃
  exact StateRel.trans (StateRel.trans hstep₁ hstep₂) hstep₃

private def mkRegionAbsList (ps : List (AbsId × RegionVar)) (regs : RegionVar → List RegionVar)
    (f : RegionVar → List Val) : List RegionAbs :=
  ps.map (fun (id, ρ) => { absId := id, regions := regs ρ, vals := f ρ })

private theorem mkRegionAbsList_mem_and_map {ps : List (AbsId × RegionVar)}
    {regs : RegionVar → List RegionVar} {f : RegionVar → List Val} {ρ : RegionVar} (vals' : List Val)
    (hnodup_id : (ps.map Prod.fst).Nodup)
    (hnodup_reg : (ps.map Prod.snd).Nodup)
    (hρ : ρ ∈ ps.map Prod.snd) :
    ∃ id_ρ : AbsId,
      ({ absId := id_ρ, regions := regs ρ, vals := f ρ } : RegionAbs) ∈ mkRegionAbsList ps regs f ∧
      (mkRegionAbsList ps regs f).map (fun B => if B.absId == id_ρ then { B with vals := vals' } else B) =
        mkRegionAbsList ps regs (fun ρ' => if ρ' == ρ then vals' else f ρ') := by
  induction ps with
  | nil => cases hρ
  | cons hd tl ih =>
    rcases hd with ⟨id₀, ρ₀⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnodup_id hnodup_reg hρ
    rcases hρ with rfl | hρ_tl
    · refine ⟨id₀, List.mem_cons_self, ?_⟩
      simp only [mkRegionAbsList, List.map_cons, beq_self_eq_true, ↓reduceIte, List.cons.injEq, true_and]
      rw [List.map_map]
      refine List.map_congr_left (fun ⟨id', ρ'⟩ hmem => ?_)
      have hne_id : (id' == id₀) = Bool.false :=
        beq_false_of_ne (fun hEq => hnodup_id.1 (hEq ▸ List.mem_map_of_mem (f := Prod.fst) hmem))
      have hne_reg : (ρ' == ρ) = Bool.false :=
        beq_false_of_ne (fun hEq => hnodup_reg.1 (hEq ▸ List.mem_map_of_mem (f := Prod.snd) hmem))
      simp [Function.comp, hne_id, hne_reg]
    · obtain ⟨id_ρ, hmem, hmap⟩ := ih hnodup_id.2 hnodup_reg.2 hρ_tl
      have hid_mem : id_ρ ∈ tl.map Prod.fst := by
        simp only [mkRegionAbsList, List.mem_map] at hmem
        obtain ⟨⟨id', ρ'⟩, hm, hEq⟩ := hmem
        injection hEq with h1 _ _
        exact h1 ▸ List.mem_map_of_mem (f := Prod.fst) hm
      have hne_id : (id₀ == id_ρ) = Bool.false :=
        beq_false_of_ne (fun hEq => hnodup_id.1 (hEq ▸ hid_mem))
      have hne_reg : (ρ₀ == ρ) = Bool.false :=
        beq_false_of_ne (fun hEq => hnodup_reg.1 (hEq ▸ hρ_tl))
      refine ⟨id_ρ, List.mem_cons_of_mem _ hmem, ?_⟩
      simp only [mkRegionAbsList, List.map_cons, hne_id, hne_reg, Bool.false_eq_true, ↓reduceIte,
        List.cons.injEq, true_and]
      exact hmap

private theorem State.find_and_update_mkRegionAbsList {Ω : State}
    {pre suf : List RegionAbs} {ps : List (AbsId × RegionVar)}
    {regs : RegionVar → List RegionVar} {f : RegionVar → List Val} {ρ : RegionVar} (vals' : List Val)
    (huniq : Ω.AllUniqueAbs)
    (habs : Ω.abs = pre ++ mkRegionAbsList ps regs f ++ suf)
    (hnodup_reg : (ps.map Prod.snd).Nodup)
    (hρ : ρ ∈ ps.map Prod.snd) :
    ∃ id_ρ : AbsId,
      let A₀ : RegionAbs := { absId := id_ρ, regions := regs ρ, vals := f ρ }
      Ω.findAbs? A₀.absId = some A₀ ∧
      (Ω.updateAbsVals A₀.absId vals').abs =
        pre ++ mkRegionAbsList ps regs (fun ρ' => if ρ' == ρ then vals' else f ρ') ++ suf := by
  have huniq_abs : ((pre ++ mkRegionAbsList ps regs f ++ suf).map RegionAbs.absId).Nodup := by
    simpa [State.AllUniqueAbs, habs] using huniq
  rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at huniq_abs
  have huniq_mid : ((mkRegionAbsList ps regs f).map RegionAbs.absId).Nodup := huniq_abs.1.2.1
  have hnodup_id : (ps.map Prod.fst).Nodup := by
    simpa [mkRegionAbsList, List.map_map, Function.comp_def] using huniq_mid
  obtain ⟨id_ρ, hmem, hmap⟩ := mkRegionAbsList_mem_and_map (regs := regs) (f := f) vals' hnodup_id hnodup_reg hρ
  let A₀ : RegionAbs := { absId := id_ρ, regions := regs ρ, vals := f ρ }
  obtain ⟨m₁, m₂, hm⟩ := List.append_of_mem hmem
  have habs_split : Ω.abs = (pre ++ m₁) ++ A₀ :: (m₂ ++ suf) := by
    simp [habs, hm, A₀, List.append_assoc]
  obtain ⟨hfind, _⟩ := State.findAbs?_of_nodup_split huniq habs_split
  have hupd_split := State.updateAbsVals_of_nodup_split vals' huniq habs_split
  have hm_split : ({ Ω with abs := mkRegionAbsList ps regs f }.updateAbsVals A₀.absId vals').abs =
      m₁ ++ { A₀ with vals := vals' } :: m₂ :=
    State.updateAbsVals_of_nodup_split vals' huniq_mid hm
  have hm_eq : m₁ ++ { A₀ with vals := vals' } :: m₂ =
      mkRegionAbsList ps regs (fun ρ' => if ρ' == ρ then vals' else f ρ') := by
    rw [← hm_split]
    exact hmap
  refine ⟨id_ρ, hfind, ?_⟩
  rw [hupd_split]
  have hassoc : (pre ++ m₁) ++ { A₀ with vals := vals' } :: (m₂ ++ suf) =
      pre ++ (m₁ ++ { A₀ with vals := vals' } :: m₂) ++ suf := by
    simp [List.append_assoc]
  rw [hassoc, hm_eq]

private theorem StateRel.absorb_head_into_mkRegionAbsList {Ω : State}
    {pre suf : List RegionAbs} {ps : List (AbsId × RegionVar)}
    {regs : RegionVar → List RegionVar} {f : RegionVar → List Val} {ρ : RegionVar}
    {A₁ : RegionAbs} {As_todo : List RegionAbs} {vals' : List Val}
    (huniq : (Ω.pushAbsList (A₁ :: As_todo)).AllUniqueAbs)
    (habs : Ω.abs = pre ++ mkRegionAbsList ps regs f ++ suf)
    (hnodup_reg : (ps.map Prod.snd).Nodup)
    (hρ : ρ ∈ ps.map Prod.snd)
    (hreg₁ : A₁.regions = [])
    (hperm : (f ρ ++ A₁.vals).Perm vals') :
    StateRel (Ω.pushAbsList (A₁ :: As_todo))
      ({ Ω with abs := pre ++ mkRegionAbsList ps regs (fun ρ' => if ρ' == ρ then vals' else f ρ') ++ suf }.pushAbsList As_todo) := by
  have huniq₀ : Ω.AllUniqueAbs := by
    simp only [State.AllUniqueAbs, State.pushAbsList, List.map_append, List.nodup_append] at huniq
    exact huniq.1
  obtain ⟨id_ρ, hfind, hupd_abs⟩ :=
    State.find_and_update_mkRegionAbsList vals' huniq₀ habs hnodup_reg hρ
  have hstep := StateRel.absorb_head_abs huniq hfind hreg₁ hperm
  have hΩ_eq : Ω.updateAbsVals id_ρ vals' =
      { Ω with abs := pre ++ mkRegionAbsList ps regs (fun ρ' => if ρ' == ρ then vals' else f ρ') ++ suf } :=
    State.ext (fun _ => rfl) hupd_abs
  rwa [hΩ_eq] at hstep

private theorem List.perm_interleave (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  have hmid : (b ++ (c ++ d)).Perm (c ++ (b ++ d)) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right d List.perm_append_comm
  simpa only [List.append_assoc] using List.Perm.append_left a hmid

private theorem AbsDelta.absorb_aux {regions : List RegionVar}
    {r e o : RegionVar → List Val} {As_all : List RegionAbs}
    (d : AbsDelta regions r e o As_all)
    {Ω_base : State} {rebPs inPs : List (AbsId × RegionVar)}
    (hreb_reg : rebPs.map Prod.snd = regions)
    (hin_reg : inPs.map Prod.snd = regions)
    (hnodup_reg : regions.Nodup)
    (r_pre e_pre o_pre : RegionVar → List Val)
    (As_todo : List RegionAbs)
    (huniq : (((Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) r_pre)).pushAbsList
      (mkRegionAbsList inPs (fun ρ => [ρ]) (fun ρ => e_pre ρ ++ o_pre ρ))).pushAbsList
      (As_all ++ As_todo)).AllUniqueAbs) :
    StateRel
      (((Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) r_pre)).pushAbsList
        (mkRegionAbsList inPs (fun ρ => [ρ]) (fun ρ => e_pre ρ ++ o_pre ρ))).pushAbsList
        (As_all ++ As_todo))
      (((Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) (fun ρ => r_pre ρ ++ r ρ))).pushAbsList
        (mkRegionAbsList inPs (fun ρ => [ρ]) (fun ρ => (e_pre ρ ++ e ρ) ++ (o_pre ρ ++ o ρ)))).pushAbsList
        As_todo) := by
  induction d generalizing r_pre e_pre o_pre As_todo with
  | empty =>
    simp only [List.append_nil, List.nil_append]
    exact StateRel.refl _
  | @single ρ hρ A_r A_io v_ext v_out hr hio hvals_io =>
    let Ω₀ := (Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) r_pre)).pushAbsList
      (mkRegionAbsList inPs (fun ρ' => [ρ']) (fun ρ' => e_pre ρ' ++ o_pre ρ'))
    let r_next : RegionVar → List Val := fun ρ' => r_pre ρ' ++ if ρ' == ρ then A_r.vals else []
    have habs₀ : Ω₀.abs = Ω_base.abs ++ mkRegionAbsList rebPs (fun _ => []) r_pre ++
        mkRegionAbsList inPs (fun ρ' => [ρ']) (fun ρ' => e_pre ρ' ++ o_pre ρ') := rfl
    have hstep₁ := StateRel.absorb_head_into_mkRegionAbsList (As_todo := A_io :: As_todo)
      huniq habs₀ (hreb_reg.symm ▸ hnodup_reg) (hreb_reg.symm ▸ hρ) hr (List.Perm.refl _)
    have hr_eq : (fun ρ' => if ρ' == ρ then r_pre ρ ++ A_r.vals else r_pre ρ') = r_next := by
      funext ρ'; by_cases h : ρ' = ρ <;> simp [h, r_next]
    let Ω₁ := (Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) r_next)).pushAbsList
      (mkRegionAbsList inPs (fun ρ' => [ρ']) (fun ρ' => e_pre ρ' ++ o_pre ρ'))
    have hΩ₁_eq :
        { Ω₀ with abs := (Ω_base.abs ++ mkRegionAbsList rebPs (fun _ => [])
            (fun ρ' => if ρ' == ρ then r_pre ρ ++ A_r.vals else r_pre ρ') ++
            mkRegionAbsList inPs (fun ρ' => [ρ']) (fun ρ' => e_pre ρ' ++ o_pre ρ')) } = Ω₁ :=
      State.ext (fun _ => rfl) (by rw [hr_eq]; rfl)
    have hstep₁' : StateRel (Ω₀.pushAbsList (A_r :: A_io :: As_todo)) (Ω₁.pushAbsList (A_io :: As_todo)) := by
      rwa [hΩ₁_eq] at hstep₁
    have huniq₁ : (Ω₁.pushAbsList (A_io :: As_todo)).AllUniqueAbs := huniq.of_stateRel hstep₁'
    have habs₁ : Ω₁.abs = (Ω_base.abs ++ mkRegionAbsList rebPs (fun _ => []) r_next) ++
        mkRegionAbsList inPs (fun ρ' => [ρ']) (fun ρ' => e_pre ρ' ++ o_pre ρ') ++ [] := by
      simp [Ω₁, State.pushAbsList]
    have hperm_io : ((e_pre ρ ++ o_pre ρ) ++ A_io.vals).Perm ((e_pre ρ ++ v_ext) ++ (o_pre ρ ++ v_out)) := by
      rw [hvals_io]
      exact List.perm_interleave (e_pre ρ) (o_pre ρ) v_ext v_out
    have hstep₂ := StateRel.absorb_head_into_mkRegionAbsList (As_todo := As_todo)
      huniq₁ habs₁ (hin_reg.symm ▸ hnodup_reg) (hin_reg.symm ▸ hρ) hio hperm_io
    have hio_eq : (fun ρ' => if ρ' == ρ then (e_pre ρ ++ v_ext) ++ (o_pre ρ ++ v_out) else e_pre ρ' ++ o_pre ρ') =
        (fun ρ' => (e_pre ρ' ++ if ρ' == ρ then v_ext else []) ++ (o_pre ρ' ++ if ρ' == ρ then v_out else [])) := by
      funext ρ'; by_cases h : ρ' = ρ <;> simp [h]
    let Ω₂ := (Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) r_next)).pushAbsList
      (mkRegionAbsList inPs (fun ρ' => [ρ'])
        (fun ρ' => (e_pre ρ' ++ if ρ' == ρ then v_ext else []) ++ (o_pre ρ' ++ if ρ' == ρ then v_out else [])))
    have hΩ₂_eq :
        { Ω₁ with abs := ((Ω_base.abs ++ mkRegionAbsList rebPs (fun _ => []) r_next) ++
            mkRegionAbsList inPs (fun ρ' => [ρ'])
              (fun ρ' => if ρ' == ρ then (e_pre ρ ++ v_ext) ++ (o_pre ρ ++ v_out) else e_pre ρ' ++ o_pre ρ') ++ []) } = Ω₂ :=
      State.ext (fun _ => rfl) (by rw [hio_eq, List.append_nil]; rfl)
    have hstep₂' : StateRel (Ω₁.pushAbsList (A_io :: As_todo)) (Ω₂.pushAbsList As_todo) := by
      rwa [hΩ₂_eq] at hstep₂
    exact StateRel.trans hstep₁' hstep₂'
  | @append r₀ r₁ e₀ e₁ o₀ o₁ As₀ As₁ _ _ ih₀ ih₁ =>
    rw [List.append_assoc As₀ As₁ As_todo] at huniq ⊢
    have hstep₀ := ih₀ r_pre e_pre o_pre (As₁ ++ As_todo) huniq
    have huniq₁ := huniq.of_stateRel hstep₀
    have hstep₁ := ih₁ (fun ρ => r_pre ρ ++ r₀ ρ) (fun ρ => e_pre ρ ++ e₀ ρ) (fun ρ => o_pre ρ ++ o₀ ρ) As_todo huniq₁
    simp only [List.append_assoc] at hstep₀ hstep₁ ⊢
    exact StateRel.trans hstep₀ hstep₁

private theorem StateRel.pushEmptyAbsList {Ω : State} (ps : List (AbsId × RegionVar))
    (regs : RegionVar → List RegionVar)
    (huniq : (Ω.pushAbsList (mkRegionAbsList ps regs (fun _ => []))).AllUniqueAbs) :
    StateRel Ω (Ω.pushAbsList (mkRegionAbsList ps regs (fun _ => []))) := by
  induction ps generalizing Ω with
  | nil =>
    simp only [mkRegionAbsList, List.map_nil, State.pushAbsList_nil]
    exact StateRel.refl Ω
  | cons p ps ih =>
    let A₀ : RegionAbs := { absId := p.1, regions := regs p.2, vals := [] }
    have hpush_eq : Ω.pushAbsList (mkRegionAbsList (p :: ps) regs (fun _ => [])) =
        (Ω.pushAbs A₀).pushAbsList (mkRegionAbsList ps regs (fun _ => [])) := by
      simp [State.pushAbsList, State.pushAbs, mkRegionAbsList, A₀, List.append_assoc]
    rw [hpush_eq] at huniq ⊢
    have hfresh : Ω.FreshAbsId p.1 := by
      intro ⟨B, hB, hEq⟩
      have huniq₀ : (Ω.pushAbs A₀).AllUniqueAbs := by
        simp only [State.AllUniqueAbs, State.pushAbsList, List.map_append, List.nodup_append] at huniq
        exact huniq.1
      simp only [State.AllUniqueAbs, State.pushAbs, List.map_append, List.map_cons, List.map_nil,
        List.nodup_append] at huniq₀
      have hmem : p.1 ∈ Ω.abs.map RegionAbs.absId := hEq ▸ List.mem_map_of_mem hB
      exact huniq₀.2.2 p.1 hmem p.1 (List.mem_singleton.mpr rfl) rfl
    have hstep₁ : StateRel Ω (Ω.pushAbs A₀) := StateRel.pushEmptyAbs p.1 (regs p.2) hfresh
    have hstep₂ := ih (Ω := Ω.pushAbs A₀) huniq
    exact StateRel.trans hstep₁ hstep₂

private theorem AbsDelta.absorb {regions : List RegionVar}
    {r e o : RegionVar → List Val} {As_all : List RegionAbs}
    (d : AbsDelta regions r e o As_all)
    {Ω_base : State} {rebPs inPs : List (AbsId × RegionVar)}
    (hreb_reg : rebPs.map Prod.snd = regions)
    (hin_reg : inPs.map Prod.snd = regions)
    (hnodup_reg : regions.Nodup)
    (huniq : (((Ω_base.pushAbsList As_all).pushAbsList
      (mkRegionAbsList rebPs (fun _ => []) (fun _ => []))).pushAbsList
      (mkRegionAbsList inPs (fun ρ => [ρ]) (fun _ => []))).AllUniqueAbs) :
    StateRel
      (Ω_base.pushAbsList As_all)
      ((Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) r)).pushAbsList
        (mkRegionAbsList inPs (fun ρ => [ρ]) (fun ρ => e ρ ++ o ρ))) := by
  let As_reb₀ := mkRegionAbsList rebPs (fun _ => []) (fun _ => [])
  let As_in₀ := mkRegionAbsList inPs (fun ρ => [ρ]) (fun _ => [])
  have huniq_reb : ((Ω_base.pushAbsList As_all).pushAbsList As_reb₀).AllUniqueAbs := by
    simp only [State.AllUniqueAbs, State.pushAbsList, List.map_append, List.nodup_append] at huniq ⊢
    exact huniq.1
  have hstep₁ := StateRel.pushEmptyAbsList rebPs (fun _ => []) huniq_reb
  have hstep₂ := StateRel.pushEmptyAbsList inPs (fun ρ => [ρ]) huniq
  let Ω_pushed := ((Ω_base.pushAbsList As_all).pushAbsList As_reb₀).pushAbsList As_in₀
  let Ω_reord := ((Ω_base.pushAbsList As_reb₀).pushAbsList As_in₀).pushAbsList (As_all ++ [])
  have hperm : Ω_pushed.abs.Perm Ω_reord.abs := by
    simp only [Ω_pushed, Ω_reord, State.pushAbsList, List.append_nil]
    have hmid : ((As_all ++ As_reb₀) ++ As_in₀).Perm ((As_reb₀ ++ As_in₀) ++ As_all) := by
      rw [List.append_assoc]
      exact List.perm_append_comm
    simpa only [List.append_assoc] using List.Perm.append_left Ω_base.abs hmid
  have hstep₃ : StateRel Ω_pushed Ω_reord := StateRel.abs_perm huniq hperm
  have huniq_reord : Ω_reord.AllUniqueAbs := huniq.of_stateRel hstep₃
  have hstep₄ := d.absorb_aux hreb_reg hin_reg hnodup_reg
    (fun _ => []) (fun _ => []) (fun _ => []) [] huniq_reord
  simp only [List.nil_append, State.pushAbsList_nil] at hstep₄
  exact StateRel.trans (StateRel.trans (StateRel.trans hstep₁ hstep₂) hstep₃) hstep₄

private theorem State.union_empty_right (Ω : State) : Ω.union State.empty = Ω := by
  apply State.ext
  · intro i; simp [State.union_apply, State.empty_apply]
  · simp [State.union_abs, State.empty]

private theorem State.union_bindVars_right (Ω₁ Ω₂ : State) (bs : List (Var × Val)) :
    Ω₁.union (Ω₂.bindVars bs) = (Ω₁.union Ω₂).bindVars bs := by
  induction bs generalizing Ω₂ with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨x, v⟩
    simp only [State.bindVars, ih, State.union_set_right]

private theorem State.union_bindBotVars_right (Ω₁ Ω₂ : State) (vars : List (Var × Ty)) :
    Ω₁.union (Ω₂.bindBotVars vars) = (Ω₁.union Ω₂).bindBotVars vars := by
  induction vars generalizing Ω₂ with
  | nil => rfl
  | cons p vars ih =>
    rcases p with ⟨x, τ⟩
    simp only [State.bindBotVars, ih, State.union_set_right]

private theorem State.bindBotVars_pushAbsList_comm (Ω : State) (vars : List (Var × Ty)) (As : List RegionAbs) :
    (Ω.pushAbsList As).bindBotVars vars = (Ω.bindBotVars vars).pushAbsList As := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons p vars ih =>
    rcases p with ⟨x, τ⟩
    exact ih (Ω.set (.var x) (.bot τ))

private theorem State.set_pushAbsList_comm (Ω : State) (id : Ident) (v : Val) (As : List RegionAbs) :
    (Ω.pushAbsList As).set id v = (Ω.set id v).pushAbsList As := rfl

private theorem State.union_initSymState (Ω_n_mid : State) (As_reb : List RegionAbs)
    (fd : FunDecl) (paramVals : List Val) (A_in : List RegionAbs) :
    (Ω_n_mid.pushAbsList As_reb).union (fd.initSymState paramVals A_in) =
      ((((Ω_n_mid.bindVars ((fd.params.map Prod.fst).zip paramVals)).bindBotVars
        fd.locals).set (.var fd.retVar) (.bot fd.retTy)).pushAbsList As_reb).pushAbsList A_in := by
  simp only [FunDecl.initSymState, State.union_pushAbsList_right, State.union_set_right,
    State.union_bindBotVars_right, State.union_bindVars_right, State.union_empty_right,
    State.bindVars_pushAbsList_comm, State.bindBotVars_pushAbsList_comm, State.set_pushAbsList_comm]

private theorem State.union_finalSymState (Ω_f : State) (fd : FunDecl)
    (v_out : Val) (A_sig : List RegionAbs)
    (hret : fd.retVar ∉ (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)) :
    Ω_f.union (fd.finalSymState v_out A_sig) =
      ((Ω_f.pushAbsList A_sig).set (.var fd.retVar) v_out).bindBotVars (fd.params ++ fd.locals) := by
  have hret' : fd.retVar ∉ (fd.params ++ fd.locals).map Prod.fst := by
    rwa [List.map_append]
  simp only [FunDecl.finalSymState, State.union_pushAbsList_right, State.union_set_right,
    State.union_bindBotVars_right, State.union_empty_right, ← State.bindBotVars_append]
  rw [← State.bindBotVars_set_var_comm hret' v_out,
    ← State.bindBotVars_pushAbsList_comm, ← State.set_pushAbsList_comm]


private def AbsMapLoanProps (A : RegionVar → List Val) : Prop :=
  (∀ ρ w, w ∈ A ρ → (∃ ℓ τ₀, w = .borrowMut ℓ (.ignored τ₀)) ∨ (∃ ℓ, w = .borrowShr ℓ)) ∧
  (∀ ℓ ρ, (A ρ).countP (fun w => w.containsLoan ℓ) ≤ 1) ∧
  (∀ ℓ ρ₁ ρ₂, ρ₁ ≠ ρ₂ →
    (A ρ₁).any (fun w => w.containsLoan ℓ) = Bool.true →
    (A ρ₂).any (fun w => w.containsLoan ℓ) = Bool.false)

private theorem AbsMapLoanProps.append {A₀ A₁ : RegionVar → List Val}
    (h₀ : AbsMapLoanProps A₀) (h₁ : AbsMapLoanProps A₁) (hdisj : DisjAbsLoan A₀ A₁) :
    AbsMapLoanProps (fun ρ => A₀ ρ ++ A₁ ρ) := by
  obtain ⟨hs₀, hc₀, hd₀⟩ := h₀
  obtain ⟨hs₁, hc₁, hd₁⟩ := h₁
  refine ⟨fun ρ w hw => ?_, fun ℓ ρ => ?_, fun ℓ ρ₁ ρ₂ hne ha => ?_⟩
  · exact (List.mem_append.mp hw).elim (hs₀ ρ w) (hs₁ ρ w)
  · rw [List.countP_append]
    by_cases hex : ∃ w ∈ A₀ ρ, w.containsLoan ℓ = Bool.true
    · obtain ⟨w, hw, hcon⟩ := hex
      have hz : (A₁ ρ).countP (fun u => u.containsLoan ℓ) = 0 :=
        List.countP_eq_zero.mpr (fun u hu hcu => hdisj ℓ ⟨ρ, w, hw, hcon⟩ ⟨ρ, u, hu, hcu⟩)
      have := hc₀ ℓ ρ; omega
    · have hz : (A₀ ρ).countP (fun u => u.containsLoan ℓ) = 0 :=
        List.countP_eq_zero.mpr (fun u hu hcu => hex ⟨u, hu, hcu⟩)
      have := hc₁ ℓ ρ; omega
  · simp only [List.any_append, Bool.or_eq_true, Bool.or_eq_false_iff] at ha ⊢
    rcases ha with ha | ha
    · obtain ⟨w, hw, hcon⟩ := List.any_eq_true.mp ha
      exact ⟨hd₀ ℓ ρ₁ ρ₂ hne ha,
        List.any_eq_false.mpr (fun u hu hcu => hdisj ℓ ⟨ρ₁, w, hw, hcon⟩ ⟨ρ₂, u, hu, hcu⟩)⟩
    · obtain ⟨w, hw, hcon⟩ := List.any_eq_true.mp ha
      exact ⟨List.any_eq_false.mpr (fun u hu hcu => hdisj ℓ ⟨ρ₂, u, hu, hcu⟩ ⟨ρ₁, w, hw, hcon⟩),
        hd₁ ℓ ρ₁ ρ₂ hne ha⟩

private theorem InitExtern.loan_props {Ω : State} {τ : Ty} {A_ext : RegionVar → List Val}
    (hext : InitExtern Ω τ A_ext) : AbsMapLoanProps A_ext := by
  induction hext with
  | symbolic _ =>
    exact ⟨(fun _ _ hw => nomatch hw), (fun _ _ => Nat.zero_le _), (fun _ _ _ _ h => nomatch h)⟩
  | pair _ _ hdisj ih₀ ih₁ => exact ih₀.append ih₁ hdisj
  | @shared ρ₀ _ ℓ₀ _ _ =>
    refine ⟨fun ρ w hw => ?_, fun ℓ ρ => ?_, fun ℓ ρ₁ ρ₂ hne h₁ => ?_⟩
    · dsimp only at hw; split at hw <;> simp at hw; subst hw; exact Or.inr ⟨ℓ₀, rfl⟩
    · by_cases hρ : ρ == ρ₀ <;> simp [hρ, List.countP_cons, Val.containsLoan] <;> split <;> omega
    · by_cases hρ₁ : ρ₁ == ρ₀
      · simp [beq_false_of_ne (fun hEq => hne ((eq_of_beq hρ₁).trans hEq.symm))]
      · simp [hρ₁] at h₁
  | @«mut» ρ₀ τ₀ ℓ₀ _ _ =>
    refine ⟨fun ρ w hw => ?_, fun ℓ ρ => ?_, fun ℓ ρ₁ ρ₂ hne h₁ => ?_⟩
    · dsimp only at hw; split at hw <;> simp at hw; subst hw; exact Or.inl ⟨ℓ₀, τ₀, rfl⟩
    · by_cases hρ : ρ == ρ₀ <;> simp [hρ, List.countP_cons, Val.containsLoan] <;> split <;> omega
    · by_cases hρ₁ : ρ₁ == ρ₀
      · simp [beq_false_of_ne (fun hEq => hne ((eq_of_beq hρ₁).trans hEq.symm))]
      · simp [hρ₁] at h₁

private theorem InitExternList.loan_props {Ω : State} {τs : List Ty} {A_ext : RegionVar → List Val}
    (hext : InitExternList Ω τs A_ext) : AbsMapLoanProps A_ext := by
  induction hext with
  | nil => exact ⟨(fun _ _ hw => nomatch hw), (fun _ _ => Nat.zero_le _), (fun _ _ _ _ h => nomatch h)⟩
  | cons hhd _ hdisj ih => exact hhd.loan_props.append ih hdisj

private theorem InitExtern.mem_regions_of_wellTypedArg {Ω Ω' : State} {regions : List RegionVar}
    {v : Val} {τ : Ty} {A_ext : RegionVar → List Val}
    (hwt : WellTypedArg Ω' regions v τ) (hext : InitExtern Ω τ A_ext) :
    ∀ ρ w, w ∈ A_ext ρ → ρ ∈ regions := by
  induction hext generalizing v with
  | symbolic _ => intro _ _ hw; nomatch hw
  | pair h₀ h₁ _ ih₀ ih₁ =>
    cases hwt with
    | symbolic hnoBor _ _ _ =>
      intro ρ w hw; simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
      rcases List.mem_append.mp hw with h | h
      · rw [h₀.eq_empty_of_hasBorrows_false hnoBor.1] at h; nomatch h
      · rw [h₁.eq_empty_of_hasBorrows_false hnoBor.2] at h; nomatch h
    | pair hwt₀ hwt₁ =>
      intro ρ w hw; exact (List.mem_append.mp hw).elim (ih₀ hwt₀ ρ w) (ih₁ hwt₁ ρ w)
  | shared _ _ =>
    cases hwt with
    | symbolic hnoBor _ _ _ => simp [Ty.hasBorrows] at hnoBor
    | shared hmem _ _ _ _ _ =>
      intro ρ w hw; dsimp only at hw; split at hw <;> simp at hw
      exact (eq_of_beq ‹_›) ▸ hmem
  | «mut» _ _ =>
    cases hwt with
    | symbolic hnoBor _ _ _ => simp [Ty.hasBorrows] at hnoBor
    | «mut» hmem _ _ _ _ =>
      intro ρ w hw; dsimp only at hw; split at hw <;> simp at hw
      exact (eq_of_beq ‹_›) ▸ hmem

private theorem InitExternList.mem_regions_of_wellTypedArg {Ω Ω' : State} {regions : List RegionVar}
    {vs : List Val} {τs : List Ty} {A_ext : RegionVar → List Val}
    (hwt : List.Forall₂ (WellTypedArg Ω' regions) vs τs) (hext : InitExternList Ω τs A_ext) :
    ∀ ρ w, w ∈ A_ext ρ → ρ ∈ regions := by
  induction hext generalizing vs with
  | nil => intro _ _ hw; nomatch hw
  | cons hhd _ _ ih =>
    cases hwt with
    | cons hwt_hd hwt_tl =>
      intro ρ w hw; exact (List.mem_append.mp hw).elim (hhd.mem_regions_of_wellTypedArg hwt_hd ρ w) (ih hwt_tl ρ w)

private theorem ReborrowExtSpec.loan_bor_props {vals_reb vals_ext vals_rem vals_in : List Val}
    (hspec : ReborrowExtSpec vals_reb vals_ext vals_rem vals_in) :
    (∀ ℓ, vals_reb.any (·.containsBorrowMut ℓ) = vals_in.any (·.containsBorrowMut ℓ) ∧
          vals_rem.any (·.containsBorrowMut ℓ) = vals_in.any (·.containsBorrowMut ℓ) ∧
          vals_reb.any (·.containsBorrowShrRes ℓ) = vals_in.any (·.containsBorrowShrRes ℓ) ∧
          vals_rem.any (·.containsBorrowShrRes ℓ) = vals_in.any (·.containsBorrowShrRes ℓ) ∧
          vals_reb.any (·.containsLoanMut ℓ) = vals_ext.any (·.containsBorrowMut ℓ) ∧
          vals_rem.any (·.containsLoanMut ℓ) = Bool.false ∧
          vals_reb.any (·.containsLoanShr ℓ) = vals_ext.any (·.containsBorrowShrRes ℓ) ∧
          vals_rem.any (·.containsLoanShr ℓ) = vals_ext.any (·.containsBorrowShrRes ℓ) ∧
          vals_reb.any (·.containsLoan ℓ) = (vals_in.any (·.containsLoan ℓ) || vals_ext.any (·.containsLoan ℓ)) ∧
          vals_rem.any (·.containsLoan ℓ) = (vals_in.any (·.containsLoan ℓ) || vals_ext.any (·.containsBorrowShrRes ℓ)) ∧
          vals_rem.countP (·.containsLoan ℓ) ≤ vals_in.countP (·.containsLoan ℓ) + vals_ext.countP (·.containsLoan ℓ)) ∧
    (∀ ℓ v, .loanShr ℓ v ∈ vals_rem → .borrowShr ℓ ∈ vals_ext) := by
  induction hspec with
  | empty => exact ⟨fun _ => by simp, fun _ _ h => nomatch h⟩
  | mutBorrow ℓ₀ ℓ_ext τ =>
    refine ⟨fun ℓ => ?_, fun _ _ h => by simp at h⟩
    simp [Val.containsBorrowMut, Val.containsBorrowShrRes, Val.containsLoanMut, Val.containsLoanShr, Val.containsLoan]
  | sharedBorrow ℓ₀ ℓ_ext σ_ext τ =>
    refine ⟨fun ℓ => ?_, fun ℓ v h => ?_⟩
    · by_cases h₀ : ℓ == ℓ₀ <;> by_cases he : ℓ == ℓ_ext <;>
        simp [Val.containsBorrowMut, Val.containsBorrowShrRes, Val.containsLoanMut, Val.containsLoanShr, Val.containsLoan, h₀, he]
    · simp at h; rcases h with ⟨⟩ | ⟨rfl, rfl⟩; simp
  | append _ _ ih₀ ih₁ =>
    obtain ⟨hp₀, hm₀⟩ := ih₀
    obtain ⟨hp₁, hm₁⟩ := ih₁
    refine ⟨fun ℓ => ?_, fun ℓ v h => ?_⟩
    · obtain ⟨b1₀, b2₀, s1₀, s2₀, m1₀, m2₀, l1₀, l2₀, c1₀, c2₀, k₀⟩ := hp₀ ℓ
      obtain ⟨b1₁, b2₁, s1₁, s2₁, m1₁, m2₁, l1₁, l2₁, c1₁, c2₁, k₁⟩ := hp₁ ℓ
      simp only [List.any_append, List.countP_append, b1₀, b2₀, s1₀, s2₀, m1₀, m2₀, l1₀, l2₀, c1₀, c2₀,
        b1₁, b2₁, s1₁, s2₁, m1₁, m2₁, l1₁, l2₁, c1₁, c2₁, Bool.or_false]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, by grind, by grind, by omega⟩
    · exact (List.mem_append.mp h).elim (fun h₀ => List.mem_append_left _ (hm₀ ℓ v h₀))
        (fun h₁ => List.mem_append_right _ (hm₁ ℓ v h₁))

private theorem projInputBorrows_val_props {ρ : RegionVar} {v : Val} {τ : Ty} {w : Val}
    (hw : w ∈ projInputBorrows ρ v τ) :
    (∀ σ, w.countSym σ = 0) ∧
    (∀ ℓ, w.containsLoanMut ℓ = Bool.false ∧ w.containsLoanShr ℓ = Bool.false) ∧
    (∀ ℓ, w.containsBorrowMut ℓ = Bool.true → v.containsBorrowMut ℓ = Bool.true) ∧
    (∀ ℓ, w.containsBorrowShrRes ℓ = Bool.true → v.containsBorrowShrRes ℓ = Bool.true) ∧
    (∀ ℓ, w.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.true) := by
  induction v generalizing τ with
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      rcases List.mem_append.mp hw with h | h
      · obtain ⟨hs, hnl, hbm, hbs, hl⟩ := ih₀ h
        exact ⟨hs, hnl, fun ℓ hc => by simp [Val.containsBorrowMut, hbm ℓ hc],
          fun ℓ hc => by simp [Val.containsBorrowShrRes, hbs ℓ hc],
          fun ℓ hc => by simp [Val.containsLoan, hl ℓ hc]⟩
      · obtain ⟨hs, hnl, hbm, hbs, hl⟩ := ih₁ h
        exact ⟨hs, hnl, fun ℓ hc => by simp [Val.containsBorrowMut, hbm ℓ hc],
          fun ℓ hc => by simp [Val.containsBorrowShrRes, hbs ℓ hc],
          fun ℓ hc => by simp [Val.containsLoan, hl ℓ hc]⟩
    | _ => nomatch hw
  | borrowShr ℓ₀ =>
    cases τ with
    | ref ρ' _ =>
      simp only [projInputBorrows] at hw; split at hw <;> simp at hw; subst hw
      exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ h => h, fun _ h => h, fun _ h => h⟩
    | _ => nomatch hw
  | borrowMut ℓ₀ v₀ =>
    cases τ with
    | refMut ρ' τ₀ =>
      simp only [projInputBorrows] at hw; split at hw <;> simp at hw; subst hw
      exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩,
        fun ℓ h => by simp [Val.containsBorrowMut] at h ⊢; exact Or.inl h,
        fun ℓ h => by simp [Val.containsBorrowShrRes] at h,
        fun ℓ h => by simp [Val.containsLoan] at h ⊢; exact Or.inl h⟩
    | _ => nomatch hw
  | _ => cases τ <;> nomatch hw

private theorem projInputsBorrows_val_props {ρ : RegionVar} {vs : List Val} {τs : List Ty} {w : Val}
    (hw : w ∈ projInputsBorrows ρ vs τs) :
    (∀ σ, w.countSym σ = 0) ∧
    (∀ ℓ, w.containsLoanMut ℓ = Bool.false ∧ w.containsLoanShr ℓ = Bool.false) ∧
    (∀ ℓ, w.containsBorrowMut ℓ = Bool.true → ∃ v ∈ vs, v.containsBorrowMut ℓ = Bool.true) ∧
    (∀ ℓ, w.containsBorrowShrRes ℓ = Bool.true → ∃ v ∈ vs, v.containsBorrowShrRes ℓ = Bool.true) ∧
    (∀ ℓ, w.containsLoan ℓ = Bool.true → ∃ v ∈ vs, v.containsLoan ℓ = Bool.true) := by
  induction vs generalizing τs with
  | nil => nomatch hw
  | cons v vs' ih =>
    cases τs with
    | nil => nomatch hw
    | cons τ τs' =>
      rcases List.mem_append.mp hw with h | h
      · obtain ⟨hs, hnl, hbm, hbs, hl⟩ := projInputBorrows_val_props h
        exact ⟨hs, hnl, fun ℓ hc => ⟨v, List.mem_cons_self, hbm ℓ hc⟩,
          fun ℓ hc => ⟨v, List.mem_cons_self, hbs ℓ hc⟩,
          fun ℓ hc => ⟨v, List.mem_cons_self, hl ℓ hc⟩⟩
      · obtain ⟨hs, hnl, hbm, hbs, hl⟩ := ih h
        exact ⟨hs, hnl,
          fun ℓ hc => let ⟨u, hu, hcu⟩ := hbm ℓ hc; ⟨u, List.mem_cons_of_mem _ hu, hcu⟩,
          fun ℓ hc => let ⟨u, hu, hcu⟩ := hbs ℓ hc; ⟨u, List.mem_cons_of_mem _ hu, hcu⟩,
          fun ℓ hc => let ⟨u, hu, hcu⟩ := hl ℓ hc; ⟨u, List.mem_cons_of_mem _ hu, hcu⟩⟩

private theorem eq_of_mem_of_countP_le_one {α : Type _} {p : α → Bool} {xs : List α}
    (hc : xs.countP p ≤ 1) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs)
    (px : p x = Bool.true) (py : p y = Bool.true) : x = y := by
  induction xs with
  | nil => nomatch hx
  | cons hd tl ih =>
    rcases List.mem_cons.mp hx with rfl | hx_tl
    · rcases List.mem_cons.mp hy with rfl | hy_tl
      · rfl
      · rw [List.countP_cons, px] at hc; simp only [↓reduceIte] at hc
        have hz : tl.countP p = 0 := by omega
        exact False.elim (List.countP_eq_zero.mp hz y hy_tl py)
    · rcases List.mem_cons.mp hy with rfl | hy_tl
      · rw [List.countP_cons, py] at hc; simp only [↓reduceIte] at hc
        have hz : tl.countP p = 0 := by omega
        exact False.elim (List.countP_eq_zero.mp hz x hx_tl px)
      · simp only [List.countP_cons] at hc
        exact ih (by split at hc <;> omega) hx_tl hy_tl

private theorem ProjOutputList.closedUnder_props {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val} (h : ProjOutputList Ω τs vs A_out) :
    vs.length = τs.length ∧
    (∀ v ∈ vs, ∀ S : Loan → Prop, v.closedUnder S) ∧
    (∀ ρ w, w ∈ A_out ρ → ∀ S : Loan → Prop, w.closedUnder S) := by
  induction h with
  | nil => exact ⟨rfl, (fun _ hv => nomatch hv), (fun _ _ hw => nomatch hw)⟩
  | cons hhd _ _ ih =>
    obtain ⟨_, _, hvc, hac⟩ := hhd.ext_props
    refine ⟨by simp [ih.1], fun v hv S => ?_, fun ρ w hw S => ?_⟩
    · exact (List.mem_cons.mp hv).elim (fun hEq => hEq ▸ hvc S) (fun hm => ih.2.1 v hm S)
    · exact (List.mem_append.mp hw).elim (fun hm => hac ρ w hm S) (fun hm => ih.2.2 ρ w hm S)

private theorem State.bindVars_some_cases {Ω : State} {bs : List (Var × Val)} {id : Ident} {w : Val}
    (h : (Ω.bindVars bs) id = some w) :
    Ω id = some w ∨ ∃ x : Var, id = .var x ∧ x ∈ bs.map Prod.fst ∧ w ∈ bs.map Prod.snd := by
  induction bs generalizing Ω with
  | nil => exact Or.inl h
  | cons hd tl ih =>
    rcases hd with ⟨x, v⟩
    rcases ih h with hset | ⟨y, rfl, hy, hw⟩
    · by_cases hEq : id = .var x
      · subst hEq; rw [State.set_self] at hset; injection hset with hEqV
        exact Or.inr ⟨x, rfl, List.mem_cons_self, hEqV ▸ List.mem_cons_self⟩
      · rw [State.set_ne _ _ hEq] at hset; exact Or.inl hset
    · exact Or.inr ⟨y, rfl, List.mem_cons_of_mem _ hy, List.mem_cons_of_mem _ hw⟩

private theorem State.bindBotVars_some_cases {Ω : State} {vars : List (Var × Ty)} {id : Ident} {w : Val}
    (h : (Ω.bindBotVars vars) id = some w) :
    Ω id = some w ∨ ∃ (x : Var) (τ : Ty), id = .var x ∧ x ∈ vars.map Prod.fst ∧ w = .bot τ := by
  induction vars generalizing Ω with
  | nil => exact Or.inl h
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    rcases ih h with hset | ⟨y, τ', rfl, hy, hw⟩
    · by_cases hEq : id = .var x
      · subst hEq; rw [State.set_self] at hset; injection hset with hEqV
        exact Or.inr ⟨x, τ, rfl, List.mem_cons_self, hEqV.symm⟩
      · rw [State.set_ne _ _ hEq] at hset; exact Or.inl hset
    · exact Or.inr ⟨y, τ', rfl, List.mem_cons_of_mem _ hy, hw⟩

private theorem FunDecl.initSymState_some_cases {fd : FunDecl} {paramVals : List Val}
    {A_in : List RegionAbs} {id : Ident} {w : Val}
    (h : (fd.initSymState paramVals A_in) id = some w) :
    ∃ x ∈ fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst),
      id = .var x ∧ (w ∈ paramVals ∨ ∃ τ, w = .bot τ) := by
  have h' : (((State.empty.bindVars ((fd.params.map Prod.fst).zip paramVals)).bindBotVars fd.locals).set
      (.var fd.retVar) (.bot fd.retTy)) id = some w := h
  by_cases hret : id = .var fd.retVar
  · subst hret; rw [State.set_self] at h'; injection h' with hw
    exact ⟨fd.retVar, List.mem_cons_self, rfl, Or.inr ⟨fd.retTy, hw.symm⟩⟩
  · rw [State.set_ne _ _ hret] at h'
    rcases State.bindBotVars_some_cases h' with hb | ⟨x, τ, rfl, hx, rfl⟩
    · rcases State.bindVars_some_cases hb with hemp | ⟨x, rfl, hx, hw⟩
      · rw [State.empty_apply id] at hemp; cases hemp
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
        exact ⟨p.1, List.mem_cons_of_mem _ (List.mem_append_left _ (List.of_mem_zip hp).1), rfl,
          Or.inl (List.of_mem_zip hq).2⟩
    · exact ⟨x, List.mem_cons_of_mem _ (List.mem_append_right _ hx), rfl, Or.inr ⟨τ, rfl⟩⟩

private theorem InitSym.extBorrow_props {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω_init Ω' : State} {vs_m : List Val}
    (hinit : InitSym fd absIds A_ext paramVals Ω_init)
    (hwt : List.Forall₂ (WellTypedArg Ω' fd.regions) vs_m (fd.params.map Prod.snd)) :
    (∀ x, Ω_init (.var x) ≠ none → x ∈ fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)) ∧
    (∀ ℓ, AbsMap.containsLoan A_ext ℓ →
      ExtBorrowInv ℓ Ω_init ∧
      (Ω_init.containsBorrowMut ℓ → ∀ ρ, (A_ext ρ).any (·.containsBorrowShrRes ℓ) = Bool.false) ∧
      (Ω_init.containsBorrowShrRes ℓ → ∀ ρ, (A_ext ρ).any (·.containsBorrowMut ℓ) = Bool.false)) := by
  cases hinit with
  | mk hlenAbs _hnodupAbs hext hparams hdisjExt hA_in _hnodupV _hnodupR =>
    rename_i A_out_params A_in
    obtain ⟨_, hvc, hac⟩ := hparams.closedUnder_props
    obtain ⟨hshape, hcnt, hdisjR⟩ := hext.loan_props
    have hmemR := hext.mem_regions_of_wellTypedArg hwt
    refine ⟨fun x hx => ?_, fun ℓ hℓ => ?_⟩
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hx
      obtain ⟨y, hy, hEq, _⟩ := FunDecl.initSymState_some_cases hw
      injection hEq with hxy; exact hxy ▸ hy
    · obtain ⟨hnoParam, hnoOut⟩ := hdisjExt ℓ hℓ
      have hnoEnv : ∀ id w, (fd.initSymState paramVals A_in) id = some w → w.containsLoan ℓ = Bool.false := by
        intro id w hid
        obtain ⟨_, _, _, hw | ⟨τ, rfl⟩⟩ := FunDecl.initSymState_some_cases hid
        · exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hnoParam w hw)
        · rfl
      have hnoOutW : ∀ ρ w, w ∈ A_out_params ρ → w.containsLoan ℓ = Bool.false := by
        intro ρ w hw; cases hc : w.containsLoan ℓ
        · rfl
        · exact False.elim (hnoOut ⟨ρ, w, hw, hc⟩)
      refine ⟨⟨?_, ?_, ?_, ⟨fun ℓ' => ¬ AbsMap.containsLoan A_ext ℓ', fun h => h hℓ, ?_, ?_, ?_⟩⟩, ?_, ?_⟩
      · obtain ⟨ρ, w, hw, hcon⟩ := hℓ
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmemR ρ w hw)
        let A : RegionAbs := { absId := absIds[i]'(by omega), regions := [fd.regions[i]], vals := A_ext fd.regions[i] ++ A_out_params fd.regions[i] }
        have hA_mem : A ∈ (fd.initSymState paramVals A_in).abs := by
          rw [FunDecl.initSymState_abs, hA_in, List.mem_map]
          exact ⟨(absIds[i]'(by omega), fd.regions[i]), List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩, rfl⟩
        have hw_A : w ∈ A.vals := List.mem_append_left _ hw
        rcases hshape _ w hw with ⟨ℓ₀, τ₀, rfl⟩ | ⟨ℓ₀, rfl⟩
        · simp [Val.containsLoan] at hcon; subst hcon
          exact Or.inl (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨_, hw_A, by simp [Val.containsBorrowMut]⟩⟩)
        · simp [Val.containsLoan] at hcon; subst hcon
          exact Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨_, hw_A, by simp [Val.containsBorrowShrRes]⟩⟩)
      · rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
        · exact Bool.noConfusion ((hnoEnv id w hid).symm.trans (Val.containsLoan_of_containsLoanMut hc))
        · rw [FunDecl.initSymState_abs, hA_in, List.mem_map] at hA
          obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA; obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
          rcases List.mem_append.mp hw with hwe | hwo
          · rcases hshape ρ w hwe with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Val.containsLoanMut] at hcw
          · exact Bool.noConfusion ((hnoOutW ρ w hwo).symm.trans (Val.containsLoan_of_containsLoanMut hcw))
      · rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
        · exact Bool.noConfusion ((hnoEnv id w hid).symm.trans (Val.containsLoan_of_containsLoanShr hc))
        · rw [FunDecl.initSymState_abs, hA_in, List.mem_map] at hA
          obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA; obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
          rcases List.mem_append.mp hw with hwe | hwo
          · rcases hshape ρ w hwe with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Val.containsLoanShr] at hcw
          · exact Bool.noConfusion ((hnoOutW ρ w hwo).symm.trans (Val.containsLoan_of_containsLoanShr hcw))
      · intro x w ℓ' hx hc hℓ'
        obtain ⟨_, _, _, hw | ⟨τ, rfl⟩⟩ := FunDecl.initSymState_some_cases hx
        · exact List.any_eq_false.mp (hdisjExt ℓ' hℓ').1 w hw hc
        · simp [Val.containsLoan] at hc
      · intro id w hid
        obtain ⟨_, _, _, hw | ⟨τ, rfl⟩⟩ := FunDecl.initSymState_some_cases hid
        · exact hvc w hw _
        · trivial
      · intro A hA w hw
        rw [FunDecl.initSymState_abs, hA_in, List.mem_map] at hA; obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA
        rcases List.mem_append.mp hw with hwe | hwo
        · rcases hshape ρ w hwe with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
          · exact ⟨fun _ _ hc => by simp [Val.containsLoan] at hc, trivial⟩
          · trivial
        · exact hac ρ w hwo _
      · intro hbm ρ; apply List.any_eq_false.mpr; intro u hu hcu
        rcases hbm with ⟨id, w, hid, hcw⟩ | ⟨A, hA, hc⟩
        · exact Bool.noConfusion ((hnoEnv id w hid).symm.trans (Val.containsLoan_of_containsBorrowMut hcw))
        · rw [FunDecl.initSymState_abs, hA_in, List.mem_map] at hA
          obtain ⟨⟨_, ρ₁⟩, _, rfl⟩ := hA; obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
          rcases List.mem_append.mp hw with hwe | hwo
          · by_cases hEqR : ρ₁ = ρ
            · subst hEqR
              have hEqW := eq_of_mem_of_countP_le_one (hcnt ℓ ρ₁) hwe hu
                (Val.containsLoan_of_containsBorrowMut hcw) (containsLoan_of_containsBorrowShrRes_val hcu)
              subst hEqW; rcases hshape ρ₁ w hwe with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Val.containsBorrowShrRes, Val.containsBorrowMut] at hcu hcw
            · have ha₂ := hdisjR ℓ ρ₁ ρ hEqR (List.any_eq_true.mpr ⟨w, hwe, Val.containsLoan_of_containsBorrowMut hcw⟩)
              exact Bool.noConfusion (ha₂.symm.trans (List.any_eq_true.mpr ⟨u, hu, containsLoan_of_containsBorrowShrRes_val hcu⟩))
          · exact Bool.noConfusion ((hnoOutW ρ₁ w hwo).symm.trans (Val.containsLoan_of_containsBorrowMut hcw))
      · intro hbs ρ; apply List.any_eq_false.mpr; intro u hu hcu
        rcases hbs with ⟨id, w, hid, hcw⟩ | ⟨A, hA, hc⟩
        · exact Bool.noConfusion ((hnoEnv id w hid).symm.trans (containsLoan_of_containsBorrowShrRes_val hcw))
        · rw [FunDecl.initSymState_abs, hA_in, List.mem_map] at hA
          obtain ⟨⟨_, ρ₁⟩, _, rfl⟩ := hA; obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
          rcases List.mem_append.mp hw with hwe | hwo
          · by_cases hEqR : ρ₁ = ρ
            · subst hEqR
              have hEqW := eq_of_mem_of_countP_le_one (hcnt ℓ ρ₁) hwe hu
                (containsLoan_of_containsBorrowShrRes_val hcw) (Val.containsLoan_of_containsBorrowMut hcu)
              subst hEqW; rcases hshape ρ₁ w hwe with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Val.containsBorrowShrRes, Val.containsBorrowMut] at hcw hcu
            · have ha₂ := hdisjR ℓ ρ₁ ρ hEqR (List.any_eq_true.mpr ⟨w, hwe, containsLoan_of_containsBorrowShrRes_val hcw⟩)
              exact Bool.noConfusion (ha₂.symm.trans (List.any_eq_true.mpr ⟨u, hu, Val.containsLoan_of_containsBorrowMut hcu⟩))
          · exact Bool.noConfusion ((hnoOutW ρ₁ w hwo).symm.trans (containsLoan_of_containsBorrowShrRes_val hcw))

private theorem callFrameSubst_of_reborrow
    {fd : FunDecl} {absIds : List AbsId} {A_ext A_reb A_in_mid : RegionVar → List Val}
    {paramVals vs_m : List Val} {Ω_init Ω_n_mid : State}
    {rebPs : List (AbsId × RegionVar)} {sub : IdSubst}
    (hinit : InitSym fd absIds A_ext paramVals Ω_init)
    (hwt : List.Forall₂ (WellTypedArg Ω_n_mid fd.regions) vs_m (fd.params.map Prod.snd))
    (hvars_mid : ∀ x ∈ fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst), Ω_n_mid (.var x) = none)
    (hinj : sub.Injective)
    (hvar : sub.var = id)
    (hsym : ∀ σ, Ω_n_mid.FreshSym (sub.sym σ) ∧ (sub.sym σ) % 2 = 0)
    (habs : ∀ a, Ω_n_mid.FreshAbsId (sub.absId a) ∧ ∀ p ∈ rebPs, p.1 ≠ sub.absId a)
    (hunn : ∀ u, Ω_n_mid (.unnamed (sub.unnamed u)) = none)
    (hreb_sym : ∀ ρ w σ, w ∈ A_reb ρ → w.containsSym σ = Bool.true → σ % 2 = 1)
    (hspec : ∀ ρ, ReborrowExtSpec (A_reb ρ) ((A_ext ρ).map (Val.applySubst sub))
      (A_in_mid ρ) (projInputsBorrows ρ vs_m (fd.params.map Prod.snd)))
    (hloan : ∀ ℓ, Ω_n_mid.FreshLoan (sub.loan ℓ) ∧ ∀ v ∈ vs_m, v.containsLoan (sub.loan ℓ) = Bool.false) :
    CallFrameSubst sub Ω_init (Ω_n_mid.pushAbsList (mkRegionAbsList rebPs (fun _ => []) A_reb)) := by
  obtain ⟨hdom, hextP⟩ := hinit.extBorrow_props hwt
  let Ω_f := Ω_n_mid.pushAbsList (mkRegionAbsList rebPs (fun _ => []) A_reb)
  have hnoIn : ∀ ρ ℓ, (projInputsBorrows ρ vs_m (fd.params.map Prod.snd)).any (·.containsLoan (sub.loan ℓ)) = Bool.false := by
    intro ρ ℓ; apply List.any_eq_false.mpr; intro w hw hc
    obtain ⟨v, hv, hcv⟩ := (projInputsBorrows_val_props hw).2.2.2.2 _ hc
    exact Bool.noConfusion (((hloan ℓ).2 v hv).symm.trans hcv)
  have hmemExt : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → AbsMap.containsLoan A_ext ℓ := by
    intro ℓ hnf; apply Classical.byContradiction; intro hne
    apply hnf; rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
    · exact (hloan ℓ).1 (Or.inl ⟨id, w, hid, hc⟩)
    · rcases List.mem_append.mp hA with hA₀ | hA₁
      · exact (hloan ℓ).1 (Or.inr ⟨A, hA₀, hc⟩)
      · simp only [mkRegionAbsList, List.mem_map] at hA₁
        obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA₁
        have hEq := ((hspec ρ).loan_bor_props.1 (sub.loan ℓ)).2.2.2.2.2.2.2.2.1
        simp only [RegionAbs.containsLoan] at hc
        rw [hEq, hnoIn ρ ℓ, Bool.false_or, List.any_eq_true] at hc
        obtain ⟨_, hw, hcw⟩ := hc; simp only [List.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
        rw [Val.containsLoan_applySubst hinj.1] at hcw
        exact hne ⟨ρ, u, hu, hcw⟩
  refine {
    inj := hinj, var_eq := hvar
    freshSym := fun σ => ?_, freshAbsId := fun a => ?_, freshUnnamed := fun u => hunn u
    disj_var := fun x => ?_, extBorrow := fun ℓ hnf => (hextP ℓ (hmemExt ℓ hnf)).1
    noLoanShr_f_of_borrowMut := fun ℓ hbm => ?_, noLoanMut_f_of_borrowShrRes := fun ℓ hbs => ?_
    noBorrowMut_f := fun ℓ _ => ?_, noBorrowShrRes_f_of_borrowMut := fun ℓ _ => ?_ }
  · rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
    · exact (hsym σ).1 (Or.inl ⟨id, w, hid, hc⟩)
    · rcases List.mem_append.mp hA with hA₀ | hA₁
      · exact (hsym σ).1 (Or.inr ⟨A, hA₀, hc⟩)
      · simp only [mkRegionAbsList, List.mem_map] at hA₁; obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA₁
        obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
        exact absurd (((hsym σ).2).symm.trans (hreb_sym ρ w (sub.sym σ) hw hcw)) (by decide)
  · rintro ⟨A, hA, hEq⟩
    rcases List.mem_append.mp hA with hA₀ | hA₁
    · exact (habs a).1 ⟨A, hA₀, hEq⟩
    · simp only [mkRegionAbsList, List.mem_map] at hA₁; obtain ⟨p, hp, rfl⟩ := hA₁
      exact (habs a).2 p hp hEq
  · by_cases hx : Ω_init (.var x) = none
    · exact Or.inr hx
    · exact Or.inl (hvars_mid x (hdom x hx))
  · by_cases hf : Ω_f.FreshLoan (sub.loan ℓ)
    · exact State.not_containsLoanShr_of_freshLoan hf
    · have hbm' : Ω_init.containsBorrowMut ℓ := hbm ▸ rfl
      have hnoShr := (hextP ℓ (hmemExt ℓ hf)).2.1 hbm'
      rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
      · exact (hloan ℓ).1 (Or.inl ⟨id, w, hid, Val.containsLoan_of_containsLoanShr hc⟩)
      · rcases List.mem_append.mp hA with hA₀ | hA₁
        · exact (hloan ℓ).1 (Or.inr ⟨A, hA₀, RegionAbs.containsLoan_of_containsLoanShr hc⟩)
        · simp only [mkRegionAbsList, List.mem_map] at hA₁; obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA₁
          simp only [RegionAbs.containsLoanShr] at hc
          rw [((hspec ρ).loan_bor_props.1 (sub.loan ℓ)).2.2.2.2.2.2.1, List.any_eq_true] at hc
          obtain ⟨_, hw, hcw⟩ := hc; simp only [List.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
          rw [Val.containsBorrowShrRes_applySubst hinj.1] at hcw
          exact List.any_eq_false.mp (hnoShr ρ) u hu hcw
  · by_cases hf : Ω_f.FreshLoan (sub.loan ℓ)
    · exact State.not_containsLoanMut_of_freshLoan hf
    · have hbs' : Ω_init.containsBorrowShrRes ℓ := hbs ▸ rfl
      have hnoMut := (hextP ℓ (hmemExt ℓ hf)).2.2 hbs'
      rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
      · exact (hloan ℓ).1 (Or.inl ⟨id, w, hid, Val.containsLoan_of_containsLoanMut hc⟩)
      · rcases List.mem_append.mp hA with hA₀ | hA₁
        · exact (hloan ℓ).1 (Or.inr ⟨A, hA₀, RegionAbs.containsLoan_of_containsLoanMut hc⟩)
        · simp only [mkRegionAbsList, List.mem_map] at hA₁; obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA₁
          simp only [RegionAbs.containsLoanMut] at hc
          rw [((hspec ρ).loan_bor_props.1 (sub.loan ℓ)).2.2.2.2.1, List.any_eq_true] at hc
          obtain ⟨_, hw, hcw⟩ := hc; simp only [List.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
          rw [Val.containsBorrowMut_applySubst hinj.1] at hcw
          exact List.any_eq_false.mp (hnoMut ρ) u hu hcw
  · rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
    · exact (hloan ℓ).1 (Or.inl ⟨id, w, hid, Val.containsLoan_of_containsBorrowMut hc⟩)
    · rcases List.mem_append.mp hA with hA₀ | hA₁
      · exact (hloan ℓ).1 (Or.inr ⟨A, hA₀, RegionAbs.containsLoan_of_containsBorrowMut hc⟩)
      · simp only [mkRegionAbsList, List.mem_map] at hA₁; obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA₁
        simp only [RegionAbs.containsBorrowMut] at hc
        rw [((hspec ρ).loan_bor_props.1 (sub.loan ℓ)).1, List.any_eq_true] at hc
        obtain ⟨u, hu, hcu⟩ := hc
        exact List.any_eq_false.mp (hnoIn ρ ℓ) u hu (Val.containsLoan_of_containsBorrowMut hcu)
  · rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
    · exact (hloan ℓ).1 (Or.inl ⟨id, w, hid, containsLoan_of_containsBorrowShrRes_val hc⟩)
    · rcases List.mem_append.mp hA with hA₀ | hA₁
      · exact (hloan ℓ).1 (Or.inr ⟨A, hA₀, RegionAbs.containsLoan_of_containsBorrowShrRes hc⟩)
      · simp only [mkRegionAbsList, List.mem_map] at hA₁; obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA₁
        simp only [RegionAbs.containsBorrowShrRes] at hc
        rw [((hspec ρ).loan_bor_props.1 (sub.loan ℓ)).2.2.1, List.any_eq_true] at hc
        obtain ⟨u, hu, hcu⟩ := hc
        exact List.any_eq_false.mp (hnoIn ρ ℓ) u hu (containsLoan_of_containsBorrowShrRes_val hcu)

private theorem Val.applySubst_congr_loan_sym {s₁ s₂ : IdSubst}
    (hl : s₁.loan = s₂.loan) (hs : s₁.sym = s₂.sym) (v : Val) :
    v.applySubst s₁ = v.applySubst s₂ := by
  induction v with
  | lit _ | bot _ | ignored _ => rfl
  | sym σ τ => simp [Val.applySubst, hs]
  | borrowShr ℓ | borrowRes ℓ | loanMut ℓ _ => simp [Val.applySubst, hl]
  | left v _ ih | right v _ ih => simp [Val.applySubst, ih]
  | borrowMut ℓ v ih | loanShr ℓ v ih => simp [Val.applySubst, hl, ih]
  | pair v₀ v₁ ih₀ ih₁ => simp [Val.applySubst, ih₀, ih₁]

private theorem State.bindVars_set_var_comm {Ω : State} {bs : List (Var × Val)} {x : Var}
    (hx : x ∉ bs.map Prod.fst) (w : Val) :
    (Ω.set (.var x) w).bindVars bs = (Ω.bindVars bs).set (.var x) w := by
  induction bs generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    have hne : Ident.var x ≠ .var y := fun h => hx.1 (Ident.var.inj h)
    simp only [State.bindVars, State.set_comm_ne Ω hne w v]
    exact ih hx.2

private theorem State.bindVars_bindBotVars_comm {Ω : State} {bs : List (Var × Val)} {vars : List (Var × Ty)}
    (hdisj : ∀ y ∈ vars.map Prod.fst, y ∉ bs.map Prod.fst) :
    (Ω.bindBotVars vars).bindVars bs = (Ω.bindVars bs).bindBotVars vars := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, τ⟩
    simp only [State.bindBotVars, List.map_cons, List.mem_cons] at hdisj ⊢
    rw [ih (fun z hz => hdisj z (Or.inr hz)), State.bindVars_set_var_comm (hdisj y (Or.inl rfl))]

private theorem State.bindVars_zip_overwrite {Ω : State} {xs : List Var} {vs₁ vs₂ : List Val}
    (hnodup : xs.Nodup) (h₁ : xs.length = vs₁.length) (h₂ : xs.length = vs₂.length) :
    (Ω.bindVars (xs.zip vs₁)).bindVars (xs.zip vs₂) = Ω.bindVars (xs.zip vs₂) := by
  induction xs generalizing Ω vs₁ vs₂ with
  | nil => rfl
  | cons x xs' ih =>
    cases vs₁ with
    | nil => simp at h₁
    | cons v₁ vs₁' =>
      cases vs₂ with
      | nil => simp at h₂
      | cons v₂ vs₂' =>
        simp only [List.nodup_cons, List.length_cons, Nat.add_right_cancel_iff] at hnodup h₁ h₂
        have hx₁ : x ∉ (xs'.zip vs₁').map Prod.fst := fun hm =>
          let ⟨_, hp, hEq⟩ := List.mem_map.mp hm; hnodup.1 (hEq ▸ (List.of_mem_zip hp).1)
        simp only [List.zip_cons_cons, State.bindVars]
        rw [← State.bindVars_set_var_comm hx₁ v₂, State.set_set_self, ih hnodup.2 h₁ h₂]

private theorem State.bindVars_lookup_of_nodup {Ω : State} {xs : List Var} {vs : List Val}
    (hnodup : xs.Nodup) :
    ∀ p ∈ xs.zip vs, (Ω.bindVars (xs.zip vs)) (.var p.1) = some p.2 := by
  induction xs generalizing Ω vs with
  | nil => intro _ hp; nomatch hp
  | cons x xs' ih =>
    cases vs with
    | nil => intro _ hp; nomatch hp
    | cons v vs' =>
      simp only [List.nodup_cons, List.zip_cons_cons, State.bindVars] at hnodup ⊢
      intro p hp; rcases List.mem_cons.mp hp with rfl | hp_tl
      · have hx : x ∉ (xs'.zip vs').map Prod.fst := fun hm =>
          let ⟨_, hq, hEq⟩ := List.mem_map.mp hm; hnodup.1 (hEq ▸ (List.of_mem_zip hq).1)
        rw [State.bindVars_set_var_comm hx v, State.set_self]
      · exact ih hnodup.2 p hp_tl

private theorem State.lookup_of_ext_some {Ω₁ Ω₂ : State}
    (habs : Ω₂.abs = Ω₁.abs) (henv : ∀ id w, Ω₁ id = some w → Ω₂ id = some w)
    {h : Hole} {w : Val} (hlook : Ω₁.lookup h = some w) :
    Ω₂.lookup h = some w := by
  induction h generalizing w with
  | id i => exact henv i w hlook
  | abs a idx => simp only [State.lookup, State.findAbs?, habs] at hlook ⊢; exact hlook
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook ⊢ <;>
      (split at hlook <;> try contradiction) <;>
      (rename_i hp; rw [ih hp]; exact hlook)

private theorem State.bindVars_apply_of_ne_var {Ω : State} {bs : List (Var × Val)} {id : Ident}
    (hne : ∀ x ∈ bs.map Prod.fst, id ≠ .var x) :
    (Ω.bindVars bs) id = Ω id := by
  induction bs generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, v⟩
    rw [State.bindVars, ih (fun y hy => hne y (List.mem_cons_of_mem _ hy)),
      State.set_ne _ _ (hne x List.mem_cons_self)]

private theorem State.bindBotVars_apply_of_ne_var {Ω : State} {vars : List (Var × Ty)} {id : Ident}
    (hne : ∀ x ∈ vars.map Prod.fst, id ≠ .var x) :
    (Ω.bindBotVars vars) id = Ω id := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    rw [State.bindBotVars, ih (fun y hy => hne y (List.mem_cons_of_mem _ hy)),
      State.set_ne _ _ (hne x List.mem_cons_self)]

private theorem foldr_nat_max_le {ns : List Nat} {n : Nat} (hn : n ∈ ns) :
    n ≤ ns.foldr max 0 := by
  induction ns with
  | nil => nomatch hn
  | cons hd tl ih =>
    exact (List.mem_cons.mp hn).elim (fun hEq => hEq ▸ Nat.le_max_left _ _)
      (fun hm => Nat.le_trans (ih hm) (Nat.le_max_right _ _))

private theorem State.maxAbsId_le_of_subset_abs {Ω₁ Ω₂ : State}
    (hsub : ∀ A ∈ Ω₁.abs, A ∈ Ω₂.abs) :
    Ω₁.maxAbsId ≤ Ω₂.maxAbsId := by
  simp only [State.maxAbsId]
  have hle : ∀ as₀ : List RegionAbs, (∀ A ∈ as₀, A ∈ Ω₂.abs) →
      as₀.foldr (fun A acc => max A.absId acc) 0 ≤ Ω₂.maxAbsId := by
    intro as₀ has₀; induction as₀ with
    | nil => exact Nat.zero_le _
    | cons hd tl ih =>
      exact Nat.max_le.mpr ⟨foldr_abs_maxAbsId_le (has₀ hd List.mem_cons_self),
        ih (fun B hB => has₀ B (List.mem_cons_of_mem _ hB))⟩
  exact hle Ω₁.abs hsub

private theorem map_applySubst_zip_regions (sub : IdSubst) (ids : List AbsId) (regions : List RegionVar)
    (f g : RegionVar → List Val) :
    ((ids.zip regions).map (fun (id, ρ) => ({ absId := id, regions := [ρ], vals := f ρ ++ g ρ } : RegionAbs))).map
      (RegionAbs.applySubst sub) =
    mkRegionAbsList ((ids.map sub.absId).zip regions) (fun ρ => [ρ])
      (fun ρ => (f ρ).map (Val.applySubst sub) ++ (g ρ).map (Val.applySubst sub)) := by
  induction ids generalizing regions with
  | nil => simp [mkRegionAbsList]
  | cons a as ih =>
    cases regions with
    | nil => simp [mkRegionAbsList]
    | cons ρ ρs =>
      simp only [mkRegionAbsList, List.map_cons, List.zip_cons_cons, RegionAbs.applySubst, List.map_append]
      exact congrArg _ (ih ρs)

private theorem State.freshLoan_of_pre_bind {Ω : State} {bs : List (Var × Val)}
    {vars : List (Var × Ty)} {x_ret : Var} {τ_ret : Ty} {ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) (hbs : ∀ v ∈ bs.map Prod.snd, v.containsLoan ℓ = Bool.false) :
    (((Ω.bindVars bs).bindBotVars vars).set (.var x_ret) (.bot τ_ret)).FreshLoan ℓ := by
  rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
  · by_cases hret : id = .var x_ret
    · subst hret; rw [State.set_self] at hid; injection hid with hw; subst hw; simp [Val.containsLoan] at hc
    · rw [State.set_ne _ _ hret] at hid
      rcases State.bindBotVars_some_cases hid with hb | ⟨_, _, _, _, rfl⟩
      · rcases State.bindVars_some_cases hb with hΩ | ⟨_, _, _, hw⟩
        · exact hf (Or.inl ⟨id, w, hΩ, hc⟩)
        · exact Bool.noConfusion ((hbs w hw).symm.trans hc)
      · simp [Val.containsLoan] at hc
  · simp only [State.set, State.abs_bindBotVars, State.abs_bindVars] at hA
    exact hf (Or.inr ⟨A, hA, hc⟩)

private theorem State.freshSym_of_pre_bind {Ω : State} {bs : List (Var × Val)}
    {vars : List (Var × Ty)} {x_ret : Var} {τ_ret : Ty} {σ : SymId}
    (hf : Ω.FreshSym σ) (hbs : ∀ v ∈ bs.map Prod.snd, v.isSymFree = Bool.true) :
    (((Ω.bindVars bs).bindBotVars vars).set (.var x_ret) (.bot τ_ret)).FreshSym σ := by
  rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
  · by_cases hret : id = .var x_ret
    · subst hret; rw [State.set_self] at hid; injection hid with hw; subst hw; simp [Val.containsSym] at hc
    · rw [State.set_ne _ _ hret] at hid
      rcases State.bindBotVars_some_cases hid with hb | ⟨_, _, _, _, rfl⟩
      · rcases State.bindVars_some_cases hb with hΩ | ⟨_, _, _, hw⟩
        · exact hf (Or.inl ⟨id, w, hΩ, hc⟩)
        · exact Bool.noConfusion ((Val.containsSym_eq_false_of_isSymFree (hbs w hw) σ).symm.trans hc)
      · simp [Val.containsSym] at hc
  · simp only [State.set, State.abs_bindBotVars, State.abs_bindVars] at hA
    exact hf (Or.inr ⟨A, hA, hc⟩)

private theorem nat_mul_two_add_even_mod (n k : Nat) : (2 * n + (2 * k + 2)) % 2 = 0 := by omega
private theorem nat_mul_two_add_odd_mod (n k : Nat) : (2 * n + 1 + (2 * k + 2)) % 2 = 1 := by omega

private theorem callSymbolic_phase2_params
    {fd' : FunDecl} {A_ext₀ A_out_params₀ : RegionVar → List Val}
    {paramVals₀ vs_m : List Val} {Ω₂_l Ω_n_mid : State}
    (v_out : Val)
    (hext₀ : InitExternList State.empty (fd'.params.map Prod.snd) A_ext₀)
    (hparams₀ : ProjOutputList State.empty (fd'.params.map Prod.snd) paramVals₀ A_out_params₀)
    (hdisjExt₀ : ∀ ℓ, AbsMap.containsLoan A_ext₀ ℓ →
      (paramVals₀.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMap.containsLoan A_out_params₀ ℓ)
    (hnodupV : (fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst)).Nodup)
    (hΩ₂_l : Ω₂_l.isConcrete)
    (hrel₂ : StateRel Ω₂_l (((Ω_n_mid.bindVars ((fd'.params.map Prod.fst).zip vs_m)).bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy)))
    (hwt : List.Forall₂ (WellTypedArg Ω_n_mid fd'.regions) vs_m (fd'.params.map Prod.snd))
    (hsf_m : ∀ w ∈ vs_m, w.isSymFree = Bool.true)
    (hvars_mid : ∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst), Ω_n_mid (.var x) = none) :
    ∃ (M₀ : Nat) (A_reb A_in_mid : RegionVar → List Val) (As_all : List RegionAbs),
      let B₀ := 2 * M₀ + 2
      let sub₀ := IdSubst.callFrame B₀
      let Ω_base₀ := ((Ω_n_mid.bindVars ((fd'.params.map Prod.fst).zip (paramVals₀.map (Val.applySubst sub₀)))).bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy)
      StateRel Ω₂_l (Ω_base₀.pushAbsList As_all) ∧
      (Ω_base₀.pushAbsList As_all).AllUniqueAbs ∧
      (∀ ρ, ReborrowExtSpec (A_reb ρ) ((A_ext₀ ρ).map (Val.applySubst sub₀)) (A_in_mid ρ) (projInputsBorrows ρ vs_m (fd'.params.map Prod.snd))) ∧
      AbsDelta fd'.regions A_reb (fun ρ => (A_ext₀ ρ).map (Val.applySubst sub₀)) (fun ρ => (A_out_params₀ ρ).map (Val.applySubst sub₀)) As_all ∧
      (∀ ρ w σ, w ∈ A_reb ρ → w.containsSym σ = Bool.true → σ % 2 = 1) ∧
      v_out.maxLoan ≤ M₀ ∧ Ω_n_mid.maxSym ≤ M₀ ∧ Ω_n_mid.maxUnnamed ≤ M₀ ∧
      (∀ ℓ ≥ B₀, Ω_n_mid.FreshLoan ℓ ∧ ∀ v ∈ vs_m, v.containsLoan ℓ = Bool.false) := by
  let xs := fd'.params.map Prod.fst
  let τs := fd'.params.map Prod.snd
  let Ω_pre := ((Ω_n_mid.bindVars (xs.zip vs_m)).bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy)
  have hnodup_rest := (List.nodup_cons.mp hnodupV).2
  have hnodup_x : xs.Nodup := (List.nodup_append.mp hnodup_rest).1
  have hnot_ret_x : fd'.retVar ∉ xs := fun hm => (List.nodup_cons.mp hnodupV).1 (List.mem_append_left _ hm)
  have hdisj_lx : ∀ y ∈ fd'.locals.map Prod.fst, y ∉ xs :=
    fun y hy hm => (List.nodup_append.mp hnodup_rest).2.2 y hm y hy rfl
  have hlen_x : xs.length = vs_m.length := by have := hwt.length_eq; simp [xs] at this ⊢; omega
  have hlen_p : xs.length = paramVals₀.length := by have := hparams₀.closedUnder_props.1; simp [xs] at this ⊢; omega
  have huniq_pre : Ω_pre.AllUniqueAbs :=
    State.AllUniqueAbs.of_stateRel hrel₂ (State.AllUniqueAbs.of_isConcrete hΩ₂_l)
  have hwt_pre : List.Forall₂ (WellTypedArg Ω_pre fd'.regions) vs_m τs := by
    refine hwt.imp (fun {v τ} h => h.mono_lookup (fun _ _ h_loan _ _ hlook => ?_))
    refine State.lookup_of_ext_some (by simp [Ω_pre, State.set]) (fun id w hid => ?_) hlook
    have hne_all : ∀ z ∈ fd'.retVar :: (xs ++ fd'.locals.map Prod.fst), id ≠ .var z := by
      intro z hz hEq; subst hEq; rw [hvars_mid z hz] at hid; cases hid
    rw [State.set_ne _ _ (hne_all _ List.mem_cons_self),
      State.bindBotVars_apply_of_ne_var (fun z hz => hne_all z (List.mem_cons_of_mem _ (List.mem_append_right _ hz))),
      State.bindVars_apply_of_ne_var (fun z hz => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
        exact hne_all p.1 (List.mem_cons_of_mem _ (List.mem_append_left _ (List.of_mem_zip hp).1)))]
    exact hid
  have hlook_pre : ∀ p ∈ xs.zip vs_m, Ω_pre (.var p.1) = some p.2 := by
    intro p hp; have hp_x : p.1 ∈ xs := (List.of_mem_zip hp).1
    rw [State.set_ne _ _ (fun h => by injection h with h'; exact hnot_ret_x (h' ▸ hp_x)),
      State.bindBotVars_apply_of_ne_var (fun z hz h => by injection h with h'; exact hdisj_lx z hz (h' ▸ hp_x))]
    exact State.bindVars_lookup_of_nodup hnodup_x p hp
  let M₀ := max (max Ω_n_mid.maxLoan Ω_n_mid.maxSym)
    (max Ω_n_mid.maxUnnamed (max v_out.maxLoan (vs_m.foldr (fun v m => max v.maxLoan m) 0)))
  let B₀ := 2 * M₀ + 2
  let sub₀ := IdSubst.callFrame B₀
  have hloan_ge : ∀ ℓ ≥ B₀, Ω_n_mid.FreshLoan ℓ ∧ ∀ v ∈ vs_m, v.containsLoan ℓ = Bool.false := by
    intro ℓ hℓ; have hM : M₀ < ℓ := by omega
    have h1 : Ω_n_mid.maxLoan < ℓ := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hM
    refine ⟨State.freshLoan_of_maxLoan_lt h1, fun v hv => Val.containsLoan_false_of_maxLoan_lt ?_⟩
    have hv_le : v.maxLoan ≤ M₀ := Nat.le_trans (foldr_val_maxLoan_le hv)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    omega
  have hfl_pre : ∀ ℓ, Ω_pre.FreshLoan (sub₀.loan ℓ) := fun ℓ =>
    let ⟨hf, hvs⟩ := hloan_ge (sub₀.loan ℓ) (by dsimp [sub₀, IdSubst.callFrame]; omega)
    State.freshLoan_of_pre_bind hf (fun v hv => let ⟨p, hp, hEq⟩ := List.mem_map.mp hv; hEq ▸ hvs p.2 (List.of_mem_zip hp).2)
  have hfs_pre : ∀ σ, Ω_pre.FreshSym (sub₀.sym σ) := by
    intro σ
    have h1 : Ω_n_mid.maxSym < sub₀.sym σ := by
      have : Ω_n_mid.maxSym ≤ M₀ := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      dsimp [sub₀, IdSubst.callFrame]; omega
    exact State.freshSym_of_pre_bind (State.freshSym_of_maxSym_lt h1)
      (fun v hv => let ⟨p, hp, hEq⟩ := List.mem_map.mp hv; hEq ▸ hsf_m p.2 (List.of_mem_zip hp).2)
  obtain ⟨A_reb, A_in_mid, As_all, hrel_fp, hspec₀, hdelta₀, hodd⟩ :=
    StateRel.frame_params_list hlen_x hnodup_x hwt_pre hsf_m hext₀ hparams₀ hlook_pre huniq_pre hdisjExt₀
      (fun ℓ _ => hfl_pre ℓ) (fun ℓ _ => hfl_pre ℓ) (fun σ _ => hfs_pre σ)
      (IdSubst.callFrame_inj B₀) (fun σ => nat_mul_two_add_even_mod σ M₀)
  have hpre_eq : Ω_pre.bindVars (xs.zip (paramVals₀.map (Val.applySubst sub₀))) =
      ((Ω_n_mid.bindVars (xs.zip (paramVals₀.map (Val.applySubst sub₀)))).bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy) := by
    have hnot_ret_bs : fd'.retVar ∉ (xs.zip (paramVals₀.map (Val.applySubst sub₀))).map Prod.fst :=
      fun hm => let ⟨_, hp, hEq⟩ := List.mem_map.mp hm; hnot_ret_x (hEq ▸ (List.of_mem_zip hp).1)
    have hdisj_lbs : ∀ y ∈ fd'.locals.map Prod.fst, y ∉ (xs.zip (paramVals₀.map (Val.applySubst sub₀))).map Prod.fst :=
      fun y hy hm => let ⟨_, hp, hEq⟩ := List.mem_map.mp hm; hdisj_lx y hy (hEq ▸ (List.of_mem_zip hp).1)
    dsimp only [Ω_pre]
    rw [State.bindVars_set_var_comm hnot_ret_bs, State.bindVars_bindBotVars_comm hdisj_lbs,
      State.bindVars_zip_overwrite hnodup_x hlen_x (by simp [hlen_p])]
  rw [hpre_eq] at hrel_fp
  exact ⟨M₀, A_reb, A_in_mid, As_all, StateRel.trans hrel₂ hrel_fp,
    State.AllUniqueAbs.of_stateRel hrel_fp huniq_pre, hspec₀, hdelta₀, hodd,
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _),
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _), hloan_ge⟩

private theorem callSymbolic_phase2
    {fd' : FunDecl} {absIds₀ : List AbsId} {A_ext₀ : RegionVar → List Val}
    {paramVals₀ vs_m : List Val} {Ω_init Ω₂_l Ω_n_mid : State}
    (v_out : Val) (sigAbsIds : List AbsId)
    (hinit : InitSym fd' absIds₀ A_ext₀ paramVals₀ Ω_init)
    (hΩ₂_l : Ω₂_l.isConcrete)
    (hrel₂ : StateRel Ω₂_l (((Ω_n_mid.bindVars ((fd'.params.map Prod.fst).zip vs_m)).bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy)))
    (hwt : List.Forall₂ (WellTypedArg Ω_n_mid fd'.regions) vs_m (fd'.params.map Prod.snd))
    (hsf_m : ∀ w ∈ vs_m, w.isSymFree = Bool.true)
    (hvars_mid : ∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst), Ω_n_mid (.var x) = none) :
    ∃ (B₀ : Nat) (sub : IdSubst) (rebIds : List AbsId) (A_reb A_in_mid : RegionVar → List Val),
      let Ω_f := Ω_n_mid.pushAbsList (mkRegionAbsList (rebIds.zip fd'.regions) (fun _ => []) A_reb)
      StateRel Ω₂_l (Ω_f.union (Ω_init.applySubst sub)) ∧
      CallFrameSubst sub Ω_init Ω_f ∧
      sub.Injective ∧ sub.var = id ∧ sub.loan = (fun ℓ => 2 * ℓ + B₀) ∧
      v_out.maxLoan < B₀ ∧
      (∀ ℓ ≥ B₀, Ω_n_mid.FreshLoan ℓ ∧ ∀ v ∈ vs_m, v.containsLoan ℓ = Bool.false) ∧
      (∀ σ, Ω_n_mid.FreshSym (sub.sym σ) ∧ (sub.sym σ) % 2 = 0) ∧
      (∀ a, Ω_n_mid.FreshAbsId (sub.absId a) ∧ (∀ r ∈ rebIds, r ≠ sub.absId a) ∧ (∀ s ∈ sigAbsIds, s ≠ sub.absId a)) ∧
      (∀ u, Ω_n_mid (.unnamed (sub.unnamed u)) = none) ∧
      rebIds.length = fd'.regions.length ∧ rebIds.Nodup ∧
      (∀ r ∈ rebIds, Ω_n_mid.FreshAbsId r ∧ ∀ s ∈ sigAbsIds, s ≠ r) ∧
      (∀ ρ, ReborrowExtSpec (A_reb ρ) ((A_ext₀ ρ).map (Val.applySubst sub)) (A_in_mid ρ) (projInputsBorrows ρ vs_m (fd'.params.map Prod.snd))) ∧
      (∀ ρ w σ, w ∈ A_reb ρ → w.containsSym σ = Bool.true → σ % 2 = 1) := by
  cases hinit with
  | mk hlenAbs₀ hnodupAbs₀ hext₀ hparams₀ hdisjExt₀ hA_in₀ hnodupV hnodupR =>
    rename_i A_out_params₀ A_in₀
    have hinit' : InitSym fd' absIds₀ A_ext₀ paramVals₀ (fd'.initSymState paramVals₀ A_in₀) :=
      .mk hlenAbs₀ hnodupAbs₀ hext₀ hparams₀ hdisjExt₀ hA_in₀ hnodupV hnodupR
    obtain ⟨M₀, A_reb, A_in_mid, As_all, hrel_fp, huniq_all, hspec₀, hdelta₀, hodd, hvout_le, hsym_le, hunn_le, hloan_ge⟩ :=
      callSymbolic_phase2_params v_out hext₀ hparams₀ hdisjExt₀ hnodupV hΩ₂_l hrel₂ hwt hsf_m hvars_mid
    let B₀ := 2 * M₀ + 2
    let sub₀ := IdSubst.callFrame B₀
    let Ω_base₀ := ((Ω_n_mid.bindVars ((fd'.params.map Prod.fst).zip (paramVals₀.map (Val.applySubst sub₀)))).bindBotVars fd'.locals).set
      (.var fd'.retVar) (.bot fd'.retTy)
    let M_abs := max (max B₀ (Ω_base₀.pushAbsList As_all).maxAbsId) (sigAbsIds.foldr max 0)
    let B_abs := 2 * M_abs + 2
    let sub : IdSubst := { sub₀ with absId := fun a => 2 * a + B_abs }
    have hinj : sub.Injective := {
      loan := (IdSubst.callFrame_inj B₀).loan, sym := (IdSubst.callFrame_inj B₀).sym
      absId := fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)
      unnamed := (IdSubst.callFrame_inj B₀).unnamed, var := fun _ _ h => h }
    have hval_sub : Val.applySubst sub = Val.applySubst (IdSubst.callFrame (2 * M₀ + 2)) :=
      funext (Val.applySubst_congr_loan_sym rfl rfl)
    let Ω_base := ((Ω_n_mid.bindVars ((fd'.params.map Prod.fst).zip (paramVals₀.map (Val.applySubst sub)))).bindBotVars fd'.locals).set
      (.var fd'.retVar) (.bot fd'.retTy)
    rw [← hval_sub] at hrel_fp huniq_all hspec₀ hdelta₀
    have hmax_lt : (Ω_base.pushAbsList As_all).maxAbsId < B_abs := by
      have : (Ω_base.pushAbsList As_all).maxAbsId ≤ M_abs := by
        dsimp [Ω_base, Ω_base₀, sub₀, B₀, M_abs]; rw [hval_sub]
        exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      omega
    have hmid_max_lt : Ω_n_mid.maxAbsId < B_abs :=
      Nat.lt_of_le_of_lt (State.maxAbsId_le_of_subset_abs (fun A hA => by simp [Ω_base, State.pushAbsList, State.set, hA])) hmax_lt
    let rebIds : List AbsId := (List.range fd'.regions.length).map (fun i => 2 * i + 1 + B_abs)
    let rebPs := rebIds.zip fd'.regions
    let inPs := (absIds₀.map sub.absId).zip fd'.regions
    have hlen_reb : rebIds.length = fd'.regions.length := by simp [rebIds]
    have hnodup_reb : rebIds.Nodup := nodup_map_of_injective
      (fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel (Nat.add_right_cancel h))) List.nodup_range
    have hreb_bound : ∀ r ∈ rebIds, B_abs ≤ r ∧ r % 2 = 1 := fun r hr =>
      let ⟨i, _, hEq⟩ := List.mem_map.mp hr; hEq ▸ ⟨by dsimp [B_abs]; omega, nat_mul_two_add_odd_mod i M_abs⟩
    have hin_bound : ∀ a, B_abs ≤ sub.absId a ∧ (sub.absId a) % 2 = 0 :=
      fun a => ⟨by dsimp [sub, B_abs]; omega, nat_mul_two_add_even_mod a M_abs⟩
    have huniq_triple : (((Ω_base.pushAbsList As_all).pushAbsList
        (mkRegionAbsList rebPs (fun _ => []) (fun _ => []))).pushAbsList
        (mkRegionAbsList inPs (fun ρ => [ρ]) (fun _ => []))).AllUniqueAbs := by
      have hmap_mk : ∀ ps regs f, (mkRegionAbsList ps regs f).map RegionAbs.absId = ps.map Prod.fst :=
        fun ps regs f => by simp [mkRegionAbsList, List.map_map]
      change ((((Ω_base.pushAbsList As_all).abs ++ mkRegionAbsList rebPs (fun _ => []) (fun _ => [])) ++
        mkRegionAbsList inPs (fun ρ => [ρ]) (fun _ => [])).map RegionAbs.absId).Nodup
      rw [List.map_append, List.map_append, hmap_mk, hmap_mk, List.map_fst_zip (by simp [rebIds]),
        List.map_fst_zip (by simp [hlenAbs₀]), List.nodup_append, List.nodup_append]
      refine ⟨⟨huniq_all, hnodup_reb, fun x hx y hy hxy => ?_⟩,
        nodup_map_of_injective hinj.absId hnodupAbs₀, fun x hx y hy hxy => ?_⟩
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; subst hxy
        exact absurd (Nat.lt_of_le_of_lt (foldr_abs_maxAbsId_le hA) hmax_lt) (Nat.not_lt.mpr (hreb_bound A.absId hy).1)
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
        rcases List.mem_append.mp hx with hx₀ | hx₁
        · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx₀
          have h1 : (A.absId : Nat) < B_abs := Nat.lt_of_le_of_lt (foldr_abs_maxAbsId_le hA) hmax_lt
          rw [hxy] at h1; exact absurd h1 (Nat.not_lt.mpr (hin_bound a).1)
        · have h1 := (hreb_bound x hx₁).2; rw [hxy] at h1; exact absurd ((hin_bound a).2.symm.trans h1) (by decide)
    have hstep_abs := hdelta₀.absorb (List.map_snd_zip (by simp [rebIds])) (List.map_snd_zip (by simp [hlenAbs₀])) hnodupR huniq_triple
    have hinit_ren : (fd'.renameVars sub.var).initSymState (paramVals₀.map (Val.applySubst sub)) (A_in₀.map (RegionAbs.applySubst sub)) =
        fd'.initSymState (paramVals₀.map (Val.applySubst sub)) (A_in₀.map (RegionAbs.applySubst sub)) := by
      simp [FunDecl.initSymState, FunDecl.renameVars, sub, sub₀, IdSubst.callFrame, List.map_id']
    have hunion_eq : ((Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) A_reb)).pushAbsList
        (mkRegionAbsList inPs (fun ρ => [ρ]) (fun ρ => (A_ext₀ ρ).map (Val.applySubst sub) ++ (A_out_params₀ ρ).map (Val.applySubst sub)))) =
        (Ω_n_mid.pushAbsList (mkRegionAbsList rebPs (fun _ => []) A_reb)).union ((fd'.initSymState paramVals₀ A_in₀).applySubst sub) := by
      rw [FunDecl.initSymState_applySubst hinj, hinit_ren, hA_in₀,
        map_applySubst_zip_regions sub absIds₀ fd'.regions A_ext₀ A_out_params₀, State.union_initSymState]
    rw [hunion_eq] at hstep_abs
    have hsym_mid : ∀ σ, Ω_n_mid.FreshSym (sub.sym σ) ∧ (sub.sym σ) % 2 = 0 := fun σ =>
      ⟨State.freshSym_of_maxSym_lt (by dsimp [sub, sub₀, IdSubst.callFrame, B₀]; omega), nat_mul_two_add_even_mod σ M₀⟩
    have habs_mid : ∀ a, Ω_n_mid.FreshAbsId (sub.absId a) ∧ (∀ r ∈ rebIds, r ≠ sub.absId a) ∧ (∀ s ∈ sigAbsIds, s ≠ sub.absId a) := by
      intro a; refine ⟨State.freshAbsId_of_maxAbsId_lt (by have := (hin_bound a).1; omega),
        fun r hr hEq => by have h1 := (hreb_bound r hr).2; rw [hEq] at h1; exact absurd ((hin_bound a).2.symm.trans h1) (by decide),
        fun s hs hEq => by subst hEq; have := foldr_nat_max_le hs; have : sigAbsIds.foldr max 0 ≤ M_abs := Nat.le_max_right _ _; have := (hin_bound a).1; omega⟩
    have hunn_mid : ∀ u, Ω_n_mid (.unnamed (sub.unnamed u)) = none := fun u =>
      Ω_n_mid.unnamed_eq_none_of_maxUnnamed_lt (by dsimp [sub, sub₀, IdSubst.callFrame, B₀]; omega)
    have hreb_mid : ∀ r ∈ rebIds, Ω_n_mid.FreshAbsId r ∧ ∀ s ∈ sigAbsIds, s ≠ r := fun r hr =>
      ⟨State.freshAbsId_of_maxAbsId_lt (by have := (hreb_bound r hr).1; omega),
        fun s hs hEq => by subst hEq; have := foldr_nat_max_le hs; have : sigAbsIds.foldr max 0 ≤ M_abs := Nat.le_max_right _ _; have := (hreb_bound s hr).1; omega⟩
    have hcall := callFrameSubst_of_reborrow (rebPs := rebPs) hinit' hwt hvars_mid hinj rfl hsym_mid
      (fun a => ⟨(habs_mid a).1, fun p hp => (habs_mid a).2.1 p.1 (List.of_mem_zip hp).1⟩)
      hunn_mid hodd hspec₀ (fun ℓ => hloan_ge (sub.loan ℓ) (by dsimp [sub, sub₀, IdSubst.callFrame, B₀]; omega))
    exact ⟨B₀, sub, rebIds, A_reb, A_in_mid, StateRel.trans hrel_fp hstep_abs, hcall, hinj, rfl, rfl,
      by omega, hloan_ge, hsym_mid, habs_mid, hunn_mid, hlen_reb, hnodup_reb, hreb_mid, hspec₀, hodd⟩

private def Val.projOutLoans : Val → List Loan
  | .pair v₀ v₁ => v₀.projOutLoans ++ v₁.projOutLoans
  | .borrowShr ℓ | .borrowMut ℓ _ => [ℓ]
  | _ => []

private theorem ProjOutput.projOutLoans_props {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (h : ProjOutput Ω τ v A) :
    (∀ ℓ, ℓ ∈ v.projOutLoans ↔ v.containsLoan ℓ = Bool.true) ∧
    v.projOutLoans.Nodup ∧
    (τ.hasBorrows = Bool.false → v.projOutLoans = [] ∧ v.isPlainVal = Bool.true ∧ v.ty = τ ∧ ∀ ρ, A ρ = []) := by
  induction h with
  | symbolic _ _ =>
    exact ⟨fun ℓ => by simp [Val.projOutLoans, Val.containsLoan], List.nodup_nil,
      fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩
  | pair h₀ h₁ hdisj ih₀ ih₁ =>
    refine ⟨fun ℓ => by simp [Val.projOutLoans, Val.containsLoan, ih₀.1, ih₁.1],
      List.nodup_append.mpr ⟨ih₀.2.1, ih₁.2.1, fun x hx y hy hxy => ?_⟩, fun hnb => ?_⟩
    · subst hxy; exact Bool.noConfusion (((hdisj.2 x (Or.inl ((ih₀.1 x).mp hx))).1).symm.trans ((ih₁.1 x).mp hy))
    · simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      obtain ⟨hl₀, hp₀, ht₀, hA₀⟩ := ih₀.2.2 hnb.1; obtain ⟨hl₁, hp₁, ht₁, hA₁⟩ := ih₁.2.2 hnb.2
      exact ⟨by simp [Val.projOutLoans, hl₀, hl₁], by simp [Val.isPlainVal, hp₀, hp₁],
        by simp [Val.ty, ht₀, ht₁], fun ρ => by simp [hA₀ ρ, hA₁ ρ]⟩
  | shared _ _ _ =>
    refine ⟨fun ℓ => ?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun hnb => by simp [Ty.hasBorrows] at hnb⟩
    simp only [Val.projOutLoans, List.mem_singleton, Val.containsLoan]
    exact ⟨fun h => h ▸ beq_self_eq_true _, eq_of_beq⟩
  | «mut» _ _ _ =>
    refine ⟨fun ℓ => ?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun hnb => by simp [Ty.hasBorrows] at hnb⟩
    simp only [Val.projOutLoans, List.mem_singleton, Val.containsLoan, Bool.or_false]
    exact ⟨fun h => h ▸ beq_self_eq_true _, eq_of_beq⟩

private theorem ProjOutput.projOutLoans_length_eq {Ω₀ Ω₁ : State} {τ : Ty} {v₀ v₁ : Val} {A₀ A₁ : RegionVar → List Val}
    (h₀ : ProjOutput Ω₀ τ v₀ A₀) (h₁ : ProjOutput Ω₁ τ v₁ A₁) :
    v₀.projOutLoans.length = v₁.projOutLoans.length := by
  induction h₀ generalizing v₁ A₁ with
  | symbolic hnoBor _ => rw [(h₁.projOutLoans_props.2.2 hnoBor).1]; rfl
  | pair h₀a h₀b _ iha ihb =>
    cases h₁ with
    | symbolic hnoBor _ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
      simp [Val.projOutLoans, (h₀a.projOutLoans_props.2.2 hnoBor.1).1, (h₀b.projOutLoans_props.2.2 hnoBor.2).1]
    | pair h₁a h₁b _ => simp [Val.projOutLoans, iha h₁a, ihb h₁b]
  | shared _ _ _ => cases h₁ with | symbolic hnoBor _ => simp [Ty.hasBorrows] at hnoBor | shared _ _ _ => rfl
  | «mut» _ _ _ => cases h₁ with | symbolic hnoBor _ => simp [Ty.hasBorrows] at hnoBor | «mut» _ _ _ => rfl

private def overrideLoans (base : Loan → Loan) : List (Loan × Loan) → Loan → Loan
  | [], ℓ => base ℓ
  | (x, y) :: rest, ℓ => if ℓ == x then y else overrideLoans base rest ℓ

private theorem overrideLoans_props (base : Loan → Loan) {xs ys : List Loan}
    (hlen : xs.length = ys.length) (hnodupX : xs.Nodup) (hnodupY : ys.Nodup)
    (hbase : Function.Injective base) (hfresh : ∀ y ∈ ys, ∀ x, base x ≠ y) :
    (∀ p ∈ xs.zip ys, overrideLoans base (xs.zip ys) p.1 = p.2) ∧
    (∀ ℓ, ℓ ∉ xs → overrideLoans base (xs.zip ys) ℓ = base ℓ) ∧
    (∀ ℓ, (∃ y ∈ ys, overrideLoans base (xs.zip ys) ℓ = y) ∨ overrideLoans base (xs.zip ys) ℓ = base ℓ) ∧
    Function.Injective (overrideLoans base (xs.zip ys)) := by
  induction xs generalizing ys with
  | nil => exact ⟨(fun _ h => nomatch h), fun _ _ => rfl, fun _ => Or.inr rfl, hbase⟩
  | cons x xs' ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys' =>
      obtain ⟨hx_not, hnodX'⟩ := List.nodup_cons.mp hnodupX; obtain ⟨hy_not, hnodY'⟩ := List.nodup_cons.mp hnodupY
      obtain ⟨ih1, ih2, ih3, ih_inj⟩ := ih (Nat.succ.inj hlen) hnodX' hnodY'
        (fun y' hy' => hfresh y' (List.mem_cons_of_mem _ hy'))
      refine ⟨fun p hp => ?_, fun ℓ hℓ => ?_, fun ℓ => ?_, fun a b hab => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | htl
        · simp [overrideLoans]
        · have hp1 : p.1 ≠ x := fun hEq => hx_not (hEq ▸ (List.of_mem_zip htl).1)
          simp [overrideLoans, beq_false_of_ne hp1, ih1 p htl]
      · simp only [List.mem_cons, not_or] at hℓ; simp [overrideLoans, beq_false_of_ne hℓ.1, ih2 ℓ hℓ.2]
      · by_cases hEq : ℓ = x
        · subst hEq; exact Or.inl ⟨y, List.mem_cons_self, by simp [overrideLoans]⟩
        · simp only [List.zip_cons_cons, overrideLoans, beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
          exact (ih3 ℓ).elim (fun ⟨y', hy', hE⟩ => Or.inl ⟨y', List.mem_cons_of_mem _ hy', hE⟩) Or.inr
      · by_cases hax : a = x
        · subst hax; by_cases hbx : b = a
          · exact hbx.symm
          · simp only [List.zip_cons_cons, overrideLoans, beq_self_eq_true, beq_false_of_ne hbx, ↓reduceIte, Bool.false_eq_true] at hab
            exact (ih3 b).elim (fun ⟨y', hy', hE⟩ => absurd (hab.trans hE ▸ hy') hy_not)
              (fun hE => absurd (hab.trans hE).symm (hfresh y List.mem_cons_self b))
        · by_cases hbx : b = x
          · subst hbx
            simp only [List.zip_cons_cons, overrideLoans, beq_self_eq_true, beq_false_of_ne hax, ↓reduceIte, Bool.false_eq_true] at hab
            exact (ih3 a).elim (fun ⟨y', hy', hE⟩ => absurd (hab.symm.trans hE ▸ hy') hy_not)
              (fun hE => absurd (hab.symm.trans hE).symm (hfresh y List.mem_cons_self a))
          · simp only [List.zip_cons_cons, overrideLoans, beq_false_of_ne hax, beq_false_of_ne hbx, Bool.false_eq_true, ↓reduceIte] at hab
            exact ih_inj hab

private theorem Val.applySubst_congr_on_loans {s₁ s₂ : IdSubst} {v : Val}
    (hsym : s₁.sym = s₂.sym)
    (hloan : ∀ ℓ, v.containsLoan ℓ = Bool.true → s₁.loan ℓ = s₂.loan ℓ) :
    v.applySubst s₁ = v.applySubst s₂ := by
  induction v with
  | lit _ | bot _ | ignored _ => rfl
  | sym σ τ => simp [Val.applySubst, hsym]
  | left u _ ih | right u _ ih => simp [Val.applySubst, ih hloan]
  | pair a b iha ihb =>
    simp [Val.applySubst, iha (fun ℓ h => hloan ℓ (by simp [Val.containsLoan, h])),
      ihb (fun ℓ h => hloan ℓ (by simp [Val.containsLoan, h]))]
  | loanMut ℓ _ | borrowShr ℓ | borrowRes ℓ =>
    simp [Val.applySubst, hloan ℓ (by simp [Val.containsLoan])]
  | borrowMut ℓ u ih | loanShr ℓ u ih =>
    simp [Val.applySubst, hloan ℓ (by simp [Val.containsLoan]),
      ih (fun ℓ' h => hloan ℓ' (by simp [Val.containsLoan, h]))]

private theorem State.applySubst_congr_on_loans {s₁ s₂ : IdSubst} {Ω : State}
    (hinj₁ : s₁.Injective) (hsym : s₁.sym = s₂.sym) (habs : s₁.absId = s₂.absId)
    (hunn : s₁.unnamed = s₂.unnamed) (hvar : s₁.var = s₂.var)
    (hloan : ∀ ℓ, ¬ Ω.FreshLoan ℓ → s₁.loan ℓ = s₂.loan ℓ) :
    Ω.applySubst s₁ = Ω.applySubst s₂ := by
  have hid : s₁.applyIdent = s₂.applyIdent := by funext i; cases i <;> simp [IdSubst.applyIdent, hvar, hunn]
  apply State.ext
  · intro id'
    change (Iris.Std.PartialMap.get? (M := StateF) _ id') = (Iris.Std.PartialMap.get? (M := StateF) _ id')
    simp only [State.applySubst, Iris.Std.LawfulPartialMap.get?_map, hid]
    cases hget : Iris.Std.PartialMap.get? (M := StateF) (Iris.Std.FiniteMap.kmap (M := StateF) (M' := StateF) s₂.applyIdent Ω.env) id' with
    | none => rfl
    | some v =>
      rw [← hid] at hget
      obtain ⟨i, _, hi⟩ := get?_kmap_of_some hinj₁.applyIdent hget
      exact congrArg some (Val.applySubst_congr_on_loans hsym (fun ℓ hc => hloan ℓ (fun hf => hf (Or.inl ⟨i, v, hi, hc⟩))))
  · simp only [State.applySubst_abs]; apply List.map_congr_left; intro A hA
    cases A; simp only [RegionAbs.applySubst, habs, RegionAbs.mk.injEq, true_and]
    apply List.map_congr_left; intro v hv
    exact Val.applySubst_congr_on_loans hsym (fun ℓ hc => hloan ℓ (fun hf => hf (Or.inr ⟨_, hA, List.any_eq_true.mpr ⟨v, hv, hc⟩⟩)))

private theorem ProjOutput.valCoarsen_of_plain {Ω : State} {τ : Ty} {v v_m : Val} {A : RegionVar → List Val}
    (h : ProjOutput Ω τ v A) (hnoBor : τ.hasBorrows = Bool.false)
    (hplain : v_m.isPlainVal = Bool.true) (hsf : v_m.isSymFree = Bool.true) (hty : v_m.ty = τ) :
    ValCoarsen v_m v := by
  induction h generalizing v_m with
  | symbolic _ _ => exact .toSym hplain hsf (by rw [← v_m.sizeof_ty, hty]) hty
  | pair h₀ h₁ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
    cases v_m with
    | pair a b =>
      simp only [Val.isPlainVal, Val.isSymFree, Bool.and_eq_true, Val.ty, Ty.pair.injEq] at hplain hsf hty
      exact .pair (ih₀ hnoBor.1 hplain.1 hsf.1 hty.1) (ih₁ hnoBor.2 hplain.2 hsf.2 hty.2)
    | lit l => cases l <;> simp [Val.ty] at hty
    | left _ _ | right _ _ => simp [Val.ty] at hty
    | sym _ _ => simp [Val.isSymFree] at hsf
    | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
      simp [Val.isPlainVal] at hplain
  | shared _ _ _ | «mut» _ _ _ => simp [Ty.hasBorrows] at hnoBor

private theorem zip_append_eq {α β : Type _} {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (hlen : xs₁.length = ys₁.length) :
    (xs₁ ++ xs₂).zip (ys₁ ++ ys₂) = xs₁.zip ys₁ ++ xs₂.zip ys₂ := by
  induction xs₁ generalizing ys₁ with
  | nil => cases ys₁ <;> simp at hlen ⊢
  | cons x xs' ih =>
    cases ys₁ with
    | nil => simp at hlen
    | cons y ys' => simp [ih (Nat.succ.inj hlen)]

private theorem forall₂_split_append_right {α β : Type _} {R : α → β → Prop} {xs : List α} {ys₁ ys₂ : List β}
    (h : List.Forall₂ R xs (ys₁ ++ ys₂)) :
    ∃ xs₁ xs₂, xs = xs₁ ++ xs₂ ∧ List.Forall₂ R xs₁ ys₁ ∧ List.Forall₂ R xs₂ ys₂ := by
  induction ys₁ generalizing xs with
  | nil => exact ⟨[], xs, rfl, .nil, h⟩
  | cons y ys' ih =>
    cases h with
    | cons hr htl =>
      obtain ⟨xs₁, xs₂, rfl, h₁, h₂⟩ := ih htl
      exact ⟨_ :: xs₁, xs₂, rfl, .cons hr h₁, h₂⟩

private theorem ProjOutput.coarsen_transfer {Ω₀ Ω₁ : State} {τ : Ty} {v₀ v₁ : Val}
    {A₀ A₁ : RegionVar → List Val} {sub : IdSubst}
    (h₀ : ProjOutput Ω₀ τ v₀ A₀) (h₁ : ProjOutput Ω₁ τ v₁ A₁)
    (hmap : ∀ p ∈ v₀.projOutLoans.zip v₁.projOutLoans, sub.loan p.1 = p.2) :
    (∀ {v_m}, ValCoarsen v_m (v₀.applySubst sub) → ValCoarsen v_m v₁) ∧
    (∀ ρ ws_m, List.Forall₂ ValCoarsen ws_m ((A₀ ρ).map (Val.applySubst sub)) → List.Forall₂ ValCoarsen ws_m (A₁ ρ)) := by
  induction h₀ generalizing v₁ A₁ with
  | symbolic hnoBor _ =>
    refine ⟨fun hvc => ?_, fun ρ _ hf => by rw [(h₁.projOutLoans_props.2.2 hnoBor).2.2.2 ρ]; exact hf⟩
    cases hvc with
    | toSym hp hsf _ ht => exact h₁.valCoarsen_of_plain hnoBor hp hsf ht
  | @pair τ₀ τ₁ _ _ _ _ h₀a h₀b _ iha ihb =>
    cases h₁ with
    | symbolic hnoBor _ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
      obtain ⟨_, hp_a, ht_a, hA_a⟩ := h₀a.projOutLoans_props.2.2 hnoBor.1
      obtain ⟨_, hp_b, ht_b, hA_b⟩ := h₀b.projOutLoans_props.2.2 hnoBor.2
      refine ⟨fun {v_m} hvc => ?_, fun ρ _ hf => by dsimp only at hf; rw [hA_a ρ, hA_b ρ] at hf; exact hf⟩
      have hp_m : v_m.isPlainVal = Bool.true := hvc.isPlainVal_eq.trans (by simp [Val.applySubst, Val.isPlainVal, hp_a, hp_b])
      have ht_m : v_m.ty = .pair τ₀ τ₁ := hvc.ty_eq.trans (by simp [Val.applySubst, Val.ty, ht_a, ht_b])
      exact .toSym hp_m hvc.isSymFree_left (by rw [← v_m.sizeof_ty, ht_m]) ht_m
    | pair h₁a h₁b _ =>
      rw [Val.projOutLoans, Val.projOutLoans, zip_append_eq (h₀a.projOutLoans_length_eq h₁a)] at hmap
      obtain ⟨va_ih, Aa_ih⟩ := iha h₁a (fun p hp => hmap p (List.mem_append_left _ hp))
      obtain ⟨vb_ih, Ab_ih⟩ := ihb h₁b (fun p hp => hmap p (List.mem_append_right _ hp))
      refine ⟨fun hvc => ?_, fun ρ _ hf => ?_⟩
      · cases hvc with | pair ha hb => exact .pair (va_ih ha) (vb_ih hb)
      · dsimp only at hf ⊢; rw [List.map_append] at hf
        obtain ⟨ws₁, ws₂, rfl, hf₁, hf₂⟩ := forall₂_split_append_right hf
        exact (Aa_ih ρ ws₁ hf₁).append (Ab_ih ρ ws₂ hf₂)
  | shared _ _ _ =>
    cases h₁ with
    | symbolic hnb _ => simp [Ty.hasBorrows] at hnb
    | shared _ _ _ =>
      have hl : sub.loan _ = _ := hmap (_, _) List.mem_cons_self
      refine ⟨fun hvc => by simpa [Val.applySubst, hl] using hvc, fun ρ' _ hf => ?_⟩
      dsimp only at hf ⊢; split at hf <;> rename_i hρ <;> simp only [hρ, ↓reduceIte, Bool.false_eq_true] at hf ⊢
      · cases hf with
        | cons hw hnil =>
          cases hnil; simp only [Val.applySubst, hl] at hw
          cases hw with | loanShr _ hu => cases hu with | toSym hp hsf hs ht => exact .cons (.loanShr _ (.toSym hp hsf hs ht)) .nil
      · exact hf
  | «mut» _ _ _ =>
    cases h₁ with
    | symbolic hnb _ => simp [Ty.hasBorrows] at hnb
    | «mut» _ _ _ =>
      have hl : sub.loan _ = _ := hmap (_, _) List.mem_cons_self
      refine ⟨fun hvc => ?_, fun ρ' _ hf => ?_⟩
      · simp only [Val.applySubst, hl] at hvc
        cases hvc with | borrowMut _ hu => cases hu with | toSym hp hsf hs ht => exact .borrowMut _ (.toSym hp hsf hs ht)
      · dsimp only at hf ⊢; split at hf <;> rename_i hρ <;> simp only [hρ, ↓reduceIte, Bool.false_eq_true] at hf ⊢
        · simpa [Val.applySubst, hl] using hf
        · exact hf

private theorem exists_ret_frame_subst
    {fd' : FunDecl} {absIds₀ rebIds : List AbsId} {A_ext₀ A_reb A_in_mid A_out_ret₀ A_out : RegionVar → List Val}
    {paramVals₀ vs_m : List Val} {Ω_init Ω' Ω_n_mid Ω_n : State} {v_out₀ v_out : Val}
    {B₀ : Nat} {sub : IdSubst}
    (hinit : InitSym fd' absIds₀ A_ext₀ paramVals₀ Ω_init)
    (hret₀ : ProjOutput Ω_init fd'.retTy v_out₀ A_out_ret₀)
    (hret' : ProjOutput Ω' fd'.retTy v_out₀ A_out_ret₀)
    (hout : ProjOutput Ω_n fd'.retTy v_out A_out)
    (hfreshLoan_iff : ∀ ℓ, Ω_n_mid.FreshLoan ℓ ↔ Ω_n.FreshLoan ℓ)
    (hwt : List.Forall₂ (WellTypedArg Ω_n_mid fd'.regions) vs_m (fd'.params.map Prod.snd))
    (hdisjOut_m : ∀ v ∈ vs_m, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false)
    (hvars_mid : ∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst), Ω_n_mid (.var x) = none)
    (hinj : sub.Injective) (hvar : sub.var = id) (hloan_sub : sub.loan = (fun ℓ => 2 * ℓ + B₀))
    (hvout_lt : v_out.maxLoan < B₀)
    (hloan_ge : ∀ ℓ ≥ B₀, Ω_n_mid.FreshLoan ℓ ∧ ∀ v ∈ vs_m, v.containsLoan ℓ = Bool.false)
    (hsym_mid : ∀ σ, Ω_n_mid.FreshSym (sub.sym σ) ∧ (sub.sym σ) % 2 = 0)
    (habs_reb : ∀ a, Ω_n_mid.FreshAbsId (sub.absId a) ∧ ∀ r ∈ rebIds, r ≠ sub.absId a)
    (hunn_mid : ∀ u, Ω_n_mid (.unnamed (sub.unnamed u)) = none)
    (hspec₀ : ∀ ρ, ReborrowExtSpec (A_reb ρ) ((A_ext₀ ρ).map (Val.applySubst sub))
      (A_in_mid ρ) (projInputsBorrows ρ vs_m (fd'.params.map Prod.snd)))
    (hodd : ∀ ρ w σ, w ∈ A_reb ρ → w.containsSym σ = Bool.true → σ % 2 = 1) :
    ∃ sub_ret : IdSubst,
      sub_ret.Injective ∧
      sub_ret.sym = sub.sym ∧ sub_ret.absId = sub.absId ∧ sub_ret.unnamed = sub.unnamed ∧ sub_ret.var = id ∧
      CallFrameSubst sub_ret Ω_init (Ω_n_mid.pushAbsList (mkRegionAbsList (rebIds.zip fd'.regions) (fun _ => []) A_reb)) ∧
      Ω'.applySubst sub_ret = Ω'.applySubst sub ∧
      (∀ ρ, (A_ext₀ ρ).map (Val.applySubst sub_ret) = (A_ext₀ ρ).map (Val.applySubst sub)) ∧
      (∀ ℓ, (v_out₀.applySubst sub_ret).containsLoan ℓ = Bool.true → (ℓ : Nat) < B₀ ∧ Ω_n_mid.FreshLoan ℓ) ∧
      (∀ {v_m}, ValCoarsen v_m (v_out₀.applySubst sub_ret) → ValCoarsen v_m v_out) ∧
      (∀ ρ ws_m, List.Forall₂ ValCoarsen ws_m ((A_out_ret₀ ρ).map (Val.applySubst sub_ret)) → List.Forall₂ ValCoarsen ws_m (A_out ρ)) := by
  have hlen := hret₀.projOutLoans_length_eq hout
  have hy_lt : ∀ y ∈ v_out.projOutLoans, (y : Nat) < B₀ := fun y hy =>
    Classical.byContradiction (fun hge => Bool.noConfusion
      ((Val.containsLoan_false_of_maxLoan_lt (Nat.lt_of_lt_of_le hvout_lt (Nat.not_lt.mp hge))).symm.trans
        ((hout.projOutLoans_props.1 y).mp hy)))
  have hfresh_ov : ∀ y ∈ v_out.projOutLoans, ∀ x, sub.loan x ≠ y := fun y hy x hEq =>
    absurd (Nat.lt_of_le_of_lt (by rw [hloan_sub]; exact Nat.le_add_left B₀ (2 * x)) (hEq ▸ hy_lt y hy)) (Nat.lt_irrefl B₀)
  obtain ⟨hov_mem, hov_not, hov_cases, hov_inj⟩ :=
    overrideLoans_props sub.loan hlen hret₀.projOutLoans_props.2.1 hout.projOutLoans_props.2.1 hinj.loan hfresh_ov
  let sub_ret : IdSubst := { sub with loan := overrideLoans sub.loan (v_out₀.projOutLoans.zip v_out.projOutLoans) }
  have hinj_ret : sub_ret.Injective := { hinj with loan := hov_inj }
  have hloan_ret : ∀ ℓ, Ω_n_mid.FreshLoan (sub_ret.loan ℓ) ∧ ∀ v ∈ vs_m, v.containsLoan (sub_ret.loan ℓ) = Bool.false := by
    intro ℓ; dsimp only [sub_ret]; rcases hov_cases ℓ with ⟨y, hy, hEq⟩ | hEq
    · rw [hEq]; have hyc := (hout.projOutLoans_props.1 y).mp hy
      exact ⟨(hfreshLoan_iff y).mpr (hout.ext_props.1 y hyc), fun v hv => hdisjOut_m v hv y hyc⟩
    · rw [hEq]; exact hloan_ge (sub.loan ℓ) (by rw [hloan_sub]; exact Nat.le_add_left B₀ (2 * ℓ))
  have hext_eq : ∀ ρ, (A_ext₀ ρ).map (Val.applySubst sub_ret) = (A_ext₀ ρ).map (Val.applySubst sub) := fun ρ =>
    List.map_congr_left (fun w hw => Val.applySubst_congr_on_loans rfl (fun ℓ hc =>
      hov_not ℓ (fun hm => hret₀.ext_props.1 ℓ ((hret₀.projOutLoans_props.1 ℓ).mp hm)
        ((hinit.extBorrow_props hwt).2 ℓ ⟨ρ, w, hw, hc⟩).1.containsLoan)))
  have hcall_ret := callFrameSubst_of_reborrow (rebPs := rebIds.zip fd'.regions) hinit hwt hvars_mid
    hinj_ret hvar hsym_mid (fun a => ⟨(habs_reb a).1, fun p hp => (habs_reb a).2 p.1 (List.of_mem_zip hp).1⟩)
    hunn_mid hodd (fun ρ => by rw [hext_eq ρ]; exact hspec₀ ρ) hloan_ret
  have hΩ'_eq : Ω'.applySubst sub_ret = Ω'.applySubst sub :=
    State.applySubst_congr_on_loans hinj_ret rfl rfl rfl rfl
      (fun ℓ hnf => hov_not ℓ (fun hm => hnf (hret'.ext_props.1 ℓ ((hret₀.projOutLoans_props.1 ℓ).mp hm))))
  have hvout_loans : ∀ ℓ, (v_out₀.applySubst sub_ret).containsLoan ℓ = Bool.true → (ℓ : Nat) < B₀ ∧ Ω_n_mid.FreshLoan ℓ := by
    intro ℓ hc
    obtain ⟨ℓ₀, rfl, hc₀⟩ := Val.containsLoan_of_applySubst hc
    obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp ((hret₀.projOutLoans_props.1 ℓ₀).mpr hc₀)
    have hltY : idx < v_out.projOutLoans.length := by omega
    have hmemZ : (v_out₀.projOutLoans[idx], v_out.projOutLoans[idx]) ∈ v_out₀.projOutLoans.zip v_out.projOutLoans :=
      List.mem_iff_getElem.mpr ⟨idx, by simp; omega, by simp⟩
    have hEq : sub_ret.loan ℓ₀ = v_out.projOutLoans[idx] := by simpa [sub_ret, hget] using hov_mem _ hmemZ
    exact ⟨hEq ▸ hy_lt _ (List.getElem_mem hltY), (hloan_ret ℓ₀).1⟩
  obtain ⟨htr_v, htr_A⟩ := hret₀.coarsen_transfer hout (sub := sub_ret) hov_mem
  exact ⟨sub_ret, hinj_ret, rfl, rfl, rfl, hvar, hcall_ret, hΩ'_eq, hext_eq, hvout_loans, htr_v, htr_A⟩

private theorem merge_post_call_ext_props
    {B₀ : Nat} {sub : IdSubst} {A_ext₀ A_reb A_in_mid in_bor out_ret : RegionVar → List Val}
    {Ω₀ Ω_rem : State} {ρ : RegionVar} {ρs' : List RegionVar} {rs' ins' : List AbsId} {As_done : List RegionAbs}
    (hloan_ext : AbsMapLoanProps A_ext₀)
    (hinj_loan : Function.Injective sub.loan)
    (hloan_sub : ∀ ℓ, B₀ ≤ (sub.loan ℓ : Nat))
    (hspec : ∀ ρ, ReborrowExtSpec (A_reb ρ) ((A_ext₀ ρ).map (Val.applySubst sub)) (A_in_mid ρ) (in_bor ρ))
    (hin_lt : ∀ ρ ℓ, B₀ ≤ (ℓ : Nat) → (in_bor ρ).any (·.containsLoan ℓ) = Bool.false)
    (hout_lt : ∀ ρ ℓ, B₀ ≤ (ℓ : Nat) → (out_ret ρ).any (·.containsLoan ℓ) = Bool.false)
    (hρ_not : ρ ∉ ρs')
    (hΩ₀_lt : ∀ ℓ, B₀ ≤ (ℓ : Nat) → Ω₀.FreshLoan ℓ)
    (hdone_lt : ∀ ℓ, B₀ ≤ (ℓ : Nat) → ∀ B ∈ As_done, B.containsLoan ℓ = Bool.false)
    (henv_rem : ∀ id, Ω_rem id = Ω₀ id)
    (habs_rem : Ω_rem.abs = Ω₀.abs ++ mkRegionAbsList (rs'.zip ρs') (fun _ => []) A_reb ++
      (mkRegionAbsList (ins'.zip ρs') (fun ρ' => [ρ']) (fun ρ' => out_ret ρ' ++ (A_ext₀ ρ').map (Val.applySubst sub)) ++ As_done))
    {ℓ : Loan} (hcon : ((A_ext₀ ρ).map (Val.applySubst sub)).any (·.containsLoan ℓ) = Bool.true) :
    B₀ ≤ (ℓ : Nat) ∧ Ω_rem.FreshLoan ℓ ∧
    (in_bor ρ).any (·.containsLoan ℓ) = Bool.false ∧ (out_ret ρ).any (·.containsLoan ℓ) = Bool.false ∧
    ((A_ext₀ ρ).map (Val.applySubst sub)).countP (·.containsLoan ℓ) ≤ 1 := by
  obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcon; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
  obtain ⟨ℓ₀, rfl, hcu⟩ := Val.containsLoan_of_applySubst hcw
  have hge : B₀ ≤ (sub.loan ℓ₀ : Nat) := hloan_sub ℓ₀
  have hcnt : ((A_ext₀ ρ).map (Val.applySubst sub)).countP (·.containsLoan (sub.loan ℓ₀)) ≤ 1 := by
    have hEqC : ((A_ext₀ ρ).map (Val.applySubst sub)).countP (·.containsLoan (sub.loan ℓ₀)) =
        (A_ext₀ ρ).countP (·.containsLoan ℓ₀) := by
      simp [List.countP_map, Function.comp_def, Val.containsLoan_applySubst hinj_loan]
    exact hEqC ▸ hloan_ext.2.1 ℓ₀ ρ
  refine ⟨hge, ?_, hin_lt ρ _ hge, hout_lt ρ _ hge, hcnt⟩
  rintro (⟨id, z, hid, hcz⟩ | ⟨B, hB, hcB⟩)
  · exact hΩ₀_lt _ hge (Or.inl ⟨id, z, henv_rem id ▸ hid, hcz⟩)
  · rw [habs_rem] at hB
    rcases List.mem_append.mp hB with hB₁ | hB₂
    · rcases List.mem_append.mp hB₁ with hB₀ | hBr
      · exact hΩ₀_lt _ hge (Or.inr ⟨B, hB₀, hcB⟩)
      · simp only [mkRegionAbsList, List.mem_map] at hBr; obtain ⟨⟨_, ρ'⟩, hzp, rfl⟩ := hBr
        have hneR : ρ ≠ ρ' := fun hE => hρ_not (hE ▸ (List.of_mem_zip hzp).2)
        have hdisjE : ((A_ext₀ ρ').map (Val.applySubst sub)).any (·.containsLoan (sub.loan ℓ₀)) = Bool.false := by
          rw [List.any_map]; simp only [Function.comp_def, Val.containsLoan_applySubst hinj_loan]
          exact hloan_ext.2.2 ℓ₀ ρ ρ' hneR (List.any_eq_true.mpr ⟨u, hu, hcu⟩)
        simp only [RegionAbs.containsLoan] at hcB
        rw [((hspec ρ').loan_bor_props.1 _).2.2.2.2.2.2.2.2.1, hin_lt ρ' _ hge, hdisjE] at hcB; cases hcB
    · rcases List.mem_append.mp hB₂ with hBi | hBd
      · simp only [mkRegionAbsList, List.mem_map] at hBi; obtain ⟨⟨_, ρ'⟩, hzp, rfl⟩ := hBi
        have hneR : ρ ≠ ρ' := fun hE => hρ_not (hE ▸ (List.of_mem_zip hzp).2)
        have hdisjE : ((A_ext₀ ρ').map (Val.applySubst sub)).any (·.containsLoan (sub.loan ℓ₀)) = Bool.false := by
          rw [List.any_map]; simp only [Function.comp_def, Val.containsLoan_applySubst hinj_loan]
          exact hloan_ext.2.2 ℓ₀ ρ ρ' hneR (List.any_eq_true.mpr ⟨u, hu, hcu⟩)
        simp only [RegionAbs.containsLoan, List.any_append, hout_lt ρ' _ hge, hdisjE] at hcB; cases hcB
      · exact Bool.noConfusion ((hdone_lt _ hge B hBd).symm.trans hcB)

private theorem StateRel.merge_post_call_regions
    {B₀ : Nat} {sub : IdSubst} {A_ext₀ A_reb A_in_mid in_bor out_ret : RegionVar → List Val}
    (hloan_ext : AbsMapLoanProps A_ext₀)
    (hinj_loan : Function.Injective sub.loan)
    (hloan_sub : ∀ ℓ, B₀ ≤ (sub.loan ℓ : Nat))
    (hspec : ∀ ρ, ReborrowExtSpec (A_reb ρ) ((A_ext₀ ρ).map (Val.applySubst sub)) (A_in_mid ρ) (in_bor ρ))
    (hin_lt : ∀ ρ ℓ, B₀ ≤ (ℓ : Nat) → (in_bor ρ).any (·.containsLoan ℓ) = Bool.false)
    (hout_lt : ∀ ρ ℓ, B₀ ≤ (ℓ : Nat) → (out_ret ρ).any (·.containsLoan ℓ) = Bool.false)
    {ρs : List RegionVar} {rs ins sigs : List AbsId} (Ω₀ : State) (As_done : List RegionAbs)
    (hnodupR : ρs.Nodup) (hlen_r : rs.length = ρs.length) (hlen_i : ins.length = ρs.length) (hlen_s : sigs.length = ρs.length)
    (hΩ₀_lt : ∀ ℓ, B₀ ≤ (ℓ : Nat) → Ω₀.FreshLoan ℓ)
    (hdone_lt : ∀ ℓ, B₀ ≤ (ℓ : Nat) → ∀ B ∈ As_done, B.containsLoan ℓ = Bool.false)
    (huniq_all : ((((Ω₀.pushAbsList (mkRegionAbsList (rs.zip ρs) (fun _ => []) A_reb)).pushAbsList
      (mkRegionAbsList (ins.zip ρs) (fun ρ => [ρ]) (fun ρ => out_ret ρ ++ (A_ext₀ ρ).map (Val.applySubst sub)))).pushAbsList
      As_done).pushAbsList (mkRegionAbsList (sigs.zip ρs) (fun ρ => [ρ]) (fun ρ => in_bor ρ ++ out_ret ρ))).AllUniqueAbs) :
    StateRel
      (((Ω₀.pushAbsList (mkRegionAbsList (rs.zip ρs) (fun _ => []) A_reb)).pushAbsList
        (mkRegionAbsList (ins.zip ρs) (fun ρ => [ρ]) (fun ρ => out_ret ρ ++ (A_ext₀ ρ).map (Val.applySubst sub)))).pushAbsList As_done)
      ((Ω₀.pushAbsList As_done).pushAbsList (mkRegionAbsList (sigs.zip ρs) (fun ρ => [ρ]) (fun ρ => in_bor ρ ++ out_ret ρ))) := by
  induction ρs generalizing rs ins sigs As_done with
  | nil => simp [mkRegionAbsList, State.pushAbsList]; exact StateRel.refl _
  | cons ρ ρs' ih =>
    cases rs with | nil => simp at hlen_r | cons r rs' =>
    cases ins with | nil => simp at hlen_i | cons a ins' =>
    cases sigs with | nil => simp at hlen_s | cons s sigs' =>
    obtain ⟨hρ_not, hnodupR'⟩ := List.nodup_cons.mp hnodupR
    let ext_sub := fun ρ' => (A_ext₀ ρ').map (Val.applySubst sub)
    let A_r : RegionAbs := { absId := r, regions := [], vals := A_reb ρ }
    let A_a : RegionAbs := { absId := a, regions := [ρ], vals := out_ret ρ ++ ext_sub ρ }
    let A_s : RegionAbs := { absId := s, regions := [ρ], vals := in_bor ρ ++ out_ret ρ }
    let as_reb' := mkRegionAbsList (rs'.zip ρs') (fun _ => []) A_reb
    let as_in' := mkRegionAbsList (ins'.zip ρs') (fun ρ' => [ρ']) (fun ρ' => out_ret ρ' ++ ext_sub ρ')
    let as_sig' := mkRegionAbsList (sigs'.zip ρs') (fun ρ' => [ρ']) (fun ρ' => in_bor ρ' ++ out_ret ρ')
    let Ω_cur := (((Ω₀.pushAbsList (A_r :: as_reb')).pushAbsList (A_a :: as_in')).pushAbsList As_done)
    have hnod5 : ((Ω_cur.abs ++ (A_s :: as_sig')).map RegionAbs.absId).Nodup := huniq_all
    have huniq_cur : Ω_cur.AllUniqueAbs := (List.nodup_append.mp (by rw [List.map_append] at hnod5; exact hnod5)).1
    have hfresh_s_cur : Ω_cur.FreshAbsId s := fun ⟨B, hB, hEq⟩ =>
      (List.nodup_append.mp (by rw [List.map_append] at hnod5; exact hnod5)).2.2 B.absId (List.mem_map_of_mem hB) s List.mem_cons_self hEq
    have hsplit_r := State.findAbs?_of_nodup_split huniq_cur (pre := Ω₀.abs) (A := A_r) (suf := as_reb' ++ (A_a :: as_in') ++ As_done)
      (by simp [Ω_cur, State.pushAbsList, List.append_assoc])
    have hsplit_a := State.findAbs?_of_nodup_split huniq_cur (pre := Ω₀.abs ++ (A_r :: as_reb')) (A := A_a) (suf := as_in' ++ As_done)
      (by simp [Ω_cur, State.pushAbsList, List.append_assoc])
    have hsplit_a2 := State.findAbs?_of_nodup_split (huniq_cur.removeAbs r) (pre := Ω₀.abs ++ as_reb') (A := A_a) (suf := as_in' ++ As_done)
      (by rw [hsplit_r.2]; simp [List.append_assoc])
    have hne_ra : r ≠ a := fun hEq => by
      subst hEq; have h := huniq_cur
      simp only [State.AllUniqueAbs, Ω_cur, State.pushAbsList, A_r, A_a, List.append_assoc, List.map_append, List.map_cons] at h
      exact (List.nodup_cons.mp ((List.nodup_append.mp h).2.1)).1 (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self))
    have hext_props := fun ℓ hcon => merge_post_call_ext_props (Ω_rem := (Ω_cur.removeAbs r).removeAbs a)
      hloan_ext hinj_loan hloan_sub hspec hin_lt hout_lt hρ_not hΩ₀_lt hdone_lt (fun _ => rfl) hsplit_a2.2 (ℓ := ℓ) hcon
    have hfresh_s_rem : ((Ω_cur.removeAbs r).removeAbs a).FreshAbsId s :=
      fun ⟨B, hB, hEq⟩ => hfresh_s_cur ⟨B, (List.mem_filter.mp (List.mem_filter.mp hB).1).1, hEq⟩
    have hstep := (hspec ρ).mergeAndClearToSig (A_reb := A_r) (A_final := A_a) s (out_ret ρ)
      hsplit_r.1 hsplit_a.1 (huniq_cur.uniqueAbsAt r) (huniq_cur.uniqueAbsAt a) hne_ra rfl rfl hfresh_s_rem
      (fun ℓ hbs hnot => ?_) (fun ℓ hlm _ => ?_) (fun ℓ v hls => ?_)
    · dsimp only at hstep; rw [State.updateAbsVals_pushAbs_self _ _ hfresh_s_rem] at hstep
      have htarget_eq : ((Ω_cur.removeAbs r).removeAbs a).pushAbs
          { absId := s, regions := A_r.regions ++ A_a.regions, vals := in_bor ρ ++ out_ret ρ } =
          (((Ω₀.pushAbsList as_reb').pushAbsList as_in').pushAbsList (As_done ++ [A_s])) :=
        State.ext (fun _ => rfl) (by simp [State.pushAbs, State.pushAbsList, hsplit_a2.2, A_r, A_a, A_s, List.append_assoc])
      rw [htarget_eq] at hstep
      have hdone'_lt : ∀ ℓ, B₀ ≤ (ℓ : Nat) → ∀ B ∈ As_done ++ [A_s], B.containsLoan ℓ = Bool.false := by
        intro ℓ hge B hB; rcases List.mem_append.mp hB with hBd | hBs
        · exact hdone_lt ℓ hge B hBd
        · simp only [List.mem_singleton] at hBs; subst hBs; simp [A_s, RegionAbs.containsLoan, List.any_append, hin_lt ρ ℓ hge, hout_lt ρ ℓ hge]
      have huniq_next : ((((Ω₀.pushAbsList as_reb').pushAbsList as_in').pushAbsList (As_done ++ [A_s])).pushAbsList as_sig').AllUniqueAbs := by
        have hsub : (Ω₀.abs ++ (as_reb' ++ (as_in' ++ (As_done ++ (A_s :: as_sig'))))).Sublist
            (Ω₀.abs ++ ((A_r :: as_reb') ++ ((A_a :: as_in') ++ (As_done ++ (A_s :: as_sig'))))) :=
          List.Sublist.append_left ((List.sublist_cons_self A_r as_reb').append
            ((List.sublist_cons_self A_a as_in').append (List.Sublist.refl _))) Ω₀.abs
        have hnod' := (hsub.map RegionAbs.absId).nodup (by simpa [Ω_cur, State.pushAbsList, List.append_assoc] using hnod5)
        simpa [State.AllUniqueAbs, State.pushAbsList, List.append_assoc] using hnod'
      have hstep_tl := ih (As_done ++ [A_s]) hnodupR' (Nat.succ.inj hlen_r) (Nat.succ.inj hlen_i) (Nat.succ.inj hlen_s) hdone'_lt huniq_next
      have hend_eq : ((Ω₀.pushAbsList (As_done ++ [A_s])).pushAbsList as_sig') = ((Ω₀.pushAbsList As_done).pushAbsList (A_s :: as_sig')) :=
        State.ext (fun _ => rfl) (by simp [State.pushAbsList, List.append_assoc])
      exact StateRel.trans hstep (hend_eq ▸ hstep_tl)
    · simp only [A_a, RegionAbs.containsBorrowShrRes, List.any_append, Bool.or_eq_true, Bool.or_eq_false_iff] at hbs hnot
      exact hbs.elim (fun hbo => absurd hbo (by simp [hnot.2])) (fun hbe => let ⟨w, hw, hcw⟩ := List.any_eq_true.mp hbe
        State.not_containsLoanShr_of_freshLoan (hext_props ℓ (List.any_eq_true.mpr ⟨w, hw, containsLoan_of_containsBorrowShrRes_val hcw⟩)).2.1)
    · simp only [A_r, RegionAbs.containsLoanMut] at hlm; rw [((hspec ρ).loan_bor_props.1 ℓ).2.2.2.2.1] at hlm
      obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hlm; have hcl := Val.containsLoan_of_containsBorrowMut hcw
      obtain ⟨_, hf_rem, hin_f, hout_f, hcnt_e⟩ := hext_props ℓ (List.any_eq_true.mpr ⟨w, hw, hcl⟩)
      have hnbs : (ext_sub ρ).any (·.containsBorrowShrRes ℓ) = Bool.false := List.any_eq_false.mpr (fun z hz hcz => by
        have hzw := eq_of_mem_of_countP_le_one hcnt_e hz hw (containsLoan_of_containsBorrowShrRes_val hcz) hcl
        subst hzw
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        rcases hloan_ext.1 ρ u hu with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Val.applySubst, Val.containsBorrowShrRes, Val.containsBorrowMut] at hcz hcw)
      refine ⟨hf_rem, ?_⟩; simp only [RegionAbs.containsLoan, List.any_append, hout_f, Bool.or_false]
      rw [((hspec ρ).loan_bor_props.1 ℓ).2.2.2.2.2.2.2.2.2.1, hin_f, hnbs]; rfl
    · obtain ⟨_, hf_rem, hin_f, hout_f, hcnt_e⟩ :=
        hext_props ℓ (List.any_eq_true.mpr ⟨.borrowShr ℓ, (hspec ρ).loan_bor_props.2 ℓ v hls, by simp [Val.containsLoan]⟩)
      have hcnt_out : (out_ret ρ).countP (·.containsLoan ℓ) = 0 := List.countP_eq_zero.mpr (fun u hu => by simp [List.any_eq_false.mp hout_f u hu])
      have hcnt_in : (in_bor ρ).countP (·.containsLoan ℓ) = 0 := List.countP_eq_zero.mpr (fun u hu => by simp [List.any_eq_false.mp hin_f u hu])
      have hle := ((hspec ρ).loan_bor_props.1 ℓ).2.2.2.2.2.2.2.2.2.2
      refine ⟨hf_rem, ?_⟩; rw [List.countP_append, hcnt_out]; omega

private theorem nodup_map_ite_one_sum_le {α : Type _} [BEq α] [LawfulBEq α]
    {xs : List α} (hnod : xs.Nodup) (x₀ : α) :
    (xs.map (fun x => if x == x₀ then 1 else 0)).sum ≤ 1 := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    obtain ⟨hnot, hnod'⟩ := List.nodup_cons.mp hnod
    simp only [List.map_cons, List.sum_cons]
    by_cases h : hd = x₀
    · subst h
      have hz : (tl.map (fun x => if x == hd then 1 else 0)).sum = 0 :=
        list_sum_eq_zero_iff.mpr (fun _ hm => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
          have hne : x ≠ hd := fun hE => hnot (hE ▸ hx)
          simp [beq_false_of_ne hne])
      simp [hz]
    · have := ih hnod'; simp [beq_false_of_ne h]; omega

private theorem ProjOutput.sym_count_bound {Ω : State} {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val}
    (hout : ProjOutput Ω τ v_out A_out) {regions : List RegionVar} (hnodupR : regions.Nodup) (σ : SymId) :
    (v_out.countSym σ = 0 ∧ ∀ ρ, ((A_out ρ).map (Val.countSym σ)).sum = 0) ∨
    (Ω.FreshSym σ ∧ v_out.countSym σ + (regions.map (fun ρ => ((A_out ρ).map (Val.countSym σ)).sum)).sum ≤ 1) := by
  have hz_reg : (regions.map (fun _ => 0)).sum = 0 := list_sum_eq_zero_iff.mpr (by simp)
  induction hout with
  | @symbolic _ σ₀ _ hfresh =>
    by_cases h : σ = σ₀
    · subst h; exact Or.inr ⟨hfresh, by simp [Val.countSym, hz_reg]⟩
    · exact Or.inl ⟨by simp [Val.countSym, beq_false_of_ne h], fun _ => rfl⟩
  | @shared ρ₀ τ₀ σ₀ ℓ₀ _ hfresh _ =>
    by_cases h : σ = σ₀
    · subst h; refine Or.inr ⟨hfresh, ?_⟩
      have hmap : regions.map (fun ρ => (((if ρ == ρ₀ then [Val.loanShr ℓ₀ (.sym σ τ₀)] else []).map (Val.countSym σ))).sum) =
          regions.map (fun ρ => if ρ == ρ₀ then 1 else 0) :=
        List.map_congr_left (fun ρ _ => by split <;> simp [Val.countSym])
      rw [hmap]; simpa [Val.countSym] using nodup_map_ite_one_sum_le hnodupR ρ₀
    · exact Or.inl ⟨rfl, fun ρ => by dsimp only; split <;> simp [Val.countSym, beq_false_of_ne h]⟩
  | @«mut» ρ₀ τ₀ σ₀ ℓ₀ _ hfresh _ =>
    have hz : ∀ ρ, (((if ρ == ρ₀ then [Val.loanMut ℓ₀ τ₀] else []).map (Val.countSym σ))).sum = 0 :=
      fun ρ => by split <;> rfl
    have hmap : regions.map (fun ρ => (((if ρ == ρ₀ then [Val.loanMut ℓ₀ τ₀] else []).map (Val.countSym σ))).sum) =
        regions.map (fun _ => 0) := List.map_congr_left (fun ρ _ => hz ρ)
    by_cases h : σ = σ₀
    · subst h; refine Or.inr ⟨hfresh, ?_⟩; rw [hmap, hz_reg]; simp [Val.countSym]
    · exact Or.inl ⟨by simp [Val.countSym, beq_false_of_ne h], hz⟩
  | @pair _ _ v₀ v₁ A₀ A₁ _ _ hdisj ih₀ ih₁ =>
    by_cases hcon₀ : v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ
    · obtain ⟨hv₁, hA₁⟩ := hdisj.1 σ hcon₀
      have hv₁z : v₁.countSym σ = 0 := (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v₁).mp hv₁
      have hA₁z : ∀ ρ, ((A₁ ρ).map (Val.countSym σ)).sum = 0 := fun ρ => list_sum_eq_zero_iff.mpr
        (fun _ hm => let ⟨w, hw, hEq⟩ := List.mem_map.mp hm
          hEq ▸ (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ w).mp
            (Bool.eq_false_iff.mpr (fun hc => hA₁ ⟨ρ, w, hw, hc⟩)))
      simpa [Val.countSym, List.map_append, List.sum_append, hv₁z, hA₁z] using ih₀
    · rw [not_or] at hcon₀
      have hv₀z : v₀.countSym σ = 0 := (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v₀).mp
        (Bool.eq_false_iff.mpr hcon₀.1)
      have hA₀z : ∀ ρ, ((A₀ ρ).map (Val.countSym σ)).sum = 0 := fun ρ => list_sum_eq_zero_iff.mpr
        (fun _ hm => let ⟨w, hw, hEq⟩ := List.mem_map.mp hm
          hEq ▸ (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ w).mp
            (Bool.eq_false_iff.mpr (fun hc => hcon₀.2 ⟨ρ, w, hw, hc⟩)))
      simpa [Val.countSym, List.map_append, List.sum_append, hv₀z, hA₀z] using ih₁

private theorem GlobalSymUnique.of_instSig_post
    {Ω_n_mid Ω_n : State} {regions : List RegionVar} {paramTys : List Ty} {vs_m : List Val}
    {retVar : Var} {retTy : Ty} {sigAbsIds : List AbsId} {A_in A_out : RegionVar → List Val}
    {As : List RegionAbs} {v_out : Val}
    (hg_n : GlobalSymUnique Ω_n)
    (hret_none : Ω_n (.var retVar) = none)
    (hnodupR : regions.Nodup)
    (hAs_eq : As = (sigAbsIds.zip regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ }))
    (hlen : sigAbsIds.length = regions.length)
    (hwt_m : List.Forall₂ (WellTypedArg Ω_n_mid regions) vs_m paramTys)
    (hin_m : ∀ ρ ∈ regions, ProjInputs ρ vs_m paramTys (A_in ρ))
    (hout : ProjOutput Ω_n retTy v_out A_out) :
    GlobalSymUnique ((Ω_n.pushAbsList As).set (.var retVar) v_out) := by
  let Ω_t := (Ω_n.pushAbsList As).set (.var retVar) v_out
  change GlobalSymUnique Ω_t
  intro σ
  have hid_eq : ∀ id, Ω_t.idTotalSymCount id σ =
      if id = .var retVar then v_out.countSym σ else Ω_n.idTotalSymCount id σ := by
    intro id; by_cases h : id = .var retVar
    · subst h; simp [Ω_t, State.idTotalSymCount]
    · simp only [h, ↓reduceIte, Ω_t, State.idTotalSymCount, State.set_ne _ _ h]; rfl
  have hAs_sum : (As.map (RegionAbs.countSym σ)).sum =
      (regions.map (fun ρ => ((A_out ρ).map (Val.countSym σ)).sum)).sum := by
    subst hAs_eq
    have hcongr : ((sigAbsIds.zip regions).map (fun (id, ρ) =>
        ({ absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ } : RegionAbs))).map
          (RegionAbs.countSym σ) =
        ((sigAbsIds.zip regions).map Prod.snd).map (fun ρ => ((A_out ρ).map (Val.countSym σ)).sum) := by
      simp only [List.map_map]; refine List.map_congr_left (fun ⟨_, ρ⟩ hp => ?_)
      have hin_z : (((A_in ρ).flatMap Val.flattenProjInput).map (Val.countSym σ)).sum = 0 := by
        rw [ProjInputs.flatMap_flattenProjInput_eq hwt_m (hin_m ρ (List.of_mem_zip hp).2)]
        exact list_sum_eq_zero_iff.mpr (fun _ hm => let ⟨w, hw, hEq⟩ := List.mem_map.mp hm
          hEq ▸ (projInputsBorrows_val_props hw).1 σ)
      simp [RegionAbs.countSym, List.map_append, List.sum_append, hin_z]
    rw [hcongr, List.map_snd_zip (by omega)]
  have habs_eq : Ω_t.absCountSym σ = Ω_n.absCountSym σ + (regions.map (fun ρ => ((A_out ρ).map (Val.countSym σ)).sum)).sum := by
    simp [Ω_t, State.absCountSym, State.set, State.pushAbsList, List.map_append, List.sum_append, hAs_sum]
  rcases hout.sym_count_bound hnodupR σ with ⟨hvz, hAz⟩ | ⟨hf, hle⟩
  · have hid_all : ∀ id, Ω_t.idTotalSymCount id σ = Ω_n.idTotalSymCount id σ := by
      intro id; rw [hid_eq]; split
      · rename_i h; subst h; simp [hvz, State.idTotalSymCount, hret_none]
      · rfl
    have habs_all : Ω_t.absCountSym σ = Ω_n.absCountSym σ := by
      rw [habs_eq, list_sum_eq_zero_iff.mpr (fun _ hm => let ⟨ρ, _, hEq⟩ := List.mem_map.mp hm; hEq ▸ hAz ρ)]; omega
    simpa [hid_all, habs_all] using hg_n σ
  · obtain ⟨hid_z, habs_z⟩ := (State.freshSym_iff_total_counts_zero Ω_n σ).mp hf
    rw [habs_z, Nat.zero_add] at habs_eq
    refine ⟨fun id => ?_, fun id₁ id₂ hne => ?_, by omega, fun id => ?_⟩
    · rw [hid_eq]; split
      · omega
      · simp [hid_z]
    · rw [hid_eq, hid_eq]; by_cases h₁ : id₁ = .var retVar
      · right; have h₂ : id₂ ≠ .var retVar := fun hE => hne (h₁.trans hE.symm); simp [h₂, hid_z]
      · left; simp [h₁, hid_z]
    · rw [hid_eq]; split
      · by_cases hv0 : v_out.countSym σ = 0
        · exact Or.inl hv0
        · exact Or.inr (by omega)
      · exact Or.inl (hid_z id)

private theorem ValCoarsen.trans {v₁ v₂ v₃ : Val}
    (h₁₂ : ValCoarsen v₁ v₂) (h₂₃ : ValCoarsen v₂ v₃) : ValCoarsen v₁ v₃ := by
  induction h₂₃ generalizing v₁ with
  | toSym hp₂ _ _ ht₂ =>
    have hp₁ := h₁₂.isPlainVal_eq.trans hp₂
    have ht₁ := h₁₂.ty_eq.trans ht₂
    exact .toSym hp₁ h₁₂.isSymFree_left (by rw [← v₁.sizeof_ty, ht₁]) ht₁
  | lit _ => cases h₁₂; exact .lit _
  | bot _ => cases h₁₂; exact .bot _
  | ignored _ => cases h₁₂; exact .ignored _
  | loanMut _ _ => cases h₁₂; exact .loanMut _ _
  | borrowShr _ => cases h₁₂; exact .borrowShr _
  | borrowRes _ => cases h₁₂; exact .borrowRes _
  | left _ _ ih => cases h₁₂ with | left _ h₁ => exact .left _ (ih h₁)
  | right _ _ ih => cases h₁₂ with | right _ h₁ => exact .right _ (ih h₁)
  | pair _ _ iha ihb => cases h₁₂ with | pair ha hb => exact .pair (iha ha) (ihb hb)
  | borrowMut _ _ ih => cases h₁₂ with | borrowMut _ h₁ => exact .borrowMut _ (ih h₁)
  | loanShr _ _ ih => cases h₁₂ with | loanShr _ h₁ => exact .loanShr _ (ih h₁)

private theorem forall₂_valCoarsen_trans {xs ys zs : List Val}
    (h₁ : List.Forall₂ ValCoarsen xs ys) (h₂ : List.Forall₂ ValCoarsen ys zs) :
    List.Forall₂ ValCoarsen xs zs := by
  induction h₁ generalizing zs with
  | nil => cases h₂; exact .nil
  | cons hx _ ih => cases h₂ with | cons hy htl => exact .cons (hx.trans hy) (ih htl)

private theorem StateRel.coarsen_post_call
    {Ω₄_l Ω_n_mid Ω_n : State} {regions : List RegionVar} {paramTys : List Ty} {vs_m : List Val}
    {retVar : Var} {v_ret v_out : Val} {sigAbsIds : List AbsId}
    {out_ret A_in A_out : RegionVar → List Val} {As : List RegionAbs}
    (hΩ₄_l : Ω₄_l.isConcrete)
    (hrel_m : StateRel Ω₄_l ((Ω_n_mid.set (.var retVar) v_ret).pushAbsList
      (mkRegionAbsList (sigAbsIds.zip regions) (fun ρ => [ρ])
        (fun ρ => projInputsBorrows ρ vs_m paramTys ++ out_ret ρ))))
    (hc_n : StateCoarsen Ω_n_mid Ω_n)
    (hwt_m : List.Forall₂ (WellTypedArg Ω_n_mid regions) vs_m paramTys)
    (hin_m : ∀ ρ ∈ regions, ProjInputs ρ vs_m paramTys (A_in ρ))
    (hAs_eq : As = (sigAbsIds.zip regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ }))
    (htr_v : ∀ {v_m}, ValCoarsen v_m v_ret → ValCoarsen v_m v_out)
    (htr_A : ∀ ρ ws_m, List.Forall₂ ValCoarsen ws_m (out_ret ρ) → List.Forall₂ ValCoarsen ws_m (A_out ρ))
    (hg_t : GlobalSymUnique ((Ω_n.pushAbsList As).set (.var retVar) v_out)) :
    StateRel Ω₄_l ((Ω_n.pushAbsList As).set (.var retVar) v_out) := by
  obtain ⟨Ω₄_mid, hrel₄_mid, hc₄⟩ := hrel_m.factor_stateCoarsen (StateCoarsen.refl_of_isConcrete hΩ₄_l)
  have hu₄_mid := State.AllUniqueAbs.of_stateRel hrel₄_mid (State.AllUniqueAbs.of_isConcrete hΩ₄_l)
  refine StateRel.trans hrel₄_mid (StateRel.of_stateCoarsen ⟨fun id => ?_, ?_⟩ hu₄_mid hg_t)
  · by_cases h : id = .var retVar
    · subst h
      have henv := hc₄.env_rel (.var retVar)
      change OptValCoarsen (Ω₄_mid (.var retVar)) ((Ω_n_mid.set (.var retVar) v_ret) (.var retVar)) at henv
      rw [State.set_self] at henv
      change OptValCoarsen (Ω₄_mid (.var retVar)) (((Ω_n.pushAbsList As).set (.var retVar) v_out) (.var retVar))
      rw [State.set_self]
      cases hm : Ω₄_mid (.var retVar) with
      | none => rw [hm] at henv; cases henv
      | some u_m => rw [hm] at henv; exact htr_v henv
    · have henv₁ := hc₄.env_rel id
      change OptValCoarsen (Ω₄_mid id) ((Ω_n_mid.set (.var retVar) v_ret) id) at henv₁
      rw [State.set_ne _ _ h] at henv₁
      have henv₂ := hc_n.env_rel id
      change OptValCoarsen (Ω₄_mid id) (((Ω_n.pushAbsList As).set (.var retVar) v_out) id)
      rw [State.set_ne _ _ h]; change OptValCoarsen (Ω₄_mid id) (Ω_n id)
      cases hm₁ : Ω₄_mid id <;> cases hm₂ : Ω_n_mid id <;> cases hn : Ω_n id <;>
        simp_all only [OptValCoarsen]
      exact henv₁.trans henv₂
  · obtain ⟨abs₁, abs₂, habs_eq, habs₁, habs₂⟩ := forall₂_split_append_right hc₄.abs_rel
    rw [habs_eq]; refine List.Forall₂.append ?_ ?_
    · have htr_abs : ∀ {xs ys zs : List RegionAbs},
          List.Forall₂ AbsCoarsen xs ys → List.Forall₂ AbsCoarsen ys zs → List.Forall₂ AbsCoarsen xs zs := by
        intro xs ys zs h₁ h₂; induction h₁ generalizing zs with
        | nil => cases h₂; exact .nil
        | cons ha _ ih => cases h₂ with | cons hb htl =>
          exact .cons ⟨ha.absId_eq.trans hb.absId_eq, ha.regions_eq.trans hb.regions_eq,
            forall₂_valCoarsen_trans ha.vals_rel hb.vals_rel⟩ (ih htl)
      exact htr_abs habs₁ hc_n.abs_rel
    · subst hAs_eq
      have hps : ∀ (ps : List (AbsId × RegionVar)) (bs : List RegionAbs),
          (∀ p ∈ ps, p.2 ∈ regions) →
          List.Forall₂ AbsCoarsen bs (mkRegionAbsList ps (fun ρ => [ρ]) (fun ρ => projInputsBorrows ρ vs_m paramTys ++ out_ret ρ)) →
          List.Forall₂ AbsCoarsen bs (ps.map (fun (id, ρ) =>
            { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ })) := by
        intro ps bs hmem hrel; induction ps generalizing bs with
        | nil => cases hrel; exact .nil
        | cons p ps' ih =>
          rcases p with ⟨id, ρ⟩; cases hrel with | @cons B _ _ _ hB htl =>
          obtain ⟨ws₁, ws₂, hvals_B, hws₁, hws₂⟩ := forall₂_split_append_right hB.vals_rel
          have hin_eq : projInputsBorrows ρ vs_m paramTys = (A_in ρ).flatMap Val.flattenProjInput :=
            (ProjInputs.flatMap_flattenProjInput_eq hwt_m (hin_m ρ (hmem _ List.mem_cons_self))).symm
          exact .cons ⟨hB.absId_eq, hB.regions_eq, hvals_B ▸ List.Forall₂.append (hin_eq ▸ hws₁) (htr_A ρ ws₂ hws₂)⟩
            (ih _ (fun q hq => hmem q (List.mem_cons_of_mem _ hq)) htl)
      exact hps _ _ (fun _ hp => (List.of_mem_zip hp).2) habs₂

private theorem post_call_allUniqueAbs
    {Ω_n_mid Ω₀ : State} {regions : List RegionVar} {rebIds absIds₀ sigAbsIds : List AbsId}
    {sub : IdSubst} {f₁ g₁ f₂ g₂ f₃ g₃}
    (habs₀ : Ω₀.abs = Ω_n_mid.abs) (hu_mid : Ω_n_mid.AllUniqueAbs)
    (hlen_r : rebIds.length = regions.length) (hnodup_reb : rebIds.Nodup)
    (hreb_mid : ∀ r ∈ rebIds, Ω_n_mid.FreshAbsId r ∧ ∀ s ∈ sigAbsIds, s ≠ r)
    (hlen_i : absIds₀.length = regions.length) (hnodup_i : absIds₀.Nodup)
    (hinj_abs : Function.Injective sub.absId)
    (habs_mid : ∀ a, Ω_n_mid.FreshAbsId (sub.absId a) ∧ (∀ r ∈ rebIds, r ≠ sub.absId a) ∧ (∀ s ∈ sigAbsIds, s ≠ sub.absId a))
    (hlen_s : sigAbsIds.length = regions.length) (hnodup_sig : sigAbsIds.Nodup)
    (hfresh_sig : ∀ s ∈ sigAbsIds, Ω_n_mid.FreshAbsId s) :
    ((((Ω₀.pushAbsList (mkRegionAbsList (rebIds.zip regions) f₁ g₁)).pushAbsList
      (mkRegionAbsList ((absIds₀.map sub.absId).zip regions) f₂ g₂)).pushAbsList []).pushAbsList
      (mkRegionAbsList (sigAbsIds.zip regions) f₃ g₃)).AllUniqueAbs := by
  have hmk : ∀ ps rgs fn, (mkRegionAbsList ps rgs fn).map RegionAbs.absId = ps.map Prod.fst :=
    fun _ _ _ => by simp [mkRegionAbsList, List.map_map]
  change (((((Ω₀.abs ++ mkRegionAbsList (rebIds.zip regions) f₁ g₁) ++
    mkRegionAbsList ((absIds₀.map sub.absId).zip regions) f₂ g₂) ++ []) ++
    mkRegionAbsList (sigAbsIds.zip regions) f₃ g₃).map RegionAbs.absId).Nodup
  rw [List.append_nil, habs₀, List.map_append, List.map_append, List.map_append,
    hmk, hmk, hmk, List.map_fst_zip (by omega), List.map_fst_zip (by simp [hlen_i]),
    List.map_fst_zip (by omega), List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨hu_mid, hnodup_reb, fun x hx y hy hxy => ?_⟩,
    nodup_map_of_injective hinj_abs hnodup_i, fun x hx y hy hxy => ?_⟩,
    hnodup_sig, fun x hx y hy hxy => ?_⟩
  · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx; exact (hreb_mid y hy).1 ⟨B, hB, hxy⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with hx₀ | hx₁
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx₀; exact (habs_mid a).1 ⟨B, hB, hxy⟩
    · exact (habs_mid a).2.1 x hx₁ hxy
  · rcases List.mem_append.mp hx with hx₀₁ | hx₂
    · rcases List.mem_append.mp hx₀₁ with hx₀ | hx₁
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx₀; exact hfresh_sig y hy ⟨B, hB, hxy⟩
      · exact (hreb_mid x hx₁).2 y hy hxy.symm
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx₂; exact (habs_mid a).2.2 y hy hxy.symm

private theorem post_call_loan_bounds
    {B₀ : Nat} {sub_ret : IdSubst} {Ω_init Ω_n_mid : State} {retVar : Var} {retTy : Ty}
    {v_out₀ : Val} {A_out_ret₀ : RegionVar → List Val} {vs_m : List Val} (paramTys : List Ty)
    (hinj_loan : Function.Injective sub_ret.loan)
    (hret₀ : ProjOutput Ω_init retTy v_out₀ A_out_ret₀)
    (hvout_loans : ∀ ℓ, (v_out₀.applySubst sub_ret).containsLoan ℓ = Bool.true → (ℓ : Nat) < B₀ ∧ Ω_n_mid.FreshLoan ℓ)
    (hloan_ge : ∀ ℓ ≥ B₀, Ω_n_mid.FreshLoan ℓ ∧ ∀ v ∈ vs_m, v.containsLoan ℓ = Bool.false) :
    (∀ ρ ℓ, B₀ ≤ (ℓ : Nat) → (projInputsBorrows ρ vs_m paramTys).any (·.containsLoan ℓ) = Bool.false) ∧
    (∀ ρ ℓ, B₀ ≤ (ℓ : Nat) → ((A_out_ret₀ ρ).map (Val.applySubst sub_ret)).any (·.containsLoan ℓ) = Bool.false) ∧
    (∀ ℓ, B₀ ≤ (ℓ : Nat) → (Ω_n_mid.set (.var retVar) (v_out₀.applySubst sub_ret)).FreshLoan ℓ) := by
  refine ⟨fun ρ ℓ hge => List.any_eq_false.mpr (fun w hw hcw => ?_),
    fun ρ ℓ hge => List.any_eq_false.mpr (fun w hw hcw => ?_), ?_⟩
  · obtain ⟨v, hv, hcv⟩ := (projInputsBorrows_val_props hw).2.2.2.2 ℓ hcw
    exact Bool.noConfusion (((hloan_ge ℓ hge).2 v hv).symm.trans hcv)
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw; obtain ⟨ℓ₀, rfl, hcu⟩ := Val.containsLoan_of_applySubst hcw
    have hv₀ := (hret₀.containsLoan_abs_iff ℓ₀).mp ⟨ρ, u, hu, hcu⟩
    rw [← Val.containsLoan_applySubst hinj_loan] at hv₀
    exact absurd (hvout_loans _ hv₀).1 (Nat.not_lt.mpr hge)
  · rintro ℓ hge (⟨id, w, hid, hcw⟩ | ⟨B, hB, hcB⟩)
    · by_cases hEq : id = .var retVar
      · subst hEq; rw [State.set_self] at hid; injection hid with hw; subst hw
        exact absurd (hvout_loans ℓ hcw).1 (Nat.not_lt.mpr hge)
      · rw [State.set_ne _ _ hEq] at hid; exact (hloan_ge ℓ hge).1 (Or.inl ⟨id, w, hid, hcw⟩)
    · exact (hloan_ge ℓ hge).1 (Or.inr ⟨B, hB, hcB⟩)

private theorem callSymbolic_ret_branch
    {prog : Prog} {fd' : FunDecl} {absIds₀ rebIds sigAbsIds : List AbsId}
    {A_ext₀ A_reb A_in_mid A_out_ret₀ A_in A_out : RegionVar → List Val}
    {paramVals₀ vs_m : List Val} {S_body : List (Outcome × State)} {As A_sig₀ : List RegionAbs}
    {Ω_init Ω' Ω₃_l Ω_n_mid Ω_n Ω_abs Ω'_r : State}
    {v_out₀ v_out v_p : Val} {dest : Place} {h : Hole} {u : Unnamed} {B₀ : Nat} {sub : IdSubst}
    (hinit : InitSym fd' absIds₀ A_ext₀ paramVals₀ Ω_init)
    (heval_body : SymEvalStmt prog Ω_init fd'.body S_body) (hmem_S : (.ret, Ω') ∈ S_body)
    (hret₀ : ProjOutput Ω_init fd'.retTy v_out₀ A_out_ret₀) (hret' : ProjOutput Ω' fd'.retTy v_out₀ A_out_ret₀)
    (hA_sig₀ : A_sig₀ = (absIds₀.zip fd'.regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := A_out_ret₀ ρ ++ A_ext₀ ρ }))
    (hrel_final : StateRel Ω' (fd'.finalSymState v_out₀ A_sig₀)) (hΩ₃_l : Ω₃_l.isConcrete)
    (hrel₃ : StateRel Ω₃_l ((Ω_n_mid.pushAbsList (mkRegionAbsList (rebIds.zip fd'.regions) (fun _ => []) A_reb)).union (Ω'.applySubst sub)))
    (hc_n : StateCoarsen Ω_n_mid Ω_n) (hu_mid : Ω_n_mid.AllUniqueAbs) (hg_n : GlobalSymUnique Ω_n)
    (hvars_mn : ∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst), Ω_n_mid (.var x) = none ∧ Ω_n (.var x) = none)
    (hAs_eq : As = (sigAbsIds.zip fd'.regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ }))
    (hlen_sig : sigAbsIds.length = fd'.regions.length) (hnodup_sig : sigAbsIds.Nodup)
    (hfresh_sig_mid : ∀ id ∈ sigAbsIds, Ω_n_mid.FreshAbsId id)
    (hwt_m : List.Forall₂ (WellTypedArg Ω_n_mid fd'.regions) vs_m (fd'.params.map Prod.snd))
    (hin_m : ∀ ρ ∈ fd'.regions, ProjInputs ρ vs_m (fd'.params.map Prod.snd) (A_in ρ))
    (hout : ProjOutput Ω_n fd'.retTy v_out A_out)
    (hdisjOut_m : ∀ v ∈ vs_m, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false)
    (hinj : sub.Injective) (hvar : sub.var = id) (hloan_sub : sub.loan = (fun ℓ => 2 * ℓ + B₀))
    (hvout_lt : v_out.maxLoan < B₀)
    (hloan_ge : ∀ ℓ ≥ B₀, Ω_n_mid.FreshLoan ℓ ∧ ∀ v ∈ vs_m, v.containsLoan ℓ = Bool.false)
    (hsym_mid : ∀ σ, Ω_n_mid.FreshSym (sub.sym σ) ∧ (sub.sym σ) % 2 = 0)
    (habs_mid : ∀ a, Ω_n_mid.FreshAbsId (sub.absId a) ∧ (∀ r ∈ rebIds, r ≠ sub.absId a) ∧ (∀ s ∈ sigAbsIds, s ≠ sub.absId a))
    (hunn_mid : ∀ u', Ω_n_mid (.unnamed (sub.unnamed u')) = none)
    (hlen_reb : rebIds.length = fd'.regions.length) (hnodup_reb : rebIds.Nodup)
    (hreb_mid : ∀ r ∈ rebIds, Ω_n_mid.FreshAbsId r ∧ ∀ s ∈ sigAbsIds, s ≠ r)
    (hspec₀ : ∀ ρ, ReborrowExtSpec (A_reb ρ) ((A_ext₀ ρ).map (Val.applySubst sub)) (A_in_mid ρ) (projInputsBorrows ρ vs_m (fd'.params.map Prod.snd)))
    (hodd : ∀ ρ w σ, w ∈ A_reb ρ → w.containsSym σ = Bool.true → σ % 2 = 1)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω_abs.update h v_out = some Ω'_r)
    (hfresh : Ω'_r (.unnamed u) = none) (hsize_p : v_p.sizeof = dest.ty.sizeof) (hsize_v : v_out.sizeof = dest.ty.sizeof) :
    ∃ Ω₄_l Ω₅_l,
      DropVars .llbcPlus Ω₃_l (fd'.params ++ fd'.locals) Ω₄_l ∧
      PopReturn .llbcPlus Ω₄_l fd'.retVar fd'.retTy dest Ω₅_l ∧
      StateRel Ω₅_l (Ω'_r.set (.unnamed u) v_p) := by
  have ⟨hlenAbs₀, hnodupAbs₀, hloan_ext, hnodupVars, hnodupR⟩ :
      absIds₀.length = fd'.regions.length ∧ absIds₀.Nodup ∧ AbsMapLoanProps A_ext₀ ∧
      (fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst)).Nodup ∧ fd'.regions.Nodup := by
    cases hinit with | mk hl hn he _ _ _ hv hr => exact ⟨hl, hn, he.loan_props, hv, hr⟩
  obtain ⟨sub_ret, hinj_ret, _, habs_eq, _, hvar_ret, hcall_ret, hΩ'_eq, hext_eq, hvout_loans, htr_v, htr_A⟩ :=
    exists_ret_frame_subst hinit hret₀ hret' hout (fun ℓ => (hc_n.loan_invariants ℓ).2.1) hwt_m hdisjOut_m
      (fun x hx => (hvars_mn x hx).1) hinj hvar hloan_sub hvout_lt hloan_ge hsym_mid
      (fun a => ⟨(habs_mid a).1, (habs_mid a).2.1⟩) hunn_mid hspec₀ hodd
  rw [← hΩ'_eq] at hrel₃
  have hrel₃' := StateRel.trans hrel₃ (StateRel.frame_applySubst_of_callFrame hcall_ret hrel_final
    (fun x => heval_body.var_none_iff hmem_S x)
    (fun ℓ hnf => ExtBorrowInv.of_symEvalStmt heval_body (hcall_ret.extBorrow ℓ hnf) hmem_S))
  let out_ret := fun ρ => (A_out_ret₀ ρ).map (Val.applySubst sub_ret)
  let Ω₀ := Ω_n_mid.set (.var fd'.retVar) (v_out₀.applySubst sub_ret)
  let As_reb := mkRegionAbsList (rebIds.zip fd'.regions) (fun _ => []) A_reb
  let As_in_f := mkRegionAbsList ((absIds₀.map sub.absId).zip fd'.regions) (fun ρ => [ρ])
    (fun ρ => out_ret ρ ++ (A_ext₀ ρ).map (Val.applySubst sub))
  have hAsig_sub : A_sig₀.map (RegionAbs.applySubst sub_ret) = As_in_f := by
    rw [hA_sig₀, map_applySubst_zip_regions, habs_eq]; simp only [As_in_f, out_ret, hext_eq]
  have hren_id : fd'.renameVars sub_ret.var = fd' := by rw [hvar_ret]; exact FunDecl.renameVars_id fd'
  have hfinal_eq : (Ω_n_mid.pushAbsList As_reb).union ((fd'.finalSymState v_out₀ A_sig₀).applySubst sub_ret) =
      ((Ω₀.pushAbsList As_reb).pushAbsList As_in_f).bindBotVars (fd'.params ++ fd'.locals) := by
    rw [FunDecl.finalSymState_applySubst hinj_ret, hren_id, hAsig_sub,
      State.union_finalSymState _ _ _ _ (List.nodup_cons.mp hnodupVars).1,
      State.set_pushAbsList_comm, State.set_pushAbsList_comm]
  rw [hfinal_eq] at hrel₃'
  obtain ⟨Ω₄_l, hdrop_l, hrel₄⟩ := DropVars.of_bindBotVars hrel₃'
    (fun x hx => by
      rw [List.map_append] at hx
      have hne : Ident.var x ≠ .var fd'.retVar := fun hE => by
        injection hE with hxy; exact (List.nodup_cons.mp hnodupVars).1 (hxy ▸ hx)
      change Ω₀ (.var x) = none
      rw [State.set_ne _ _ hne]; exact (hvars_mn x (List.mem_cons_of_mem _ hx)).1)
    (by rw [List.map_append]; exact (List.nodup_cons.mp hnodupVars).2)
  have hΩ₄_l : Ω₄_l.isConcrete := (hdrop_l.to_llbc_of_isConcrete hΩ₃_l).1
  obtain ⟨hin_lt, hout_lt, hΩ₀_lt⟩ := post_call_loan_bounds (retVar := fd'.retVar)
    (fd'.params.map Prod.snd) hinj_ret.loan hret₀ hvout_loans hloan_ge
  have hmerge := StateRel.merge_post_call_regions (rs := rebIds) (ins := absIds₀.map sub.absId) (sigs := sigAbsIds)
    hloan_ext hinj.loan (fun ℓ => by rw [hloan_sub]; exact Nat.le_add_left B₀ (2 * ℓ))
    hspec₀ hin_lt hout_lt Ω₀ [] hnodupR hlen_reb (by simp [hlenAbs₀]) hlen_sig
    hΩ₀_lt (fun _ _ _ hm => nomatch hm)
    (post_call_allUniqueAbs rfl hu_mid hlen_reb hnodup_reb hreb_mid hlenAbs₀ hnodupAbs₀ hinj.absId habs_mid hlen_sig hnodup_sig hfresh_sig_mid)
  simp only [State.pushAbsList_nil] at hmerge
  have hg_post := GlobalSymUnique.of_instSig_post hg_n (hvars_mn fd'.retVar List.mem_cons_self).2 hnodupR hAs_eq hlen_sig hwt_m hin_m hout
  have hrel₄_post := StateRel.coarsen_post_call hΩ₄_l (StateRel.trans hrel₄ hmerge) hc_n hwt_m hin_m hAs_eq htr_v htr_A hg_post
  rw [← habs] at hrel₄_post
  have hnone_abs : Ω_abs (.var fd'.retVar) = none := by rw [habs]; exact (hvars_mn fd'.retVar List.mem_cons_self).2
  obtain ⟨Ω₅_l, hpop_l, hrel₅⟩ := PopReturn.of_set_retVar_preserves_rel hrel₄_post hnone_abs
    hout.canTakeMutBor hout.sizeof_eq hres hlook hoverwrite hupd hfresh hsize_p hsize_v
  exact ⟨Ω₄_l, Ω₅_l, hdrop_l, hpop_l, hrel₅⟩

theorem callSymbolic_preserves
    {prog : Prog}
    (_hreorg_pres : ReorgEdgeCaseHyp)
    (hrval_pres : RvalEdgeCaseHyp)
    {k : Nat} {Ω_l Ω₀_r Ω_n Ω_abs Ω'_r : State}
    {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl} {argVals : List Val}
    {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed}
    (hbc_fd : BorrowChecks prog fd)
    (ih_fuel : ∀ {Ω_body_l Ω_body_r : State} {s_body : Stmt} {S_body : List (Outcome × State)},
      Ω_body_l.isConcrete → Ω_body_l.WF → StateRel Ω_body_l Ω_body_r → SymEvalStmt prog Ω_body_r s_body S_body →
      SimStepOutcome prog k Ω_body_l s_body S_body)
    (hΩ_l : Ω_l.isConcrete)
    (hΩ_wf : Ω_l.WF)
    (hrel₀ : StateRel Ω_l Ω₀_r)
    (hfd : prog.findFun? fnName = some fd)
    (hargs : EvalArgs .llbcSharp Ω₀_r args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
    (hupd : Ω_abs.update h v_out = some Ω'_r)
    (hfresh : Ω'_r (.unnamed u) = none)
    (hsize_p : v_p.sizeof = dest.ty.sizeof)
    (hsize_v : v_out.sizeof = dest.ty.sizeof) :
    SimStepOutcome prog (k + 1) Ω_l (.call dest fnName args)
      [(.unit, Ω'_r.set (.unnamed u) v_p)] := by
  let fd' := fd.shiftVars Ω_l.freshVarShift
  obtain ⟨absIds₀, A_ext₀, paramVals₀, Ω_init, S_body, hinit, heval_body, hbranches⟩ :=
    BorrowChecks.shiftVars Ω_l.freshVarShift hbc_fd
  have hnodupVars : (fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst)).Nodup := by
    cases hinit with | mk _ _ _ _ _ _ hv _ => exact hv
  obtain ⟨Ω₁_l, Ω₂_l, vs_m, Ω_n_mid, hpass_l, hinit_l, hΩ₂_l, hΩ₂_wf, hvcs, hsf_m, hc_n, hrel₂, hvars_mn⟩ :=
    callSymbolic_phase1 hrval_pres hΩ_l hΩ_wf hrel₀ hargs hinst hnodupVars
  have hu_l : Ω_l.AllUniqueAbs := State.AllUniqueAbs.of_isConcrete hΩ_l
  obtain ⟨hu_n, hg_n⟩ := hargs.preserves_unique_and_symUnique
    (State.AllUniqueAbs.of_stateRel hrel₀ hu_l)
    (GlobalSymUnique.of_stateRel hrel₀ hu_l (GlobalSymUnique.of_isConcrete hΩ_l))
  have hu_mid : Ω_n_mid.AllUniqueAbs := by unfold State.AllUniqueAbs; rw [hc_n.map_absId_eq]; exact hu_n
  have hinst' : InstSig Ω_n fd'.regions (fd'.params.map Prod.snd) argVals fd'.retTy As v_out := by
    dsimp [fd']; rw [FunDecl.shiftVars_regions, FunDecl.shiftVars_params_snd, FunDecl.shiftVars_retTy]; exact hinst
  obtain ⟨A_in, A_out, sigAbsIds, hAs_eq, hlen_sig, hnodup_sig, hfresh_sig_mid, hwt_m, hin_m, hout, _, hdisjOut_m⟩ :=
    instSig_pullback_coarsen hinst' hvcs hc_n
  obtain ⟨B₀, sub, rebIds, A_reb, A_in_mid, hrel₂_frame, hcall, hinj, hvar, hloan_sub,
      hvout_lt, hloan_ge, hsym_mid, habs_mid, hunn_mid, hlen_reb, hnodup_reb, hreb_mid, hspec₀, hodd⟩ :=
    callSymbolic_phase2 v_out sigAbsIds hinit hΩ₂_l hrel₂ hwt_m hsf_m (fun x hx => (hvars_mn x hx).1)
  have heval_framed := SymEvalStmt.frame_applySubst_of_callFrame heval_body hcall (fun _ => Iff.rfl) hcall.extBorrow
  rcases ih_fuel hΩ₂_l hΩ₂_wf hrel₂_frame heval_framed with
    hdiv | ⟨Ω₃_l, hpanic⟩ | ⟨r_out, Ω₃_l, Ω₃_r, hr_ne, hbody_l, hrel₃, hmem_framed⟩
  · exact Or.inl (.callDiv hfd hpass_l hinit_l hdiv)
  · exact Or.inr (Or.inl ⟨Ω₃_l, .callPanic hfd hpass_l hinit_l hpanic⟩)
  · obtain ⟨⟨r₀, Ω'⟩, hmem_S, hEq_res⟩ := List.mem_map.mp hmem_framed
    injection hEq_res with hr_eq hΩ₃_r; subst r₀; subst hΩ₃_r
    rcases hbranches (r_out, Ω') hmem_S with ⟨Ω'', hEq⟩ | ⟨Ω'', Ω₁, hEq, hfinal, hrel_final⟩
    · injection hEq with hr_p _; exact absurd hr_p hr_ne
    · injection hEq with hr_ret hΩ''; subst hr_ret; subst hΩ''
      have hΩ₃_l : Ω₃_l.isConcrete := (hbody_l.to_llbc_of_isConcrete hΩ₂_l).1 .ret Ω₃_l rfl
      cases hfinal with
      | @mk v_out₀ A_out_ret₀ A_sig₀ hret₀ hret' hA_sig₀ =>
        obtain ⟨Ω₄_l, Ω₅_l, hdrop_l, hpop_l, hrel₅⟩ :=
          callSymbolic_ret_branch hinit heval_body hmem_S hret₀ hret' hA_sig₀ hrel_final hΩ₃_l hrel₃
            hc_n hu_mid hg_n hvars_mn hAs_eq hlen_sig hnodup_sig hfresh_sig_mid hwt_m hin_m hout hdisjOut_m
            hinj hvar hloan_sub hvout_lt hloan_ge hsym_mid habs_mid hunn_mid hlen_reb hnodup_reb hreb_mid
            hspec₀ hodd habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
        exact Or.inr (Or.inr ⟨.unit, Ω₅_l, Ω'_r.set (.unnamed u) v_p, (by decide),
          .callRet hfd hpass_l hinit_l hbody_l hdrop_l hpop_l, hrel₅, List.mem_singleton.mpr rfl⟩)

theorem simPreservationHyp_of_edges {prog : Prog}
    (hreorg_pres : ReorgEdgeCaseHyp)
    (hrval_pres : RvalEdgeCaseHyp) :
    SimPreservationHyp prog :=
  SimPreservationHyp.of_symbolic hrval_pres hreorg_pres
    (ifSymbolic_preserves hrval_pres)
    (matchSymbolic_preserves hrval_pres)
    (callSymbolic_preserves hreorg_pres hrval_pres)

/-- **Lemma D.5 (`forward_simulation_llbcSharp_to_llbcPlus`, Appendix D of arXiv:2404.02680)**:
    If every function in `prog` borrow-checks (`∀ fd ∈ prog, BorrowChecks prog fd`),
    `StateRel Ω_l Ω_r` (`Ω_l ≤ Ω_r`), and `SymEvalStmt prog Ω_r s S` (`Ω_r ⊢_{llbc#} s ⇝ S`),
    then for every step index `n : Nat`, `SimStepOutcome prog n Ω_l s S` holds:
    1. Either `StepEvalStmt .llbcPlus prog n Ω_l s .div`,
    2. Or `∃ Ω₁_l, StepEvalStmt .llbcPlus prog n Ω_l s (.done .panic Ω₁_l)`,
    3. Or `∃ r Ω₁_l Ω₁_r, r ≠ .panic ∧ StepEvalStmt .llbcPlus prog n Ω_l s (.done r Ω₁_l) ∧ StateRel Ω₁_l Ω₁_r ∧ (r, Ω₁_r) ∈ S`. -/
theorem forward_simulation_llbcSharp_to_llbcPlus
    {prog : Prog}
    (hhyp : SimPreservationHyp prog)
    (hbc : ∀ fd ∈ prog, BorrowChecks prog fd)
    (n : Nat) :
    ∀ {Ω_l Ω_r : State} {s : Stmt} {S : List (Outcome × State)},
      Ω_l.isConcrete →
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      SymEvalStmt prog Ω_r s S →
      SimStepOutcome prog n Ω_l s S := by
  induction n with
  | zero =>
    intro Ω_l _ s _ _ _ _ _
    exact Or.inl (.zero Ω_l s)
  | succ k ih_fuel =>
    intro Ω_l Ω_r s S hΩ_l hΩ_wf hrel heval
    refine @SymEvalStmt.rec prog
      (fun Ω_r s S _ =>
        ∀ (Ω_l : State), Ω_l.isConcrete → Ω_l.WF → StateRel Ω_l Ω_r → SimStepOutcome prog (k + 1) Ω_l s S)
      (fun S₀ s₁ S _ =>
        ∀ (r₀ : Outcome) (Ω₁_l Ω₁_r : State),
          (r₀, Ω₁_r) ∈ S₀ →
          Ω₁_l.isConcrete →
          Ω₁_l.WF →
          StateRel Ω₁_l Ω₁_r →
          (r₀ = .unit → SimStepOutcome prog (k + 1) Ω₁_l s₁ S) ∧
          (r₀ ≠ .unit → (r₀, Ω₁_r) ∈ S))
      (fun _ _ _ _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
      Ω_r s S heval Ω_l hΩ_l hΩ_wf hrel
    · -- reorg
      intro Ω₀_r Ω₁_r s S hreorg _ ih Ω_l hΩ_l hΩ_wf hrel₀
      obtain ⟨Ω₁_l, hreorg_l, hrel₁⟩ := hhyp.reorg_preserves hΩ_wf hrel₀ hreorg
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      have hΩ₁_wf := hreorg_l.preserves_wf hΩ_wf
      exact (ih Ω₁_l hΩ₁_l hΩ₁_wf hrel₁).of_reorgStar hreorg_l
    · -- skip
      intro Ω₀_r Ω_l hΩ_l _ hrel₀
      exact Or.inr (Or.inr ⟨.unit, Ω_l, Ω₀_r, by decide, .skip k Ω_l, hrel₀, List.mem_singleton.mpr rfl⟩)
    · -- seq
      intro Ω₀_r s₀ s₁ S₀ S _ _ ih₀ ih_cont Ω_l hΩ_l hΩ_wf hrel₀
      rcases ih₀ Ω_l hΩ_l hΩ_wf hrel₀ with hdiv₀ | ⟨Ω₁_l, hpanic₀⟩ | ⟨r₀, Ω₁_l, Ω₁_r, hr₀_np, heval₀_l, hrel₁, hmem₀⟩
      · exact Or.inl (.seqDiv hdiv₀)
      · exact Or.inr (Or.inl ⟨Ω₁_l, .seqPropagate (by decide) hpanic₀⟩)
      · have hΩ₁_l : Ω₁_l.isConcrete := (StepEvalStmt.to_llbc_of_isConcrete hΩ_l heval₀_l).1 _ _ rfl
        have hΩ₁_wf : Ω₁_l.WF := heval₀_l.preserves_wf hΩ_wf
        obtain ⟨hunit, hnonunit⟩ := ih_cont r₀ Ω₁_l Ω₁_r hmem₀ hΩ₁_l hΩ₁_wf hrel₁
        by_cases hr₀ : r₀ = .unit
        · subst hr₀
          rcases hunit rfl with hdiv₁ | ⟨Ω₂_l, hpanic₁⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval₁_l, hrel₂, hmem⟩
          · exact Or.inl (.seqUnit heval₀_l hdiv₁)
          · exact Or.inr (Or.inl ⟨Ω₂_l, .seqUnit heval₀_l hpanic₁⟩)
          · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .seqUnit heval₀_l heval₁_l, hrel₂, hmem⟩)
        · exact Or.inr (Or.inr ⟨r₀, Ω₁_l, Ω₁_r, hr₀_np, .seqPropagate hr₀ heval₀_l, hrel₁, hnonunit hr₀⟩)
    · -- ifTrue
      intro Ω₀_r Ω'_r op s₀ s₁ S hcond _ ih Ω_l hΩ_l hΩ_wf hrel₀
      obtain ⟨Ω₁_l, Ω'_l, hreorg_l, hcond_l, hrel'⟩ := hhyp.ifTrue_preserves hΩ_wf hrel₀ hcond
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      have hΩ₁_wf := hreorg_l.preserves_wf hΩ_wf
      have hΩ'_l := (EvalOp.to_llbc_of_isConcrete hΩ₁_l hcond_l).2.1
      have hΩ'_wf := (hcond_l.preserves_wf hΩ₁_wf).1
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases ih Ω'_l hΩ'_l hΩ'_wf hrel' with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
      · exact Or.inl (.ifTrue hcond_l hdiv)
      · exact Or.inr (Or.inl ⟨Ω₂_l, .ifTrue hcond_l hpanic⟩)
      · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .ifTrue hcond_l heval_l, hrel₂, hmem⟩)
    · -- ifFalse
      intro Ω₀_r Ω'_r op s₀ s₁ S hcond _ ih Ω_l hΩ_l hΩ_wf hrel₀
      obtain ⟨Ω₁_l, Ω'_l, hreorg_l, hcond_l, hrel'⟩ := hhyp.ifFalse_preserves hΩ_wf hrel₀ hcond
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      have hΩ₁_wf := hreorg_l.preserves_wf hΩ_wf
      have hΩ'_l := (EvalOp.to_llbc_of_isConcrete hΩ₁_l hcond_l).2.1
      have hΩ'_wf := (hcond_l.preserves_wf hΩ₁_wf).1
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases ih Ω'_l hΩ'_l hΩ'_wf hrel' with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
      · exact Or.inl (.ifFalse hcond_l hdiv)
      · exact Or.inr (Or.inl ⟨Ω₂_l, .ifFalse hcond_l hpanic⟩)
      · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .ifFalse hcond_l heval_l, hrel₂, hmem⟩)
    · -- ifSymbolic
      intro Ω₀_r Ω'_r op v σ s₀ s₁ S₀ S₁ hcond hsym _ _ ih₀ ih₁ Ω_l hΩ_l hΩ_wf hrel₀
      obtain ⟨Ω₁_l, Ω'_l, hreorg_l, hbranch⟩ := hhyp.ifSymbolic_preserves hΩ_l hΩ_wf hrel₀ hcond hsym
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      have hΩ₁_wf := hreorg_l.preserves_wf hΩ_wf
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases hbranch with ⟨hcond_t, hrel_t⟩ | ⟨hcond_f, hrel_f⟩
      · have hΩ'_l := (EvalOp.to_llbc_of_isConcrete hΩ₁_l hcond_t).2.1
        have hΩ'_wf := (hcond_t.preserves_wf hΩ₁_wf).1
        apply SimStepOutcome.mono_branches (S₁ := S₀) _ (fun _ h => List.mem_append_left S₁ h)
        rcases ih₀ Ω'_l hΩ'_l hΩ'_wf hrel_t with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
        · exact Or.inl (.ifTrue hcond_t hdiv)
        · exact Or.inr (Or.inl ⟨Ω₂_l, .ifTrue hcond_t hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .ifTrue hcond_t heval_l, hrel₂, hmem⟩)
      · have hΩ'_l := (EvalOp.to_llbc_of_isConcrete hΩ₁_l hcond_f).2.1
        have hΩ'_wf := (hcond_f.preserves_wf hΩ₁_wf).1
        apply SimStepOutcome.mono_branches (S₁ := S₁) _ (fun _ h => List.mem_append_right S₀ h)
        rcases ih₁ Ω'_l hΩ'_l hΩ'_wf hrel_f with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
        · exact Or.inl (.ifFalse hcond_f hdiv)
        · exact Or.inr (Or.inl ⟨Ω₂_l, .ifFalse hcond_f hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .ifFalse hcond_f heval_l, hrel₂, hmem⟩)
    · -- matchSum
      intro Ω₀_r p s₀ s₁ s_b v_r S hread hbranch _ ih Ω_l hΩ_l hΩ_wf hrel₀
      obtain ⟨Ω₁_l, v_l, hreorg_l, hread_l, hbranch_l, hrel₁⟩ :=
        hhyp.matchSum_preserves hΩ_wf hrel₀ hread hbranch
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      have hΩ₁_wf := hreorg_l.preserves_wf hΩ_wf
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases ih Ω₁_l hΩ₁_l hΩ₁_wf hrel₁ with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
      · exact Or.inl (.matchSum hread_l hbranch_l hdiv)
      · exact Or.inr (Or.inl ⟨Ω₂_l, .matchSum hread_l hbranch_l hpanic⟩)
      · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .matchSum hread_l hbranch_l heval_l, hrel₂, hmem⟩)
    · -- matchSymbolic
      intro Ω₀_r p v_r σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ hread hsym hfresh₀ hfresh₁ _ _ ih₀ ih₁ Ω_l hΩ_l hΩ_wf hrel₀
      obtain ⟨Ω₁_l, v_l, hreorg_l, hread_l, hbranch⟩ :=
        hhyp.matchSymbolic_preserves hΩ_l hΩ_wf hrel₀ hread hsym hfresh₀ hfresh₁
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      have hΩ₁_wf := hreorg_l.preserves_wf hΩ_wf
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases hbranch with ⟨hbranch_l, hrel_l⟩ | ⟨hbranch_r, hrel_r⟩
      · apply SimStepOutcome.mono_branches (S₁ := S₀) _ (fun _ h => List.mem_append_left S₁ h)
        rcases ih₀ Ω₁_l hΩ₁_l hΩ₁_wf hrel_l with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
        · exact Or.inl (.matchSum hread_l hbranch_l hdiv)
        · exact Or.inr (Or.inl ⟨Ω₂_l, .matchSum hread_l hbranch_l hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .matchSum hread_l hbranch_l heval_l, hrel₂, hmem⟩)
      · apply SimStepOutcome.mono_branches (S₁ := S₁) _ (fun _ h => List.mem_append_right S₀ h)
        rcases ih₁ Ω₁_l hΩ₁_l hΩ₁_wf hrel_r with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
        · exact Or.inl (.matchSum hread_l hbranch_r hdiv)
        · exact Or.inr (Or.inl ⟨Ω₂_l, .matchSum hread_l hbranch_r hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .matchSum hread_l hbranch_r heval_l, hrel₂, hmem⟩)
    · -- output
      intro Ω₀_r p v_r v'_r hread hcopy Ω_l _ hΩ_wf hrel₀
      obtain ⟨Ω₁_l, v_l, v'_l, hreorg_l, hread_l, hcopy_l, hrel₁⟩ :=
        hhyp.output_preserves hΩ_wf hrel₀ hread hcopy
      apply SimStepOutcome.of_reorgStar hreorg_l
      exact Or.inr (Or.inr ⟨.unit, Ω₁_l, Ω₀_r, by decide, .output hread_l hcopy_l, hrel₁, List.mem_singleton.mpr rfl⟩)
    · -- assign
      intro Ω₀_r Ω'_r Ω''_r p rv h_r v_r v_p_r u_r hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v Ω_l hΩ_l hΩ_wf hrel₀
      obtain ⟨Ω₁_l, Ω'_l, Ω''_l, h_l, v_l, v_p_l, u_l, hreorg_l, hrv_l, hres_l, hlook_l, hover_l, hupd_l, hfresh_l, hsize_p_l, hsize_v_l, hrel_fin⟩ :=
        hhyp.assign_preserves hΩ_l hΩ_wf hrel₀ hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v
      apply SimStepOutcome.of_reorgStar hreorg_l
      exact Or.inr (Or.inr ⟨.unit, Ω''_l.set (.unnamed u_l) v_p_l, Ω''_r.set (.unnamed u_r) v_p_r,
        by decide, .assign hrv_l hres_l hlook_l hover_l hupd_l hfresh_l hsize_p_l hsize_v_l,
        hrel_fin, List.mem_singleton.mpr rfl⟩)
    · -- ret
      intro Ω₀_r Ω_l _ _ hrel₀
      exact Or.inr (Or.inr ⟨.ret, Ω_l, Ω₀_r, by decide, .ret k Ω_l, hrel₀, List.mem_singleton.mpr rfl⟩)
    · -- panic
      intro _ Ω_l _ _ _
      exact Or.inr (Or.inl ⟨Ω_l, .panic k Ω_l⟩)
    · -- brk
      intro Ω₀_r i Ω_l _ _ hrel₀
      exact Or.inr (Or.inr ⟨.brk i, Ω_l, Ω₀_r, by nofun, .brk k Ω_l i, hrel₀, List.mem_singleton.mpr rfl⟩)
    · -- cont
      intro Ω₀_r i Ω_l _ _ hrel₀
      exact Or.inr (Or.inr ⟨.cont i, Ω_l, Ω₀_r, by nofun, .cont k Ω_l i, hrel₀, List.mem_singleton.mpr rfl⟩)
    · -- loop
      intro Ω₀_r s_body S_body S _ hcont ih_body _ Ω_l hΩ_l hΩ_wf hrel₀
      rcases ih_body Ω_l hΩ_l hΩ_wf hrel₀ with hdiv_b | ⟨Ω₁_l, hpanic_b⟩ | ⟨r₀, Ω₁_l, Ω₁_r, hr₀_np, heval_b, hrel₁, hmem_b⟩
      · exact Or.inl (.loopDiv hdiv_b)
      · exact Or.inr (Or.inl ⟨Ω₁_l, .loopPanic hpanic_b⟩)
      · rcases hcont.mem_cases hmem_b with
          ⟨rfl, hmem_s⟩ | ⟨i, rfl, hmem_s⟩ | ⟨rfl, S_loop, hloop_r, hsub_loop⟩ |
          ⟨i, rfl, hmem_s⟩ | ⟨rfl, _⟩ | ⟨rfl, hmem_s⟩
        · exact Or.inr (Or.inr ⟨.unit, Ω₁_l, Ω₁_r, by decide, .loopBreakInner heval_b, hrel₁, hmem_s⟩)
        · exact Or.inr (Or.inr ⟨.brk i, Ω₁_l, Ω₁_r, by nofun, .loopBreakOuter heval_b, hrel₁, hmem_s⟩)
        · have hΩ₁_l : Ω₁_l.isConcrete := (StepEvalStmt.to_llbc_of_isConcrete hΩ_l heval_b).1 _ _ rfl
          have hΩ₁_wf : Ω₁_l.WF := heval_b.preserves_wf hΩ_wf
          rcases ih_fuel hΩ₁_l hΩ₁_wf hrel₁ hloop_r with hdiv_l | ⟨Ω₂_l, hpanic_l⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem_l⟩
          · exact Or.inl (.loopContinueInner heval_b hdiv_l)
          · exact Or.inr (Or.inl ⟨Ω₂_l, .loopContinueInner heval_b hpanic_l⟩)
          · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .loopContinueInner heval_b heval_l, hrel₂, hsub_loop (r, Ω₂_r) hmem_l⟩)
        · exact Or.inr (Or.inr ⟨.cont i, Ω₁_l, Ω₁_r, by nofun, .loopContinueOuter heval_b, hrel₁, hmem_s⟩)
        · exact False.elim (hr₀_np rfl)
        · exact Or.inr (Or.inr ⟨.ret, Ω₁_l, Ω₁_r, by decide, .loopReturn heval_b, hrel₁, hmem_s⟩)
    · -- callSymbolic
      intro Ω₀_r Ω_n Ω_abs Ω'_r dest fnName args fd argVals As v_out v_p h u
        hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v Ω_l hΩ_l hΩ_wf hrel₀
      have hfd_mem : fd ∈ prog := List.mem_of_find?_eq_some hfd
      exact hhyp.callSymbolic_preserves (hbc fd hfd_mem) (fun hΩ_b hΩ_b_wf => ih_fuel hΩ_b hΩ_b_wf) hΩ_l hΩ_wf hrel₀
        hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
    · -- join
      intro Ω₀_r s S₀ S _ hjoin _ ih Ω_l hΩ_l hΩ_wf hrel₀
      rcases ih Ω_l hΩ_l hΩ_wf hrel₀ with hdiv | hpanic | ⟨r, Ω₁_l, Ω₀_post, hr_np, heval_l, hrel₁, hmem₀⟩
      · exact Or.inl hdiv
      · exact Or.inr (Or.inl hpanic)
      · obtain ⟨Ω₁_r, hmem, hrel_join⟩ := hjoin r Ω₀_post hmem₀
        exact Or.inr (Or.inr ⟨r, Ω₁_l, Ω₁_r, hr_np, heval_l, StateRel.trans hrel₁ hrel_join, hmem⟩)
    · -- loopFixpoint
      intro Ω₀_r Ω_inv s_body S_body S_exit S hinit hbody hinv hexit hcont ih_body _ Ω_l hΩ_l hΩ_wf hrel₀
      rcases ih_body Ω_l hΩ_l hΩ_wf (StateRel.trans hrel₀ hinit) with
        hdiv_b | ⟨Ω₁_l, hpanic_b⟩ | ⟨r₀, Ω₁_l, Ω₁_r, hr₀_np, heval_b, hrel₁, hmem_b⟩
      · exact Or.inl (.loopDiv hdiv_b)
      · exact Or.inr (Or.inl ⟨Ω₁_l, .loopPanic hpanic_b⟩)
      · rcases hinv r₀ Ω₁_r hmem_b with ⟨rfl, hrel_inv⟩ | hmem_exit
        · have hloop_inv : SymEvalStmt prog Ω_inv (.loop s_body) S :=
            .loopFixpoint (.refl Ω_inv) hbody hinv hexit hcont
          have hΩ₁_l : Ω₁_l.isConcrete := (StepEvalStmt.to_llbc_of_isConcrete hΩ_l heval_b).1 _ _ rfl
          have hΩ₁_wf : Ω₁_l.WF := heval_b.preserves_wf hΩ_wf
          rcases ih_fuel hΩ₁_l hΩ₁_wf (StateRel.trans hrel₁ hrel_inv) hloop_inv with
            hdiv_l | ⟨Ω₂_l, hpanic_l⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem_l⟩
          · exact Or.inl (.loopContinueInner heval_b hdiv_l)
          · exact Or.inr (Or.inl ⟨Ω₂_l, .loopContinueInner heval_b hpanic_l⟩)
          · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .loopContinueInner heval_b heval_l, hrel₂, hmem_l⟩)
        · rcases hcont.mem_cases hmem_exit with
            ⟨rfl, hmem_s⟩ | ⟨i, rfl, hmem_s⟩ | ⟨rfl, S_loop, hloop_r, hsub_loop⟩ |
            ⟨i, rfl, hmem_s⟩ | ⟨rfl, _⟩ | ⟨rfl, hmem_s⟩
          · exact Or.inr (Or.inr ⟨.unit, Ω₁_l, Ω₁_r, by decide, .loopBreakInner heval_b, hrel₁, hmem_s⟩)
          · exact Or.inr (Or.inr ⟨.brk i, Ω₁_l, Ω₁_r, by nofun, .loopBreakOuter heval_b, hrel₁, hmem_s⟩)
          · have hΩ₁_l : Ω₁_l.isConcrete := (StepEvalStmt.to_llbc_of_isConcrete hΩ_l heval_b).1 _ _ rfl
            have hΩ₁_wf : Ω₁_l.WF := heval_b.preserves_wf hΩ_wf
            rcases ih_fuel hΩ₁_l hΩ₁_wf hrel₁ hloop_r with hdiv_l | ⟨Ω₂_l, hpanic_l⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem_l⟩
            · exact Or.inl (.loopContinueInner heval_b hdiv_l)
            · exact Or.inr (Or.inl ⟨Ω₂_l, .loopContinueInner heval_b hpanic_l⟩)
            · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .loopContinueInner heval_b heval_l, hrel₂, hsub_loop (r, Ω₂_r) hmem_l⟩)
          · exact Or.inr (Or.inr ⟨.cont i, Ω₁_l, Ω₁_r, by nofun, .loopContinueOuter heval_b, hrel₁, hmem_s⟩)
          · exact False.elim (hr₀_np rfl)
          · exact Or.inr (Or.inr ⟨.ret, Ω₁_l, Ω₁_r, by decide, .loopReturn heval_b, hrel₁, hmem_s⟩)
    · -- SymEvalCont.nil
      intro _ _ _ _ hmem
      nomatch hmem
    · -- SymEvalCont.consUnit
      intro Ω₀_r rest S₁ S_rest s₁ _ _ ih₁ ih_rest r₀ Ω₁_l Ω₁_r hmem hΩ₁_l hΩ₁_wf hrel₁
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        refine ⟨fun _ => (ih₁ Ω₁_l hΩ₁_l hΩ₁_wf hrel₁).mono_branches (fun _ h => List.mem_append_left S_rest h),
                fun hne => False.elim (hne rfl)⟩
      · obtain ⟨hunit, hnonunit⟩ := ih_rest r₀ Ω₁_l Ω₁_r htl hΩ₁_l hΩ₁_wf hrel₁
        refine ⟨fun hr₀ => (hunit hr₀).mono_branches (fun _ h => List.mem_append_right S₁ h),
                fun hr₀ => List.mem_append_right S₁ (hnonunit hr₀)⟩
    · -- SymEvalCont.consNonUnit
      intro r_hd Ω₀_r rest S_rest s₁ hr_hd _ ih_rest r₀ Ω₁_l Ω₁_r hmem hΩ₁_l hΩ₁_wf hrel₁
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact ⟨fun heq => False.elim (hr_hd heq), fun _ => List.mem_cons_self⟩
      · obtain ⟨hunit, hnonunit⟩ := ih_rest r₀ Ω₁_l Ω₁_r htl hΩ₁_l hΩ₁_wf hrel₁
        refine ⟨fun hr₀ => (hunit hr₀).mono_branches (fun _ h => List.mem_cons_of_mem _ h),
                fun hr₀ => List.mem_cons_of_mem _ (hnonunit hr₀)⟩
    · -- SymEvalLoopCont cases (trivial since Motive 3 is True)
      intro _; trivial
    · intro _ _ _ _ _ _; trivial
    · intro _ _ _ _ _ _ _; trivial
    · intro _ _ _ _ _ _ _ _; trivial
    · intro _ _ _ _ _ _ _; trivial
    · intro _ _ _ _ _ _; trivial
    · intro _ _ _ _ _ _; trivial

/-- **Theorem 4.1 (`forward_simulation_llbcSharp_to_llbc`, Section 4 of arXiv:2404.02680)**:
    Specializing Lemma D.5 to a concrete `LLBC` state `Ω` (`Ω.isConcrete`), if every function in
    `prog` borrow-checks (`∀ fd ∈ prog, BorrowChecks prog fd`), `StateRel Ω Ω_sharp` (`Ω ≤ Ω#`),
    and `SymEvalStmt prog Ω_sharp s S`, then for every step index `n`:
    1. Either `StepEvalStmt .llbc prog n Ω s .div` (`Ω ⊢_{llbc} s ⇝^n ∞`),
    2. Or `∃ Ω₁, StepEvalStmt .llbc prog n Ω s (.done .panic Ω₁)` (`Ω ⊢_{llbc} s ⇝^n (panic, Ω₁)`),
    3. Or `∃ r Ω₁ Ω₁_sharp, r ≠ .panic ∧ StepEvalStmt .llbc prog n Ω s (.done r Ω₁) ∧ StateRel Ω₁ Ω₁_sharp ∧ (r, Ω₁_sharp) ∈ S`. -/
theorem forward_simulation_llbcSharp_to_llbc
    {prog : Prog} {Ω Ω_sharp : State} {s : Stmt} {S : List (Outcome × State)}
    (hhyp : SimPreservationHyp prog)
    (hbc : ∀ fd ∈ prog, BorrowChecks prog fd)
    (hΩ : Ω.isConcrete)
    (hΩ_wf : Ω.WF)
    (hrel : StateRel Ω Ω_sharp)
    (heval : SymEvalStmt prog Ω_sharp s S)
    (n : Nat) :
    StepEvalStmt .llbc prog n Ω s .div ∨
    (∃ Ω₁, StepEvalStmt .llbc prog n Ω s (.done .panic Ω₁)) ∨
    (∃ r Ω₁ Ω₁_sharp,
      r ≠ .panic ∧
      StepEvalStmt .llbc prog n Ω s (.done r Ω₁) ∧
      StateRel Ω₁ Ω₁_sharp ∧
      (r, Ω₁_sharp) ∈ S) := by
  rcases forward_simulation_llbcSharp_to_llbcPlus hhyp hbc n hΩ hΩ_wf hrel heval with
    hdiv | ⟨Ω₁, hpanic⟩ | ⟨r, Ω₁, Ω₁_sharp, hr, hdone, hrel₁, hmem⟩
  · exact Or.inl ((stepEvalStmt_llbcPlus_iff_llbc hΩ).mp hdiv)
  · exact Or.inr (Or.inl ⟨Ω₁, (stepEvalStmt_llbcPlus_iff_llbc hΩ).mp hpanic⟩)
  · exact Or.inr (Or.inr ⟨r, Ω₁, Ω₁_sharp, hr, (stepEvalStmt_llbcPlus_iff_llbc hΩ).mp hdone, hrel₁, hmem⟩)

/-! ## 6. Forward Simulation on Compiled `LLBC` Programs (Theorem 4.1) -/

/-- **Theorem 4.1 on Compiled `LeanDev.LLBC.State` (`forward_simulation_llbcSharp_to_llbc_compiled`)**:
    Given `Ω_llbc.isLLBC`, `StateRel (toSymbolicState Ω_llbc) Ω_sharp`, and
    `SymEvalStmt (toSymbolicProg prog) Ω_sharp (toSymbolicStmt s) S`, for every fuel `n` there exists
    a pure `LeanDev.LLBC` evaluation `LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc`
    that either diverges, panics, or terminates in a state `Ω₁_llbc` refining a branch in `S`. -/
theorem forward_simulation_llbcSharp_to_llbc_compiled
    {prog : LeanDev.LLBC.Prog} {Ω_llbc : LeanDev.LLBC.State} {Ω_sharp : State}
    {s : LeanDev.LLBC.Stmt} {S : List (Outcome × State)}
    (hhyp : SimPreservationHyp (toSymbolicProg prog))
    (hbc : ∀ fd ∈ toSymbolicProg prog, BorrowChecks (toSymbolicProg prog) fd)
    (hLLBC : Ω_llbc.isLLBC)
    (hWF : (toSymbolicState Ω_llbc).WF)
    (hrel : StateRel (toSymbolicState Ω_llbc) Ω_sharp)
    (heval : SymEvalStmt (toSymbolicProg prog) Ω_sharp (toSymbolicStmt s) S)
    (n : Nat) :
    LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s .div ∨
    (∃ Ω₁_llbc, Ω₁_llbc.isLLBC ∧
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done .panic Ω₁_llbc)) ∨
    (∃ r Ω₁_llbc Ω₁_sharp,
      r ≠ .panic ∧
      Ω₁_llbc.isLLBC ∧
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done r Ω₁_llbc) ∧
      StateRel (toSymbolicState Ω₁_llbc) Ω₁_sharp ∧
      (toSymbolicOutcome r, Ω₁_sharp) ∈ S) := by
  have hconc : (toSymbolicState Ω_llbc).isConcrete := toSymbolicState_isConcrete Ω_llbc
  rcases forward_simulation_llbcSharp_to_llbc hhyp hbc hconc hWF hrel heval n with
    hdiv | ⟨Ω₁, hpanic⟩ | ⟨r_sharp, Ω₁, Ω₁_sharp, hr_np, hdone, hrel₁, hmem⟩
  · obtain ⟨res, _, hres_eq, heval_llbc⟩ := hdiv.to_llbc hLLBC
    simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
    cases res <;> simp [toSymbolicStepResult] at hres_eq
    exact Or.inl heval_llbc
  · obtain ⟨res, hdone_llbc, hres_eq, heval_llbc⟩ := hpanic.to_llbc hLLBC
    simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
    cases res with
    | div => simp [toSymbolicStepResult] at hres_eq
    | done r₀ Ω₁_llbc =>
      simp [toSymbolicStepResult] at hres_eq
      rcases hres_eq with ⟨hr_eq, hS_eq⟩
      cases r₀ <;> simp [toSymbolicOutcome] at hr_eq
      exact Or.inr (Or.inl ⟨Ω₁_llbc, hdone_llbc .panic Ω₁_llbc rfl, heval_llbc⟩)
  · obtain ⟨res, hdone_llbc, hres_eq, heval_llbc⟩ := hdone.to_llbc hLLBC
    simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
    cases res with
    | div => simp [toSymbolicStepResult] at hres_eq
    | done r₀ Ω₁_llbc =>
      simp [toSymbolicStepResult] at hres_eq
      rcases hres_eq with ⟨hr_eq, hS_eq⟩
      subst hr_eq; subst hS_eq
      have hr₀_np : r₀ ≠ .panic := fun h => hr_np (by subst h; rfl)
      exact Or.inr (Or.inr ⟨r₀, Ω₁_llbc, Ω₁_sharp, hr₀_np,
        hdone_llbc r₀ Ω₁_llbc rfl, heval_llbc, hrel₁, hmem⟩)

end LeanDev.LLBCSharp
