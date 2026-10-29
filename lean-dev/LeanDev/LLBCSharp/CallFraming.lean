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
      (Ω₁.pushAbs { absId := absId_reb, regions := [ρ], vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_ext τ] }).FreshLoan ℓ_in)
    (hupd₂ :
      (Ω₁.pushAbs { absId := absId_reb, regions := [ρ], vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_ext τ] }).update h (.borrowMut ℓ_in v₀) = some Ω₂)
    (hfreshAnon₂ : Ω₂ (.unnamed u₂) = none)
    (hfreshAbs_in : Ω₂.FreshAbsId absId_in)
    (hfreshSym_in :
      (Ω₂.pushAbs { absId := absId_in, regions := [ρ], vals := [.borrowMut ℓ_ext (.ignored τ), .loanMut ℓ_in τ] }).FreshSym σ_in)
    (hupd₃ :
      (Ω₂.pushAbs { absId := absId_in, regions := [ρ], vals := [.borrowMut ℓ_ext (.ignored τ), .loanMut ℓ_in τ] }).update (.step h .borrowMut) (.sym σ_in τ) = some Ω₃) :
    let A_reb : RegionAbs :=
      { absId := absId_reb, regions := [ρ], vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_ext τ] }
    StateRel Ω Ω₃ ∧
    ReborrowExtSpec A_reb.vals [.borrowMut ℓ_ext (.ignored τ)]
      [.borrowMut ℓ₀ (.ignored τ)] (projInputBorrows ρ (.borrowMut ℓ₀ v₀) (.refMut ρ τ)) := by
  intro A_reb
  let A_in : RegionAbs :=
    { absId := absId_in, regions := [ρ], vals := [.borrowMut ℓ_ext (.ignored τ), .loanMut ℓ_in τ] }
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
      (Ω₁.pushAbs { absId := absId_reb, regions := [ρ], vals := [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)] }).FreshLoan ℓ_in)
    (hfreshSym_in :
      (Ω₁.pushAbs { absId := absId_reb, regions := [ρ], vals := [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)] }).FreshSym σ_in)
    (hfreshAbs_in :
      (Ω₁.pushAbs { absId := absId_reb, regions := [ρ], vals := [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)] }).FreshAbsId absId_in)
    (hupd₂ :
      (Ω₁.pushAbs { absId := absId_reb, regions := [ρ], vals := [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)] }).update h (.borrowShr ℓ_in) = some Ω₂)
    (huniq_loan : h_loan.UniqueAbsIn Ω := by first | trivial | decide) :
    let A_reb : RegionAbs :=
      { absId := absId_reb, regions := [ρ], vals := [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)] }
    let A_in : RegionAbs :=
      { absId := absId_in, regions := [ρ], vals := [.borrowShr ℓ_ext, .loanShr ℓ_in (.sym σ_in τ)] }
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
    (hrel : StateRel Ω_l Ω_r)
    (heval : StepEvalStmt .llbcPlus prog n Ω_r s res_r) :
    ∃ res_l, StepEvalStmt .llbcPlus prog n Ω_l s res_l ∧ StepResultRel res_l res_r :=
  StepEvalStmt.preserves_rel_of_reorg hhyp (Reorg.preserves_rel hreorg) hΩ_l hrel heval

/-- **Divergence Preservation (`Diverges.preserves_rel`, Appendix C of arXiv:2404.02680)**:
    If `StateRel Ω_l Ω_r` and `s` diverges from `Ω_r` in `LLBC+`, then `s` diverges from `Ω_l` in `LLBC+`. -/
theorem Diverges.preserves_rel
    (hhyp : RvalEdgeCaseHyp) (hreorg : ReorgEdgeCaseHyp)
    {prog : Prog} {Ω_l Ω_r : State} {s : Stmt}
    (hΩ_l : Ω_l.isConcrete)
    (hrel : StateRel Ω_l Ω_r)
    (hdiv : Diverges .llbcPlus prog Ω_r s) :
    Diverges .llbcPlus prog Ω_l s := by
  intro n
  obtain ⟨res_l, heval_l, hres_rel⟩ := StepEvalStmt.preserves_rel hhyp hreorg hΩ_l hrel (hdiv n)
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
      StateRel Ω_l Ω_r →
      Reorg .llbcSharp Ω_r Ω₁_r →
      ∃ Ω₁_l, ReorgStar .llbcPlus Ω_l Ω₁_l ∧ StateRel Ω₁_l Ω₁_r

  /-- Concrete `ifTrue` condition preservation. -/
  ifTrue_preserves :
    ∀ {Ω_l Ω_r Ω'_r : State} {op : Operand},
      StateRel Ω_l Ω_r →
      EvalOp .llbcSharp Ω_r op .true Ω'_r →
      ∃ Ω₁_l Ω'_l,
        ReorgStar .llbcPlus Ω_l Ω₁_l ∧
        EvalOp .llbcPlus Ω₁_l op .true Ω'_l ∧
        StateRel Ω'_l Ω'_r

  /-- Concrete `ifFalse` condition preservation. -/
  ifFalse_preserves :
    ∀ {Ω_l Ω_r Ω'_r : State} {op : Operand},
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
        StateRel Ω_body_l Ω_body_r →
        SymEvalStmt prog Ω_body_r s_body S_body →
        SimStepOutcome prog k Ω_body_l s_body S_body) →
      Ω_l.isConcrete →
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
          StateRel Ω_body_l Ω_body_r →
          SymEvalStmt prog Ω_body_r s_body S_body →
          SimStepOutcome prog k Ω_body_l s_body S_body) →
        Ω_l.isConcrete →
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
  reorg_preserves := fun hrel hreorg_r => by
    obtain ⟨Ω₁_l, hreorg_l, hrel₁⟩ := Reorg.preserves_rel hreorg hrel hreorg_r.to_llbcPlus
    exact ⟨Ω₁_l, .step hreorg_l (.refl Ω₁_l), hrel₁⟩
  ifTrue_preserves := fun {Ω_l _ _ _} hrel hcond => by
    obtain ⟨v_l, Ω'_l, hcond_l, hval_rel⟩ :=
      EvalOp.preserves_rel hrval hrel (EvalOp.llbcPlus_iff_llbcSharp.mpr hcond)
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    exact ⟨Ω_l, Ω'_l, .refl Ω_l, hcond_l, hrel'⟩
  ifFalse_preserves := fun {Ω_l _ _ _} hrel hcond => by
    obtain ⟨v_l, Ω'_l, hcond_l, hval_rel⟩ :=
      EvalOp.preserves_rel hrval hrel (EvalOp.llbcPlus_iff_llbcSharp.mpr hcond)
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    exact ⟨Ω_l, Ω'_l, .refl Ω_l, hcond_l, hrel'⟩
  ifSymbolic_preserves := hifSym
  matchSum_preserves := fun {Ω_l _ _ _ _ _ _} hrel hread hbranch => by
    obtain ⟨v_l, hread_l, hbranch_l⟩ := ReadPlace.matchBranch_preserves_rel hrval hrel hread hbranch
    exact ⟨Ω_l, v_l, .refl Ω_l, hread_l, hbranch_l, hrel⟩
  matchSymbolic_preserves := hmatchSym
  output_preserves := fun {Ω_l _ _ _ _} hrel hread hcopy => by
    obtain ⟨v_l, v'_l, hread_l, hcopy_l, _⟩ :=
      ReadPlace.copy_preserves_rel hrval hrel hread (CopyVal.llbcPlus_iff_llbcSharp.mpr hcopy)
    exact ⟨Ω_l, v_l, v'_l, .refl Ω_l, hread_l, hcopy_l, hrel⟩
  assign_preserves := fun {Ω_l _ _ _ _ _ _ _ _ _} hΩ_l hrel hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v => by
    obtain ⟨v_l, Ω'_l, hrv_l, hval_rel⟩ :=
      EvalRval.preserves_rel hrval hΩ_l hrel (EvalRval.llbcPlus_iff_llbcSharp.mpr hrv)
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

private def Val.totalSymCount (σ : SymId) : Val → Nat
  | .sym σ' _ => if σ == σ' then 1 else 0
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.totalSymCount σ
  | .pair v₀ v₁ => v₀.totalSymCount σ + v₁.totalSymCount σ
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ignored _ => 0

private theorem Val.unsharedSymCount_le_totalSymCount (σ : SymId) (v : Val) :
    v.unsharedSymCount σ ≤ v.totalSymCount σ := by
  induction v <;> simp only [Val.unsharedSymCount, Val.totalSymCount] <;> omega

private theorem Val.containsSym_eq_false_iff_totalSymCount_eq_zero (σ : SymId) (v : Val) :
    v.containsSym σ = Bool.false ↔ v.totalSymCount σ = 0 := by
  induction v with
  | sym σ' _ =>
    simp only [Val.containsSym, Val.totalSymCount]
    by_cases h : σ == σ' <;> simp [h]
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.containsSym, Val.totalSymCount]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.containsSym, Val.totalSymCount] using ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff, Val.totalSymCount, ih₀, ih₁]
    omega

private theorem Val.totalSymCount_eq_zero_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (σ : SymId) :
    v.totalSymCount σ = 0 :=
  (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mp
    (Val.containsSym_false_of_isAnonClearable hv σ)

private theorem Val.unsharedSymCount_substLoan (σ : SymId) (ℓ₁ ℓ₀ : Loan) (v : Val) :
    (v.substLoan ℓ₁ ℓ₀).unsharedSymCount σ = v.unsharedSymCount σ := by
  induction v <;> simp_all [Val.substLoan, Val.unsharedSymCount]

private theorem Val.totalSymCount_substLoan (σ : SymId) (ℓ₁ ℓ₀ : Loan) (v : Val) :
    (v.substLoan ℓ₁ ℓ₀).totalSymCount σ = v.totalSymCount σ := by
  induction v <;> simp_all [Val.substLoan, Val.totalSymCount]

private def State.varUnsharedSymCount (Ω : State) (x : Var) (σ : SymId) : Nat :=
  match Ω (.var x) with
  | some v => v.unsharedSymCount σ
  | none => 0

private def State.idTotalSymCount (Ω : State) (id : Ident) (σ : SymId) : Nat :=
  match Ω id with
  | some v => v.totalSymCount σ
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
    u.totalSymCount σ ≤ Ω.idTotalSymCount id₀ σ := by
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
      have h := ih hroot hpair; simp only [Val.totalSymCount] at h; omega
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have h := ih hroot hpair; simp only [Val.totalSymCount] at h; omega
    · split at hlook <;> try contradiction
      rename_i v₀ _ hleft; cases hlook
      simpa [Val.totalSymCount] using ih hroot hleft
    · split at hlook <;> try contradiction
      rename_i v₀ _ hright; cases hlook
      simpa [Val.totalSymCount] using ih hroot hright
    · split at hlook <;> try contradiction
      rename_i _ v₀ hbor; cases hlook
      simpa [Val.totalSymCount] using ih hroot hbor
    · split at hlook <;> try contradiction
      rename_i _ v₀ hloan; cases hlook
      simpa [Val.totalSymCount] using ih hroot hloan

private theorem State.lookup_var_unshared_add_total_le {Ω : State} {h : Hole} {x₀ : Var} {u : Val}
    (hroot : h.root = .id (.var x₀)) (hlook : Ω.lookup h = some u) (σ : SymId) :
    Ω.varUnsharedSymCount x₀ σ + u.totalSymCount σ ≤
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
      simp only [Val.totalSymCount, Val.unsharedSymCount] at h
      omega
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have h := ih hroot hpair
      have hle := Val.unsharedSymCount_le_totalSymCount σ v₀
      simp only [Val.totalSymCount, Val.unsharedSymCount] at h
      omega
    · split at hlook <;> try contradiction
      rename_i v₀ _ hleft; cases hlook
      simpa [Val.totalSymCount, Val.unsharedSymCount] using ih hroot hleft
    · split at hlook <;> try contradiction
      rename_i v₀ _ hright; cases hlook
      simpa [Val.totalSymCount, Val.unsharedSymCount] using ih hroot hright
    · split at hlook <;> try contradiction
      rename_i _ v₀ hbor; cases hlook
      simpa [Val.totalSymCount, Val.unsharedSymCount] using ih hroot hbor
    · split at hlook <;> try contradiction
      rename_i _ v₀ hloan; cases hlook
      have h := ih hroot hloan
      simp only [Val.totalSymCount, Val.unsharedSymCount] at h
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
    Ω'.idTotalSymCount id₀ σ + u.totalSymCount σ = Ω.idTotalSymCount id₀ σ + w.totalSymCount σ ∧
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
      · simp only [Val.totalSymCount] at htot; omega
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
      · simp only [Val.totalSymCount] at htot; omega
      · obtain ⟨hf, ht⟩ := hunsh x₀ hx₀
        simp only [Hole.insideSharedValue, ValStep.isShared, Bool.false_or]
        refine ⟨fun hns => ?_, ht⟩
        have hf' := hf hns
        simp only [Val.unsharedSymCount] at hf'; omega
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      rw [hleft] at hupd
      obtain ⟨habs, hne, htot, hunsh⟩ := ih hroot hleft hupd
      refine ⟨habs, hne, by simpa [Val.totalSymCount] using htot, fun x₀ hx₀ => ?_⟩
      obtain ⟨hf, ht⟩ := hunsh x₀ hx₀
      simpa [Hole.insideSharedValue, ValStep.isShared, Val.unsharedSymCount] using ⟨hf, ht⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      rw [hright] at hupd
      obtain ⟨habs, hne, htot, hunsh⟩ := ih hroot hright hupd
      refine ⟨habs, hne, by simpa [Val.totalSymCount] using htot, fun x₀ hx₀ => ?_⟩
      obtain ⟨hf, ht⟩ := hunsh x₀ hx₀
      simpa [Hole.insideSharedValue, ValStep.isShared, Val.unsharedSymCount] using ⟨hf, ht⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      rw [hbor] at hupd
      obtain ⟨habs, hne, htot, hunsh⟩ := ih hroot hbor hupd
      refine ⟨habs, hne, by simpa [Val.totalSymCount] using htot, fun x₀ hx₀ => ?_⟩
      obtain ⟨hf, ht⟩ := hunsh x₀ hx₀
      simpa [Hole.insideSharedValue, ValStep.isShared, Val.unsharedSymCount] using ⟨hf, ht⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      rw [hloan] at hupd
      obtain ⟨habs, hne, htot, hunsh⟩ := ih hroot hloan hupd
      refine ⟨habs, hne, by simpa [Val.totalSymCount] using htot, fun x₀ hx₀ => ?_⟩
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
  | sharedLoan _ _ _ _ =>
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
  | mutCancel hvals₀ hvals₁ _ _ ih =>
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
    have hz : v.totalSymCount σ = 0 :=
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
    (htot_eq : ∀ σ, w.totalSymCount σ = u.totalSymCount σ)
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
        · subst hid; simp only [Val.totalSymCount] at htot_id; omega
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
        · subst hid; simp only [Val.totalSymCount] at htot_id; omega
        · simp [State.idTotalSymCount, hne_id id hid]
      · rw [habs_eq]; exact ih_a h
    · obtain ⟨henv, habs_upd⟩ := State.update_abs_env_and_sym hrr hr_upd
      refine ⟨fun x => ?_, fun id => ?_, fun h => habs_upd σ (ih_a h) rfl⟩
      · rw [← ih_u x]; simp [State.varUnsharedSymCount, henv (.var x)]
      · rw [← ih_t id]; simp [State.idTotalSymCount, henv id]

private theorem SharedReborrowVal.containsSym_false_of_not_freshSym
    {Ω : State} {v v_k v_f : Val} (h : SharedReborrowVal Ω v v_k v_f)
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
        simp only [Val.totalSymCount, hvz, hwz] at htot_id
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
      simp only [Val.totalSymCount, Val.unsharedSymCount] at hle
      omega
    · have hle := State.lookup_id_totalSymCount_le hroot hloan σ
      have hz := hother id₀ hx
      simp only [Val.totalSymCount] at hle
      omega
  · have hno := State.lookup_abs_containsSym_false hroot habs hloan
    simpa [Val.totalSymCount] using
      (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ (.loanShr ℓ₀ v)).mp hno

private theorem UnsharedSymUnique.of_moveLike {Ω_a Ω_mid : State} {h₀ : Hole} {v₀ w_hole w_anon : Val}
    {u : Unnamed}
    (hu : UnsharedSymUnique Ω_a)
    (hlook : Ω_a.lookup h₀ = some v₀)
    (hupd : Ω_a.update h₀ w_hole = some Ω_mid)
    (hw_hole : ∀ σ, w_hole.totalSymCount σ = 0)
    (hw_anon : ∀ σ, w_anon.totalSymCount σ = v₀.totalSymCount σ) :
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
    have hv₀_zero : v₀.totalSymCount σ = 0 ∧ Ω_mid.idTotalSymCount (.var x) σ = 1 := by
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
    have hv₀_zero : v₀.totalSymCount σ = 0 :=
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
    (hw : ∀ σ, w.totalSymCount σ = 0) :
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
        have hv₀_z : v₀.totalSymCount σ = 0 := by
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
        have htot_sym : (Val.sym σ τ₀).totalSymCount σ = 1 := by simp [Val.totalSymCount]
        refine ⟨by omega, fun id hne => ?_, by rwa [habs_eq]⟩
        simpa [State.idTotalSymCount, hne_id id hne] using hid_zero id
      · have hsym_z : (Val.sym σ₀ τ₀).totalSymCount σ = 0 := by
          simp [Val.totalSymCount, beq_false_of_ne hσ]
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
    have hv_zero : v.totalSymCount σ = 0 := by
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
  | freshSharedLoan hlook _ hupd _ _ =>
    exact UnsharedSymUnique.of_single_update_same_counts hu hlook hupd
      (fun _ => rfl) (fun _ => Nat.zero_le _) (fun _ h => by simpa [Val.containsSym] using h)
  | reborrowMutBorrow hlook _ hupd _ _ _ =>
    have hu_mid := UnsharedSymUnique.of_single_update_same_counts hu hlook hupd
      (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ h => by simpa [Val.containsSym] using h)
    exact hu_mid.set_unnamed (fun _ => rfl)
  | freshSharedBorrow _ _ =>
    exact hu.set_unnamed (fun _ => rfl)
  | @reborrowSharedLoan Ω_a Ω₁ Ω₂ h_loan ℓ₀ ℓ₁ v v_keep v_fresh _ _ hlook hpart _ _ hupd _ hrew _ _ _ _ =>
    intro x σ hpos
    obtain ⟨hrew_u, hrew_t, hrew_a⟩ := hrew.symCounts_eq σ
    obtain ⟨hupd_u, hupd_ta⟩ := State.symCounts_of_update_loanShr hlook hupd σ
    have hpos_a : 1 ≤ Ω_a.varUnsharedSymCount x σ := by
      change 1 ≤ Ω₂.varUnsharedSymCount x σ at hpos
      rw [hrew_u x, hupd_u x] at hpos
      exact hpos
    obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
    have hnf : ¬ Ω_a.FreshSym σ := fun hf => by
      have hz := (State.freshSym_iff_counts_zero Ω_a σ).mp hf |>.1 (.var x)
      omega
    have hv_no := State.lookup_loanShr_containsSym_false_of_unsharedSymUnique hu hpos_a hlook
    obtain ⟨hkeep_no, hfresh_no⟩ := hpart.containsSym_false_of_not_freshSym hv_no hnf
    obtain ⟨hupd_t, hupd_a⟩ := hupd_ta hv_no hfresh_no
    refine ⟨?_, fun id hne => ?_, ?_⟩
    · change Ω₂.idTotalSymCount (.var x) σ = 1
      rw [hrew_t (.var x), hupd_t (.var x), htot_a]
    · change Ω₂.idTotalSymCount id σ = 0
      rw [hrew_t id, hupd_t id, hother_a id hne]
    · intro B hB
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact hrew_a (hupd_a habs_a) B hB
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
  | @reborrowSharedBorrow Ω_a Ω₁ Ω₂ h_loan ℓ₀ ℓ₁ v v_keep v_fresh _ _ hloan hpart _ _ hupd hrew _ _ _ =>
    intro x σ hpos
    obtain ⟨hrew_u, hrew_t, hrew_a⟩ := hrew.symCounts_eq σ
    obtain ⟨hupd_u, hupd_ta⟩ := State.symCounts_of_update_loanShr hloan hupd σ
    have hpos_a : 1 ≤ Ω_a.varUnsharedSymCount x σ := by
      change 1 ≤ Ω₂.varUnsharedSymCount x σ at hpos
      rw [hrew_u x, hupd_u x] at hpos
      exact hpos
    obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
    have hnf : ¬ Ω_a.FreshSym σ := fun hf => by
      have hz := (State.freshSym_iff_counts_zero Ω_a σ).mp hf |>.1 (.var x)
      omega
    have hv_no := State.lookup_loanShr_containsSym_false_of_unsharedSymUnique hu hpos_a hloan
    obtain ⟨hkeep_no, hfresh_no⟩ := hpart.containsSym_false_of_not_freshSym hv_no hnf
    obtain ⟨hupd_t, hupd_a⟩ := hupd_ta hv_no hkeep_no
    refine ⟨?_, fun id hne => ?_, ?_⟩
    · change Ω₂.idTotalSymCount (.var x) σ = 1
      rw [hrew_t (.var x), hupd_t (.var x), htot_a]
    · change Ω₂.idTotalSymCount id σ = 0
      rw [hrew_t id, hupd_t id, hother_a id hne]
    · intro B hB
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact hrew_a (hupd_a habs_a) B hB
      · simp [RegionAbs.containsSym, Val.containsSym, hfresh_no]
  | splitSharedLoan _ hlook _ hupd _ _ hrew _ =>
    have hu₁ := UnsharedSymUnique.of_single_update_same_counts hu hlook hupd
      (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ h => by simpa [Val.containsSym] using h)
    exact hrew.preserves_unsharedSymUnique hu₁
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
      simp only [Val.totalSymCount, beq_self_eq_true, ↓reduceIte] at htot_upd
      omega
    · simpa [State.idTotalSymCount, hne_id id hx] using hother id hx

private theorem ifSymbolic_preserves (hrval : RvalEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {op : Operand} {v : Val} {σ : SymId}
    (hΩ_l : Ω_l.isConcrete)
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
    EvalOp.preserves_rel hrval hrel (EvalOp.llbcPlus_iff_llbcSharp.mpr heval)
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
      StateRel Ω_l Ω_r →
      SymEvalStmt prog Ω_r s S →
      SimStepOutcome prog n Ω_l s S := by
  induction n with
  | zero =>
    intro Ω_l _ s _ hΩ_l _ _
    exact Or.inl (.zero Ω_l s)
  | succ k ih_fuel =>
    intro Ω_l Ω_r s S hΩ_l hrel heval
    refine @SymEvalStmt.rec prog
      (fun Ω_r s S _ =>
        ∀ (Ω_l : State), Ω_l.isConcrete → StateRel Ω_l Ω_r → SimStepOutcome prog (k + 1) Ω_l s S)
      (fun S₀ s₁ S _ =>
        ∀ (r₀ : Outcome) (Ω₁_l Ω₁_r : State),
          (r₀, Ω₁_r) ∈ S₀ →
          Ω₁_l.isConcrete →
          StateRel Ω₁_l Ω₁_r →
          (r₀ = .unit → SimStepOutcome prog (k + 1) Ω₁_l s₁ S) ∧
          (r₀ ≠ .unit → (r₀, Ω₁_r) ∈ S))
      (fun _ _ _ _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
      Ω_r s S heval Ω_l hΩ_l hrel
    · -- reorg
      intro Ω₀_r Ω₁_r s S hreorg _ ih Ω_l hΩ_l hrel₀
      obtain ⟨Ω₁_l, hreorg_l, hrel₁⟩ := hhyp.reorg_preserves hrel₀ hreorg
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      exact (ih Ω₁_l hΩ₁_l hrel₁).of_reorgStar hreorg_l
    · -- skip
      intro Ω₀_r Ω_l hΩ_l hrel₀
      exact Or.inr (Or.inr ⟨.unit, Ω_l, Ω₀_r, by decide, .skip k Ω_l, hrel₀, List.mem_singleton.mpr rfl⟩)
    · -- seq
      intro Ω₀_r s₀ s₁ S₀ S _ _ ih₀ ih_cont Ω_l hΩ_l hrel₀
      rcases ih₀ Ω_l hΩ_l hrel₀ with hdiv₀ | ⟨Ω₁_l, hpanic₀⟩ | ⟨r₀, Ω₁_l, Ω₁_r, hr₀_np, heval₀_l, hrel₁, hmem₀⟩
      · exact Or.inl (.seqDiv hdiv₀)
      · exact Or.inr (Or.inl ⟨Ω₁_l, .seqPropagate (by decide) hpanic₀⟩)
      · have hΩ₁_l : Ω₁_l.isConcrete := (StepEvalStmt.to_llbc_of_isConcrete hΩ_l heval₀_l).1 _ _ rfl
        obtain ⟨hunit, hnonunit⟩ := ih_cont r₀ Ω₁_l Ω₁_r hmem₀ hΩ₁_l hrel₁
        by_cases hr₀ : r₀ = .unit
        · subst hr₀
          rcases hunit rfl with hdiv₁ | ⟨Ω₂_l, hpanic₁⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval₁_l, hrel₂, hmem⟩
          · exact Or.inl (.seqUnit heval₀_l hdiv₁)
          · exact Or.inr (Or.inl ⟨Ω₂_l, .seqUnit heval₀_l hpanic₁⟩)
          · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .seqUnit heval₀_l heval₁_l, hrel₂, hmem⟩)
        · exact Or.inr (Or.inr ⟨r₀, Ω₁_l, Ω₁_r, hr₀_np, .seqPropagate hr₀ heval₀_l, hrel₁, hnonunit hr₀⟩)
    · -- ifTrue
      intro Ω₀_r Ω'_r op s₀ s₁ S hcond _ ih Ω_l hΩ_l hrel₀
      obtain ⟨Ω₁_l, Ω'_l, hreorg_l, hcond_l, hrel'⟩ := hhyp.ifTrue_preserves hrel₀ hcond
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      have hΩ'_l := (EvalOp.to_llbc_of_isConcrete hΩ₁_l hcond_l).2.1
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases ih Ω'_l hΩ'_l hrel' with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
      · exact Or.inl (.ifTrue hcond_l hdiv)
      · exact Or.inr (Or.inl ⟨Ω₂_l, .ifTrue hcond_l hpanic⟩)
      · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .ifTrue hcond_l heval_l, hrel₂, hmem⟩)
    · -- ifFalse
      intro Ω₀_r Ω'_r op s₀ s₁ S hcond _ ih Ω_l hΩ_l hrel₀
      obtain ⟨Ω₁_l, Ω'_l, hreorg_l, hcond_l, hrel'⟩ := hhyp.ifFalse_preserves hrel₀ hcond
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      have hΩ'_l := (EvalOp.to_llbc_of_isConcrete hΩ₁_l hcond_l).2.1
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases ih Ω'_l hΩ'_l hrel' with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
      · exact Or.inl (.ifFalse hcond_l hdiv)
      · exact Or.inr (Or.inl ⟨Ω₂_l, .ifFalse hcond_l hpanic⟩)
      · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .ifFalse hcond_l heval_l, hrel₂, hmem⟩)
    · -- ifSymbolic
      intro Ω₀_r Ω'_r op v σ s₀ s₁ S₀ S₁ hcond hsym _ _ ih₀ ih₁ Ω_l hΩ_l hrel₀
      obtain ⟨Ω₁_l, Ω'_l, hreorg_l, hbranch⟩ := hhyp.ifSymbolic_preserves hΩ_l hrel₀ hcond hsym
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases hbranch with ⟨hcond_t, hrel_t⟩ | ⟨hcond_f, hrel_f⟩
      · have hΩ'_l := (EvalOp.to_llbc_of_isConcrete hΩ₁_l hcond_t).2.1
        apply SimStepOutcome.mono_branches (S₁ := S₀) _ (fun _ h => List.mem_append_left S₁ h)
        rcases ih₀ Ω'_l hΩ'_l hrel_t with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
        · exact Or.inl (.ifTrue hcond_t hdiv)
        · exact Or.inr (Or.inl ⟨Ω₂_l, .ifTrue hcond_t hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .ifTrue hcond_t heval_l, hrel₂, hmem⟩)
      · have hΩ'_l := (EvalOp.to_llbc_of_isConcrete hΩ₁_l hcond_f).2.1
        apply SimStepOutcome.mono_branches (S₁ := S₁) _ (fun _ h => List.mem_append_right S₀ h)
        rcases ih₁ Ω'_l hΩ'_l hrel_f with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
        · exact Or.inl (.ifFalse hcond_f hdiv)
        · exact Or.inr (Or.inl ⟨Ω₂_l, .ifFalse hcond_f hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .ifFalse hcond_f heval_l, hrel₂, hmem⟩)
    · -- matchSum
      intro Ω₀_r p s₀ s₁ s_b v_r S hread hbranch _ ih Ω_l hΩ_l hrel₀
      obtain ⟨Ω₁_l, v_l, hreorg_l, hread_l, hbranch_l, hrel₁⟩ :=
        hhyp.matchSum_preserves hrel₀ hread hbranch
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases ih Ω₁_l hΩ₁_l hrel₁ with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
      · exact Or.inl (.matchSum hread_l hbranch_l hdiv)
      · exact Or.inr (Or.inl ⟨Ω₂_l, .matchSum hread_l hbranch_l hpanic⟩)
      · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .matchSum hread_l hbranch_l heval_l, hrel₂, hmem⟩)
    · -- matchSymbolic
      intro Ω₀_r p v_r σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ hread hsym hfresh₀ hfresh₁ _ _ ih₀ ih₁ Ω_l hΩ_l hrel₀
      obtain ⟨Ω₁_l, v_l, hreorg_l, hread_l, hbranch⟩ :=
        hhyp.matchSymbolic_preserves hΩ_l hrel₀ hread hsym hfresh₀ hfresh₁
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases hbranch with ⟨hbranch_l, hrel_l⟩ | ⟨hbranch_r, hrel_r⟩
      · apply SimStepOutcome.mono_branches (S₁ := S₀) _ (fun _ h => List.mem_append_left S₁ h)
        rcases ih₀ Ω₁_l hΩ₁_l hrel_l with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
        · exact Or.inl (.matchSum hread_l hbranch_l hdiv)
        · exact Or.inr (Or.inl ⟨Ω₂_l, .matchSum hread_l hbranch_l hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .matchSum hread_l hbranch_l heval_l, hrel₂, hmem⟩)
      · apply SimStepOutcome.mono_branches (S₁ := S₁) _ (fun _ h => List.mem_append_right S₀ h)
        rcases ih₁ Ω₁_l hΩ₁_l hrel_r with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
        · exact Or.inl (.matchSum hread_l hbranch_r hdiv)
        · exact Or.inr (Or.inl ⟨Ω₂_l, .matchSum hread_l hbranch_r hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .matchSum hread_l hbranch_r heval_l, hrel₂, hmem⟩)
    · -- output
      intro Ω₀_r p v_r v'_r hread hcopy Ω_l hΩ_l hrel₀
      obtain ⟨Ω₁_l, v_l, v'_l, hreorg_l, hread_l, hcopy_l, hrel₁⟩ :=
        hhyp.output_preserves hrel₀ hread hcopy
      apply SimStepOutcome.of_reorgStar hreorg_l
      exact Or.inr (Or.inr ⟨.unit, Ω₁_l, Ω₀_r, by decide, .output hread_l hcopy_l, hrel₁, List.mem_singleton.mpr rfl⟩)
    · -- assign
      intro Ω₀_r Ω'_r Ω''_r p rv h_r v_r v_p_r u_r hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v Ω_l hΩ_l hrel₀
      obtain ⟨Ω₁_l, Ω'_l, Ω''_l, h_l, v_l, v_p_l, u_l, hreorg_l, hrv_l, hres_l, hlook_l, hover_l, hupd_l, hfresh_l, hsize_p_l, hsize_v_l, hrel_fin⟩ :=
        hhyp.assign_preserves hΩ_l hrel₀ hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v
      apply SimStepOutcome.of_reorgStar hreorg_l
      exact Or.inr (Or.inr ⟨.unit, Ω''_l.set (.unnamed u_l) v_p_l, Ω''_r.set (.unnamed u_r) v_p_r,
        by decide, .assign hrv_l hres_l hlook_l hover_l hupd_l hfresh_l hsize_p_l hsize_v_l,
        hrel_fin, List.mem_singleton.mpr rfl⟩)
    · -- ret
      intro Ω₀_r Ω_l hΩ_l hrel₀
      exact Or.inr (Or.inr ⟨.ret, Ω_l, Ω₀_r, by decide, .ret k Ω_l, hrel₀, List.mem_singleton.mpr rfl⟩)
    · -- panic
      intro _ Ω_l _ _
      exact Or.inr (Or.inl ⟨Ω_l, .panic k Ω_l⟩)
    · -- brk
      intro Ω₀_r i Ω_l hΩ_l hrel₀
      exact Or.inr (Or.inr ⟨.brk i, Ω_l, Ω₀_r, by nofun, .brk k Ω_l i, hrel₀, List.mem_singleton.mpr rfl⟩)
    · -- cont
      intro Ω₀_r i Ω_l hΩ_l hrel₀
      exact Or.inr (Or.inr ⟨.cont i, Ω_l, Ω₀_r, by nofun, .cont k Ω_l i, hrel₀, List.mem_singleton.mpr rfl⟩)
    · -- loop
      intro Ω₀_r s_body S_body S _ hcont ih_body _ Ω_l hΩ_l hrel₀
      rcases ih_body Ω_l hΩ_l hrel₀ with hdiv_b | ⟨Ω₁_l, hpanic_b⟩ | ⟨r₀, Ω₁_l, Ω₁_r, hr₀_np, heval_b, hrel₁, hmem_b⟩
      · exact Or.inl (.loopDiv hdiv_b)
      · exact Or.inr (Or.inl ⟨Ω₁_l, .loopPanic hpanic_b⟩)
      · rcases hcont.mem_cases hmem_b with
          ⟨rfl, hmem_s⟩ | ⟨i, rfl, hmem_s⟩ | ⟨rfl, S_loop, hloop_r, hsub_loop⟩ |
          ⟨i, rfl, hmem_s⟩ | ⟨rfl, _⟩ | ⟨rfl, hmem_s⟩
        · exact Or.inr (Or.inr ⟨.unit, Ω₁_l, Ω₁_r, by decide, .loopBreakInner heval_b, hrel₁, hmem_s⟩)
        · exact Or.inr (Or.inr ⟨.brk i, Ω₁_l, Ω₁_r, by nofun, .loopBreakOuter heval_b, hrel₁, hmem_s⟩)
        · have hΩ₁_l : Ω₁_l.isConcrete := (StepEvalStmt.to_llbc_of_isConcrete hΩ_l heval_b).1 _ _ rfl
          rcases ih_fuel hΩ₁_l hrel₁ hloop_r with hdiv_l | ⟨Ω₂_l, hpanic_l⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem_l⟩
          · exact Or.inl (.loopContinueInner heval_b hdiv_l)
          · exact Or.inr (Or.inl ⟨Ω₂_l, .loopContinueInner heval_b hpanic_l⟩)
          · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .loopContinueInner heval_b heval_l, hrel₂, hsub_loop (r, Ω₂_r) hmem_l⟩)
        · exact Or.inr (Or.inr ⟨.cont i, Ω₁_l, Ω₁_r, by nofun, .loopContinueOuter heval_b, hrel₁, hmem_s⟩)
        · exact False.elim (hr₀_np rfl)
        · exact Or.inr (Or.inr ⟨.ret, Ω₁_l, Ω₁_r, by decide, .loopReturn heval_b, hrel₁, hmem_s⟩)
    · -- callSymbolic
      intro Ω₀_r Ω_n Ω_abs Ω'_r dest fnName args fd argVals As v_out v_p h u
        hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v Ω_l hΩ_l hrel₀
      have hfd_mem : fd ∈ prog := List.mem_of_find?_eq_some hfd
      exact hhyp.callSymbolic_preserves (hbc fd hfd_mem) (fun hΩ_b => ih_fuel hΩ_b) hΩ_l hrel₀
        hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
    · -- join
      intro Ω₀_r s S₀ S _ hjoin _ ih Ω_l hΩ_l hrel₀
      rcases ih Ω_l hΩ_l hrel₀ with hdiv | hpanic | ⟨r, Ω₁_l, Ω₀_post, hr_np, heval_l, hrel₁, hmem₀⟩
      · exact Or.inl hdiv
      · exact Or.inr (Or.inl hpanic)
      · obtain ⟨Ω₁_r, hmem, hrel_join⟩ := hjoin r Ω₀_post hmem₀
        exact Or.inr (Or.inr ⟨r, Ω₁_l, Ω₁_r, hr_np, heval_l, StateRel.trans hrel₁ hrel_join, hmem⟩)
    · -- loopFixpoint
      intro Ω₀_r Ω_inv s_body S_body S_exit S hinit hbody hinv hexit hcont ih_body _ Ω_l hΩ_l hrel₀
      rcases ih_body Ω_l hΩ_l (StateRel.trans hrel₀ hinit) with
        hdiv_b | ⟨Ω₁_l, hpanic_b⟩ | ⟨r₀, Ω₁_l, Ω₁_r, hr₀_np, heval_b, hrel₁, hmem_b⟩
      · exact Or.inl (.loopDiv hdiv_b)
      · exact Or.inr (Or.inl ⟨Ω₁_l, .loopPanic hpanic_b⟩)
      · rcases hinv r₀ Ω₁_r hmem_b with ⟨rfl, hrel_inv⟩ | hmem_exit
        · have hloop_inv : SymEvalStmt prog Ω_inv (.loop s_body) S :=
            .loopFixpoint (.refl Ω_inv) hbody hinv hexit hcont
          have hΩ₁_l : Ω₁_l.isConcrete := (StepEvalStmt.to_llbc_of_isConcrete hΩ_l heval_b).1 _ _ rfl
          rcases ih_fuel hΩ₁_l (StateRel.trans hrel₁ hrel_inv) hloop_inv with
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
            rcases ih_fuel hΩ₁_l hrel₁ hloop_r with hdiv_l | ⟨Ω₂_l, hpanic_l⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem_l⟩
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
      intro Ω₀_r rest S₁ S_rest s₁ _ _ ih₁ ih_rest r₀ Ω₁_l Ω₁_r hmem hΩ₁_l hrel₁
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        refine ⟨fun _ => (ih₁ Ω₁_l hΩ₁_l hrel₁).mono_branches (fun _ h => List.mem_append_left S_rest h),
                fun hne => False.elim (hne rfl)⟩
      · obtain ⟨hunit, hnonunit⟩ := ih_rest r₀ Ω₁_l Ω₁_r htl hΩ₁_l hrel₁
        refine ⟨fun hr₀ => (hunit hr₀).mono_branches (fun _ h => List.mem_append_right S₁ h),
                fun hr₀ => List.mem_append_right S₁ (hnonunit hr₀)⟩
    · -- SymEvalCont.consNonUnit
      intro r_hd Ω₀_r rest S_rest s₁ hr_hd _ ih_rest r₀ Ω₁_l Ω₁_r hmem hΩ₁_l hrel₁
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact ⟨fun heq => False.elim (hr_hd heq), fun _ => List.mem_cons_self⟩
      · obtain ⟨hunit, hnonunit⟩ := ih_rest r₀ Ω₁_l Ω₁_r htl hΩ₁_l hrel₁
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
  rcases forward_simulation_llbcSharp_to_llbcPlus hhyp hbc n hΩ hrel heval with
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
  rcases forward_simulation_llbcSharp_to_llbc hhyp hbc hconc hrel heval n with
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
