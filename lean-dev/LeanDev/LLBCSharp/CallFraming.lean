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
import LeanDev.Simulations
import LeanDev.PL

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
  | symbolic hnoBor _ _ =>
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
  | shared _ _ _ _ _ =>
    cases hproj with
    | ignore hnoReg =>
      simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
      simp [Val.flattenProjInput, projInputBorrows, hnoReg.1]
    | shared _ =>
      simp [Val.flattenProjInput, projInputBorrows]
  | «mut» _ _ _ _ =>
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
  | symbolic hnoBor _ _ =>
    exact ⟨.ignored _, .ignore (Ty.containsRegion_false_of_hasBorrows_false hnoBor ρ)⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨v'₀, h₀⟩ := ih₀
    obtain ⟨v'₁, h₁⟩ := ih₁
    exact ⟨.pair v'₀ v'₁, .pair h₀ h₁⟩
  | @shared ℓ ρ' τ₀ _ _ _ hnoBor _ _ _ =>
    by_cases h : ρ == ρ'
    · have heq := eq_of_beq h
      subst heq
      exact ⟨.borrowShr ℓ, .shared hnoBor⟩
    · have hnoReg : (Ty.ref ρ' τ₀).containsRegion ρ = Bool.false := by
        simp only [Ty.containsRegion, Bool.or_eq_false_iff]
        exact ⟨Bool.eq_false_iff.mpr h, Ty.containsRegion_false_of_hasBorrows_false hnoBor ρ⟩
      exact ⟨.ignored (.ref ρ' τ₀), .ignore hnoReg⟩
  | @«mut» ℓ v₀ ρ' τ₀ _ hnoBor hplain _ =>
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
  | symbolic _ hplain _ => exact hplain
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
    simp only [Val.isPlainVal, ih₀ hnoBor.1, ih₁ hnoBor.2, Bool.and_self]
  | shared _ _ _ _ _ => simp [Ty.hasBorrows] at hnoBor
  | «mut» _ _ _ _ => simp [Ty.hasBorrows] at hnoBor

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
        canEnd := A₀.canEnd && A₁.canEnd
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
    region abstraction `A` when `¬ Ω.containsBorrowShrRes ℓ_ext`. -/
theorem StateRel.absEndAndClearSharedLoanSym {Ω : State} {A : RegionAbs}
    {ℓ_ext : Loan} {σ_ext : SymId} {τ : Ty} {pre suf : List Val}
    (hA : Ω.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.loanShr ℓ_ext (.sym σ_ext τ)] ++ suf)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ_ext) :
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
    StateRel.absEndSharedLoan rfl hlook hnoBor hupd
  let A₁ : RegionAbs := { A with vals := pre ++ [.sym σ_ext τ] ++ suf }
  have hA₁ : (Ω.updateAbsVals A.absId (pre ++ [.sym σ_ext τ] ++ suf)).findAbs? A₁.absId = some A₁ :=
    State.findAbs?_updateAbsVals_self hA (pre ++ [.sym σ_ext τ] ++ suf)
  have hstep₂ : StateRel (Ω.updateAbsVals A.absId (pre ++ [.sym σ_ext τ] ++ suf))
      ((Ω.updateAbsVals A.absId (pre ++ [.sym σ_ext τ] ++ suf)).updateAbsVals A.absId (pre ++ suf)) :=
    StateRel.absClearValue (A := A₁) hA₁ rfl rfl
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

/-- Under `ReborrowExtSpec vals_reb vals_ext vals_rem vals_in`, if no shared loan `.loanShr ℓ v ∈ vals_rem`
    has any remaining shared/reserved borrow in `Ω`, then `pre ++ vals_rem ++ suf` refines to
    `pre ++ vals_in ++ suf` inside region abstraction `A` via `StateRel`. -/
theorem ReborrowExtSpec.clearSharedLoans {vals_reb vals_ext vals_rem vals_in : List Val}
    (hspec : ReborrowExtSpec vals_reb vals_ext vals_rem vals_in) :
    ∀ {Ω : State} {A : RegionAbs} {pre suf : List Val},
      Ω.findAbs? A.absId = some A →
      A.vals = pre ++ vals_rem ++ suf →
      (∀ ℓ v, .loanShr ℓ v ∈ vals_rem → ¬ Ω.containsBorrowShrRes ℓ) →
      StateRel Ω (Ω.updateAbsVals A.absId (pre ++ vals_in ++ suf)) := by
  induction hspec with
  | empty =>
    intro Ω A pre suf hA hvals _
    apply StateRel.absPerm hA
    rw [hvals]
  | mutBorrow ℓ₀ ℓ_ext τ =>
    intro Ω A pre suf hA hvals _
    apply StateRel.absPerm hA
    rw [hvals]
  | sharedBorrow ℓ₀ ℓ_ext σ_ext τ =>
    intro Ω A pre suf hA hvals hnoBor
    have hvals' : A.vals = (pre ++ [.borrowShr ℓ₀]) ++ [.loanShr ℓ_ext (.sym σ_ext τ)] ++ suf := by
      simpa [List.append_assoc] using hvals
    have hnoBor_ext : ¬ Ω.containsBorrowShrRes ℓ_ext :=
      hnoBor ℓ_ext (.sym σ_ext τ) (by simp)
    have hstep := StateRel.absEndAndClearSharedLoanSym hA hvals' hnoBor_ext
    simpa [List.append_assoc] using hstep
  | @append reb₀ ext₀ rem₀ in₀ reb₁ ext₁ rem₁ in₁ h₀ h₁ ih₀ ih₁ =>
    intro Ω A pre suf hA hvals hnoBor
    have hvals₀ : A.vals = pre ++ rem₀ ++ (rem₁ ++ suf) := by
      simpa [List.append_assoc] using hvals
    have hnoBor₀ : ∀ ℓ v, .loanShr ℓ v ∈ rem₀ → ¬ Ω.containsBorrowShrRes ℓ :=
      fun ℓ v hmem => hnoBor ℓ v (List.mem_append_left rem₁ hmem)
    have hstep₀ := ih₀ hA hvals₀ hnoBor₀
    let vals_mid := pre ++ in₀ ++ (rem₁ ++ suf)
    let Ω_mid := Ω.updateAbsVals A.absId vals_mid
    let A_mid : RegionAbs := { A with vals := vals_mid }
    have hA_mid : Ω_mid.findAbs? A_mid.absId = some A_mid :=
      State.findAbs?_updateAbsVals_self hA vals_mid
    have hvals_mid : A_mid.vals = (pre ++ in₀) ++ rem₁ ++ suf := by
      simp [A_mid, vals_mid, List.append_assoc]
    have hsub_mid : ∀ v ∈ vals_mid, v ∈ A.vals := by
      intro v hv
      rw [hvals₀]
      rcases List.mem_append.mp hv with hpre_in₀ | hrem₁_suf
      · rcases List.mem_append.mp hpre_in₀ with hpre | hin₀
        · exact List.mem_append_left _ (List.mem_append_left _ hpre)
        · exact List.mem_append_left _ (List.mem_append_right _ (h₀.subset_rem_of_in v hin₀))
      · exact List.mem_append_right _ hrem₁_suf
    have hnoBor₁ : ∀ ℓ v, .loanShr ℓ v ∈ rem₁ → ¬ Ω_mid.containsBorrowShrRes ℓ := by
      intro ℓ v hmem
      exact State.not_containsBorrowShrRes_updateAbsVals_sublist hA hsub_mid
        (hnoBor ℓ v (List.mem_append_right rem₀ hmem))
    have hstep₁ := ih₁ hA_mid hvals_mid hnoBor₁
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
    (hne : A_reb.absId ≠ A_final.absId)
    (hvals_reb : A_reb.vals = vals_reb)
    (hvals_final : A_final.vals = vals_out ++ vals_ext)
    (hfresh_sig : ((Ω.removeAbs A_reb.absId).removeAbs A_final.absId).FreshAbsId absId_sig)
    (hnoBor : ∀ ℓ v, .loanShr ℓ v ∈ vals_rem →
      ¬ (((Ω.removeAbs A_reb.absId).removeAbs A_final.absId).pushAbs
          { absId := absId_sig
            regions := A_reb.regions ++ A_final.regions
            canEnd := A_reb.canEnd && A_final.canEnd
            vals := vals_rem ++ vals_out }).containsBorrowShrRes ℓ) :
    let Ω_rem := (Ω.removeAbs A_reb.absId).removeAbs A_final.absId
    let A_merged : RegionAbs :=
      { absId := absId_sig
        regions := A_reb.regions ++ A_final.regions
        canEnd := A_reb.canEnd && A_final.canEnd
        vals := vals_rem ++ vals_out }
    StateRel Ω
      ((Ω_rem.pushAbs A_merged).updateAbsVals absId_sig (vals_in ++ vals_out)) := by
  intro Ω_rem A_merged
  have hmerge : MergeAbs A_reb A_final A_merged :=
    hspec.mergeAbs A_reb A_final absId_sig vals_out hvals_reb hvals_final
  have hstep₁ : StateRel Ω (Ω_rem.pushAbs A_merged) :=
    StateRel.mergeAbs hA_reb hA_final hne hmerge
  have hfind_merged : (Ω_rem.pushAbs A_merged).findAbs? A_merged.absId = some A_merged := by
    simp only [State.findAbs?, State.pushAbs]
    rw [List.find?_append]
    have hnone : Ω_rem.abs.find? (fun B => B.absId == A_merged.absId) = none := by
      rw [List.find?_eq_none]
      intro B hB hEq
      exact hfresh_sig ⟨B, hB, eq_of_beq hEq⟩
    simp [hnone]
  have hvals_merged : A_merged.vals = [] ++ vals_rem ++ vals_out := rfl
  have hstep₂ := hspec.clearSharedLoans hfind_merged hvals_merged hnoBor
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
    (hsize : v₀.sizeof = τ.sizeof)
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
  have hlook₂ : (Ω₁.pushAbs A_reb).lookup h = some (.borrowMut ℓ_ext v₀) := by
    rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
        State.lookup_self_of_update_not_insideAbs hnotAbs hlook hupd₁]
  have hstep₂ : StateRel (Ω₁.pushAbs A_reb) (Ω₂.pushAbs A_in) :=
    StateRel.le_reborrow_mutBorrow_abs hlook₂ hfreshLoan_in hupd₂ hfreshAnon₂ hfreshAbs_in hsize
  have hlook_step : (Ω₂.pushAbs A_in).lookup (.step h .borrowMut) = some v₀ := by
    have hlook_h : (Ω₂.pushAbs A_in).lookup h = some (.borrowMut ℓ_in v₀) := by
      rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
          State.lookup_self_of_update_not_insideAbs hnotAbs hlook₂ hupd₂]
    simp [State.lookup, hlook_h]
  have hstep₃ : StateRel (Ω₂.pushAbs A_in) Ω₃ :=
    StateRel.toSymbolic hlook_step hplain hfreshSym_in hupd₃ hsize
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
    (hsize : v_shr.sizeof = τ.sizeof)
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
      (Ω₁.pushAbs { absId := absId_reb, regions := [ρ], vals := [.borrowShr ℓ₀, .loanShr ℓ_ext (.sym σ_ext τ)] }).update h (.borrowShr ℓ_in) = some Ω₂) :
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
    StateRel.reborrowSharedBorrow hloan hplain hlook hfreshLoan_ext hfreshSym_ext hfreshAbs_reb hupd₁ hsize
  have hfind_reb : (Ω₁.pushAbs A_reb).findAbs? absId_reb = some A_reb := by
    have hfresh₁ : Ω₁.FreshAbsId absId_reb := by
      have habs_eq := State.update_abs_eq_of_not_insideAbs hnotAbs hupd₁
      rintro ⟨B, hB, hEq⟩
      rw [habs_eq] at hB
      exact hfreshAbs_reb ⟨B, hB, hEq⟩
    simp only [State.findAbs?, State.pushAbs]
    rw [List.find?_append]
    have hnone : Ω₁.abs.find? (fun B => B.absId == absId_reb) = none := by
      rw [List.find?_eq_none]
      intro B hB hEq
      exact hfresh₁ ⟨B, hB, eq_of_beq hEq⟩
    simp [hnone, A_reb]
  have hloan_ext : (Ω₁.pushAbs A_reb).lookup (.abs absId_reb 1) = some (.loanShr ℓ_ext (.sym σ_ext τ)) := by
    simp [State.lookup, hfind_reb, A_reb]
  have hbor_ext : (Ω₁.pushAbs A_reb).lookup h = some (.borrowShr ℓ_ext) := by
    rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
        State.lookup_self_of_update_not_insideAbs hnotAbs hlook hupd₁]
  have hstep₂ : StateRel (Ω₁.pushAbs A_reb) (Ω₂.pushAbs A_in) :=
    StateRel.reborrowSharedBorrow hloan_ext rfl hbor_ext hfreshLoan_in hfreshSym_in hfreshAbs_in hupd₂ rfl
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
  | symbolic hnoBor _ _ =>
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
  | @shared ℓ₀ ρ₀ τ₀ _ _ _ _ _ _ _ =>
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
  | @«mut» ℓ₀ v₀ ρ₀ τ₀ _ _ _ _ =>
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
    (hupd : Ω_l.update h (.sym σ .bool) = some Ω_r) :
    StateRel Ω_l (Ω_r.substSym σ (.lit (.bool b))) :=
  StateRel.of_update_self hlook (State.substSym_of_update_sym hfresh hupd rfl)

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
    (hsize₀ : v₀.sizeof = τ₀.sizeof)
    (hupd : Ω_l.update h (.sym σ (.sum τ₀ τ₁)) = some Ω_r) :
    StateRel Ω_l (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁)) := by
  have hupd_sub : Ω_l.update (.step h .left) (.sym σ₀ τ₀) =
      some (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁)) := by
    simp only [State.update, hlook]
    exact State.substSym_of_update_sym hfresh hupd rfl
  have hlook_sub : Ω_l.lookup (.step h .left) = some v₀ := by
    simp [State.lookup, hlook]
  exact StateRel.toSymbolic hlook_sub hplain₀ hfresh₀ hupd_sub hsize₀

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
    (hsize₁ : v₁.sizeof = τ₁.sizeof)
    (hupd : Ω_l.update h (.sym σ (.sum τ₀ τ₁)) = some Ω_r) :
    StateRel Ω_l (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)) := by
  have hupd_sub : Ω_l.update (.step h .right) (.sym σ₁ τ₁) =
      some (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)) := by
    simp only [State.update, hlook]
    exact State.substSym_of_update_sym hfresh hupd rfl
  have hlook_sub : Ω_l.lookup (.step h .right) = some v₁ := by
    simp [State.lookup, hlook]
  exact StateRel.toSymbolic hlook_sub hplain₁ hfresh₁ hupd_sub hsize₁

/-! ## 5. Inductive Forward Simulation (`LLBC# → LLBC+ → LLBC`, Lemma D.5 & Theorem 4.1) -/

/-- Multi-step reorganization star closure `Ω₀ ⊢_m^* Ω₁`. -/
inductive ReorgStar (m : SymMode) : State → State → Prop where
  | refl (Ω : State) :
      ReorgStar m Ω Ω
  | step {Ω₀ Ω₁ Ω₂ : State}
      (hhead : Reorg m Ω₀ Ω₁)
      (htail : ReorgStar m Ω₁ Ω₂) :
      ReorgStar m Ω₀ Ω₂

/-- Prepending `ReorgStar m Ω₀ Ω₁` to `StepEvalStmt m prog (n + 1) Ω₁ s res`. -/
theorem StepEvalStmt.reorgStar {m : SymMode} {prog : Prog} {n : Nat}
    {Ω₀ Ω₁ : State} {s : Stmt} {res : StepResult}
    (hreorg : ReorgStar m Ω₀ Ω₁)
    (heval : StepEvalStmt m prog (n + 1) Ω₁ s res) :
    StepEvalStmt m prog (n + 1) Ω₀ s res := by
  induction hreorg with
  | refl _ => exact heval
  | step hhead _ ih => exact .reorg hhead (ih heval)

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
        StateRel Ω_body_l Ω_body_r →
        SymEvalStmt prog Ω_body_r s_body S_body →
        SimStepOutcome prog k Ω_body_l s_body S_body) →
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
        StateRel Ω_l Ω_r →
        EvalOp .llbcSharp Ω_r op v Ω'_r →
        v.stripLoans = .sym σ .bool →
        ∃ Ω₁_l Ω'_l,
          ReorgStar .llbcPlus Ω_l Ω₁_l ∧
          ((EvalOp .llbcPlus Ω₁_l op .true Ω'_l ∧ StateRel Ω'_l (Ω'_r.substSym σ .true)) ∨
           (EvalOp .llbcPlus Ω₁_l op .false Ω'_l ∧ StateRel Ω'_l (Ω'_r.substSym σ .false))))
    (hmatchSym :
      ∀ {Ω_l Ω_r : State} {p : Place} {v_r : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt},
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
          StateRel Ω_body_l Ω_body_r →
          SymEvalStmt prog Ω_body_r s_body S_body →
          SimStepOutcome prog k Ω_body_l s_body S_body) →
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
  assign_preserves := fun {Ω_l _ _ _ _ _ _ _ _ _} hrel hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v => by
    obtain ⟨v_l, Ω'_l, hrv_l, hval_rel⟩ :=
      EvalRval.preserves_rel hrval hrel (EvalRval.llbcPlus_iff_llbcSharp.mpr hrv)
    have hwrite_r : AssignWrite _ _ _ _ :=
      ⟨_, _, _, _, hres, hlook, hoverwrite, hupd, hfresh, rfl, hsize_p, hsize_v⟩
    obtain ⟨_, ⟨h_l, v_p_l, Ω''_l, u_l, hres_l, hlook_l, hover_l, hupd_l, hfresh_l, rfl, hsize_p_l, hsize_v_l⟩, hrel_out⟩ :=
      AssignWrite.preserves_rel hval_rel hwrite_r
    exact ⟨Ω_l, Ω'_l, Ω''_l, h_l, v_l, v_p_l, u_l, .refl Ω_l, hrv_l, hres_l, hlook_l, hover_l,
      hupd_l, hfresh_l, hsize_p_l, hsize_v_l, hrel_out⟩
  callSymbolic_preserves := hcallSym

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
      StateRel Ω_l Ω_r →
      SymEvalStmt prog Ω_r s S →
      SimStepOutcome prog n Ω_l s S := by
  induction n with
  | zero =>
    intro Ω_l _ s _ _ _
    exact Or.inl (.zero Ω_l s)
  | succ k ih_fuel =>
    intro Ω_l Ω_r s S hrel heval
    refine @SymEvalStmt.rec prog
      (fun Ω_r s S _ =>
        ∀ (Ω_l : State), StateRel Ω_l Ω_r → SimStepOutcome prog (k + 1) Ω_l s S)
      (fun S₀ s₁ S _ =>
        ∀ (r₀ : Outcome) (Ω₁_l Ω₁_r : State),
          (r₀, Ω₁_r) ∈ S₀ →
          StateRel Ω₁_l Ω₁_r →
          (r₀ = .unit → SimStepOutcome prog (k + 1) Ω₁_l s₁ S) ∧
          (r₀ ≠ .unit → (r₀, Ω₁_r) ∈ S))
      (fun _ _ _ _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
      Ω_r s S heval Ω_l hrel
    · -- reorg
      intro Ω₀_r Ω₁_r s S hreorg _ ih Ω_l hrel₀
      obtain ⟨Ω₁_l, hreorg_l, hrel₁⟩ := hhyp.reorg_preserves hrel₀ hreorg
      exact (ih Ω₁_l hrel₁).of_reorgStar hreorg_l
    · -- skip
      intro Ω₀_r Ω_l hrel₀
      exact Or.inr (Or.inr ⟨.unit, Ω_l, Ω₀_r, by decide, .skip k Ω_l, hrel₀, List.mem_singleton.mpr rfl⟩)
    · -- seq
      intro Ω₀_r s₀ s₁ S₀ S _ _ ih₀ ih_cont Ω_l hrel₀
      rcases ih₀ Ω_l hrel₀ with hdiv₀ | ⟨Ω₁_l, hpanic₀⟩ | ⟨r₀, Ω₁_l, Ω₁_r, hr₀_np, heval₀_l, hrel₁, hmem₀⟩
      · exact Or.inl (.seqDiv hdiv₀)
      · exact Or.inr (Or.inl ⟨Ω₁_l, .seqPropagate (by decide) hpanic₀⟩)
      · obtain ⟨hunit, hnonunit⟩ := ih_cont r₀ Ω₁_l Ω₁_r hmem₀ hrel₁
        by_cases hr₀ : r₀ = .unit
        · subst hr₀
          rcases hunit rfl with hdiv₁ | ⟨Ω₂_l, hpanic₁⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval₁_l, hrel₂, hmem⟩
          · exact Or.inl (.seqUnit heval₀_l hdiv₁)
          · exact Or.inr (Or.inl ⟨Ω₂_l, .seqUnit heval₀_l hpanic₁⟩)
          · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .seqUnit heval₀_l heval₁_l, hrel₂, hmem⟩)
        · exact Or.inr (Or.inr ⟨r₀, Ω₁_l, Ω₁_r, hr₀_np, .seqPropagate hr₀ heval₀_l, hrel₁, hnonunit hr₀⟩)
    · -- ifTrue
      intro Ω₀_r Ω'_r op s₀ s₁ S hcond _ ih Ω_l hrel₀
      obtain ⟨Ω₁_l, Ω'_l, hreorg_l, hcond_l, hrel'⟩ := hhyp.ifTrue_preserves hrel₀ hcond
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases ih Ω'_l hrel' with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
      · exact Or.inl (.ifTrue hcond_l hdiv)
      · exact Or.inr (Or.inl ⟨Ω₂_l, .ifTrue hcond_l hpanic⟩)
      · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .ifTrue hcond_l heval_l, hrel₂, hmem⟩)
    · -- ifFalse
      intro Ω₀_r Ω'_r op s₀ s₁ S hcond _ ih Ω_l hrel₀
      obtain ⟨Ω₁_l, Ω'_l, hreorg_l, hcond_l, hrel'⟩ := hhyp.ifFalse_preserves hrel₀ hcond
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases ih Ω'_l hrel' with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
      · exact Or.inl (.ifFalse hcond_l hdiv)
      · exact Or.inr (Or.inl ⟨Ω₂_l, .ifFalse hcond_l hpanic⟩)
      · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .ifFalse hcond_l heval_l, hrel₂, hmem⟩)
    · -- ifSymbolic
      intro Ω₀_r Ω'_r op v σ s₀ s₁ S₀ S₁ hcond hsym _ _ ih₀ ih₁ Ω_l hrel₀
      obtain ⟨Ω₁_l, Ω'_l, hreorg_l, hbranch⟩ := hhyp.ifSymbolic_preserves hrel₀ hcond hsym
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases hbranch with ⟨hcond_t, hrel_t⟩ | ⟨hcond_f, hrel_f⟩
      · apply SimStepOutcome.mono_branches (S₁ := S₀) _ (fun _ h => List.mem_append_left S₁ h)
        rcases ih₀ Ω'_l hrel_t with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
        · exact Or.inl (.ifTrue hcond_t hdiv)
        · exact Or.inr (Or.inl ⟨Ω₂_l, .ifTrue hcond_t hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .ifTrue hcond_t heval_l, hrel₂, hmem⟩)
      · apply SimStepOutcome.mono_branches (S₁ := S₁) _ (fun _ h => List.mem_append_right S₀ h)
        rcases ih₁ Ω'_l hrel_f with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
        · exact Or.inl (.ifFalse hcond_f hdiv)
        · exact Or.inr (Or.inl ⟨Ω₂_l, .ifFalse hcond_f hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .ifFalse hcond_f heval_l, hrel₂, hmem⟩)
    · -- matchSum
      intro Ω₀_r p s₀ s₁ s_b v_r S hread hbranch _ ih Ω_l hrel₀
      obtain ⟨Ω₁_l, v_l, hreorg_l, hread_l, hbranch_l, hrel₁⟩ :=
        hhyp.matchSum_preserves hrel₀ hread hbranch
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases ih Ω₁_l hrel₁ with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
      · exact Or.inl (.matchSum hread_l hbranch_l hdiv)
      · exact Or.inr (Or.inl ⟨Ω₂_l, .matchSum hread_l hbranch_l hpanic⟩)
      · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .matchSum hread_l hbranch_l heval_l, hrel₂, hmem⟩)
    · -- matchSymbolic
      intro Ω₀_r p v_r σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ hread hsym hfresh₀ hfresh₁ _ _ ih₀ ih₁ Ω_l hrel₀
      obtain ⟨Ω₁_l, v_l, hreorg_l, hread_l, hbranch⟩ :=
        hhyp.matchSymbolic_preserves hrel₀ hread hsym hfresh₀ hfresh₁
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases hbranch with ⟨hbranch_l, hrel_l⟩ | ⟨hbranch_r, hrel_r⟩
      · apply SimStepOutcome.mono_branches (S₁ := S₀) _ (fun _ h => List.mem_append_left S₁ h)
        rcases ih₀ Ω₁_l hrel_l with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
        · exact Or.inl (.matchSum hread_l hbranch_l hdiv)
        · exact Or.inr (Or.inl ⟨Ω₂_l, .matchSum hread_l hbranch_l hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .matchSum hread_l hbranch_l heval_l, hrel₂, hmem⟩)
      · apply SimStepOutcome.mono_branches (S₁ := S₁) _ (fun _ h => List.mem_append_right S₀ h)
        rcases ih₁ Ω₁_l hrel_r with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
        · exact Or.inl (.matchSum hread_l hbranch_r hdiv)
        · exact Or.inr (Or.inl ⟨Ω₂_l, .matchSum hread_l hbranch_r hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .matchSum hread_l hbranch_r heval_l, hrel₂, hmem⟩)
    · -- output
      intro Ω₀_r p v_r v'_r hread hcopy Ω_l hrel₀
      obtain ⟨Ω₁_l, v_l, v'_l, hreorg_l, hread_l, hcopy_l, hrel₁⟩ :=
        hhyp.output_preserves hrel₀ hread hcopy
      apply SimStepOutcome.of_reorgStar hreorg_l
      exact Or.inr (Or.inr ⟨.unit, Ω₁_l, Ω₀_r, by decide, .output hread_l hcopy_l, hrel₁, List.mem_singleton.mpr rfl⟩)
    · -- assign
      intro Ω₀_r Ω'_r Ω''_r p rv h_r v_r v_p_r u_r hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v Ω_l hrel₀
      obtain ⟨Ω₁_l, Ω'_l, Ω''_l, h_l, v_l, v_p_l, u_l, hreorg_l, hrv_l, hres_l, hlook_l, hover_l, hupd_l, hfresh_l, hsize_p_l, hsize_v_l, hrel_fin⟩ :=
        hhyp.assign_preserves hrel₀ hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v
      apply SimStepOutcome.of_reorgStar hreorg_l
      exact Or.inr (Or.inr ⟨.unit, Ω''_l.set (.unnamed u_l) v_p_l, Ω''_r.set (.unnamed u_r) v_p_r,
        by decide, .assign hrv_l hres_l hlook_l hover_l hupd_l hfresh_l hsize_p_l hsize_v_l,
        hrel_fin, List.mem_singleton.mpr rfl⟩)
    · -- ret
      intro Ω₀_r Ω_l hrel₀
      exact Or.inr (Or.inr ⟨.ret, Ω_l, Ω₀_r, by decide, .ret k Ω_l, hrel₀, List.mem_singleton.mpr rfl⟩)
    · -- panic
      intro _ Ω_l _
      exact Or.inr (Or.inl ⟨Ω_l, .panic k Ω_l⟩)
    · -- brk
      intro Ω₀_r i Ω_l hrel₀
      exact Or.inr (Or.inr ⟨.brk i, Ω_l, Ω₀_r, by nofun, .brk k Ω_l i, hrel₀, List.mem_singleton.mpr rfl⟩)
    · -- cont
      intro Ω₀_r i Ω_l hrel₀
      exact Or.inr (Or.inr ⟨.cont i, Ω_l, Ω₀_r, by nofun, .cont k Ω_l i, hrel₀, List.mem_singleton.mpr rfl⟩)
    · -- loop
      intro Ω₀_r s_body S_body S _ hcont ih_body _ Ω_l hrel₀
      rcases ih_body Ω_l hrel₀ with hdiv_b | ⟨Ω₁_l, hpanic_b⟩ | ⟨r₀, Ω₁_l, Ω₁_r, hr₀_np, heval_b, hrel₁, hmem_b⟩
      · exact Or.inl (.loopDiv hdiv_b)
      · exact Or.inr (Or.inl ⟨Ω₁_l, .loopPanic hpanic_b⟩)
      · rcases hcont.mem_cases hmem_b with
          ⟨rfl, hmem_s⟩ | ⟨i, rfl, hmem_s⟩ | ⟨rfl, S_loop, hloop_r, hsub_loop⟩ |
          ⟨i, rfl, hmem_s⟩ | ⟨rfl, _⟩ | ⟨rfl, hmem_s⟩
        · exact Or.inr (Or.inr ⟨.unit, Ω₁_l, Ω₁_r, by decide, .loopBreakInner heval_b, hrel₁, hmem_s⟩)
        · exact Or.inr (Or.inr ⟨.brk i, Ω₁_l, Ω₁_r, by nofun, .loopBreakOuter heval_b, hrel₁, hmem_s⟩)
        · rcases ih_fuel hrel₁ hloop_r with hdiv_l | ⟨Ω₂_l, hpanic_l⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem_l⟩
          · exact Or.inl (.loopContinueInner heval_b hdiv_l)
          · exact Or.inr (Or.inl ⟨Ω₂_l, .loopContinueInner heval_b hpanic_l⟩)
          · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .loopContinueInner heval_b heval_l, hrel₂, hsub_loop (r, Ω₂_r) hmem_l⟩)
        · exact Or.inr (Or.inr ⟨.cont i, Ω₁_l, Ω₁_r, by nofun, .loopContinueOuter heval_b, hrel₁, hmem_s⟩)
        · exact False.elim (hr₀_np rfl)
        · exact Or.inr (Or.inr ⟨.ret, Ω₁_l, Ω₁_r, by decide, .loopReturn heval_b, hrel₁, hmem_s⟩)
    · -- callSymbolic
      intro Ω₀_r Ω_n Ω_abs Ω'_r dest fnName args fd argVals As v_out v_p h u
        hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v Ω_l hrel₀
      have hfd_mem : fd ∈ prog := List.mem_of_find?_eq_some hfd
      exact hhyp.callSymbolic_preserves (hbc fd hfd_mem) ih_fuel hrel₀
        hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
    · -- SymEvalCont.nil
      intro _ _ _ _ hmem
      nomatch hmem
    · -- SymEvalCont.consUnit
      intro Ω₀_r rest S₁ S_rest s₁ _ _ ih₁ ih_rest r₀ Ω₁_l Ω₁_r hmem hrel₁
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        refine ⟨fun _ => (ih₁ Ω₁_l hrel₁).mono_branches (fun _ h => List.mem_append_left S_rest h),
                fun hne => False.elim (hne rfl)⟩
      · obtain ⟨hunit, hnonunit⟩ := ih_rest r₀ Ω₁_l Ω₁_r htl hrel₁
        refine ⟨fun hr₀ => (hunit hr₀).mono_branches (fun _ h => List.mem_append_right S₁ h),
                fun hr₀ => List.mem_append_right S₁ (hnonunit hr₀)⟩
    · -- SymEvalCont.consNonUnit
      intro r_hd Ω₀_r rest S_rest s₁ hr_hd _ ih_rest r₀ Ω₁_l Ω₁_r hmem hrel₁
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact ⟨fun heq => False.elim (hr_hd heq), fun _ => List.mem_cons_self⟩
      · obtain ⟨hunit, hnonunit⟩ := ih_rest r₀ Ω₁_l Ω₁_r htl hrel₁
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
  rcases forward_simulation_llbcSharp_to_llbcPlus hhyp hbc n hrel heval with
    hdiv | ⟨Ω₁, hpanic⟩ | ⟨r, Ω₁, Ω₁_sharp, hr, hdone, hrel₁, hmem⟩
  · exact Or.inl ((stepEvalStmt_llbcPlus_iff_llbc hΩ).mp hdiv)
  · exact Or.inr (Or.inl ⟨Ω₁, (stepEvalStmt_llbcPlus_iff_llbc hΩ).mp hpanic⟩)
  · exact Or.inr (Or.inr ⟨r, Ω₁, Ω₁_sharp, hr, (stepEvalStmt_llbcPlus_iff_llbc hΩ).mp hdone, hrel₁, hmem⟩)

/-! ## 6. End-to-End Soundness of Borrow-Checked Programs (`BorrowChecks` + `PL → LLBC`, Theorem 4.2) -/

/-- Composed state relation between a `PL` state `Ω_pl` and a pure `LeanDev.LLBC.State` `Ω_llbc`
    via an intermediate pure `HLPL` state `Ω_hlpl`. -/
def PLLLBCRel (Ω_pl : LeanDev.PL.State) (Ω_llbc : LeanDev.LLBC.State) : Prop :=
  Ω_llbc.isLLBC ∧
  ∃ Ω_hlpl : LeanDev.LLBC.State,
    Ω_hlpl.isHLPL ∧
    LeanDev.PL.PLHLPLRel Ω_pl Ω_hlpl ∧
    LeanDev.LLBC.StateRel Ω_hlpl Ω_llbc

/-- Composed step-result relation between `LeanDev.PL.StepResult` and `LeanDev.LLBC.StepResult`. -/
inductive PLLLBCStepResultRel : LeanDev.PL.StepResult → LeanDev.LLBC.StepResult → Prop where
  | div : PLLLBCStepResultRel .div .div
  | done (r : LeanDev.LLBC.Outcome) {Ω_pl : LeanDev.PL.State} {Ω_llbc : LeanDev.LLBC.State} :
      PLLLBCRel Ω_pl Ω_llbc →
      PLLLBCStepResultRel (.done (LeanDev.PL.compileOutcome r) Ω_pl) (.done r Ω_llbc)

/-- Forward simulation from `LeanDev.LLBC` to `LeanDev.PL` across `PLLLBCRel`. -/
theorem stepEvalStmt_llbc_to_pl
    {prog : LeanDev.LLBC.Prog} {n : Nat} {Ω_pl : LeanDev.PL.State} {Ω_llbc : LeanDev.LLBC.State}
    {s : LeanDev.LLBC.Stmt} {res_llbc : LeanDev.LLBC.StepResult}
    (hrel : PLLLBCRel Ω_pl Ω_llbc)
    (heval : LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc) :
    ∃ res_pl,
      LeanDev.PL.StepEvalStmt (LeanDev.PL.compileLLBCToPLProg prog) n Ω_pl
        (LeanDev.PL.compileLLBCToPLStmt s) res_pl ∧
      PLLLBCStepResultRel res_pl res_llbc := by
  rcases hrel with ⟨hLLBC, Ω_hlpl, hHLPL, hPL, hStateRel⟩
  obtain ⟨hdone_r, res_hlpl, hdone_l, heval_hlpl, hrel_hlpl⟩ :=
    LeanDev.LLBC.stepEvalStmt_llbc_to_hlpl hHLPL hLLBC hStateRel heval
  obtain ⟨res_pl, heval_pl, hrel_pl⟩ :=
    LeanDev.PL.stepEvalStmt_hlpl_to_pl hPL heval_hlpl
  refine ⟨res_pl, heval_pl, ?_⟩
  cases hrel_hlpl with
  | div =>
    cases hrel_pl with
    | div => exact .div
  | @done r Ω'_hlpl Ω'_llbc hStateRel' =>
    cases hrel_pl with
    | @done _ Ω'_pl _ hPL' =>
      exact .done r ⟨hdone_r r Ω'_llbc rfl, Ω'_hlpl, hdone_l r Ω'_hlpl rfl, hPL', hStateRel'⟩

/-- **Theorem 4.1 on Compiled `LeanDev.LLBC.State` (`forward_simulation_llbcSharp_to_llbc_compiled`)**:
    Given `Ω_llbc.isLLBC`, `StateRel (compileState Ω_llbc) Ω_sharp`, and
    `SymEvalStmt (compileProg prog) Ω_sharp (compileStmt s) S`, for every fuel `n` there exists
    a pure `LeanDev.LLBC` evaluation `LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc`
    that either diverges, panics, or terminates in a state `Ω₁_llbc` refining a branch in `S`. -/
theorem forward_simulation_llbcSharp_to_llbc_compiled
    {prog : LeanDev.LLBC.Prog} {Ω_llbc : LeanDev.LLBC.State} {Ω_sharp : State}
    {s : LeanDev.LLBC.Stmt} {S : List (Outcome × State)}
    (hhyp : SimPreservationHyp (compileProg prog))
    (hbc : ∀ fd ∈ compileProg prog, BorrowChecks (compileProg prog) fd)
    (hLLBC : Ω_llbc.isLLBC)
    (hrel : StateRel (compileState Ω_llbc) Ω_sharp)
    (heval : SymEvalStmt (compileProg prog) Ω_sharp (compileStmt s) S)
    (n : Nat) :
    LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s .div ∨
    (∃ Ω₁_llbc, Ω₁_llbc.isLLBC ∧
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done .panic Ω₁_llbc)) ∨
    (∃ r Ω₁_llbc Ω₁_sharp,
      r ≠ .panic ∧
      Ω₁_llbc.isLLBC ∧
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done r Ω₁_llbc) ∧
      StateRel (compileState Ω₁_llbc) Ω₁_sharp ∧
      (compileOutcome r, Ω₁_sharp) ∈ S) := by
  have hconc : (compileState Ω_llbc).isConcrete := compileState_isConcrete Ω_llbc
  rcases forward_simulation_llbcSharp_to_llbc hhyp hbc hconc hrel heval n with
    hdiv | ⟨Ω₁, hpanic⟩ | ⟨r_sharp, Ω₁, Ω₁_sharp, hr_np, hdone, hrel₁, hmem⟩
  · obtain ⟨res, _, hres_eq, heval_llbc⟩ := hdiv.to_llbc hLLBC
    simp only [decompileProg_compileProg, decompileStmt_compileStmt] at heval_llbc
    cases res <;> simp [compileStepResult] at hres_eq
    exact Or.inl heval_llbc
  · obtain ⟨res, hdone_llbc, hres_eq, heval_llbc⟩ := hpanic.to_llbc hLLBC
    simp only [decompileProg_compileProg, decompileStmt_compileStmt] at heval_llbc
    cases res with
    | div => simp [compileStepResult] at hres_eq
    | done r₀ Ω₁_llbc =>
      simp [compileStepResult] at hres_eq
      rcases hres_eq with ⟨hr_eq, hS_eq⟩
      cases r₀ <;> simp [compileOutcome] at hr_eq
      exact Or.inr (Or.inl ⟨Ω₁_llbc, hdone_llbc .panic Ω₁_llbc rfl, heval_llbc⟩)
  · obtain ⟨res, hdone_llbc, hres_eq, heval_llbc⟩ := hdone.to_llbc hLLBC
    simp only [decompileProg_compileProg, decompileStmt_compileStmt] at heval_llbc
    cases res with
    | div => simp [compileStepResult] at hres_eq
    | done r₀ Ω₁_llbc =>
      simp [compileStepResult] at hres_eq
      rcases hres_eq with ⟨hr_eq, hS_eq⟩
      subst hr_eq; subst hS_eq
      have hr₀_np : r₀ ≠ .panic := fun h => hr_np (by subst h; rfl)
      exact Or.inr (Or.inr ⟨r₀, Ω₁_llbc, Ω₁_sharp, hr₀_np,
        hdone_llbc r₀ Ω₁_llbc rfl, heval_llbc, hrel₁, hmem⟩)

/-- **Theorem 4.2 (`backward_simulation_pl_to_llbc_of_borrowChecks`, Section 4 of arXiv:2404.02680)**:
    Given a borrow-checked program `compileProg prog` (`∀ fd ∈ compileProg prog, BorrowChecks (compileProg prog) fd`),
    related concrete states `PLLLBCRel Ω_pl Ω_llbc`, and a symbolic evaluation certificate
    `SymEvalStmt (compileProg prog) Ω_sharp (compileStmt s) S` from `StateRel (compileState Ω_llbc) Ω_sharp`,
    any `PL` execution `Ω_pl ⊢_{pl} compileLLBCToPLStmt s ⇝^n res_pl` is safe and corresponds to
    an `LLBC` execution `Ω_llbc ⊢_{llbc} s ⇝^n res_llbc` satisfying `PLLLBCStepResultRel res_pl res_llbc`:
    1. Either both `PL` and `LLBC` diverge (`res_pl = .div` and `Ω_llbc ⊢_{llbc} s ⇝^n .div`),
    2. Or both `PL` and `LLBC` panic (`res_pl = .done .panic Ω₁_pl` and `Ω_llbc ⊢_{llbc} s ⇝^n (.done .panic Ω₁_llbc)` with `PLLLBCRel Ω₁_pl Ω₁_llbc`),
    3. Or both `PL` and `LLBC` terminate with a non-panic outcome `r` (`res_pl = .done (compileOutcome r) Ω₁_pl` and
       `Ω_llbc ⊢_{llbc} s ⇝^n (.done r Ω₁_llbc)`) with `PLLLBCRel Ω₁_pl Ω₁_llbc` and `StateRel (compileState Ω₁_llbc) Ω₁_sharp`
       for some branch `(compileOutcome r, Ω₁_sharp) ∈ S`. -/
theorem backward_simulation_pl_to_llbc_of_borrowChecks
    {prog : LeanDev.LLBC.Prog} {n : Nat}
    {Ω_pl : LeanDev.PL.State} {Ω_llbc : LeanDev.LLBC.State} {Ω_sharp : State}
    {s : LeanDev.LLBC.Stmt} {S : List (Outcome × State)} {res_pl : LeanDev.PL.StepResult}
    (hhyp : SimPreservationHyp (compileProg prog))
    (hbc : ∀ fd ∈ compileProg prog, BorrowChecks (compileProg prog) fd)
    (hrel_pl : PLLLBCRel Ω_pl Ω_llbc)
    (hrel_sharp : StateRel (compileState Ω_llbc) Ω_sharp)
    (heval_sharp : SymEvalStmt (compileProg prog) Ω_sharp (compileStmt s) S)
    (heval_pl : LeanDev.PL.StepEvalStmt (LeanDev.PL.compileLLBCToPLProg prog) n Ω_pl
      (LeanDev.PL.compileLLBCToPLStmt s) res_pl) :
    (res_pl = .div ∧ LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s .div) ∨
    (∃ Ω₁_pl Ω₁_llbc,
      res_pl = .done .panic Ω₁_pl ∧
      PLLLBCRel Ω₁_pl Ω₁_llbc ∧
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done .panic Ω₁_llbc)) ∨
    (∃ r Ω₁_pl Ω₁_llbc Ω₁_sharp,
      r ≠ .panic ∧
      res_pl = .done (LeanDev.PL.compileOutcome r) Ω₁_pl ∧
      PLLLBCRel Ω₁_pl Ω₁_llbc ∧
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done r Ω₁_llbc) ∧
      StateRel (compileState Ω₁_llbc) Ω₁_sharp ∧
      (compileOutcome r, Ω₁_sharp) ∈ S) := by
  rcases forward_simulation_llbcSharp_to_llbc_compiled hhyp hbc hrel_pl.1 hrel_sharp heval_sharp n with
    hdiv_llbc | ⟨Ω₁_llbc, _, hpanic_llbc⟩ | ⟨r, Ω₁_llbc, Ω₁_sharp, hr_np, _, hdone_llbc, hrel₁_sharp, hmem⟩
  · obtain ⟨res_pl₀, heval_pl₀, hres_rel⟩ := stepEvalStmt_llbc_to_pl hrel_pl hdiv_llbc
    have heq := LeanDev.PL.StepEvalStmt.deterministic heval_pl heval_pl₀
    subst heq
    cases hres_rel with
    | div => exact Or.inl ⟨rfl, hdiv_llbc⟩
  · obtain ⟨res_pl₀, heval_pl₀, hres_rel⟩ := stepEvalStmt_llbc_to_pl hrel_pl hpanic_llbc
    have heq := LeanDev.PL.StepEvalStmt.deterministic heval_pl heval_pl₀
    subst heq
    cases hres_rel with
    | @done _ Ω₁_pl _ hrel₁_pl =>
      exact Or.inr (Or.inl ⟨Ω₁_pl, Ω₁_llbc, rfl, hrel₁_pl, hpanic_llbc⟩)
  · obtain ⟨res_pl₀, heval_pl₀, hres_rel⟩ := stepEvalStmt_llbc_to_pl hrel_pl hdone_llbc
    have heq := LeanDev.PL.StepEvalStmt.deterministic heval_pl heval_pl₀
    subst heq
    cases hres_rel with
    | @done _ Ω₁_pl _ hrel₁_pl =>
      exact Or.inr (Or.inr ⟨r, Ω₁_pl, Ω₁_llbc, Ω₁_sharp, hr_np, rfl, hrel₁_pl, hdone_llbc, hrel₁_sharp, hmem⟩)

end LeanDev.LLBCSharp
