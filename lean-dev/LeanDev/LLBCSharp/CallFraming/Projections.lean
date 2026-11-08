/-
  Call-Site Framing, Symbolic Branch Instantiation, Inductive Forward Simulation (`LLBC# → LLBC+ → LLBC`),
  and End-to-End Soundness of Symbolic Borrow Checking (`BorrowChecks` → `PL → LLBC`)
  (Section 4, Theorems 4.1 & 4.2, and Appendix D, Lemmas D.5, D.6, D.7 of arXiv:2404.02680).
-/
import LeanDev.LLBCSharp.Reorg.Base
-- import LeanDev.LLBCSharp.SubstAndFrame.Frame
import LeanDev.LLBCSharp.Join.MarkedState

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
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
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
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

private theorem hasNoBorrows_of_isPlainVal {v : Val}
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
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

/-- Canonical list of active input borrows projected from argument `v` of parameter type `τ`
    for region `ρ` (`flattenProjInput (proj_input ρ (v : τ))`, Figure 41). -/
def projInputBorrows (ρ : RegionVar) : Val → Ty → List Val
  | .pair v₀ v₁, .pair τ₀ τ₁ => projInputBorrows ρ v₀ τ₀ ++ projInputBorrows ρ v₁ τ₁
  | .borrowShr ℓ τ, .ref ρ' _ => if ρ == ρ' then [.borrowShr ℓ τ] else []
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
    | borrowShr ℓ τ => simp [projInputBorrows, hnoReg.1]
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
      exact ⟨.borrowShr ℓ τ₀, .shared hnoBor⟩
    · have hnoReg : (Ty.ref ρ' τ₀).containsRegion ρ = Bool.false := by
        simp only [Ty.containsRegion, Bool.or_eq_false_iff]
        exact ⟨Bool.eq_false_iff.mpr h, Ty.containsRegion_false_of_hasBorrows_false hnoBor ρ⟩
      exact ⟨.ignored (.ref ρ' τ₀), .ignore hnoReg⟩
  | @«mut» ℓ v₀ ρ' τ₀ _ hnoBor hplain _ _ =>
    by_cases h : ρ == ρ'
    · have heq := eq_of_beq h
      subst heq
      exact ⟨.borrowMut ℓ (.ignored τ₀), .mut (hasNoBorrows_of_isPlainVal hplain)⟩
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
        [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)]
        [.borrowShr ℓ_ext τ]
        [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)]
        [.borrowShr ℓ₀ τ]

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
    have hA₀_eq : { A₀ with vals := pre₀ ++ [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)] ++ suf₀ } = A₀ := by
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
    region abstraction `A` when `¬ S.Ω.containsBorrowShrRes ℓ_ext` and `ℓ_ext` becomes fresh. -/
theorem StateRelEnv.absEndAndClearSharedLoanSym {S : EnvState} {A : RegionAbs}
    {ℓ_ext : Loan} {σ_ext : SymId} {τ : Ty} {pre suf : List Val}
    (hA : S.findAbs? A.absId = some A)
    (huniq : S.UniqueAbsAt A.absId)
    (hvals : A.vals = pre ++ [.loanShr ℓ_ext (.sym σ_ext τ)] ++ suf)
    (hnoBor : ¬ S.Ω.containsBorrowShrRes ℓ_ext)
    (hfreshLoan : (S.Ω.updateAbsVals A.absId (pre ++ [.sym σ_ext τ] ++ suf)).FreshLoan ℓ_ext) :
    StateRelEnv S (S.stepTo (S.Ω.updateAbsVals A.absId (pre ++ suf)) S.ρ) := by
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
  have hlook : S.lookup (.abs A.absId idx) = some (.loanShr ℓ_ext (.sym σ_ext τ)) := by
    simp [EnvState.lookup, State.lookup, show S.Ω.findAbs? A.absId = some A from hA, hget]
  have hupd : S.Ω.update (.abs A.absId idx) (.sym σ_ext τ) =
      some (S.Ω.updateAbsVals A.absId (pre ++ [.sym σ_ext τ] ++ suf)) := by
    simp [State.update, show S.Ω.findAbs? A.absId = some A from hA, hidx_lt, hset_eq]
  let S₁ := S.stepTo (S.Ω.updateAbsVals A.absId (pre ++ [.sym σ_ext τ] ++ suf)) S.ρ
  have hstep₁ : StateRelEnv S S₁ :=
    StateRelEnv.absEndSharedLoan rfl hlook hnoBor hupd hfreshLoan huniq
  let A₁ : RegionAbs := { A with vals := pre ++ [.sym σ_ext τ] ++ suf }
  have hA₁ : S₁.findAbs? A₁.absId = some A₁ :=
    State.findAbs?_updateAbsVals_self hA (pre ++ [Val.sym σ_ext τ] ++ suf)
  have huniq₁ : S₁.UniqueAbsAt A₁.absId :=
    (State.uniqueAbsAt_updateAbsVals S.Ω A.absId (pre ++ [Val.sym σ_ext τ] ++ suf) A.absId).mpr huniq
  have hstep₂ : StateRelEnv S₁
      (S₁.stepTo (S₁.Ω.updateAbsVals A.absId (pre ++ suf)) S₁.ρ) :=
    StateRelEnv.absClearValue (A := A₁) hA₁ rfl rfl huniq₁
  dsimp only [S₁, EnvState.stepTo] at hstep₂
  rw [State.updateAbsVals_updateAbsVals] at hstep₂
  exact StateRelEnv.trans hstep₁ hstep₂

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

theorem countP_le_of_sublist {α : Type _} (p : α → Bool) {l₁ l₂ : List α}
    (h : List.Sublist l₁ l₂) : l₁.countP p ≤ l₂.countP p := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.countP_cons]; split <;> omega
  | cons_cons a _ ih => simp only [List.countP_cons]; split <;> omega

theorem containsLoan_of_containsBorrowShrRes_val {v : Val} {ℓ : Loan}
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

theorem containsLoan_of_containsBorrowShrRes_abs {A : RegionAbs} {ℓ : Loan}
    (h : A.containsBorrowShrRes ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  simp only [RegionAbs.containsBorrowShrRes, RegionAbs.containsLoan, List.any_eq_true] at h ⊢
  obtain ⟨v, hv, hcon⟩ := h
  exact ⟨v, hv, containsLoan_of_containsBorrowShrRes_val hcon⟩

theorem eq_of_mem_list_of_countP_le_one {xs : List RegionAbs} {A B : RegionAbs}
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

theorem eq_of_mem_abs_of_uniqueAbsAt {Ω : State} {A B : RegionAbs}
    (hA : Ω.findAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (hB : B ∈ Ω.abs) (hId : B.absId = A.absId) : B = A :=
  eq_of_mem_list_of_countP_le_one huniq (List.mem_of_find?_eq_some hA) hB hId

theorem State.freshLoan_removeAbs_updateAbsVals_self {Ω : State} {absId : AbsId}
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
    occurs nowhere outside `A` (`(S.Ω.removeAbs A.absId).FreshLoan ℓ`) and at most once in `A.vals`,
    then `pre ++ vals_rem ++ suf` refines to `pre ++ vals_in ++ suf` inside region abstraction `A` via `StateRelEnv`
    without modifying `S.ρ`. -/
theorem ReborrowExtSpec.clearSharedLoans {vals_reb vals_ext vals_rem vals_in : List Val}
    (hspec : ReborrowExtSpec vals_reb vals_ext vals_rem vals_in) :
    ∀ {S : EnvState} {A : RegionAbs} {pre suf : List Val},
      S.findAbs? A.absId = some A →
      S.UniqueAbsAt A.absId →
      A.vals = pre ++ vals_rem ++ suf →
      (∀ ℓ v, .loanShr ℓ v ∈ vals_rem →
        (S.Ω.removeAbs A.absId).FreshLoan ℓ ∧
        A.vals.countP (fun u => u.containsLoan ℓ) ≤ 1) →
      StateRelEnv S (S.stepTo (S.Ω.updateAbsVals A.absId (pre ++ vals_in ++ suf)) S.ρ) := by
  induction hspec with
  | empty =>
    intro S A pre suf hA huniq hvals _
    rw [← hvals, State.updateAbsVals_self_of_findAbs? hA huniq]
    cases S; exact StateRelEnv.refl _
  | mutBorrow ℓ₀ ℓ_ext τ =>
    intro S A pre suf hA huniq hvals _
    rw [← hvals, State.updateAbsVals_self_of_findAbs? hA huniq]
    cases S; exact StateRelEnv.refl _
  | sharedBorrow ℓ₀ ℓ_ext σ_ext τ =>
    intro S A pre suf hA huniq hvals hfreshShr
    have hvals' : A.vals = (pre ++ [Val.borrowShr ℓ₀ τ]) ++ [Val.loanShr ℓ_ext (.sym σ_ext τ)] ++ suf := by
      simpa [List.append_assoc] using hvals
    obtain ⟨hf_rem, hcnt⟩ := hfreshShr ℓ_ext (.sym σ_ext τ) (by simp)
    have hcnt' : ((pre ++ [Val.borrowShr ℓ₀ τ]).countP (fun u => u.containsLoan ℓ_ext)) + 1 +
        (suf.countP (fun u => u.containsLoan ℓ_ext)) ≤ 1 := by
      rw [hvals'] at hcnt
      simp only [List.countP_append, List.countP_cons, List.countP_nil, Val.containsLoan,
        beq_self_eq_true, ↓reduceIte, Bool.true_or] at hcnt ⊢
      omega
    have hpre_zero : ∀ u ∈ pre ++ [Val.borrowShr ℓ₀ τ], u.containsLoan ℓ_ext = Bool.false := by
      have hz : (pre ++ [Val.borrowShr ℓ₀ τ]).countP (fun u => u.containsLoan ℓ_ext) = 0 := by omega
      intro u hu
      simpa using List.countP_eq_zero.mp hz u hu
    have hsuf_zero : ∀ u ∈ suf, u.containsLoan ℓ_ext = Bool.false := by
      have hz : suf.countP (fun u => u.containsLoan ℓ_ext) = 0 := by omega
      intro u hu
      simpa using List.countP_eq_zero.mp hz u hu
    have hnoBor_ext : ¬ S.Ω.containsBorrowShrRes ℓ_ext := by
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
    have hfresh_upd : (S.Ω.updateAbsVals A.absId ((pre ++ [Val.borrowShr ℓ₀ τ]) ++ [Val.sym σ_ext τ] ++ suf)).FreshLoan ℓ_ext := by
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
    have hstep := StateRelEnv.absEndAndClearSharedLoanSym hA huniq hvals' hnoBor_ext hfresh_upd
    simpa [List.append_assoc] using hstep
  | @append reb₀ ext₀ rem₀ in₀ reb₁ ext₁ rem₁ in₁ h₀ h₁ ih₀ ih₁ =>
    intro S A pre suf hA huniq hvals hfreshShr
    have hvals₀ : A.vals = pre ++ rem₀ ++ (rem₁ ++ suf) := by
      simpa [List.append_assoc] using hvals
    have hfresh₀ : ∀ ℓ v, .loanShr ℓ v ∈ rem₀ →
        (S.Ω.removeAbs A.absId).FreshLoan ℓ ∧ A.vals.countP (fun u => u.containsLoan ℓ) ≤ 1 :=
      fun ℓ v hmem => hfreshShr ℓ v (List.mem_append_left rem₁ hmem)
    have hstep₀ := ih₀ hA huniq hvals₀ hfresh₀
    let vals_mid := pre ++ in₀ ++ (rem₁ ++ suf)
    let S_mid := S.stepTo (S.Ω.updateAbsVals A.absId vals_mid) S.ρ
    let A_mid : RegionAbs := { A with vals := vals_mid }
    have hA_mid : S_mid.findAbs? A_mid.absId = some A_mid :=
      State.findAbs?_updateAbsVals_self hA vals_mid
    have huniq_mid : S_mid.UniqueAbsAt A_mid.absId :=
      (State.uniqueAbsAt_updateAbsVals S.Ω A.absId vals_mid A.absId).mpr huniq
    have hvals_mid : A_mid.vals = (pre ++ in₀) ++ rem₁ ++ suf := by
      simp [A_mid, vals_mid, List.append_assoc]
    have hfresh₁ : ∀ ℓ v, .loanShr ℓ v ∈ rem₁ →
        (S_mid.Ω.removeAbs A_mid.absId).FreshLoan ℓ ∧ A_mid.vals.countP (fun u => u.containsLoan ℓ) ≤ 1 := by
      intro ℓ v hmem
      obtain ⟨hf, hcnt⟩ := hfreshShr ℓ v (List.mem_append_right rem₀ hmem)
      refine ⟨State.freshLoan_removeAbs_updateAbsVals_self hf, ?_⟩
      have hsub : List.Sublist vals_mid A.vals := by
        rw [hvals₀]
        exact ((List.Sublist.refl pre).append h₀.sublist_in_rem).append (List.Sublist.refl (rem₁ ++ suf))
      exact Nat.le_trans (countP_le_of_sublist _ hsub) hcnt
    have hstep₁ := ih₁ hA_mid huniq_mid hvals_mid hfresh₁
    simp only [S_mid, A_mid, vals_mid, EnvState.stepTo, State.updateAbsVals_updateAbsVals,
      List.append_assoc] at hstep₀ hstep₁ ⊢
    exact StateRelEnv.trans hstep₀ hstep₁

/-- **Post-Call Region Abstraction Merge Lemma (Part 2 of Lemmas D.6 & D.7)**:
    Given region abstractions `A_reb` (with `A_reb.vals = vals_reb`) and `A_final`
    (with `A_final.vals = vals_out ++ vals_ext`) in bundled state `S` (`A_reb.absId ≠ A_final.absId`)
    related by `ReborrowExtSpec vals_reb vals_ext vals_rem vals_in`, merging `(A_reb, A_final)` into
    `absId_sig` and ending any unreferenced shared reborrow loans yields `A_sig` with
    `A_sig.vals = vals_in ++ vals_out` via `StateRelEnv`. -/
theorem ReborrowExtSpec.mergeAndClearToSig
    {vals_reb vals_ext vals_rem vals_in : List Val}
    (hspec : ReborrowExtSpec vals_reb vals_ext vals_rem vals_in)
    {S : EnvState} {A_reb A_final : RegionAbs} (absId_sig : AbsId) (vals_out : List Val)
    (hA_reb : S.findAbs? A_reb.absId = some A_reb)
    (hA_final : S.findAbs? A_final.absId = some A_final)
    (huniq_reb : S.UniqueAbsAt A_reb.absId)
    (huniq_final : S.UniqueAbsAt A_final.absId)
    (hne : A_reb.absId ≠ A_final.absId)
    (hvals_reb : A_reb.vals = vals_reb)
    (hvals_final : A_final.vals = vals_out ++ vals_ext)
    (hfresh_sig : ((S.Ω.removeAbs A_reb.absId).removeAbs A_final.absId).FreshAbsId absId_sig)
    (hnoDupShr : ∀ ℓ : Loan,
      A_final.containsBorrowShrRes ℓ = Bool.true →
      ({ absId := absId_sig, regions := A_reb.regions ++ A_final.regions, vals := vals_rem ++ vals_out } : RegionAbs).containsBorrowShrRes ℓ = Bool.false →
        ¬ ((S.Ω.removeAbs A_reb.absId).removeAbs A_final.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan,
      A_reb.containsLoanMut ℓ = Bool.true →
      ({ absId := absId_sig, regions := A_reb.regions ++ A_final.regions, vals := vals_rem ++ vals_out } : RegionAbs).containsLoanMut ℓ = Bool.false →
        ((S.Ω.removeAbs A_reb.absId).removeAbs A_final.absId).FreshLoan ℓ ∧
        ({ absId := absId_sig, regions := A_reb.regions ++ A_final.regions, vals := vals_rem ++ vals_out } : RegionAbs).containsLoan ℓ = Bool.false)
    (hfreshShr : ∀ ℓ v, .loanShr ℓ v ∈ vals_rem →
      ((S.Ω.removeAbs A_reb.absId).removeAbs A_final.absId).FreshLoan ℓ ∧
      (vals_rem ++ vals_out).countP (fun u => u.containsLoan ℓ) ≤ 1) :
    let Ω_rem := (S.Ω.removeAbs A_reb.absId).removeAbs A_final.absId
    let A_merged : RegionAbs :=
      { absId := absId_sig
        regions := A_reb.regions ++ A_final.regions
        vals := vals_rem ++ vals_out }
    StateRelEnv S
      (S.stepTo ((Ω_rem.pushAbs A_merged).updateAbsVals absId_sig (vals_in ++ vals_out))
        (applyMergeAbsHLLC A_reb A_final A_merged S.ρ)) := by
  intro Ω_rem A_merged
  have hmerge : MergeAbs A_reb A_final A_merged :=
    hspec.mergeAbs A_reb A_final absId_sig vals_out hvals_reb hvals_final
  let ρ_merged := applyMergeAbsHLLC A_reb A_final A_merged S.ρ
  let S_merged := S.stepTo (Ω_rem.pushAbs A_merged) ρ_merged
  have hstep₁ : StateRelEnv S S_merged :=
    StateRelEnv.mergeAbs hA_reb hA_final hne (.mk hmerge) huniq_reb huniq_final hfresh_sig hnoDupShr hnoDupMut
  have hfind_merged : S_merged.findAbs? A_merged.absId = some A_merged := by
    simp only [S_merged, EnvState.findAbs?, EnvState.stepTo, State.findAbs?, State.pushAbs]
    rw [List.find?_append]
    have hnone : Ω_rem.abs.find? (fun B => B.absId == A_merged.absId) = none := by
      rw [List.find?_eq_none]
      intro B hB hEq
      exact hfresh_sig ⟨B, hB, eq_of_beq hEq⟩
    simp [hnone]
  have huniq_merged : S_merged.UniqueAbsAt A_merged.absId :=
    State.UniqueAbsAt.pushAbs_of_freshAbsId hfresh_sig
  have hvals_merged : A_merged.vals = [] ++ vals_rem ++ vals_out := rfl
  have hfreshShr' : ∀ ℓ v, .loanShr ℓ v ∈ vals_rem →
      (S_merged.Ω.removeAbs A_merged.absId).FreshLoan ℓ ∧
      A_merged.vals.countP (fun u => u.containsLoan ℓ) ≤ 1 := by
    intro ℓ v hmem
    obtain ⟨hf, hcnt⟩ := hfreshShr ℓ v hmem
    refine ⟨?_, hcnt⟩
    rintro (⟨id, w, hid, hcon⟩ | ⟨B, hB, hcon⟩)
    · exact hf (Or.inl ⟨id, w, hid, hcon⟩)
    · simp only [S_merged, EnvState.stepTo, State.removeAbs, State.pushAbs,
        List.mem_filter, List.mem_append, List.mem_singleton] at hB
      rcases hB with ⟨hB_rem | rfl, hne_id⟩
      · exact hf (Or.inr ⟨B, hB_rem, hcon⟩)
      · simp at hne_id
  have hstep₂ := hspec.clearSharedLoans hfind_merged huniq_merged hvals_merged hfreshShr'
  simpa [S_merged, ρ_merged, EnvState.stepTo] using StateRelEnv.trans hstep₁ hstep₂

/-! ## 3. Single-Value and Parameter-List Pre-Call Reborrowing (Lemmas D.6 & D.7, `frame_body_val`, `frame_body_params`) -/

theorem State.lookup_self_of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {v w : Val}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h w = some Ω') :
    Ω'.lookup h = some w := by
  obtain ⟨Ω'', hupd'', hlook''⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hlook w
  rw [hupd] at hupd''
  injection hupd'' with hEq
  rwa [hEq]

private theorem evalHoleOrVal_of_evalVal_some {Ω : State} {ρ : HLLCEnv} (h : Hole)
    {v : Val} {hv : HLLC.Val} (hev : EvalVal Ω ρ v (some hv)) :
    EvalHoleOrVal Ω ρ h v (some hv) := by
  cases hm : holeToExprStateHLLC Ω h with
  | some e => exact .someHole hm (EvalValWithPrev.of_evalVal_some hev _)
  | none => exact .noneHole hm (EvalValDefault.of_evalVal_some hev)

private theorem le_reborrow_mutBorrow_abs_sym {S_l : EnvState} {Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val} {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar}
    {hv : HLLC.Val}
    (hlook : S_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hupd : S_l.Ω.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = none)
    (hfreshAbs : Ω₁.FreshAbsId absId)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v (some hv))
    (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn S_l.Ω)
    (hty : EqUpToRegions (stateValTy S_l.Ω v) τ) :
    ∃ ρ',
      StateRelEnv S_l
        { Ω := Ω₁.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }
          ρ := ρ' } ∧
      (∀ σ, ρ'.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ)) := by
  let S_mid := S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
    (S_l.ρ.set (anonVar u) hv)
  have hstep₁ : StateRelEnv S_l S_mid :=
    StateRelEnv.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty
  have hsrc : ToAbsSourceExpr S_mid.Ω S_mid.ρ u (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) (.val hv) :=
    .bound (by simp [S_mid])
  have htoAbs : ToAbsEnv (.val hv)
      (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))
      [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }]
      (S_mid.ρ.erase (anonVar u)) 0 _ :=
    ToAbsEnv.mutBorrow absId regions rfl (ToAbs.mutLoan (absId + 1) regions ℓ₁ τ) (by simp) rfl
  have hstep₂ :=
    StateRelEnv.toAbs (S_l := S_mid)
      (u := u) (State.set_self Ω₁ (.unnamed u) _) hsrc htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact hfreshAbs.set (.unnamed u) _)
  dsimp only [S_mid, EnvState.stepTo] at hstep₂
  rw [State.erase_set_of_none hfreshAnon] at hstep₂
  refine ⟨_, StateRelEnv.trans hstep₁ hstep₂, fun σ => ?_⟩
  simp [applyToAbsMutBorrowEnv, HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase,
    (anonVar_ne_symVar u σ).symm, symVar_ne_backVar]

theorem EnvState.RhoWF.lookup_allSyms_borrowMut {S : EnvState} (hrho : S.RhoWF)
    {h : Hole} {ℓ₀ : Loan} {v₀ : Val}
    (hlook : S.lookup h = some (.borrowMut ℓ₀ v₀)) :
    ∀ σ ∈ v₀.allSyms, ∃ hv, S.ρ.lookup? (symVar σ) = some hv := by
  intro σ hσ
  apply hrho.sym_bound σ
  intro hfresh
  have hcon : (Val.borrowMut ℓ₀ v₀).containsSym σ = Bool.true := by
    simpa [Val.containsSym] using Val.containsSym_iff_mem_allSyms.mpr hσ
  exact hfresh (EnvState.containsSym_of_lookup hlook hcon)

/-- Double mutable-borrow reborrow + symbolic conversion for a `WellTypedArg.mut` argument
    `borrow^m ℓ₀ v₀` at hole `h` (Lemma D.6, mutable borrow case):
    `S[borrow^m ℓ₀ v₀] ≤ S[borrow^m ℓ_in (σ_in : τ)],
      A_reb { borrow^m ℓ₀ _, loan^m ℓ_ext },
      A_in { borrow^m ℓ_ext _, loan^m ℓ_in }`
    together with `ReborrowExtSpec` for merging `A_reb` and `A_in`'s external borrow. -/
theorem StateRelEnv.frame_mutBorrow_arg {S : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h : Hole}
    {ℓ₀ ℓ_ext ℓ_in : Loan} {v₀ : Val} {σ_in : SymId} {τ : Ty}
    {u₁ u₂ : Unnamed} {absId_reb absId_in : AbsId} {ρ : RegionVar}
    {r_reb r_in : List RegionVar}
    (hlook : S.lookup h = some (.borrowMut ℓ₀ v₀))
    (hnotAbs : h.insideAbs = Bool.false)
    (hplain : v₀.isPlainVal = Bool.true)
    (hsize : v₀.sizeof = τ.sizeof := by rfl)
    (hty : v₀.ty = τ := by first | rfl | assumption)
    (hfreshLoan_ext : S.FreshLoan ℓ_ext)
    (hupd₁ : S.Ω.update h (.borrowMut ℓ_ext v₀) = some Ω₁)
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
      (Ω₂.pushAbs { absId := absId_in, regions := r_in, vals := [.borrowMut ℓ_ext (.ignored τ), .loanMut ℓ_in τ] }).update (.step h .borrowMut) (.sym σ_in τ) = some Ω₃)
    (hsym : ∀ σ ∈ v₀.allSyms, ∃ hv, S.ρ.lookup? (symVar σ) = some hv := by
      first | (intro _ hmem; simp [Val.allSyms] at hmem) | assumption) :
    let A_reb : RegionAbs :=
      { absId := absId_reb, regions := r_reb, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_ext τ] }
    (∃ ρ₃, StateRelEnv S (S.stepTo Ω₃ ρ₃)) ∧
    ReborrowExtSpec A_reb.vals [.borrowMut ℓ_ext (.ignored τ)]
      [.borrowMut ℓ₀ (.ignored τ)] (projInputBorrows ρ (.borrowMut ℓ₀ v₀) (.refMut ρ τ)) := by
  intro A_reb
  let A_in : RegionAbs :=
    { absId := absId_in, regions := r_in, vals := [.borrowMut ℓ_ext (.ignored τ), .loanMut ℓ_in τ] }
  have hty_eq : EqUpToRegions (stateValTy S.Ω v₀) τ :=
    eqUpToRegions_eraseRegions_left_iff.mpr (hty ▸ .refl _)
  have hty_eq₂ : EqUpToRegions (stateValTy (Ω₁.pushAbs A_reb) v₀) τ :=
    eqUpToRegions_eraseRegions_left_iff.mpr (hty ▸ .refl _)
  obtain ⟨hv₀, hev₀⟩ := EvalVal.exists_some_of_isPlainVal S.Ω hplain hsym
  obtain ⟨ρ₁, hstep₁, hsym₁⟩ :=
    le_reborrow_mutBorrow_abs_sym (regions := r_reb) hlook hfreshLoan_ext hupd₁ hfreshAnon₁ hfreshAbs_reb
      (evalHoleOrVal_of_evalVal_some h hev₀) hsize (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) hty_eq
  let S₁_abs : EnvState := { Ω := Ω₁.pushAbs A_reb, ρ := ρ₁ }
  have hlook₂ : S₁_abs.lookup h = some (.borrowMut ℓ_ext v₀) := by
    change (Ω₁.pushAbs A_reb).lookup h = some (.borrowMut ℓ_ext v₀)
    rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
        State.lookup_self_of_update_not_insideAbs hnotAbs hlook hupd₁]
  obtain ⟨hv₁, hev₁⟩ := EvalVal.exists_some_of_isPlainVal S₁_abs.Ω hplain
    (fun σ hσ => hsym₁ σ ▸ hsym σ hσ)
  obtain ⟨ρ₂, hstep₂, hsym₂⟩ :=
    le_reborrow_mutBorrow_abs_sym (S_l := S₁_abs) (regions := r_in) hlook₂ hfreshLoan_in hupd₂
      hfreshAnon₂ hfreshAbs_in (evalHoleOrVal_of_evalVal_some h hev₁) hsize
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) hty_eq₂
  let S₂_abs : EnvState := { Ω := Ω₂.pushAbs A_in, ρ := ρ₂ }
  have hlook_step : S₂_abs.lookup (.step h .borrowMut) = some v₀ := by
    have hlook_h : (Ω₂.pushAbs A_in).lookup h = some (.borrowMut ℓ_in v₀) := by
      rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
          State.lookup_self_of_update_not_insideAbs hnotAbs hlook₂ hupd₂]
    simp [EnvState.lookup, State.lookup, S₂_abs, hlook_h]
  obtain ⟨hv₂, hev₂⟩ := EvalVal.exists_some_of_isPlainVal S₂_abs.Ω hplain
    (fun σ hσ => (hsym₂ σ).trans (hsym₁ σ) ▸ hsym σ hσ)
  have hstep₃ : StateRelEnv S₂_abs (S.stepTo Ω₃ (ρ₂.set (symVar σ_in) hv₂)) :=
    StateRelEnv.toSymbolic hlook_step hplain hfreshSym_in hupd₃ hev₂ hsize hty
      (Hole.uniqueAbsIn_of_insideAbs_false (by simpa [Hole.insideAbs] using hnotAbs))
  refine ⟨⟨ρ₂.set (symVar σ_in) hv₂, StateRelEnv.trans (StateRelEnv.trans hstep₁ hstep₂) hstep₃⟩, ?_⟩
  simp only [A_reb, projInputBorrows, beq_self_eq_true, ↓reduceIte]
  exact ReborrowExtSpec.mutBorrow ℓ₀ ℓ_ext τ

private theorem allLoansShr_eq_nil_of_isPlainVal {v : Val}
    (hplain : v.isPlainVal = Bool.true) : v.allLoansShr = [] := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih hplain
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    simp [Val.allLoansShr, ih₀ hplain.1, ih₁ hplain.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

private theorem containsBorrowShrRes_false_of_isPlainVal_local {v : Val}
    (hplain : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih hplain
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    simp [Val.containsBorrowShrRes, ih₀ hplain.1, ih₁ hplain.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

/-- Single-borrow symbolic shared reborrow (`Le-Reborrow-SharedBorrow` with `SharedReborrowVal.sym`)
    for a plain value `v_shr` at `h_loan` and shared borrow `borrow^s ℓ₀ τ` at `h`. -/
theorem StateRelEnv.reborrowSharedBorrow_sym {S : EnvState} {Ω₁ : State} {h_loan h : Hole}
    {ℓ₀ ℓ₁ : Loan} {v_shr : Val} {σ₁ : SymId} {τ : Ty} {absId : AbsId}
    {regions : List RegionVar}
    (hloan : S.lookup h_loan = some (.loanShr ℓ₀ v_shr))
    (hplain : v_shr.isPlainVal = Bool.true)
    (hlook : S.lookup h = some (.borrowShr ℓ₀ τ))
    (hfreshLoan : S.FreshLoan ℓ₁)
    (hfreshSym : S.FreshSym σ₁)
    (hfreshAbs : S.FreshAbsId absId)
    (hupd : S.Ω.update h (.borrowShr ℓ₁ τ) = some Ω₁)
    (hsize : v_shr.sizeof = τ.sizeof := by rfl)
    (hty : v_shr.ty = τ := by first | rfl | assumption)
    (huniq_loan : h_loan.UniqueAbsIn S.Ω := by first | trivial | decide)
    (huniq_bor : h.UniqueAbsIn S.Ω := by first | trivial | decide) :
    ∃ ρ',
      StateRelEnv S
        (S.stepTo
          (Ω₁.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ₁ (.sym σ₁ τ)] })
          ρ') := by
  have hpart : SharedReborrowVal S.Ω v_shr v_shr (.sym σ₁ τ) [] :=
    SharedReborrowVal.sym hplain hfreshSym hsize hty
  have hupd_self : S.Ω.update h_loan (.loanShr ℓ₀ v_shr) = some S.Ω :=
    State.update_self_of_lookup_uniqueAbsIn huniq_loan hloan
  have hrew : RewriteBorrowShr ℓ₀ ℓ₁ S.Ω Ω₁ :=
    RewriteBorrowShr.step (.refl S.Ω) hlook hupd huniq_bor
  obtain ⟨hv?, heval⟩ := EvalHoleOrVal.exists S.ρ h_loan v_shr fun ℓ hc => by
    rw [containsBorrowShrRes_false_of_isPlainVal_local hplain ℓ] at hc; cases hc
  have hnil : v_shr.allLoansShr = [] := allLoansShr_eq_nil_of_isPlainVal hplain
  have hstep := StateRelEnv.reborrowSharedBorrow (regions := regions)
    hloan hpart hfreshLoan hfreshAbs hupd_self hrew heval
    (hnil ▸ List.nodup_nil)
    (by intro _ _ ℓ' hmem; rw [hnil] at hmem; nomatch hmem)
    huniq_loan
  rw [hty] at hstep
  exact ⟨_, hstep⟩

/-- Double shared-borrow reborrow for a `WellTypedArg.shared` argument `borrow^s ℓ₀` at hole `h`
    (Lemma D.6, shared borrow case):
    `S[borrow^s ℓ₀] ≤ S[borrow^s ℓ_in],
      A_reb { borrow^s ℓ₀, loan^s ℓ_ext (σ_ext : τ) },
      A_in { borrow^s ℓ_ext, loan^s ℓ_in (σ_in : τ) }`
    together with `ReborrowExtSpec` for merging `A_reb` and `A_in`'s external borrow. -/
theorem StateRelEnv.frame_sharedBorrow_arg {S : EnvState} {Ω₁ Ω₂ : State} {h_loan h : Hole}
    {ℓ₀ ℓ_ext ℓ_in : Loan} {v_shr : Val} {σ_ext σ_in : SymId} {τ : Ty}
    {absId_reb absId_in : AbsId} {ρ : RegionVar}
    {r_reb r_in : List RegionVar}
    (hloan : S.lookup h_loan = some (.loanShr ℓ₀ v_shr))
    (hplain : v_shr.isPlainVal = Bool.true)
    (hlook : S.lookup h = some (.borrowShr ℓ₀ τ))
    (hnotAbs : h.insideAbs = Bool.false)
    (hsize : v_shr.sizeof = τ.sizeof := by rfl)
    (hty : v_shr.ty = τ := by first | rfl | assumption)
    (hfreshLoan_ext : S.FreshLoan ℓ_ext)
    (hfreshSym_ext : S.FreshSym σ_ext)
    (hfreshAbs_reb : S.FreshAbsId absId_reb)
    (hupd₁ : S.Ω.update h (.borrowShr ℓ_ext τ) = some Ω₁)
    (hfreshLoan_in :
      (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)] }).FreshLoan ℓ_in)
    (hfreshSym_in :
      (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)] }).FreshSym σ_in)
    (hfreshAbs_in :
      (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)] }).FreshAbsId absId_in)
    (hupd₂ :
      (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)] }).update h (.borrowShr ℓ_in τ) = some Ω₂)
    (huniq_loan : h_loan.UniqueAbsIn S.Ω := by first | trivial | decide) :
    let A_reb : RegionAbs :=
      { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)] }
    let A_in : RegionAbs :=
      { absId := absId_in, regions := r_in, vals := [.borrowShr ℓ_ext τ, .loanShr ℓ_in (.sym σ_in τ)] }
    (∃ ρ₂, StateRelEnv S (S.stepTo (Ω₂.pushAbs A_in) ρ₂)) ∧
    ReborrowExtSpec A_reb.vals [.borrowShr ℓ_ext τ]
      [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)]
      (projInputBorrows ρ (.borrowShr ℓ₀ τ) (.ref ρ τ)) := by
  intro A_reb A_in
  obtain ⟨ρ₁, hstep₁⟩ :=
    StateRelEnv.reborrowSharedBorrow_sym (regions := r_reb) hloan hplain hlook
      hfreshLoan_ext hfreshSym_ext hfreshAbs_reb hupd₁
      hsize hty huniq_loan (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
  have hfresh₁ : Ω₁.FreshAbsId absId_reb := by
    have habs_eq := State.update_abs_eq_of_not_insideAbs hnotAbs hupd₁
    rintro ⟨B, hB, hEq⟩
    rw [habs_eq] at hB
    exact hfreshAbs_reb ⟨B, hB, hEq⟩
  let S₁_abs := S.stepTo (Ω₁.pushAbs A_reb) ρ₁
  have hfind_reb : S₁_abs.findAbs? absId_reb = some A_reb := by
    simp only [S₁_abs, EnvState.findAbs?, EnvState.stepTo, State.findAbs?, State.pushAbs]
    rw [List.find?_append]
    have hnone : Ω₁.abs.find? (fun B => B.absId == absId_reb) = none := by
      rw [List.find?_eq_none]
      intro B hB hEq
      exact hfresh₁ ⟨B, hB, eq_of_beq hEq⟩
    simp [hnone, A_reb]
  have huniq_reb : (Hole.abs absId_reb 1).UniqueAbsIn S₁_abs.Ω :=
    State.UniqueAbsAt.pushAbs_of_freshAbsId (A := A_reb) hfresh₁
  have hloan_ext : S₁_abs.lookup (.abs absId_reb 1) = some (.loanShr ℓ_ext (.sym σ_ext τ)) := by
    simp [S₁_abs, EnvState.lookup, State.lookup,
      show (Ω₁.pushAbs A_reb).findAbs? absId_reb = some A_reb from hfind_reb, A_reb]
  have hbor_ext : S₁_abs.lookup h = some (.borrowShr ℓ_ext τ) := by
    change (Ω₁.pushAbs A_reb).lookup h = some (.borrowShr ℓ_ext τ)
    rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
        State.lookup_self_of_update_not_insideAbs hnotAbs hlook hupd₁]
  obtain ⟨ρ₂, hstep₂⟩ :=
    StateRelEnv.reborrowSharedBorrow_sym (S := S₁_abs) (regions := r_in)
      hloan_ext rfl hbor_ext hfreshLoan_in hfreshSym_in hfreshAbs_in hupd₂
      rfl rfl huniq_reb (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
  refine ⟨⟨ρ₂, StateRelEnv.trans hstep₁ hstep₂⟩, ?_⟩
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
      refine ⟨fun ρ => if ρ == ρ₀ then [.borrowShr ℓ₀ τ₀, .loanShr ℓ_ext (.sym 0 τ₀)] else [],
              fun ρ => if ρ == ρ₀ then [.borrowShr ℓ₀ τ₀, .loanShr ℓ_ext (.sym 0 τ₀)] else [],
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

end LeanDev.LLBCSharp
