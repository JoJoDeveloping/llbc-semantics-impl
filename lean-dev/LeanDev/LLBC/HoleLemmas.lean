/-
  Algebraic and Preservation Lemmas for `Hole`, `ValHole`, `Val.lookup`, and `Val.update`.
-/
import LeanDev.LLBC.Holes

namespace LeanDev.LLBC

theorem Val.not_containsBorrowShrRes_of_not_containsLoan {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v <;> simp_all [Val.containsLoan, Val.containsBorrowShrRes]

/-! ## Value Holes (`ValHole`), `Hole.append`, and Prefix / Disjointness Algebra -/

/-- A path of `ValStep`s inside a `Val` (`V[·]` in arXiv:2404.02680). -/
inductive ValHole where
  | here : ValHole
  | step (vh : ValHole) (δ : ValStep) : ValHole
  deriving DecidableEq, Repr, Inhabited

namespace Val

/-- Subvalue lookup `v(vh)` along a `ValHole`. -/
def lookup (v : Val) : ValHole → Option Val
  | .here => some v
  | .step vh .fst =>
    match v.lookup vh with
    | some (.pair v₀ _) => some v₀
    | _ => none
  | .step vh .snd =>
    match v.lookup vh with
    | some (.pair _ v₁) => some v₁
    | _ => none
  | .step vh .left =>
    match v.lookup vh with
    | some (.left v₀ _) => some v₀
    | _ => none
  | .step vh .right =>
    match v.lookup vh with
    | some (.right v₀ _) => some v₀
    | _ => none
  | .step vh .borrowMut =>
    match v.lookup vh with
    | some (.borrowMut _ v₀) => some v₀
    | _ => none
  | .step vh .loanShr =>
    match v.lookup vh with
    | some (.loanShr _ v₀) => some v₀
    | _ => none
  | .step vh .loc =>
    match v.lookup vh with
    | some (.loc _ v₀) => some v₀
    | _ => none

/-- Subvalue update `v[vh ← w]` along a `ValHole`. -/
def update (v : Val) : ValHole → Val → Option Val
  | .here, w => some w
  | .step vh .fst, w =>
    match v.lookup vh with
    | some (.pair _ v₁) => v.update vh (.pair w v₁)
    | _ => none
  | .step vh .snd, w =>
    match v.lookup vh with
    | some (.pair v₀ _) => v.update vh (.pair v₀ w)
    | _ => none
  | .step vh .left, w =>
    match v.lookup vh with
    | some (.left _ τ₁) => v.update vh (.left w τ₁)
    | _ => none
  | .step vh .right, w =>
    match v.lookup vh with
    | some (.right _ τ₀) => v.update vh (.right w τ₀)
    | _ => none
  | .step vh .borrowMut, w =>
    match v.lookup vh with
    | some (.borrowMut ℓ _) => v.update vh (.borrowMut ℓ w)
    | _ => none
  | .step vh .loanShr, w =>
    match v.lookup vh with
    | some (.loanShr ℓ _) => v.update vh (.loanShr ℓ w)
    | _ => none
  | .step vh .loc, w =>
    match v.lookup vh with
    | some (.loc ℓ _) => v.update vh (.loc ℓ w)
    | _ => none

theorem update_lookup_self (v : Val) (vh : ValHole) {u : Val} (hlook : v.lookup vh = some u) (w : Val) :
    ∃ v', v.update vh w = some v' ∧ v'.lookup vh = some w := by
  induction vh generalizing u w with
  | here => exact ⟨w, rfl, rfl⟩
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch
      simp only [update, hmatch]
      obtain ⟨v', hupd, hlook'⟩ := ih hmatch _
      exact ⟨v', hupd, by simp [lookup, hlook']⟩

theorem lookup_of_update {v v' : Val} {vh : ValHole} {w : Val} (hupd : v.update vh w = some v') :
    v'.lookup vh = some w := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd; subst hupd; rfl
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd <;> split at hupd <;> try contradiction
    all_goals simp [lookup, ih hupd]

theorem update_idem {v v' : Val} {vh : ValHole} {w₁ : Val}
    (hupd : v.update vh w₁ = some v') (w₂ : Val) :
    v'.update vh w₂ = v.update vh w₂ := by
  induction vh generalizing w₁ w₂ v' with
  | here => simp [update] at hupd ⊢
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd ⊢ <;> split at hupd <;> try contradiction
    all_goals simp [lookup_of_update hupd, ih hupd]

end Val

namespace Hole

/-- Append a `ValHole` path to a `Hole`. -/
def append (h : Hole) : ValHole → Hole
  | .here => h
  | .step vh δ => .step (h.append vh) δ

@[simp]
theorem append_here (h : Hole) : h.append .here = h := rfl

@[simp]
theorem append_step (h : Hole) (vh : ValHole) (δ : ValStep) :
    h.append (.step vh δ) = .step (h.append vh) δ := rfl

@[simp]
theorem base_append (h : Hole) (vh : ValHole) : (h.append vh).base = h.base := by
  induction vh with
  | here => rfl
  | step vh _ ih => exact ih

/-- Prepend a single `ValStep` at the head of a `ValHole`. -/
def ValHole.prepend (δ₀ : ValStep) : ValHole → ValHole
  | .here => .step .here δ₀
  | .step vh δ => .step (ValHole.prepend δ₀ vh) δ

theorem append_prepend (h : Hole) (δ₀ : ValStep) (vh : ValHole) :
    h.append (ValHole.prepend δ₀ vh) = (h.step δ₀).append vh := by
  induction vh with
  | here => rfl
  | step vh δ ih => simp [ValHole.prepend, ih]

theorem ValHole.cases_head (vh : ValHole) :
    vh = .here ∨ ∃ δ₀ vh', vh = ValHole.prepend δ₀ vh' := by
  induction vh with
  | here => exact Or.inl rfl
  | step vh δ ih =>
    rcases ih with rfl | ⟨δ₀, vh', rfl⟩
    · exact Or.inr ⟨δ, .here, rfl⟩
    · exact Or.inr ⟨δ₀, .step vh' δ, rfl⟩

/-- `h₁.IsPrefixOf h₂` holds iff `h₂ = h₁.append vh` for some `vh : ValHole`. -/
theorem isPrefixOf_iff_append {h₁ h₂ : Hole} :
    h₁.IsPrefixOf h₂ ↔ ∃ vh : ValHole, h₂ = h₁.append vh := by
  induction h₂ with
  | id i =>
    simp only [IsPrefixOf]
    constructor
    · rintro rfl; exact ⟨.here, rfl⟩
    · rintro ⟨vh, heq⟩
      cases vh with
      | here => exact heq.symm
      | step vh δ => cases heq
  | step h₂ δ ih =>
    simp only [IsPrefixOf, ih]
    constructor
    · rintro (rfl | ⟨vh, rfl⟩)
      · exact ⟨.here, rfl⟩
      · exact ⟨.step vh δ, rfl⟩
    · rintro ⟨vh, heq⟩
      cases vh with
      | here => exact Or.inl heq.symm
      | step vh δ' =>
        injection heq with h_eq hδ_eq
        subst hδ_eq
        exact Or.inr ⟨vh, h_eq⟩

theorem isPrefixOf_refl (h : Hole) : h.IsPrefixOf h :=
  isPrefixOf_iff_append.mpr ⟨.here, rfl⟩

theorem isPrefixOf_append (h : Hole) (vh : ValHole) : h.IsPrefixOf (h.append vh) :=
  isPrefixOf_iff_append.mpr ⟨vh, rfl⟩

theorem base_eq_of_isPrefixOf {h₁ h₂ : Hole} (hp : h₁.IsPrefixOf h₂) :
    h₁.base = h₂.base := by
  obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  exact (base_append h₁ vh).symm

theorem disjoint_symm {h₁ h₂ : Hole} : h₁.Disjoint h₂ ↔ h₂.Disjoint h₁ :=
  ⟨fun ⟨h₁₂, h₂₁⟩ => ⟨h₂₁, h₁₂⟩, fun ⟨h₂₁, h₁₂⟩ => ⟨h₁₂, h₂₁⟩⟩

/-- Every hole `h` is `(.id h.base).append vh` for some `vh : ValHole`. -/
theorem exists_id_append (h : Hole) : ∃ vh : ValHole, h = (Hole.id h.base).append vh := by
  induction h with
  | id i => exact ⟨.here, rfl⟩
  | step h δ ih =>
    obtain ⟨vh, h_eq⟩ := ih
    refine ⟨.step vh δ, ?_⟩
    simp [Hole.base, ← h_eq]

/-- Structural characterization of `¬ h₁.IsPrefixOf h₂`:
    either `h₁.base ≠ h₂.base`, or `h₂` is a strict prefix of `h₁`, or `h₁` and `h₂` diverge at a common prefix `h₀`. -/
theorem not_isPrefixOf_cases {h₁ h₂ : Hole} (hnot : ¬ h₁.IsPrefixOf h₂) :
    h₁.base ≠ h₂.base ∨
    (∃ δ vh, h₁ = (h₂.step δ).append vh) ∨
    (∃ h₀ δ₁ δ₂ vh₁ vh₂, δ₁ ≠ δ₂ ∧ h₁ = (Hole.step h₀ δ₁).append vh₁ ∧ h₂ = (Hole.step h₀ δ₂).append vh₂) := by
  induction h₂ with
  | id i =>
    by_cases hbase : h₁.base = i
    · right; left
      obtain ⟨vh, h₁_eq⟩ := exists_id_append h₁
      rw [hbase] at h₁_eq
      rcases ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · exact False.elim (hnot (by rw [h₁_eq]; exact isPrefixOf_refl _))
      · exact ⟨δ₀, vh', by rw [h₁_eq, append_prepend]⟩
    · exact Or.inl hbase
  | step h₂ δ₂ ih =>
    have hnot' : ¬ h₁.IsPrefixOf h₂ := fun hp => hnot (Or.inr hp)
    rcases ih hnot' with hbase | ⟨δ₁, vh₁, h₁_eq⟩ | ⟨h₀, δ₁, δ₂', vh₁, vh₂, hne, h₁_eq, h₂_eq⟩
    · exact Or.inl hbase
    · by_cases hδ : δ₁ = δ₂
      · subst hδ
        rcases ValHole.cases_head vh₁ with rfl | ⟨δ₁', vh₁', rfl⟩
        · exact False.elim (hnot (Or.inl h₁_eq))
        · right; left
          exact ⟨δ₁', vh₁', by rw [h₁_eq, append_prepend]⟩
      · right; right
        exact ⟨h₂, δ₁, δ₂, vh₁, ValHole.here, hδ, h₁_eq, rfl⟩
    · right; right
      exact ⟨h₀, δ₁, δ₂', vh₁, ValHole.step vh₂ δ₂, hne, h₁_eq, by rw [h₂_eq]; rfl⟩

/-- Structural characterization of `Hole.Disjoint h₁ h₂`:
    either `h₁.base ≠ h₂.base`, or `h₁` and `h₂` diverge with `δ₁ ≠ δ₂` at a common prefix `h₀`. -/
theorem disjoint_cases {h₁ h₂ : Hole} (hdisj : h₁.Disjoint h₂) :
    h₁.base ≠ h₂.base ∨
    ∃ h₀ δ₁ δ₂ vh₁ vh₂, δ₁ ≠ δ₂ ∧ h₁ = (Hole.step h₀ δ₁).append vh₁ ∧ h₂ = (Hole.step h₀ δ₂).append vh₂ := by
  rcases not_isPrefixOf_cases hdisj.1 with hbase | ⟨δ, vh, h₁_eq⟩ | hdiv
  · exact Or.inl hbase
  · exfalso
    apply hdisj.2
    rw [h₁_eq]
    exact isPrefixOf_iff_append.mpr ⟨ValHole.prepend δ vh, (append_prepend h₂ δ vh).symm⟩
  · exact Or.inr hdiv

end Hole

/-! ## `Val.substLoan` Lemmas -/

namespace Val

@[simp]
theorem canTakeMutBor_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).canTakeMutBor = v.canTakeMutBor := by
  induction v <;> simp_all [substLoan, canTakeMutBor]

@[simp]
theorem canMoveHLPL_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).canMoveHLPL = v.canMoveHLPL := by
  induction v <;> simp_all [substLoan, canMoveHLPL]

@[simp]
theorem canMoveHLPLPlus_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).canMoveHLPLPlus = v.canMoveHLPLPlus := by
  induction v <;> simp_all [substLoan, canMoveHLPLPlus]

@[simp]
theorem canMove_substLoan (m : LangMode) (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).canMove m = v.canMove m := by
  cases m <;> simp [canMove]

@[simp]
theorem canTakeImmBor_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).canTakeImmBor = v.canTakeImmBor := by
  induction v <;> simp_all [substLoan, canTakeImmBor]

@[simp]
theorem canEndMutBor_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).canEndMutBor = v.canEndMutBor := by
  induction v <;> simp_all [substLoan, canEndMutBor]

@[simp]
theorem hasOuterLoan_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).hasOuterLoan = v.hasOuterLoan := by
  induction v <;> simp_all [substLoan, hasOuterLoan]

@[simp]
theorem containsLoc_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).containsLoc = v.containsLoc := by
  induction v <;> simp_all [substLoan, containsLoc]

@[simp]
theorem hasOuterLoc_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).hasOuterLoc = v.hasOuterLoc := by
  induction v <;> simp_all [substLoan, hasOuterLoc]

@[simp]
theorem canOverwriteInAssign_substLoan (m : LangMode) (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).canOverwriteInAssign m = v.canOverwriteInAssign m := by
  cases m <;> simp [canOverwriteInAssign]

@[simp]
theorem isHLPL_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).isHLPL = v.isHLPL := by
  induction v <;> simp_all [substLoan, isHLPL]

@[simp]
theorem stripLoansAndLocs_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).stripLoansAndLocs = (v.stripLoansAndLocs).substLoan ℓ_new ℓ_old := by
  induction v <;> simp_all [substLoan, stripLoansAndLocs]

theorem substLoan_eq_self_of_not_containsLoan {v : Val} {ℓ_new ℓ_old : Loan}
    (h : v.containsLoan ℓ_old = Bool.false) :
    v.substLoan ℓ_new ℓ_old = v := by
  induction v with
  | lit _ | bot _ | rawPtr _ _ => rfl
  | left v _ ih | right v _ ih =>
    simp [containsLoan] at h; simp [substLoan, ih h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [containsLoan] at h; simp [substLoan, ih₀ h.1, ih₁ h.2]
  | loanMut ℓ _ | borrowShr ℓ | borrowRes ℓ | ptr ℓ =>
    simp [containsLoan] at h
    simp [substLoan, beq_false_of_ne (Ne.symm h)]
  | borrowMut ℓ v ih | loanShr ℓ v ih | loc ℓ v ih =>
    simp [containsLoan] at h
    simp [substLoan, beq_false_of_ne (Ne.symm h.1), ih h.2]

end Val

theorem CopyVal.substLoan {v v' : Val} (h : CopyVal v v') (ℓ_new ℓ_old : Loan) :
    CopyVal (v.substLoan ℓ_new ℓ_old) (v'.substLoan ℓ_new ℓ_old) := by
  induction h with
  | scalar l => exact .scalar l
  | sharedBorrow ℓ => exact .sharedBorrow (if ℓ == ℓ_old then ℓ_new else ℓ)
  | ptr ℓ => exact .ptr (if ℓ == ℓ_old then ℓ_new else ℓ)
  | rawPtr bi off => exact .rawPtr bi off
  | sharedLoan _ ih => exact .sharedLoan ih
  | loc _ ih => exact .loc ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁

namespace Val

theorem containsLoan_eq_or (v : Val) (ℓ : Loan) :
    v.containsLoan ℓ = (v.containsNonPtrLoan ℓ || v.containsPtr ℓ) := by
  induction v <;> simp_all [containsLoan, containsNonPtrLoan, containsPtr] <;> grind

theorem not_containsNonPtrLoan_of_not_containsLoan {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) :
    v.containsNonPtrLoan ℓ = Bool.false := by
  rw [containsLoan_eq_or] at h; simp_all

end Val

/-! ## Atomic Values -/

namespace Val

/-- An atomic value has no subvalues under any `ValStep`. -/
def IsAtomic (v : Val) : Prop :=
  ∀ δ : ValStep, v.lookup (.step .here δ) = none

theorem isAtomic_lit (l : Lit) : (Val.lit l).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_bot {τ : Ty} : (Val.bot τ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_loanMut (ℓ : Loan) {τ : Ty} : (Val.loanMut ℓ τ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_borrowShr (ℓ : Loan) : (Val.borrowShr ℓ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_borrowRes (ℓ : Loan) : (Val.borrowRes ℓ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_ptr (ℓ : Loan) : (Val.ptr ℓ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_rawPtr (bi off : Nat) : (Val.rawPtr bi off).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem lookup_prepend (v : Val) (δ₀ : ValStep) (vh : ValHole) :
    v.lookup (Hole.ValHole.prepend δ₀ vh) =
      (v.lookup (.step .here δ₀)).bind (fun u => u.lookup vh) := by
  induction vh with
  | here =>
    simp [Hole.ValHole.prepend, lookup]
  | step vh δ ih =>
    cases δ <;> simp only [Hole.ValHole.prepend, lookup, ih] <;>
      cases v.lookup (.step .here δ₀) with
      | none => rfl
      | some u => simp [Option.bind]

theorem lookup_eq_of_isAtomic {v u : Val} (hatom : v.IsAtomic) {vh : ValHole}
    (hlook : v.lookup vh = some u) :
    vh = .here ∧ u = v := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · simp [lookup] at hlook
    exact ⟨rfl, hlook.symm⟩
  · rw [lookup_prepend, hatom δ₀] at hlook
    contradiction

end Val

/-- Append two `ValHole` paths. -/
def ValHole.append (vh₁ : ValHole) : ValHole → ValHole
  | .here => vh₁
  | .step vh₂ δ => .step (vh₁.append vh₂) δ

/-- Whether a `ValHole` steps inside a borrowed value (`borrow^m` or `loan^s`). -/
def ValHole.insideBorrowedValue : ValHole → Bool
  | .here => Bool.false
  | .step vh δ => δ.isBorrowed || vh.insideBorrowedValue

/-- Whether a `ValHole` steps inside a shared value (`loan^s`). -/
def ValHole.insideSharedValue : ValHole → Bool
  | .here => Bool.false
  | .step vh δ => δ.isShared || vh.insideSharedValue

namespace Hole

@[simp]
theorem append_assoc (h : Hole) (vh₁ vh₂ : ValHole) :
    (h.append vh₁).append vh₂ = h.append (vh₁.append vh₂) := by
  induction vh₂ with
  | here => rfl
  | step vh₂ δ ih => simp [ValHole.append, ih]

@[simp]
theorem insideBorrowedValue_append (h : Hole) (vh : ValHole) :
    (h.append vh).insideBorrowedValue = (vh.insideBorrowedValue || h.insideBorrowedValue) := by
  induction vh with
  | here => simp [ValHole.insideBorrowedValue]
  | step vh δ ih =>
    simp [Hole.insideBorrowedValue, ValHole.insideBorrowedValue, ih, Bool.or_assoc]

@[simp]
theorem insideSharedValue_append (h : Hole) (vh : ValHole) :
    (h.append vh).insideSharedValue = (vh.insideSharedValue || h.insideSharedValue) := by
  induction vh with
  | here => simp [ValHole.insideSharedValue]
  | step vh δ ih =>
    simp [Hole.insideSharedValue, ValHole.insideSharedValue, ih, Bool.or_assoc]

theorem insideBorrowedValue_step_borrowMut_append (h : Hole) (vh : ValHole) :
    ((Hole.step h .borrowMut).append vh).insideBorrowedValue = Bool.true := by
  simp [insideBorrowedValue_append, Hole.insideBorrowedValue, ValStep.isBorrowed]

theorem insideBorrowedValue_step_loanShr_append (h : Hole) (vh : ValHole) :
    ((Hole.step h .loanShr).append vh).insideBorrowedValue = Bool.true := by
  simp [insideBorrowedValue_append, Hole.insideBorrowedValue, ValStep.isBorrowed]

theorem insideSharedValue_step_loanShr_append (h : Hole) (vh : ValHole) :
    ((Hole.step h .loanShr).append vh).insideSharedValue = Bool.true := by
  simp [insideSharedValue_append, Hole.insideSharedValue, ValStep.isShared]

@[simp]
theorem insideBorrowedValue_step_loc_append (h : Hole) (vh : ValHole) :
    ((Hole.step h .loc).append vh).insideBorrowedValue = (h.append vh).insideBorrowedValue := by
  simp [insideBorrowedValue_append, Hole.insideBorrowedValue, ValStep.isBorrowed]

@[simp]
theorem insideSharedValue_step_loc_append (h : Hole) (vh : ValHole) :
    ((Hole.step h .loc).append vh).insideSharedValue = (h.append vh).insideSharedValue := by
  simp [insideSharedValue_append, Hole.insideSharedValue, ValStep.isShared]

end Hole

namespace Val

theorem lookup_append (v : Val) {vh₁ : ValHole} {u : Val}
    (hlook : v.lookup vh₁ = some u) (vh₂ : ValHole) :
    v.lookup (vh₁.append vh₂) = u.lookup vh₂ := by
  induction vh₂ with
  | here => simpa [ValHole.append, lookup] using hlook
  | step vh₂ δ ih =>
    cases δ <;> simp only [ValHole.append, lookup, ih]

theorem lookup_append_none {v : Val} {vh₁ : ValHole}
    (hlook : v.lookup vh₁ = none) (vh₂ : ValHole) :
    v.lookup (vh₁.append vh₂) = none := by
  induction vh₂ with
  | here => exact hlook
  | step vh₂ δ ih =>
    cases δ <;> simp [ValHole.append, lookup, ih]

theorem update_append {v : Val} {vh₁ : ValHole} {u u' : Val}
    (hlook : v.lookup vh₁ = some u) (vh₂ : ValHole) {w : Val}
    (hupd : u.update vh₂ w = some u') :
    v.update (vh₁.append vh₂) w = v.update vh₁ u' := by
  induction vh₂ generalizing w u' with
  | here =>
    simp [update] at hupd; subst hupd; rfl
  | step vh₂ δ ih =>
    cases δ <;> simp only [update] at hupd <;>
      simp only [ValHole.append, update, lookup_append v hlook vh₂] <;>
      split at hupd <;> try contradiction
    all_goals rename_i hmatch; simp [ih hupd]

theorem update_append_inv {v v' u w : Val} {vh₁ : ValHole}
    (hlook : v.lookup vh₁ = some u) (vh₂ : ValHole)
    (hupd : v.update (vh₁.append vh₂) w = some v') :
    ∃ u', u.update vh₂ w = some u' ∧ v.update vh₁ u' = some v' := by
  induction vh₂ generalizing w v' with
  | here => exact ⟨w, rfl, hupd⟩
  | step vh₂ δ ih =>
    cases δ <;> simp only [ValHole.append, update, lookup_append v hlook vh₂] at hupd <;>
      simp only [update] <;> split at hupd <;> try contradiction
    all_goals
      rename_i hmatch
      obtain ⟨u', hu', hv'⟩ := ih hupd
      exact ⟨u', by simp [hu'], hv'⟩

theorem lookup_step_isSome_of_update_append {v v' : Val} {vh₀ : ValHole} {δ : ValStep}
    {vh : ValHole} {w : Val} (hupd : v.update ((vh₀.step δ).append vh) w = some v') :
    ∃ u, v.lookup (vh₀.step δ) = some u := by
  cases hlook : v.lookup (vh₀.step δ) with
  | some u => exact ⟨u, rfl⟩
  | none =>
    cases vh with
    | here =>
      cases δ <;> simp only [lookup] at hlook <;> simp only [ValHole.append, update] at hupd <;>
        split at hupd <;> try contradiction
      all_goals rename_i hmatch; simp [hmatch] at hlook
    | step vh' δ' =>
      have hnone := lookup_append_none hlook vh'
      cases δ' <;> simp [ValHole.append, update, hnone] at hupd

theorem lookup_step_of_update_step_ne {v v₁ : Val} {vh₀ : ValHole} {δ₁ δ₂ : ValStep} {u₁' : Val}
    (hne : δ₁ ≠ δ₂) (hupd : v.update (vh₀.step δ₁) u₁' = some v₁) :
    v₁.lookup (vh₀.step δ₂) = v.lookup (vh₀.step δ₂) := by
  cases δ₁ <;> cases δ₂ <;> try (exact False.elim (hne rfl))
  all_goals
    simp only [update] at hupd
    split at hupd <;> try contradiction
    rename_i hmatch
    simp [lookup, hmatch, lookup_of_update hupd]

theorem update_step_comm_of_ne {v v₁ v₂ : Val} {vh₀ : ValHole} {δ₁ δ₂ : ValStep} {u₁' u₂' : Val}
    (hne : δ₁ ≠ δ₂)
    (hupd₁ : v.update (vh₀.step δ₁) u₁' = some v₁)
    (hupd₂ : v.update (vh₀.step δ₂) u₂' = some v₂) :
    ∃ v₁₂, v₁.update (vh₀.step δ₂) u₂' = some v₁₂ ∧
      v₂.update (vh₀.step δ₁) u₁' = some v₁₂ := by
  cases δ₁ <;> cases δ₂ <;> try (exact False.elim (hne rfl))
  all_goals
    simp only [update] at hupd₁ hupd₂
    split at hupd₁ <;> try contradiction
    rename_i hmatch₁
    rw [hmatch₁] at hupd₂
    try contradiction
  · obtain ⟨v₁₂, h₁₂, _⟩ := update_lookup_self v vh₀ hmatch₁ (.pair u₁' u₂')
    exact ⟨v₁₂, by simp [update, lookup_of_update hupd₁, update_idem hupd₁, h₁₂],
      by simp [update, lookup_of_update hupd₂, update_idem hupd₂, h₁₂]⟩
  · obtain ⟨v₁₂, h₁₂, _⟩ := update_lookup_self v vh₀ hmatch₁ (.pair u₂' u₁')
    exact ⟨v₁₂, by simp [update, lookup_of_update hupd₁, update_idem hupd₁, h₁₂],
      by simp [update, lookup_of_update hupd₂, update_idem hupd₂, h₁₂]⟩

theorem update_self_of_lookup {v u : Val} {vh : ValHole} (hlook : v.lookup vh = some u) :
    v.update vh u = some v := by
  induction vh generalizing u with
  | here => simp [lookup] at hlook; simp [update, hlook]
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update] <;>
      split at hlook <;> try contradiction
    all_goals cases hlook; exact ih ‹_›

theorem lookup_canMoveHLPLPlus {v u : Val} (hv : v.canMoveHLPLPlus = Bool.true)
    {vh : ValHole} (hlook : v.lookup vh = some u) :
    u.canMoveHLPLPlus = Bool.true := by
  induction vh generalizing u with
  | here => simp [lookup] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals cases hlook; have hp := ih ‹_›; simp_all [canMoveHLPLPlus]

theorem lookup_canEndMutBor {v u : Val} (hv : v.canEndMutBor = Bool.true)
    {vh : ValHole} (hlook : v.lookup vh = some u) :
    u.canEndMutBor = Bool.true := by
  induction vh generalizing u with
  | here => simp [lookup] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals cases hlook; have hp := ih ‹_›; simp_all [canEndMutBor]

theorem update_canEndMutBor {v v' w : Val} (hv : v.canEndMutBor = Bool.true)
    {vh : ValHole} (hw : w.canEndMutBor = Bool.true) (hupd : v.update vh w = some v') :
    v'.canEndMutBor = Bool.true := by
  induction vh generalizing w v' with
  | here => simp [update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd <;> split at hupd <;> try contradiction
    all_goals
      rename_i hmatch
      have hp := lookup_canEndMutBor hv hmatch
      simp only [canEndMutBor, Bool.and_eq_true] at hp
      first | contradiction | exact ih (by simp [canEndMutBor, hw, hp]) hupd

theorem lookup_containsLoc_false {v u : Val} (hv : v.containsLoc = Bool.false)
    {vh : ValHole} (hlook : v.lookup vh = some u) :
    u.containsLoc = Bool.false := by
  induction vh generalizing u with
  | here => simp [lookup] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals cases hlook; have hp := ih ‹_›; simp_all [containsLoc]

theorem update_containsLoc_false {v v' w : Val} (hv : v.containsLoc = Bool.false)
    {vh : ValHole} (hw : w.containsLoc = Bool.false) (hupd : v.update vh w = some v') :
    v'.containsLoc = Bool.false := by
  induction vh generalizing w v' with
  | here => simp [update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd <;> split at hupd <;> try contradiction
    all_goals
      rename_i hmatch
      have hp := lookup_containsLoc_false hv hmatch
      simp only [containsLoc, Bool.or_eq_false_iff] at hp
      first | contradiction | exact ih (by simp [containsLoc, hw, hp]) hupd

theorem lookup_isHLPL {v u : Val} (hv : v.isHLPL = Bool.true)
    {vh : ValHole} (hlook : v.lookup vh = some u) :
    u.isHLPL = Bool.true := by
  induction vh generalizing u with
  | here => simp [lookup] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals cases hlook; have hp := ih ‹_›; simp_all [isHLPL]

theorem update_isHLPL {v v' w : Val} (hv : v.isHLPL = Bool.true)
    {vh : ValHole} (hw : w.isHLPL = Bool.true) (hupd : v.update vh w = some v') :
    v'.isHLPL = Bool.true := by
  induction vh generalizing w v' with
  | here => simp [update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd <;> split at hupd <;> try contradiction
    all_goals
      rename_i hmatch
      have hp := lookup_isHLPL hv hmatch
      simp only [isHLPL, Bool.and_eq_true] at hp
      first | contradiction | exact ih (by simp [isHLPL, hw, hp]) hupd

theorem update_sizeof_eq {v v' u w : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v') (hsize : w.sizeof = u.sizeof) :
    v'.sizeof = v.sizeof := by
  induction vh generalizing u w v' with
  | here =>
    simp [lookup, update] at hlook hupd; subst hlook hupd; exact hsize
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update] at hupd <;>
      split at hlook <;> try contradiction
    all_goals
      rename_i hmatch
      cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.sizeof, hsize])

theorem hasOuterLoc_eq_containsLoc_of_isHLPL {v : Val} (hv : v.isHLPL = Bool.true) :
    v.hasOuterLoc = v.containsLoc := by
  induction v <;> simp_all [isHLPL, hasOuterLoc, containsLoc]

theorem update_canOverwriteInAssign_hlplPlus {v v' u w : Val} {vh : ValHole}
    (hv : v.canOverwriteInAssign .hlplPlus = Bool.true)
    (hlook : v.lookup vh = some u)
    (himp : u.canOverwriteInAssign .hlplPlus = Bool.true →
      w.canOverwriteInAssign .hlplPlus = Bool.true)
    (hupd : v.update vh w = some v') :
    v'.canOverwriteInAssign .hlplPlus = Bool.true := by
  induction vh generalizing u w v' with
  | here =>
    simp [lookup, update] at hlook hupd; subst hlook hupd; exact himp hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update] at hupd <;>
      split at hlook <;> try contradiction
    all_goals
      rename_i hmatch
      cases hlook; rw [hmatch] at hupd
      refine ih hmatch (fun hp => ?_) hupd
      simp_all [canOverwriteInAssign, hasOuterLoan, hasOuterLoc]

end Val

/-! ## Hole Path Transformations (`replaceStepAt`, `unwrapStepAt`, `moveMutBorAt`) -/

/-- Number of steps in a `ValHole`. -/
def ValHole.depth : ValHole → Nat
  | .here => 0
  | .step vh _ => vh.depth + 1

namespace Hole

/-- Number of steps in a `Hole`. -/
def depth : Hole → Nat
  | .id _ => 0
  | .step h _ => h.depth + 1

@[simp]
theorem depth_append (h : Hole) (vh : ValHole) :
    (h.append vh).depth = h.depth + vh.depth := by
  induction vh with
  | here => simp [ValHole.depth]
  | step vh _ ih =>
    simp [Hole.append, Hole.depth, ValHole.depth, ih, Nat.add_assoc]

theorem step_append_ne_self (h : Hole) (δ : ValStep) (vh : ValHole) :
    (Hole.step h δ).append vh ≠ h := by
  intro heq; have hdep := congrArg Hole.depth heq; simp [Hole.depth] at hdep; omega

theorem not_isPrefixOf_of_depth_gt {h₁ h₂ : Hole} (hgt : h₂.depth < h₁.depth) :
    ¬ h₁.IsPrefixOf h₂ := by
  intro hp; obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp; simp at hgt; omega

theorem isPrefixOf_antisymm {h₁ h₂ : Hole}
    (hp₁ : h₁.IsPrefixOf h₂) (hp₂ : h₂.IsPrefixOf h₁) : h₁ = h₂ := by
  obtain ⟨vh₁, rfl⟩ := isPrefixOf_iff_append.mp hp₁
  obtain ⟨vh₂, heq⟩ := isPrefixOf_iff_append.mp hp₂
  have hdep := congrArg Hole.depth heq
  simp only [depth_append] at hdep
  cases vh₁ <;> simp only [ValHole.depth] at hdep <;> first | rfl | omega

theorem not_step_isPrefixOf_of_isPrefixOf {h₁ h₂ : Hole} (δ : ValStep)
    (hp : h₁.IsPrefixOf h₂) : ¬ (Hole.step h₂ δ).IsPrefixOf h₁ := by
  obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  exact not_isPrefixOf_of_depth_gt (by simp [Hole.depth]; omega)

theorem not_step_isPrefixOf_of_disjoint {h₁ h₂ : Hole} (δ : ValStep)
    (hdisj : h₁.Disjoint h₂) : ¬ (Hole.step h₁ δ).IsPrefixOf h₂ := by
  intro hp
  obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  exact hdisj.1 (isPrefixOf_iff_append.mpr ⟨ValHole.prepend δ vh, (append_prepend h₁ δ vh).symm⟩)

/-- Replace a specific step `(h_target, δ_old)` with `(h_target, δ_new)` along a hole path. -/
def replaceStepAt : Hole → Hole → ValStep → ValStep → Hole
  | .id i, _, _, _ => .id i
  | .step h δ, h_target, δ_old, δ_new =>
    if h = h_target ∧ δ = δ_old then .step h_target δ_new
    else .step (replaceStepAt h h_target δ_old δ_new) δ

/-- Collapse a specific step `(h_target, δ_old)` to `h_target` along a hole path. -/
def unwrapStepAt : Hole → Hole → ValStep → Hole
  | .id i, _, _ => .id i
  | .step h δ, h_target, δ_old =>
    if h = h_target ∧ δ = δ_old then h_target
    else .step (unwrapStepAt h h_target δ_old) δ

/-- Redirect a step `(h_bor, .borrowMut)` to `(h_loan, .loc)` along a hole path. -/
def moveMutBorAt : Hole → Hole → Hole → Hole
  | .id i, _, _ => .id i
  | .step h δ, h_bor, h_loan =>
    if h = h_bor ∧ δ = .borrowMut then .step h_loan .loc
    else .step (moveMutBorAt h h_bor h_loan) δ

theorem replaceStepAt_eq_self_of_not_step_isPrefixOf
    {h_target h : Hole} {δ_old δ_new : ValStep}
    (hnot : ¬ (Hole.step h_target δ_old).IsPrefixOf h) :
    h.replaceStepAt h_target δ_old δ_new = h := by
  induction h with
  | id i => rfl
  | step h δ ih =>
    simp only [IsPrefixOf, not_or] at hnot
    have hne : ¬ (h = h_target ∧ δ = δ_old) := by rintro ⟨rfl, rfl⟩; exact hnot.1 rfl
    simp [replaceStepAt, hne, ih hnot.2]

theorem unwrapStepAt_eq_self_of_not_step_isPrefixOf
    {h_target h : Hole} {δ_old : ValStep}
    (hnot : ¬ (Hole.step h_target δ_old).IsPrefixOf h) :
    h.unwrapStepAt h_target δ_old = h := by
  induction h with
  | id i => rfl
  | step h δ ih =>
    simp only [IsPrefixOf, not_or] at hnot
    have hne : ¬ (h = h_target ∧ δ = δ_old) := by rintro ⟨rfl, rfl⟩; exact hnot.1 rfl
    simp [unwrapStepAt, hne, ih hnot.2]

theorem moveMutBorAt_eq_self_of_not_step_isPrefixOf
    {h_bor h_loan h : Hole}
    (hnot : ¬ (Hole.step h_bor .borrowMut).IsPrefixOf h) :
    h.moveMutBorAt h_bor h_loan = h := by
  induction h with
  | id i => rfl
  | step h δ ih =>
    simp only [IsPrefixOf, not_or] at hnot
    have hne : ¬ (h = h_bor ∧ δ = .borrowMut) := by rintro ⟨rfl, rfl⟩; exact hnot.1 rfl
    simp [moveMutBorAt, hne, ih hnot.2]

@[simp]
theorem replaceStepAt_step_append (h_target : Hole) (δ_old δ_new : ValStep) (vh : ValHole) :
    ((Hole.step h_target δ_old).append vh).replaceStepAt h_target δ_old δ_new =
      (Hole.step h_target δ_new).append vh := by
  induction vh with
  | here => simp [replaceStepAt]
  | step vh δ ih =>
    simp [Hole.append, replaceStepAt, step_append_ne_self h_target δ_old vh, ih]

@[simp]
theorem unwrapStepAt_step_append (h_target : Hole) (δ_old : ValStep) (vh : ValHole) :
    ((Hole.step h_target δ_old).append vh).unwrapStepAt h_target δ_old =
      h_target.append vh := by
  induction vh with
  | here => simp [unwrapStepAt]
  | step vh δ ih =>
    simp [Hole.append, unwrapStepAt, step_append_ne_self h_target δ_old vh, ih]

@[simp]
theorem moveMutBorAt_step_append (h_bor h_loan : Hole) (vh : ValHole) :
    ((Hole.step h_bor .borrowMut).append vh).moveMutBorAt h_bor h_loan =
      (Hole.step h_loan .loc).append vh := by
  induction vh with
  | here => simp [moveMutBorAt]
  | step vh δ ih =>
    simp [Hole.append, moveMutBorAt, step_append_ne_self h_bor .borrowMut vh, ih]

@[simp]
theorem insideBorrowedValue_unwrapStepAt_loc (h_target h : Hole) :
    (h.unwrapStepAt h_target .loc).insideBorrowedValue = h.insideBorrowedValue := by
  induction h with
  | id i => rfl
  | step h δ ih =>
    simp only [unwrapStepAt]; split
    · rename_i hcond; rcases hcond with ⟨rfl, rfl⟩; simp [Hole.insideBorrowedValue, ValStep.isBorrowed]
    · simp [Hole.insideBorrowedValue, ih]

@[simp]
theorem insideSharedValue_unwrapStepAt_loc (h_target h : Hole) :
    (h.unwrapStepAt h_target .loc).insideSharedValue = h.insideSharedValue := by
  induction h with
  | id i => rfl
  | step h δ ih =>
    simp only [unwrapStepAt]; split
    · rename_i hcond; rcases hcond with ⟨rfl, rfl⟩; simp [Hole.insideSharedValue, ValStep.isShared]
    · simp [Hole.insideSharedValue, ih]

theorem not_step_borrowMut_isPrefixOf_of_not_insideBorrowedValue
    {h_bor h : Hole} (hnotIn : h.insideBorrowedValue = Bool.false) :
    ¬ (Hole.step h_bor .borrowMut).IsPrefixOf h := by
  intro hp; obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  rw [insideBorrowedValue_step_borrowMut_append] at hnotIn; contradiction

theorem not_step_loanShr_isPrefixOf_of_not_insideBorrowedValue
    {h_loan h : Hole} (hnotIn : h.insideBorrowedValue = Bool.false) :
    ¬ (Hole.step h_loan .loanShr).IsPrefixOf h := by
  intro hp; obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  rw [insideBorrowedValue_step_loanShr_append] at hnotIn; contradiction

theorem not_step_loanShr_isPrefixOf_of_not_insideSharedValue
    {h_loan h : Hole} (hnotIn : h.insideSharedValue = Bool.false) :
    ¬ (Hole.step h_loan .loanShr).IsPrefixOf h := by
  intro hp; obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  rw [insideSharedValue_step_loanShr_append] at hnotIn; contradiction

theorem insideSharedValue_moveMutBorAt_eq_false
    {h_bor h_loan h : Hole}
    (hloan_notIn : h_loan.insideSharedValue = Bool.false)
    (h_notIn : h.insideSharedValue = Bool.false) :
    (h.moveMutBorAt h_bor h_loan).insideSharedValue = Bool.false := by
  induction h with
  | id i => rfl
  | step h δ ih =>
    simp only [Hole.insideSharedValue, Bool.or_eq_false_iff] at h_notIn
    simp only [moveMutBorAt]
    split
    · simp [Hole.insideSharedValue, ValStep.isShared, hloan_notIn]
    · simp [Hole.insideSharedValue, h_notIn.1, ih h_notIn.2]

end Hole

end LeanDev.LLBC
