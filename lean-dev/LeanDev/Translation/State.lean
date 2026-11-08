import LeanDev.LLBC.Semantics
import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.Translation.Syntax

namespace LeanDev.LLBCSharp

/-! ## 2. Value, Hole, and State Translations -/

/-- Partial translation of a pure `LLBC` value from `LeanDev.LLBC.Val` to `LeanDev.LLBCSharp.Val`
    (returns `none` on `HLPL`-only `.loc` and `.ptr` constructs). -/
def toSymbolicVal? : LeanDev.LLBC.Val → Option LeanDev.LLBCSharp.Val
  | .lit l => some (.lit (toSymbolicLit l))
  | .left v τ₁ => (toSymbolicVal? v).map (fun w => .left w (toSymbolicTy τ₁))
  | .right v τ₀ => (toSymbolicVal? v).map (fun w => .right w (toSymbolicTy τ₀))
  | .pair v₀ v₁ =>
    match toSymbolicVal? v₀, toSymbolicVal? v₁ with
    | some w₀, some w₁ => some (.pair w₀ w₁)
    | _, _ => none
  | .bot τ => some (.bot (toSymbolicTy τ))
  | .loanMut ℓ τ => some (.loanMut ℓ (toSymbolicTy τ))
  | .borrowMut ℓ v => (toSymbolicVal? v).map (.borrowMut ℓ)
  | .loanShr ℓ v => (toSymbolicVal? v).map (.loanShr ℓ)
  | .borrowShr ℓ => some (.borrowShr ℓ .unit)
  | .borrowRes ℓ => some (.borrowRes ℓ .unit)
  | .loc _ _ | .ptr _ => none

/-- Partial reverse translation of a concrete value from `LeanDev.LLBCSharp.Val` to `LeanDev.LLBC.Val`
    (returns `none` on symbolic `.sym` and `.ignored` constructs). -/
def ofSymbolicVal? : LeanDev.LLBCSharp.Val → Option LeanDev.LLBC.Val
  | .lit l => some (.lit (ofSymbolicLit l))
  | .left v τ₁ => (ofSymbolicVal? v).map (fun w => .left w (ofSymbolicTy τ₁))
  | .right v τ₀ => (ofSymbolicVal? v).map (fun w => .right w (ofSymbolicTy τ₀))
  | .pair v₀ v₁ =>
    match ofSymbolicVal? v₀, ofSymbolicVal? v₁ with
    | some w₀, some w₁ => some (.pair w₀ w₁)
    | _, _ => none
  | .bot τ => some (.bot (ofSymbolicTy τ))
  | .loanMut ℓ τ => some (.loanMut ℓ (ofSymbolicTy τ))
  | .borrowMut ℓ v => (ofSymbolicVal? v).map (.borrowMut ℓ)
  | .loanShr ℓ v => (ofSymbolicVal? v).map (.loanShr ℓ)
  | .borrowShr ℓ _ => some (.borrowShr ℓ)
  | .borrowRes ℓ _ => some (.borrowRes ℓ)
  | .sym _ _ | .ignored _ => none

/-- Total conversion to symbolic of an `LLBC` value to `LLBCSharp.Val` (coincides with `toSymbolicVal?` on `isLLBC` values,
    defaulting untyped `.borrowShr` / `.borrowRes` pointee annotations to `.unit`). -/
def toSymbolicVal : LeanDev.LLBC.Val → LeanDev.LLBCSharp.Val
  | .lit l => .lit (toSymbolicLit l)
  | .left v τ₁ => .left (toSymbolicVal v) (toSymbolicTy τ₁)
  | .right v τ₀ => .right (toSymbolicVal v) (toSymbolicTy τ₀)
  | .pair v₀ v₁ => .pair (toSymbolicVal v₀) (toSymbolicVal v₁)
  | .bot τ => .bot (toSymbolicTy τ)
  | .loanMut ℓ τ => .loanMut ℓ (toSymbolicTy τ)
  | .borrowMut ℓ v => .borrowMut ℓ (toSymbolicVal v)
  | .loanShr ℓ v => .loanShr ℓ (toSymbolicVal v)
  | .borrowShr ℓ => .borrowShr ℓ .unit
  | .borrowRes ℓ => .borrowRes ℓ .unit
  | .loc _ _ | .ptr _ => .bot

/-- Total conversion to concrete of a concrete `LLBCSharp` value to `LLBC.Val` (coincides with `ofSymbolicVal?` on `isConcrete` values). -/
def ofSymbolicVal : LeanDev.LLBCSharp.Val → LeanDev.LLBC.Val
  | .lit l => .lit (ofSymbolicLit l)
  | .left v τ₁ => .left (ofSymbolicVal v) (ofSymbolicTy τ₁)
  | .right v τ₀ => .right (ofSymbolicVal v) (ofSymbolicTy τ₀)
  | .pair v₀ v₁ => .pair (ofSymbolicVal v₀) (ofSymbolicVal v₁)
  | .bot τ => .bot (ofSymbolicTy τ)
  | .loanMut ℓ τ => .loanMut ℓ (ofSymbolicTy τ)
  | .borrowMut ℓ v => .borrowMut ℓ (ofSymbolicVal v)
  | .loanShr ℓ v => .loanShr ℓ (ofSymbolicVal v)
  | .borrowShr ℓ _ => .borrowShr ℓ
  | .borrowRes ℓ _ => .borrowRes ℓ
  | .sym _ τ => .bot (ofSymbolicTy τ)
  | .ignored τ => .bot (ofSymbolicTy τ)

@[simp]
theorem ofSymbolicVal_sizeof (v : LeanDev.LLBCSharp.Val) :
    (ofSymbolicVal v).sizeof = v.sizeof := by
  induction v <;> simp [ofSymbolicVal, Val.sizeof, LeanDev.LLBC.Val.sizeof, *]

theorem toSymbolicVal_sizeof_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (toSymbolicVal v).sizeof = v.sizeof := by
  induction v <;> simp_all [toSymbolicVal, Val.sizeof, LeanDev.LLBC.Val.sizeof, LeanDev.LLBC.Val.isLLBC]

theorem toSymbolicVal_isConcrete (v : LeanDev.LLBC.Val) :
    (toSymbolicVal v).isConcrete = Bool.true := by
  induction v <;> simp [toSymbolicVal, Val.isConcrete, *]

theorem ofSymbolicVal_isLLBC (v : LeanDev.LLBCSharp.Val) :
    (ofSymbolicVal v).isLLBC = Bool.true := by
  induction v <;> simp [ofSymbolicVal, LeanDev.LLBC.Val.isLLBC, *]

theorem ofSymbolicVal_toSymbolicVal_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    ofSymbolicVal (toSymbolicVal v) = v := by
  induction v <;> simp_all [toSymbolicVal, ofSymbolicVal, LeanDev.LLBC.Val.isLLBC]

theorem toSymbolicVal?_eq_some_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    toSymbolicVal? v = some (toSymbolicVal v) := by
  induction v <;> simp_all [toSymbolicVal?, toSymbolicVal, LeanDev.LLBC.Val.isLLBC]

theorem ofSymbolicVal?_eq_some_of_isConcrete {v : LeanDev.LLBCSharp.Val} (hv : v.isConcrete = Bool.true) :
    ofSymbolicVal? v = some (ofSymbolicVal v) := by
  induction v <;> simp_all [ofSymbolicVal?, ofSymbolicVal, Val.isConcrete]

theorem ofSymbolicVal?_toSymbolicVal? {v : LeanDev.LLBC.Val} {w : LeanDev.LLBCSharp.Val}
    (h : toSymbolicVal? v = some w) : ofSymbolicVal? w = some v := by
  induction v generalizing w with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | loc _ _ | ptr _ =>
    simp [toSymbolicVal?] at h; try (subst h; simp [ofSymbolicVal?])
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [toSymbolicVal?, Option.map_eq_some_iff] at h
    obtain ⟨w₀, hw₀, rfl⟩ := h
    simp [ofSymbolicVal?, ih hw₀]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [toSymbolicVal?] at h
    split at h <;> try contradiction
    cases h; simp [ofSymbolicVal?, ih₀ ‹_›, ih₁ ‹_›]

/-! ### Preservation of Value Predicates Across `toSymbolicVal` and `ofSymbolicVal` -/

theorem toSymbolicVal_canTakeMutBor_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (toSymbolicVal v).canTakeMutBor = v.canTakeMutBor := by
  induction v <;> simp_all [toSymbolicVal, Val.canTakeMutBor, LeanDev.LLBC.Val.canTakeMutBor, LeanDev.LLBC.Val.isLLBC]

theorem toSymbolicVal_canTakeImmBor_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (toSymbolicVal v).canTakeImmBor = v.canTakeImmBor := by
  induction v <;> simp_all [toSymbolicVal, Val.canTakeImmBor, LeanDev.LLBC.Val.canTakeImmBor, LeanDev.LLBC.Val.isLLBC]

theorem toSymbolicVal_canEndMutBor_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (toSymbolicVal v).canEndMutBor = v.canEndMutBor := by
  induction v <;> simp_all [toSymbolicVal, Val.canEndMutBor, LeanDev.LLBC.Val.canEndMutBor, LeanDev.LLBC.Val.isLLBC]

theorem toSymbolicVal_hasOuterLoan_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (toSymbolicVal v).hasOuterLoan = v.hasOuterLoan := by
  induction v <;> simp_all [toSymbolicVal, Val.hasOuterLoan, LeanDev.LLBC.Val.hasOuterLoan, LeanDev.LLBC.Val.isLLBC]

theorem toSymbolicVal_canOverwriteInAssign_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (toSymbolicVal v).canOverwriteInAssign = v.canOverwriteInAssign .llbc := by
  simp [Val.canOverwriteInAssign, LeanDev.LLBC.Val.canOverwriteInAssign,
    toSymbolicVal_hasOuterLoan_of_isLLBC hv]

theorem toSymbolicVal_containsLoan_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) (ℓ : Loan) :
    (toSymbolicVal v).containsLoan ℓ = v.containsLoan ℓ := by
  induction v <;> simp_all [toSymbolicVal, Val.containsLoan, LeanDev.LLBC.Val.containsLoan, LeanDev.LLBC.Val.isLLBC]

theorem toSymbolicVal_containsBorrowShrRes_of_isLLBC {v : LeanDev.LLBC.Val}
    (hv : v.isLLBC = Bool.true) (ℓ : Loan) :
    (toSymbolicVal v).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  induction v <;> simp_all [toSymbolicVal, Val.containsBorrowShrRes, LeanDev.LLBC.Val.containsBorrowShrRes, LeanDev.LLBC.Val.isLLBC]

theorem toSymbolicVal_stripLoans_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (toSymbolicVal v).stripLoans = toSymbolicVal v.stripLoansAndLocs := by
  induction v <;> simp_all [toSymbolicVal, Val.stripLoans, LeanDev.LLBC.Val.stripLoansAndLocs, LeanDev.LLBC.Val.isLLBC]

/-! ### Value Erasure Relation (`ValEraseRel`) -/

/-- One-way value erasure relation between a concrete `LeanDev.LLBC.Val` and a concrete
    `LeanDev.LLBCSharp.Val`: erases `.borrowShr` / `.borrowRes` pointee type annotations `(τ : Ty)`
    and relates `.bot` / `.loanMut` / `.left` / `.right` type annotations up to `sizeof` equality. -/
inductive ValEraseRel : LeanDev.LLBC.Val → LeanDev.LLBCSharp.Val → Prop where
  | lit (l : LeanDev.LLBC.Lit) :
      ValEraseRel (.lit l) (.lit (toSymbolicLit l))
  | left {v_l : LeanDev.LLBC.Val} {v_s : LeanDev.LLBCSharp.Val}
      {τ_l : LeanDev.LLBC.Ty} {τ_s : LeanDev.LLBCSharp.Ty}
      (hv : ValEraseRel v_l v_s) (hsz : τ_l.sizeof = τ_s.sizeof) :
      ValEraseRel (.left v_l τ_l) (.left v_s τ_s)
  | right {v_l : LeanDev.LLBC.Val} {v_s : LeanDev.LLBCSharp.Val}
      {τ_l : LeanDev.LLBC.Ty} {τ_s : LeanDev.LLBCSharp.Ty}
      (hv : ValEraseRel v_l v_s) (hsz : τ_l.sizeof = τ_s.sizeof) :
      ValEraseRel (.right v_l τ_l) (.right v_s τ_s)
  | pair {v₀_l v₁_l : LeanDev.LLBC.Val} {v₀_s v₁_s : LeanDev.LLBCSharp.Val}
      (hv₀ : ValEraseRel v₀_l v₀_s) (hv₁ : ValEraseRel v₁_l v₁_s) :
      ValEraseRel (.pair v₀_l v₁_l) (.pair v₀_s v₁_s)
  | bot {τ_l : LeanDev.LLBC.Ty} {τ_s : LeanDev.LLBCSharp.Ty}
      (hsz : τ_l.sizeof = τ_s.sizeof) :
      ValEraseRel (.bot τ_l) (.bot τ_s)
  | loanMut (ℓ : Loan) {τ_l : LeanDev.LLBC.Ty} {τ_s : LeanDev.LLBCSharp.Ty}
      (hsz : τ_l.sizeof = τ_s.sizeof) :
      ValEraseRel (.loanMut ℓ τ_l) (.loanMut ℓ τ_s)
  | borrowMut (ℓ : Loan) {v_l : LeanDev.LLBC.Val} {v_s : LeanDev.LLBCSharp.Val}
      (hv : ValEraseRel v_l v_s) :
      ValEraseRel (.borrowMut ℓ v_l) (.borrowMut ℓ v_s)
  | loanShr (ℓ : Loan) {v_l : LeanDev.LLBC.Val} {v_s : LeanDev.LLBCSharp.Val}
      (hv : ValEraseRel v_l v_s) :
      ValEraseRel (.loanShr ℓ v_l) (.loanShr ℓ v_s)
  | borrowShr (ℓ : Loan) (τ_s : LeanDev.LLBCSharp.Ty) :
      ValEraseRel (.borrowShr ℓ) (.borrowShr ℓ τ_s)
  | borrowRes (ℓ : Loan) (τ_s : LeanDev.LLBCSharp.Ty) :
      ValEraseRel (.borrowRes ℓ) (.borrowRes ℓ τ_s)

namespace ValEraseRel

theorem isLLBC {v_l : LeanDev.LLBC.Val} {v_s : LeanDev.LLBCSharp.Val}
    (h : ValEraseRel v_l v_s) : v_l.isLLBC = Bool.true := by
  induction h <;> simp_all [LeanDev.LLBC.Val.isLLBC]

theorem isConcrete {v_l : LeanDev.LLBC.Val} {v_s : LeanDev.LLBCSharp.Val}
    (h : ValEraseRel v_l v_s) : v_s.isConcrete = Bool.true := by
  induction h <;> simp_all [Val.isConcrete]

theorem ofSymbolicVal {v_s : LeanDev.LLBCSharp.Val}
    (hv : v_s.isConcrete = Bool.true) :
    ValEraseRel (_root_.LeanDev.LLBCSharp.ofSymbolicVal v_s) v_s := by
  induction v_s with
  | lit l =>
    simpa [ _root_.LeanDev.LLBCSharp.ofSymbolicVal, toSymbolicLit_ofSymbolicLit] using
      ValEraseRel.lit (ofSymbolicLit l)
  | left v τ₁ ih =>
    simp only [Val.isConcrete] at hv
    exact .left (ih hv) (ofSymbolicTy_sizeof τ₁)
  | right v τ₀ ih =>
    simp only [Val.isConcrete] at hv
    exact .right (ih hv) (ofSymbolicTy_sizeof τ₀)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isConcrete, Bool.and_eq_true] at hv
    exact .pair (ih₀ hv.1) (ih₁ hv.2)
  | bot τ => exact .bot (ofSymbolicTy_sizeof τ)
  | loanMut ℓ τ => exact .loanMut ℓ (ofSymbolicTy_sizeof τ)
  | borrowMut ℓ v ih =>
    simp only [Val.isConcrete] at hv
    exact .borrowMut ℓ (ih hv)
  | loanShr ℓ v ih =>
    simp only [Val.isConcrete] at hv
    exact .loanShr ℓ (ih hv)
  | borrowShr ℓ τ => exact .borrowShr ℓ τ
  | borrowRes ℓ τ => exact .borrowRes ℓ τ
  | sym _ _ | ignored _ => simp [Val.isConcrete] at hv

theorem toSymbolicVal {v_l : LeanDev.LLBC.Val}
    (hv : v_l.isLLBC = Bool.true) :
    ValEraseRel v_l (_root_.LeanDev.LLBCSharp.toSymbolicVal v_l) := by
  induction v_l with
  | lit l => exact .lit l
  | left v τ₁ ih =>
    simp only [LeanDev.LLBC.Val.isLLBC] at hv
    exact .left (ih hv) (toSymbolicTy_sizeof τ₁).symm
  | right v τ₀ ih =>
    simp only [LeanDev.LLBC.Val.isLLBC] at hv
    exact .right (ih hv) (toSymbolicTy_sizeof τ₀).symm
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [LeanDev.LLBC.Val.isLLBC, Bool.and_eq_true] at hv
    exact .pair (ih₀ hv.1) (ih₁ hv.2)
  | bot τ => exact .bot (toSymbolicTy_sizeof τ).symm
  | loanMut ℓ τ => exact .loanMut ℓ (toSymbolicTy_sizeof τ).symm
  | borrowMut ℓ v ih =>
    simp only [LeanDev.LLBC.Val.isLLBC] at hv
    exact .borrowMut ℓ (ih hv)
  | loanShr ℓ v ih =>
    simp only [LeanDev.LLBC.Val.isLLBC] at hv
    exact .loanShr ℓ (ih hv)
  | borrowShr ℓ => exact .borrowShr ℓ .unit
  | borrowRes ℓ => exact .borrowRes ℓ .unit
  | loc _ _ | ptr _ => simp [LeanDev.LLBC.Val.isLLBC] at hv

theorem sizeof_eq {v_l : LeanDev.LLBC.Val} {v_s : LeanDev.LLBCSharp.Val}
    (h : ValEraseRel v_l v_s) : v_l.sizeof = v_s.sizeof := by
  induction h <;> simp_all [Val.sizeof, LeanDev.LLBC.Val.sizeof]

theorem canTakeMutBor_eq {v_l : LeanDev.LLBC.Val} {v_s : LeanDev.LLBCSharp.Val}
    (h : ValEraseRel v_l v_s) : v_l.canTakeMutBor = v_s.canTakeMutBor := by
  induction h <;> simp_all [Val.canTakeMutBor, LeanDev.LLBC.Val.canTakeMutBor]

theorem canMove_eq {v_l : LeanDev.LLBC.Val} {v_s : LeanDev.LLBCSharp.Val}
    (h : ValEraseRel v_l v_s) : v_l.canMove .llbc = v_s.canMove :=
  h.canTakeMutBor_eq

theorem canTakeImmBor_eq {v_l : LeanDev.LLBC.Val} {v_s : LeanDev.LLBCSharp.Val}
    (h : ValEraseRel v_l v_s) : v_l.canTakeImmBor = v_s.canTakeImmBor := by
  induction h <;> simp_all [Val.canTakeImmBor, LeanDev.LLBC.Val.canTakeImmBor]

theorem canEndMutBor_eq {v_l : LeanDev.LLBC.Val} {v_s : LeanDev.LLBCSharp.Val}
    (h : ValEraseRel v_l v_s) : v_l.canEndMutBor = v_s.canEndMutBor := by
  induction h <;> simp_all [Val.canEndMutBor, LeanDev.LLBC.Val.canEndMutBor]

theorem hasOuterLoan_eq {v_l : LeanDev.LLBC.Val} {v_s : LeanDev.LLBCSharp.Val}
    (h : ValEraseRel v_l v_s) : v_l.hasOuterLoan = v_s.hasOuterLoan := by
  induction h <;> simp_all [Val.hasOuterLoan, LeanDev.LLBC.Val.hasOuterLoan]

theorem canOverwriteInAssign_eq {v_l : LeanDev.LLBC.Val} {v_s : LeanDev.LLBCSharp.Val}
    (h : ValEraseRel v_l v_s) : v_l.canOverwriteInAssign .llbc = v_s.canOverwriteInAssign := by
  simp [Val.canOverwriteInAssign, LeanDev.LLBC.Val.canOverwriteInAssign, h.hasOuterLoan_eq]

theorem containsLoan_eq {v_l : LeanDev.LLBC.Val} {v_s : LeanDev.LLBCSharp.Val}
    (h : ValEraseRel v_l v_s) (ℓ : Loan) : v_l.containsLoan ℓ = v_s.containsLoan ℓ := by
  induction h <;> simp_all [Val.containsLoan, LeanDev.LLBC.Val.containsLoan]

theorem containsBorrowShrRes_eq {v_l : LeanDev.LLBC.Val} {v_s : LeanDev.LLBCSharp.Val}
    (h : ValEraseRel v_l v_s) (ℓ : Loan) :
    v_l.containsBorrowShrRes ℓ = v_s.containsBorrowShrRes ℓ := by
  induction h <;> simp_all [Val.containsBorrowShrRes, LeanDev.LLBC.Val.containsBorrowShrRes]

theorem stripLoans {v_l : LeanDev.LLBC.Val} {v_s : LeanDev.LLBCSharp.Val}
    (h : ValEraseRel v_l v_s) :
    ValEraseRel v_l.stripLoansAndLocs v_s.stripLoans := by
  induction h with
  | loanShr _ _ ih => exact ih
  | lit l => exact .lit l
  | left hv hsz => exact .left hv hsz
  | right hv hsz => exact .right hv hsz
  | pair hv₀ hv₁ => exact .pair hv₀ hv₁
  | bot hsz => exact .bot hsz
  | loanMut ℓ hsz => exact .loanMut ℓ hsz
  | borrowMut ℓ hv => exact .borrowMut ℓ hv
  | borrowShr ℓ τ_s => exact .borrowShr ℓ τ_s
  | borrowRes ℓ τ_s => exact .borrowRes ℓ τ_s

theorem sharedLoanStep {Ω : LeanDev.LLBC.State} {S : State}
    {v_l : LeanDev.LLBC.Val} {v_s v'_s : Val} {ℓ : Loan}
    (hv : ValEraseRel v_l v_s)
    (hfresh : S.FreshLoan ℓ → Ω.FreshLoan ℓ)
    (hstep : SharedLoanStep S v_s v'_s ℓ) :
    ∃ v'_l, ValEraseRel v'_l v'_s ∧ LeanDev.LLBC.SharedLoanStep Ω v_l v'_l ℓ := by
  rcases hstep with ⟨v''_s, rfl, rfl⟩ | ⟨hne, hfl, rfl⟩
  · cases hv with
    | loanShr _ hv'' => exact ⟨_, .loanShr ℓ hv'', Or.inl ⟨_, rfl, rfl⟩⟩
  · refine ⟨.loanShr ℓ v_l, .loanShr ℓ hv, Or.inr ⟨fun ℓ₀ v''_l hEq => ?_, hfresh hfl, rfl⟩⟩
    subst hEq
    cases hv with
    | loanShr _ _ => exact hne ℓ₀ _ rfl

theorem bot_ofSymbolicTy (τ : Ty) :
    ValEraseRel (.bot (ofSymbolicTy τ)) (.bot τ) :=
  .bot (ofSymbolicTy_sizeof τ)

theorem loanMut_ofSymbolicTy (ℓ : Loan) (τ : Ty) :
    ValEraseRel (.loanMut ℓ (ofSymbolicTy τ)) (.loanMut ℓ τ) :=
  .loanMut ℓ (ofSymbolicTy_sizeof τ)

theorem bot_one {τ_s : Ty} (h : τ_s.sizeof = 1 := by rfl) :
    ValEraseRel .bot (.bot τ_s) :=
  .bot (by simpa [LeanDev.LLBC.Ty.sizeof] using h.symm)

end ValEraseRel

/-! ### Hole Translations -/

/-- Translate a `ValStep` from `LeanDev.LLBC` to `LeanDev.LLBCSharp` (returns `none` on `.loc`). -/
def toSymbolicValStep? : LeanDev.LLBC.ValStep → Option LeanDev.LLBCSharp.ValStep
  | .fst => some .fst
  | .snd => some .snd
  | .left => some .left
  | .right => some .right
  | .borrowMut => some .borrowMut
  | .loanShr => some .loanShr
  | .loc => none

/-- OfSymbolic a `ValStep` from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicValStep : LeanDev.LLBCSharp.ValStep → LeanDev.LLBC.ValStep
  | .fst => .fst
  | .snd => .snd
  | .left => .left
  | .right => .right
  | .borrowMut => .borrowMut
  | .loanShr => .loanShr

@[simp]
theorem toSymbolicValStep?_ofSymbolicValStep (δ : LeanDev.LLBCSharp.ValStep) :
    toSymbolicValStep? (ofSymbolicValStep δ) = some δ := by
  cases δ <;> rfl

@[simp]
theorem ofSymbolicValStep_isBorrowed (δ : LeanDev.LLBCSharp.ValStep) :
    (ofSymbolicValStep δ).isBorrowed = δ.isBorrowed := by
  cases δ <;> rfl

@[simp]
theorem ofSymbolicValStep_isShared (δ : LeanDev.LLBCSharp.ValStep) :
    (ofSymbolicValStep δ).isShared = δ.isShared := by
  cases δ <;> rfl

/-- Translate a `Hole` from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def toSymbolicHole? : LeanDev.LLBC.Hole → Option LeanDev.LLBCSharp.Hole
  | .id i => some (.id (toSymbolicIdent i))
  | .step h δ =>
    match toSymbolicHole? h, toSymbolicValStep? δ with
    | some h', some δ' => some (.step h' δ')
    | _, _ => none

/-- OfSymbolic an environment hole (`h.insideAbs = false`) from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicHole : LeanDev.LLBCSharp.Hole → LeanDev.LLBC.Hole
  | .id i => .id (ofSymbolicIdent i)
  | .abs absId _ => .id (.unnamed absId)
  | .step h δ => .step (ofSymbolicHole h) (ofSymbolicValStep δ)

theorem toSymbolicHole?_ofSymbolicHole_of_not_insideAbs {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    toSymbolicHole? (ofSymbolicHole h) = some h := by
  induction h <;> simp_all [Hole.insideAbs, ofSymbolicHole, toSymbolicHole?]

theorem ofSymbolicHole_insideBorrowedValue_of_not_insideAbs {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    (ofSymbolicHole h).insideBorrowedValue = h.insideBorrowedValue := by
  induction h <;> simp_all [Hole.insideAbs, ofSymbolicHole, Hole.insideBorrowedValue, LeanDev.LLBC.Hole.insideBorrowedValue]

theorem ofSymbolicHole_insideSharedValue_of_not_insideAbs {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    (ofSymbolicHole h).insideSharedValue = h.insideSharedValue := by
  induction h <;> simp_all [Hole.insideAbs, ofSymbolicHole, Hole.insideSharedValue, LeanDev.LLBC.Hole.insideSharedValue]

/-! ### State Conversion to symbolic, Conversion to concrete, and Pointwise Lookup Lemmas -/

/-- ToSymbolic an `LLBC` state (`LeanDev.LLBC.State`) to an `LLBCSharp` state (`LeanDev.LLBCSharp.State`),
    filtering to active-frame (`frame = 0`) program variables and unnamed ghost variables. -/
def toSymbolicState (Ω : LeanDev.LLBC.State) : LeanDev.LLBCSharp.State :=
  { env := Iris.Std.PartialMap.ofList (M := LeanDev.LLBCSharp.StateF)
      ((Iris.Std.FiniteMap.toList (M := LeanDev.LLBC.StateF) Ω).filterMap fun (id, v) =>
        (toSymbolicIdent? id).map (fun id' => (id', toSymbolicVal v)))
    abs := [] }

/-- OfSymbolic an `LLBCSharp` state (`LeanDev.LLBCSharp.State`) to an `LLBC` state (`LeanDev.LLBC.State`). -/
def ofSymbolicState (Ω : LeanDev.LLBCSharp.State) : LeanDev.LLBC.State :=
  Iris.Std.PartialMap.map (M := LeanDev.LLBC.StateF) ofSymbolicVal
    (Iris.Std.FiniteMap.kmap (M := LeanDev.LLBCSharp.StateF) (M' := LeanDev.LLBC.StateF) ofSymbolicIdent Ω.env)

private theorem filterMap_map_fst (L : List (LeanDev.LLBC.Ident × LeanDev.LLBC.Val)) :
    (L.filterMap fun (id, v) => (toSymbolicIdent? id).map (fun id' => (id', toSymbolicVal v))).map Prod.fst =
    (L.map Prod.fst).filterMap toSymbolicIdent? := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨id, v⟩
    simp only [List.filterMap_cons, List.map_cons]
    cases toSymbolicIdent? id with
    | none => simp [ih]
    | some id' => simp [ih]

private theorem noDupKeys_toSymbolicState_list (Ω : LeanDev.LLBC.State) :
    Iris.Std.NoDupKeys ((Iris.Std.FiniteMap.toList (M := LeanDev.LLBC.StateF) Ω).filterMap fun (id, v) =>
      (toSymbolicIdent? id).map (fun id' => (id', toSymbolicVal v))) := by
  change List.Nodup _
  rw [filterMap_map_fst]
  refine FromMathlib.Nodup.filterMap (fun a a' b hb hb' => ?_)
    (Iris.Std.LawfulFiniteMap.toList_noDupKeys (M := LeanDev.LLBC.StateF) (m := Ω))
  simp only [Option.mem_def] at hb hb'
  exact toSymbolicIdent?_injective hb hb'

@[simp]
theorem toSymbolicState_abs (Ω : LeanDev.LLBC.State) :
    (toSymbolicState Ω).abs = [] := rfl

@[simp]
theorem toSymbolicState_apply (Ω : LeanDev.LLBC.State) (id : LeanDev.LLBCSharp.Ident) :
    (toSymbolicState Ω) id = (Ω (ofSymbolicIdent id)).map toSymbolicVal := by
  change Iris.Std.PartialMap.get? (M := LeanDev.LLBCSharp.StateF) (toSymbolicState Ω).env id = _
  dsimp [toSymbolicState]
  have hdup := noDupKeys_toSymbolicState_list Ω
  cases hget : Ω (ofSymbolicIdent id) with
  | some v =>
    have hmem : (ofSymbolicIdent id, v) ∈ Iris.Std.FiniteMap.toList (M := LeanDev.LLBC.StateF) Ω :=
      Iris.Std.LawfulFiniteMap.toList_get.mpr hget
    have hfilter : (id, toSymbolicVal v) ∈
        ((Iris.Std.FiniteMap.toList (M := LeanDev.LLBC.StateF) Ω).filterMap fun (id', v') =>
          (toSymbolicIdent? id').map (fun id'' => (id'', toSymbolicVal v'))) := by
      refine List.mem_filterMap.mpr ⟨(ofSymbolicIdent id, v), hmem, ?_⟩
      simp only [toSymbolicIdent?_ofSymbolicIdent, Option.map_some]
    exact Iris.Std.LawfulPartialMap.get?_ofList_some hfilter hdup
  | none =>
    refine Iris.Std.LawfulPartialMap.get?_ofList_none ?_ hdup
    rintro ⟨w, hw⟩
    obtain ⟨⟨k, v'⟩, hk, heq⟩ := List.mem_filterMap.mp hw
    simp only [Option.map_eq_some_iff] at heq
    obtain ⟨id'', hid'', heq'⟩ := heq
    have hk_eq : k = ofSymbolicIdent id := (ofSymbolicIdent_eq_of_toSymbolicIdent? (by
      have heq_fst := (Prod.mk.injEq _ _ _ _).mp heq'
      rwa [heq_fst.1] at hid'')).symm
    subst hk_eq
    have hget' : Ω (ofSymbolicIdent id) = some v' :=
      Iris.Std.LawfulFiniteMap.toList_get.mp hk
    simp [hget'] at hget

theorem get?_kmap_ofSymbolicIdent (env : LeanDev.LLBCSharp.Env) (id : LeanDev.LLBCSharp.Ident) :
    Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF)
      (Iris.Std.FiniteMap.kmap (M := LeanDev.LLBCSharp.StateF) (M' := LeanDev.LLBC.StateF) ofSymbolicIdent env) (ofSymbolicIdent id) =
      Iris.Std.PartialMap.get? (M := LeanDev.LLBCSharp.StateF) env id := by
  have hnodup := Iris.Std.LawfulFiniteMap.noDupKeys_map_key ofSymbolicIdent_injective
    (Iris.Std.LawfulFiniteMap.toList_noDupKeys (M := LeanDev.LLBCSharp.StateF) (m := env))
  cases hget : Iris.Std.PartialMap.get? env id with
  | some v =>
    refine Iris.Std.LawfulPartialMap.get?_ofList_some ?_ hnodup
    exact List.mem_map.mpr ⟨(id, v), Iris.Std.LawfulFiniteMap.toList_get.mpr hget, rfl⟩
  | none =>
    refine Iris.Std.LawfulPartialMap.get?_ofList_none ?_ hnodup
    rintro ⟨v, hv⟩
    obtain ⟨⟨k, v'⟩, hk, heq⟩ := List.mem_map.mp hv
    have hk_eq : k = id := ofSymbolicIdent_injective (Prod.ext_iff.mp heq).1
    subst hk_eq
    have hget' := (Iris.Std.LawfulFiniteMap.toList_get (M := LeanDev.LLBCSharp.StateF)).mp hk
    simp [hget'] at hget

@[simp]
theorem ofSymbolicState_apply (Ω : LeanDev.LLBCSharp.State) (id : LeanDev.LLBCSharp.Ident) :
    (ofSymbolicState Ω) (ofSymbolicIdent id) = (Ω id).map ofSymbolicVal := by
  change Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF) (ofSymbolicState Ω) (ofSymbolicIdent id) = _
  dsimp [ofSymbolicState]
  rw [Iris.Std.LawfulPartialMap.get?_map (M := LeanDev.LLBC.StateF), get?_kmap_ofSymbolicIdent]
  rfl

theorem toSymbolicState_isConcrete (Ω : LeanDev.LLBC.State) :
    (toSymbolicState Ω).isConcrete := by
  refine ⟨rfl, ?_⟩
  intro id v h
  simp only [toSymbolicState_apply, Option.map_eq_some_iff] at h
  obtain ⟨v₀, _, rfl⟩ := h
  exact toSymbolicVal_isConcrete v₀

theorem ofSymbolicState_isLLBC (Ω : LeanDev.LLBCSharp.State) :
    (ofSymbolicState Ω).isLLBC := by
  intro id v h
  change Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF) (ofSymbolicState Ω) id = some v at h
  dsimp [ofSymbolicState] at h
  rw [Iris.Std.LawfulPartialMap.get?_map (M := LeanDev.LLBC.StateF)] at h
  cases hget : Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF)
    (Iris.Std.FiniteMap.kmap (M := LeanDev.LLBCSharp.StateF) (M' := LeanDev.LLBC.StateF) ofSymbolicIdent Ω.env) id with
  | none => simp [hget] at h
  | some v₀ =>
    simp [hget] at h; subst h
    exact ofSymbolicVal_isLLBC v₀

theorem ofSymbolicState_isSingleFrame (S : State) : (ofSymbolicState S).isSingleFrame := by
  intro f x hf
  change Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF) (ofSymbolicState S) (.scoped ⟨f, x⟩) = none
  dsimp [ofSymbolicState]
  rw [Iris.Std.LawfulPartialMap.get?_map (M := LeanDev.LLBC.StateF)]
  cases hget : Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF)
    (Iris.Std.FiniteMap.kmap (M := LeanDev.LLBCSharp.StateF) (M' := LeanDev.LLBC.StateF) ofSymbolicIdent S.env) (.scoped ⟨f, x⟩) with
  | none => rfl
  | some v =>
    exfalso
    have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := LeanDev.LLBC.StateF)).mpr hget
    have hperm := Iris.Std.LawfulFiniteMap.toList_kmap (M := LeanDev.LLBCSharp.StateF) (M' := LeanDev.LLBC.StateF)
      (f := ofSymbolicIdent) ofSymbolicIdent_injective (m := S.env)
    rw [hperm.mem_iff, List.mem_map] at hmem
    obtain ⟨⟨id', v'⟩, _, heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    obtain ⟨heq_id, _⟩ := heq
    cases id' with
    | var y =>
      simp only [ofSymbolicIdent, LeanDev.LLBC.Ident.var] at heq_id
      injection heq_id with heq_sv
      injection heq_sv with hf_eq _
      exact hf hf_eq.symm
    | unnamed u =>
      simp only [ofSymbolicIdent] at heq_id
      nomatch heq_id

private theorem beq_ofSymbolicIdent_var (id : LeanDev.LLBCSharp.Ident) (x : Var) :
    (ofSymbolicIdent id == LeanDev.LLBC.Ident.var x) = (id == .var x) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    cases id with
    | var y =>
      simp only [ofSymbolicIdent, LeanDev.LLBC.Ident.var] at h
      cases h; rfl
    | unnamed i =>
      simp only [ofSymbolicIdent, LeanDev.LLBC.Ident.var] at h
      nomatch h
  · intro h; subst h; rfl

private theorem beq_ofSymbolicIdent_unnamed (id : LeanDev.LLBCSharp.Ident) (u : Nat) :
    (ofSymbolicIdent id == LeanDev.LLBC.Ident.unnamed u) = (id == .unnamed u) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    cases id with
    | var y =>
      simp only [ofSymbolicIdent] at h
      nomatch h
    | unnamed i =>
      simp only [ofSymbolicIdent] at h
      cases h; rfl
  · intro h; subst h; rfl

@[simp]
theorem toSymbolicState_set_var (Ω : LeanDev.LLBC.State) (x : Var) (v : LeanDev.LLBC.Val) :
    toSymbolicState (Ω.set (.var x) v) = (toSymbolicState Ω).set (.var x) (toSymbolicVal v) := by
  refine State.ext (fun id' => ?_) rfl
  simp only [toSymbolicState_apply, State.set_apply, LeanDev.LLBC.State.set_apply, beq_ofSymbolicIdent_var]
  split <;> rfl

@[simp]
theorem toSymbolicState_set (Ω : LeanDev.LLBC.State) (x : Var) (v : LeanDev.LLBC.Val) :
    toSymbolicState (Ω.set (.var x) v) = (toSymbolicState Ω).set (.var x) (toSymbolicVal v) :=
  toSymbolicState_set_var Ω x v

@[simp]
theorem toSymbolicState_set_unnamed (Ω : LeanDev.LLBC.State) (u : Nat) (v : LeanDev.LLBC.Val) :
    toSymbolicState (Ω.set (.unnamed u) v) = (toSymbolicState Ω).set (.unnamed u) (toSymbolicVal v) := by
  refine State.ext (fun id' => ?_) rfl
  simp only [toSymbolicState_apply, State.set_apply, LeanDev.LLBC.State.set_apply, beq_ofSymbolicIdent_unnamed]
  split <;> rfl

@[simp]
theorem toSymbolicState_erase_var (Ω : LeanDev.LLBC.State) (x : Var) :
    toSymbolicState (Ω.erase (.var x)) = (toSymbolicState Ω).erase (.var x) := by
  refine State.ext (fun id' => ?_) rfl
  simp only [toSymbolicState_apply, State.erase_apply, LeanDev.LLBC.State.erase_apply, beq_ofSymbolicIdent_var]
  split <;> rfl

@[simp]
theorem toSymbolicState_empty :
    toSymbolicState LeanDev.LLBC.State.empty = LeanDev.LLBCSharp.State.empty := by
  refine State.ext (fun id' => ?_) rfl
  simp only [toSymbolicState_apply, LeanDev.LLBC.State.empty_apply, State.empty_apply]
  rfl

@[simp]
theorem toSymbolicState_erase (Ω : LeanDev.LLBC.State) (x : Var) :
    toSymbolicState (Ω.erase (.var x)) = (toSymbolicState Ω).erase (.var x) :=
  toSymbolicState_erase_var Ω x

@[simp]
theorem toSymbolicState_inDom (Ω : LeanDev.LLBC.State) (x : Var) :
    (toSymbolicState Ω).inDom x ↔ Ω.inDom x := by
  simp [State.inDom, LeanDev.LLBC.State.inDom, ofSymbolicIdent]

theorem ofSymbolicIdent_toSymbolicIdent_of_isSingleFrame {Ω : LeanDev.LLBC.State} (hsingle : Ω.isSingleFrame)
    {id : LeanDev.LLBC.Ident} {v : LeanDev.LLBC.Val} (hv : Ω id = some v) :
    ofSymbolicIdent (toSymbolicIdent id) = id := by
  cases id with
  | «scoped» sv =>
    obtain ⟨f, x⟩ := sv
    by_cases hf : f = 0
    · subst hf; rfl
    · exfalso; have := hsingle f x hf; rw [this] at hv; cases hv
  | unnamed u => rfl

theorem toSymbolicState_containsLoan_iff_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    (hsingle : Ω.isSingleFrame) (ℓ : Loan) :
    (toSymbolicState Ω).containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  simp only [State.containsLoan, LeanDev.LLBC.State.containsLoan, toSymbolicState_abs,
    List.not_mem_nil, false_and, exists_false, or_false, toSymbolicState_apply, Option.map_eq_some_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨id, _, ⟨v₀, hv₀, rfl⟩, hloan⟩
    exact ⟨ofSymbolicIdent id, v₀, hv₀, by rwa [toSymbolicVal_containsLoan_of_isLLBC (hΩ _ _ hv₀)] at hloan⟩
  · rintro ⟨id, v₀, hv₀, hloan⟩
    have heq := ofSymbolicIdent_toSymbolicIdent_of_isSingleFrame hsingle hv₀
    refine ⟨toSymbolicIdent id, _, ⟨v₀, ?_, rfl⟩, by rwa [toSymbolicVal_containsLoan_of_isLLBC (hΩ _ _ hv₀)]⟩
    rw [heq, hv₀]

theorem toSymbolicState_freshLoan_iff_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    (hsingle : Ω.isSingleFrame) (ℓ : Loan) :
    (toSymbolicState Ω).FreshLoan ℓ ↔ Ω.FreshLoan ℓ :=
  not_congr (toSymbolicState_containsLoan_iff_of_isLLBC hΩ hsingle ℓ)

theorem toSymbolicState_containsBorrowShrRes_iff_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    (hsingle : Ω.isSingleFrame) (ℓ : Loan) :
    (toSymbolicState Ω).containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
  simp only [State.containsBorrowShrRes, LeanDev.LLBC.State.containsBorrowShrRes, toSymbolicState_abs,
    List.not_mem_nil, false_and, exists_false, or_false, toSymbolicState_apply, Option.map_eq_some_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨id, _, ⟨v₀, hv₀, rfl⟩, hbor⟩
    exact ⟨ofSymbolicIdent id, v₀, hv₀, by rwa [toSymbolicVal_containsBorrowShrRes_of_isLLBC (hΩ _ _ hv₀)] at hbor⟩
  · rintro ⟨id, v₀, hv₀, hbor⟩
    have heq := ofSymbolicIdent_toSymbolicIdent_of_isSingleFrame hsingle hv₀
    refine ⟨toSymbolicIdent id, _, ⟨v₀, ?_, rfl⟩, by rwa [toSymbolicVal_containsBorrowShrRes_of_isLLBC (hΩ _ _ hv₀)]⟩
    rw [heq, hv₀]

/-! ### Lookup and Update Coincidence on Holes -/

theorem toSymbolicState_lookup_ofSymbolicHole {Ω : LeanDev.LLBC.State} {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    (toSymbolicState Ω).lookup h = (Ω.lookup (ofSymbolicHole h)).map toSymbolicVal := by
  induction h with
  | id i => simp [State.lookup, LeanDev.LLBC.State.lookup, ofSymbolicHole]
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup, LeanDev.LLBC.State.lookup, ofSymbolicHole, ofSymbolicValStep, ih hnotAbs] <;>
      cases Ω.lookup (ofSymbolicHole h) <;> try rfl
    all_goals rename_i v; cases v <;> rfl

theorem set_isLLBC_aux {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC) (id : LeanDev.LLBC.Ident)
    {w : LeanDev.LLBC.Val} (hw : w.isLLBC = Bool.true) :
    (Ω.set id w).isLLBC := by
  intro id' v h
  simp only [LeanDev.LLBC.State.set_apply] at h
  split at h
  · cases h; exact hw
  · exact hΩ id' v h

theorem erase_isLLBC_aux {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC) (id : LeanDev.LLBC.Ident) :
    (Ω.erase id).isLLBC := by
  intro id' v h
  simp only [LeanDev.LLBC.State.erase_apply] at h
  split at h
  · contradiction
  · exact hΩ id' v h

theorem lookup_isLLBC_aux {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {h : LeanDev.LLBC.Hole} {v : LeanDev.LLBC.Val}
    (hlook : Ω.lookup h = some v) : v.isLLBC = Bool.true := by
  induction h generalizing v with
  | id i => exact hΩ i v hlook
  | step h δ ih =>
    cases δ <;> simp only [LeanDev.LLBC.State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      (cases hlook; have := ih ‹_›; simp_all [LeanDev.LLBC.Val.isLLBC])

theorem toSymbolicState_update_ofSymbolicHole {Ω : LeanDev.LLBC.State} {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) (w : LeanDev.LLBC.Val) :
    (toSymbolicState Ω).update h (toSymbolicVal w) =
      (Ω.update (ofSymbolicHole h) w).map toSymbolicState := by
  induction h generalizing w with
  | id i =>
    cases i with
    | var x => exact congrArg some (toSymbolicState_set_var Ω x w).symm
    | unnamed u => exact congrArg some (toSymbolicState_set_unnamed Ω u w).symm
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.update, LeanDev.LLBC.State.update, ofSymbolicHole, ofSymbolicValStep,
      toSymbolicState_lookup_ofSymbolicHole hnotAbs] <;>
      cases Ω.lookup (ofSymbolicHole h) <;> try rfl
    all_goals rename_i v; cases v <;> try rfl
    · exact ih hnotAbs (.pair w _)
    · exact ih hnotAbs (.pair _ w)
    · exact ih hnotAbs (.left w _)
    · exact ih hnotAbs (.right w _)
    · exact ih hnotAbs (.borrowMut _ w)
    · exact ih hnotAbs (.loanShr _ w)

/-! ## 3. Semantic Coincidence Theorems Between `LeanDev.LLBC` and `LeanDev.LLBCSharp` -/

/-- Helper: updating a hole in a pure `LLBC` state with a pure `LLBC` value yields a pure `LLBC` state. -/
theorem update_isLLBC_aux {Ω Ω' : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {h : LeanDev.LLBC.Hole} {w : LeanDev.LLBC.Val}
    (hw : w.isLLBC = Bool.true) (hupd : Ω.update h w = some Ω') : Ω'.isLLBC := by
  induction h generalizing w Ω' with
  | id i =>
    simp [LeanDev.LLBC.State.update] at hupd; subst hupd
    exact set_isLLBC_aux hΩ i hw
  | step h δ ih =>
    cases δ <;> simp only [LeanDev.LLBC.State.update] at hupd <;>
      (split at hupd <;> try contradiction) <;>
      (have := lookup_isLLBC_aux hΩ ‹_›; first | exact ih (by simp_all [LeanDev.LLBC.Val.isLLBC]) hupd | simp [LeanDev.LLBC.Val.isLLBC] at this)

theorem ofSymbolicHole_update_scoped_ne_zero {Ω Ω' : LeanDev.LLBC.State} {h : Hole}
    (hnotAbs : h.insideAbs = Bool.false) {w : LeanDev.LLBC.Val}
    (hupd : Ω.update (ofSymbolicHole h) w = some Ω')
    {f : Int} (hf : f ≠ 0) (x : Var) :
    Ω' (.scoped ⟨f, x⟩) = Ω (.scoped ⟨f, x⟩) := by
  induction h generalizing w Ω Ω' with
  | id i =>
    cases i with
    | var y =>
      simp only [ofSymbolicHole, ofSymbolicIdent, LeanDev.LLBC.State.update, Option.some.injEq] at hupd
      subst hupd
      have hne : LeanDev.LLBC.Ident.scoped ⟨f, x⟩ ≠ LeanDev.LLBC.Ident.var y := by
        intro heq; injection heq with heq'; injection heq' with hf_eq; exact hf hf_eq
      simp [LeanDev.LLBC.State.set_apply, hne]
    | unnamed u =>
      simp only [ofSymbolicHole, ofSymbolicIdent, LeanDev.LLBC.State.update, Option.some.injEq] at hupd
      subst hupd
      have hne : LeanDev.LLBC.Ident.scoped ⟨f, x⟩ ≠ LeanDev.LLBC.Ident.unnamed u := by
        intro heq; cases heq
      simp [LeanDev.LLBC.State.set_apply, hne]
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [ofSymbolicHole, ofSymbolicValStep, LeanDev.LLBC.State.update] at hupd <;>
      split at hupd <;> try contradiction
    all_goals exact ih hnotAbs hupd

theorem ofSymbolicHole_update_isSingleFrame {Ω Ω' : LeanDev.LLBC.State} {h : Hole}
    (hnotAbs : h.insideAbs = Bool.false) {w : LeanDev.LLBC.Val}
    (hsingle : Ω.isSingleFrame) (hupd : Ω.update (ofSymbolicHole h) w = some Ω') :
    Ω'.isSingleFrame := by
  intro f x hf
  rw [ofSymbolicHole_update_scoped_ne_zero hnotAbs hupd hf x]
  exact hsingle f x hf

theorem isSingleFrame.set_unnamed {Ω : LeanDev.LLBC.State} (hsingle : Ω.isSingleFrame) (u : Nat) (v : LeanDev.LLBC.Val) :
    (Ω.set (.unnamed u) v).isSingleFrame := by
  intro f x hf
  have hne : LeanDev.LLBC.Ident.scoped ⟨f, x⟩ ≠ LeanDev.LLBC.Ident.unnamed u := by
    intro heq; cases heq
  simp [LeanDev.LLBC.State.set_apply, hne, hsingle f x hf]

theorem isSingleFrame.set_var {Ω : LeanDev.LLBC.State} (hsingle : Ω.isSingleFrame) (x : Var) (v : LeanDev.LLBC.Val) :
    (Ω.set (.var x) v).isSingleFrame := by
  intro f y hf
  have hne : LeanDev.LLBC.Ident.scoped ⟨f, y⟩ ≠ LeanDev.LLBC.Ident.var x := by
    intro heq; injection heq with heq'; injection heq' with hf_eq; exact hf hf_eq
  simp [LeanDev.LLBC.State.set_apply, hne, hsingle f y hf]

theorem isSingleFrame.erase_var {Ω : LeanDev.LLBC.State} (hsingle : Ω.isSingleFrame) (x : Var) :
    (Ω.erase (.var x)).isSingleFrame := by
  intro f y hf
  have hne : LeanDev.LLBC.Ident.scoped ⟨f, y⟩ ≠ LeanDev.LLBC.Ident.var x := by
    intro heq; injection heq with heq'; injection heq' with hf_eq; exact hf hf_eq
  simp [LeanDev.LLBC.State.erase_apply, hne, hsingle f y hf]

/-- Convert a `LeanDev.LLBC.State` to a bundled `LeanDev.LLBCSharp.EnvState`. -/
def toSymbolicEnvState (Ω : LeanDev.LLBC.State) (ρ : HLLCEnv := []) : LeanDev.LLBCSharp.EnvState :=
  EnvState.ofState (toSymbolicState Ω) ρ

/-- Project the underlying `State` of a bundled `LeanDev.LLBCSharp.EnvState` to `LeanDev.LLBC.State`. -/
def ofSymbolicEnvState (S : LeanDev.LLBCSharp.EnvState) : LeanDev.LLBC.State :=
  ofSymbolicState S.Ω

@[simp] theorem toSymbolicEnvState_Ω (Ω : LeanDev.LLBC.State) (ρ : HLLCEnv) :
    (toSymbolicEnvState Ω ρ).Ω = toSymbolicState Ω := rfl

@[simp] theorem toSymbolicEnvState_ρ (Ω : LeanDev.LLBC.State) (ρ : HLLCEnv) :
    (toSymbolicEnvState Ω ρ).ρ = ρ := rfl

@[simp] theorem ofSymbolicEnvState_mk (Ω : State) (ρ : HLLCEnv) :
    ofSymbolicEnvState { Ω := Ω, ρ := ρ } = ofSymbolicState Ω := rfl

/-- Convert a `StepResult` from `LeanDev.LLBC` to `LeanDev.LLBCSharp.StepResultEnv`. -/
def toSymbolicStepResult : LeanDev.LLBC.StepResult → LeanDev.LLBCSharp.StepResultEnv
  | .done r Ω => .done (toSymbolicOutcome r) (toSymbolicEnvState Ω)
  | .div => .div

/-- Convert a `StepResultEnv` from `LeanDev.LLBCSharp` to `LeanDev.LLBC.StepResult`. -/
def ofSymbolicStepResult : LeanDev.LLBCSharp.StepResultEnv → LeanDev.LLBC.StepResult
  | .done r S => .done (ofSymbolicOutcome r) (ofSymbolicEnvState S)
  | .div => .div

abbrev toSymbolicStepResultEnv := toSymbolicStepResult
abbrev ofSymbolicStepResultEnv := ofSymbolicStepResult

/-- Every symbolic `LeanDev.LLBC` bundled state refines itself in `LLBC+` via `StateRelEnv.refl`. -/
theorem toSymbolicEnvState_stateRelEnv_refl (Ω : LeanDev.LLBC.State) (ρ : HLLCEnv := []) :
    StateRelEnv (toSymbolicEnvState Ω ρ) (toSymbolicEnvState Ω ρ) :=
  StateRelEnv.refl (toSymbolicEnvState Ω ρ)

/-- Every symbolic `LeanDev.LLBC` state refines itself in `LLBC+` via `StateRelHLLC.refl`. -/
theorem toSymbolicState_stateRel_refl (Ω : LeanDev.LLBC.State) (k : HLLC.Expr := .val (.lit .unit)) :
    StateRelHLLC (toSymbolicState Ω) (toSymbolicState Ω) k k :=
  StateRelHLLC.refl (toSymbolicState Ω) k

/-! ## Typeclasses for Overloaded `toSymbolic` and `ofSymbolic` Conversions -/

/-- Typeclass for converting `LeanDev.LLBC` entities to their symbolic `LeanDev.LLBCSharp` counterpart.
    `toSymbolic` provides an ergonomic overloaded alias across all syntax and state types, specializing
    to `toSymbolicProg` for `LLBC.Prog`, `toSymbolicFunDecl` for `LLBC.FunDecl`, `toSymbolicStmt` for
    `LLBC.Stmt`, and `toSymbolicState` for `LLBC.State`. -/
class ToSymbolic (α : Type) (β : outParam Type) where
  toSymbolic : α → β

/-- Typeclass for converting concrete `LeanDev.LLBCSharp` entities back to `LeanDev.LLBC`. -/
class OfSymbolic (α : Type) (β : outParam Type) where
  ofSymbolic : α → β

export ToSymbolic (toSymbolic)
export OfSymbolic (ofSymbolic)

@[reducible] instance : ToSymbolic LeanDev.LLBC.Ident LeanDev.LLBCSharp.Ident := ⟨toSymbolicIdent⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Ident LeanDev.LLBC.Ident := ⟨ofSymbolicIdent⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Field LeanDev.LLBCSharp.Field := ⟨toSymbolicField⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Field LeanDev.LLBC.Field := ⟨ofSymbolicField⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Ty LeanDev.LLBCSharp.Ty := ⟨toSymbolicTy⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Ty LeanDev.LLBC.Ty := ⟨ofSymbolicTy⟩

@[reducible] instance : ToSymbolic (Var × LeanDev.LLBC.Ty) (Var × LeanDev.LLBCSharp.Ty) := ⟨toSymbolicVarTy⟩
@[reducible] instance : OfSymbolic (Var × LeanDev.LLBCSharp.Ty) (Var × LeanDev.LLBC.Ty) := ⟨ofSymbolicVarTy⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Place LeanDev.LLBCSharp.Place := ⟨toSymbolicPlace⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Place LeanDev.LLBC.Place := ⟨ofSymbolicPlace⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Lit LeanDev.LLBCSharp.Lit := ⟨toSymbolicLit⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Lit LeanDev.LLBC.Lit := ⟨ofSymbolicLit⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Operand LeanDev.LLBCSharp.Operand := ⟨toSymbolicOperand⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Operand LeanDev.LLBC.Operand := ⟨ofSymbolicOperand⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.UnOp LeanDev.LLBCSharp.UnOp := ⟨toSymbolicUnOp⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.UnOp LeanDev.LLBC.UnOp := ⟨ofSymbolicUnOp⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.BinOp LeanDev.LLBCSharp.BinOp := ⟨toSymbolicBinOp⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.BinOp LeanDev.LLBC.BinOp := ⟨ofSymbolicBinOp⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Rval LeanDev.LLBCSharp.Rval := ⟨toSymbolicRval⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Rval LeanDev.LLBC.Rval := ⟨ofSymbolicRval⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Stmt LeanDev.LLBCSharp.Stmt := ⟨toSymbolicStmt⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Stmt LeanDev.LLBC.Stmt := ⟨ofSymbolicStmt⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.FunDecl LeanDev.LLBCSharp.FunDecl := ⟨toSymbolicFunDecl⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.FunDecl LeanDev.LLBC.FunDecl := ⟨ofSymbolicFunDecl⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Prog LeanDev.LLBCSharp.Prog := ⟨toSymbolicProg⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Prog LeanDev.LLBC.Prog := ⟨ofSymbolicProg⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Outcome LeanDev.LLBCSharp.Outcome := ⟨toSymbolicOutcome⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Outcome LeanDev.LLBC.Outcome := ⟨ofSymbolicOutcome⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Cap LeanDev.LLBCSharp.Cap := ⟨toSymbolicCap⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Cap LeanDev.LLBC.Cap := ⟨ofSymbolicCap⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Val LeanDev.LLBCSharp.Val := ⟨toSymbolicVal⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Val LeanDev.LLBC.Val := ⟨ofSymbolicVal⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.State LeanDev.LLBCSharp.State := ⟨toSymbolicState⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.State LeanDev.LLBC.State := ⟨ofSymbolicState⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.EnvState LeanDev.LLBC.State := ⟨ofSymbolicEnvState⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.StepResult LeanDev.LLBCSharp.StepResultEnv := ⟨toSymbolicStepResult⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.StepResultEnv LeanDev.LLBC.StepResult := ⟨ofSymbolicStepResult⟩

@[simp] theorem toSymbolic_prog_eq (prog : LeanDev.LLBC.Prog) : toSymbolic prog = toSymbolicProg prog := rfl
@[simp] theorem ofSymbolic_prog_eq (prog : LeanDev.LLBCSharp.Prog) : ofSymbolic prog = ofSymbolicProg prog := rfl
@[simp] theorem toSymbolic_funDecl_eq (fd : LeanDev.LLBC.FunDecl) : toSymbolic fd = toSymbolicFunDecl fd := rfl
@[simp] theorem ofSymbolic_funDecl_eq (fd : LeanDev.LLBCSharp.FunDecl) : ofSymbolic fd = ofSymbolicFunDecl fd := rfl
@[simp] theorem toSymbolic_stmt_eq (s : LeanDev.LLBC.Stmt) : toSymbolic s = toSymbolicStmt s := rfl
@[simp] theorem ofSymbolic_stmt_eq (s : LeanDev.LLBCSharp.Stmt) : ofSymbolic s = ofSymbolicStmt s := rfl
@[simp] theorem toSymbolic_state_eq (Ω : LeanDev.LLBC.State) : toSymbolic Ω = toSymbolicState Ω := rfl
@[simp] theorem ofSymbolic_state_eq (Ω : LeanDev.LLBCSharp.State) : ofSymbolic Ω = ofSymbolicState Ω := rfl
@[simp] theorem ofSymbolic_envState_eq (S : LeanDev.LLBCSharp.EnvState) : ofSymbolic S = ofSymbolicEnvState S := rfl

/-! ## Dot-Notation Aliases on Concrete Types -/

abbrev _root_.LeanDev.LLBC.Ident.toSymbolic := toSymbolicIdent
abbrev _root_.LeanDev.LLBCSharp.Ident.ofSymbolic := ofSymbolicIdent
abbrev _root_.LeanDev.LLBC.Field.toSymbolic := toSymbolicField
abbrev _root_.LeanDev.LLBCSharp.Field.ofSymbolic := ofSymbolicField
abbrev _root_.LeanDev.LLBC.Ty.toSymbolic := toSymbolicTy
abbrev _root_.LeanDev.LLBCSharp.Ty.ofSymbolic := ofSymbolicTy
abbrev _root_.LeanDev.LLBC.Place.toSymbolic := toSymbolicPlace
abbrev _root_.LeanDev.LLBCSharp.Place.ofSymbolic := ofSymbolicPlace
abbrev _root_.LeanDev.LLBC.Lit.toSymbolic := toSymbolicLit
abbrev _root_.LeanDev.LLBCSharp.Lit.ofSymbolic := ofSymbolicLit
abbrev _root_.LeanDev.LLBC.Operand.toSymbolic := toSymbolicOperand
abbrev _root_.LeanDev.LLBCSharp.Operand.ofSymbolic := ofSymbolicOperand
abbrev _root_.LeanDev.LLBC.UnOp.toSymbolic := toSymbolicUnOp
abbrev _root_.LeanDev.LLBCSharp.UnOp.ofSymbolic := ofSymbolicUnOp
abbrev _root_.LeanDev.LLBC.BinOp.toSymbolic := toSymbolicBinOp
abbrev _root_.LeanDev.LLBCSharp.BinOp.ofSymbolic := ofSymbolicBinOp
abbrev _root_.LeanDev.LLBC.Rval.toSymbolic := toSymbolicRval
abbrev _root_.LeanDev.LLBCSharp.Rval.ofSymbolic := ofSymbolicRval
abbrev _root_.LeanDev.LLBC.Stmt.toSymbolic := toSymbolicStmt
abbrev _root_.LeanDev.LLBCSharp.Stmt.ofSymbolic := ofSymbolicStmt
abbrev _root_.LeanDev.LLBC.FunDecl.toSymbolic := toSymbolicFunDecl
abbrev _root_.LeanDev.LLBCSharp.FunDecl.ofSymbolic := ofSymbolicFunDecl
abbrev _root_.LeanDev.LLBC.Prog.toSymbolic := toSymbolicProg
abbrev _root_.LeanDev.LLBCSharp.Prog.ofSymbolic := ofSymbolicProg
abbrev _root_.LeanDev.LLBC.Outcome.toSymbolic := toSymbolicOutcome
abbrev _root_.LeanDev.LLBCSharp.Outcome.ofSymbolic := ofSymbolicOutcome
abbrev _root_.LeanDev.LLBC.Cap.toSymbolic := toSymbolicCap
abbrev _root_.LeanDev.LLBCSharp.Cap.ofSymbolic := ofSymbolicCap
abbrev _root_.LeanDev.LLBC.Val.toSymbolic := toSymbolicVal
abbrev _root_.LeanDev.LLBCSharp.Val.ofSymbolic := ofSymbolicVal
abbrev _root_.LeanDev.LLBC.State.toSymbolic := toSymbolicState
abbrev _root_.LeanDev.LLBC.State.toSymbolicEnv := toSymbolicEnvState
abbrev _root_.LeanDev.LLBCSharp.State.ofSymbolic := ofSymbolicState
abbrev _root_.LeanDev.LLBCSharp.EnvState.ofSymbolic := ofSymbolicEnvState
abbrev _root_.LeanDev.LLBC.StepResult.toSymbolic := toSymbolicStepResult
abbrev _root_.LeanDev.LLBCSharp.StepResultEnv.ofSymbolic := ofSymbolicStepResult

end LeanDev.LLBCSharp
