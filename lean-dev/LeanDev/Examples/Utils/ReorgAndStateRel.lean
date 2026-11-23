import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.LLBCSharp.Join.MarkedState

namespace LeanDev.LLBCSharp


/-! ## Computable Symbolic Execution, Reorganization, and `BorrowChecks` Verification Helpers -/

/-- Force evaluation of `n : Nat` to a kernel literal before passing it to `k` during `whnf`
    reduction, preventing large `State` terms inside `State.nextLoan`, `State.nextSym`,
    `State.nextUnnamed`, or `State.nextAbsId` from being captured as unevaluated thunks inside
    constructor arguments. -/
def withNatAux {α : Type} : Nat → Nat → (Nat → α) → α
  | 0, acc, k => k acc
  | m + 1, acc, k => withNatAux m (Nat.succ acc) k

def withNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  withNatAux n 0 k

private theorem withNatAux_eq {α : Type} (n acc : Nat) (k : Nat → α) :
    withNatAux n acc k = k (n + acc) := by
  induction n generalizing acc with
  | zero => simp [withNatAux]
  | succ m ih =>
    rw [withNatAux, ih]
    exact congrArg k (by omega)

@[simp] theorem withNat_eq {α : Type} (n : Nat) (k : Nat → α) :
    withNat n k = k n := by
  rw [withNat, withNatAux_eq, Nat.add_zero]

/-- Auxiliary helper for `copyVal?` threading a monotonically increasing fresh `SymId` counter. -/
def copyValAux? (Ω : State) (σ' : SymId) : Val → Option (Val × SymId)
  | .lit l => some (.lit l, σ')
  | .rawPtr bi off τ => some (.rawPtr bi off τ, σ')
  | .borrowShr ℓ τ => some (.borrowShr ℓ τ, σ')
  | .loanShr _ v => copyValAux? Ω σ' v
  | .left v τ₁ => (copyValAux? Ω σ' v).map (fun p => (.left p.1 τ₁, p.2))
  | .right v τ₀ => (copyValAux? Ω σ' v).map (fun p => (.right p.1 τ₀, p.2))
  | .pair v₀ v₁ =>
    match copyValAux? Ω σ' v₀ with
    | some (v'₀, σ₁) =>
      match copyValAux? Ω σ₁ v₁ with
      | some (v'₁, σ₂) => some (.pair v'₀ v'₁, σ₂)
      | none => none
    | none => none
  | .sym _ τ =>
    if τ.isCopy && !Ω.hasSym σ' then some (.sym σ' τ, σ' + 1) else none
  | .bot _ | .loanMut _ _ | .borrowMut _ _ | .borrowRes _ _ | .ignored _ => none

/-- Computable `CopyVal .llbcSharp Ω v v'` starting at `σ'` for symbolic values. -/
def copyVal? (Ω : State) (σ' : SymId := 100) (v : Val) : Option Val :=
  (copyValAux? Ω σ' v).map Prod.fst

private theorem copyValAux?_spec {Ω : State} {σ₀ σ₁ : SymId} {v v' : Val} :
    copyValAux? Ω σ₀ v = some (v', σ₁) →
      CopyVal .llbcSharp Ω v v' ∧ σ₀ ≤ σ₁ ∧
      (∀ σ : SymId, v'.containsSym σ = Bool.true → σ₀ ≤ σ ∧ σ < σ₁) := by
  induction v generalizing σ₀ σ₁ v' with
  | lit l =>
    intro h
    simp only [copyValAux?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨.scalar l, Nat.le_refl _, fun σ hcon => by simp [Val.containsSym] at hcon⟩
  | rawPtr bi off τ =>
    intro h
    simp only [copyValAux?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨.rawPtr bi off τ, Nat.le_refl _, fun σ hcon => by simp [Val.containsSym] at hcon⟩
  | borrowShr ℓ τ =>
    intro h
    simp only [copyValAux?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨.sharedBorrow ℓ τ, Nat.le_refl _, fun σ hcon => by simp [Val.containsSym] at hcon⟩
  | loanShr ℓ v ih =>
    intro h
    simp only [copyValAux?] at h
    obtain ⟨hc, hle, hcon⟩ := ih h
    exact ⟨.sharedLoan hc, hle, hcon⟩
  | left v τ₁ ih =>
    intro h
    simp only [copyValAux?, Option.map_eq_some_iff] at h
    obtain ⟨⟨w, σ_mid⟩, hw, heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    obtain ⟨hc, hle, hcon⟩ := ih hw
    exact ⟨.sumLeft hc, hle, fun σ hs => hcon σ (by simpa [Val.containsSym] using hs)⟩
  | right v τ₀ ih =>
    intro h
    simp only [copyValAux?, Option.map_eq_some_iff] at h
    obtain ⟨⟨w, σ_mid⟩, hw, heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    obtain ⟨hc, hle, hcon⟩ := ih hw
    exact ⟨.sumRight hc, hle, fun σ hs => hcon σ (by simpa [Val.containsSym] using hs)⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h
    simp only [copyValAux?] at h
    split at h <;> try contradiction
    rename_i w₀ σ_mid hw₀
    split at h <;> try contradiction
    rename_i w₁ σ₂ hw₁
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨hc₀, hle₀, hcon₀⟩ := ih₀ hw₀
    obtain ⟨hc₁, hle₁, hcon₁⟩ := ih₁ hw₁
    have hdisj : ∀ σ : SymId, w₀.containsSym σ = Bool.true → w₁.containsSym σ = Bool.false := by
      intro σ hs₀
      cases hs₁ : w₁.containsSym σ with
      | false => rfl
      | true =>
        have h₀ := hcon₀ σ hs₀
        have h₁ := hcon₁ σ hs₁
        exact False.elim (Nat.lt_irrefl σ (Nat.lt_of_lt_of_le h₀.2 h₁.1))
    refine ⟨.pair hc₀ hc₁ hdisj, Nat.le_trans hle₀ hle₁, ?_⟩
    intro σ hs
    simp only [Val.containsSym, Bool.or_eq_true] at hs
    rcases hs with hs₀ | hs₁
    · have h₀ := hcon₀ σ hs₀; exact ⟨h₀.1, Nat.lt_of_lt_of_le h₀.2 hle₁⟩
    · have h₁ := hcon₁ σ hs₁; exact ⟨Nat.le_trans hle₀ h₁.1, h₁.2⟩
  | sym σ τ =>
    intro h
    simp only [copyValAux?] at h
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨.sym (Or.inr rfl) (State.freshSym_of_hasSym_false (by simpa using hcond.2)) hcond.1,
      Nat.le_succ _, ?_⟩
    intro σ' hs
    simp only [Val.containsSym, beq_iff_eq] at hs
    subst hs
    exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowRes _ _ | ignored _ =>
    intro h; simp [copyValAux?] at h

theorem copyVal_of_copyVal? {Ω : State} {σ' : SymId} {v v' : Val}
    (h : copyVal? Ω σ' v = some v' := by decide) : CopyVal .llbcSharp Ω v v' := by
  simp only [copyVal?, Option.map_eq_some_iff] at h
  obtain ⟨⟨w, σ₁⟩, hw, rfl⟩ := h
  exact (copyValAux?_spec hw).1

/-- Next fresh-candidate anonymous variable index `u` in `Ω`. -/
def State.nextUnnamed (Ω : State) : Unnamed :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).foldr (fun (id, _) acc =>
    match id with
    | .unnamed u => max (u + 1) acc
    | .var _ => acc) 0

/-- Maximum loan ID + 1 in a value `v`. -/
def Val.nextLoanBound : Val → Nat
  | .loanMut ℓ _ | .borrowShr ℓ _ | .borrowRes ℓ _ => ℓ + 1
  | .borrowMut ℓ v | .loanShr ℓ v => max (ℓ + 1) v.nextLoanBound
  | .left v _ | .right v _ => v.nextLoanBound
  | .pair v₀ v₁ => max v₀.nextLoanBound v₁.nextLoanBound
  | .lit _ | .rawPtr _ _ _ | .bot _ | .sym _ _ | .ignored _ => 0

/-- Next fresh-candidate loan ID `ℓ` in `Ω`. -/
def State.nextLoan (Ω : State) : Loan :=
  let b₁ := (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).foldr (fun (_, v) acc => max v.nextLoanBound acc) 0
  let b₂ := Ω.abs.foldr (fun A acc => max (A.vals.foldr (fun v a => max v.nextLoanBound a) 0) acc) 0
  max b₁ b₂

/-- Maximum symbolic ID + 1 in a value `v`. -/
def Val.nextSymBound : Val → Nat
  | .sym σ _ => σ + 1
  | .borrowMut _ v | .loanShr _ v | .left v _ | .right v _ => v.nextSymBound
  | .pair v₀ v₁ => max v₀.nextSymBound v₁.nextSymBound
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => 0

/-- Next fresh-candidate symbolic value ID `σ` in `Ω`. -/
def State.nextSym (Ω : State) : SymId :=
  let b₁ := (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).foldr (fun (_, v) acc => max v.nextSymBound acc) 0
  let b₂ := Ω.abs.foldr (fun A acc => max (A.vals.foldr (fun v a => max v.nextSymBound a) 0) acc) 0
  max b₁ b₂

/-- Next fresh-candidate region abstraction ID `absId` in `Ω`. -/
def State.nextAbsId (Ω : State) : AbsId :=
  Ω.abs.foldr (fun A acc => max (A.absId + 1) acc) 0

/-- Computable operand evaluation `Ω ⊢_{llbc#} op ⇓ (v, Ω')`. -/
def evalOp? (Ω : State) (σ' : SymId := 100) : Operand → Option (Val × State)
  | .move p =>
    match resolvePlace? Ω .mov p with
    | some h =>
      match Ω.lookup h, Ω.update h (.bot p.ty) with
      | some v, some Ω' =>
        if v.canMove && decide (v.sizeof = p.ty.sizeof) then some (v, Ω') else none
      | _, _ => none
    | none => none
  | .copy p =>
    match readPlace? Ω .imm p with
    | some v => (copyVal? Ω σ' v).map (fun v' => (v', Ω))
    | none => none
  | .lit l => some (.lit l, Ω)
  | .left op τ₁ =>
    (evalOp? Ω σ' op).map (fun (v, Ω') => (.left v τ₁, Ω'))
  | .right op τ₀ =>
    (evalOp? Ω σ' op).map (fun (v, Ω') => (.right v τ₀, Ω'))
  | .pair op₀ op₁ =>
    match evalOp? Ω σ' op₀ with
    | some (v₀, Ω₁) =>
      withNat (max (σ' + 1) Ω₁.nextSym) fun σ₁ =>
      match evalOp? Ω₁ σ₁ op₁ with
      | some (v₁, Ω₂) =>
        if v₀.disjointSym v₁ then some (.pair v₀ v₁, Ω₂) else none
      | none => none
    | none => none

theorem evalOp_of_evalOp? {Ω Ω' : State} {σ' : SymId} {op : Operand} {v : Val}
    (h : evalOp? Ω σ' op = some (v, Ω') := by decide) : EvalOp .llbcSharp Ω op v Ω' := by
  induction op generalizing Ω v Ω' σ' with
  | move p =>
    simp only [evalOp?] at h
    split at h <;> try contradiction
    rename_i h_hole hres
    split at h <;> try contradiction
    rename_i w Ω₁ hlook hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
    exact .move (resolvePlace_of_resolvePlace? hres) hlook hcond.1 hupd hcond.2
  | copy p =>
    simp only [evalOp?] at h
    split at h <;> try contradiction
    rename_i w hrd
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨v', hcopy, rfl, rfl⟩ := h
    exact .copy (readPlace_of_readPlace? hrd) (copyVal_of_copyVal? hcopy)
  | lit l =>
    simp only [evalOp?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact .const l
  | left op τ₁ ih =>
    simp only [evalOp?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨w, Ω₁⟩, heval, rfl, rfl⟩ := h
    exact .sumLeft (ih heval)
  | right op τ₀ ih =>
    simp only [evalOp?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨w, Ω₁⟩, heval, rfl, rfl⟩ := h
    exact .sumRight (ih heval)
  | pair op₀ op₁ ih₀ ih₁ =>
    simp only [evalOp?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i v₀ Ω₁ heval₀
    split at h <;> try contradiction
    rename_i v₁ Ω₂ heval₁
    split at h <;> try contradiction
    rename_i hdisj
    injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
    exact .pair (ih₀ heval₀) (ih₁ heval₁)
      (fun σ hv₀ _ => Val.containsSym_false_of_disjointSym hdisj hv₀)

/-- Computable rvalue evaluation `Ω ⊢_{llbc#} rv ⇓ (v, Ω')`. -/
def evalRval? (Ω : State) (ℓ : Loan := 0) (σ' : SymId := 100) : Rval → Option (Val × State)
  | .op o => evalOp? Ω σ' o
  | .mutBorrow p =>
    match resolvePlace? Ω .mut p with
    | some h =>
      match Ω.lookup h with
      | some v =>
        if v.canTakeMutBor && !Ω.hasLoan ℓ then
          match Ω.update h (.loanMut ℓ v.ty) with
          | some Ω' => some (.borrowMut ℓ v, Ω')
          | none => none
        else none
      | none => none
    | none => none
  | .sharedBorrow p =>
    match resolvePlace? Ω .imm p with
    | some h =>
      match Ω.lookup h with
      | some v =>
        if v.canTakeImmBor && decide (h.UniqueAbsIn Ω) then
          match v with
          | .loanShr ℓ₀ _ =>
            (Ω.update h v).map (fun Ω' => (.borrowShr ℓ₀ v.ty, Ω'))
          | _ =>
            if !Ω.hasLoan ℓ then
              (Ω.update h (.loanShr ℓ v)).map (fun Ω' => (.borrowShr ℓ v.ty, Ω'))
            else none
        else none
      | none => none
    | none => none
  | .reservedBorrow p =>
    match resolvePlace? Ω .mut p with
    | some h =>
      match Ω.lookup h with
      | some v =>
        if v.canTakeImmBor then
          match v with
          | .loanShr ℓ₀ _ =>
            (Ω.update h v).map (fun Ω' => (.borrowRes ℓ₀ v.ty, Ω'))
          | _ =>
            if !Ω.hasLoan ℓ then
              (Ω.update h (.loanShr ℓ v)).map (fun Ω' => (.borrowRes ℓ v.ty, Ω'))
            else none
        else none
      | none => none
    | none => none
  | .unop uop o =>
    match evalOp? Ω σ' o with
    | some (v₀, Ω₁) =>
      withNat (max (σ' + 1) Ω₁.nextSym) fun σ_res =>
      match uop, v₀ with
      | .neg, .lit (.int n) => some (.int (-n), Ω₁)
      | .not, .lit (.bool b) => some (.lit (.bool (!b)), Ω₁)
      | .neg, .sym _ .int =>
        if !Ω₁.hasSym σ_res then some (.sym σ_res .int, Ω₁) else none
      | .not, .sym _ .bool =>
        if !Ω₁.hasSym σ_res then some (.sym σ_res .bool, Ω₁) else none
      | _, _ => none
    | none => none
  | .binop bop o₀ o₁ =>
    match evalOp? Ω σ' o₀ with
    | some (v₀, Ω₁) =>
      withNat (max (σ' + 1) Ω₁.nextSym) fun σ₁ =>
      match evalOp? Ω₁ σ₁ o₁ with
      | some (v₁, Ω₂) =>
        withNat (max (σ₁ + 1) Ω₂.nextSym) fun σ₂ =>
        match bop, v₀, v₁ with
        | .add, .lit (.int n₀), .lit (.int n₁) => some (.int (n₀ + n₁), Ω₂)
        | .sub, .lit (.int n₀), .lit (.int n₁) => some (.int (n₀ - n₁), Ω₂)
        | .mul, .lit (.int n₀), .lit (.int n₁) => some (.int (n₀ * n₁), Ω₂)
        | .le, .lit (.int n₀), .lit (.int n₁) => some (.lit (.bool (decide (n₀ ≤ n₁))), Ω₂)
        | .eq, .lit (.int n₀), .lit (.int n₁) => some (.lit (.bool (decide (n₀ = n₁))), Ω₂)
        | .add, _, _ =>
          if v₀.isIntOrSymInt && v₁.isIntOrSymInt && (!v₀.isConcrete || !v₁.isConcrete) && !Ω₂.hasSym σ₂ then
            some (.sym σ₂ .int, Ω₂)
          else none
        | .sub, _, _ =>
          if v₀.isIntOrSymInt && v₁.isIntOrSymInt && (!v₀.isConcrete || !v₁.isConcrete) && !Ω₂.hasSym σ₂ then
            some (.sym σ₂ .int, Ω₂)
          else none
        | .mul, _, _ =>
          if v₀.isIntOrSymInt && v₁.isIntOrSymInt && (!v₀.isConcrete || !v₁.isConcrete) && !Ω₂.hasSym σ₂ then
            some (.sym σ₂ .int, Ω₂)
          else none
        | .eq, _, _ =>
          if v₀.isIntOrSymInt && v₁.isIntOrSymInt && (!v₀.isConcrete || !v₁.isConcrete) && !Ω₂.hasSym σ₂ then
            some (.sym σ₂ .bool, Ω₂)
          else none
        | .le, _, _ =>
          if v₀.isIntOrSymInt && v₁.isIntOrSymInt && (!v₀.isConcrete || !v₁.isConcrete) && !Ω₂.hasSym σ₂ then
            some (.sym σ₂ .bool, Ω₂)
          else none
      | none => none
    | none => none
  | .rawPtr _ => none

theorem evalRval_of_evalRval? {Ω Ω' : State} {ℓ : Loan} {σ' : SymId} {rv : Rval} {v : Val}
    (h : evalRval? Ω ℓ σ' rv = some (v, Ω') := by decide) : EvalRval .llbcSharp Ω rv v Ω' := by
  cases rv with
  | op o =>
    exact .op (evalOp_of_evalOp? h)
  | mutBorrow p =>
    simp only [evalRval?] at h
    split at h <;> try contradiction
    rename_i h_hole hres
    split at h <;> try contradiction
    rename_i w hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
    exact .mutBorrow (resolvePlace_of_resolvePlace? hres) hlook hcond.1
      (State.freshLoan_of_hasLoan_false hcond.2) hupd w.sizeof_ty.symm
  | sharedBorrow p =>
    simp only [evalRval?] at h
    split at h <;> try contradiction
    rename_i h_hole hres
    split at h <;> try contradiction
    rename_i w hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨hvalid, huniq⟩
    split at h
    · rename_i ℓ₀ w₀
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨Ω₁, hupd, rfl, rfl⟩ := h
      exact .sharedBorrow (resolvePlace_of_resolvePlace? hres) hlook hvalid
        (Or.inl ⟨w₀, rfl, rfl⟩) hupd huniq
    · rename_i hnotShr
      split at h <;> try contradiction
      rename_i hfresh
      simp only [Bool.not_eq_true'] at hfresh
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨Ω₁, hupd, rfl, rfl⟩ := h
      refine .sharedBorrow (resolvePlace_of_resolvePlace? hres) hlook hvalid
        (Or.inr ⟨?_, State.freshLoan_of_hasLoan_false hfresh, rfl⟩) hupd huniq
      intro ℓ₀ w₀ hEq
      exact hnotShr ℓ₀ w₀ hEq
  | reservedBorrow p =>
    simp only [evalRval?] at h
    split at h <;> try contradiction
    rename_i h_hole hres
    split at h <;> try contradiction
    rename_i w hlook
    split at h <;> try contradiction
    rename_i hvalid
    split at h
    · rename_i ℓ₀ w₀
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨Ω₁, hupd, rfl, rfl⟩ := h
      exact .reservedBorrow (resolvePlace_of_resolvePlace? hres) hlook hvalid
        (Or.inl ⟨w₀, rfl, rfl⟩) hupd
    · rename_i hnotShr
      split at h <;> try contradiction
      rename_i hfresh
      simp only [Bool.not_eq_true'] at hfresh
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨Ω₁, hupd, rfl, rfl⟩ := h
      refine .reservedBorrow (resolvePlace_of_resolvePlace? hres) hlook hvalid
        (Or.inr ⟨?_, State.freshLoan_of_hasLoan_false hfresh, rfl⟩) hupd
      intro ℓ₀ w₀ hEq
      exact hnotShr ℓ₀ w₀ hEq
  | unop uop o =>
    simp only [evalRval?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i v₀ Ω₁ heval₀
    have h₀ := evalOp_of_evalOp? heval₀
    split at h <;> try contradiction
    · injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .unOpNeg h₀
    · injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .unOpNot h₀
    · split at h <;> try contradiction
      rename_i hfresh
      simp only [Bool.not_eq_true'] at hfresh
      injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .unOpNegSym (Or.inr rfl) h₀ (State.freshSym_of_hasSym_false hfresh)
    · split at h <;> try contradiction
      rename_i hfresh
      simp only [Bool.not_eq_true'] at hfresh
      injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .unOpNotSym (Or.inr rfl) h₀ (State.freshSym_of_hasSym_false hfresh)
  | binop bop o₀ o₁ =>
    simp only [evalRval?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i v₀ Ω₁ heval₀
    split at h <;> try contradiction
    rename_i v₁ Ω₂ heval₁
    have h₀ := evalOp_of_evalOp? heval₀
    have h₁ := evalOp_of_evalOp? heval₁
    split at h <;> try contradiction
    · injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpAdd h₀ h₁
    · injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpSub h₀ h₁
    · injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpMul h₀ h₁
    · injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpLe h₀ h₁
    · injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpEq h₀ h₁
    · split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨⟨hv₀, hv₁⟩, hsym⟩, hfresh⟩
      injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpArithSym (Or.inr rfl) (Or.inl rfl) h₀ h₁ hv₀ hv₁ hsym
        (State.freshSym_of_hasSym_false hfresh)
    · split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨⟨hv₀, hv₁⟩, hsym⟩, hfresh⟩
      injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpArithSym (Or.inr rfl) (Or.inr (Or.inl rfl)) h₀ h₁ hv₀ hv₁ hsym
        (State.freshSym_of_hasSym_false hfresh)
    · split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨⟨hv₀, hv₁⟩, hsym⟩, hfresh⟩
      injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpArithSym (Or.inr rfl) (Or.inr (Or.inr rfl)) h₀ h₁ hv₀ hv₁ hsym
        (State.freshSym_of_hasSym_false hfresh)
    · split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨⟨hv₀, hv₁⟩, hsym⟩, hfresh⟩
      injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpCmpSym (Or.inr rfl) (Or.inr rfl) h₀ h₁ hv₀ hv₁ hsym
        (State.freshSym_of_hasSym_false hfresh)
    · split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨⟨hv₀, hv₁⟩, hsym⟩, hfresh⟩
      injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpCmpSym (Or.inr rfl) (Or.inl rfl) h₀ h₁ hv₀ hv₁ hsym
        (State.freshSym_of_hasSym_false hfresh)
  | rawPtr _ =>
    simp [evalRval?] at h

/-! ## Computable State Reorganization Helpers (`ReorgStep`) -/

/-- Find a hole `h` in `v` (starting from `base`) where `v` contains `.borrowRes ℓ`. -/
def Val.findResBorrowHole? (base : Hole) (ℓ : Loan) : Val → Option Hole
  | .borrowRes ℓ' _ => if ℓ' == ℓ then some base else none
  | .borrowMut _ v => v.findResBorrowHole? (.step base .borrowMut) ℓ
  | .loanShr _ v => v.findResBorrowHole? (.step base .loanShr) ℓ
  | .left v _ => v.findResBorrowHole? (.step base .left) ℓ
  | .right v _ => v.findResBorrowHole? (.step base .right) ℓ
  | .pair v₀ v₁ =>
    (v₀.findResBorrowHole? (.step base .fst) ℓ).orElse
      (fun _ => v₁.findResBorrowHole? (.step base .snd) ℓ)
  | _ => none

/-- Find a hole `h` in `Ω.env` containing `.borrowRes ℓ`. -/
def State.findResBorrowHole? (Ω : State) (ℓ : Loan) : Option Hole :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (id, v) =>
    v.findResBorrowHole? (.id id) ℓ)

/-- Find a hole `h` in `Ω.env` containing `.borrowShr ℓ` or `.borrowRes ℓ`. -/
def State.findShrResBorrowHole? (Ω : State) (ℓ : Loan) : Option Hole :=
  (Ω.findShrBorrowHole? ℓ).orElse (fun _ => Ω.findResBorrowHole? ℓ)

/-- Computable `endMutBorrow` step given explicit holes `h_loan` and `h_borrow`. -/
def reorgEndMutHole? (Ω : State) (h_loan h_borrow : Hole) : Option State :=
  match Ω.lookup h_loan, Ω.lookup h_borrow with
  | some (.loanMut ℓ τ), some (.borrowMut ℓ' v) =>
    if ℓ == ℓ' && !h_borrow.insideBorrowedValue && !h_borrow.insideAbs &&
       v.canEndMutBor && decide (v.sizeof = τ.sizeof) &&
       (!h_loan.insideAbs || v.hasPlainTy τ) && decide (h_loan.UniqueAbsIn Ω) &&
       decide (EqUpToRegions (stateValTy Ω v) τ) then
      match Ω.update h_borrow (.bot (.refMut 0 v.ty)) with
      | some Ω₁ => Ω₁.update h_loan v
      | none => none
    else none
  | _, _ => none

/-- Computable `endSharedReservedBorrow` step given explicit holes `h` and `h_loan`. -/
def reorgEndShrBorHole? (Ω : State) (h h_loan : Hole) : Option State :=
  match Ω.lookup h, Ω.lookup h_loan with
  | some (.borrowShr ℓ τ_b), some (.loanShr ℓ' _) =>
    if ℓ == ℓ' && !h.insideBorrowedValue && !h.insideAbs then
      Ω.update h (.bot (Val.borrowShr ℓ τ_b).ty)
    else none
  | some (.borrowRes ℓ τ_b), some (.loanShr ℓ' _) =>
    if ℓ == ℓ' && !h.insideBorrowedValue && !h.insideAbs then
      Ω.update h (.bot (Val.borrowRes ℓ τ_b).ty)
    else none
  | _, _ => none

/-- Computable `activateReserved` step given explicit holes `h_loan` and `h_borrow`. -/
def reorgActivateReservedHole? (Ω : State) (h_loan h_borrow : Hole) : Option State :=
  match Ω.lookup h_loan, Ω.lookup h_borrow with
  | some (.loanShr ℓ v), some (.borrowRes ℓ' τ_b) =>
    if ℓ == ℓ' && !h_loan.insideAbs && !h_borrow.insideAbs &&
       v.canEndMutBor && !h_loan.insideSharedValue then
      match Ω.update h_borrow (.bot (.refMut 0 τ_b)) with
      | some Ω₁ =>
        match Ω₁.update h_loan v with
        | some Ω₂ =>
          if !Ω₂.hasLoan ℓ then
            match Ω.update h_borrow (.borrowMut ℓ v) with
            | some Ω₃ => Ω₃.update h_loan (.loanMut ℓ v.ty)
            | none => none
          else none
        | none => none
      | none => none
    else none
  | _, _ => none

/-- Computable `endSharedLoan` step given explicit hole `h_loan`. -/
def reorgEndShrLoanHole? (Ω : State) (h_loan : Hole) : Option State :=
  match Ω.lookup h_loan with
  | some (.loanShr ℓ v) =>
    if !Ω.hasBorrowShrRes ℓ && decide (h_loan.UniqueAbsIn Ω) then
      match Ω.update h_loan v with
      | some Ω' => if !h_loan.insideAbs || !Ω'.hasLoan ℓ then some Ω' else none
      | none => none
    else none
  | _ => none

/-- Kernel-reducible environment map helper avoiding `ExtTreeMap.filterMap`. -/
def mapEnvList (f : Val → Val) : List (Ident × Val) → Env
  | [] => Iris.Std.PartialMap.empty (M := StateF)
  | (id, v) :: rest => Iris.Std.PartialMap.insert (M := StateF) (mapEnvList f rest) id (f v)

theorem get?_mapEnvList (f : Val → Val) (xs : List (Ident × Val)) (id : Ident) :
    Iris.Std.PartialMap.get? (M := StateF) (mapEnvList f xs) id = (xs.lookup id).map f := by
  induction xs with
  | nil => simp [mapEnvList]
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    simp only [mapEnvList, List.lookup]
    rw [Iris.Std.LawfulPartialMap.get?_insert (M := StateF)]
    by_cases h : k = id
    · subst h; simp
    · have h' : (id == k) = Bool.false := beq_false_of_ne (Ne.symm h)
      simp [h, h', ih]

theorem lookup_eq_of_nodupKeys {xs : List (Ident × Val)}
    (hnodup : (xs.map Prod.fst).Nodup) {id : Ident} {v : Val}
    (hmem : (id, v) ∈ xs) : xs.lookup id = some v := by
  induction xs with
  | nil => simp at hmem
  | cons hd rest ih =>
    rcases hd with ⟨k, w⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    simp only [List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · simp [List.lookup]
    · have hne : id ≠ k := fun hEq => hnodup.1 ⟨(id, v), hmem, hEq⟩
      simp [List.lookup, beq_false_of_ne hne, ih hnodup.2 hmem]

theorem mem_of_lookup_eq_some {xs : List (Ident × Val)} {id : Ident} {v : Val}
    (hlook : xs.lookup id = some v) : (id, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at hlook
  | cons hd rest ih =>
    rcases hd with ⟨k, w⟩
    simp only [List.lookup] at hlook
    by_cases h : id == k
    · simp only [h, Option.some.injEq] at hlook
      subst hlook
      rw [eq_of_beq h]
      exact List.mem_cons_self
    · simp only [h] at hlook
      exact List.mem_cons_of_mem _ (ih hlook)

theorem toList_lookup_eq_get? (Ω : State) (id : Ident) :
    (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).lookup id = Ω id := by
  have hnodup : ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).map Prod.fst).Nodup :=
    Iris.Std.LawfulFiniteMap.toList_noDupKeys (M := StateF) (m := Ω.env)
  cases h : Ω id with
  | some v =>
    have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr h
    exact lookup_eq_of_nodupKeys hnodup hmem
  | none =>
    cases hlook : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).lookup id with
    | none => rfl
    | some v =>
      have hmem := mem_of_lookup_eq_some hlook
      have hget : Ω id = some v :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
      rw [h] at hget; contradiction

/-- Kernel-reducible version of `State.substSym` for use with `decide`. -/
def State.substSymFast (Ω : State) (σ : SymId) (w : Val) : State :=
  { env := mapEnvList (Val.substSym σ w) (Iris.Std.FiniteMap.toList (M := StateF) Ω.env)
    abs := Ω.abs.map (RegionAbs.substSym σ w) }

@[simp]
theorem State.substSymFast_eq_substSym (Ω : State) (σ : SymId) (w : Val) :
    Ω.substSymFast σ w = Ω.substSym σ w := by
  apply State.ext
  · intro id
    change Iris.Std.PartialMap.get? (M := StateF)
      (mapEnvList (Val.substSym σ w) (Iris.Std.FiniteMap.toList (M := StateF) Ω.env)) id =
      (Ω.substSym σ w) id
    rw [get?_mapEnvList, toList_lookup_eq_get?, State.substSym_apply]
  · rfl

/-- Kernel-reducible version of `State.substLoan` for use with `decide`. -/
def State.substLoanFast (Ω : State) (ℓ_new ℓ_old : Loan) : State :=
  { env := mapEnvList (Val.substLoan ℓ_new ℓ_old) (Iris.Std.FiniteMap.toList (M := StateF) Ω.env)
    abs := Ω.abs.map (RegionAbs.substLoan ℓ_new ℓ_old) }

@[simp]
theorem State.substLoanFast_eq_substLoan (Ω : State) (ℓ_new ℓ_old : Loan) :
    Ω.substLoanFast ℓ_new ℓ_old = Ω.substLoan ℓ_new ℓ_old := by
  apply State.ext
  · intro id
    change Iris.Std.PartialMap.get? (M := StateF)
      (mapEnvList (Val.substLoan ℓ_new ℓ_old) (Iris.Std.FiniteMap.toList (M := StateF) Ω.env)) id =
      (Ω.substLoan ℓ_new ℓ_old) id
    rw [get?_mapEnvList, toList_lookup_eq_get?, State.substLoan_apply]
  · rfl

/-- Computable `expandPair` reorganization step given explicit hole `h`. -/
def reorgExpandPair? (Ω : State) (h : Hole) : Option State :=
  match Ω.lookup h with
  | some (.sym _ (.pair τ₀ τ₁)) =>
    withNat Ω.nextSym fun σ₀ =>
    withNat (σ₀ + 1) fun σ₁ =>
    if !Ω.hasSym σ₀ && !Ω.hasSym σ₁ && decide (h.UniqueAbsIn Ω) then
      Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
    else none
  | _ => none

/-- High-level reorganization step descriptor (automatically locates holes by loan ID). -/
inductive ReorgStep where
  | endMut (ℓ : Loan)
  | endMutHole (h_loan h_bor : Hole)
  | endShrBor (ℓ : Loan)
  | endShrBorHole (h_bor h_loan : Hole)
  | endShrLoan (ℓ : Loan)
  | activateReserved (ℓ : Loan)
  | endAbs (absId : AbsId)
  | expandPair (h : Hole)
  deriving DecidableEq, Repr

/-! ## Computable `StateRelStep` Helpers (`runStateRelSteps?`) -/

/-- Computable single-anonymous-variable erasure step. -/
def eraseAnonStep? (Ω : State) (u : Unnamed) : Option State :=
  match Ω (.unnamed u) with
  | some v => if v.hasNoLoansOrBorrows then some (Ω.erase (.unnamed u)) else none
  | none => some Ω

/-- Computable multi-anonymous-variable erasure. -/
def eraseAnons? (Ω : State) : List Unnamed → Option State
  | [] => some Ω
  | u :: us =>
    match eraseAnonStep? Ω u with
    | some Ω₁ => eraseAnons? Ω₁ us
    | none => none

/-- All anonymous variable indices currently bound in `Ω.env`. -/
def State.allUnnamed (Ω : State) : List Unnamed :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filterMap fun (id, _) =>
    match id with
    | .unnamed u => some u
    | .var _ => none

/-- Computable variable clearing (`x ↦ v` to `x ↦ .bot τ` when `v` has no loans or borrows,
    or `x ↦ .bot τ'` to `x ↦ .bot τ` when `τ'` and `τ` agree up to regions). -/
def clearVarStep? (Ω : State) (x : Var) (τ : Ty) : Option State :=
  match Ω (.var x) with
  | some v =>
    if v == .bot τ then some Ω
    else match v with
    | .bot τ' =>
      if decide (EqUpToRegions τ' τ) then some (Ω.set (.var x) (.bot τ)) else none
    | _ =>
      let Ω₁ := Ω.set (.var x) (.bot τ)
      let u := Ω₁.nextUnnamed
      if !v.hasOuterLoan && v.hasNoLoansOrBorrows && decide (v.sizeof = τ.sizeof) &&
         (Ω₁ (.unnamed u)).isNone && decide (EqUpToRegions (stateValTy Ω v) τ) then
        some Ω₁
      else none
  | none => none

/-- Computable multi-variable clearing. -/
def clearVars? (Ω : State) : List (Var × Ty) → Option State
  | [] => some Ω
  | (x, τ) :: xs =>
    match clearVarStep? Ω x τ with
    | some Ω₁ => clearVars? Ω₁ xs
    | none => none

/-- Split a list of values at the first occurrence of `target`. -/
def splitAtVal (target : Val) : List Val → List Val × List Val
  | [] => ([], [])
  | v :: vs =>
    if v == target then ([], vs)
    else
      let (pre, suf) := splitAtVal target vs
      (v :: pre, suf)

/-- Split a list of values at the first `.borrowShr ℓ τ` (for any pointee type `τ`),
    returning `(pre, τ, suf)`. -/
def splitAtBorrowShr (ℓ : Loan) : List Val → Option (List Val × Ty × List Val)
  | [] => none
  | .borrowShr ℓ' τ :: vs =>
    if ℓ' == ℓ then some ([], τ, vs)
    else (splitAtBorrowShr ℓ vs).map (fun (pre, τ', suf) => (.borrowShr ℓ' τ :: pre, τ', suf))
  | v :: vs =>
    (splitAtBorrowShr ℓ vs).map (fun (pre, τ', suf) => (v :: pre, τ', suf))

/-- Find the inner value `v` of a top-level `.loanShr ℓ v` in a list of abstraction values. -/
def findLoanShrVal? (ℓ : Loan) : List Val → Option Val
  | [] => none
  | .loanShr ℓ' v :: rest => if ℓ' == ℓ then some v else findLoanShrVal? ℓ rest
  | _ :: rest => findLoanShrVal? ℓ rest

theorem mem_loanShr_of_findLoanShrVal? {ℓ : Loan} {vals : List Val} {v : Val}
    (h : findLoanShrVal? ℓ vals = some v) : .loanShr ℓ v ∈ vals := by
  induction vals with
  | nil => simp [findLoanShrVal?] at h
  | cons hd tl ih =>
    cases hd with
    | loanShr ℓ' w =>
      simp only [findLoanShrVal?] at h
      split at h
      · rename_i hEq
        injection h with hv; subst hv
        rw [eq_of_beq hEq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    | _ =>
      simp only [findLoanShrVal?] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Computable general `ToAbs` converter threading a monotonically increasing fresh `AbsId` counter. -/
def toAbsAuto? (nextId : AbsId) (regions : List RegionVar := []) :
    Val → Option (List RegionAbs × AbsId)
  | .lit _ | .rawPtr _ _ _ | .bot _ | .sym _ _ | .ignored _ => some ([], nextId)
  | .borrowRes _ _ => none
  | .borrowShr ℓ τ =>
    some ([{ absId := nextId, regions := regions, vals := [.borrowShr ℓ τ] }], nextId + 1)
  | .loanShr ℓ w =>
    some ([{ absId := nextId, regions := regions, vals := [.loanShr ℓ w] }], nextId + 1)
  | .loanMut ℓ τ =>
    some ([{ absId := nextId, regions := regions, vals := [.loanMut ℓ τ] }], nextId + 1)
  | .borrowMut ℓ w =>
    if w.hasNoBorrowsOrBot then
      match toAbsAuto? (nextId + 1) regions w with
      | some (As, nextId') =>
        some ([{ absId := nextId
                 regions := regions
                 vals := .borrowMut ℓ (.ignored w.ty) :: As.flatMap RegionAbs.vals }],
              nextId')
      | none => none
    else none
  | .left w _ => toAbsAuto? nextId regions w
  | .right w _ => toAbsAuto? nextId regions w
  | .pair v_l v_r =>
    match toAbsAuto? nextId regions v_l with
    | some (As_l, nextId₁) =>
      match toAbsAuto? nextId₁ regions v_r with
      | some (As_r, nextId₂) => some (As_l ++ As_r, nextId₂)
      | none => none
    | none => none

theorem toAbsAuto?_spec {nextId₀ nextId₁ : AbsId} {regions : List RegionVar}
    {v : Val} {As : List RegionAbs} :
    toAbsAuto? nextId₀ regions v = some (As, nextId₁) →
      ToAbs v As ∧ nextId₀ ≤ nextId₁ ∧
      (∀ id ∈ As.map RegionAbs.absId, nextId₀ ≤ id ∧ id < nextId₁) := by
  induction v generalizing nextId₀ nextId₁ As with
  | lit l =>
    intro h; simp only [toAbsAuto?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨.empty rfl, Nat.le_refl _, by simp⟩
  | rawPtr bi off τ =>
    intro h; simp only [toAbsAuto?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨.empty rfl, Nat.le_refl _, by simp⟩
  | bot τ =>
    intro h; simp only [toAbsAuto?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨.empty rfl, Nat.le_refl _, by simp⟩
  | sym σ τ =>
    intro h; simp only [toAbsAuto?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨.empty rfl, Nat.le_refl _, by simp⟩
  | ignored τ =>
    intro h; simp only [toAbsAuto?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨.empty rfl, Nat.le_refl _, by simp⟩
  | borrowRes ℓ τ =>
    intro h; simp [toAbsAuto?] at h
  | borrowShr ℓ τ =>
    intro h; simp only [toAbsAuto?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨.sharedBorrow nextId₀ regions ℓ τ, Nat.le_succ _, ?_⟩
    intro id hid; simp at hid; subst hid; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  | loanShr ℓ w _ =>
    intro h; simp only [toAbsAuto?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨.sharedLoan nextId₀ regions ℓ w, Nat.le_succ _, ?_⟩
    intro id hid; simp at hid; subst hid; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  | loanMut ℓ τ =>
    intro h; simp only [toAbsAuto?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨.mutLoan nextId₀ regions ℓ τ, Nat.le_succ _, ?_⟩
    intro id hid; simp at hid; subst hid; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  | borrowMut ℓ w ih =>
    intro h; simp only [toAbsAuto?] at h
    split at h <;> try contradiction
    rename_i hnoBorBot
    split at h <;> try contradiction
    rename_i As_inner nextId' hto_inner
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨hinner, hle, hcon⟩ := ih hto_inner
    have hnotMem : nextId₀ ∉ As_inner.map RegionAbs.absId := by
      intro hmem
      have hb := (hcon nextId₀ hmem).1
      exact False.elim (Nat.not_succ_le_self _ hb)
    refine ⟨.mutBorrow nextId₀ regions hnoBorBot hinner hnotMem w.sizeof_ty.symm rfl,
      Nat.le_trans (Nat.le_succ _) hle, ?_⟩
    intro id hid; simp at hid; subst hid
    exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle⟩
  | left w τ₁ ih =>
    intro h; simp only [toAbsAuto?] at h
    obtain ⟨hinner, hle, hcon⟩ := ih h
    exact ⟨.sumLeft hinner, hle, hcon⟩
  | right w τ₀ ih =>
    intro h; simp only [toAbsAuto?] at h
    obtain ⟨hinner, hle, hcon⟩ := ih h
    exact ⟨.sumRight hinner, hle, hcon⟩
  | pair v_l v_r ih_l ih_r =>
    intro h; simp only [toAbsAuto?] at h
    split at h <;> try contradiction
    rename_i As_l nextId_mid hl
    split at h <;> try contradiction
    rename_i As_r nextId₂ hr
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨hto_l, hle_l, hcon_l⟩ := ih_l hl
    obtain ⟨hto_r, hle_r, hcon_r⟩ := ih_r hr
    have hdisj : ∀ id ∈ As_l.map RegionAbs.absId, id ∉ As_r.map RegionAbs.absId := by
      intro id hid_l hid_r
      have h₁ := (hcon_l id hid_l).2
      have h₂ := (hcon_r id hid_r).1
      exact False.elim (Nat.lt_irrefl id (Nat.lt_of_lt_of_le h₁ h₂))
    refine ⟨.pair hto_l hto_r hdisj, Nat.le_trans hle_l hle_r, ?_⟩
    intro id hid
    rw [List.map_append, List.mem_append] at hid
    rcases hid with hid_l | hid_r
    · have h₁ := hcon_l id hid_l
      exact ⟨h₁.1, Nat.lt_of_lt_of_le h₁.2 hle_r⟩
    · have h₂ := hcon_r id hid_r
      exact ⟨Nat.le_trans hle_l h₂.1, h₂.2⟩

/-- Whether `v` is a `.loanShr` wrapper. -/
def Val.isLoanShr : Val → Bool
  | .loanShr _ _ => Bool.true
  | _ => Bool.false

/-- Whether `v` is a symbolic value `.sym`. -/
def Val.isSym : Val → Bool
  | .sym _ _ => Bool.true
  | _ => Bool.false

/-- Whether `h` ends with a `.loanShr` step. -/
def Hole.isStepLoanShr : Hole → Bool
  | .step _ .loanShr => Bool.true
  | _ => Bool.false

/-- Strip all `.loanShr` wrappers recursively from `v` (preserving pair/sum structure). -/
def Val.stripLoansShr : Val → Val
  | .loanShr _ v => v.stripLoansShr
  | .pair v₀ v₁ => .pair v₀.stripLoansShr v₁.stripLoansShr
  | .left v τ => .left v.stripLoansShr τ
  | .right v τ => .right v.stripLoansShr τ
  | v => v

/-- Strip all `.loanShr` wrappers from `v` and freshen every `.sym` starting from `σ₀`. -/
def Val.stripLoansShrAndFreshen (σ₀ : SymId) : Val → Val × SymId
  | .lit l => (.lit l, σ₀)
  | .sym _ τ => (.sym σ₀ τ, σ₀ + 1)
  | .left v τ =>
    let (v', σ₁) := v.stripLoansShrAndFreshen σ₀
    (.left v' τ, σ₁)
  | .right v τ =>
    let (v', σ₁) := v.stripLoansShrAndFreshen σ₀
    (.right v' τ, σ₁)
  | .pair v₀ v₁ =>
    let (v₀', σ₁) := v₀.stripLoansShrAndFreshen σ₀
    let (v₁', σ₂) := v₁.stripLoansShrAndFreshen σ₁
    (.pair v₀' v₁', σ₂)
  | .loanShr _ v => v.stripLoansShrAndFreshen σ₀
  | v => (v, σ₀)

/-- Computable checker for `SharedReborrowVal Ω v v_keep v_fresh splitPairs`. -/
def checkSharedReborrowVal (Ω : State) (v v_keep v_fresh : Val) (splitPairs : List (Loan × Loan)) : Bool :=
  let asSym : Bool :=
    match v_fresh, splitPairs with
    | .sym σ τ, [] =>
      v == v_keep && v.isPlainVal && !Ω.hasSym σ &&
      decide (v.sizeof = τ.sizeof) && decide (v.ty = τ)
    | _, _ => Bool.false
  asSym ||
  match v, v_keep, v_fresh, splitPairs with
  | .lit l, .lit l_k, .lit l_f, [] => l == l_k && l == l_f
  | .rawPtr bi off τ, .rawPtr bi_k off_k τ_k, .rawPtr bi_f off_f τ_f, [] =>
    bi == bi_k && bi == bi_f && off == off_k && off == off_f && τ == τ_k && τ == τ_f
  | .borrowShr ℓ τ, .borrowShr ℓ_k τ_k, .borrowShr ℓ_f τ_f, [] =>
    ℓ == ℓ_k && ℓ == ℓ_f && τ == τ_k && τ == τ_f
  | .left u τ, .left u_k τ_k, .left u_f τ_f, splits =>
    τ == τ_k && τ == τ_f && checkSharedReborrowVal Ω u u_k u_f splits
  | .right u τ, .right u_k τ_k, .right u_f τ_f, splits =>
    τ == τ_k && τ == τ_f && checkSharedReborrowVal Ω u u_k u_f splits
  | .pair a b, .pair a_k b_k, .pair a_f b_f, splits =>
    a_f.disjointSym b_f &&
    (List.range (splits.length + 1)).any fun k =>
      checkSharedReborrowVal Ω a a_k a_f (splits.take k) &&
      checkSharedReborrowVal Ω b b_k b_f (splits.drop k)
  | .loanShr ℓ u, v_k, v_f, splits =>
    (match v_k with
     | .loanShr ℓ_k u_k => ℓ_k == ℓ && checkSharedReborrowVal Ω u u_k v_f splits
     | _ => Bool.false) ||
    (match v_f with
     | .loanShr ℓ_f u_f => ℓ_f == ℓ && checkSharedReborrowVal Ω u v_k u_f splits
     | _ => Bool.false) ||
    (match v_k, v_f, splits with
     | .loanShr ℓ_k u_k, .loanShr ℓ_f u_f, (ℓ_a, ℓ_r) :: rest =>
       ((ℓ_k == ℓ && ℓ_a == ℓ && ℓ_r == ℓ_f) || (ℓ_f == ℓ && ℓ_a == ℓ && ℓ_r == ℓ_k)) &&
       checkSharedReborrowVal Ω u u_k u_f rest
     | _, _, _ => Bool.false)
  | _, _, _, _ => Bool.false

/-- Computable `RewriteBorrowShrRes ℓ₀ ℓ₁ Ω Ω'` over a list of target holes. -/
def runRewriteBorrowShrRes? (ℓ₀ ℓ₁ : Loan) : State → List Hole → Option State
  | Ω, [] => some Ω
  | Ω, h :: hs =>
    match Ω.lookup h with
    | some (.borrowShr ℓ' τ) =>
      if ℓ' == ℓ₀ && decide (h.UniqueAbsIn Ω) then
        match Ω.update h (.borrowShr ℓ₁ τ) with
        | some Ω' => runRewriteBorrowShrRes? ℓ₀ ℓ₁ Ω' hs
        | none => none
      else none
    | some (.borrowRes ℓ' τ) =>
      if ℓ' == ℓ₀ && decide (h.UniqueAbsIn Ω) then
        match Ω.update h (.borrowRes ℓ₁ τ) with
        | some Ω' => runRewriteBorrowShrRes? ℓ₀ ℓ₁ Ω' hs
        | none => none
      else none
    | _ => none

/-- Computable `RewriteBorrowShr ℓ₀ ℓ₁ Ω Ω'` over a list of target holes. -/
def runRewriteBorrowShr? (ℓ₀ ℓ₁ : Loan) : State → List Hole → Option State
  | Ω, [] => some Ω
  | Ω, h :: hs =>
    match Ω.lookup h with
    | some (.borrowShr ℓ' τ) =>
      if ℓ' == ℓ₀ && decide (h.UniqueAbsIn Ω) then
        match Ω.update h (.borrowShr ℓ₁ τ) with
        | some Ω' => runRewriteBorrowShr? ℓ₀ ℓ₁ Ω' hs
        | none => none
      else none
    | _ => none

/-- Computable `RewriteBorrowShrList` over `[(ℓ₀, ℓ₁, holes), ...]`. -/
def runRewriteBorrowShrList? : State → List (Loan × Loan × List Hole) → Option State
  | Ω, [] => some Ω
  | Ω, (ℓ₀, ℓ₁, hs) :: rest =>
    match runRewriteBorrowShr? ℓ₀ ℓ₁ Ω hs with
    | some Ω₁ => runRewriteBorrowShrList? Ω₁ rest
    | none => none

/-- Computable uniqueness check for inner shared loans of `v` when `h_loan` is cleared. -/
def checkUniqInnerShr (Ω : State) (h_loan : Hole) (v : Val) : Bool :=
  v.allLoansShr.isEmpty ||
  match Ω.update h_loan (.lit .unit) with
  | some Ω_c =>
    v.allLoansShr.all fun ℓ' =>
      !Ω_c.hasLoanShr ℓ' && !Ω_c.hasLoanMut ℓ' && !Ω_c.hasBorrowMut ℓ'
  | none => Bool.false

/-- High-level `StateRel` step descriptor. -/
inductive StateRelStep where
  | eraseAnon (u : Unnamed)
  | eraseAllAnons
  | clearVar (x : Var) (τ : Ty)
  | clearVars (vars : List (Var × Ty))
  | toSym (h : Hole) (σ : SymId) (τ : Ty)
  | moveVarToAnon (x : Var) (τ : Ty) (u : Unnamed)
  | moveHoleToAnon (h : Hole) (τ : Ty) (u : Unnamed)
  | anonToAbs (u : Unnamed) (regions : List RegionVar := [])
  | anonMutBorToAbs (u : Unnamed) (absId : AbsId) (regions : List RegionVar := [])
  | anonMutBorMutLoanToAbs (u : Unnamed) (absId : AbsId) (regions : List RegionVar := [])
  | anonMutBorShrLoanToAbs (u : Unnamed) (absId : AbsId) (regions : List RegionVar := [])
  | anonShrBorToAbs (u : Unnamed) (absId : AbsId) (regions : List RegionVar := [])
  | reborrowMutBorAbs (h : Hole) (ℓ_new : Loan) (absId : AbsId) (regions : List RegionVar := [])
  | reborrowMutLoanAbs (h : Hole) (ℓ_new : Loan) (absId : AbsId) (regions : List RegionVar := [])
  | freshMutLoanAbs (h : Hole) (ℓ_new : Loan) (absId : AbsId) (regions : List RegionVar := [])
  | freshSharedLoan (h : Hole) (ℓ : Loan)
  | reborrowSharedLoan (h_loan : Hole) (ℓ₁ : Loan) (v_keep v_fresh : Val)
      (rewHoles : List Hole) (splits : List (Loan × Loan × List Hole))
      (absId : AbsId) (regions : List RegionVar := [])
  | reborrowSharedBorrow (h_loan : Hole) (ℓ₁ : Loan) (v_keep v_fresh : Val)
      (rewHoles : List Hole) (splits : List (Loan × Loan × List Hole))
      (absId : AbsId) (regions : List RegionVar := [])
  | mergeUnion (absId₀ absId₁ newAbsId : AbsId)
  | mergeMutCancel (absId₀ absId₁ newAbsId : AbsId) (ℓ : Loan) (τ : Ty := .int)
  | mergeShrCancel (absId₀ absId₁ newAbsId : AbsId) (ℓ : Loan)
  | absEndSharedLoan (h : Hole)
  | absEndDupSharedBorrow (absId : AbsId) (idx : Nat) (h_loan : Hole)
  | absClearValue (absId : AbsId) (idx : Nat)
  | absDeconstructPair (absId : AbsId) (idx : Nat)
  | absDeconstructSum (absId : AbsId) (idx : Nat)
  | absCommAppend (absId : AbsId) (k : Nat)
  | absPerm (absId : AbsId) (vals' : List Val)
  | clearAbs (absId : AbsId)
  | pushEmptyAbs (absId : AbsId) (regions : List RegionVar := [])
  | substLoan (ℓ_new ℓ_old : Loan)
  deriving DecidableEq, Repr

/-- Execute a single `StateRelStep`. -/
def runStateRelStep? (Ω : State) : StateRelStep → Option State
  | .eraseAnon u => eraseAnonStep? Ω u
  | .eraseAllAnons =>
    eraseAnons? Ω ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filterMap fun (id, v) =>
      match id with
      | .unnamed u => if v.hasNoLoansOrBorrows then some u else none
      | .var _ => none)
  | .clearVar x τ => clearVarStep? Ω x τ
  | .clearVars vars => clearVars? Ω vars
  | .toSym h σ τ =>
    match Ω.lookup h, Ω.update h (.sym σ τ) with
    | some v, some Ω' =>
      if v.isPlainVal && !Ω.hasSym σ && decide (v.sizeof = τ.sizeof) && decide (v.ty = τ) &&
         decide (h.UniqueAbsIn Ω) then some Ω' else none
    | _, _ => none
  | .moveVarToAnon x τ u =>
    match Ω (.var x) with
    | some v =>
      let Ω₁ := Ω.set (.var x) (.bot τ)
      if !v.hasOuterLoan && decide (v.sizeof = τ.sizeof) && (Ω₁ (.unnamed u)).isNone &&
         !v.isBot && decide (EqUpToRegions (stateValTy Ω v) τ) then
        some (Ω₁.set (.unnamed u) v)
      else none
    | none => none
  | .moveHoleToAnon h τ u =>
    match Ω.lookup h, Ω.update h (.bot τ) with
    | some v, some Ω₁ =>
      if !v.hasOuterLoan && !h.insideBorrowedValue && !h.insideAbs &&
         decide (v.sizeof = τ.sizeof) && (Ω₁ (.unnamed u)).isNone &&
         !v.isBot && decide (EqUpToRegions (stateValTy Ω v) τ) then
        some (Ω₁.set (.unnamed u) v)
      else none
    | _, _ => none
  | .anonToAbs u regions =>
    match Ω (.unnamed u) with
    | some v =>
      withNat Ω.nextAbsId fun nextId =>
      match toAbsAuto? nextId regions v with
      | some (As, _) =>
        if As.all (fun A => !Ω.hasAbsId A.absId) then
          some ((Ω.erase (.unnamed u)).pushAbsList As)
        else none
      | none => none
    | none => none
  | .anonMutBorToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowMut ℓ v) =>
      if v.hasNoBorrowsOrBot && v.hasNoLoansOrBorrows && !Ω.hasAbsId absId then
        some ((Ω.erase (.unnamed u)).pushAbsList
          [{ absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored v.ty)] }])
      else none
    | _ => none
  | .anonMutBorMutLoanToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) =>
      if !Ω.hasAbsId absId then
        some ((Ω.erase (.unnamed u)).pushAbsList
          [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }])
      else none
    | _ => none
  | .anonMutBorShrLoanToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowMut ℓ₀ (.loanShr ℓ₁ v)) =>
      if v.hasNoBorrowsOrBot && !Ω.hasAbsId absId then
        some ((Ω.erase (.unnamed u)).pushAbsList
          [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored v.ty), .loanShr ℓ₁ v] }])
      else none
    | _ => none
  | .anonShrBorToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowShr ℓ τ) =>
      if !Ω.hasAbsId absId then
        some ((Ω.erase (.unnamed u)).pushAbsList
          [{ absId := absId, regions := regions, vals := [.borrowShr ℓ τ] }])
      else none
    | _ => none
  | .reborrowMutBorAbs h ℓ_new absId regions =>
    match Ω.lookup h with
    | some (.borrowMut ℓ₀ v) =>
      match Ω.update h (.borrowMut ℓ_new v) with
      | some Ω₁ =>
        let u := Ω₁.nextUnnamed
        if !Ω.hasLoan ℓ_new && (Ω₁ (.unnamed u)).isNone && !Ω₁.hasAbsId absId &&
           decide (h.UniqueAbsIn Ω) && !h.insideSharedValue && !h.insideAbs then
          some (Ω₁.pushAbs
            { absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored v.ty), .loanMut ℓ_new v.ty] })
        else none
      | none => none
    | _ => none
  | .reborrowMutLoanAbs h ℓ_new absId regions =>
    match Ω.lookup h with
    | some (.loanMut ℓ₀ τ) =>
      match Ω.update h (.loanMut ℓ_new τ) with
      | some Ω₁ =>
        let u := Ω₁.nextUnnamed
        if !Ω.hasLoan ℓ_new && (Ω₁ (.unnamed u)).isNone && !Ω₁.hasAbsId absId &&
           !h.insideSharedValue && !h.insideAbs && h.hasLLBCAddr then
          some (Ω₁.pushAbs
            { absId := absId, regions := regions, vals := [.borrowMut ℓ_new (.ignored τ), .loanMut ℓ₀ τ] })
        else none
      | none => none
    | _ => none
  | .freshMutLoanAbs h ℓ_new absId regions =>
    match Ω.lookup h with
    | some v =>
      match Ω.update h (.loanMut ℓ_new v.ty) with
      | some Ω₁ =>
        let u := Ω₁.nextUnnamed
        if v.hasNoLoansOrBorrows && v.hasNoBorrowsOrBot && !Ω.hasLoan ℓ_new &&
           (Ω₁ (.unnamed u)).isNone && !Ω₁.hasAbsId absId &&
           !h.insideSharedValue && !h.insideAbs && h.hasLLBCAddr then
          some (Ω₁.pushAbs
            { absId := absId, regions := regions, vals := [.borrowMut ℓ_new (.ignored v.ty)] })
        else none
      | none => none
    | none => none
  | .freshSharedLoan h ℓ =>
    match Ω.lookup h with
    | some v =>
      if !v.isLoanShr && !Ω.hasLoan ℓ && decide (h.UniqueAbsIn Ω) &&
         !h.isStepLoanShr && v.canTakeImmBor && !h.insideSharedValue &&
         !h.insideAbs && h.hasLLBCAddr then
        Ω.update h (.loanShr ℓ v)
      else none
    | none => none
  | .reborrowSharedLoan h_loan ℓ₁ v_keep v_fresh rewHoles splits absId regions =>
    let splitPairs := splits.map (fun (a, b, _) => (a, b))
    match Ω.lookup h_loan with
    | some (.loanShr ℓ₀ v) =>
      if checkSharedReborrowVal Ω v v_keep v_fresh splitPairs &&
         !Ω.hasLoan ℓ₁ && !Ω.hasAbsId absId &&
         v.allLoansShr.Nodup && checkUniqInnerShr Ω h_loan v &&
         decide (h_loan.UniqueAbsIn Ω) &&
         splitPairs.all (fun p => !Ω.hasLoan p.2) &&
         splitPairs.all (fun p => p.2 != ℓ₁) &&
         (splitPairs.map Prod.snd).Nodup then
        match Ω.update h_loan (.loanShr ℓ₁ v_fresh) with
        | some Ω₁ =>
          if !Ω₁.hasLoanShr ℓ₀ then
            match runRewriteBorrowShrRes? ℓ₀ ℓ₁ Ω₁ rewHoles with
            | some Ω₂ =>
              if rewHoles.isEmpty || Ω₂.hasBorrowShrRes ℓ₀ || !Ω₂.hasLoan ℓ₀ then
                match runRewriteBorrowShrList? Ω₂ splits with
                | some Ω₃ =>
                  some (Ω₃.pushAbs
                    { absId := absId, regions := regions
                      vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
                | none => none
              else none
            | none => none
          else none
        | none => none
      else none
    | _ => none
  | .reborrowSharedBorrow h_loan ℓ₁ v_keep v_fresh rewHoles splits absId regions =>
    let splitPairs := splits.map (fun (a, b, _) => (a, b))
    match Ω.lookup h_loan with
    | some (.loanShr ℓ₀ v) =>
      if checkSharedReborrowVal Ω v v_keep v_fresh splitPairs &&
         !Ω.hasLoan ℓ₁ && !Ω.hasAbsId absId &&
         v.allLoansShr.Nodup && checkUniqInnerShr Ω h_loan v &&
         decide (h_loan.UniqueAbsIn Ω) &&
         splitPairs.all (fun p => !Ω.hasLoan p.2) &&
         splitPairs.all (fun p => p.2 != ℓ₁) &&
         (splitPairs.map Prod.snd).Nodup then
        match Ω.update h_loan (.loanShr ℓ₀ v_keep) with
        | some Ω₁ =>
          match runRewriteBorrowShr? ℓ₀ ℓ₁ Ω₁ rewHoles with
          | some Ω₂ =>
            match runRewriteBorrowShrList? Ω₂ splits with
            | some Ω_r =>
              some (Ω_r.pushAbs
                { absId := absId, regions := regions
                  vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
            | none => none
          | none => none
        | none => none
      else none
    | _ => none
  | .mergeUnion absId₀ absId₁ newAbsId =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      let A_new : RegionAbs :=
        { absId := newAbsId
          regions := A₀.regions ++ A₁.regions
          vals := A₀.vals ++ A₁.vals }
      if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
         decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
         !Ω_rem.hasAbsId newAbsId &&
         !(A₀.loansMut.any fun ℓ => A₁.containsBorrowMut ℓ && A_new.containsLoanMut ℓ) then
        some (Ω_rem.pushAbs A_new)
      else none
    | _, _ => none
  | .mergeMutCancel absId₀ absId₁ newAbsId ℓ τ =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let (pre₀, suf₀) := splitAtVal (.loanMut ℓ τ) A₀.vals
      let (pre₁, suf₁) := splitAtVal (.borrowMut ℓ (.ignored τ)) A₁.vals
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      let A_new : RegionAbs :=
        { absId := newAbsId
          regions := A₀.regions ++ A₁.regions
          vals := (pre₀ ++ suf₀) ++ (pre₁ ++ suf₁) }
      if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
         A₀.vals == pre₀ ++ [.loanMut ℓ τ] ++ suf₀ &&
         A₁.vals == pre₁ ++ [.borrowMut ℓ (.ignored τ)] ++ suf₁ &&
         decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
         !Ω_rem.hasAbsId newAbsId && !Ω_rem.hasLoan ℓ && !A_new.containsLoan ℓ &&
         !(A₀.loansMut.any fun ℓ' => A₁.containsBorrowMut ℓ' && A_new.containsLoanMut ℓ') then
        some (Ω_rem.pushAbs A_new)
      else none
    | _, _ => none
  | .mergeShrCancel absId₀ absId₁ newAbsId ℓ =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      match findLoanShrVal? ℓ A₀.vals, splitAtBorrowShr ℓ A₁.vals with
      | some _, some (pre₁, τ, suf₁) =>
        let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
        let A_new : RegionAbs :=
          { absId := newAbsId
            regions := A₀.regions ++ A₁.regions
            vals := A₀.vals ++ (pre₁ ++ suf₁) }
        if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
           A₁.vals == pre₁ ++ [.borrowShr ℓ τ] ++ suf₁ &&
           decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
           !Ω_rem.hasAbsId newAbsId && !Ω_rem.hasLoanShr ℓ &&
           !(A₀.loansMut.any fun ℓ' => A₁.containsBorrowMut ℓ' && A_new.containsLoanMut ℓ') then
          some (Ω_rem.pushAbs A_new)
        else none
      | _, _ => none
    | _, _ => none
  | .absEndSharedLoan h_hole =>
    match Ω.lookup h_hole with
    | some (.loanShr ℓ v) =>
      if h_hole.insideAbs && !Ω.hasBorrowShrRes ℓ && decide (h_hole.UniqueAbsIn Ω) then
        match Ω.update h_hole v with
        | some Ω₁ => if !Ω₁.hasLoan ℓ then some Ω₁ else none
        | none => none
      else none
    | _ => none
  | .absEndDupSharedBorrow absId idx h_loan =>
    match Ω.findAbs? absId, Ω.lookup h_loan with
    | some A, some (.loanShr ℓ _) =>
      match A.vals[idx]?, A.vals[idx + 1]? with
      | some (.borrowShr ℓ₁ τ₁), some (.borrowShr ℓ₂ τ₂) =>
        let pre := A.vals.take idx
        let suf := A.vals.drop (idx + 2)
        if A.absId == absId && ℓ₁ == ℓ && ℓ₂ == ℓ &&
           A.vals == pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf &&
           decide (Ω.UniqueAbsAt absId) then
          some (Ω.updateAbsVals absId (pre ++ [.borrowShr ℓ τ₁] ++ suf))
        else none
      | _, _ => none
    | _, _ => none
  | .absClearValue absId idx =>
    match Ω.findAbs? absId with
    | some A =>
      match A.vals[idx]? with
      | some v =>
        let pre := A.vals.take idx
        let suf := A.vals.drop (idx + 1)
        if A.absId == absId && v.hasNoLoansOrBorrows &&
           A.vals == pre ++ [v] ++ suf && decide (Ω.UniqueAbsAt absId) then
          some (Ω.updateAbsVals absId (pre ++ suf))
        else none
      | none => none
    | none => none
  | .absDeconstructPair absId idx =>
    match Ω.findAbs? absId with
    | some A =>
      match A.vals[idx]? with
      | some (.pair v₀ v₁) =>
        let pre := A.vals.take idx
        let suf := A.vals.drop (idx + 1)
        if A.absId == absId && v₀.hasNoBorrows && v₁.hasNoBorrows &&
           A.vals == pre ++ [.pair v₀ v₁] ++ suf && decide (Ω.UniqueAbsAt absId) then
          some (Ω.updateAbsVals absId (pre ++ [v₀, v₁] ++ suf))
        else none
      | _ => none
    | none => none
  | .absDeconstructSum absId idx =>
    match Ω.findAbs? absId with
    | some A =>
      match A.vals[idx]? with
      | some (.left v τ) =>
        let pre := A.vals.take idx
        let suf := A.vals.drop (idx + 1)
        if A.absId == absId && v.hasNoBorrows &&
           A.vals == pre ++ [.left v τ] ++ suf && decide (Ω.UniqueAbsAt absId) then
          some (Ω.updateAbsVals absId (pre ++ [v] ++ suf))
        else none
      | some (.right v τ) =>
        let pre := A.vals.take idx
        let suf := A.vals.drop (idx + 1)
        if A.absId == absId && v.hasNoBorrows &&
           A.vals == pre ++ [.right v τ] ++ suf && decide (Ω.UniqueAbsAt absId) then
          some (Ω.updateAbsVals absId (pre ++ [v] ++ suf))
        else none
      | _ => none
    | none => none
  | .absCommAppend absId k =>
    match Ω.findAbs? absId with
    | some A =>
      let vs₁ := A.vals.take k
      let vs₂ := A.vals.drop k
      if A.absId == absId && A.vals == vs₁ ++ vs₂ && decide (Ω.UniqueAbsAt absId) then
        some (Ω.updateAbsVals absId (vs₂ ++ vs₁))
      else none
    | none => none
  | .absPerm absId vals' =>
    match Ω.findAbs? absId with
    | some A =>
      if A.absId == absId && decide (A.vals.Perm vals') && decide (Ω.UniqueAbsAt absId) then
        some (Ω.updateAbsVals absId vals')
      else none
    | none => none
  | .clearAbs absId =>
    match Ω.findAbs? absId with
    | some A =>
      if A.absId == absId && A.vals.isEmpty && decide (Ω.UniqueAbsAt absId) then
        some (Ω.removeAbs absId)
      else none
    | none => none
  | .pushEmptyAbs absId regions =>
    if !Ω.hasAbsId absId then
      some (Ω.pushAbs { absId := absId, regions := regions, vals := [] })
    else none
  | .substLoan ℓ_new ℓ_old =>
    if !Ω.hasLoan ℓ_new && Ω.validSubstLoanBool ℓ_old then
      some (Ω.substLoanFast ℓ_new ℓ_old)
    else none

/-- Execute a sequence of `StateRelStep`s. -/
def runStateRelSteps? (Ω : State) : List StateRelStep → Option State
  | [] => some Ω
  | s :: ss =>
    match runStateRelStep? Ω s with
    | some Ω₁ => runStateRelSteps? Ω₁ ss
    | none => none

/-! ## Unproved Search Oracle for `StateRel` (`solveStateRelSteps`) -/

/-- Apply `step` if `runStateRelStep? Ω step` succeeds; otherwise keep `(Ω, acc)`. -/
def emitStep (Ω : State) (acc : List StateRelStep) (step : StateRelStep) :
    State × List StateRelStep :=
  match runStateRelStep? Ω step with
  | some Ω' => (Ω', acc ++ [step])
  | none => (Ω, acc)

private def allocFreshSym (Ω : State) (σ₀ : SymId) (used : List SymId) (pref? : Option SymId) :
    SymId × SymId × List SymId :=
  withNat (max σ₀ (used.foldr (fun s acc => max (s + 1) acc) Ω.nextSym)) fun nextFresh =>
  match pref? with
  | some σ_t =>
    withNat σ_t fun σ_t' =>
    if !Ω.hasSym σ_t' && !used.contains σ_t' then (σ_t', σ₀, σ_t' :: used)
    else (nextFresh, Nat.succ nextFresh, nextFresh :: used)
  | none => (nextFresh, Nat.succ nextFresh, nextFresh :: used)

/-- Shared recursive synthesizer for `(v_keep, v_fresh)` satisfying `SharedReborrowVal Ω v_in v_keep v_fresh []`.
    When `keepInner = false`, nested `.loanShr ℓ u` matching `.loanShr ℓ_t u_t` (`ℓ = ℓ_t`) uses `loanShr_fresh`;
    when `keepInner = true`, all nested `.loanShr` wrappers stay in `v_keep` (`loanShr_keep`). -/
def synthSharedReborrowAux? (keepInner : Bool) (Ω : State) (v_in w_t : Val)
    (σ₀ : SymId) (used : List SymId) : Option (Val × Val × SymId × List SymId) :=
  match v_in, w_t, σ₀, used with
  | .loanShr ℓ u, .loanShr ℓ_t u_t, σ₀, used =>
    if !keepInner && ℓ == ℓ_t then
      (synthSharedReborrowAux? keepInner Ω u u_t σ₀ used).map fun (u_k, u_f, σ₁, used₁) =>
        (u_k, Val.loanShr ℓ u_f, σ₁, used₁)
    else
      (synthSharedReborrowAux? keepInner Ω u (Val.loanShr ℓ_t u_t) σ₀ used).map fun (u_k, v_f, σ₁, used₁) =>
        (Val.loanShr ℓ u_k, v_f, σ₁, used₁)
  | .loanShr ℓ u, w_t, σ₀, used =>
    (synthSharedReborrowAux? keepInner Ω u w_t σ₀ used).map fun (u_k, v_f, σ₁, used₁) =>
      (Val.loanShr ℓ u_k, v_f, σ₁, used₁)
  | .pair a b, .pair a_t b_t, σ₀, used =>
    match synthSharedReborrowAux? keepInner Ω a a_t σ₀ used with
    | some (a_k, a_f, σ₁, used₁) =>
      match synthSharedReborrowAux? keepInner Ω b b_t σ₁ used₁ with
      | some (b_k, b_f, σ₂, used₂) => some (Val.pair a_k b_k, Val.pair a_f b_f, σ₂, used₂)
      | none => none
    | none => none
  | .pair a b, w_t, σ₀, used =>
    if (Val.pair a b).isPlainVal then
      let σ_pref? := match w_t with | .sym σ_t _ => some σ_t | _ => none
      let (σ, σ₁, used₁) := allocFreshSym Ω σ₀ used σ_pref?
      if !Ω.hasSym σ && !used.contains σ then
        some (Val.pair a b, Val.sym σ (Val.pair a b).ty, σ₁, used₁)
      else none
    else
      match synthSharedReborrowAux? keepInner Ω a (Val.sym σ₀ a.ty) σ₀ used with
      | some (a_k, a_f, σ₁, used₁) =>
        match synthSharedReborrowAux? keepInner Ω b (Val.sym σ₁ b.ty) σ₁ used₁ with
        | some (b_k, b_f, σ₂, used₂) => some (Val.pair a_k b_k, Val.pair a_f b_f, σ₂, used₂)
        | none => none
      | none => none
  | .left u τ, .left u_t τ_t, σ₀, used =>
    if τ == τ_t then
      (synthSharedReborrowAux? keepInner Ω u u_t σ₀ used).map fun (u_k, u_f, σ₁, used₁) =>
        (Val.left u_k τ, Val.left u_f τ, σ₁, used₁)
    else none
  | .left u τ, w_t, σ₀, used =>
    if (Val.left u τ).isPlainVal then
      let σ_pref? := match w_t with | .sym σ_t _ => some σ_t | _ => none
      let (σ, σ₁, used₁) := allocFreshSym Ω σ₀ used σ_pref?
      if !Ω.hasSym σ && !used.contains σ then
        some (Val.left u τ, Val.sym σ (Val.left u τ).ty, σ₁, used₁)
      else none
    else
      (synthSharedReborrowAux? keepInner Ω u (Val.sym σ₀ u.ty) σ₀ used).map fun (u_k, u_f, σ₁, used₁) =>
        (Val.left u_k τ, Val.left u_f τ, σ₁, used₁)
  | .right u τ, .right u_t τ_t, σ₀, used =>
    if τ == τ_t then
      (synthSharedReborrowAux? keepInner Ω u u_t σ₀ used).map fun (u_k, u_f, σ₁, used₁) =>
        (Val.right u_k τ, Val.right u_f τ, σ₁, used₁)
    else none
  | .right u τ, w_t, σ₀, used =>
    if (Val.right u τ).isPlainVal then
      let σ_pref? := match w_t with | .sym σ_t _ => some σ_t | _ => none
      let (σ, σ₁, used₁) := allocFreshSym Ω σ₀ used σ_pref?
      if !Ω.hasSym σ && !used.contains σ then
        some (Val.right u τ, Val.sym σ (Val.right u τ).ty, σ₁, used₁)
      else none
    else
      (synthSharedReborrowAux? keepInner Ω u (Val.sym σ₀ u.ty) σ₀ used).map fun (u_k, u_f, σ₁, used₁) =>
        (Val.right u_k τ, Val.right u_f τ, σ₁, used₁)
  | .lit l, .lit l_t, σ₀, used =>
    if l == l_t then some (Val.lit l, Val.lit l, σ₀, used)
    else
      let (σ, σ₁, used₁) := allocFreshSym Ω σ₀ used none
      if !Ω.hasSym σ && !used.contains σ then
        some (Val.lit l, Val.sym σ (Val.lit l).ty, σ₁, used₁)
      else none
  | .borrowShr ℓ τ, .borrowShr ℓ_t τ_t, σ₀, used =>
    if ℓ == ℓ_t && τ == τ_t then some (Val.borrowShr ℓ τ, Val.borrowShr ℓ τ, σ₀, used)
    else none
  | v, w_t, σ₀, used =>
    if v.isPlainVal then
      let σ_pref? := match w_t with | .sym σ_t _ => some σ_t | _ => none
      let (σ, σ₁, used₁) := allocFreshSym Ω σ₀ used σ_pref?
      if !Ω.hasSym σ && !used.contains σ then
        some (v, Val.sym σ v.ty, σ₁, used₁)
      else none
    else none

/-- Synthesize `(v_keep, v_fresh)` from `(v_in, w_t)` satisfying `SharedReborrowVal Ω v_in v_keep v_fresh []`,
    using `loanShr_fresh` for nested loans matching `w_t` and `loanShr_keep` otherwise. -/
def synthSharedReborrowVal? (Ω : State) (v_in w_t : Val) (σ₀ : SymId) (used : List SymId) :
    Option (Val × Val × SymId × List SymId) :=
  synthSharedReborrowAux? Bool.false Ω v_in w_t σ₀ used

/-- Synthesize `(v_keep, v_fresh)` from `(v_in, w_t)` keeping all nested shared loans in `v_keep`
    (`loanShr_keep`), used by `reborrowSharedBorrow`. -/
def synthSharedReborrowKeepFresh? (Ω : State) (v_in w_t : Val) (σ₀ : SymId) (used : List SymId) :
    Option (Val × Val × SymId × List SymId) :=
  synthSharedReborrowAux? Bool.true Ω v_in w_t σ₀ used

/-- Enumerate relative holes inside `v` pointing directly to `.loanShr` nodes (strictly below `base` when called on subvalues). -/
private def valLoanShrHoles (base : Hole) : Val → List Hole
  | .loanShr _ w => base :: valLoanShrHoles (.step base .loanShr) w
  | .pair v₀ v₁ => valLoanShrHoles (.step base .fst) v₀ ++ valLoanShrHoles (.step base .snd) v₁
  | .left v _ => valLoanShrHoles (.step base .left) v
  | .right v _ => valLoanShrHoles (.step base .right) v
  | .borrowMut _ v => valLoanShrHoles (.step base .borrowMut) v
  | _ => []

/-- Enumerate environment holes (outside `Ω.abs`) pointing directly to `.borrowShr` or `.borrowRes` leaves. -/
private def valBorrowShrResHoles (base : Hole) : Val → List Hole
  | .borrowShr _ _ | .borrowRes _ _ => [base]
  | .loanShr _ w => valBorrowShrResHoles (.step base .loanShr) w
  | .pair v₀ v₁ => valBorrowShrResHoles (.step base .fst) v₀ ++ valBorrowShrResHoles (.step base .snd) v₁
  | .left v _ => valBorrowShrResHoles (.step base .left) v
  | .right v _ => valBorrowShrResHoles (.step base .right) v
  | .borrowMut _ v => valBorrowShrResHoles (.step base .borrowMut) v
  | _ => []

private def envBorrowShrResHoles (Ω : State) : List Hole :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).flatMap fun (id, v) =>
    if v.hasNoBorrows then [] else valBorrowShrResHoles (.id id) v

/-- If `ℓ_t` is currently held as an unborrowed `loan^s` inside a region abstraction of `Ω`,
    end that abstraction loan (and clear its plain payload) so `ℓ_t` becomes fresh for reborrowing. -/
private def freeUnusedAbsLoan (Ω : State) (acc : List StateRelStep) (ℓ_t : Loan) :
    State × List StateRelStep :=
  if Ω.hasLoan ℓ_t && !Ω.hasBorrowShrRes ℓ_t then
    match Ω.findSharedLoanHole? ℓ_t with
    | some h_abs =>
      if h_abs.insideAbs then
        let (Ω₁, acc₁) := emitStep Ω acc (.absEndSharedLoan h_abs)
        match h_abs with
        | .abs absId idx => emitStep Ω₁ acc₁ (.absClearValue absId idx)
        | _ => (Ω₁, acc₁)
      else (Ω, acc)
    | none => (Ω, acc)
  else (Ω, acc)

/-- Recursively emit `.toSym`, `.reborrowMutBorAbs`, `.reborrowMutLoanAbs`, `.freshMutLoanAbs`,
    `.freshSharedLoan`, `.reborrowSharedLoan`, `.reborrowSharedBorrow`, or `.substLoan` steps
    to align `v` at `base` with `v_t`. -/
def alignValAtHoleSteps (Ω_target : State) :
    Nat → State → List StateRelStep → Hole → Val → Val → State × List StateRelStep
  | 0, Ω, acc, _, _, _ => (Ω, acc)
  | _ + 1, Ω, acc, base, v, .sym σ_t τ =>
    withNat σ_t fun σ_t =>
    if v == .sym σ_t τ then (Ω, acc)
    else if v.isPlainVal then
      if !Ω.hasSym σ_t then
        emitStep Ω acc (.toSym base σ_t τ)
      else
        withNat (max Ω.nextSym Ω_target.nextSym) fun σ_fresh =>
        emitStep Ω acc (.toSym base σ_fresh τ)
    else (Ω, acc)
  | _ + 1, Ω, acc, base, v, .loanMut ℓ_t τ_t =>
    withNat ℓ_t fun ℓ_t =>
    match v with
    | .loanMut ℓ _ =>
      withNat ℓ fun ℓ =>
      if ℓ == ℓ_t then (Ω, acc)
      else if !Ω.hasLoan ℓ_t && Ω.validSubstLoanBool ℓ &&
              (Ω.abs.any (fun B => B.vals.contains (.borrowMut ℓ (.ignored τ_t))) ==
               Ω_target.abs.any (fun B => B.vals.contains (.borrowMut ℓ_t (.ignored τ_t)))) then
        emitStep Ω acc (.substLoan ℓ_t ℓ)
      else
        withNat Ω.nextAbsId fun nextId =>
        emitStep Ω acc (.reborrowMutLoanAbs base ℓ_t nextId [])
    | _ =>
      if v.hasNoLoansOrBorrows && v.hasNoBorrowsOrBot then
        withNat Ω.nextAbsId fun nextId =>
        emitStep Ω acc (.freshMutLoanAbs base ℓ_t nextId [])
      else (Ω, acc)
  | fuel + 1, Ω, acc, base, .borrowMut ℓ v, .borrowMut ℓ_t v_t =>
    withNat ℓ fun ℓ =>
    withNat ℓ_t fun ℓ_t =>
    let (Ω₁, acc₁) := alignValAtHoleSteps Ω_target fuel Ω acc (.step base .borrowMut) v v_t
    if ℓ == ℓ_t then (Ω₁, acc₁)
    else if !Ω_target.hasLoan ℓ && !Ω₁.hasLoan ℓ_t && Ω₁.validSubstLoanBool ℓ &&
            (Ω₁.abs.any (fun B => B.vals.contains (.loanMut ℓ v_t.ty)) ==
             Ω_target.abs.any (fun B => B.vals.contains (.loanMut ℓ_t v_t.ty))) then
      emitStep Ω₁ acc₁ (.substLoan ℓ_t ℓ)
    else
      withNat Ω₁.nextAbsId fun nextId =>
      emitStep Ω₁ acc₁ (.reborrowMutBorAbs base ℓ_t nextId [])
  | fuel + 1, Ω, acc, base, .borrowShr ℓ_sub _, .borrowShr ℓ_t _ =>
    withNat ℓ_sub fun ℓ_sub =>
    withNat ℓ_t fun ℓ_t =>
    if ℓ_sub == ℓ_t then
      match Ω.findSharedLoanHole? ℓ_sub, Ω_target.findSharedLoanHole? ℓ_t with
      | some h_loan, some h_t_loan =>
        match Ω.lookup h_loan, Ω_target.lookup h_t_loan with
        | some (.loanShr _ v_shr), some (.loanShr _ v_t_shr) =>
          alignValAtHoleSteps Ω_target fuel Ω acc (.step h_loan .loanShr) v_shr v_t_shr
        | _, _ => (Ω, acc)
      | _, _ => (Ω, acc)
    else if !Ω_target.hasLoan ℓ_sub && !Ω.hasLoan ℓ_t && Ω.validSubstLoanBool ℓ_sub then
      let (Ω₁, acc₁) :=
        match Ω.findSharedLoanHole? ℓ_sub, Ω_target.findSharedLoanHole? ℓ_t with
        | some h_loan, some h_t_loan =>
          match Ω.lookup h_loan, Ω_target.lookup h_t_loan with
          | some (.loanShr _ v_shr), some (.loanShr _ v_t_shr) =>
            alignValAtHoleSteps Ω_target fuel Ω acc (.step h_loan .loanShr) v_shr v_t_shr
          | _, _ => (Ω, acc)
        | _, _ => (Ω, acc)
      emitStep Ω₁ acc₁ (.substLoan ℓ_t ℓ_sub)
    else
      let (Ω₀, acc₀) := freeUnusedAbsLoan Ω acc ℓ_t
      match Ω₀.findSharedLoanHole? ℓ_sub with
      | some h_loan =>
        match Ω₀.lookup h_loan with
        | some (.loanShr _ v_loan) =>
          let w_t :=
            match Ω_target.findSharedLoanHole? ℓ_t with
            | some h_t_loan =>
              match Ω_target.lookup h_t_loan with
              | some (.loanShr _ w_t') => w_t'
              | _ => v_loan.stripLoansShr
            | none => v_loan.stripLoansShr
          withNat (max Ω₀.nextSym Ω_target.nextSym) fun σ₀ =>
          match synthSharedReborrowKeepFresh? Ω₀ v_loan w_t σ₀ [] with
          | some (v_keep, v_fresh, _) =>
            let rewHoles :=
              let hs := (envBorrowShrResHoles Ω₀).filter fun h =>
                match Ω₀.lookup h, Ω_target.lookup h with
                | some (.borrowShr ℓ' _), some (.borrowShr ℓ'' _) => ℓ' == ℓ_sub && ℓ'' == ℓ_t
                | _, _ => Bool.false
              if hs.contains base then hs else base :: hs
            withNat Ω₀.nextAbsId fun nextId =>
            withNat ℓ_t fun ℓ_t' =>
            emitStep Ω₀ acc₀ (.reborrowSharedBorrow h_loan ℓ_t' v_keep v_fresh rewHoles [] nextId [])
          | none => (Ω₀, acc₀)
        | _ => (Ω₀, acc₀)
      | none => (Ω₀, acc₀)
  | fuel + 1, Ω, acc, base, .pair v₀ v₁, .pair w₀ w₁ =>
    let (Ω₁, acc₁) := alignValAtHoleSteps Ω_target fuel Ω acc (.step base .fst) v₀ w₀
    alignValAtHoleSteps Ω_target fuel Ω₁ acc₁ (.step base .snd) v₁ w₁
  | fuel + 1, Ω, acc, base, .left v _, .left w _ =>
    alignValAtHoleSteps Ω_target fuel Ω acc (.step base .left) v w
  | fuel + 1, Ω, acc, base, .right v _, .right w _ =>
    alignValAtHoleSteps Ω_target fuel Ω acc (.step base .right) v w
  | fuel + 1, Ω, acc, base, v, .loanShr ℓ_t w_t =>
    match v with
    | .loanShr ℓ v_in =>
      if ℓ == ℓ_t then
        alignValAtHoleSteps Ω_target fuel Ω acc (.step base .loanShr) v_in w_t
      else if Ω_target.abs.any (fun B => B.containsBorrowShrRes ℓ_t) then
        withNat (max Ω.nextSym Ω_target.nextSym) fun σ₀ =>
        match synthSharedReborrowVal? Ω v_in w_t σ₀ [] with
        | some (v_keep, v_fresh, _) =>
          let rewHoles := (envBorrowShrResHoles Ω).filter fun h =>
            match Ω.lookup h, Ω_target.lookup h with
            | some (.borrowShr ℓ' _), some (.borrowShr ℓ'' _) => ℓ' == ℓ && ℓ'' == ℓ_t
            | some (.borrowRes ℓ' _), some (.borrowRes ℓ'' _) => ℓ' == ℓ && ℓ'' == ℓ_t
            | _, _ => Bool.false
          withNat Ω.nextAbsId fun nextId =>
          withNat ℓ_t fun ℓ_t' =>
          let step := StateRelStep.reborrowSharedLoan base ℓ_t' v_keep v_fresh rewHoles [] nextId []
          match runStateRelStep? Ω step with
          | some Ω' => (Ω', acc ++ [step])
          | none =>
            let step0 := StateRelStep.reborrowSharedLoan base ℓ_t' v_keep v_fresh [] [] nextId []
            emitStep Ω acc step0
        | none => (Ω, acc)
      else
        let (Ω₁, acc₁) := alignValAtHoleSteps Ω_target fuel Ω acc (.step base .loanShr) v_in w_t
        withNat ℓ_t fun ℓ_t' =>
        withNat ℓ fun ℓ' =>
        emitStep Ω₁ acc₁ (.substLoan ℓ_t' ℓ')
    | _ =>
      if !v.isLoanShr && v.canTakeImmBor && !base.isStepLoanShr &&
         !base.insideSharedValue && !base.insideAbs && base.hasLLBCAddr &&
         decide (base.UniqueAbsIn Ω) then
        if Ω_target.abs.any (fun B => B.containsBorrowShrRes ℓ_t) then
          let candLoan? := Ω_target.abs.findSome? fun B =>
            if B.containsBorrowShrRes ℓ_t then
              B.vals.findSome? fun w =>
                match w with
                | .loanShr ℓ_c _ => if ℓ_c != ℓ_t && !Ω.hasLoan ℓ_c then some ℓ_c else none
                | _ => none
            else none
          withNat (candLoan?.getD (max Ω.nextLoan Ω_target.nextLoan)) fun ℓ_mid =>
          let (Ω₁, acc₁) := emitStep Ω acc (.freshSharedLoan base ℓ_mid)
          match Ω₁.lookup base with
          | some (.loanShr ℓ' v') =>
            if ℓ' == ℓ_mid then
              alignValAtHoleSteps Ω_target fuel Ω₁ acc₁ base (.loanShr ℓ' v') (.loanShr ℓ_t w_t)
            else (Ω₁, acc₁)
          | _ => (Ω₁, acc₁)
        else
          let (Ω₁, acc₁) := alignValAtHoleSteps Ω_target fuel Ω acc base v w_t
          withNat ℓ_t fun ℓ_t' =>
          emitStep Ω₁ acc₁ (.freshSharedLoan base ℓ_t')
      else (Ω, acc)
  | _, Ω, acc, _, _, _ => (Ω, acc)

/-- Try running `step` on `Ω`, returning `some (step, Ω')` if it succeeds. -/
def tryStep? (Ω : State) (step : StateRelStep) : Option (StateRelStep × State) :=
  (runStateRelStep? Ω step).map (fun Ω' => (step, Ω'))

/-- Count total occurrences of `.borrowShr ℓ _` across top-level values of `absList`. -/
private def countAbsBorrowShr (absList : List RegionAbs) (ℓ : Loan) : Nat :=
  absList.foldl (fun acc A =>
    acc + (A.vals.filter (fun w => match w with | .borrowShr ℓ' _ => ℓ' == ℓ | _ => Bool.false)).length) 0

/-- Find one simplification or merge step for region abstractions in `Ω` relative to `Ω_target`. -/
def pickOneAbsRelStep? (Ω Ω_target : State) : Option (StateRelStep × State) :=
  let deconstructStep? := Ω.abs.findSome? fun (A : RegionAbs) =>
    (List.range A.vals.length).findSome? fun idx =>
      match (A.vals[idx]? : Option Val) with
      | some (.pair v₀ v₁) =>
        if v₀.hasNoBorrows && v₁.hasNoBorrows then
          tryStep? Ω (.absDeconstructPair A.absId idx)
        else none
      | some (.left v _) | some (.right v _) =>
        if v.hasNoBorrows then
          tryStep? Ω (.absDeconstructSum A.absId idx)
        else none
      | some (.loanShr ℓ _) =>
        if !Ω.hasBorrowShrRes ℓ && (!Ω_target.hasLoanShr ℓ || Ω_target.hasBorrowShrRes ℓ) then
          tryStep? Ω (.absEndSharedLoan (.abs A.absId idx))
        else none
      | some v =>
        if v.hasNoLoansOrBorrows &&
           !(Ω_target.abs.any (fun B => B.vals.contains v)) then
          tryStep? Ω (.absClearValue A.absId idx)
        else none
      | none => none
  deconstructStep?.orElse fun _ =>
  let nestedEndShrLoanStep? := Ω.abs.findSome? fun (A : RegionAbs) =>
    (List.range A.vals.length).findSome? fun idx =>
      match (A.vals[idx]? : Option Val) with
      | some v =>
        if v.allLoansShr.isEmpty then none
        else
          (valLoanShrHoles (.abs A.absId idx) v).findSome? fun h =>
            match Ω.lookup h with
            | some (.loanShr ℓ _) =>
              if !Ω.hasBorrowShrRes ℓ && (!Ω_target.hasLoanShr ℓ || Ω_target.hasBorrowShrRes ℓ) then
                tryStep? Ω (.absEndSharedLoan h)
              else none
            | _ => none
      | none => none
  nestedEndShrLoanStep?.orElse fun _ =>
  let dedupShrBorStep? := Ω.abs.findSome? fun A =>
    A.vals.findSome? fun v =>
      match v with
      | .borrowShr ℓ τ =>
        let cnt := A.vals.count (.borrowShr ℓ τ)
        let targetCnt := match Ω_target.abs.find? (fun B => B.regions == A.regions) with
          | some B => B.vals.count (.borrowShr ℓ τ)
          | none => 1
        if cnt > 1 && cnt > targetCnt then
          match Ω.findSharedLoanHole? ℓ with
          | some h_loan =>
            match (List.range A.vals.length).findSome? (fun idx =>
              tryStep? Ω (.absEndDupSharedBorrow A.absId idx h_loan)) with
            | some res => some res
            | none =>
              let rest := (A.vals.erase (.borrowShr ℓ τ)).erase (.borrowShr ℓ τ)
              tryStep? Ω (.absPerm A.absId (.borrowShr ℓ τ :: .borrowShr ℓ τ :: rest))
          | none => none
        else none
      | _ => none
  dedupShrBorStep?.orElse fun _ =>
  let cancelStep? := Ω.abs.findSome? fun A₀ =>
    Ω.abs.findSome? fun A₁ =>
      if A₀.absId == A₁.absId then none
      else
        A₀.vals.findSome? fun v₀ =>
          match v₀ with
          | .loanMut ℓ τ =>
            if A₁.vals.contains (.borrowMut ℓ (.ignored τ)) then
              let newId := if A₀.regions.isEmpty && !A₁.regions.isEmpty then A₁.absId else A₀.absId
              (tryStep? Ω (.mergeMutCancel A₀.absId A₁.absId newId ℓ τ)).orElse fun _ =>
                withNat Ω.nextAbsId fun nextId =>
                tryStep? Ω (.mergeMutCancel A₀.absId A₁.absId nextId ℓ τ)
            else none
          | .loanShr ℓ _ =>
            if A₁.vals.any (fun w => match w with | .borrowShr ℓ' _ => ℓ' == ℓ | _ => Bool.false) then
              let newId := if A₀.regions.isEmpty && !A₁.regions.isEmpty then A₁.absId else A₀.absId
              (tryStep? Ω (.mergeShrCancel A₀.absId A₁.absId newId ℓ)).orElse fun _ =>
                withNat Ω.nextAbsId fun nextId =>
                tryStep? Ω (.mergeShrCancel A₀.absId A₁.absId nextId ℓ)
            else none
          | _ => none
  cancelStep?.orElse fun _ =>
  let clearEmptyStep? := Ω.abs.findSome? fun A =>
    if A.vals.isEmpty &&
       !(Ω_target.abs.any (fun B => B.absId == A.absId && B.vals.isEmpty)) &&
       !(!A.regions.isEmpty && Ω_target.abs.any (fun B => B.regions == A.regions) &&
         (Ω.abs.filter (fun A' => A'.regions == A.regions)).length == 1) then
      tryStep? Ω (.clearAbs A.absId)
    else none
  clearEmptyStep?.orElse fun _ =>
  let alignAbsLoanShrStep? := Ω.abs.findSome? fun (A : RegionAbs) =>
    (List.range A.vals.length).findSome? fun idx =>
      match (A.vals[idx]? : Option Val) with
      | some (.loanShr ℓ w) =>
        let matchSame? := Ω_target.abs.findSome? fun B =>
          if B.regions == A.regions || A.regions.isEmpty then
            match findLoanShrVal? ℓ B.vals with
            | some w_t => if w != w_t then some w_t else none
            | none => none
          else none
        match matchSame? with
        | some (.sym σ_t τ_t) =>
          if w.isPlainVal && (!w.isSym || !Ω.hasSym σ_t) then
            withNat (if !Ω.hasSym σ_t then σ_t else max Ω.nextSym Ω_target.nextSym) fun σ =>
            tryStep? Ω (.toSym (.step (.abs A.absId idx) .loanShr) σ τ_t)
          else none
        | some w_t =>
          let steps := (alignValAtHoleSteps Ω_target 4 Ω [] (.step (.abs A.absId idx) .loanShr) w w_t).2
          match steps with
          | step :: _ => tryStep? Ω step
          | [] => none
        | none =>
          if !Ω_target.hasLoan ℓ && Ω.validSubstLoanBool ℓ then
            Ω_target.abs.findSome? fun B =>
              if B.regions == A.regions && A.vals.any (fun v => B.vals.contains v) then
                B.vals.findSome? fun v_t =>
                  match v_t with
                  | .loanShr ℓ_t _ =>
                    if !Ω.hasLoan ℓ_t then
                      withNat ℓ_t fun ℓ_t' =>
                      withNat ℓ fun ℓ' =>
                      tryStep? Ω (.substLoan ℓ_t' ℓ')
                    else none
                  | _ => none
              else none
          else none
      | _ => none
  alignAbsLoanShrStep?.orElse fun _ =>
  let introMissingShrBorStep? := Ω_target.abs.findSome? fun B =>
    B.vals.findSome? fun v_t =>
      match v_t with
      | .borrowShr ℓ _ =>
        if countAbsBorrowShr Ω.abs ℓ < countAbsBorrowShr Ω_target.abs ℓ then
          match Ω.findSharedLoanHole? ℓ with
          | some h_loan =>
            match Ω.lookup h_loan with
            | some (.loanShr _ v_loan) =>
              withNat (max Ω.nextSym Ω_target.nextSym) fun σ₀ =>
              match synthSharedReborrowKeepFresh? Ω v_loan v_loan.stripLoansShr σ₀ [] with
              | some (v_keep, v_fresh, _) =>
                withNat (max Ω.nextLoan Ω_target.nextLoan) fun ℓ_fresh =>
                withNat Ω.nextAbsId fun nextId =>
                tryStep? Ω (.reborrowSharedBorrow h_loan ℓ_fresh v_keep v_fresh [] [] nextId [])
              | none => none
            | _ => none
          | none => none
        else none
      | _ => none
  introMissingShrBorStep?.orElse fun _ =>
  let introMissingRegionAbsStep? := Ω_target.abs.findSome? fun B =>
    if !B.regions.isEmpty && !(Ω.abs.any (fun A => A.regions == B.regions)) then
      (tryStep? Ω (.pushEmptyAbs B.absId B.regions)).orElse fun _ =>
        withNat Ω.nextAbsId fun nextId =>
        tryStep? Ω (.pushEmptyAbs nextId B.regions)
    else none
  introMissingRegionAbsStep?.orElse fun _ =>
  let unionSameRegionStep? := Ω.abs.findSome? fun A₀ =>
    Ω.abs.findSome? fun A₁ =>
      if A₀.absId == A₁.absId then none
      else
        let sameTarget := Ω_target.abs.find? fun B =>
          (!A₀.regions.isEmpty && A₀.regions == B.regions && A₁.regions.isEmpty &&
           A₁.vals.all (fun v => B.vals.contains v)) ||
          (!A₀.regions.isEmpty && A₀.regions == B.regions && A₁.regions == B.regions) ||
          (A₀.regions.isEmpty && A₁.regions.isEmpty && B.regions.isEmpty &&
           (A₀.absId == B.absId ||
            (A₀.vals.all (fun v => B.vals.contains v) && A₁.vals.all (fun v => B.vals.contains v))))
        match sameTarget with
        | some B =>
          (tryStep? Ω (.mergeUnion A₀.absId A₁.absId B.absId)).orElse fun _ =>
            (tryStep? Ω (.mergeUnion A₀.absId A₁.absId A₀.absId)).orElse fun _ =>
              withNat Ω.nextAbsId fun nextId =>
              tryStep? Ω (.mergeUnion A₀.absId A₁.absId nextId)
        | none => none
  unionSameRegionStep?.orElse fun _ =>
  let permStep? := Ω.abs.findSome? fun A =>
    match Ω_target.findAbs? A.absId with
    | some B =>
      if A.vals != B.vals then
        match (List.range A.vals.length).find? (fun k => A.vals.drop k ++ A.vals.take k == B.vals) with
        | some k =>
          tryStep? Ω (.absCommAppend A.absId k)
        | none =>
          if A.vals.length == B.vals.length && (A.vals.diff B.vals).isEmpty && (B.vals.diff A.vals).isEmpty then
            tryStep? Ω (.absPerm A.absId B.vals)
          else none
      else none
    | none => none
  permStep?.orElse fun _ =>
  -- Re-introduce empty target abstractions missing from `Ω` (e.g. an empty signature abstraction
  -- cleared by a branch join).
  Ω_target.abs.findSome? fun B =>
    if B.vals.isEmpty && !Ω.hasAbsId B.absId then
      tryStep? Ω (.pushEmptyAbs B.absId B.regions)
    else none

/-- Iteratively simplify, cancel, merge, and permute region abstractions in `Ω` towards `Ω_target`. -/
def simplifyAbsSteps (Ω_target : State) : Nat → State → List StateRelStep → State × List StateRelStep
  | 0, Ω, acc => (Ω, acc)
  | f + 1, Ω, acc =>
    if Ω.abs == Ω_target.abs then (Ω, acc)
    else
      match pickOneAbsRelStep? Ω Ω_target with
      | some (step, Ω') => simplifyAbsSteps Ω_target f Ω' (acc ++ [step])
      | none => (Ω, acc)

/-- Automatically synthesize a sequence of `StateRelStep`s transforming `Ω₀` into `Ω_target`. -/
def solveStateRelSteps (Ω₀ Ω_target : State) (fuel : Nat := 16) : List StateRelStep :=
  let targetVars := Iris.Std.FiniteMap.toList (M := StateF) Ω_target.env
  let plainBotVars : List (Var × Ty) :=
    targetVars.filterMap fun (id, v_t) =>
      match id, v_t with
      | .var x, .bot τ =>
        match Ω₀ (.var x) with
        | some v => if v != .bot τ && v.hasNoLoansOrBorrows then some (x, τ) else none
        | none => none
      | _, _ => none
  let borrowBotVars : List (Var × Ty) :=
    targetVars.filterMap fun (id, v_t) =>
      match id, v_t with
      | .var x, .bot τ =>
        match Ω₀ (.var x) with
        | some v => if v != .bot τ && !v.hasNoLoansOrBorrows then some (x, τ) else none
        | none => none
      | _, _ => none
  let borrowAnons : List Unnamed :=
    Ω₀.allUnnamed.filter fun u =>
      match Ω₀ (.unnamed u) with
      | some v => !v.hasNoLoansOrBorrows
      | none => Bool.false
  let liveTargetVars : List (Var × Val) :=
    targetVars.filterMap fun (id, v_t) =>
      match id, v_t with
      | .var _, .bot _ => none
      | .var x, _ => some (x, v_t)
      | .unnamed _, _ => none
  -- Fast path for borrow-free states (e.g. `main` or functions with plain parameters & return):
  if borrowBotVars.isEmpty && borrowAnons.isEmpty && Ω₀.abs == Ω_target.abs &&
     liveTargetVars.all (fun (x, v_t) =>
       match v_t, Ω₀ (.var x) with
       | .sym _ _, some v => v.isPlainVal
       | _, some v => v == v_t
       | _, none => Bool.false) then
    let symSteps := liveTargetVars.filterMap fun (x, v_t) =>
      match v_t, Ω₀ (.var x) with
      | .sym σ_t τ, some v => if v == .sym σ_t τ then none else some (StateRelStep.toSym (.id (.var x)) σ_t τ)
      | _, _ => none
    (if Ω₀.allUnnamed.isEmpty then [] else [StateRelStep.eraseAllAnons]) ++
    (if plainBotVars.isEmpty then [] else [StateRelStep.clearVars plainBotVars]) ++
    symSteps
  else
    -- Stage 1: convert borrow-carrying anons and `.bot`-target borrow variables into abstractions
    let (Ω₁, acc₁) :=
      borrowAnons.foldl (fun (Ω, acc) u =>
        emitStep Ω acc (.anonToAbs u [])) (Ω₀, [])
    let (Ω₂, acc₂) :=
      borrowBotVars.foldl (fun (Ω, acc) (x, τ) =>
        withNat Ω.nextUnnamed fun u =>
        let (Ω', acc') := emitStep Ω acc (.moveVarToAnon x τ u)
        emitStep Ω' acc' (.anonToAbs u [])) (Ω₁, acc₁)
    -- Stage 2: batch-erase remaining plain anons and batch-clear plain `.bot`-target variables
    let (Ω₂', acc₂') :=
      if Ω₂.allUnnamed.isEmpty then (Ω₂, acc₂)
      else emitStep Ω₂ acc₂ .eraseAllAnons
    let (Ω₂'', acc₂'') :=
      if plainBotVars.isEmpty then (Ω₂', acc₂')
      else emitStep Ω₂' acc₂' (.clearVars plainBotVars)
    -- Stage 3: first abstraction simplification & cancellation pass (frees loop/param loans)
    let (Ω₃, acc₃) := simplifyAbsSteps Ω_target fuel Ω₂'' acc₂''
    -- Stage 4: align live (non-.bot) variables in `Ω_target` (two passes to resolve symbol cycles)
    let alignLive (s : State × List StateRelStep) : State × List StateRelStep :=
      liveTargetVars.foldl (fun (Ω, acc) (x, v_t) =>
        match Ω (.var x) with
        | some v => alignValAtHoleSteps Ω_target 6 Ω acc (.id (.var x)) v v_t
        | none => (Ω, acc)) s
    let (Ω₄, acc₄) := alignLive (alignLive (Ω₃, acc₃))
    -- Stage 5: second abstraction simplification, cancellation & permutation pass
    let (Ω₅, acc₅) := simplifyAbsSteps Ω_target fuel Ω₄ acc₄
    if Ω₅.abs == Ω_target.abs then acc₅ else
    -- Stage 6: align regionless loop abstraction IDs and abstraction list order with `Ω_target.abs`
    let (Ω₆, acc₆) :=
      Ω_target.abs.foldl (fun (Ω, acc) B =>
        match Ω.findAbs? B.absId with
        | some _ => (Ω, acc)
        | none =>
          match Ω.abs.find? (fun A => A.regions == B.regions && !(Ω_target.abs.any (fun B' => B'.absId == A.absId)) &&
                  A.vals.length == B.vals.length && (A.vals.diff B.vals).isEmpty && (B.vals.diff A.vals).isEmpty) with
          | some A =>
            let (Ω', acc') := emitStep Ω acc (.pushEmptyAbs B.absId [])
            emitStep Ω' acc' (.mergeUnion A.absId B.absId B.absId)
          | none => (Ω, acc)) (Ω₅, acc₅)
    let (Ω₇, acc₇) :=
      if Ω₆.abs.map RegionAbs.absId != Ω_target.abs.map RegionAbs.absId then
        Ω_target.abs.foldl (fun (Ω, acc) B =>
          withNat Ω.nextAbsId fun tmpId =>
          let (Ω', acc') := emitStep Ω acc (.pushEmptyAbs tmpId [])
          emitStep Ω' acc' (.mergeUnion B.absId tmpId B.absId)) (Ω₆, acc₆)
      else (Ω₆, acc₆)
    let (_, acc₈) := simplifyAbsSteps Ω_target 6 Ω₇ acc₇
    acc₈



end LeanDev.LLBCSharp
