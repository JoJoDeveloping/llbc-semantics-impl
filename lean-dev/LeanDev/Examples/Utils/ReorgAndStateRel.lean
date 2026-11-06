import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.LLBCSharp.Basic.Simulation
import LeanDev.LLBCSharp.Join.Collapse

namespace LeanDev.LLBCSharp


/-! ## Computable Symbolic Execution, Reorganization, and `BorrowChecks` Verification Helpers -/

/-- Force evaluation of `n : Nat` to a kernel literal before passing it to `k` during `whnf`
    reduction, preventing large `State` terms inside `State.nextLoan`, `State.nextSym`,
    `State.nextUnnamed`, or `State.nextAbsId` from being captured as unevaluated thunks inside
    constructor arguments. -/
def withNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

@[simp] theorem withNat_eq {α : Type} (n : Nat) (k : Nat → α) :
    withNat n k = k n := by
  cases n <;> rfl

/-- Auxiliary helper for `copyVal?` threading a monotonically increasing fresh `SymId` counter. -/
def copyValAux? (Ω : State) (σ' : SymId) : Val → Option (Val × SymId)
  | .lit l => some (.lit l, σ')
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
    if !Ω.hasSym σ' then some (.sym σ' τ, σ' + 1) else none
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
    rename_i hfresh
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨.sym (Or.inr rfl) (State.freshSym_of_hasSym_false (by simpa using hfresh)),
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
  | .lit _ | .bot _ | .sym _ _ | .ignored _ => 0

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
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => 0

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
      match evalOp? Ω₁ (max (σ' + 1) Ω₁.nextSym) op₁ with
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
    simp only [evalOp?] at h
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
      let σ_res := max (σ' + 1) Ω₁.nextSym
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
      let σ₁ := max (σ' + 1) Ω₁.nextSym
      match evalOp? Ω₁ σ₁ o₁ with
      | some (v₁, Ω₂) =>
        let σ₂ := max (σ₁ + 1) Ω₂.nextSym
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
    simp only [evalRval?] at h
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
    simp only [evalRval?] at h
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

/-! ## Computable State Reorganization (`ReorgStep`, `runReorgSteps?`) -/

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

/-- Computable `Reorg.endMutBorrow` given explicit holes `h_loan` and `h_borrow`. -/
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

theorem reorg_of_reorgEndMutHole? {Ω Ω' : State} {h_loan h_borrow : Hole}
    (h : reorgEndMutHole? Ω h_loan h_borrow = some Ω' := by decide) : Reorg .llbcSharp Ω Ω' := by
  simp only [reorgEndMutHole?] at h
  split at h <;> try contradiction
  rename_i ℓ τ ℓ' v hloan hbor
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨rfl, hnotBor⟩, hnotAbs⟩, hvalid⟩, hsz⟩, hplain⟩, huniq⟩, hty⟩
  split at h <;> try contradiction
  rename_i Ω₁ hupd₁
  refine .endMutBorrow hloan hbor hnotBor hnotAbs hvalid hupd₁ h hsz ?_ huniq hty
  intro hins
  rcases hplain with hnot | hp
  · rw [hnot] at hins; contradiction
  · exact hp

/-- Computable `Reorg.endSharedReservedBorrow` given explicit holes `h` and `h_loan`. -/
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

theorem reorg_of_reorgEndShrBorHole? {Ω Ω' : State} {h h_loan : Hole}
    (hr : reorgEndShrBorHole? Ω h h_loan = some Ω' := by decide) : Reorg .llbcSharp Ω Ω' := by
  simp only [reorgEndShrBorHole?] at hr
  split at hr <;> try contradiction
  · rename_i ℓ τ_b ℓ' v' hbor hloan
    split at hr <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    rcases hcond with ⟨⟨rfl, hnotBor⟩, hnotAbs⟩
    exact .endSharedReservedBorrow hbor ⟨τ_b, Or.inl rfl⟩ hnotBor hnotAbs hloan hr
  · rename_i ℓ τ_b ℓ' v' hbor hloan
    split at hr <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    rcases hcond with ⟨⟨rfl, hnotBor⟩, hnotAbs⟩
    exact .endSharedReservedBorrow hbor ⟨τ_b, Or.inr rfl⟩ hnotBor hnotAbs hloan hr

/-- Computable `Reorg.activateReserved` given explicit holes `h_loan` and `h_borrow`. -/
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

theorem reorg_of_reorgActivateReservedHole? {Ω Ω' : State} {h_loan h_borrow : Hole}
    (hr : reorgActivateReservedHole? Ω h_loan h_borrow = some Ω' := by decide) :
    Reorg .llbcSharp Ω Ω' := by
  simp only [reorgActivateReservedHole?] at hr
  split at hr <;> try contradiction
  rename_i ℓ v ℓ' τ_b hloan hbor
  split at hr <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨rfl, hloanNotAbs⟩, hborNotAbs⟩, hvalid⟩, hnotInShr⟩
  split at hr <;> try contradiction
  rename_i Ω₁ hclear₁
  split at hr <;> try contradiction
  rename_i Ω₂ hclear₂
  split at hr <;> try contradiction
  rename_i hfresh
  simp only [Bool.not_eq_true'] at hfresh
  split at hr <;> try contradiction
  rename_i Ω₃ hupd₁
  exact .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
    hclear₁ hclear₂ (State.freshLoan_of_hasLoan_false hfresh) hupd₁ hr v.sizeof_ty.symm
    (eqUpToRegions_stateValTy_of_ty_eq Ω rfl)

/-- Computable `Reorg.endSharedLoan` given explicit hole `h_loan`. -/
def reorgEndShrLoanHole? (Ω : State) (h_loan : Hole) : Option State :=
  match Ω.lookup h_loan with
  | some (.loanShr ℓ v) =>
    if !Ω.hasBorrowShrRes ℓ && decide (h_loan.UniqueAbsIn Ω) then
      match Ω.update h_loan v with
      | some Ω' => if !h_loan.insideAbs || !Ω'.hasLoan ℓ then some Ω' else none
      | none => none
    else none
  | _ => none

theorem reorg_of_reorgEndShrLoanHole? {Ω Ω' : State} {h_loan : Hole}
    (hr : reorgEndShrLoanHole? Ω h_loan = some Ω' := by decide) : Reorg .llbcSharp Ω Ω' := by
  simp only [reorgEndShrLoanHole?] at hr
  split at hr <;> try contradiction
  rename_i ℓ v hloan
  split at hr <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨hnoBor, huniq⟩
  split at hr <;> try contradiction
  rename_i Ω₁ hupd
  split at hr <;> try contradiction
  rename_i hfres
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hfres
  injection hr with hEq; subst hEq
  refine .endSharedLoan hloan (State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hnoBor) hupd ?_ huniq
  intro hins
  rcases hfres with hnot | hf
  · rw [hnot] at hins; contradiction
  · exact State.freshLoan_of_hasLoan_false hf

/-- Computable `ReleaseAbsVals` for `Reorg.endAbstraction`. -/
def releaseAbsVals? (Ω : State) : List Val → Option State
  | [] => some Ω
  | v :: vs =>
    if v.hasNoLoansOrBorrows then
      releaseAbsVals? Ω vs
    else match v with
    | .borrowShr ℓ τ =>
      let u := Ω.nextUnnamed
      if (Ω (.unnamed u)).isNone then
        releaseAbsVals? (Ω.set (.unnamed u) (.borrowShr ℓ τ)) vs
      else none
    | .borrowMut ℓ v' =>
      let u := Ω.nextUnnamed
      let σ := Ω.nextSym
      if v'.isPlainOrIgnored && (Ω (.unnamed u)).isNone && !Ω.hasSym σ then
        releaseAbsVals? (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ v'.ty))) vs
      else none
    | _ => none

theorem releaseAbsVals_of_releaseAbsVals? {Ω Ω' : State} {vals : List Val}
    (h : releaseAbsVals? Ω vals = some Ω') : ReleaseAbsVals Ω vals Ω' := by
  induction vals generalizing Ω with
  | nil =>
    simp only [releaseAbsVals?, Option.some.injEq] at h
    subst h
    exact .nil Ω
  | cons v vs ih =>
    simp only [releaseAbsVals?] at h
    split at h
    · rename_i hplain
      exact .plain hplain (ih h)
    · split at h <;> try contradiction
      · rename_i ℓ τ
        split at h <;> try contradiction
        rename_i hfresh
        exact .sharedBorrow (Option.isNone_iff_eq_none.mp hfresh) (ih h)
      · rename_i ℓ v' _
        split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨hv', hfreshAnon⟩, hfreshSym⟩
        exact .mutBorrow (Option.isNone_iff_eq_none.mp hfreshAnon)
          (State.freshSym_of_hasSym_false hfreshSym) (ih h) v'.sizeof_ty.symm rfl hv'

/-- Computable `Reorg.endAbstraction` given `absId`. -/
def reorgEndAbs? (Ω : State) (absId : AbsId) : Option State :=
  match Ω.findAbs? absId with
  | some A =>
    if A.absId == absId && decide (Ω.UniqueAbsAt absId) then
      releaseAbsVals? (Ω.removeAbs absId) A.vals
    else none
  | none => none

theorem reorg_of_reorgEndAbs? {Ω Ω' : State} {absId : AbsId}
    (h : reorgEndAbs? Ω absId = some Ω' := by decide) : Reorg .llbcSharp Ω Ω' := by
  simp only [reorgEndAbs?] at h
  split at h <;> try contradiction
  rename_i A hfind
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
  rcases hcond with ⟨hId, huniq⟩
  subst hId
  exact .endAbstraction (Or.inr rfl) hfind (releaseAbsVals_of_releaseAbsVals? h) huniq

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

/-- Computable `Reorg.expandPair` given explicit hole `h`. -/
def reorgExpandPair? (Ω : State) (h : Hole) : Option State :=
  match Ω.lookup h with
  | some (.sym _ (.pair τ₀ τ₁)) =>
    let σ₀ := Ω.nextSym
    let σ₁ := Ω.nextSym + 1
    if !Ω.hasSym σ₀ && !Ω.hasSym σ₁ && decide (h.UniqueAbsIn Ω) then
      Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
    else none
  | _ => none

theorem reorg_of_reorgExpandPair? {Ω Ω' : State} {h : Hole}
    (hr : reorgExpandPair? Ω h = some Ω' := by decide) : Reorg .llbcSharp Ω Ω' := by
  simp only [reorgExpandPair?] at hr
  split at hr <;> try contradiction
  rename_i σ τ₀ τ₁ hlook
  split at hr <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hfresh₀, hfresh₁⟩, huniq⟩
  exact .expandPair (Or.inr rfl) hlook
    (State.freshSym_of_hasSym_false hfresh₀)
    (State.freshSym_of_hasSym_false hfresh₁)
    (Nat.ne_of_lt (Nat.lt_succ_self Ω.nextSym))
    hr huniq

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

/-- Execute a single `ReorgStep`. -/
def runReorgStep? (Ω : State) : ReorgStep → Option State
  | .endMut ℓ =>
    match Ω.findMutLoanHole? ℓ, Ω.findMutBorrowHole? ℓ with
    | some h_loan, some h_bor => reorgEndMutHole? Ω h_loan h_bor
    | _, _ => none
  | .endMutHole h_loan h_bor => reorgEndMutHole? Ω h_loan h_bor
  | .endShrBor ℓ =>
    match Ω.findShrResBorrowHole? ℓ, Ω.findSharedLoanHole? ℓ with
    | some h_bor, some h_loan => reorgEndShrBorHole? Ω h_bor h_loan
    | _, _ => none
  | .endShrBorHole h_bor h_loan => reorgEndShrBorHole? Ω h_bor h_loan
  | .endShrLoan ℓ =>
    match Ω.findSharedLoanHole? ℓ with
    | some h_loan => reorgEndShrLoanHole? Ω h_loan
    | none => none
  | .activateReserved ℓ =>
    match Ω.findSharedLoanHole? ℓ, Ω.findResBorrowHole? ℓ with
    | some h_loan, some h_bor => reorgActivateReservedHole? Ω h_loan h_bor
    | _, _ => none
  | .endAbs absId => reorgEndAbs? Ω absId
  | .expandPair h => reorgExpandPair? Ω h

theorem reorg_of_runReorgStep? {Ω Ω' : State} {step : ReorgStep}
    (h : runReorgStep? Ω step = some Ω' := by decide) : Reorg .llbcSharp Ω Ω' := by
  cases step with
  | endMut ℓ =>
    simp only [runReorgStep?] at h
    split at h <;> try contradiction
    exact reorg_of_reorgEndMutHole? h
  | endMutHole h_loan h_bor =>
    exact reorg_of_reorgEndMutHole? (h_loan := h_loan) (h_borrow := h_bor) h
  | endShrBor ℓ =>
    simp only [runReorgStep?] at h
    split at h <;> try contradiction
    exact reorg_of_reorgEndShrBorHole? h
  | endShrBorHole h_bor h_loan =>
    exact reorg_of_reorgEndShrBorHole? (h := h_bor) (h_loan := h_loan) h
  | endShrLoan ℓ =>
    simp only [runReorgStep?] at h
    split at h <;> try contradiction
    exact reorg_of_reorgEndShrLoanHole? h
  | activateReserved ℓ =>
    simp only [runReorgStep?] at h
    split at h <;> try contradiction
    exact reorg_of_reorgActivateReservedHole? h
  | endAbs absId =>
    exact reorg_of_reorgEndAbs? h
  | expandPair h_hole =>
    exact reorg_of_reorgExpandPair? h

/-- Execute a sequence of `ReorgStep`s. -/
def runReorgSteps? (Ω : State) : List ReorgStep → Option State
  | [] => some Ω
  | s :: ss =>
    match runReorgStep? Ω s with
    | some Ω₁ => runReorgSteps? Ω₁ ss
    | none => none

theorem reorg_of_runReorgSteps? {Ω Ω' : State} {steps : List ReorgStep}
    (h : runReorgSteps? Ω steps = some Ω' := by decide) : Reorg .llbcSharp Ω Ω' := by
  induction steps generalizing Ω with
  | nil =>
    simp only [runReorgSteps?, Option.some.injEq] at h
    subst h
    exact .none Ω
  | cons s ss ih =>
    simp only [runReorgSteps?] at h
    split at h <;> try contradiction
    rename_i Ω₁ hs
    exact .seq (reorg_of_runReorgStep? hs) (ih h)

/-! ## Computable `StateRel` Steps (`StateRelStep`, `runStateRelSteps?`) -/

/-- Erase an anonymous variable `.unnamed u` whose value has no loans or borrows (`ToAbs.empty`). -/
theorem StateRel.eraseAnon {Ω : State} {u : Unnamed} {v : Val}
    (hlook : Ω (.unnamed u) = some v)
    (hplain : v.hasNoLoansOrBorrows = Bool.true := by decide) :
    StateRel Ω (Ω.erase (.unnamed u)) := by
  have hstep := StateRel.toAbs hlook (.empty hplain) List.nodup_nil (by nofun)
  rw [State.pushAbsList_nil] at hstep
  exact hstep

/-- Computable single-anonymous-variable erasure step. -/
def eraseAnonStep? (Ω : State) (u : Unnamed) : Option State :=
  match Ω (.unnamed u) with
  | some v => if v.hasNoLoansOrBorrows then some (Ω.erase (.unnamed u)) else none
  | none => some Ω

theorem stateRel_of_eraseAnonStep? {Ω Ω' : State} {u : Unnamed}
    (h : eraseAnonStep? Ω u = some Ω') : StateRel Ω Ω' := by
  simp only [eraseAnonStep?] at h
  cases hlook : Ω (.unnamed u) with
  | none =>
    simp only [hlook, Option.some.injEq] at h
    subst h; exact .refl Ω
  | some v =>
    simp only [hlook] at h
    split at h <;> try contradiction
    rename_i hp
    injection h with hEq; subst hEq
    exact StateRel.eraseAnon hlook hp

/-- Computable multi-anonymous-variable erasure. -/
def eraseAnons? (Ω : State) : List Unnamed → Option State
  | [] => some Ω
  | u :: us =>
    match eraseAnonStep? Ω u with
    | some Ω₁ => eraseAnons? Ω₁ us
    | none => none

theorem stateRel_of_eraseAnons? {Ω Ω' : State} {us : List Unnamed}
    (h : eraseAnons? Ω us = some Ω') : StateRel Ω Ω' := by
  induction us generalizing Ω with
  | nil =>
    simp only [eraseAnons?, Option.some.injEq] at h; subst h; exact .refl Ω
  | cons u us ih =>
    simp only [eraseAnons?] at h
    split at h <;> try contradiction
    rename_i Ω₁ h₁
    exact .trans (stateRel_of_eraseAnonStep? h₁) (ih h)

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

theorem stateRel_of_clearVarStep? {Ω Ω' : State} {x : Var} {τ : Ty}
    (h : clearVarStep? Ω x τ = some Ω') : StateRel Ω Ω' := by
  simp only [clearVarStep?] at h
  split at h <;> try contradiction
  rename_i v hlook
  split at h
  · injection h with hEq; subst hEq; exact .refl Ω
  · split at h
    · rename_i τ' _
      split at h <;> try contradiction
      rename_i hty
      simp only [decide_eq_true_eq] at hty
      injection h with hEq; subst hEq
      exact StateRel.botCongr (h := .id (.var x)) hlook rfl hty
    · rename_i hnotBot
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨hnoLoan, hnoBor⟩, hsz⟩, hfresh⟩, hty⟩
      injection h with hEq; subst hEq
      let Ω₁ := Ω.set (.var x) (.bot τ)
      let u := Ω₁.nextUnnamed
      have hfresh' : Ω₁ (.unnamed u) = none := Option.isNone_iff_eq_none.mp hfresh
      have hisBot : v.isBot = Bool.false := by
        cases v <;> first | rfl | exact absurd rfl (hnotBot _)
      have hstep₁ : StateRel Ω (Ω₁.set (.unnamed u) v) :=
        StateRel.moveValue (h := .id (.var x)) hlook hnoLoan rfl rfl rfl hfresh' hsz hisBot hty
      have hstep₂ : StateRel (Ω₁.set (.unnamed u) v) ((Ω₁.set (.unnamed u) v).erase (.unnamed u)) :=
        StateRel.eraseAnon (State.set_self Ω₁ (.unnamed u) v) hnoBor
      rw [State.erase_set_of_none hfresh'] at hstep₂
      exact StateRel.trans hstep₁ hstep₂

/-- Computable multi-variable clearing. -/
def clearVars? (Ω : State) : List (Var × Ty) → Option State
  | [] => some Ω
  | (x, τ) :: xs =>
    match clearVarStep? Ω x τ with
    | some Ω₁ => clearVars? Ω₁ xs
    | none => none

theorem stateRel_of_clearVars? {Ω Ω' : State} {xs : List (Var × Ty)}
    (h : clearVars? Ω xs = some Ω') : StateRel Ω Ω' := by
  induction xs generalizing Ω with
  | nil =>
    simp only [clearVars?, Option.some.injEq] at h; subst h; exact .refl Ω
  | cons p xs ih =>
    rcases p with ⟨x, τ⟩
    simp only [clearVars?] at h
    split at h <;> try contradiction
    rename_i Ω₁ h₁
    exact .trans (stateRel_of_clearVarStep? h₁) (ih h)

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
  | .lit _ | .bot _ | .sym _ _ | .ignored _ => some ([], nextId)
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
           decide (h.UniqueAbsIn Ω) then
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
           !h.insideSharedValue && !h.insideAbs then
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
           !h.insideSharedValue && !h.insideAbs then
          some (Ω₁.pushAbs
            { absId := absId, regions := regions, vals := [.borrowMut ℓ_new (.ignored v.ty)] })
        else none
      | none => none
    | none => none
  | .mergeUnion absId₀ absId₁ newAbsId =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
         decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
         !Ω_rem.hasAbsId newAbsId then
        some (Ω_rem.pushAbs
          { absId := newAbsId
            regions := A₀.regions ++ A₁.regions
            vals := A₀.vals ++ A₁.vals })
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
         !Ω_rem.hasAbsId newAbsId && !Ω_rem.hasLoan ℓ && !A_new.containsLoan ℓ then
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
           !Ω_rem.hasAbsId newAbsId && !Ω_rem.hasLoanShr ℓ then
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

theorem stateRel_of_runStateRelStep? {Ω Ω' : State} {step : StateRelStep}
    (h : runStateRelStep? Ω step = some Ω' := by decide) : StateRel Ω Ω' := by
  cases step with
  | eraseAnon u => exact stateRel_of_eraseAnonStep? h
  | eraseAllAnons => exact stateRel_of_eraseAnons? h
  | clearVar x τ => exact stateRel_of_clearVarStep? h
  | clearVars vars => exact stateRel_of_clearVars? h
  | toSym h_hole σ τ =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i v Ω₁ hlook hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hplain, hfresh⟩, hsz⟩, hty⟩, huniq⟩
    injection h with hEq; subst hEq
    exact .toSymbolic hlook hplain (State.freshSym_of_hasSym_false hfresh) hupd hsz hty huniq
  | moveVarToAnon x τ u =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hnoLoan, hsz⟩, hfresh⟩, hnotBot⟩, hty⟩
    injection h with hEq; subst hEq
    exact .moveValue (h := .id (.var x)) hlook hnoLoan rfl rfl rfl
      (Option.isNone_iff_eq_none.mp hfresh) hsz hnotBot hty
  | moveHoleToAnon h_hole τ u =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i v Ω₁ hlook hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨hnoLoan, hnotBor⟩, hnotAbs⟩, hsz⟩, hfresh⟩, hnotBot⟩, hty⟩
    injection h with hEq; subst hEq
    exact .moveValue hlook hnoLoan hnotBor hnotAbs hupd
      (Option.isNone_iff_eq_none.mp hfresh) hsz hnotBot hty
  | anonToAbs u regions =>
    simp only [runStateRelStep?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i v hlook
    split at h <;> try contradiction
    rename_i As nextId' hto
    split at h <;> try contradiction
    rename_i hall
    injection h with hEq; subst hEq
    have htoAbs : ToAbs v As := (toAbsAuto?_spec hto).1
    refine .toAbs hlook htoAbs htoAbs.nodup_absId ?_
    intro A hA
    have hfreshA : (!Ω.hasAbsId A.absId) = Bool.true := List.all_eq_true.mp hall A hA
    simp only [Bool.not_eq_true'] at hfreshA
    exact State.freshAbsId_of_hasAbsId_false hfreshA
  | anonMutBorToAbs u absId regions =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i ℓ v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨hnoBorBot, hnoLoanBor⟩, hfreshAbs⟩
    injection h with hEq; subst hEq
    have htoAbs : ToAbs (.borrowMut ℓ v)
        [{ absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored v.ty)] }] :=
      .mutBorrow absId regions hnoBorBot (.empty hnoLoanBor) (by simp) v.sizeof_ty.symm
    exact .toAbs hlook htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hfreshAbs)
  | anonMutBorMutLoanToAbs u absId regions =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ ℓ₁ τ hlook
    split at h <;> try contradiction
    rename_i hfreshAbs
    simp only [Bool.not_eq_true'] at hfreshAbs
    injection h with hEq; subst hEq
    have htoAbs : ToAbs (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))
        [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }] :=
      .mutBorrow absId regions rfl (.mutLoan (absId + 1) [] ℓ₁ τ) (by simp) rfl
    exact .toAbs hlook htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hfreshAbs)
  | anonMutBorShrLoanToAbs u absId regions =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ ℓ₁ v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨hnoBorBot, hfreshAbs⟩
    injection h with hEq; subst hEq
    have htoAbs : ToAbs (.borrowMut ℓ₀ (.loanShr ℓ₁ v))
        [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored v.ty), .loanShr ℓ₁ v] }] :=
      .mutBorrow (v := .loanShr ℓ₁ v) absId regions hnoBorBot (.sharedLoan (absId + 1) [] ℓ₁ v) (by simp) v.sizeof_ty.symm rfl
    exact .toAbs hlook htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hfreshAbs)
  | anonShrBorToAbs u absId regions =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i ℓ τ hlook
    split at h <;> try contradiction
    rename_i hfreshAbs
    simp only [Bool.not_eq_true'] at hfreshAbs
    injection h with hEq; subst hEq
    have htoAbs : ToAbs (.borrowShr ℓ τ)
        [{ absId := absId, regions := regions, vals := [.borrowShr ℓ τ] }] :=
      .sharedBorrow absId regions ℓ τ
    exact .toAbs hlook htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hfreshAbs)
  | reborrowMutBorAbs h_hole ℓ_new absId regions =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ v hlook
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨hfreshLoan, hfreshAnon⟩, hfreshAbs⟩, huniq⟩
    injection h with hEq; subst hEq
    exact StateRel.le_reborrow_mutBorrow_abs hlook
      (State.freshLoan_of_hasLoan_false hfreshLoan) hupd
      (Option.isNone_iff_eq_none.mp hfreshAnon)
      (State.freshAbsId_of_hasAbsId_false hfreshAbs) v.sizeof_ty.symm huniq
      (eqUpToRegions_stateValTy_of_ty_eq Ω rfl)
  | reborrowMutLoanAbs h_hole ℓ_new absId regions =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ τ hlook
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨hfreshLoan, hfreshAnon⟩, hfreshAbs⟩, hnotInShr⟩, hnotInAbs⟩
    injection h with hEq; subst hEq
    exact StateRel.le_reborrow_mutLoan_abs hlook
      (State.freshLoan_of_hasLoan_false hfreshLoan) hupd
      (Option.isNone_iff_eq_none.mp hfreshAnon)
      (State.freshAbsId_of_hasAbsId_false hfreshAbs) hnotInShr hnotInAbs
  | freshMutLoanAbs h_hole ℓ_new absId regions =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i v hlook
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨hnoLoanBor, hnoBorBot⟩, hfreshLoan⟩, hfreshAnon⟩, hfreshAbs⟩, hnotInShr⟩, hnotInAbs⟩
    injection h with hEq; subst hEq
    exact StateRel.le_fresh_mutLoan_abs hlook hnoLoanBor hnoBorBot
      (State.freshLoan_of_hasLoan_false hfreshLoan) hupd
      (Option.isNone_iff_eq_none.mp hfreshAnon)
      (State.freshAbsId_of_hasAbsId_false hfreshAbs) v.sizeof_ty.symm rfl hnotInShr hnotInAbs
  | mergeUnion absId₀ absId₁ newAbsId =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hId₀, hId₁⟩, hne⟩, huniq₀⟩, huniq₁⟩, hfreshAbs⟩
    subst hId₀ hId₁
    injection h with hEq; subst hEq
    refine .mergeAbs hA₀ hA₁ hne (.union A₀ A₁ newAbsId) huniq₀ huniq₁
      (State.freshAbsId_of_hasAbsId_false hfreshAbs) ?_ ?_
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ hw) hw_con)
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_left _ hw) hw_con)
  | mergeMutCancel absId₀ absId₁ newAbsId ℓ τ =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hId₀, hId₁⟩, hne⟩, hvals₀⟩, hvals₁⟩, huniq₀⟩, huniq₁⟩, hfreshAbs⟩, hnoLoanRem⟩, hnoLoanA⟩
    subst hId₀ hId₁
    injection h with hEq; subst hEq
    refine .mergeAbs hA₀ hA₁ hne (.mutCancel hvals₀ hvals₁ (.union _ _ newAbsId)) huniq₀ huniq₁
      (State.freshAbsId_of_hasAbsId_false hfreshAbs) ?_ ?_
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      rw [hvals₁] at hw
      simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
      rcases hw with hp₁ | rfl | hs₁
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ (List.mem_append_left _ hp₁)) hw_con)
      · simp [Val.containsBorrowShrRes] at hw_con
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ (List.mem_append_right _ hs₁)) hw_con)
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      rw [hvals₀] at hw
      simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
      rcases hw with hp₀ | rfl | hs₀
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_left _ (List.mem_append_left _ hp₀)) hw_con)
      · simp only [Val.containsLoanMut, beq_iff_eq] at hw_con
        subst hw_con
        exact ⟨State.freshLoan_of_hasLoan_false hnoLoanRem, hnoLoanA⟩
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_left _ (List.mem_append_right _ hs₀)) hw_con)
  | mergeShrCancel absId₀ absId₁ newAbsId ℓ =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i v_loan pre₁ τ suf₁ hfindLoan _
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hId₀, hId₁⟩, hne⟩, hvals₁⟩, huniq₀⟩, huniq₁⟩, hfreshAbs⟩, hnoLoanShr⟩
    subst hId₀ hId₁
    injection h with hEq; subst hEq
    refine .mergeAbs hA₀ hA₁ hne
      (.sharedCancel (mem_loanShr_of_findLoanShrVal? hfindLoan) hvals₁ (.union _ _ newAbsId))
      huniq₀ huniq₁
      (State.freshAbsId_of_hasAbsId_false hfreshAbs) ?_ ?_
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      rw [hvals₁] at hw
      simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
      rcases hw with hp₁ | rfl | hs₁
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ (List.mem_append_left _ hp₁)) hw_con)
      · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hw_con
        subst hw_con
        exact State.not_containsLoanShr_of_hasLoanShr_false hnoLoanShr
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ (List.mem_append_right _ hs₁)) hw_con)
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_left _ hw) hw_con)
  | absEndSharedLoan h_hole =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i ℓ v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hinAbs, hnoBor⟩, huniq⟩
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hfresh
    simp only [Bool.not_eq_true'] at hfresh
    injection h with hEq; subst hEq
    exact .absEndSharedLoan hinAbs hlook
      (State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hnoBor)
      hupd (State.freshLoan_of_hasLoan_false hfresh) huniq
  | absEndDupSharedBorrow absId idx h_loan =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A ℓ v_loan hA hlook
    split at h <;> try contradiction
    rename_i ℓ₁ τ₁ ℓ₂ τ₂ _ _
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hId, _⟩, _⟩, hvals⟩, huniq⟩
    subst hId
    injection h with hEq; subst hEq
    exact .absEndDupSharedBorrow hA hvals ⟨h_loan, v_loan, hlook⟩ huniq
  | absClearValue absId idx =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i v _
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨hId, hplain⟩, hvals⟩, huniq⟩
    subst hId
    injection h with hEq; subst hEq
    exact .absClearValue hA hplain hvals huniq
  | absDeconstructPair absId idx =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i v₀ v₁ _
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hId, hplain₀⟩, hplain₁⟩, hvals⟩, huniq⟩
    subst hId
    injection h with hEq; subst hEq
    exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum absId idx =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    · rename_i v τ _
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hId, hplain⟩, hvals⟩, huniq⟩
      subst hId
      injection h with hEq; subst hEq
      exact .absDeconstructSum hA (Or.inl rfl) hvals hplain huniq
    · rename_i v τ _
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hId, hplain⟩, hvals⟩, huniq⟩
      subst hId
      injection h with hEq; subst hEq
      exact .absDeconstructSum hA (Or.inr rfl) hvals hplain huniq
  | absCommAppend absId k =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hId, hvals⟩, huniq⟩
    subst hId
    injection h with hEq; subst hEq
    exact StateRel.absPerm_append_comm hA hvals huniq
  | absPerm absId vals' =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hId, hperm⟩, huniq⟩
    subst hId
    injection h with hEq; subst hEq
    exact .absPerm hA hperm huniq
  | clearAbs absId =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at hcond
    rcases hcond with ⟨⟨hId, hempty⟩, huniq⟩
    subst hId
    injection h with hEq; subst hEq
    exact .clearAbs hA hempty huniq
  | pushEmptyAbs absId regions =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i hf; simp only [Bool.not_eq_true'] at hf
    injection h with hEq; subst hEq
    exact StateRel.le_intro_empty_abs (State.freshAbsId_of_hasAbsId_false hf)
  | substLoan ℓ_new ℓ_old =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    injection h with hEq; subst hEq
    rw [State.substLoanFast_eq_substLoan]
    exact .substLoan (State.freshLoan_of_hasLoan_false hcond.1)
      (State.validSubstLoan_of_validSubstLoanBool hcond.2)

/-- Execute a sequence of `StateRelStep`s and optionally verify extensional equality with target `Ω_target`. -/
def runStateRelSteps? (Ω : State) : List StateRelStep → Option State
  | [] => some Ω
  | s :: ss =>
    match runStateRelStep? Ω s with
    | some Ω₁ => runStateRelSteps? Ω₁ ss
    | none => none

theorem stateRel_of_runStateRelSteps? {Ω Ω' : State} {steps : List StateRelStep}
    (h : runStateRelSteps? Ω steps = some Ω' := by decide) : StateRel Ω Ω' := by
  induction steps generalizing Ω with
  | nil =>
    simp only [runStateRelSteps?, Option.some.injEq] at h; subst h; exact .refl Ω
  | cons s ss ih =>
    simp only [runStateRelSteps?] at h
    split at h <;> try contradiction
    rename_i Ω₁ hs
    exact .trans (stateRel_of_runStateRelStep? hs) (ih h)

/-- Check that running `steps` from `Ω` produces a state extensionally equal to `Ω_target`. -/
def checkStateRelToTarget (Ω : State) (steps : List StateRelStep) (Ω_target : State) : Bool :=
  match runStateRelSteps? Ω steps with
  | some Ω' => Ω'.stateBeq Ω_target
  | none => Bool.false

theorem stateRel_of_checkStateRelToTarget {Ω Ω_target : State} {steps : List StateRelStep}
    (h : checkStateRelToTarget Ω steps Ω_target = Bool.true := by decide) :
    StateRel Ω Ω_target := by
  simp only [checkStateRelToTarget] at h
  split at h <;> try contradiction
  rename_i Ω' hrun
  exact .trans (stateRel_of_runStateRelSteps? hrun) (StateRel.of_stateBeq h)

/-! ## Unproved Search Oracle for `StateRel` (`solveStateRelSteps`) -/

/-- Apply `step` if `runStateRelStep? Ω step` succeeds; otherwise keep `(Ω, acc)`. -/
def emitStep (Ω : State) (acc : List StateRelStep) (step : StateRelStep) :
    State × List StateRelStep :=
  match runStateRelStep? Ω step with
  | some Ω' => (Ω', acc ++ [step])
  | none => (Ω, acc)

/-- Recursively emit `.toSym`, `.reborrowMutBorAbs`, `.reborrowMutLoanAbs`, `.freshMutLoanAbs`,
    or `.substLoan` steps to align `v` at `base` with `v_t`. -/
def alignValAtHoleSteps (Ω_target : State) :
    Nat → State → List StateRelStep → Hole → Val → Val → State × List StateRelStep
  | 0, Ω, acc, _, _, _ => (Ω, acc)
  | _ + 1, Ω, acc, base, v, .sym σ_t τ =>
    if v == .sym σ_t τ then (Ω, acc)
    else if v.isPlainVal then
      if !Ω.hasSym σ_t then
        emitStep Ω acc (.toSym base σ_t τ)
      else
        withNat (max Ω.nextSym Ω_target.nextSym) fun σ_fresh =>
        emitStep Ω acc (.toSym base σ_fresh τ)
    else (Ω, acc)
  | _ + 1, Ω, acc, base, v, .loanMut ℓ_t τ_t =>
    match v with
    | .loanMut ℓ _ =>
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
    let (Ω₁, acc₁) := alignValAtHoleSteps Ω_target fuel Ω acc (.step base .borrowMut) v v_t
    if ℓ == ℓ_t then (Ω₁, acc₁)
    else if !Ω_target.hasLoan ℓ && !Ω₁.hasLoan ℓ_t && Ω₁.validSubstLoanBool ℓ &&
            (Ω₁.abs.any (fun B => B.vals.contains (.loanMut ℓ v_t.ty)) ==
             Ω_target.abs.any (fun B => B.vals.contains (.loanMut ℓ_t v_t.ty))) then
      emitStep Ω₁ acc₁ (.substLoan ℓ_t ℓ)
    else
      withNat Ω₁.nextAbsId fun nextId =>
      emitStep Ω₁ acc₁ (.reborrowMutBorAbs base ℓ_t nextId [])
  | fuel + 1, Ω, acc, _, .borrowShr ℓ_sub _, .borrowShr ℓ_t _ =>
    let (Ω₁, acc₁) :=
      match Ω.findSharedLoanHole? ℓ_sub, Ω_target.findSharedLoanHole? ℓ_t with
      | some h_loan, some h_t_loan =>
        match Ω.lookup h_loan, Ω_target.lookup h_t_loan with
        | some (.loanShr _ v_shr), some (.loanShr _ v_t_shr) =>
          alignValAtHoleSteps Ω_target fuel Ω acc (.step h_loan .loanShr) v_shr v_t_shr
        | _, _ => (Ω, acc)
      | _, _ => (Ω, acc)
    if ℓ_sub == ℓ_t then (Ω₁, acc₁)
    else emitStep Ω₁ acc₁ (.substLoan ℓ_t ℓ_sub)
  | fuel + 1, Ω, acc, base, .pair v₀ v₁, .pair w₀ w₁ =>
    let (Ω₁, acc₁) := alignValAtHoleSteps Ω_target fuel Ω acc (.step base .fst) v₀ w₀
    alignValAtHoleSteps Ω_target fuel Ω₁ acc₁ (.step base .snd) v₁ w₁
  | fuel + 1, Ω, acc, base, .left v _, .left w _ =>
    alignValAtHoleSteps Ω_target fuel Ω acc (.step base .left) v w
  | fuel + 1, Ω, acc, base, .right v _, .right w _ =>
    alignValAtHoleSteps Ω_target fuel Ω acc (.step base .right) v w
  | fuel + 1, Ω, acc, base, .loanShr ℓ v, .loanShr ℓ_t w =>
    let (Ω₁, acc₁) := alignValAtHoleSteps Ω_target fuel Ω acc (.step base .loanShr) v w
    if ℓ == ℓ_t then (Ω₁, acc₁)
    else emitStep Ω₁ acc₁ (.substLoan ℓ_t ℓ)
  | _, Ω, acc, _, _, _ => (Ω, acc)

/-- Try running `step` on `Ω`, returning `some (step, Ω')` if it succeeds. -/
def tryStep? (Ω : State) (step : StateRelStep) : Option (StateRelStep × State) :=
  (runStateRelStep? Ω step).map (fun Ω' => (step, Ω'))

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
  let nestedEndShrLoanStep? := Ω.allHoles.findSome? fun h =>
    if h.insideAbs then
      match Ω.lookup h with
      | some (.loanShr ℓ _) =>
        if !Ω.hasBorrowShrRes ℓ && (!Ω_target.hasLoanShr ℓ || Ω_target.hasBorrowShrRes ℓ) then
          tryStep? Ω (.absEndSharedLoan h)
        else none
      | _ => none
    else none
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
    if A.vals.isEmpty && !(Ω_target.abs.any (fun B => B.absId == A.absId && B.vals.isEmpty)) then
      tryStep? Ω (.clearAbs A.absId)
    else none
  clearEmptyStep?.orElse fun _ =>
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
  let renameIdStep? := Ω.abs.findSome? fun A =>
    if (Ω_target.findAbs? A.absId).isSome then none
    else
      match Ω_target.abs.find? (fun B =>
        !(Ω.findAbs? B.absId).isSome && A.regions == B.regions &&
        A.vals.length == B.vals.length && (A.vals.diff B.vals).isEmpty && (B.vals.diff A.vals).isEmpty) with
      | some B =>
        tryStep? Ω (.pushEmptyAbs B.absId B.regions)
      | none => none
  renameIdStep?.orElse fun _ =>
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
  permStep?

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
def solveStateRelSteps (Ω₀ Ω_target : State) (fuel : Nat := 12) : List StateRelStep :=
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
