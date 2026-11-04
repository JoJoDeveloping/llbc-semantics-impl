/-
  HLLC-Instrumented Operational Semantics and Symbolic Evaluation for LLBC, LLBC+, and LLBC#
  with Bundled HLLC Environments (`EnvState`) and Continuation Transformers:
  - Bundled Operand & Rvalue Evaluation (`CopyValEnv`, `EvalOpEnv`, `EvalRvalEnv`, `CopyValHLLC`, `EvalOpHLLC`, `EvalRvalHLLC`)
  - State Reorganization (`ReleaseAbsValsHLLC`, `ReleaseAbsValsEnv`, `ReorgHLLCM`, `ReorgHLLC`, `ReorgEnv`, `ReorgStarEnv`)
  - Fuel-Indexed Big-Step Operational Semantics (`StepEvalStmtEnv`, `DivergesEnv`)
  - Function Call Signature Instantiation (`InstSigHLLC`, `InstSigEnv`)
  - Multi-Path Symbolic Evaluation (`SymEvalStmtHLLC`, `SymEvalStmtEnv`)
  - Function Borrow Checking (`InitSymHLLC`, `FinalSymHLLC`, `BorrowChecksHLLC`, `InitSymEnv`, `FinalSymEnv`, `BorrowChecksEnv`)
-/
import LeanDev.LLBCSharp.HLLC.Basic.Refinement

namespace LeanDev.LLBCSharp

/-! ## HLLC Place Resolution and State Equality Helpers -/

/-- Enumerate all sub-holes rooted at `base` within a value `v`. -/
def Val.allSubHolesHLLC (base : Hole) : Val → List Hole
  | .pair v₀ v₁ => base :: v₀.allSubHolesHLLC (.step base .fst) ++ v₁.allSubHolesHLLC (.step base .snd)
  | .left v _ => base :: v.allSubHolesHLLC (.step base .left)
  | .right v _ => base :: v.allSubHolesHLLC (.step base .right)
  | .borrowMut _ v => base :: v.allSubHolesHLLC (.step base .borrowMut)
  | .loanShr _ v => base :: v.allSubHolesHLLC (.step base .loanShr)
  | _ => [base]

/-- Enumerate all holes in state `Ω` (both environment and region abstractions). -/
def State.allHolesHLLC (Ω : State) : List Hole :=
  let envHoles := (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).flatMap fun (id, v) =>
    v.allSubHolesHLLC (.id id)
  let absHoles := Ω.abs.flatMap fun A =>
    A.vals.zipIdx.flatMap fun (v, idx) =>
      v.allSubHolesHLLC (.abs A.absId idx)
  envHoles ++ absHoles

/-- Find the hole of `loan^s ℓ` in `Ω`. -/
def State.findSharedLoanHoleHLLC? (Ω : State) (ℓ : Loan) : Option Hole :=
  Ω.allHolesHLLC.find? fun h =>
    match Ω.lookup h with
    | some (.loanShr ℓ' _) => ℓ' == ℓ
    | _ => Bool.false

/-- Advance hole `h` past any outer `loan^s` wrappers when `k = .imm`. -/
def stripSharedLoansHLLC (Ω : State) (k : Cap) (h : Hole) : Val → Hole
  | .loanShr _ v =>
    if k == .imm then stripSharedLoansHLLC Ω k (.step h .loanShr) v else h
  | _ => h

/-- Computable place resolution `Ω ⊢ p ⇒^k h` for HLLC translation. -/
def resolvePlaceHLLC? (Ω : State) (k : Cap) : Place → Option Hole
  | .var x _ =>
    if (Ω (.var x)).isSome then some (.id (.var x)) else none
  | .proj p f =>
    match resolvePlaceHLLC? Ω k p with
    | none => none
    | some h₀ =>
      let h := match Ω.lookup h₀ with | some v₀ => stripSharedLoansHLLC Ω k h₀ v₀ | none => h₀
      match f, Ω.lookup h with
      | .fst, some (.pair _ _) => some (.step h .fst)
      | .snd, some (.pair v₀ _) =>
        if v₀.sizeof == p.ty.fstSize then some (.step h .snd) else none
      | .left, some (.left _ _) => some (.step h .left)
      | .right, some (.right _ _) => some (.step h .right)
      | _, _ => none
  | .deref p =>
    match resolvePlaceHLLC? Ω k p with
    | none => none
    | some h₀ =>
      let h := match Ω.lookup h₀ with | some v₀ => stripSharedLoansHLLC Ω k h₀ v₀ | none => h₀
      match Ω.lookup h with
      | some (.borrowMut _ _) =>
        if k == .imm || k == .mut then some (.step h .borrowMut) else none
      | some (.borrowShr ℓ) =>
        if k == .imm then
          match Ω.findSharedLoanHoleHLLC? ℓ with
          | some h_loan =>
            match Ω.lookup h_loan with
            | some (.loanShr ℓ' _) => if ℓ' == ℓ then some h_loan else none
            | _ => none
          | none => none
        else none
      | _ => none

/-- Computable place read `⊢ Ω(p) ⇒^k v` for HLLC translation. -/
def readPlaceHLLC? (Ω : State) (k : Cap) (p : Place) : Option Val :=
  match resolvePlaceHLLC? Ω k p with
  | some h =>
    match Ω.lookup h with
    | some v => if decide (v.sizeof = p.ty.sizeof) then some v else none
    | none => none
  | none => none

/-- Decidable state equality check for HLLC loop continuation construction. -/
def State.stateBeqHLLC (Ω₁ Ω₂ : State) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω₁.env).all (fun p => Ω₂ p.1 == some p.2) &&
  (Iris.Std.FiniteMap.toList (M := StateF) Ω₂.env).all (fun p => Ω₁ p.1 == some p.2) &&
  (Ω₁.abs == Ω₂.abs)

theorem State.eq_of_stateBeqHLLC {Ω₁ Ω₂ : State} (h : Ω₁.stateBeqHLLC Ω₂ = Bool.true := by decide) :
    Ω₁ = Ω₂ := by
  simp only [State.stateBeqHLLC, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h₁₂, h₂₁⟩, habs⟩ := h
  apply State.ext _ habs
  intro id
  cases h₁ : Ω₁ id with
  | some v =>
    have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω₁.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω₁.env) (k := id) (v := v)).mpr h₁
    exact (h₁₂ (id, v) hmem).symm
  | none =>
    cases h₂ : Ω₂ id with
    | none => rfl
    | some w =>
      have hmem : (id, w) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω₂.env :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω₂.env) (k := id) (v := w)).mpr h₂
      have hcontra := h₂₁ (id, w) hmem
      rw [h₁] at hcontra
      cases hcontra

/-! ## Bundled `EnvState` / `HLLC` Copy, Operand, and Rvalue Evaluation Rules -/

/-- Mode-indexed copy judgment on `EnvState` (`S ⊢_m copy v = v'`). -/
inductive CopyValEnv (m : SymMode) (S : EnvState) : Val → Val → Prop where
  | scalar (l : Lit) :
      CopyValEnv m S (.lit l) (.lit l)
  | sharedBorrow (ℓ : Loan) :
      CopyValEnv m S (.borrowShr ℓ) (.borrowShr ℓ)
  | sharedLoan {ℓ : Loan} {v v' : Val}
      (hcopy : CopyValEnv m S v v') :
      CopyValEnv m S (.loanShr ℓ v) v'
  | sumLeft {v v' : Val} {τ₁ : Ty}
      (hcopy : CopyValEnv m S v v') :
      CopyValEnv m S (.left v τ₁) (.left v' τ₁)
  | sumRight {v v' : Val} {τ₀ : Ty}
      (hcopy : CopyValEnv m S v v') :
      CopyValEnv m S (.right v τ₀) (.right v' τ₀)
  | pair {v₀ v'₀ v₁ v'₁ : Val}
      (hcopy₀ : CopyValEnv m S v₀ v'₀)
      (hcopy₁ : CopyValEnv m S v₁ v'₁)
      (hdisj : ∀ σ : SymId, v'₀.containsSym σ = Bool.true → v'₁.containsSym σ = Bool.false := by
        intro σ hv₀; simp [Val.containsSym] at hv₀) :
      CopyValEnv m S (.pair v₀ v₁) (.pair v'₀ v'₁)
  | sym {σ σ' : SymId} {τ : Ty}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hfresh : S.FreshSym σ') :
      CopyValEnv m S (.sym σ τ) (.sym σ' τ)

/-- `State`-indexed specialization of `CopyValEnv`. -/
abbrev CopyValHLLC (m : SymMode) (Ω : State) (v v' : Val) : Prop :=
  CopyValEnv m { Ω := Ω, ρ := HLLCEnv.empty } v v'

theorem CopyValEnv.of_Ω_eq {m : SymMode} {S₁ S₂ : EnvState} {v v' : Val}
    (hΩ : S₁.Ω = S₂.Ω) (h : CopyValEnv m S₁ v v') : CopyValEnv m S₂ v v' := by
  induction h with
  | scalar l => exact .scalar l
  | sharedBorrow ℓ => exact .sharedBorrow ℓ
  | sharedLoan _ ih => exact .sharedLoan ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | sym hm hfresh =>
    apply CopyValEnv.sym hm
    unfold EnvState.FreshSym at hfresh ⊢
    rwa [← hΩ]

/-- Computable version of concrete `CopyValEnv` (`.llbc`). -/
def Val.copyHLLC : Val → Option Val
  | .lit l => some (.lit l)
  | .borrowShr ℓ => some (.borrowShr ℓ)
  | .loanShr _ v => v.copyHLLC
  | .left v τ₁ => v.copyHLLC.map (fun v' => .left v' τ₁)
  | .right v τ₀ => v.copyHLLC.map (fun v' => .right v' τ₀)
  | .pair v₀ v₁ =>
    match v₀.copyHLLC, v₁.copyHLLC with
    | some v'₀, some v'₁ => some (.pair v'₀ v'₁)
    | _, _ => none
  | .bot _ | .loanMut _ _ | .borrowMut _ _ | .borrowRes _ | .sym _ _ | .ignored _ => none

theorem Val.copyHLLC_containsSym_false {v v' : Val} :
    v.copyHLLC = some v' → ∀ σ : SymId, v'.containsSym σ = Bool.false := by
  induction v generalizing v' with
  | lit _ | borrowShr _ =>
    intro h _; simp [Val.copyHLLC] at h; subst h; rfl
  | loanShr _ _ ih =>
    intro h σ; simp [Val.copyHLLC] at h; exact ih h σ
  | left _ _ ih | right _ _ ih =>
    intro h σ; simp [Val.copyHLLC] at h
    obtain ⟨w, hw, rfl⟩ := h
    exact ih hw σ
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h σ; simp [Val.copyHLLC] at h
    split at h <;> try contradiction
    rename_i w₀ w₁ hw₀ hw₁
    cases h
    simp [Val.containsSym, ih₀ hw₀ σ, ih₁ hw₁ σ]
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowRes _ | sym _ _ | ignored _ =>
    intro h; simp [Val.copyHLLC] at h

theorem CopyValEnv.sizeof_eq {m : SymMode} {S : EnvState} {v v' : Val}
    (h : CopyValEnv m S v v') : v'.sizeof = v.sizeof := by
  induction h with
  | scalar _ | sharedBorrow _ | sym _ _ => rfl
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih | sumRight _ ih => simp [Val.sizeof, ih]
  | pair _ _ _ ih₀ ih₁ => simp [Val.sizeof, ih₀, ih₁]

theorem CopyValEnv.llbc_iff_copyHLLC {S : EnvState} {v v' : Val} :
    CopyValEnv .llbc S v v' ↔ v.copyHLLC = some v' := by
  constructor
  · intro h
    induction h with
    | scalar l => rfl
    | sharedBorrow ℓ => rfl
    | sharedLoan _ ih => exact ih
    | sumLeft _ ih => simp [Val.copyHLLC, ih]
    | sumRight _ ih => simp [Val.copyHLLC, ih]
    | pair _ _ _ ih₀ ih₁ => simp [Val.copyHLLC, ih₀, ih₁]
    | sym hm => simp at hm
  · induction v generalizing v' with
    | lit l =>
      intro h; simp [Val.copyHLLC] at h; subst h; exact .scalar l
    | borrowShr ℓ =>
      intro h; simp [Val.copyHLLC] at h; subst h; exact .sharedBorrow ℓ
    | loanShr ℓ v ih =>
      intro h; simp [Val.copyHLLC] at h; exact .sharedLoan (ih h)
    | left v τ₁ ih =>
      intro h; simp [Val.copyHLLC] at h
      obtain ⟨w, hw, rfl⟩ := h
      exact .sumLeft (ih hw)
    | right v τ₀ ih =>
      intro h; simp [Val.copyHLLC] at h
      obtain ⟨w, hw, rfl⟩ := h
      exact .sumRight (ih hw)
    | pair v₀ v₁ ih₀ ih₁ =>
      intro h; simp [Val.copyHLLC] at h
      split at h <;> try contradiction
      rename_i w₀ w₁ hw₀ hw₁
      cases h
      exact .pair (ih₀ hw₀) (ih₁ hw₁) (fun σ _ => Val.copyHLLC_containsSym_false hw₁ σ)
    | bot _ | loanMut _ _ | borrowMut _ _ | borrowRes _ | sym _ _ | ignored _ =>
      intro h; simp [Val.copyHLLC] at h

/-- Mode-indexed operand evaluation on `EnvState` (`S ⊢_m op ⇓ (v, S')`). -/
inductive EvalOpEnv (m : SymMode) : EnvState → Operand → Val → EnvState → Prop where
  | move {S : EnvState} {Ω' : State} {p : Place} {h : Hole} {v : Val}
      (hres : ResolvePlace S.Ω .mov p h)
      (hlook : S.lookup h = some v)
      (hvalid : v.canMove = Bool.true)
      (hupd : S.Ω.update h (.bot p.ty) = some Ω')
      (hsize : v.sizeof = p.ty.sizeof := by rfl) :
      EvalOpEnv m S (.move p) v { Ω := Ω', ρ := S.ρ }
  | copy {S : EnvState} {p : Place} {v v' : Val}
      (hread : ReadPlace S.Ω .imm p v)
      (hcopy : CopyValEnv m S v v') :
      EvalOpEnv m S (.copy p) v' S
  | const {S : EnvState} (l : Lit) :
      EvalOpEnv m S (.lit l) (.lit l) S
  | sumLeft {S S' : EnvState} {op : Operand} {τ₁ : Ty} {v : Val}
      (heval : EvalOpEnv m S op v S') :
      EvalOpEnv m S (.left op τ₁) (.left v τ₁) S'
  | sumRight {S S' : EnvState} {op : Operand} {τ₀ : Ty} {v : Val}
      (heval : EvalOpEnv m S op v S') :
      EvalOpEnv m S (.right op τ₀) (.right v τ₀) S'
  | pair {S₀ S₁ S₂ : EnvState} {op₀ op₁ : Operand} {v₀ v₁ : Val}
      (heval₀ : EvalOpEnv m S₀ op₀ v₀ S₁)
      (heval₁ : EvalOpEnv m S₁ op₁ v₁ S₂)
      (hdisj : ∀ σ : SymId, v₀.containsSym σ = Bool.true →
        (∀ id w, S₁.Ω id = some w → w.containsSym σ = Bool.false) →
        v₁.containsSym σ = Bool.false := by
          intro σ hv₀ _; simp [Val.containsSym] at hv₀) :
      EvalOpEnv m S₀ (.pair op₀ op₁) (.pair v₀ v₁) S₂

theorem EvalOpEnv.ρ_eq {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (h : EvalOpEnv m S op v S') : S'.ρ = S.ρ := by
  induction h with
  | move _ _ _ _ _ => rfl
  | copy _ _ => rfl
  | const _ => rfl
  | sumLeft _ ih => exact ih
  | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀

/-- `State`-indexed specialization of `EvalOpEnv`. -/
abbrev EvalOpHLLC (m : SymMode) (Ω : State) (op : Operand) (v : Val) (Ω' : State) : Prop :=
  EvalOpEnv m { Ω := Ω, ρ := HLLCEnv.empty } op v { Ω := Ω', ρ := HLLCEnv.empty }

/-- Helper for `E-SharedBorrow` and `E-ReservedBorrow` on `EnvState`. -/
def SharedLoanStepEnv (S : EnvState) (v : Val) (v' : Val) (ℓ : Loan) : Prop :=
  (∃ v'', v = .loanShr ℓ v'' ∧ v' = v) ∨
  ((∀ ℓ₀ v'', v ≠ .loanShr ℓ₀ v'') ∧ S.FreshLoan ℓ ∧ v' = .loanShr ℓ v)

abbrev SharedLoanStepHLLC (Ω : State) (v : Val) (v' : Val) (ℓ : Loan) : Prop :=
  SharedLoanStepEnv { Ω := Ω, ρ := HLLCEnv.empty } v v' ℓ

/-- Whether `v` is an integer literal or an integer symbolic value (`n` or `σ : int`). -/
def Val.isIntOrSymIntHLLC : Val → Bool
  | .lit (.int _) | .sym _ .int => Bool.true
  | _ => Bool.false

/-- Mode-indexed assignable rvalue evaluation on `EnvState` (`S ⊢_m rv ⇓ (v, S')`). -/
inductive EvalRvalEnv (m : SymMode) : EnvState → Rval → Val → EnvState → Prop where
  | op {S S' : EnvState} {o : Operand} {v : Val}
      (heval : EvalOpEnv m S o v S') :
      EvalRvalEnv m S (.op o) v S'
  | mutBorrow {S : EnvState} {Ω' : State} {p : Place} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty}
      (hres : ResolvePlace S.Ω .mut p h)
      (hlook : S.lookup h = some v)
      (hvalid : v.canTakeMutBor = Bool.true)
      (hfresh : S.FreshLoan ℓ)
      (hupd : S.Ω.update h (.loanMut ℓ τ) = some Ω')
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      EvalRvalEnv m S (.mutBorrow p) (.borrowMut ℓ v) { Ω := Ω', ρ := S.ρ }
  | sharedBorrow {S : EnvState} {Ω' : State} {p : Place} {h : Hole} {v v' : Val} {ℓ : Loan}
      (hres : ResolvePlace S.Ω .imm p h)
      (hlook : S.lookup h = some v)
      (hvalid : v.canTakeImmBor = Bool.true)
      (hloan : SharedLoanStepEnv S v v' ℓ)
      (hupd : S.Ω.update h v' = some Ω')
      (huniq : h.UniqueAbsIn S.Ω := by first | trivial | decide) :
      EvalRvalEnv m S (.sharedBorrow p) (.borrowShr ℓ) { Ω := Ω', ρ := S.ρ }
  | reservedBorrow {S : EnvState} {Ω' : State} {p : Place} {h : Hole} {v v' : Val} {ℓ : Loan}
      (hres : ResolvePlace S.Ω .mut p h)
      (hlook : S.lookup h = some v)
      (hvalid : v.canTakeImmBor = Bool.true)
      (hloan : SharedLoanStepEnv S v v' ℓ)
      (hupd : S.Ω.update h v' = some Ω') :
      EvalRvalEnv m S (.reservedBorrow p) (.borrowRes ℓ) { Ω := Ω', ρ := S.ρ }
  | unOpNeg {S S' : EnvState} {o : Operand} {n : Int}
      (heval : EvalOpEnv m S o (.int n) S') :
      EvalRvalEnv m S (.unop .neg o) (.int (-n)) S'
  | unOpNot {S S' : EnvState} {o : Operand} {b : Bool}
      (heval : EvalOpEnv m S o (.lit (.bool b)) S') :
      EvalRvalEnv m S (.unop .not o) (.lit (.bool (!b))) S'
  | binOpAdd {S₀ S₁ S₂ : EnvState} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnv m S₀ o₀ (.int n₀) S₁)
      (heval₁ : EvalOpEnv m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnv m S₀ (.binop .add o₀ o₁) (.int (n₀ + n₁)) S₂
  | binOpSub {S₀ S₁ S₂ : EnvState} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnv m S₀ o₀ (.int n₀) S₁)
      (heval₁ : EvalOpEnv m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnv m S₀ (.binop .sub o₀ o₁) (.int (n₀ - n₁)) S₂
  | binOpMul {S₀ S₁ S₂ : EnvState} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnv m S₀ o₀ (.int n₀) S₁)
      (heval₁ : EvalOpEnv m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnv m S₀ (.binop .mul o₀ o₁) (.int (n₀ * n₁)) S₂
  | binOpLe {S₀ S₁ S₂ : EnvState} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnv m S₀ o₀ (.int n₀) S₁)
      (heval₁ : EvalOpEnv m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnv m S₀ (.binop .le o₀ o₁) (.lit (.bool (decide (n₀ ≤ n₁)))) S₂
  | binOpEq {S₀ S₁ S₂ : EnvState} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnv m S₀ o₀ (.int n₀) S₁)
      (heval₁ : EvalOpEnv m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnv m S₀ (.binop .eq o₀ o₁) (.lit (.bool (decide (n₀ = n₁)))) S₂
  | unOpNegSym {S S' : EnvState} {o : Operand} {σ σ' : SymId}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (heval : EvalOpEnv m S o (.sym σ .int) S')
      (hfresh : S'.FreshSym σ') :
      EvalRvalEnv m S (.unop .neg o) (.sym σ' .int) S'
  | unOpNotSym {S S' : EnvState} {o : Operand} {σ σ' : SymId}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (heval : EvalOpEnv m S o (.sym σ .bool) S')
      (hfresh : S'.FreshSym σ') :
      EvalRvalEnv m S (.unop .not o) (.sym σ' .bool) S'
  | binOpArithSym {S₀ S₁ S₂ : EnvState} {bop : BinOp} {o₀ o₁ : Operand} {v₀ v₁ : Val} {σ' : SymId}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hbop : bop = .add ∨ bop = .sub ∨ bop = .mul)
      (heval₀ : EvalOpEnv m S₀ o₀ v₀ S₁)
      (heval₁ : EvalOpEnv m S₁ o₁ v₁ S₂)
      (hv₀ : v₀.isIntOrSymIntHLLC = Bool.true)
      (hv₁ : v₁.isIntOrSymIntHLLC = Bool.true)
      (hsym : v₀.isConcrete = Bool.false ∨ v₁.isConcrete = Bool.false)
      (hfresh : S₂.FreshSym σ') :
      EvalRvalEnv m S₀ (.binop bop o₀ o₁) (.sym σ' .int) S₂
  | binOpCmpSym {S₀ S₁ S₂ : EnvState} {bop : BinOp} {o₀ o₁ : Operand} {v₀ v₁ : Val} {σ' : SymId}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hbop : bop = .le ∨ bop = .eq)
      (heval₀ : EvalOpEnv m S₀ o₀ v₀ S₁)
      (heval₁ : EvalOpEnv m S₁ o₁ v₁ S₂)
      (hv₀ : v₀.isIntOrSymIntHLLC = Bool.true)
      (hv₁ : v₁.isIntOrSymIntHLLC = Bool.true)
      (hsym : v₀.isConcrete = Bool.false ∨ v₁.isConcrete = Bool.false)
      (hfresh : S₂.FreshSym σ') :
      EvalRvalEnv m S₀ (.binop bop o₀ o₁) (.sym σ' .bool) S₂

theorem EvalRvalEnv.ρ_eq {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (h : EvalRvalEnv m S rv v S') : S'.ρ = S.ρ := by
  cases h with
  | op heval | unOpNeg heval | unOpNot heval | unOpNegSym _ heval _ | unOpNotSym _ heval _ =>
    exact heval.ρ_eq
  | mutBorrow | sharedBorrow | reservedBorrow => rfl
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ =>
    exact h₁.ρ_eq.trans h₀.ρ_eq

/-- `State`-indexed specialization of `EvalRvalEnv`. -/
abbrev EvalRvalHLLC (m : SymMode) (Ω : State) (rv : Rval) (v : Val) (Ω' : State) : Prop :=
  EvalRvalEnv m { Ω := Ω, ρ := HLLCEnv.empty } rv v { Ω := Ω', ρ := HLLCEnv.empty }

/-- Helper for `Reorg-End-Abstraction` in HLLC / `EnvState`:
    releases all borrows in an ended region abstraction `A` into fresh anonymous variables
    (with fresh symbolic values inside mutable borrows) and drops plain values. -/
inductive ReleaseAbsValsHLLC : State → List Val → State → Type where
  | nil (Ω : State) :
      ReleaseAbsValsHLLC Ω [] Ω
  | plain {Ω Ω' : State} {v : Val} {vs : List Val}
      (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hrest : ReleaseAbsValsHLLC Ω vs Ω') :
      ReleaseAbsValsHLLC Ω (v :: vs) Ω'
  | sharedBorrow {Ω Ω' : State} {ℓ : Loan} {vs : List Val} {u : Unnamed}
      (hfresh : Ω (.unnamed u) = none)
      (hrest : ReleaseAbsValsHLLC (Ω.set (.unnamed u) (.borrowShr ℓ)) vs Ω') :
      ReleaseAbsValsHLLC Ω (.borrowShr ℓ :: vs) Ω'
  | mutBorrow {Ω Ω' : State} {ℓ : Loan} {v' : Val} {vs : List Val} {u : Unnamed} {σ : SymId} {τ : Ty}
      (hfreshAnon : Ω (.unnamed u) = none)
      (hfreshSym : Ω.FreshSym σ)
      (hrest : ReleaseAbsValsHLLC (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))) vs Ω')
      (hsize : v'.sizeof = τ.sizeof := by rfl)
      (hty : v'.ty = τ := by first | rfl | assumption)
      (hv' : v'.isPlainOrIgnored = Bool.true := by rfl) :
      ReleaseAbsValsHLLC Ω (.borrowMut ℓ v' :: vs) Ω'

/-- Releasing region abstraction values lifted to `EnvState`. -/
abbrev ReleaseAbsValsEnv (S : EnvState) (vs : List Val) (S' : EnvState) : Type :=
  ReleaseAbsValsHLLC S.Ω vs S'.Ω

/-- Branch selection for `match p { Left => s₀, Right => s₁ }`. -/
def MatchBranchEnv (v : Val) (s₀ s₁ s : Stmt) : Prop :=
  (∃ v' τ₁, v.stripLoans = .left v' τ₁ ∧ s = s₀) ∨
  (∃ v' τ₀, v.stripLoans = .right v' τ₀ ∧ s = s₁)

abbrev MatchBranchHLLC := MatchBranchEnv

/-! ## HLLC / `EnvState` Signature Projections and Function Initialization (`InstSigHLLC`, `InitSymHLLC`, `FinalSymHLLC`) -/

/-- Whether loan identifier `ℓ` appears in any value of `A ρ` for any region `ρ`. -/
def AbsMapHLLC.containsLoan (A : RegionVar → List Val) (ℓ : Loan) : Prop :=
  ∃ ρ, ∃ w ∈ A ρ, w.containsLoan ℓ = Bool.true

/-- Whether symbolic value `σ` appears in any value of `A ρ` for any region `ρ`. -/
def AbsMapHLLC.containsSym (A : RegionVar → List Val) (σ : SymId) : Prop :=
  ∃ ρ, ∃ w ∈ A ρ, w.containsSym σ = Bool.true

/-- Disjointness of generated symbolic value IDs and loan IDs between two `ProjOutputHLLC` derivations. -/
def DisjProjOutputHLLC (v₀ : Val) (A₀ : RegionVar → List Val)
    (v₁ : Val) (A₁ : RegionVar → List Val) : Prop :=
  (∀ σ, (v₀.containsSym σ = Bool.true ∨ AbsMapHLLC.containsSym A₀ σ) →
    v₁.containsSym σ = Bool.false ∧ ¬ AbsMapHLLC.containsSym A₁ σ) ∧
  (∀ ℓ, (v₀.containsLoan ℓ = Bool.true ∨ AbsMapHLLC.containsLoan A₀ ℓ) →
    v₁.containsLoan ℓ = Bool.false ∧ ¬ AbsMapHLLC.containsLoan A₁ ℓ)

/-- Disjointness of generated symbolic value IDs and loan IDs between a head `ProjOutputHLLC`
    and a tail `ProjOutputListHLLC`. -/
def DisjProjOutputListHLLC (v₀ : Val) (A₀ : RegionVar → List Val)
    (vs₁ : List Val) (A₁ : RegionVar → List Val) : Prop :=
  (∀ σ, (v₀.containsSym σ = Bool.true ∨ AbsMapHLLC.containsSym A₀ σ) →
    (vs₁.any (fun v => v.containsSym σ)) = Bool.false ∧ ¬ AbsMapHLLC.containsSym A₁ σ) ∧
  (∀ ℓ, (v₀.containsLoan ℓ = Bool.true ∨ AbsMapHLLC.containsLoan A₀ ℓ) →
    (vs₁.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMapHLLC.containsLoan A₁ ℓ)

/-- Disjointness of generated loan IDs between two region-abstraction maps `A₀` and `A₁`. -/
def DisjAbsLoanHLLC (A₀ A₁ : RegionVar → List Val) : Prop :=
  ∀ ℓ, AbsMapHLLC.containsLoan A₀ ℓ → ¬ AbsMapHLLC.containsLoan A₁ ℓ

/-- Project input borrows for region `ρ` (`proj_input ρ (v : τ) = v'`, Figure 41). -/
inductive ProjInputHLLC (ρ : RegionVar) : Val → Ty → Val → Prop where
  | ignore {v : Val} {τ : Ty}
      (hnoReg : τ.containsRegion ρ = Bool.false) :
      ProjInputHLLC ρ v τ (.ignored τ)
  | pair {v₀ v₁ v'₀ v'₁ : Val} {τ₀ τ₁ : Ty}
      (h₀ : ProjInputHLLC ρ v₀ τ₀ v'₀)
      (h₁ : ProjInputHLLC ρ v₁ τ₁ v'₁) :
      ProjInputHLLC ρ (.pair v₀ v₁) (.pair τ₀ τ₁) (.pair v'₀ v'₁)
  | shared {ℓ : Loan} {τ : Ty}
      (hnoBor : τ.hasBorrows = Bool.false) :
      ProjInputHLLC ρ (.borrowShr ℓ) (.ref ρ τ) (.borrowShr ℓ)
  | mut {ℓ : Loan} {v : Val} {τ : Ty}
      (hnoBor : v.hasNoBorrows = Bool.true) :
      ProjInputHLLC ρ (.borrowMut ℓ v) (.refMut ρ τ) (.borrowMut ℓ (.ignored τ))

/-- Project input borrows across a list of `(v_i, τ_i)` pairs for region `ρ`. -/
inductive ProjInputsHLLC (ρ : RegionVar) : List Val → List Ty → List Val → Prop where
  | nil :
      ProjInputsHLLC ρ [] [] []
  | cons {v v' : Val} {vs vs' : List Val} {τ : Ty} {τs : List Ty}
      (hhead : ProjInputHLLC ρ v τ v')
      (htail : ProjInputsHLLC ρ vs τs vs') :
      ProjInputsHLLC ρ (v :: vs) (τ :: τs) (v' :: vs')

/-- Flatten a `ProjInputHLLC` result value into the list of active borrow values it contributes
    to a region abstraction (dropping `.ignored` and flattening `.pair`). -/
def Val.flattenProjInputHLLC : Val → List Val
  | .ignored _ => []
  | .pair v₀ v₁ => v₀.flattenProjInputHLLC ++ v₁.flattenProjInputHLLC
  | v => [v]

/-- Typing invariant on a call-site argument value `v` with respect to parameter type `τ`
    and signature regions `regions` in state `Ω`. -/
inductive WellTypedArgHLLC (Ω : State) (regions : List RegionVar) : Val → Ty → Prop where
  | symbolic {v : Val} {τ : Ty}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hplain : v.isPlainVal = Bool.true)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption) :
      WellTypedArgHLLC Ω regions v τ
  | pair {v₀ v₁ : Val} {τ₀ τ₁ : Ty}
      (h₀ : WellTypedArgHLLC Ω regions v₀ τ₀)
      (h₁ : WellTypedArgHLLC Ω regions v₁ τ₁) :
      WellTypedArgHLLC Ω regions (.pair v₀ v₁) (.pair τ₀ τ₁)
  | shared {ℓ : Loan} {ρ : RegionVar} {τ : Ty} {h_loan : Hole} {v_shr : Val}
      (hmem : ρ ∈ regions)
      (hnoBor : τ.hasBorrows = Bool.false)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v_shr))
      (hplain : v_shr.isPlainVal = Bool.true)
      (hsize : v_shr.sizeof = τ.sizeof := by rfl)
      (hty : v_shr.ty = τ := by first | rfl | assumption) :
      WellTypedArgHLLC Ω regions (.borrowShr ℓ) (.ref ρ τ)
  | mut {ℓ : Loan} {v₀ : Val} {ρ : RegionVar} {τ : Ty}
      (hmem : ρ ∈ regions)
      (hnoBor : τ.hasBorrows = Bool.false)
      (hplain : v₀.isPlainVal = Bool.true)
      (hsize : v₀.sizeof = τ.sizeof := by rfl)
      (hty : v₀.ty = τ := by first | rfl | assumption) :
      WellTypedArgHLLC Ω regions (.borrowMut ℓ v₀) (.refMut ρ τ)

theorem WellTypedArgHLLC.sizeof_eq {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (h : WellTypedArgHLLC Ω regions v τ) : v.sizeof = τ.sizeof := by
  induction h with
  | symbolic _ _ hsize _ => exact hsize
  | pair _ _ ih₀ ih₁ => simp [Val.sizeof, Ty.sizeof, ih₀, ih₁]
  | shared => rfl
  | «mut» => rfl

abbrev WellTypedArgEnv (S : EnvState) (regions : List RegionVar) (v : Val) (τ : Ty) : Prop :=
  WellTypedArgHLLC S.Ω regions v τ

/-- Generate output value and region-abstraction loans for a return/input type `τ`. -/
inductive ProjOutputHLLC (Ω : State) : Ty → Val → (RegionVar → List Val) → Prop where
  | symbolic {τ : Ty} {σ : SymId}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfresh : Ω.FreshSym σ) :
      ProjOutputHLLC Ω τ (.sym σ τ) (fun _ => [])
  | pair {τ₀ τ₁ : Ty} {v₀ v₁ : Val} {A₀ A₁ : RegionVar → List Val}
      (h₀ : ProjOutputHLLC Ω τ₀ v₀ A₀)
      (h₁ : ProjOutputHLLC Ω τ₁ v₁ A₁)
      (hdisj : DisjProjOutputHLLC v₀ A₀ v₁ A₁) :
      ProjOutputHLLC Ω (.pair τ₀ τ₁) (.pair v₀ v₁) (fun ρ => A₀ ρ ++ A₁ ρ)
  | shared {ρ : RegionVar} {τ : Ty} {σ : SymId} {ℓ : Loan}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfreshSym : Ω.FreshSym σ)
      (hfreshLoan : Ω.FreshLoan ℓ) :
      ProjOutputHLLC Ω (.ref ρ τ) (.borrowShr ℓ)
        (fun ρ' => if ρ' == ρ then [.loanShr ℓ (.sym σ τ)] else [])
  | mut {ρ : RegionVar} {τ : Ty} {σ : SymId} {ℓ : Loan}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfreshSym : Ω.FreshSym σ)
      (hfreshLoan : Ω.FreshLoan ℓ) :
      ProjOutputHLLC Ω (.refMut ρ τ) (.borrowMut ℓ (.sym σ τ))
        (fun ρ' => if ρ' == ρ then [.loanMut ℓ τ] else [])

abbrev ProjOutputEnv (S : EnvState) := ProjOutputHLLC S.Ω

/-- Generate symbolic parameter values and input abstractions across a list of parameter types. -/
inductive ProjOutputListHLLC (Ω : State) : List Ty → List Val → (RegionVar → List Val) → Prop where
  | nil :
      ProjOutputListHLLC Ω [] [] (fun _ => [])
  | cons {τ : Ty} {τs : List Ty} {v : Val} {vs : List Val} {A_head A_tail : RegionVar → List Val}
      (hhead : ProjOutputHLLC Ω τ v A_head)
      (htail : ProjOutputListHLLC Ω τs vs A_tail)
      (hdisj : DisjProjOutputListHLLC v A_head vs A_tail) :
      ProjOutputListHLLC Ω (τ :: τs) (v :: vs) (fun ρ => A_head ρ ++ A_tail ρ)

abbrev ProjOutputListEnv (S : EnvState) := ProjOutputListHLLC S.Ω

/-- Generate external borrows for function state initialization. -/
inductive InitExternHLLC (Ω : State) : Ty → (RegionVar → List Val) → Prop where
  | symbolic {τ : Ty}
      (hnoBor : τ.hasBorrows = Bool.false) :
      InitExternHLLC Ω τ (fun _ => [])
  | pair {τ₀ τ₁ : Ty} {A₀ A₁ : RegionVar → List Val}
      (h₀ : InitExternHLLC Ω τ₀ A₀)
      (h₁ : InitExternHLLC Ω τ₁ A₁)
      (hdisj : DisjAbsLoanHLLC A₀ A₁) :
      InitExternHLLC Ω (.pair τ₀ τ₁) (fun ρ => A₀ ρ ++ A₁ ρ)
  | shared {ρ : RegionVar} {τ : Ty} {ℓ : Loan}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfreshLoan : Ω.FreshLoan ℓ) :
      InitExternHLLC Ω (.ref ρ τ) (fun ρ' => if ρ' == ρ then [.borrowShr ℓ] else [])
  | mut {ρ : RegionVar} {τ : Ty} {ℓ : Loan}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfreshLoan : Ω.FreshLoan ℓ) :
      InitExternHLLC Ω (.refMut ρ τ) (fun ρ' => if ρ' == ρ then [.borrowMut ℓ (.ignored τ)] else [])

abbrev InitExternEnv (S : EnvState) := InitExternHLLC S.Ω

/-- Generate external borrow abstractions across a list of parameter types. -/
inductive InitExternListHLLC (Ω : State) : List Ty → (RegionVar → List Val) → Prop where
  | nil :
      InitExternListHLLC Ω [] (fun _ => [])
  | cons {τ : Ty} {τs : List Ty} {A_head A_tail : RegionVar → List Val}
      (hhead : InitExternHLLC Ω τ A_head)
      (htail : InitExternListHLLC Ω τs A_tail)
      (hdisj : DisjAbsLoanHLLC A_head A_tail) :
      InitExternListHLLC Ω (τ :: τs) (fun ρ => A_head ρ ++ A_tail ρ)

abbrev InitExternListEnv (S : EnvState) := InitExternListHLLC S.Ω

theorem ProjOutputHLLC.containsLoan_abs_iff {Ω : State} {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val}
    (hproj : ProjOutputHLLC Ω τ v_out A_out) (ℓ : Loan) :
    AbsMapHLLC.containsLoan A_out ℓ ↔ v_out.containsLoan ℓ = Bool.true := by
  induction hproj with
  | symbolic _ _ =>
    simp [AbsMapHLLC.containsLoan, Val.containsLoan]
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true, ← ih₀, ← ih₁]
    constructor
    · rintro ⟨ρ, w, hw, hcon⟩
      rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact Or.inl ⟨ρ, w, hw₀, hcon⟩
      · exact Or.inr ⟨ρ, w, hw₁, hcon⟩
    · rintro (⟨ρ, w, hw₀, hcon⟩ | ⟨ρ, w, hw₁, hcon⟩)
      · exact ⟨ρ, w, List.mem_append_left _ hw₀, hcon⟩
      · exact ⟨ρ, w, List.mem_append_right _ hw₁, hcon⟩
  | @shared ρ τ σ ℓ₀ _ _ _ =>
    simp only [AbsMapHLLC.containsLoan, Val.containsLoan]
    constructor
    · rintro ⟨ρ', w, hw, hcon⟩
      by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw; simpa [Val.containsLoan] using hcon
      · simp [hρ] at hw
    · intro hcon
      exact ⟨ρ, .loanShr ℓ₀ (.sym σ τ), by simp, by simpa [Val.containsLoan] using hcon⟩
  | @«mut» ρ τ σ ℓ₀ _ _ _ =>
    simp only [AbsMapHLLC.containsLoan, Val.containsLoan]
    constructor
    · rintro ⟨ρ', w, hw, hcon⟩
      by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw; simpa [Val.containsLoan] using hcon
      · simp [hρ] at hw
    · intro hcon
      exact ⟨ρ, .loanMut ℓ₀ τ, by simp, by simpa [Val.containsLoan] using hcon⟩

/-- Instantiate a function signature at a modular call site (`inst_sig(Ω, \vec{ρ}, \vec{v}, τ_ret)`). -/
inductive InstSigHLLC (Ω : State) (regions : List RegionVar) (paramTys : List Ty)
    (argVals : List Val) (retTy : Ty) : List RegionAbs → Val → Prop where
  | mk {A_in A_out : RegionVar → List Val} {absIds : List AbsId} {v_out : Val}
      (hlen : absIds.length = regions.length)
      (hnodupAbs : absIds.Nodup)
      (hfreshAbs : ∀ id ∈ absIds, Ω.FreshAbsId id)
      (htyped : List.Forall₂ (WellTypedArgHLLC Ω regions) argVals paramTys)
      (hin : ∀ ρ ∈ regions, ProjInputsHLLC ρ argVals paramTys (A_in ρ))
      (hout : ProjOutputHLLC Ω retTy v_out A_out)
      (hshrValid : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ →
        ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr))
      (hdisjOut : ∀ v ∈ argVals, ∀ ℓ,
        v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false := by
        intro v _ ℓ hv; simp [Val.containsLoan] at hv) :
      InstSigHLLC Ω regions paramTys argVals retTy
        ((absIds.zip regions).map (fun (id, ρ) =>
          { absId := id
            regions := [ρ]
            vals := (A_in ρ).flatMap Val.flattenProjInputHLLC ++ A_out ρ }))
        v_out

abbrev InstSigEnv (S : EnvState) := InstSigHLLC S.Ω

/-- Bind a list of `(Var, Val)` pairs in state `Ω`. -/
def State.bindVarsHLLC (Ω : State) : List (Var × Val) → State
  | [] => Ω
  | (x, v) :: rest => (Ω.set (.var x) v).bindVarsHLLC rest

/-- Bind a list of `(Var, Ty)` variables to `.bot τ` in state `Ω`. -/
def State.bindBotVarsHLLC (Ω : State) : List (Var × Ty) → State
  | [] => Ω
  | (x, τ) :: rest => (Ω.set (.var x) (.bot τ)).bindBotVarsHLLC rest

/-- Construct the initial symbolic state `Ω₀#` for borrow-checking `fd`. -/
def FunDecl.initSymStateHLLC (fd : FunDecl) (paramVals : List Val) (A_in : List RegionAbs) : State :=
  (((State.empty.bindVarsHLLC ((fd.params.map Prod.fst).zip paramVals)).bindBotVarsHLLC
    fd.locals).set (.var fd.retVar) (.bot fd.retTy)).pushAbsList A_in

/-- Construct the target final symbolic state `Ω₁#` for borrow-checking `fd`. -/
def FunDecl.finalSymStateHLLC (fd : FunDecl) (v_out : Val) (A_sig : List RegionAbs) : State :=
  (((State.empty.bindBotVarsHLLC fd.params).bindBotVarsHLLC
    fd.locals).set (.var fd.retVar) v_out).pushAbsList A_sig

@[simp]
theorem State.abs_bindBotVarsHLLC (Ω : State) (vars : List (Var × Ty)) :
    (Ω.bindBotVarsHLLC vars).abs = Ω.abs := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    simp only [bindBotVarsHLLC]
    exact ih (Ω.set (.var x) (.bot τ))

@[simp]
theorem State.abs_bindVarsHLLC (Ω : State) (vars : List (Var × Val)) :
    (Ω.bindVarsHLLC vars).abs = Ω.abs := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, v⟩
    simp only [bindVarsHLLC]
    exact ih (Ω.set (.var x) v)

@[simp]
theorem FunDecl.initSymStateHLLC_abs (fd : FunDecl) (paramVals : List Val) (A_in : List RegionAbs) :
    (fd.initSymStateHLLC paramVals A_in).abs = A_in := by
  simp [initSymStateHLLC, State.pushAbsList, State.set, State.empty]

/-- `Init` judgment for HLLC function borrow-checking. -/
inductive InitSymHLLC (fd : FunDecl) :
    List AbsId → (RegionVar → List Val) → List Val → State → Prop where
  | mk {absIds : List AbsId} {A_ext A_out_params : RegionVar → List Val}
      {paramVals : List Val} {A_in : List RegionAbs}
      (hlenAbs : absIds.length = fd.regions.length)
      (hnodupAbs : absIds.Nodup)
      (hext : InitExternListHLLC State.empty (fd.params.map Prod.snd) A_ext)
      (hparams : ProjOutputListHLLC State.empty (fd.params.map Prod.snd) paramVals A_out_params)
      (hdisjExtParams : ∀ ℓ, AbsMapHLLC.containsLoan A_ext ℓ →
        (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMapHLLC.containsLoan A_out_params ℓ)
      (hA_in : A_in = (absIds.zip fd.regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ], vals := A_ext ρ ++ A_out_params ρ }))
      (hnodupVars : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup := by decide)
      (hnodupRegions : fd.regions.Nodup := by decide) :
      InitSymHLLC fd absIds A_ext paramVals (fd.initSymStateHLLC paramVals A_in)

theorem InitExternListHLLC.eq_of_nil {Ω : State} {A_ext : RegionVar → List Val}
    (h : InitExternListHLLC Ω [] A_ext) : A_ext = fun _ => [] := by
  cases h; rfl

theorem ProjOutputListHLLC.eq_of_nil {Ω : State} {vs : List Val} {A_out : RegionVar → List Val}
    (h : ProjOutputListHLLC Ω [] vs A_out) : vs = [] ∧ A_out = fun _ => [] := by
  cases h; exact ⟨rfl, rfl⟩

theorem InitSymHLLC.eq_of_params_nil {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hparams : fd.params = [])
    (hinit : InitSymHLLC fd absIds A_ext paramVals Ω₀) :
    absIds.length = fd.regions.length ∧
    absIds.Nodup ∧
    A_ext = (fun _ => []) ∧
    paramVals = [] ∧
    Ω₀ = fd.initSymStateHLLC [] ((absIds.zip fd.regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := [] })) := by
  cases hinit with
  | mk hlenAbs hnodupAbs hext hproj hdisj hA_in _ _ =>
    have hparams_nil : fd.params.map Prod.snd = [] := by simp [hparams]
    rw [hparams_nil] at hext hproj
    have hext_eq := InitExternListHLLC.eq_of_nil hext
    have ⟨hvs_eq, hout_eq⟩ := ProjOutputListHLLC.eq_of_nil hproj
    subst hext_eq hvs_eq hout_eq
    refine ⟨hlenAbs, hnodupAbs, rfl, rfl, ?_⟩
    subst hA_in
    simp

/-- `Final` judgment for HLLC function borrow-checking. -/
inductive FinalSymHLLC (fd : FunDecl) (absIds : List AbsId) (A_ext : RegionVar → List Val) (Ω₀ Ω' : State) :
    State → Prop where
  | mk {v_out : Val} {A_out_ret : RegionVar → List Val} {A_sig : List RegionAbs}
      (hret₀ : ProjOutputHLLC Ω₀ fd.retTy v_out A_out_ret)
      (hret' : ProjOutputHLLC Ω' fd.retTy v_out A_out_ret)
      (hA_sig : A_sig = (absIds.zip fd.regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ], vals := A_out_ret ρ ++ A_ext ρ })) :
      FinalSymHLLC fd absIds A_ext Ω₀ Ω' (fd.finalSymStateHLLC v_out A_sig)

/-- Argument list evaluation on bundled `EnvState`s. -/
inductive EvalArgsEnv (m : SymMode) : EnvState → List Operand → List Val → EnvState → Prop where
  | nil (S : EnvState) :
      EvalArgsEnv m S [] [] S
  | cons {S₀ S₁ S₂ : EnvState} {op : Operand} {ops : List Operand} {v : Val} {vs : List Val}
      (hhead : EvalOpEnv m S₀ op v S₁)
      (htail : EvalArgsEnv m S₁ ops vs S₂) :
      EvalArgsEnv m S₀ (op :: ops) (v :: vs) S₂

theorem EvalArgsEnv.ρ_eq {m : SymMode} {S S' : EnvState} {args : List Operand} {vs : List Val}
    (h : EvalArgsEnv m S args vs S') : S'.ρ = S.ρ := by
  induction h with
  | nil _ => rfl
  | cons hhead _ ih => exact ih.trans hhead.ρ_eq

/-- `State`-indexed specialization of `EvalArgsEnv`. -/
abbrev EvalArgsHLLC (m : SymMode) (Ω : State) (args : List Operand) (vs : List Val) (Ω' : State) : Prop :=
  EvalArgsEnv m { Ω := Ω, ρ := HLLCEnv.empty } args vs { Ω := Ω', ρ := HLLCEnv.empty }

/-! ## HLLC Translation Helpers from LLBC Syntax to HLLC Expressions -/

/-- Whether a value is `⊥_τ` (`.bot τ`). -/
def Val.isBot : Val → Bool
  | .bot _ => Bool.true
  | _ => Bool.false

/-- Translate a unary operator to LLBC unary operator. -/
def translateUnOp : UnOp → LLBC.UnOp
  | .neg => .neg
  | .not => .not

/-- Translate a binary operator to LLBC binary operator. -/
def translateBinOp : BinOp → LLBC.BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .le => .le
  | .eq => .eq

/-- Translate a place `p` to an HLLC expression using disambiguated variable names
(`progVar`, `symVar`, `tmpVar`), erasing reference wrappers. -/
def translatePlace (Ω : State) : Place → HLLC.Expr
  | .var x _ => .var (progVar x)
  | .deref p => translatePlace Ω p
  | .proj p .fst => .fst (translatePlace Ω p)
  | .proj p .snd => .snd (translatePlace Ω p)
  | .proj p .left =>
    match readPlaceHLLC? Ω .imm (.proj p .left) with
    | some v => match v.stripLoans with
                | .sym σ _ => .var (symVar σ)
                | _ => .matchSum (translatePlace Ω p) (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic
    | none => .matchSum (translatePlace Ω p) (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic
  | .proj p .right =>
    match readPlaceHLLC? Ω .imm (.proj p .right) with
    | some v => match v.stripLoans with
                | .sym σ _ => .var (symVar σ)
                | _ => .matchSum (translatePlace Ω p) (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))
    | none => .matchSum (translatePlace Ω p) (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))

/-- Build the updated expression for the root variable of `p` when assigning `v` to `p`. -/
def translatePlaceUpdate (Ω : State) : Place → HLLC.Expr → HLLC.Expr
  | .var _ _, v => v
  | .deref p, v => translatePlaceUpdate Ω p v
  | .proj p .fst, v => translatePlaceUpdate Ω p (.pair v (.snd (translatePlace Ω p)))
  | .proj p .snd, v => translatePlaceUpdate Ω p (.pair (.fst (translatePlace Ω p)) v)
  | .proj p .left, v => translatePlaceUpdate Ω p (.inl v)
  | .proj p .right, v => translatePlaceUpdate Ω p (.inr v)

/-- Translate an operand `op` to an HLLC expression. -/
def translateOperand (Ω : State) : Operand → HLLC.Expr
  | .move p => translatePlace Ω p
  | .copy p => translatePlace Ω p
  | .lit (.bool b) => .bool b
  | .lit (.int n) => .int n
  | .lit .unit => .unit
  | .left op _ => .inl (translateOperand Ω op)
  | .right op _ => .inr (translateOperand Ω op)
  | .pair op₀ op₁ => .pair (translateOperand Ω op₀) (translateOperand Ω op₁)

/-- Translate an assignable rvalue `rv` to an HLLC expression. -/
def translateRval (Ω : State) : Rval → HLLC.Expr
  | .op op => translateOperand Ω op
  | .unop uop op => .unop (translateUnOp uop) (translateOperand Ω op)
  | .binop bop op₀ op₁ => .binop (translateBinOp bop) (translateOperand Ω op₀) (translateOperand Ω op₁)
  | .mutBorrow p => translatePlace Ω p
  | .sharedBorrow p => translatePlace Ω p
  | .reservedBorrow p => translatePlace Ω p
  | .rawPtr p => translatePlace Ω p

/-- Whether a type contains any mutable reference `&^ρ mut τ`. -/
def Ty.hasMutBorrows : Ty → Bool
  | .bool | .int | .unit => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasMutBorrows || τ₁.hasMutBorrows
  | .ref _ τ => τ.hasMutBorrows
  | .refMut _ _ => Bool.true

/-- Construct an HLLC function call expression, unpacking the direct return value into `dest`
    and any backward closures into `backVars` using `letTuple`. -/
def buildCallExpr (Ω : State) (dest : Var) (fnName : FunName) (args : List Operand)
    (backVars : List Var) (k : HLLC.Expr) : HLLC.Expr :=
  let callE := HLLC.Expr.call fnName (args.map (translateOperand Ω))
  letTuple (dest :: backVars) callE k 1

/-- Extract the canonical list of HLLC accumulator variables for a loop invariant state `Ω`:
    all non-`⊥` environment entries (`progVar x` / `anonVar u`), all symbolic variables (`symVar σ`),
    and all region abstraction backward closure variables (`backVar A.absId`). -/
def State.loopAccVars (Ω : State) : List Var :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filterMap
    (fun (id, v) => if v.isBot then none else some (identToHLLC id)) ++
  (Ω.allSyms.map symVar) ++
  (Ω.abs.map (fun A => backVar A.absId))

/-- Pack a list of accumulator variables `accVars` into a right-nested tuple expression. -/
def accTupleExpr (accVars : List Var) : HLLC.Expr :=
  mkTupleExpr (accVars.map HLLC.Expr.var)

/-- Sum injection of expression `e` into an `m`-ary sum for the `j`-th exit branch (0-indexed). -/
def sumInj (j : Nat) (m : Nat) (e : HLLC.Expr) : HLLC.Expr :=
  if m ≤ 1 then e
  else match j with
  | 0 => .inl e
  | j' + 1 => .inr (sumInj j' (m - 1) e)

/-- Unroll an `m`-ary sum expression `e_exit` and dispatch to continuation vector `K`. -/
def matchExit (e_exit : HLLC.Expr) (K : List HLLC.Expr) (depth : Nat := 0) : HLLC.Expr :=
  match K with
  | [] => .panic
  | [k] => k
  | k :: ks =>
    let x₀ := tmpVar (100 + 2 * depth)
    let x₁ := tmpVar (100 + 2 * depth + 1)
    .matchSum e_exit x₀ k x₁ (matchExit (.var x₁) ks (depth + 1))

/-- Temporary variable holding the exit sum scrutinee at depth `d` in `bindExitVars` / `matchExit`. -/
def exitScrutVar : Nat → Var
  | 0 => tmpVar 99
  | d + 1 => tmpVar (100 + 2 * d + 1)

/-- Wrap loop-exit continuations so each branch unpacks the accumulator variables `accVars`
    from its exit payload. -/
def bindExitVars (accVars : List Var) : List HLLC.Expr → Nat → List HLLC.Expr
  | [], _ => []
  | [k], d => [letTuple accVars (.var (exitScrutVar d)) k 1]
  | k :: ks, d =>
    (letTuple accVars (.var (tmpVar (100 + 2 * d))) k 1) :: bindExitVars accVars ks (d + 1)

/-- Construct the HLLC loop expression for accumulator variables `accVars`,
    translated body `e_body`, and loop-exit continuations `K_exit`. -/
def buildLoopExpr (accVars : List Var) (e_body : HLLC.Expr) (K_exit : List HLLC.Expr) : HLLC.Expr :=
  .letIn (tmpVar 99)
    (.loop (accTupleExpr accVars) (tmpVar 0)
      (letTuple accVars (.var (tmpVar 0)) e_body 1))
    (matchExit (.var (tmpVar 99)) (bindExitVars accVars K_exit 0) 0)

/-- Type erasure from LLBC# types to HLLC types. -/
def eraseTySharp : Ty → HLLC.Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (eraseTySharp τ₀) (eraseTySharp τ₁)
  | .sum τ₀ τ₁ => .sum (eraseTySharp τ₀) (eraseTySharp τ₁)
  | .ref _ τ => eraseTySharp τ
  | .refMut _ τ => eraseTySharp τ

/-! ## Reorganization Continuation Transformers (`ReorgHLLCM`, `ReorgHLLC`) -/

/-- Extract the list of `(u, σ)` pairs released for each `.borrowMut` element by a `ReleaseAbsVals` derivation. -/
def ReleaseAbsValsHLLC.mutBorrowPairs :
    {Ω Ω' : State} → {vs : List Val} → ReleaseAbsValsHLLC Ω vs Ω' → List (Unnamed × SymId)
  | _, _, _, .nil _ => []
  | _, _, _, .plain _ hrest => hrest.mutBorrowPairs
  | _, _, _, .sharedBorrow _ hrest => hrest.mutBorrowPairs
  | _, _, _, @ReleaseAbsValsHLLC.mutBorrow _ _ _ _ _ u σ _ _ _ hrest _ _ _ =>
    (u, σ) :: hrest.mutBorrowPairs

/-- Continuation transformer for `Reorg.endMutBorrow`:
- If `h_loan` is in `Ω.env` (`h_loan.insideAbs = false`), unconditionally updates the root variable
  (`progVar x` or `anonVar u`) with the value read from `h_borrow`.
- If `h_loan` is inside region abstraction `A` (`h_loan = .abs absId _`), partially applies
  `backVar absId` at the active mutable-loan index `i` of `ℓ` in `A`. -/
def applyReorgEndMut (Ω : State) (h_loan h_borrow : Hole) (k : HLLC.Expr) : HLLC.Expr :=
  match holeToExprStateHLLC Ω h_borrow with
  | none => k
  | some e_v =>
    match h_loan.root with
    | .abs absId _ =>
      match Ω.findAbs? absId, Ω.lookup h_loan with
      | some A, some (.loanMut ℓ _) =>
        let m := A.numLoansMut
        let i := (A.indexOfLoanMut? ℓ).getD 0
        let remVars := (List.range (m - 1)).map (fun j => tmpVar (1 + j))
        let fullArgs : List HLLC.Expr := (List.range m).map (fun j =>
          if j < i then .var (remVars.getD j (tmpVar 0))
          else if j == i then e_v
          else .var (remVars.getD (j - 1) (tmpVar 0)))
        let newClosure := HLLC.Expr.lam (tmpVar 0)
          (letTuple remVars (.var (tmpVar 0))
            (.app (.var (backVar absId)) (mkTupleExpr fullArgs))
            (1 + m))
        .letIn (backVar absId) newClosure k
      | _, _ => k
    | _ =>
      match holeUpdateExprHLLC h_loan e_v with
      | some (x_root, e_upd) =>
        if e_upd != .var x_root then .letIn x_root e_upd k else k
      | none => k

/-- Continuation transformer for `Reorg.endSharedLoan` (no-op on HLLC continuations). -/
def applyReorgEndShrLoan (_ : State) (_ : Hole) (k : HLLC.Expr) : HLLC.Expr := k

/-- Continuation transformer for `Reorg.expandPair` (`σ ↦ (σ₀, σ₁)` at hole `h`). -/
def applyReorgExpandPair (Ω : State) (h : Hole) (σ₀ σ₁ : SymId) (k : HLLC.Expr) : HLLC.Expr :=
  let e_h := (holeToExprStateHLLC Ω h).getD (.val (.lit .unit))
  .letIn (symVar σ₀) (.fst e_h)
    (.letIn (symVar σ₁) (.snd e_h) k)

/-- Continuation transformer for `Reorg.endAbstraction`:
evaluates `backVar A.absId ()` and binds the released symbolic variables `symVar σ_j`
and anonymous aliases `anonVar u_j`. -/
def applyReorgEndAbs (A : RegionAbs) {Ω Ω' : State}
    (hrel : ReleaseAbsValsHLLC (Ω.removeAbs A.absId) A.vals Ω') (k : HLLC.Expr) : HLLC.Expr :=
  let pairs := hrel.mutBorrowPairs
  let symVars := pairs.map (fun (_, σ) => symVar σ)
  let aliasBindings := pairs.foldr (fun (u, σ) acc =>
    HLLC.Expr.letIn (anonVar u) (.var (symVar σ)) acc) k
  let callExpr := HLLC.Expr.app (.var (backVar A.absId)) (.val (.lit .unit))
  letTuple symVars callExpr aliasBindings 1

/-- Mode-indexed state reorganization `ReorgHLLCM m Ω Ω' k e` with HLLC continuation transformation. -/
inductive ReorgHLLCM (m : SymMode) : State → State → HLLC.Expr → HLLC.Expr → Prop where
  | endMutBorrow {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val} {k : HLLC.Expr}
      (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
      (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hupd₁ : Ω.update h_borrow .bot = some Ω₁)
      (hupd₂ : Ω₁.update h_loan v = some Ω')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true := by decide)
      (huniq : h_loan.UniqueAbsIn Ω := by first | trivial | decide) :
      ReorgHLLCM m Ω Ω' k (applyReorgEndMut Ω h_loan h_borrow k)

  | endSharedReservedBorrow {Ω Ω' : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val} {k : HLLC.Expr}
      (hlook : Ω.lookup h = some v)
      (hv : v = .borrowShr ℓ ∨ v = .borrowRes ℓ)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v'))
      (hupd : Ω.update h .bot = some Ω') :
      ReorgHLLCM m Ω Ω' k k

  | endSharedLoan {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val} {k : HLLC.Expr}
      (hlook : Ω.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hupd : Ω.update h v = some Ω')
      (hfres_abs : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ := by intro h; cases h)
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide) :
      ReorgHLLCM m Ω Ω' k (applyReorgEndShrLoan Ω h k)

  | activateReserved {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val} {k : HLLC.Expr}
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
      (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ))
      (hloanNotAbs : h_loan.insideAbs = Bool.false)
      (hborNotAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hnotInShr : h_loan.insideSharedValue = Bool.false)
      (hclear₁ : Ω.update h_borrow .bot = some Ω₁)
      (hclear₂ : Ω₁.update h_loan v = some Ω₂)
      (hnoLoan : Ω₂.FreshLoan ℓ)
      (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
      (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      ReorgHLLCM m Ω Ω' k k

  | expandPair {Ω Ω' : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {k : HLLC.Expr}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
      (hfresh₀ : Ω.FreshSym σ₀)
      (hfresh₁ : Ω.FreshSym σ₁)
      (hne : σ₀ ≠ σ₁)
      (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide) :
      ReorgHLLCM m Ω Ω' k (applyReorgExpandPair Ω h σ₀ σ₁ k)

  | endAbstraction {Ω Ω' : State} {A : RegionAbs} {k : HLLC.Expr}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hA : Ω.findAbs? A.absId = some A)
      (hrel : ReleaseAbsValsHLLC (Ω.removeAbs A.absId) A.vals Ω')
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
      ReorgHLLCM m Ω Ω' k (applyReorgEndAbs A hrel k)

  | seq {Ω₀ Ω₁ Ω₂ : State} {k e₁ e₂ : HLLC.Expr}
      (h₁ : ReorgHLLCM m Ω₀ Ω₁ e₁ e₂)
      (h₂ : ReorgHLLCM m Ω₁ Ω₂ k e₁) :
      ReorgHLLCM m Ω₀ Ω₂ k e₂

  | none {Ω : State} {k : HLLC.Expr} :
      ReorgHLLCM m Ω Ω k k

/-- `LLBC#` specialization of `ReorgHLLCM`. -/
abbrev ReorgHLLC : State → State → HLLC.Expr → HLLC.Expr → Prop :=
  ReorgHLLCM .llbcSharp


/-! ## Statement Evaluation with HLLC Continuation Transformers (`SymEvalStmtHLLC`) -/

/-- Recursively bind any `.sym σ _` inside a value `v` to projections of HLLC expression `e` around `k`. -/
def bindValSyms : Val → HLLC.Expr → HLLC.Expr → HLLC.Expr
  | .sym σ _, e, k => .letIn (symVar σ) e k
  | .pair v₀ v₁, e, k =>
    bindValSyms v₀ (.fst e) (bindValSyms v₁ (.snd e) k)
  | .left v _, e, k =>
    bindValSyms v (.matchSum e (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic) k
  | .right v _, e, k =>
    bindValSyms v (.matchSum e (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))) k
  | .borrowMut _ v, e, k => bindValSyms v e k
  | .loanShr _ v, e, k => bindValSyms v e k
  | _, _, k => k

/-- Continuation transformer for `SymEvalStmtHLLC.assign` (`p := rv`, overwriting `v_p` into `.unnamed u`):
1. If `v_p` is not `.bot`, saves `translatePlace Ω p` into `anonVar u`.
2. Binds any fresh `.sym σ _` in `v` (from symbolic `unop`/`binop`) to `translateRval Ω rv`.
3. Updates `progVar p.rootVar` with `translatePlaceUpdate Ω p (translateRval Ω rv)`. -/
def applyAssignHLLC (Ω : State) (p : Place) (rv : Rval) (v v_p : Val) (u : Unnamed) (k : HLLC.Expr) : HLLC.Expr :=
  let e_rv := translateRval Ω rv
  let k_upd := HLLC.Expr.letIn (progVar p.rootVar) (translatePlaceUpdate Ω p e_rv) k
  let k_sym :=
    match rv with
    | .unop _ _ | .binop _ _ _ => bindValSyms v e_rv k_upd
    | _ => k_upd
  if v_p.isBot then k_sym
  else .letIn (anonVar u) (translatePlace Ω p) k_sym

/-- Continuation transformer for `SymEvalStmtHLLC.callSymbolic` (`dest := fnName(args)`):
1. If `v_p` is not `.bot`, saves `translatePlace Ω dest` into `anonVar u`.
2. Calls `fnName(args)`, binding return value into `tmpVar 0` and backward closures into `As.map (backVar ∘ absId)`.
3. Binds any `.sym σ _` inside `v_out` from `tmpVar 0` and updates `progVar dest.rootVar`. -/
def applyCallSymbolicHLLC (Ω : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : HLLC.Expr) : HLLC.Expr :=
  let retTmp := tmpVar 0
  let backVars :=
    if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then
      As.map (fun A => backVar A.absId)
    else []
  let k_upd := bindValSyms v_out (.var retTmp)
    (.letIn (progVar dest.rootVar) (translatePlaceUpdate Ω dest (.var retTmp)) k)
  let k_call := buildCallExpr Ω retTmp fnName args backVars k_upd
  if v_p.isBot then k_call
  else .letIn (anonVar u) (translatePlace Ω dest) k_call

mutual

/-- Symbolic multi-path statement evaluation `Ω ⊢_{llbc#} s ⇝ (S#, K) ⇓ e` with HLLC functional translation. -/
inductive SymEvalStmtHLLC (prog : Prog) (prog_hllc : HLLC.Prog) :
    State → Stmt → List (Outcome × State) → List HLLC.Expr → HLLC.Expr → Prop where
  | reorg {Ω₀ Ω₁ : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e₀ e₁ : HLLC.Expr}
      (hreorg : ReorgHLLC Ω₀ Ω₁ e₁ e₀) (heval : SymEvalStmtHLLC prog prog_hllc Ω₁ s S K e₁) :
      SymEvalStmtHLLC prog prog_hllc Ω₀ s S K e₀
  | skip (Ω : State) (k : HLLC.Expr) : SymEvalStmtHLLC prog prog_hllc Ω .skip [(.unit, Ω)] [k] k
  | seq {Ω : State} {s₀ s₁ : Stmt} {S₀ S : List (Outcome × State)} {K₀ K : List HLLC.Expr} {e₀ : HLLC.Expr}
      (heval₀ : SymEvalStmtHLLC prog prog_hllc Ω s₀ S₀ K₀ e₀) (hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀) :
      SymEvalStmtHLLC prog prog_hllc Ω (.seq s₀ s₁) S K e₀
  | ifTrue {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hcond : EvalOpHLLC .llbcSharp Ω op .true Ω') (heval : SymEvalStmtHLLC prog prog_hllc Ω' s₀ S K e) :
      SymEvalStmtHLLC prog prog_hllc Ω (.ite op s₀ s₁) S K e
  | ifFalse {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hcond : EvalOpHLLC .llbcSharp Ω op .false Ω') (heval : SymEvalStmtHLLC prog prog_hllc Ω' s₁ S K e) :
      SymEvalStmtHLLC prog prog_hllc Ω (.ite op s₀ s₁) S K e
  | ifSymbolic {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId} {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × State)}
      {K₀ K₁ : List HLLC.Expr} {e₀ e₁ : HLLC.Expr} (hcond : EvalOpHLLC .llbcSharp Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
      (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .true) s₀ S₀ K₀ e₀)
      (heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .false) s₁ S₁ K₁ e₁) :
      SymEvalStmtHLLC prog prog_hllc Ω (.ite op s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁)
        (.ite (translateOperand Ω op) e₀ e₁)
  | matchSum {Ω : State} {p : Place} {s₀ s₁ s : Stmt} {v : Val} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hread : ReadPlace Ω .imm p v) (hbranch : MatchBranchHLLC v s₀ s₁ s) (heval : SymEvalStmtHLLC prog prog_hllc Ω s S K e) :
      SymEvalStmtHLLC prog prog_hllc Ω (.matchSum p s₀ s₁) S K e
  | matchSymbolic {Ω : State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
      {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List HLLC.Expr} {e₀ e₁ : HLLC.Expr}
      (hread : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
      (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
      (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀ K₀ e₀)
      (heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁ K₁ e₁) :
      SymEvalStmtHLLC prog prog_hllc Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁)
        (.matchSum (translatePlace Ω p) (symVar σ₀) e₀ (symVar σ₁) e₁)
  | output {Ω : State} {p : Place} {v v' : Val} {k : HLLC.Expr}
      (hread : ReadPlace Ω .imm p v) (hcopy : CopyValHLLC .llbcSharp Ω v v') :
      SymEvalStmtHLLC prog prog_hllc Ω (.output p) [(.unit, Ω)] [k] k
  | assign {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed} {k : HLLC.Expr}
      (hrv : EvalRvalHLLC .llbcSharp Ω rv v Ω') (hres : ResolvePlace Ω' .mut p h) (hlook : Ω'.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω'.update h v = some Ω'')
      (hfresh : Ω'' (.unnamed u) = none) (hsize_p : v_p.sizeof = p.ty.sizeof := by rfl)
      (hsize_v : v.sizeof = p.ty.sizeof := by rfl) :
      SymEvalStmtHLLC prog prog_hllc Ω (.assign p rv) [(.unit, Ω''.set (.unnamed u) v_p)] [k]
        (applyAssignHLLC Ω p rv v v_p u k)
  | ret (Ω : State) (k : HLLC.Expr) : SymEvalStmtHLLC prog prog_hllc Ω .ret [(.ret, Ω)] [k] k
  | panic (Ω : State) (k : HLLC.Expr) : SymEvalStmtHLLC prog prog_hllc Ω .panic [(.panic, Ω)] [k] .panic
  | brk (Ω : State) (i : Nat) (k : HLLC.Expr) : SymEvalStmtHLLC prog prog_hllc Ω (.brk i) [(.brk i, Ω)] [k] k
  | cont (Ω : State) (i : Nat) (k : HLLC.Expr) : SymEvalStmtHLLC prog prog_hllc Ω (.cont i) [(.cont i, Ω)] [k] k
  | loop {Ω : State} {s : Stmt} {S_body S : List (Outcome × State)} {K_body K : List HLLC.Expr} {e_body : HLLC.Expr}
      (hbody : SymEvalStmtHLLC prog prog_hllc Ω s S_body K_body e_body)
      (hcont : SymEvalLoopContHLLC prog prog_hllc S_body s S K K_body) :
      SymEvalStmtHLLC prog prog_hllc Ω (.loop s) S K e_body
  | callSymbolic {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      {argVals : List Val} {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed} {k : HLLC.Expr}
      (hfd : prog.findFun? fnName = some fd) (hargs : EvalArgsHLLC .llbcSharp Ω₀ args argVals Ω_n)
      (hinst : InstSigHLLC Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out) (habs : Ω_abs = Ω_n.pushAbsList As)
      (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω_abs.update h v_out = some Ω')
      (hfresh : Ω' (.unnamed u) = none) (hsize_p : v_p.sizeof = dest.ty.sizeof := by rfl)
      (hsize_v : v_out.sizeof = dest.ty.sizeof := by rfl) :
      SymEvalStmtHLLC prog prog_hllc Ω₀ (.call dest fnName args) [(.unit, Ω'.set (.unnamed u) v_p)] [k]
        (applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k)
  | join {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)} {K₀ K : List HLLC.Expr} {e : HLLC.Expr}
      (heval : SymEvalStmtHLLC prog prog_hllc Ω s S₀ K₀ e)
      (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
      (hjoin : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧
        StateRelHLLC (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
      (hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀' k₁ k₀, (r, Ω₀') ∈ S₀ ∧ StateRelHLLC Ω₀' Ω₁ k₁ k₀) :
      SymEvalStmtHLLC prog prog_hllc Ω s S K e
  | loopFixpoint {Ω₀ Ω_inv : State} {s : Stmt} {S_body S_exit S : List (Outcome × State)}
      {K_body K_exit K : List HLLC.Expr} {e_body e_loop : HLLC.Expr} {accVars : List Var}
      (hinit : StateRelHLLC Ω₀ Ω_inv (buildLoopExpr accVars e_body K_exit) e_loop)
      (hbody : SymEvalStmtHLLC prog prog_hllc Ω_inv s S_body K_body e_body)
      (hlen_body : S_body.length = K_body.length)
      (hinv : ∀ (i : Nat) (hi : i < S_body.length),
        ((S_body[i]'hi).1 = .cont 0 ∧
          StateRelHLLC (S_body[i]'hi).2 Ω_inv (.inl (accTupleExpr accVars)) (K_body[i]'(by omega))) ∨
        (∃ (j : Nat) (hj : j < S_exit.length),
          S_body[i]'hi = S_exit[j]'hj ∧
          K_body[i]'(by omega) = .inr (sumInj j S_exit.length (accTupleExpr accVars))))
      (hexit : ∀ r Ω', (r, Ω') ∈ S_exit → (r, Ω') ∈ S_body)
      (hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit) :
      SymEvalStmtHLLC prog prog_hllc Ω₀ (.loop s) S K e_loop
  | postReorg {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)} {K₀ K : List HLLC.Expr} {e : HLLC.Expr}
      (heval : SymEvalStmtHLLC prog prog_hllc Ω s S₀ K₀ e)
      (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
      (hreorg : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧
        ReorgHLLC (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
      (hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀' k₁ k₀, (r, Ω₀') ∈ S₀ ∧ ReorgHLLC Ω₀' Ω₁ k₁ k₀) :
      SymEvalStmtHLLC prog prog_hllc Ω s S K e

/-- Continuation helper for sequential composition with HLLC expressions. -/
inductive SymEvalContHLLC (prog : Prog) (prog_hllc : HLLC.Prog) :
    List (Outcome × State) → Stmt → List (Outcome × State) → List HLLC.Expr → List HLLC.Expr → Prop where
  | nil (s₁ : Stmt) :
      SymEvalContHLLC prog prog_hllc [] s₁ [] [] []
  | consUnit {Ω : State} {rest S₁ S_rest : List (Outcome × State)} {s₁ : Stmt}
      {K₁ K_rest K₀_rest : List HLLC.Expr} {k_unit : HLLC.Expr}
      (heval₁ : SymEvalStmtHLLC prog prog_hllc Ω s₁ S₁ K₁ k_unit)
      (hrest : SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest) :
      SymEvalContHLLC prog prog_hllc ((.unit, Ω) :: rest) s₁ (S₁ ++ S_rest) (K₁ ++ K_rest) (k_unit :: K₀_rest)
  | consNonUnit {r : Outcome} {Ω : State} {rest S_rest : List (Outcome × State)} {s₁ : Stmt}
      {K_rest K₀_rest : List HLLC.Expr} {k : HLLC.Expr} (hr : r ≠ .unit)
      (hrest : SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest) :
      SymEvalContHLLC prog prog_hllc ((r, Ω) :: rest) s₁ ((r, Ω) :: S_rest) (k :: K_rest) (k :: K₀_rest)

/-- Continuation helper for loops with HLLC expressions. -/
inductive SymEvalLoopContHLLC (prog : Prog) (prog_hllc : HLLC.Prog) :
    List (Outcome × State) → Stmt → List (Outcome × State) → List HLLC.Expr → List HLLC.Expr → Prop where
  | nil (s : Stmt) :
      SymEvalLoopContHLLC prog prog_hllc [] s [] [] []
  | consBreakInner {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContHLLC prog prog_hllc ((.brk 0, Ω) :: rest) s ((.unit, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)
  | consBreakOuter {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContHLLC prog prog_hllc ((.brk (i + 1), Ω) :: rest) s ((.brk i, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)
  | consContinueInner {Ω : State} {rest S_loop S_rest : List (Outcome × State)} {s : Stmt}
      {K_loop K_rest K_exit_rest : List HLLC.Expr} {e_loop : HLLC.Expr}
      (hloop : SymEvalStmtHLLC prog prog_hllc Ω (.loop s) S_loop K_loop e_loop)
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContHLLC prog prog_hllc ((.cont 0, Ω) :: rest) s (S_loop ++ S_rest) (K_loop ++ K_rest) (e_loop :: K_exit_rest)
  | consContinueOuter {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContHLLC prog prog_hllc ((.cont (i + 1), Ω) :: rest) s ((.cont i, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)
  | consPanic {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContHLLC prog prog_hllc ((.panic, Ω) :: rest) s ((.panic, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)
  | consReturn {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContHLLC prog prog_hllc ((.ret, Ω) :: rest) s ((.ret, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)

end


mutual

/-- Statement evaluation preserves continuation length: `S.length = K.length`. -/
theorem SymEvalStmtHLLC.length_eq {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {s : Stmt}
    {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (h : SymEvalStmtHLLC prog prog_hllc Ω s S K e) :
    S.length = K.length :=
  match h with
  | .reorg _ heval => SymEvalStmtHLLC.length_eq heval
  | .skip _ _ => rfl
  | .seq _ hcont => (SymEvalContHLLC.length_eq hcont).2
  | .ifTrue _ heval => SymEvalStmtHLLC.length_eq heval
  | .ifFalse _ heval => SymEvalStmtHLLC.length_eq heval
  | .ifSymbolic _ _ heval₀ heval₁ => by
    simp [SymEvalStmtHLLC.length_eq heval₀, SymEvalStmtHLLC.length_eq heval₁]
  | .matchSum _ _ heval => SymEvalStmtHLLC.length_eq heval
  | .matchSymbolic _ _ _ _ heval₀ heval₁ => by
    simp [SymEvalStmtHLLC.length_eq heval₀, SymEvalStmtHLLC.length_eq heval₁]
  | .output _ _ => rfl
  | .assign _ _ _ _ _ _ _ _ => rfl
  | .ret _ _ => rfl
  | .panic _ _ => rfl
  | .brk _ _ _ => rfl
  | .cont _ _ _ => rfl
  | .loop _ hcont => (SymEvalLoopContHLLC.length_eq hcont).2
  | .callSymbolic _ _ _ _ _ _ _ _ _ _ _ => rfl
  | .join _ _ hlen _ _ => hlen
  | .loopFixpoint _ _ _ _ _ hcont => (SymEvalLoopContHLLC.length_eq hcont).2
  | .postReorg _ _ hlen _ _ => hlen

/-- Sequential continuation evaluation preserves lengths: `S₀.length = K₀.length ∧ S.length = K.length`. -/
theorem SymEvalContHLLC.length_eq {prog : Prog} {prog_hllc : HLLC.Prog}
    {S₀ S : List (Outcome × State)} {s₁ : Stmt} {K K₀ : List HLLC.Expr}
    (h : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀) :
    S₀.length = K₀.length ∧ S.length = K.length :=
  match h with
  | .nil _ => ⟨rfl, rfl⟩
  | .consUnit heval₁ hrest =>
    let ih₁ := SymEvalStmtHLLC.length_eq heval₁
    let ⟨ih_s₀, ih_s⟩ := SymEvalContHLLC.length_eq hrest
    ⟨by simp [ih_s₀], by simp [ih₁, ih_s]⟩
  | .consNonUnit _ hrest =>
    let ⟨ih_s₀, ih_s⟩ := SymEvalContHLLC.length_eq hrest
    ⟨by simp [ih_s₀], by simp [ih_s]⟩

/-- Loop continuation evaluation preserves lengths: `S_exit.length = K_exit.length ∧ S.length = K.length`. -/
theorem SymEvalLoopContHLLC.length_eq {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_exit S : List (Outcome × State)} {s : Stmt} {K K_exit : List HLLC.Expr}
    (h : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit) :
    S_exit.length = K_exit.length ∧ S.length = K.length :=
  match h with
  | .nil _ => ⟨rfl, rfl⟩
  | .consBreakInner hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContHLLC.length_eq hrest
    ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consBreakOuter hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContHLLC.length_eq hrest
    ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consContinueInner hloop hrest =>
    let ih_loop := SymEvalStmtHLLC.length_eq hloop
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContHLLC.length_eq hrest
    ⟨by simp [ih₁], by simp [ih_loop, ih₂]⟩
  | .consContinueOuter hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContHLLC.length_eq hrest
    ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consPanic hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContHLLC.length_eq hrest
    ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consReturn hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContHLLC.length_eq hrest
    ⟨by simp [ih₁], by simp [ih₂]⟩

end


/-! ## Function Borrow Checking with HLLC Translation (`InitSymHLLC`, `FinalSymHLLC`, `BorrowChecksHLLC`) -/

/-- Wrap a translated function body `e_body` with the initial bindings induced by `InitSym`:
1. Binds each `.sym σ _` inside `paramVals[i]` from parameter `progVar x_i`.
2. Binds each initial signature abstraction `absId ∈ absIds` to the identity closure `λ z => z`. -/
def initSymWrapHLLC (fd : FunDecl) (absIds : List AbsId) (paramVals : List Val) (e_body : HLLC.Expr) : HLLC.Expr :=
  let withAbs := absIds.foldr (fun absId acc =>
    HLLC.Expr.letIn (backVar absId) (.val (.lam (tmpVar 0) (.var (tmpVar 0)))) acc) e_body
  ((fd.params.map Prod.fst).zip paramVals).foldr (fun (x, v_param) acc =>
    bindValSyms v_param (.var (progVar x)) acc) withAbs

/-- Canonical target return expression `finalContHLLC fd absIds` at the final symbolic state `Ω₁`:
returns `(progVar fd.retVar, (backVar id_1, ..., backVar id_k))` (or `progVar fd.retVar` when
no parameters contain mutable borrows). -/
def finalContHLLC (fd : FunDecl) (absIds : List AbsId) : HLLC.Expr :=
  let e_ret :=
    if fd.retTy == .unit then HLLC.Expr.val (.lit .unit)
    else HLLC.Expr.var (progVar fd.retVar)
  if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then
    let backExprs := absIds.map (fun id => HLLC.Expr.var (backVar id))
    match backExprs with
    | [] => e_ret
    | _ => .pair e_ret (mkTupleExpr backExprs)
  else e_ret

/-- Extract the erased pointee types of mutable borrows `&^ρ mut τ` at region `ρ` in type `τ`. -/
def Ty.mutBorrowTysAt (ρ : RegionVar) : Ty → List HLLC.Ty
  | .bool | .int | .unit => []
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.mutBorrowTysAt ρ ++ τ₁.mutBorrowTysAt ρ
  | .ref _ τ => τ.mutBorrowTysAt ρ
  | .refMut ρ' τ =>
    if ρ' == ρ then [eraseTySharp τ] ++ τ.mutBorrowTysAt ρ
    else τ.mutBorrowTysAt ρ

/-- Compute the erased HLLC return type of an LLBC# function declaration `fd`, pairing the
erased direct return type with the tuple of backward closure types `τ_in → τ_out` for each
region `ρ ∈ fd.regions` whenever `fd.params` contains mutable borrows. -/
def eraseReturnTy (fd : FunDecl) : HLLC.Ty :=
  let retValTy := eraseTySharp fd.retTy
  if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then
    let backTys := fd.regions.map (fun ρ =>
      HLLC.Ty.fn
        (mkTupleTy (fd.retTy.mutBorrowTysAt ρ))
        (mkTupleTy ((fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ))))
    match backTys with
    | [] => retValTy
    | _ => .pair retValTy (mkTupleTy backTys)
  else retValTy

/-- Initial, branch post-state, and target final symbolic states for borrow-checking
    a returning branch of function `fd`, binding the translated expression. -/
inductive FunBorrowSpecHLLC (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) :
    State → Stmt → List (Outcome × State) → List HLLC.Expr → HLLC.Expr → Prop where
  | mk {absIds : List AbsId} {A_ext : RegionVar → List Val} {paramVals : List Val}
      {Ω₀ : State} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hinit : InitSymHLLC fd absIds A_ext paramVals Ω₀)
      (heval : SymEvalStmtHLLC prog prog_hllc Ω₀ fd.body S K e) :
      FunBorrowSpecHLLC prog prog_hllc fd Ω₀ fd.body S K e

/-- Top-level function borrow-checking predicate binding the translated HLLC function declaration:
evaluates `fd.body` from `Ω₀` to `(S, K, e_body)`, wraps `e_body` with `initSymWrapHLLC`,
sets `fd_hllc.params` and `fd_hllc.retTy` via `eraseTySharp` / `eraseReturnTy`,
and requires every returning branch `(S[i], K[i]) = ((.ret, Ω'), k_i)` to refine `Ω₁` via
`StateRelHLLC Ω' Ω₁ (finalContHLLC fd absIds) k_i`. -/
def BorrowChecksHLLC (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fd_hllc : HLLC.FunDecl) : Prop :=
  ∃ absIds A_ext paramVals Ω₀ S K e_body,
    InitSymHLLC fd absIds A_ext paramVals Ω₀ ∧
    SymEvalStmtHLLC prog prog_hllc Ω₀ fd.body S K e_body ∧
    ∃ (hlen : S.length = K.length),
      fd_hllc.body = initSymWrapHLLC fd absIds paramVals e_body ∧
      fd_hllc.name = fd.name ∧
      fd_hllc.params = fd.params.map (fun (x, τ) => (progVar x, eraseTySharp τ)) ∧
      fd_hllc.retTy = eraseReturnTy fd ∧
      (∀ (i : Nat) (hi : i < S.length),
        (∃ Ω', S[i]'hi = (.panic, Ω')) ∨
        (∃ Ω' Ω₁, S[i]'hi = (.ret, Ω') ∧
          FinalSymHLLC fd absIds A_ext Ω₀ Ω' Ω₁ ∧
          StateRelHLLC Ω' Ω₁ (finalContHLLC fd absIds) (K[i]'(by omega))))



/-! ## Bundled `EnvState` Operational and Symbolic Judgments -/

/-- Update `ρ` when ending a mutable borrow at `h_loan` (with loan `ℓ` and borrow payload `v`)
from state `Ω` resulting in state `Ω'`:
- If `h_loan` is rooted at an environment identifier `id`, updates `identToHLLC id` in `ρ`.
- If `h_loan` is inside region abstraction `absId`, partially applies the closed backward
  closure at `backVar absId` at the active mutable-loan index `i` of `ℓ`. -/
def applyReorgEndMutEnv (Ω Ω' : State) (h_loan : Hole) (ℓ : Loan) (v : Val) (ρ : HLLCEnv) : HLLCEnv :=
  match h_loan.root with
  | .abs absId _ =>
    match Ω.findAbs? absId with
    | some A =>
      let m := A.numLoansMut
      let i := (A.indexOfLoanMut? ℓ).getD 0
      let remVars := (List.range (m - 1)).map (fun j => tmpVar (1 + j))
      let e_v : HLLC.Expr :=
        match evalVal Ω ρ v with
        | some hv => .val hv
        | none => (translateValHLLC v).substMany ρ
      let fullArgs : List HLLC.Expr := (List.range m).map (fun j =>
        if j < i then .var (remVars.getD j (tmpVar 0))
        else if j == i then e_v
        else .var (remVars.getD (j - 1) (tmpVar 0)))
      let body :=
        letTuple remVars (.var (tmpVar 0))
          (.app (.var (backVar absId)) (mkTupleExpr fullArgs))
          (1 + m)
      ρ.set (backVar absId) (.lam (tmpVar 0) (body.substMany ρ))
    | none => ρ
  | _ =>
    match h_loan.rootIdent? with
    | some id =>
      match Ω' id >>= evalVal Ω' ρ with
      | some hv => ρ.set (identToHLLC id) hv
      | none => ρ
    | none => ρ

theorem HLLCEnv.noTmpVars_applyReorgEndMutEnv {Ω Ω' : State} {h_loan : Hole} {ℓ : Loan} {v : Val} {ρ : HLLCEnv}
    (h : ρ.NoTmpVars) : (applyReorgEndMutEnv Ω Ω' h_loan ℓ v ρ).NoTmpVars := by
  unfold applyReorgEndMutEnv
  split
  · rename_i absId _ _
    split
    · exact HLLCEnv.noTmpVars_set h (backVar_ne_tmpVar absId) _
    · exact h
  · split
    · rename_i id _
      split
      · rename_i hv _
        exact HLLCEnv.noTmpVars_set h (identToHLLC_ne_tmpVar id) hv
      · exact h
    · exact h

mutual
  /-- Structural fuel bound for evaluating pure closed HLLC backward closure expressions. -/
  def closureFuelExpr : HLLC.Expr → Nat
    | .val v => closureFuelVal v + 2
    | .var _ | .panic => 2
    | .unop _ e | .fst e | .snd e | .inl e | .inr e => closureFuelExpr e + 2
    | .binop _ e₀ e₁ | .pair e₀ e₁ => closureFuelExpr e₀ + closureFuelExpr e₁ + 2
    | .matchSum e _ e₀ _ e₁ => closureFuelExpr e + closureFuelExpr e₀ + closureFuelExpr e₁ + 2
    | .ite ec et ee => closureFuelExpr ec + closureFuelExpr et + closureFuelExpr ee + 2
    | .letIn _ e₁ e₂ => closureFuelExpr e₁ * closureFuelExpr e₂ + closureFuelExpr e₁ + closureFuelExpr e₂ + 2
    | .lam _ body => closureFuelExpr body + 2
    | .app ef ea => closureFuelExpr ef * (closureFuelExpr ea + 2) + closureFuelExpr ef + closureFuelExpr ea + 2
    | .call _ _ | .loop _ _ _ => 2

  /-- Structural fuel bound for HLLC values (including nested `.lam` closures). -/
  def closureFuelVal : HLLC.Val → Nat
    | .lit _ => 1
    | .pair v₀ v₁ => closureFuelVal v₀ + closureFuelVal v₁ + 1
    | .inl v | .inr v => closureFuelVal v + 1
    | .lam _ body => closureFuelExpr body + 2
end

/-- Fuel-bounded evaluator for closed HLLC closure expressions (`letIn`, tuples, sums, `lam`, `app`). -/
def evalClosureExpr : Nat → HLLC.Expr → Option HLLC.Val
  | 0, _ => none
  | _ + 1, .val v => some v
  | _ + 1, .lam x body => some (.lam x body)
  | n + 1, .unop op e => do
    let v ← evalClosureExpr n e
    HLLC.evalUnOp op v
  | n + 1, .binop op e₀ e₁ => do
    let v₀ ← evalClosureExpr n e₀
    let v₁ ← evalClosureExpr n e₁
    HLLC.evalBinOp op v₀ v₁
  | n + 1, .pair e₀ e₁ => do
    let v₀ ← evalClosureExpr n e₀
    let v₁ ← evalClosureExpr n e₁
    some (.pair v₀ v₁)
  | n + 1, .fst e => do
    match ← evalClosureExpr n e with
    | .pair v₀ _ => some v₀
    | _ => none
  | n + 1, .snd e => do
    match ← evalClosureExpr n e with
    | .pair _ v₁ => some v₁
    | _ => none
  | n + 1, .inl e => do
    let v ← evalClosureExpr n e
    some (.inl v)
  | n + 1, .inr e => do
    let v ← evalClosureExpr n e
    some (.inr v)
  | n + 1, .matchSum e x₀ e₀ x₁ e₁ => do
    match ← evalClosureExpr n e with
    | .inl v => evalClosureExpr n (e₀.subst x₀ v)
    | .inr v => evalClosureExpr n (e₁.subst x₁ v)
    | _ => none
  | n + 1, .ite ec et ee => do
    match ← evalClosureExpr n ec with
    | .lit (.bool Bool.true) => evalClosureExpr n et
    | .lit (.bool Bool.false) => evalClosureExpr n ee
    | _ => none
  | n + 1, .letIn x e₁ e₂ => do
    let v₁ ← evalClosureExpr n e₁
    evalClosureExpr n (e₂.subst x v₁)
  | n + 1, .app ef ea => do
    let vf ← evalClosureExpr n ef
    let va ← evalClosureExpr n ea
    match vf with
    | .lam x body => evalClosureExpr n (body.subst x va)
    | _ => none
  | _ + 1, .var _ | _ + 1, .call _ _ | _ + 1, .loop _ _ _ | _ + 1, .panic => none

/-- Unpack a right-nested tuple value `v_tup` (matching `letTuple` in `applyReorgEndAbs`)
and bind each `(u, σ)` in `pairs` to its corresponding component in `ρ`. -/
def bindReleaseTupleEnv (ρ : HLLCEnv) : List (Unnamed × SymId) → HLLC.Val → HLLCEnv
  | [], _ => ρ
  | [(u, σ)], v => (ρ.set (symVar σ) v).set (anonVar u) v
  | (u, σ) :: rest, .pair v₀ v_rest =>
    bindReleaseTupleEnv ((ρ.set (symVar σ) v₀).set (anonVar u) v₀) rest v_rest
  | (u, σ) :: rest, v =>
    bindReleaseTupleEnv ((ρ.set (symVar σ) v).set (anonVar u) v) rest (.lit .unit)

theorem HLLCEnv.noTmpVars_bindReleaseTupleEnv {ρ : HLLCEnv} (h : ρ.NoTmpVars)
    (pairs : List (Unnamed × SymId)) (v : HLLC.Val) :
    (bindReleaseTupleEnv ρ pairs v).NoTmpVars := by
  induction pairs generalizing ρ v with
  | nil => exact h
  | cons p rest ih =>
    rcases p with ⟨u, σ⟩
    cases rest with
    | nil =>
      exact HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_set h (symVar_ne_tmpVar σ) _) (anonVar_ne_tmpVar u) _
    | cons p₂ rest' =>
      cases v with
      | pair v₀ v_rest =>
        exact ih (HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_set h (symVar_ne_tmpVar σ) _) (anonVar_ne_tmpVar u) _) v_rest
      | _ =>
        exact ih (HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_set h (symVar_ne_tmpVar σ) _) (anonVar_ne_tmpVar u) _) (.lit .unit)

/-- Evaluate the backward closure at `backVar absId` on `.lit .unit`, erase `backVar absId`,
and bind each `(u, σ)` pair released by `ReleaseAbsValsHLLC` in `ρ`. -/
def applyReleaseAbsValsEnv (absId : AbsId) (ρ : HLLCEnv) (pairs : List (Unnamed × SymId)) : HLLCEnv :=
  let callExpr := (HLLC.Expr.app (.var (backVar absId)) (.val (.lit .unit))).substMany ρ
  let v_out := (evalClosureExpr (closureFuelExpr callExpr) callExpr).getD (.lit .unit)
  bindReleaseTupleEnv (ρ.erase (backVar absId)) pairs v_out

theorem HLLCEnv.noTmpVars_applyReleaseAbsValsEnv {absId : AbsId} {ρ : HLLCEnv} (h : ρ.NoTmpVars)
    (pairs : List (Unnamed × SymId)) : (applyReleaseAbsValsEnv absId ρ pairs).NoTmpVars :=
  HLLCEnv.noTmpVars_bindReleaseTupleEnv (HLLCEnv.noTmpVars_erase h (backVar absId)) pairs _

/-- Single-step or multi-step reorganization on bundled `EnvState` (`ReorgEnv`),
updating both `S.Ω` and `S.ρ` in lockstep. -/
inductive ReorgEnv (m : SymMode) : EnvState → EnvState → Prop where
  | endMutBorrow {S : EnvState} {Ω₁ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
      (hloan : S.lookup h_loan = some (.loanMut ℓ τ))
      (hbor : S.lookup h_borrow = some (.borrowMut ℓ v))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hupd₁ : S.Ω.update h_borrow .bot = some Ω₁)
      (hupd₂ : Ω₁.update h_loan v = some Ω')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true := by decide)
      (huniq : h_loan.UniqueAbsIn S.Ω := by first | trivial | decide) :
      ReorgEnv m S (S.stepTo Ω' (applyReorgEndMutEnv S.Ω Ω' h_loan ℓ v S.ρ))
  | endSharedReservedBorrow {S : EnvState} {Ω' : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
      (hlook : S.lookup h = some v)
      (hv : v = .borrowShr ℓ ∨ v = .borrowRes ℓ)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hloan : S.lookup h_loan = some (.loanShr ℓ v'))
      (hupd : S.Ω.update h .bot = some Ω') :
      ReorgEnv m S (S.stepTo Ω' S.ρ)
  | endSharedLoan {S : EnvState} {Ω' : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hlook : S.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ S.Ω.containsBorrowShrRes ℓ)
      (hupd : S.Ω.update h v = some Ω')
      (hfres_abs : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ := by intro h; cases h)
      (huniq : h.UniqueAbsIn S.Ω := by first | trivial | decide) :
      ReorgEnv m S (S.stepTo Ω' S.ρ)
  | activateReserved {S : EnvState} {Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
      (hloan : S.lookup h_loan = some (.loanShr ℓ v))
      (hbor : S.lookup h_borrow = some (.borrowRes ℓ))
      (hloanNotAbs : h_loan.insideAbs = Bool.false)
      (hborNotAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hnotInShr : h_loan.insideSharedValue = Bool.false)
      (hclear₁ : S.Ω.update h_borrow .bot = some Ω₁)
      (hclear₂ : Ω₁.update h_loan v = some Ω₂)
      (hnoLoan : Ω₂.FreshLoan ℓ)
      (hupd₁ : S.Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
      (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      ReorgEnv m S (S.stepTo Ω' S.ρ)
  | expandPair {S : EnvState} {Ω' : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : S.lookup h = some (.sym σ (.pair τ₀ τ₁)))
      (hfresh₀ : S.FreshSym σ₀)
      (hfresh₁ : S.FreshSym σ₁)
      (hne : σ₀ ≠ σ₁)
      (hupd : S.Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
      (huniq : h.UniqueAbsIn S.Ω := by first | trivial | decide) :
      ReorgEnv m S
        (S.stepTo Ω'
          (match S.ρ.lookup? (symVar σ) with
           | some (.pair hv₀ hv₁) => (S.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁
           | _ => S.ρ))
  | endAbstraction {S : EnvState} {Ω' : State} {A : RegionAbs}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hA : S.findAbs? A.absId = some A)
      (hrel : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) A.vals Ω')
      (huniq : S.UniqueAbsAt A.absId := by first | trivial | decide) :
      ReorgEnv m S (S.stepTo Ω' (applyReleaseAbsValsEnv A.absId S.ρ hrel.mutBorrowPairs))
  | seq {S₀ S₁ S₂ : EnvState}
      (h₁ : ReorgEnv m S₀ S₁)
      (h₂ : ReorgEnv m S₁ S₂) :
      ReorgEnv m S₀ S₂
  | none {S : EnvState} :
      ReorgEnv m S S

theorem ReorgEnv.preserves_noTmpVars {m : SymMode} {S S' : EnvState}
    (h : ReorgEnv m S S') (hno : S.ρ.NoTmpVars) : S'.ρ.NoTmpVars := by
  induction h with
  | endMutBorrow _ _ _ _ _ _ _ _ _ _ =>
    exact HLLCEnv.noTmpVars_syncToState (HLLCEnv.noTmpVars_applyReorgEndMutEnv hno) _
  | endSharedReservedBorrow _ _ _ _ _ _ =>
    exact HLLCEnv.noTmpVars_syncToState hno _
  | endSharedLoan _ _ _ _ _ =>
    exact HLLCEnv.noTmpVars_syncToState hno _
  | activateReserved _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact HLLCEnv.noTmpVars_syncToState hno _
  | @expandPair S _ _ σ σ₀ σ₁ _ _ _ _ _ _ _ _ _ =>
    apply HLLCEnv.noTmpVars_syncToState
    cases S.ρ.lookup? (symVar σ) with
    | none => exact hno
    | some hv =>
      cases hv with
      | pair hv₀ hv₁ =>
        exact HLLCEnv.noTmpVars_set
          (HLLCEnv.noTmpVars_set hno (symVar_ne_tmpVar σ₀) hv₀)
          (symVar_ne_tmpVar σ₁) hv₁
      | _ => exact hno
  | endAbstraction _ _ hrel _ =>
    exact HLLCEnv.noTmpVars_syncToState
      (HLLCEnv.noTmpVars_applyReleaseAbsValsEnv hno hrel.mutBorrowPairs) _
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hno)
  | none => exact hno

theorem ReorgEnv.preserves_rhoWF {m : SymMode} {S S' : EnvState}
    (h : ReorgEnv m S S') (hwf : S.RhoWF) : S'.RhoWF := by
  induction h with
  | endMutBorrow _ _ _ _ _ _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ (HLLCEnv.noTmpVars_applyReorgEndMutEnv hwf.no_tmp)
  | endSharedReservedBorrow _ _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo_self _ _ hwf
  | endSharedLoan _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo_self _ _ hwf
  | activateReserved _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo_self _ _ hwf
  | @expandPair S _ _ σ σ₀ σ₁ _ _ _ _ _ _ _ _ _ =>
    apply EnvState.rhoWF_stepTo
    cases S.ρ.lookup? (symVar σ) with
    | none => exact hwf.no_tmp
    | some hv =>
      cases hv with
      | pair hv₀ hv₁ =>
        exact HLLCEnv.noTmpVars_set
          (HLLCEnv.noTmpVars_set hwf.no_tmp (symVar_ne_tmpVar σ₀) hv₀)
          (symVar_ne_tmpVar σ₁) hv₁
      | _ => exact hwf.no_tmp
  | endAbstraction _ _ hrel _ =>
    exact EnvState.rhoWF_stepTo _ _
      (HLLCEnv.noTmpVars_applyReleaseAbsValsEnv hwf.no_tmp hrel.mutBorrowPairs)
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hwf)
  | none => exact hwf

/-- Reflexive-transitive reorganization on bundled `EnvState`s. -/
inductive ReorgStarEnv (m : SymMode) : EnvState → EnvState → Prop where
  | refl (S : EnvState) :
      ReorgStarEnv m S S
  | step {S₀ S₁ S₂ : EnvState}
      (hhead : ReorgEnv m S₀ S₁)
      (htail : ReorgStarEnv m S₁ S₂) :
      ReorgStarEnv m S₀ S₂

theorem ReorgStarEnv.preserves_rhoWF {m : SymMode} {S S' : EnvState}
    (h : ReorgStarEnv m S S') (hwf : S.RhoWF) : S'.RhoWF := by
  induction h with
  | refl _ => exact hwf
  | step hhead _ ih => exact ih (hhead.preserves_rhoWF hwf)

theorem ReorgStarEnv.trans {m : SymMode} {S₀ S₁ S₂ : EnvState}
    (h₁ : ReorgStarEnv m S₀ S₁) (h₂ : ReorgStarEnv m S₁ S₂) :
    ReorgStarEnv m S₀ S₂ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hhead _ ih => exact .step hhead (ih h₂)

/-- Variable initialization on bundled `EnvState`s (`E-PushStack`). -/
inductive InitVarsEnv : EnvState → List (Var × Ty) → EnvState → Prop where
  | nil (S : EnvState) :
      InitVarsEnv S [] S
  | cons {S S' : EnvState} {x : Var} {τ : Ty} {xs : List (Var × Ty)}
      (hfresh : S (.var x) = none)
      (hrest : InitVarsEnv (S.set (.var x) (.bot τ)) xs S') :
      InitVarsEnv S ((x, τ) :: xs) S'

theorem EnvState.RhoWF.set_bot {S : EnvState} (hwf : S.RhoWF) (id : Ident) (τ : Ty) :
    (S.set id (.bot τ)).RhoWF where
  sym_bound σ hnot := by
    apply hwf.sym_bound σ
    intro hf
    apply hnot
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · change (S.Ω.set id (.bot τ)) id' = some w at hget
      by_cases heq : id' = id
      · subst heq; rw [State.set_self] at hget; injection hget with hw; subst hw; cases hcon
      · rw [State.set_ne _ _ heq] at hget; exact hf (Or.inl ⟨id', w, hget, hcon⟩)
    · exact hf (Or.inr hA)
  abs_bound A hA := hwf.abs_bound A hA
  no_tmp := hwf.no_tmp

theorem InitVarsEnv.preserves_noTmpVars {S S' : EnvState} {vars : List (Var × Ty)}
    (h : InitVarsEnv S vars S') (hno : S.ρ.NoTmpVars) : S'.ρ.NoTmpVars := by
  induction h with
  | nil _ => exact hno
  | cons _ _ ih => exact ih hno

theorem InitVarsEnv.preserves_rhoWF {S S' : EnvState} {vars : List (Var × Ty)}
    (h : InitVarsEnv S vars S') (hwf : S.RhoWF) : S'.RhoWF := by
  induction h with
  | nil _ => exact hwf
  | cons _ _ ih => exact ih (hwf.set_bot _ _)

/-- Argument passing on bundled `EnvState`s (`E-Step-Call`). -/
inductive PassArgsEnv (m : SymMode) : EnvState → List (Var × Ty) → List Operand → EnvState → Prop where
  | nil (S : EnvState) :
      PassArgsEnv m S [] [] S
  | cons {S₀ S₁ S₂ : EnvState} {x : Var} {τ : Ty} {xs : List (Var × Ty)} {op : Operand} {ops : List Operand} {v : Val}
      (hop : EvalOpEnv m S₀ op v S₁)
      (hfresh : S₁ (.var x) = none)
      (hrest : PassArgsEnv m
        (S₁.stepTo (S₁.Ω.set (.var x) v)
          (match evalVal S₁.Ω S₁.ρ v with
           | some hv => S₁.ρ.set (progVar x) hv
           | none => S₁.ρ))
        xs ops S₂)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hdisj : ∀ op' ∈ ops, op'.mentionsVar x = Bool.false := by decide) :
      PassArgsEnv m S₀ ((x, τ) :: xs) (op :: ops) S₂

theorem PassArgsEnv.preserves_noTmpVars {m : SymMode} {S₀ S₂ : EnvState} {params : List (Var × Ty)} {args : List Operand}
    (h : PassArgsEnv m S₀ params args S₂) (hno : S₀.ρ.NoTmpVars) : S₂.ρ.NoTmpVars := by
  induction h with
  | nil _ => exact hno
  | @cons S₀ S₁ _ x _ _ _ _ v hop _ _ _ _ ih =>
    have hno₁ : S₁.ρ.NoTmpVars := hop.ρ_eq ▸ hno
    apply ih
    apply HLLCEnv.noTmpVars_syncToState _ (S₁.Ω.set (.var x) v)
    cases evalVal S₁.Ω S₁.ρ v with
    | none => exact hno₁
    | some hv => exact HLLCEnv.noTmpVars_set hno₁ (progVar_ne_tmpVar x) hv

theorem PassArgsEnv.preserves_rhoWF {m : SymMode} {S₀ S₂ : EnvState} {params : List (Var × Ty)} {args : List Operand}
    (h : PassArgsEnv m S₀ params args S₂) (hwf : S₀.RhoWF) : S₂.RhoWF := by
  induction h with
  | nil _ => exact hwf
  | @cons S₀ S₁ _ x _ _ _ _ v hop _ _ _ _ ih =>
    have hno₁ : S₁.ρ.NoTmpVars := hop.ρ_eq ▸ hwf.no_tmp
    apply ih
    apply EnvState.rhoWF_stepTo
    cases evalVal S₁.Ω S₁.ρ v with
    | none => exact hno₁
    | some hv => exact HLLCEnv.noTmpVars_set hno₁ (progVar_ne_tmpVar x) hv

/-- Dropping local variables on bundled `EnvState`s (`E-PopStack`). -/
inductive DropVarsEnv (m : SymMode) : EnvState → List (Var × Ty) → EnvState → Prop where
  | nil (S : EnvState) :
      DropVarsEnv m S [] S
  | cons {S₀ S₂ : EnvState} {Ω₁ : State} {x : Var} {τ : Ty} {xs : List (Var × Ty)} {h : Hole} {v_p : Val} {u : Unnamed}
      (hres : ResolvePlace S₀.Ω .mut (.var x τ) h)
      (hlook : S₀.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
      (hupd : S₀.Ω.update h (.bot τ) = some Ω₁)
      (hfresh : Ω₁ (.unnamed u) = none)
      (hrest : DropVarsEnv m
        (S₀.stepTo ((Ω₁.set (.unnamed u) v_p).erase (.var x))
          ((match evalVal S₀.Ω S₀.ρ v_p with
            | some hv => S₀.ρ.set (anonVar u) hv
            | none => S₀.ρ).erase (progVar x)))
        xs S₂)
      (hsize_p : v_p.sizeof = τ.sizeof := by rfl) :
      DropVarsEnv m S₀ ((x, τ) :: xs) S₂

theorem DropVarsEnv.preserves_noTmpVars {m : SymMode} {S S' : EnvState} {vars : List (Var × Ty)}
    (h : DropVarsEnv m S vars S') (hno : S.ρ.NoTmpVars) : S'.ρ.NoTmpVars := by
  induction h with
  | nil _ => exact hno
  | @cons S₀ _ Ω₁ x _ _ _ v_p u _ _ _ _ _ _ _ ih =>
    apply ih
    apply HLLCEnv.noTmpVars_syncToState
    apply HLLCEnv.noTmpVars_erase
    cases evalVal S₀.Ω S₀.ρ v_p with
    | none => exact hno
    | some hv => exact HLLCEnv.noTmpVars_set hno (anonVar_ne_tmpVar u) hv

theorem DropVarsEnv.preserves_rhoWF {m : SymMode} {S S' : EnvState} {vars : List (Var × Ty)}
    (h : DropVarsEnv m S vars S') (hwf : S.RhoWF) : S'.RhoWF := by
  induction h with
  | nil _ => exact hwf
  | @cons S₀ _ Ω₁ x _ _ _ v_p u _ _ _ _ _ _ _ ih =>
    apply ih
    apply EnvState.rhoWF_stepTo
    apply HLLCEnv.noTmpVars_erase
    cases evalVal S₀.Ω S₀.ρ v_p with
    | none => exact hwf.no_tmp
    | some hv => exact HLLCEnv.noTmpVars_set hwf.no_tmp (anonVar_ne_tmpVar u) hv

/-- Update `ρ` when overwriting `v_p` at place `p` (into `.unnamed u`) resulting in `Ω_upd`. -/
def applyAssignWriteEnv (Ω_prev Ω_upd : State) (p : Place) (v_p : Val) (u : Unnamed) (ρ : HLLCEnv) : HLLCEnv :=
  let ρ_u := match evalVal Ω_prev ρ v_p with
    | some hv_p => ρ.set (anonVar u) hv_p
    | none => ρ
  match Ω_upd (.var p.rootVar) >>= evalVal Ω_upd ρ_u with
  | some hv_root => ρ_u.set (progVar p.rootVar) hv_root
  | none => ρ_u

theorem HLLCEnv.noTmpVars_applyAssignWriteEnv {Ω_prev Ω_upd : State} {p : Place} {v_p : Val} {u : Unnamed}
    {ρ : HLLCEnv} (h : ρ.NoTmpVars) :
    (applyAssignWriteEnv Ω_prev Ω_upd p v_p u ρ).NoTmpVars := by
  dsimp only [applyAssignWriteEnv]
  have hu : (match evalVal Ω_prev ρ v_p with | some hv_p => ρ.set (anonVar u) hv_p | none => ρ).NoTmpVars := by
    cases evalVal Ω_prev ρ v_p with
    | none => exact h
    | some hv_p => exact HLLCEnv.noTmpVars_set h (anonVar_ne_tmpVar u) hv_p
  split
  · rename_i hv_root _
    exact HLLCEnv.noTmpVars_set hu (progVar_ne_tmpVar p.rootVar) hv_root
  · exact hu

/-- Popping return value on bundled `EnvState`s (`E-PopStack` + `E-Step-Call`). -/
inductive PopReturnEnv (m : SymMode) : EnvState → Var → Ty → Place → EnvState → Prop where
  | mk {S₀ S₁ : EnvState} {Ω₂ : State} {retVar : Var} {retTy : Ty} {dest : Place} {h : Hole} {v_ret v_p : Val} {u : Unnamed}
      (hmove : EvalOpEnv m S₀ (.move (.var retVar retTy)) v_ret S₁)
      (hres : ResolvePlace (S₁.Ω.erase (.var retVar)) .mut dest h)
      (hlook : (S₁.Ω.erase (.var retVar)).lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
      (hupd : (S₁.Ω.erase (.var retVar)).update h v_ret = some Ω₂)
      (hfresh : Ω₂ (.unnamed u) = none)
      (hsize_p : v_p.sizeof = dest.ty.sizeof := by rfl)
      (hsize_v : v_ret.sizeof = dest.ty.sizeof := by rfl) :
      PopReturnEnv m S₀ retVar retTy dest
        (S₁.stepTo (Ω₂.set (.unnamed u) v_p)
          (applyAssignWriteEnv (S₁.Ω.erase (.var retVar)) Ω₂ dest v_p u (S₁.ρ.erase (progVar retVar))))

theorem PopReturnEnv.preserves_noTmpVars {m : SymMode} {S₀ S' : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (h : PopReturnEnv m S₀ retVar retTy dest S') (hno : S₀.ρ.NoTmpVars) : S'.ρ.NoTmpVars := by
  cases h with
  | mk hmove _ _ _ _ _ _ _ =>
    have hno₁ : _ := hmove.ρ_eq ▸ hno
    exact HLLCEnv.noTmpVars_syncToState
      (HLLCEnv.noTmpVars_applyAssignWriteEnv (HLLCEnv.noTmpVars_erase hno₁ _)) _

theorem PopReturnEnv.preserves_rhoWF {m : SymMode} {S₀ S' : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (h : PopReturnEnv m S₀ retVar retTy dest S') (hwf : S₀.RhoWF) : S'.RhoWF := by
  cases h with
  | mk hmove _ _ _ _ _ _ _ =>
    have hno₁ : _ := hmove.ρ_eq ▸ hwf.no_tmp
    exact EnvState.rhoWF_stepTo _ _
      (HLLCEnv.noTmpVars_applyAssignWriteEnv (HLLCEnv.noTmpVars_erase hno₁ _))

/-- Step result lifted to `EnvState`. -/
inductive StepResultEnv where
  | done (r : Outcome) (S : EnvState)
  | div
  deriving Inhabited

/-- Fuel-indexed big-step statement evaluation on bundled `EnvState`s (`S ⊢_m s ⇝^n res`). -/
inductive StepEvalStmtEnv (m : SymMode) (prog : Prog) : Nat → EnvState → Stmt → StepResultEnv → Prop where
  | zero (S : EnvState) (s : Stmt) :
      StepEvalStmtEnv m prog 0 S s .div
  | reorg {n : Nat} {S₀ S₁ : EnvState} {s : Stmt} {res : StepResultEnv}
      (hreorg : ReorgEnv m S₀ S₁)
      (heval : StepEvalStmtEnv m prog (n + 1) S₁ s res) :
      StepEvalStmtEnv m prog (n + 1) S₀ s res
  | postReorg {n : Nat} {S₀ S₁ S₂ : EnvState} {s : Stmt} {r : Outcome}
      (heval : StepEvalStmtEnv m prog (n + 1) S₀ s (.done r S₁))
      (hreorg : ReorgEnv m S₁ S₂) :
      StepEvalStmtEnv m prog (n + 1) S₀ s (.done r S₂)
  | skip (n : Nat) (S : EnvState) :
      StepEvalStmtEnv m prog (n + 1) S .skip (.done .unit S)
  | seqUnit {n : Nat} {S₀ S₁ : EnvState} {s₀ s₁ : Stmt} {res : StepResultEnv}
      (heval₀ : StepEvalStmtEnv m prog (n + 1) S₀ s₀ (.done .unit S₁))
      (heval₁ : StepEvalStmtEnv m prog (n + 1) S₁ s₁ res) :
      StepEvalStmtEnv m prog (n + 1) S₀ (.seq s₀ s₁) res
  | seqPropagate {n : Nat} {S S' : EnvState} {s₀ s₁ : Stmt} {r : Outcome}
      (hr : r ≠ .unit)
      (heval₀ : StepEvalStmtEnv m prog (n + 1) S s₀ (.done r S')) :
      StepEvalStmtEnv m prog (n + 1) S (.seq s₀ s₁) (.done r S')
  | seqDiv {n : Nat} {S : EnvState} {s₀ s₁ : Stmt}
      (heval₀ : StepEvalStmtEnv m prog (n + 1) S s₀ .div) :
      StepEvalStmtEnv m prog (n + 1) S (.seq s₀ s₁) .div
  | ifTrue {n : Nat} {S S' : EnvState} {op : Operand} {s₀ s₁ : Stmt} {res : StepResultEnv}
      (hcond : EvalOpEnv m S op .true S')
      (heval : StepEvalStmtEnv m prog (n + 1) S' s₀ res) :
      StepEvalStmtEnv m prog (n + 1) S (.ite op s₀ s₁) res
  | ifFalse {n : Nat} {S S' : EnvState} {op : Operand} {s₀ s₁ : Stmt} {res : StepResultEnv}
      (hcond : EvalOpEnv m S op .false S')
      (heval : StepEvalStmtEnv m prog (n + 1) S' s₁ res) :
      StepEvalStmtEnv m prog (n + 1) S (.ite op s₀ s₁) res
  | matchSum {n : Nat} {S : EnvState} {p : Place} {s₀ s₁ s : Stmt} {v : Val} {res : StepResultEnv}
      (hread : ReadPlace S.Ω .imm p v)
      (hbranch : MatchBranchEnv v s₀ s₁ s)
      (heval : StepEvalStmtEnv m prog (n + 1) S s res) :
      StepEvalStmtEnv m prog (n + 1) S (.matchSum p s₀ s₁) res
  | output {n : Nat} {S : EnvState} {p : Place} {v v' : Val}
      (hread : ReadPlace S.Ω .imm p v)
      (hcopy : CopyValEnv m S v v') :
      StepEvalStmtEnv m prog (n + 1) S (.output p) (.done .unit S)
  | assign {n : Nat} {S S' : EnvState} {Ω'' : State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed}
      (hrv : EvalRvalEnv m S rv v S')
      (hres : ResolvePlace S'.Ω .mut p h)
      (hlook : S'.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
      (hupd : S'.Ω.update h v = some Ω'')
      (hfresh : Ω'' (.unnamed u) = none)
      (hsize_p : v_p.sizeof = p.ty.sizeof := by rfl)
      (hsize_v : v.sizeof = p.ty.sizeof := by rfl) :
      StepEvalStmtEnv m prog (n + 1) S (.assign p rv)
        (.done .unit (S'.stepTo (Ω''.set (.unnamed u) v_p) (applyAssignWriteEnv S'.Ω Ω'' p v_p u S'.ρ)))
  | ret (n : Nat) (S : EnvState) :
      StepEvalStmtEnv m prog (n + 1) S .ret (.done .ret S)
  | panic (n : Nat) (S : EnvState) :
      StepEvalStmtEnv m prog (n + 1) S .panic (.done .panic S)
  | brk (n : Nat) (S : EnvState) (i : Nat) :
      StepEvalStmtEnv m prog (n + 1) S (.brk i) (.done (.brk i) S)
  | cont (n : Nat) (S : EnvState) (i : Nat) :
      StepEvalStmtEnv m prog (n + 1) S (.cont i) (.done (.cont i) S)
  | loopBreakInner {n : Nat} {S S' : EnvState} {s : Stmt}
      (heval : StepEvalStmtEnv m prog (n + 1) S s (.done (.brk 0) S')) :
      StepEvalStmtEnv m prog (n + 1) S (.loop s) (.done .unit S')
  | loopBreakOuter {n : Nat} {S S' : EnvState} {s : Stmt} {i : Nat}
      (heval : StepEvalStmtEnv m prog (n + 1) S s (.done (.brk (i + 1)) S')) :
      StepEvalStmtEnv m prog (n + 1) S (.loop s) (.done (.brk i) S')
  | loopContinueInner {n : Nat} {S S' : EnvState} {s : Stmt} {res : StepResultEnv}
      (heval₁ : StepEvalStmtEnv m prog (n + 1) S s (.done (.cont 0) S'))
      (heval₂ : StepEvalStmtEnv m prog n S' (.loop s) res) :
      StepEvalStmtEnv m prog (n + 1) S (.loop s) res
  | loopContinueOuter {n : Nat} {S S' : EnvState} {s : Stmt} {i : Nat}
      (heval : StepEvalStmtEnv m prog (n + 1) S s (.done (.cont (i + 1)) S')) :
      StepEvalStmtEnv m prog (n + 1) S (.loop s) (.done (.cont i) S')
  | loopPanic {n : Nat} {S S' : EnvState} {s : Stmt}
      (heval : StepEvalStmtEnv m prog (n + 1) S s (.done .panic S')) :
      StepEvalStmtEnv m prog (n + 1) S (.loop s) (.done .panic S')
  | loopReturn {n : Nat} {S S' : EnvState} {s : Stmt}
      (heval : StepEvalStmtEnv m prog (n + 1) S s (.done .ret S')) :
      StepEvalStmtEnv m prog (n + 1) S (.loop s) (.done .ret S')
  | loopDiv {n : Nat} {S : EnvState} {s : Stmt}
      (heval : StepEvalStmtEnv m prog (n + 1) S s .div) :
      StepEvalStmtEnv m prog (n + 1) S (.loop s) .div
  | callRet {n : Nat} {S₀ S₁ S₂ S₃ S₄ S₅ : EnvState}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : PassArgsEnv m S₀ (fd.shiftVars S₀.freshVarShift).params args S₁)
      (hinit : InitVarsEnv S₁ (((fd.shiftVars S₀.freshVarShift).retVar, (fd.shiftVars S₀.freshVarShift).retTy) ::
        (fd.shiftVars S₀.freshVarShift).locals) S₂)
      (hbody : StepEvalStmtEnv m prog n S₂ (fd.shiftVars S₀.freshVarShift).body (.done .ret S₃))
      (hdrop : DropVarsEnv m S₃ ((fd.shiftVars S₀.freshVarShift).params ++ (fd.shiftVars S₀.freshVarShift).locals) S₄)
      (hpop : PopReturnEnv m S₄ (fd.shiftVars S₀.freshVarShift).retVar (fd.shiftVars S₀.freshVarShift).retTy dest S₅) :
      StepEvalStmtEnv m prog (n + 1) S₀ (.call dest fnName args) (.done .unit S₅)
  | callPanic {n : Nat} {S₀ S₁ S₂ S₃ : EnvState}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : PassArgsEnv m S₀ (fd.shiftVars S₀.freshVarShift).params args S₁)
      (hinit : InitVarsEnv S₁ (((fd.shiftVars S₀.freshVarShift).retVar, (fd.shiftVars S₀.freshVarShift).retTy) ::
        (fd.shiftVars S₀.freshVarShift).locals) S₂)
      (hbody : StepEvalStmtEnv m prog n S₂ (fd.shiftVars S₀.freshVarShift).body (.done .panic S₃)) :
      StepEvalStmtEnv m prog (n + 1) S₀ (.call dest fnName args) (.done .panic S₃)
  | callDiv {n : Nat} {S₀ S₁ S₂ : EnvState}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : PassArgsEnv m S₀ (fd.shiftVars S₀.freshVarShift).params args S₁)
      (hinit : InitVarsEnv S₁ (((fd.shiftVars S₀.freshVarShift).retVar, (fd.shiftVars S₀.freshVarShift).retTy) ::
        (fd.shiftVars S₀.freshVarShift).locals) S₂)
      (hbody : StepEvalStmtEnv m prog n S₂ (fd.shiftVars S₀.freshVarShift).body .div) :
      StepEvalStmtEnv m prog (n + 1) S₀ (.call dest fnName args) .div

theorem StepEvalStmtEnv.preserves_noTmpVars {m : SymMode} {prog : Prog} {n : Nat}
    {S S' : EnvState} {s : Stmt} {r : Outcome}
    (h : StepEvalStmtEnv m prog n S s (.done r S')) (hno : S.ρ.NoTmpVars) :
    S'.ρ.NoTmpVars := by
  generalize hres : StepResultEnv.done r S' = res at h
  induction h generalizing r S' with
  | zero => cases hres
  | reorg hreorg _ ih =>
    exact ih (hreorg.preserves_noTmpVars hno) hres
  | postReorg _ hreorg ih =>
    cases hres
    exact hreorg.preserves_noTmpVars (ih hno rfl)
  | skip => cases hres; exact hno
  | seqUnit _ _ ih₀ ih₁ =>
    exact ih₁ (ih₀ hno rfl) hres
  | seqPropagate _ _ ih₀ =>
    cases hres; exact ih₀ hno rfl
  | seqDiv => cases hres
  | ifTrue hcond _ ih =>
    exact ih (hcond.ρ_eq ▸ hno) hres
  | ifFalse hcond _ ih =>
    exact ih (hcond.ρ_eq ▸ hno) hres
  | matchSum _ _ _ ih =>
    exact ih hno hres
  | output => cases hres; exact hno
  | assign hrv _ _ _ _ _ _ _ =>
    cases hres
    have hno' := hrv.ρ_eq ▸ hno
    exact HLLCEnv.noTmpVars_syncToState (HLLCEnv.noTmpVars_applyAssignWriteEnv hno') _
  | ret | panic | brk | cont => cases hres; exact hno
  | loopBreakInner _ ih | loopBreakOuter _ ih | loopContinueOuter _ ih | loopPanic _ ih | loopReturn _ ih =>
    cases hres; exact ih hno rfl
  | loopContinueInner _ _ ih₁ ih₂ =>
    exact ih₂ (ih₁ hno rfl) hres
  | loopDiv => cases hres
  | callRet _ hargs hinit _ hdrop hpop ih =>
    cases hres
    exact hpop.preserves_noTmpVars
      (hdrop.preserves_noTmpVars
        (ih (hinit.preserves_noTmpVars (hargs.preserves_noTmpVars hno)) rfl))
  | callPanic _ hargs hinit _ ih =>
    cases hres
    exact ih (hinit.preserves_noTmpVars (hargs.preserves_noTmpVars hno)) rfl
  | callDiv => cases hres

/-- Terminating step-indexed evaluations on `EnvState` are monotone in the step index `n`. -/
theorem StepEvalStmtEnv.mono_done {m : SymMode} {prog : Prog} {n : Nat} {S S' : EnvState} {s : Stmt} {r : Outcome}
    (h : StepEvalStmtEnv m prog n S s (.done r S')) {k : Nat} (hle : n ≤ k) :
    StepEvalStmtEnv m prog k S s (.done r S') := by
  generalize hres : StepResultEnv.done r S' = res at h
  induction h generalizing k r S' with
  | zero => cases hres
  | reorg hreorg _ ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .reorg hreorg (ih (by omega) hres)
  | postReorg _ hreorg ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .postReorg (ih (by omega) rfl) hreorg
  | skip _ S₀ =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .skip k' S₀
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .seqUnit (ih₀ (by omega) rfl) (ih₁ (by omega) hres)
  | seqPropagate hr _ ih₀ =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .seqPropagate hr (ih₀ (by omega) rfl)
  | seqDiv => cases hres
  | ifTrue hcond _ ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .ifTrue hcond (ih (by omega) hres)
  | ifFalse hcond _ ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .ifFalse hcond (ih (by omega) hres)
  | matchSum hread hbranch _ ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .matchSum hread hbranch (ih (by omega) hres)
  | output hread hcopy =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .output hread hcopy
  | assign hrv hres' hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .assign hrv hres' hlook hoverwrite hupd hfresh hsize_p hsize_v
  | ret _ S₀ =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .ret k' S₀
  | panic _ S₀ =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .panic k' S₀
  | brk _ S₀ i =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .brk k' S₀ i
  | cont _ S₀ i =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .cont k' S₀ i
  | loopBreakInner _ ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopBreakInner (ih (by omega) rfl)
  | loopBreakOuter _ ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopBreakOuter (ih (by omega) rfl)
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopContinueInner (ih₁ (by omega) rfl) (ih₂ (by omega) hres)
  | loopContinueOuter _ ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopContinueOuter (ih (by omega) rfl)
  | loopPanic _ ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopPanic (ih (by omega) rfl)
  | loopReturn _ ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopReturn (ih (by omega) rfl)
  | loopDiv => cases hres
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .callRet hfd hargs hinit (ih (by omega) rfl) hdrop hpop
  | callPanic hfd hargs hinit _ ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .callPanic hfd hargs hinit (ih (by omega) rfl)
  | callDiv => cases hres

theorem StepEvalStmtEnv.mono_of_ne_div {m : SymMode} {prog : Prog} {n : Nat} {S : EnvState} {s : Stmt} {res : StepResultEnv}
    (h : StepEvalStmtEnv m prog n S s res) (hne : res ≠ .div) {k : Nat} (hle : n ≤ k) :
    StepEvalStmtEnv m prog k S s res := by
  cases res with
  | div => exact False.elim (hne rfl)
  | done r S' => exact h.mono_done hle

/-- Prepending `ReorgStarEnv m S₀ S₁` to `StepEvalStmtEnv m prog (n + 1) S₁ s res`. -/
theorem StepEvalStmtEnv.reorgStar {m : SymMode} {prog : Prog} {n : Nat}
    {S₀ S₁ : EnvState} {s : Stmt} {res : StepResultEnv}
    (hreorg : ReorgStarEnv m S₀ S₁)
    (heval : StepEvalStmtEnv m prog (n + 1) S₁ s res) :
    StepEvalStmtEnv m prog (n + 1) S₀ s res := by
  induction hreorg with
  | refl _ => exact heval
  | step hhead _ ih => exact .reorg hhead (ih heval)

alias ReorgStarEnv.prepend_stepEvalStmtEnv := StepEvalStmtEnv.reorgStar

/-- Appending `ReorgStarEnv m S₁ S₂` to `StepEvalStmtEnv m prog (n + 1) S₀ s (.done r S₁)`. -/
theorem StepEvalStmtEnv.postReorgStar {m : SymMode} {prog : Prog} {n : Nat}
    {S₀ S₁ S₂ : EnvState} {s : Stmt} {r : Outcome}
    (heval : StepEvalStmtEnv m prog (n + 1) S₀ s (.done r S₁))
    (hreorg : ReorgStarEnv m S₁ S₂) :
    StepEvalStmtEnv m prog (n + 1) S₀ s (.done r S₂) := by
  induction hreorg generalizing S₀ with
  | refl _ => exact heval
  | step hhead _ ih => exact ih (.postReorg heval hhead)

/-- Divergence predicate lifted to `EnvState`. -/
def DivergesEnv (m : SymMode) (prog : Prog) (S : EnvState) (s : Stmt) : Prop :=
  ∀ n, StepEvalStmtEnv m prog n S s .div

/-- Direct place write in an assignment on bundled `EnvState`s. -/
inductive AssignWriteEnv (S₁ : EnvState) (p : Place) (v : Val) : EnvState → Prop where
  | mk {h : Hole} {v_p : Val} {Ω₂ : State} {u : Unnamed}
      (hres : ResolvePlace S₁.Ω .mut p h)
      (hlook : S₁.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
      (hupd : S₁.Ω.update h v = some Ω₂)
      (hfresh : Ω₂ (.unnamed u) = none)
      (hsize_p : v_p.sizeof = p.ty.sizeof := by rfl)
      (hsize_v : v.sizeof = p.ty.sizeof := by rfl) :
      AssignWriteEnv S₁ p v
        (S₁.stepTo (Ω₂.set (.unnamed u) v_p) (applyAssignWriteEnv S₁.Ω Ω₂ p v_p u S₁.ρ))

theorem AssignWriteEnv.preserves_rhoWF {S₁ S₃ : EnvState} {p : Place} {v : Val}
    (h : AssignWriteEnv S₁ p v S₃) (hwf : S₁.RhoWF) : S₃.RhoWF := by
  cases h with
  | mk _ _ _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ (HLLCEnv.noTmpVars_applyAssignWriteEnv hwf.no_tmp)

/-- Variable swap in an assignment on bundled `EnvState`s. -/
inductive AssignSwapVarEnv (x : Var) (p : Place) : EnvState → EnvState → Prop where
  | mk {v v_p : Val} {S₁ : EnvState} {h : Hole} {Ω₂ : State}
      (hfresh : S₁ (.var x) = none)
      (hres : ResolvePlace S₁.Ω .mut p h)
      (hlook : S₁.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
      (hupd : S₁.Ω.update h v = some Ω₂)
      (hsize_p : v_p.sizeof = p.ty.sizeof := by rfl)
      (hsize_v : v.sizeof = p.ty.sizeof := by rfl) :
      AssignSwapVarEnv x p
        (S₁.stepTo (S₁.Ω.set (.var x) v)
          (match evalVal S₁.Ω S₁.ρ v with | some hv => S₁.ρ.set (progVar x) hv | none => S₁.ρ))
        (S₁.stepTo (Ω₂.set (.var x) v_p)
          (let ρ_x := match evalVal S₁.Ω S₁.ρ v_p with | some hv_p => S₁.ρ.set (progVar x) hv_p | none => S₁.ρ
           match Ω₂ (.var p.rootVar) >>= evalVal Ω₂ ρ_x with
           | some hv_root => ρ_x.set (progVar p.rootVar) hv_root
           | none => ρ_x))

/-- Relational lifting of `StateRelEnv` to `StepResultEnv`. -/
inductive StepResultRelEnv : StepResultEnv → StepResultEnv → Prop where
  | done {r : Outcome} {S₀ S₁ : EnvState} (hrel : StateRelEnv S₀ S₁) :
      StepResultRelEnv (.done r S₀) (.done r S₁)
  | div :
      StepResultRelEnv .div .div

theorem StepResultRelEnv.refl (res : StepResultEnv) : StepResultRelEnv res res := by
  cases res with
  | div => exact .div
  | done r S => exact .done (StateRelEnv.refl S)

theorem StepResultRelEnv.trans {res₀ res₁ res₂ : StepResultEnv}
    (h₀₁ : StepResultRelEnv res₀ res₁) (h₁₂ : StepResultRelEnv res₁ res₂) :
    StepResultRelEnv res₀ res₂ := by
  cases h₀₁ with
  | div => cases h₁₂; exact .div
  | done hrel₀₁ =>
    cases h₁₂ with
    | done hrel₁₂ => exact .done (StateRelEnv.trans hrel₀₁ hrel₁₂)

end LeanDev.LLBCSharp
