/-
  ITree-Instrumented State Refinement (`RefinementITree`)
  First-order `SemEnv E` / `ITree` continuation transformers for `ToAbs`,
  `MergeAbs`, and `StateRel` (`HLLC`-free, zero `tmpVar`/`letTuple`).
-/
import LeanDev.LLBCSharp.Basic.RefinementBase
import LeanDev.LLBCSharp.Basic.EnvStateITree

namespace LeanDev.LLBCSharp

open LeanDev.ITree (Effect ITree BaseE SumE)

/-- Continuation transformer type over semantic environments `SemEnv E` and `ITree (BaseE ⊕ₑ E)`. -/
abbrev ContITree (E : Effect) (R : Type) := SemEnv E → ITree (BaseE ⊕ₑ E) R

/-! ## 1. Fallible Hole/Value Reading & Symbolic Binding on `SemEnv E` -/

/-- Read a `Hole` directly from `SemEnv E`, panicking on unbound keys or tag/shape mismatch. -/
def evalHoleITree {E : Effect} : Hole → Option (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal)
  | .id x =>
    some (fun ρ =>
      match ρ.getVar (identKey x) with
      | some dv => .ret dv
      | none => ITree.panic)
  | .abs _ _ => none
  | .step h .borrowMut | .step h .loanShr => evalHoleITree h
  | .step h .fst =>
    (evalHoleITree h).map (fun f ρ =>
      ITree.bind (f ρ) (fun | .pair a _ => .ret a | _ => ITree.panic))
  | .step h .snd =>
    (evalHoleITree h).map (fun f ρ =>
      ITree.bind (f ρ) (fun | .pair _ b => .ret b | _ => ITree.panic))
  | .step h .left =>
    (evalHoleITree h).map (fun f ρ =>
      ITree.bind (f ρ) (fun | .inl a => .ret a | _ => ITree.panic))
  | .step h .right =>
    (evalHoleITree h).map (fun f ρ =>
      ITree.bind (f ρ) (fun | .inr b => .ret b | _ => ITree.panic))

theorem evalHoleITree_ne_none {E : Effect} {h : Hole} (hnot : h.insideAbs = Bool.false) :
    ∃ f, evalHoleITree (E := E) h = some f := by
  induction h with
  | id _ => exact ⟨_, rfl⟩
  | abs _ _ => simp [Hole.insideAbs] at hnot
  | step h δ ih =>
    simp only [Hole.insideAbs] at hnot
    obtain ⟨f, hf⟩ := ih hnot
    cases δ <;> simp [evalHoleITree, hf]

/-- State-aware hole reading on `(Ω, SemEnv E)` mirroring `holeToExprStateHLLC`. -/
def holeToITreeState {E : Effect} (Ω : State) (h : Hole) :
    Option (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) :=
  match (Ω.lookup h).map Val.stripLoans with
  | some (.sym σ _) | some (.borrowMut _ (.sym σ _)) =>
    some (fun ρ =>
      match ρ.getVar (.sym σ) with
      | some dv => .ret dv
      | none => ITree.panic)
  | some (.bot _) | some (.loanMut _ _) | none => none
  | _ => evalHoleITree h

/-- Functional update of a `Hole` on `SemEnv E`, returning `(root_ident, updated_value_reader)`. -/
def holeUpdateITree {E : Effect} :
    Hole → (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) →
      Option (Ident × (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal))
  | .id x, rhs => some (x, rhs)
  | .abs _ _, _ => none
  | .step h .borrowMut, rhs | .step h .loanShr, rhs => holeUpdateITree h rhs
  | .step h .left, rhs =>
    holeUpdateITree h (fun ρ => ITree.bind (rhs ρ) (fun dv => .ret (.inl dv)))
  | .step h .right, rhs =>
    holeUpdateITree h (fun ρ => ITree.bind (rhs ρ) (fun dv => .ret (.inr dv)))
  | .step h .fst, rhs =>
    match evalHoleITree h with
    | some f_h =>
      holeUpdateITree h (fun ρ =>
        ITree.bind (rhs ρ) fun rhs_v =>
          ITree.bind (f_h ρ) fun
            | .pair _ b => .ret (.pair rhs_v b)
            | _ => ITree.panic)
    | none => none
  | .step h .snd, rhs =>
    match evalHoleITree h with
    | some f_h =>
      holeUpdateITree h (fun ρ =>
        ITree.bind (rhs ρ) fun rhs_v =>
          ITree.bind (f_h ρ) fun
            | .pair a _ => .ret (.pair a rhs_v)
            | _ => ITree.panic)
    | none => none

theorem holeUpdateITree_ne_none {E : Effect} {h : Hole} (hna : h.insideAbs = Bool.false)
    (rhs : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) :
    ∃ x f, holeUpdateITree h rhs = some (x, f) := by
  induction h generalizing rhs with
  | id x => exact ⟨x, rhs, rfl⟩
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h δ ih =>
    have hna' : h.insideAbs = Bool.false := hna
    obtain ⟨_, hf_h⟩ := evalHoleITree_ne_none (E := E) hna'
    cases δ <;> simp only [holeUpdateITree, hf_h] <;> exact ih hna' _

theorem holeToITreeState_ne_none_borrowMut {E : Effect} {Ω : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hna : h.insideAbs = Bool.false) (hbor : Ω.lookup h = some (.borrowMut ℓ v)) :
    ∃ f_v, holeToITreeState (E := E) Ω h = some f_v := by
  obtain ⟨f_h, hf_h⟩ := evalHoleITree_ne_none (E := E) hna
  dsimp only [holeToITreeState]
  rw [hbor]; dsimp only [Option.map_some, Val.stripLoans]
  cases v with
  | sym _ _ => exact ⟨_, rfl⟩
  | _ => exact ⟨f_h, hf_h⟩

/-- Fuel-free relational translation of an LLBC# `Val` in state `Ω` into an `ITree` reader
    on `SemEnv E`, chasing both `.borrowShr ℓ` and `.borrowRes ℓ` in `Ω`. -/
inductive TranslateValITree {E : Effect} (Ω : State) :
    Val → (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) → Prop where
  | lit (l : Lit) :
      TranslateValITree Ω (.lit l) (fun _ => .ret (.lit (evalLitData l)))
  | rawPtr (bi off : Nat) (τ : Ty) :
      TranslateValITree Ω (.rawPtr bi off τ) (fun _ => .ret (.rawPtr bi off))
  | sym (σ : SymId) (τ : Ty) :
      TranslateValITree Ω (.sym σ τ)
        (fun ρ => match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.panic)
  | pair {v₀ v₁ : Val} {f₀ f₁ : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (h₀ : TranslateValITree Ω v₀ f₀)
      (h₁ : TranslateValITree Ω v₁ f₁) :
      TranslateValITree Ω (.pair v₀ v₁)
        (fun ρ => ITree.bind (f₀ ρ) (fun dv₀ => ITree.bind (f₁ ρ) (fun dv₁ => .ret (.pair dv₀ dv₁))))
  | left {v : Val} (τ : Ty) {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (h : TranslateValITree Ω v f) :
      TranslateValITree Ω (.left v τ)
        (fun ρ => ITree.bind (f ρ) (fun dv => .ret (.inl dv)))
  | right {v : Val} (τ : Ty) {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (h : TranslateValITree Ω v f) :
      TranslateValITree Ω (.right v τ)
        (fun ρ => ITree.bind (f ρ) (fun dv => .ret (.inr dv)))
  | borrowMut (ℓ : Loan) {v : Val} {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (h : TranslateValITree Ω v f) :
      TranslateValITree Ω (.borrowMut ℓ v) f
  | loanShr (ℓ : Loan) {v : Val} {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (h : TranslateValITree Ω v f) :
      TranslateValITree Ω (.loanShr ℓ v) f
  | borrowShr {ℓ : Loan} (τ : Ty) {w : Val} {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (hfind : Ω.findSharedLoanVal? ℓ = some w)
      (hw : TranslateValITree Ω w f) :
      TranslateValITree Ω (.borrowShr ℓ τ) f
  | borrowRes {ℓ : Loan} (τ : Ty) {w : Val} {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (hfind : Ω.findSharedLoanVal? ℓ = some w)
      (hw : TranslateValITree Ω w f) :
      TranslateValITree Ω (.borrowRes ℓ τ) f
  | bot (τ : Ty) :
      TranslateValITree Ω (.bot τ) (fun _ => .ret (defaultDataVal τ))
  | loanMut (ℓ : Loan) (τ : Ty) :
      TranslateValITree Ω (.loanMut ℓ τ) (fun _ => .ret (defaultDataVal τ))
  | ignored (τ : Ty) :
      TranslateValITree Ω (.ignored τ) (fun _ => .ret (defaultDataVal τ))

/-- Read hole `h` in state `Ω`, falling back to `TranslateValITree Ω v` when `holeToITreeState Ω h = none`. -/
inductive HoleOrValITree {E : Effect} (Ω : State) (h : Hole) (v : Val) :
    (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) → Prop where
  | someHole {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (hsome : holeToITreeState Ω h = some f) :
      HoleOrValITree Ω h v f
  | noneHole {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (hnone : holeToITreeState (E := E) Ω h = none)
      (htr : TranslateValITree Ω v f) :
      HoleOrValITree Ω h v f

/-- Recursively bind any `.sym σ _` inside `v` from concrete `dv : DataVal` into `SemEnv E` around `k`. -/
def bindValSymsValITree {E : Effect} {R : Type} : Val → DataVal → ContITree E R → ContITree E R
  | .sym σ _, dv, k => fun ρ => k (ρ.setVar (.sym σ) dv)
  | .pair v₀ v₁, .pair dv₀ dv₁, k =>
    bindValSymsValITree v₀ dv₀ (bindValSymsValITree v₁ dv₁ k)
  | .pair _ _, _, _ => fun _ => ITree.panic
  | .left v _, .inl dv, k => bindValSymsValITree v dv k
  | .left _ _, _, _ => fun _ => ITree.panic
  | .right v _, .inr dv, k => bindValSymsValITree v dv k
  | .right _ _, _, _ => fun _ => ITree.panic
  | .borrowMut _ v, dv, k => bindValSymsValITree v dv k
  | .loanShr _ v, dv, k => bindValSymsValITree v dv k
  | _, _, k => k

/-- Evaluate `m_val ρ` and bind all symbolic values in `v` around continuation `k`. -/
def bindValSymsITree {E : Effect} {R : Type} (v : Val)
    (m_val : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) (k : ContITree E R) : ContITree E R :=
  fun ρ => ITree.bind (m_val ρ) (fun dv => bindValSymsValITree v dv k ρ)

/-! ## 2. Region Abstraction Closure Synthesis (`ToAbsITree`, `MergeAbsITree`, `synthesizeAbsPermITree`) -/

/-- Reconstruct a borrowed `DataVal` inside `ToAbsITree.mutBorrow` by plugging
    active `.loanMut` inputs from `table` into `.loanMut` positions of `v`
    and returning `dv` unchanged on loan-free subtrees. -/
def reconstructBorrowedValITree {E : Effect} :
    Val → DataVal → List ((Loan × DataTy) × DataVal) → ITree (BaseE ⊕ₑ E) DataVal
  | .loanMut ℓ τ, _, table => .ret (lookupLoanDataVal table (ℓ, eraseTyData τ))
  | .pair v₀ v₁, dv, table =>
    if (v₀.activeLoansMutI ++ v₁.activeLoansMutI).isEmpty then
      .ret dv
    else
      match dv with
      | .pair dv₀ dv₁ =>
        ITree.bind (reconstructBorrowedValITree v₀ dv₀ table) fun r₀ =>
          ITree.bind (reconstructBorrowedValITree v₁ dv₁ table) fun r₁ =>
            .ret (.pair r₀ r₁)
      | _ => ITree.panic
  | .left v _, dv, table =>
    if v.activeLoansMutI.isEmpty then
      .ret dv
    else
      match dv with
      | .inl dv' =>
        ITree.bind (reconstructBorrowedValITree v dv' table) fun r => .ret (.inl r)
      | _ => ITree.panic
  | .right v _, dv, table =>
    if v.activeLoansMutI.isEmpty then
      .ret dv
    else
      match dv with
      | .inr dv' =>
        ITree.bind (reconstructBorrowedValITree v dv' table) fun r => .ret (.inr r)
      | _ => ITree.panic
  | .borrowMut _ v, dv, table => reconstructBorrowedValITree v dv table
  | .loanShr _ v, dv, table => reconstructBorrowedValITree v dv table
  | _, dv, _ => .ret dv

/-- Extract each active `.borrowMut` leaf of `v` from `dv` in the left-to-right order of
    `v.activeBorrowsMutI`, plugging `.loanMut` inputs from `table` into inner `.loanMut` positions. -/
def extractBorrowsMutITree {E : Effect} :
    Val → DataVal → List ((Loan × DataTy) × DataVal) → ITree (BaseE ⊕ₑ E) (List DataVal)
  | .borrowMut _ w, dv, table =>
    ITree.bind (reconstructBorrowedValITree w dv table) fun r => .ret [r]
  | .pair v₀ v₁, dv, table =>
    match dv with
    | .pair dv₀ dv₁ =>
      ITree.bind (extractBorrowsMutITree v₀ dv₀ table) fun rs₀ =>
        ITree.bind (extractBorrowsMutITree v₁ dv₁ table) fun rs₁ =>
          .ret (rs₀ ++ rs₁)
    | _ => ITree.panic
  | .left v _, dv, table =>
    match dv with
    | .inl dv' => extractBorrowsMutITree v dv' table
    | _ => ITree.panic
  | .right v _, dv, table =>
    match dv with
    | .inr dv' => extractBorrowsMutITree v dv' table
    | _ => ITree.panic
  | .loanShr _ v, dv, table => extractBorrowsMutITree v dv table
  | _, _, _ => .ret []

/-- Synthesize the `SemEnv E` backward-closure update for `ToAbsITree.mutBorrow`. -/
def synthesizeToAbsMutBorrowITree {E : Effect} {R : Type}
    (m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal)
    (v : Val) (As : List RegionAbs) (absId : AbsId) (k : ContITree E R) : ContITree E R :=
  let loansTyped := (As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutData
  fun ρ =>
    ITree.bind (m_u ρ) fun dv_u =>
      let back : BackClosure E := fun inVals =>
        ITree.bind (reconstructBorrowedValITree v dv_u (loansTyped.zip inVals)) fun out_dv =>
          .ret [out_dv]
      k (ρ.setBack absId back)

/-- Synthesize the `SemEnv E` backward-closure update for `ToAbsITree.sharedLoan`. -/
def synthesizeToAbsSharedLoanITree {E : Effect} {R : Type}
    (m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal)
    (v : Val) (absId : AbsId) (k : ContITree E R) : ContITree E R :=
  let loansTyped := v.activeLoansMutData
  fun ρ =>
    ITree.bind (m_u ρ) fun dv_u =>
      let back : BackClosure E := fun inVals =>
        extractBorrowsMutITree v dv_u (loansTyped.zip inVals)
      k (ρ.setBack absId back)

/-- Continuation-transforming value-to-abstraction judgment (`: Prop`) over `SemEnv E`,
    carrying the synthesized continuation `k_out : ContITree E R` (zero `.later`s). -/
inductive ToAbsITree {E : Effect} {R : Type} :
    (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) → Val → List RegionAbs →
      ContITree E R → ContITree E R → Prop where
  | empty {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {v : Val} {k : ContITree E R}
      (hplain : v.hasNoLoansOrBorrows = Bool.true) :
      ToAbsITree m_u v [] k k
  | plain {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} (absId : AbsId)
      (regions : List RegionVar) {v : Val} {k : ContITree E R}
      (hplain : v.isPlainVal = Bool.true) :
      ToAbsITree m_u v [{ absId := absId, regions := regions, vals := [v] }] k
        (fun ρ => k (ρ.setBack absId (fun _ => .ret [])))
  | sumLeft {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {v' : Val} {τ₁ : Ty}
      {As : List RegionAbs} {k k_out : ContITree E R}
      (hinner : ToAbsITree
        (fun ρ => ITree.bind (m_u ρ) (fun | .inl dv' => .ret dv' | _ => ITree.panic))
        v' As k k_out) :
      ToAbsITree m_u (.left v' τ₁) As k k_out
  | sumRight {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {v' : Val} {τ₀ : Ty}
      {As : List RegionAbs} {k k_out : ContITree E R}
      (hinner : ToAbsITree
        (fun ρ => ITree.bind (m_u ρ) (fun | .inr dv' => .ret dv' | _ => ITree.panic))
        v' As k k_out) :
      ToAbsITree m_u (.right v' τ₀) As k k_out
  | pair {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {v_l v_r : Val}
      {As_l As_r : List RegionAbs} {k k_r k_out : ContITree E R}
      (hl : ToAbsITree
        (fun ρ => ITree.bind (m_u ρ) (fun | .pair dv_l _ => .ret dv_l | _ => ITree.panic))
        v_l As_l k_r k_out)
      (hr : ToAbsITree
        (fun ρ => ITree.bind (m_u ρ) (fun | .pair _ dv_r => .ret dv_r | _ => ITree.panic))
        v_r As_r k k_r)
      (hdisj : ∀ id ∈ As_l.map RegionAbs.absId, id ∉ As_r.map RegionAbs.absId) :
      ToAbsITree m_u (.pair v_l v_r) (As_l ++ As_r) k k_out
  | sharedBorrow {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} (absId : AbsId)
      (regions : List RegionVar) (ℓ : Loan) (τ : Ty) {k : ContITree E R} :
      ToAbsITree m_u (.borrowShr ℓ τ)
        [{ absId := absId, regions := regions, vals := [.borrowShr ℓ τ] }] k
        (fun ρ => k (ρ.setBack absId (fun _ => .ret [])))
  | sharedLoan {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} (absId : AbsId)
      (regions : List RegionVar) (ℓ : Loan) (v : Val) {k : ContITree E R} :
      ToAbsITree m_u (.loanShr ℓ v)
        [{ absId := absId, regions := regions, vals := [.loanShr ℓ v] }] k
        (synthesizeToAbsSharedLoanITree m_u v absId k)
  | mutLoan {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} (absId : AbsId)
      (regions : List RegionVar) (ℓ : Loan) (τ : Ty := .int) {k : ContITree E R} :
      ToAbsITree m_u (.loanMut ℓ τ)
        [{ absId := absId, regions := regions, vals := [.loanMut ℓ τ] }] k
        (fun ρ => k (ρ.setBack absId (fun _ => .ret [])))
  | mutBorrow {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {ℓ : Loan} {v : Val}
      {As : List RegionAbs} (absId : AbsId) (regions : List RegionVar) {τ : Ty} {k : ContITree E R}
      (hnoBorBot : v.hasNoBorrowsOrBot = Bool.true)
      (hinner : ToAbs v As)
      (hnotMem : absId ∉ As.map RegionAbs.absId)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption) :
      ToAbsITree m_u (.borrowMut ℓ v)
        [{ absId := absId
           regions := regions
           vals := .borrowMut ℓ (.ignored τ) :: As.flatMap RegionAbs.vals }]
        k (synthesizeToAbsMutBorrowITree m_u v As absId k)

theorem ToAbsITree.toToAbs {E : Effect} {R : Type}
    {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {v : Val} {As : List RegionAbs}
    {k k_out : ContITree E R} (h : ToAbsITree m_u v As k k_out) : ToAbs v As := by
  induction h with
  | empty hplain => exact .empty hplain
  | plain absId regions hplain => exact .plain absId regions hplain
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ihl ihr => exact .pair ihl ihr hdisj
  | sharedBorrow absId regions ℓ τ => exact .sharedBorrow absId regions ℓ τ
  | sharedLoan absId regions ℓ v => exact .sharedLoan absId regions ℓ v
  | mutLoan absId regions ℓ τ => exact .mutLoan absId regions ℓ τ
  | mutBorrow absId regions hnoBor hinner hnotMem hsize hty =>
    exact .mutBorrow absId regions hnoBor hinner hnotMem hsize hty

theorem ToAbsITree.nodup_absId {E : Effect} {R : Type}
    {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {v : Val} {As : List RegionAbs}
    {k k_out : ContITree E R} (h : ToAbsITree m_u v As k k_out) :
    (As.map RegionAbs.absId).Nodup :=
  h.toToAbs.nodup_absId

theorem ToAbs.toITree {E : Effect} {R : Type} {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ∀ (m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) (k : ContITree E R),
      ∃ k_out, ToAbsITree m_u v As k k_out := by
  induction h with
  | empty hplain => intro m_u k; exact ⟨k, .empty hplain⟩
  | plain absId regions hplain => intro m_u k; exact ⟨_, .plain absId regions hplain⟩
  | sumLeft _ ih =>
    intro m_u k
    obtain ⟨k_out, h_out⟩ := ih _ k
    exact ⟨k_out, .sumLeft h_out⟩
  | sumRight _ ih =>
    intro m_u k
    obtain ⟨k_out, h_out⟩ := ih _ k
    exact ⟨k_out, .sumRight h_out⟩
  | pair _ _ hdisj ihl ihr =>
    intro m_u k
    obtain ⟨k_r, h_r⟩ := ihr _ k
    obtain ⟨k_out, h_out⟩ := ihl _ k_r
    exact ⟨k_out, .pair h_out h_r hdisj⟩
  | sharedBorrow absId regions ℓ τ => intro m_u k; exact ⟨_, .sharedBorrow absId regions ℓ τ⟩
  | sharedLoan absId regions ℓ v => intro m_u k; exact ⟨_, .sharedLoan absId regions ℓ v⟩
  | mutLoan absId regions ℓ τ => intro m_u k; exact ⟨_, .mutLoan absId regions ℓ τ⟩
  | mutBorrow absId regions hnoBor hinner hnotMem hsize hty =>
    intro m_u k
    exact ⟨_, .mutBorrow absId regions hnoBor hinner hnotMem hsize hty⟩

/-- Synthesize the `SemEnv E` backward-closure transformer for `MergeAbs A₀ A₁ A` around `k`
    (zero `.later`s). -/
def synthesizeMergeAbsITree {E : Effect} {R : Type} (A₀ A₁ A : RegionAbs)
    (k : ContITree E R) : ContITree E R :=
  fun ρ =>
    match ρ.getBack A₁.absId, ρ.getBack A₀.absId with
    | some back₁, some back₀ =>
      let back : BackClosure E := fun inVals =>
        let inTable := A.loansMutData.zip inVals
        let argsFor₁ := A₁.loansMutData.map (lookupLoanDataVal inTable)
        ITree.bind (back₁ argsFor₁) fun outVals₁ =>
          let outTable₁ := A₁.borrowsMutData.zip outVals₁
          let argsFor₀ := A₀.loansMutData.map (lookupLoanDataVal (outTable₁ ++ inTable))
          ITree.bind (back₀ argsFor₀) fun outVals₀ =>
            let outTable₀ := A₀.borrowsMutData.zip outVals₀
            let mergedOutVals := A.borrowsMutData.map (lookupLoanDataVal (outTable₀ ++ outTable₁))
            .ret mergedOutVals
      k (ρ.setBack A.absId back)
    | _, _ => ITree.panic

/-- Continuation-transforming region abstraction merge judgment (`: Prop`) over `SemEnv E`. -/
inductive MergeAbsITree {E : Effect} {R : Type} (A₀ A₁ A : RegionAbs) (k : ContITree E R) :
    ContITree E R → Prop where
  | mk (hmerge : MergeAbs A₀ A₁ A) :
      MergeAbsITree A₀ A₁ A k (synthesizeMergeAbsITree A₀ A₁ A k)

theorem MergeAbsITree.toMergeAbs {E : Effect} {R : Type} {A₀ A₁ A : RegionAbs}
    {k k_out : ContITree E R} (h : MergeAbsITree A₀ A₁ A k k_out) : MergeAbs A₀ A₁ A := by
  cases h with
  | mk hmerge => exact hmerge

/-- Synthesize the `SemEnv E` backward-closure wrapper for `StateRelITree.absPerm` when permuting
    `A.vals` to `vals'` (zero `.later`s). -/
def synthesizeAbsPermITree {E : Effect} {R : Type} (A : RegionAbs) (vals' : List Val)
    (k : ContITree E R) : ContITree E R :=
  let A' : RegionAbs := { A with vals := vals' }
  fun ρ =>
    match ρ.getBack A.absId with
    | some backA =>
      let back : BackClosure E := fun inVals' =>
        let inTable' := A'.loansMutData.zip inVals'
        let argsForA := A.loansMutData.map (lookupLoanDataVal inTable')
        ITree.bind (backA argsForA) fun outVals =>
          let outTable := A.borrowsMutData.zip outVals
          let outVals' := A'.borrowsMutData.map (lookupLoanDataVal outTable)
          .ret outVals'
      k (ρ.setBack A.absId back)
    | none => ITree.panic

/-! ## 3. Unguarded Core Refinement (`StateRelCoreI`) & `StateRelITree` -/

/-- Unguarded structural core of `StateRelITree` (mirroring `StateRelCore` without `HLLC`). -/
inductive StateRelCoreI : State → State → Prop where
  | refl (Ω : State) : StateRelCoreI Ω Ω
  | trans {Ω₀ Ω₁ Ω₂ : State}
      (h₀₁ : StateRelCoreI Ω₀ Ω₁) (h₁₂ : StateRelCoreI Ω₁ Ω₂) :
      StateRelCoreI Ω₀ Ω₂
  | toSymbolic {Ω_l Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
      (hlook : Ω_l.lookup h = some v) (hplain : v.isPlainVal = Bool.true)
      (hfresh : Ω_l.FreshSym σ) (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
      (hsize : v.sizeof = τ.sizeof := by rfl) (hty : v.ty = τ := by first | rfl | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelCoreI Ω_l Ω_r
  | moveValue {Ω_l Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
      (hlook : Ω_l.lookup h = some v) (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : Ω_l.update h (.bot τ) = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl) (hnotBot : v.isBot = Bool.false := by decide)
      (hty : EqUpToRegions (stateValTy Ω_l v) τ := by first | exact .refl _ | decide | assumption) :
      StateRelCoreI Ω_l (Ω₁.set (.unnamed u) v)
  | toAbs {Ω_l : State} {u : Unnamed} {v : Val} {As : List RegionAbs}
      (hlook : Ω_l (.unnamed u) = some v) (htoAbs : ToAbs v As)
      (hnodup : (As.map RegionAbs.absId).Nodup) (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId) :
      StateRelCoreI Ω_l ((Ω_l.erase (.unnamed u)).pushAbsList As)
  | mergeAbs {Ω_l : State} {A₀ A₁ A : RegionAbs}
      (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId) (hmerge : MergeAbs A₀ A₁ A)
      (huniq₀ : Ω_l.UniqueAbsAt A₀.absId := by first | trivial | decide)
      (huniq₁ : Ω_l.UniqueAbsAt A₁.absId := by first | trivial | decide)
      (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId := by decide)
      (hnoDupShr : ∀ ℓ : Loan, A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
      (hnoDupMut : ∀ ℓ : Loan, A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false) :
      StateRelCoreI Ω_l (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)
  | clearAbs {Ω_l : State} {A : RegionAbs}
      (hA : Ω_l.findAbs? A.absId = some A) (hempty : A.vals = [])
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelCoreI Ω_l (Ω_l.removeAbs A.absId)
  | freshMutLoan {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
      (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide)
      (hty : EqUpToRegions (stateValTy Ω_l v) τ := by first | exact .refl _ | decide | assumption) :
      StateRelCoreI Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ v))
  | freshSharedLoan {Ω_l Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan}
      (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
      (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w := by rintro _ _ ⟨⟩)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr := by rintro _ ⟨⟩)
      (hcan : v.canTakeImmBor = Bool.true := by decide) :
      StateRelCoreI Ω_l Ω_r
  | reborrowMutBorrow {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
      (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hty : EqUpToRegions (stateValTy Ω_l v) τ := by first | exact .refl _ | decide | assumption) :
      StateRelCoreI Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
  | freshSharedBorrow {Ω_l : State} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed} {τ : Ty}
      (hlook : Ω_l.lookup h = some (.loanShr ℓ v)) (hfreshAnon : Ω_l (.unnamed u) = none)
      (hty : EqUpToRegions v.ty τ := by first | exact .refl _ | decide | assumption) :
      StateRelCoreI Ω_l (Ω_l.set (.unnamed u) (.borrowShr ℓ τ))
  | reborrowSharedLoan {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
      (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁) (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
      (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀) (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀) := by left; rfl)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃ := by first | exact .nil _ | assumption) :
      StateRelCoreI Ω_l
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
  | absEndSharedLoan {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hinAbs : h.insideAbs = Bool.true) (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ) (hupd : Ω_l.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ) (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelCoreI Ω_l Ω_r
  | absEndDupSharedBorrow {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
      (hloan : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan))
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelCoreI Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf))
  | reborrowSharedBorrow {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
      (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁) (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
      (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r := by first | exact .nil _ | assumption) :
      StateRelCoreI Ω_l
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
  | absClearValue {Ω_l : State} {A : RegionAbs} {v : Val} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A) (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hvals : A.vals = pre ++ [v] ++ suf) (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelCoreI Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf))
  | absDeconstructPair {Ω_l : State} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
      (hplain₀ : v₀.hasNoBorrows = Bool.true := by decide) (hplain₁ : v₁.hasNoBorrows = Bool.true := by decide)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelCoreI Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf))
  | absDeconstructSum {Ω_l : State} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A) (hw : w = .left v τ ∨ w = .right v τ)
      (hvals : A.vals = pre ++ [w] ++ suf) (hplain : v.hasNoBorrows = Bool.true := by decide)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelCoreI Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf))
  | anonValue {Ω_l : State} {u : Unnamed} {v : Val}
      (hfreshAnon : Ω_l (.unnamed u) = none) (hclear : v.isAnonClearable = Bool.true) :
      StateRelCoreI Ω_l (Ω_l.set (.unnamed u) v)
  | absPerm {Ω_l : State} {A : RegionAbs} {vals' : List Val}
      (hA : Ω_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelCoreI Ω_l (Ω_l.updateAbsVals A.absId vals')
  | substLoan {Ω_l : State} {ℓ_new ℓ_old : Loan}
      (hfresh : Ω_l.FreshLoan ℓ_new) (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
      StateRelCoreI Ω_l (Ω_l.substLoan ℓ_new ℓ_old)
  | botCongr {Ω_l Ω_r : State} {h : Hole} {τ₁ τ₂ : Ty}
      (hlook : Ω_l.lookup h = some (.bot τ₁)) (hupd : Ω_l.update h (.bot τ₂) = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelCoreI Ω_l Ω_r
  | borrowCongr {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {τ₁ τ₂ : Ty} {v₁ v₂ : Val}
      (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
            (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
      (hlook : Ω_l.lookup h = some v₁) (hupd : Ω_l.update h v₂ = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelCoreI Ω_l Ω_r

/-- Step-by-step ITree continuation transformer for `StateRel`:
    given `Ω_l ≤ Ω_r` and continuation `k_r` for `Ω_r`, synthesizes continuation `k_l` for `Ω_l`. -/
inductive StateRelITree {E : Effect} {R : Type} :
    State → State → ContITree E R → ContITree E R → Prop where
  | refl (Ω : State) (k : ContITree E R) :
      StateRelITree Ω Ω k k
  | trans {Ω₀ Ω₁ Ω₂ : State} {k₀ k₁ k₂ : ContITree E R}
      (h₀₁ : StateRelITree Ω₀ Ω₁ k₁ k₀)
      (h₁₂ : StateRelITree Ω₁ Ω₂ k₂ k₁) :
      StateRelITree Ω₀ Ω₂ k₂ k₀
  | toSymbolic {Ω_l Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
      {k_r : ContITree E R} {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (hlook : Ω_l.lookup h = some v) (hplain : v.isPlainVal = Bool.true)
      (hfresh : Ω_l.FreshSym σ) (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
      (he : HoleOrValITree Ω_l h v f_v)
      (hsize : v.sizeof = τ.sizeof := by rfl) (hty : v.ty = τ := by first | rfl | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelITree Ω_l Ω_r k_r (fun ρ => ITree.bind (f_v ρ) (fun dv => k_r (ρ.setVar (.sym σ) dv)))
  | moveValue {Ω_l Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
      {k_r : ContITree E R} {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (hlook : Ω_l.lookup h = some v) (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : Ω_l.update h (.bot τ) = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none)
      (he : HoleOrValITree Ω_l h v f_v)
      (hsize : v.sizeof = τ.sizeof := by rfl) (hnotBot : v.isBot = Bool.false := by decide)
      (hty : EqUpToRegions (stateValTy Ω_l v) τ := by first | exact .refl _ | decide | assumption) :
      StateRelITree Ω_l (Ω₁.set (.unnamed u) v) k_r
        (fun ρ => ITree.bind (f_v ρ) (fun dv => k_r (ρ.setVar (.anon u) dv)))
  | toAbs {Ω_l : State} {u : Unnamed} {v : Val} {As : List RegionAbs} {k_r k_l : ContITree E R}
      (hlook : Ω_l (.unnamed u) = some v)
      (htoAbs : ToAbsITree
        (fun ρ => match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.panic)
        v As k_r k_l)
      (hnodup : (As.map RegionAbs.absId).Nodup)
      (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId) :
      StateRelITree Ω_l ((Ω_l.erase (.unnamed u)).pushAbsList As) k_r k_l
  | mergeAbs {Ω_l : State} {A₀ A₁ A : RegionAbs} {k_r k_l : ContITree E R}
      (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId) (hmerge : MergeAbsITree A₀ A₁ A k_r k_l)
      (huniq₀ : Ω_l.UniqueAbsAt A₀.absId := by first | trivial | decide)
      (huniq₁ : Ω_l.UniqueAbsAt A₁.absId := by first | trivial | decide)
      (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId := by decide)
      (hnoDupShr : ∀ ℓ : Loan,
        A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂)
      (hnoDupMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂)
      (hnoUncancMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
          A.containsLoanMut ℓ = Bool.false :=
        by intro _ h₀ h₁; rw [h₀] at *; cases h₁) :
      StateRelITree Ω_l (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) k_r k_l
  | clearAbs {Ω_l : State} {A : RegionAbs} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A) (hempty : A.vals = [])
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelITree Ω_l (Ω_l.removeAbs A.absId) k_r k_r
  | freshMutLoan {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
      {k_r : ContITree E R} {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
      (he : HoleOrValITree Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide)
      (hty : EqUpToRegions (stateValTy Ω_l v) τ := by first | exact .refl _ | decide | assumption)
      (hhasAddr : h.hasLLBCAddr = Bool.true := by decide) :
      StateRelITree Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) k_r
        (fun ρ => ITree.bind (f_v ρ) (fun dv =>
          let ρ' := ρ.setVar (.anon u) dv
          match h with
          | .id id_root =>
            if v.isBot then k_r (ρ'.setVar (identKey id_root) (defaultDataVal τ)) else k_r ρ'
          | _ => k_r ρ'))
  | freshSharedLoan {Ω_l Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan} {k_r : ContITree E R}
      (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
      (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w := by rintro _ _ ⟨⟩)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr := by rintro _ ⟨⟩)
      (hcan : v.canTakeImmBor = Bool.true := by decide)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide)
      (hhasAddr : h.hasLLBCAddr = Bool.true := by decide) :
      StateRelITree Ω_l Ω_r k_r k_r
  | reborrowMutBorrow {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
      {k_r : ContITree E R} {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
      (he : HoleOrValITree Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof := by rfl)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hty : EqUpToRegions (stateValTy Ω_l v) τ := by first | exact .refl _ | decide | assumption)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide) :
      StateRelITree Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) k_r
        (fun ρ => ITree.bind (f_v ρ) (fun dv => k_r (ρ.setVar (.anon u) dv)))
  | freshSharedBorrow {Ω_l : State} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed} {τ : Ty}
      {k_r : ContITree E R} {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (hlook : Ω_l.lookup h = some (.loanShr ℓ v)) (hfreshAnon : Ω_l (.unnamed u) = none)
      (he : HoleOrValITree Ω_l h v f_v)
      (hty : EqUpToRegions v.ty τ := by first | exact .refl _ | decide | assumption) :
      StateRelITree Ω_l (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)) k_r
        (fun ρ => ITree.bind (f_v ρ) (fun dv => k_r (ρ.setVar (.anon u) dv)))
  | reborrowSharedLoan {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
      {k_r : ContITree E R} {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁) (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
      (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀) (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
      (he : HoleOrValITree Ω_l h_loan v f_v)
      (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀) := by left; rfl)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃ := by first | exact .nil _ | assumption) :
      StateRelITree Ω_l
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
        k_r (bindValSymsITree v_fresh f_v (fun ρ => k_r (ρ.setBack absId (fun _ => .ret []))))
  | absEndSharedLoan {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val} {k_r : ContITree E R}
      (hinAbs : h.insideAbs = Bool.true) (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ) (hupd : Ω_l.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ) (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelITree Ω_l Ω_r k_r k_r
  | absEndDupSharedBorrow {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty}
      {pre suf : List Val} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
      (hloan : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan))
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelITree Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) k_r k_r
  | reborrowSharedBorrow {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
      {k_r : ContITree E R} {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁) (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
      (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (he : HoleOrValITree Ω_l h_loan v f_v)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r := by first | exact .nil _ | assumption) :
      StateRelITree Ω_l
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
        k_r (bindValSymsITree v_fresh f_v (fun ρ => k_r (ρ.setBack absId (fun _ => .ret []))))
  | absClearValue {Ω_l : State} {A : RegionAbs} {v : Val} {pre suf : List Val} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A) (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hvals : A.vals = pre ++ [v] ++ suf) (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelITree Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf)) k_r k_r
  | absDeconstructPair {Ω_l : State} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
      (hplain₀ : v₀.hasNoBorrows = Bool.true := by decide) (hplain₁ : v₁.hasNoBorrows = Bool.true := by decide)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelITree Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) k_r k_r
  | absDeconstructSum {Ω_l : State} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A) (hw : w = .left v τ ∨ w = .right v τ)
      (hvals : A.vals = pre ++ [w] ++ suf) (hplain : v.hasNoBorrows = Bool.true := by decide)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelITree Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)) k_r k_r
  | anonValue {Ω_l : State} {u : Unnamed} {v : Val} {k_r : ContITree E R}
      {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (hfreshAnon : Ω_l (.unnamed u) = none) (hclear : v.isAnonClearable = Bool.true)
      (he : TranslateValITree Ω_l v f_v) :
      StateRelITree Ω_l (Ω_l.set (.unnamed u) v) k_r
        (fun ρ => ITree.bind (f_v ρ) (fun dv => k_r (ρ.setVar (.anon u) dv)))
  | absPerm {Ω_l : State} {A : RegionAbs} {vals' : List Val} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelITree Ω_l (Ω_l.updateAbsVals A.absId vals') k_r (synthesizeAbsPermITree A vals' k_r)
  | substLoan {Ω_l : State} {ℓ_new ℓ_old : Loan} {k_r : ContITree E R}
      (hfresh : Ω_l.FreshLoan ℓ_new) (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
      StateRelITree Ω_l (Ω_l.substLoan ℓ_new ℓ_old) k_r k_r
  | botCongr {Ω_l Ω_r : State} {h : Hole} {τ₁ τ₂ : Ty} {k_r : ContITree E R}
      (hlook : Ω_l.lookup h = some (.bot τ₁)) (hupd : Ω_l.update h (.bot τ₂) = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelITree Ω_l Ω_r k_r k_r
  | borrowCongr {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {τ₁ τ₂ : Ty} {v₁ v₂ : Val} {k_r : ContITree E R}
      (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
            (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
      (hlook : Ω_l.lookup h = some v₁) (hupd : Ω_l.update h v₂ = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelITree Ω_l Ω_r k_r k_r
  | congr {Ω_l Ω_r : State} {k_r k_l k_l' : ContITree E R}
      (hrel : StateRelITree Ω_l Ω_r k_r k_l) (heq : ∀ ρ, k_l' ρ = k_l ρ) :
      StateRelITree Ω_l Ω_r k_r k_l'

/-- Project any `StateRelITree` derivation to the unguarded `StateRelCoreI` relation. -/
theorem StateRelITree.toCoreI {E : Effect} {R : Type} {Ω₀ Ω₁ : State} {k₁ k₀ : ContITree E R}
    (h : StateRelITree Ω₀ Ω₁ k₁ k₀) : StateRelCoreI Ω₀ Ω₁ := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | toSymbolic hlook hplain hfresh hupd _ hsize hty huniq =>
    exact .toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh _ hsize hnotBot hty =>
    exact .moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty
  | toAbs hlook htoAbs hnodup hfresh =>
    exact .toAbs hlook htoAbs.toToAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut _ =>
    exact .mergeAbs hA₀ hA₁ hne hmerge.toMergeAbs huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | clearAbs hA hempty huniq => exact .clearAbs hA hempty huniq
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon _ hsize hnotInShr hnotInAbs hty _ =>
    exact .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan _ _ _ =>
    exact .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon _ hsize huniq hty _ _ =>
    exact .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hty
  | freshSharedBorrow hlook hfreshAnon _ hty => exact .freshSharedBorrow hlook hfreshAnon hty
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew _ hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact .absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq
  | absEndDupSharedBorrow hA hvals hloan huniq => exact .absEndDupSharedBorrow hA hvals hloan huniq
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew _ hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absClearValue hA hplain hvals huniq => exact .absClearValue hA hplain hvals huniq
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq => exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum hA hw hvals hplain huniq => exact .absDeconstructSum hA hw hvals hplain huniq
  | anonValue hfreshAnon hclear _ => exact .anonValue hfreshAnon hclear
  | absPerm hA hperm huniq => exact .absPerm hA hperm huniq
  | substLoan hfresh hvalid => exact .substLoan hfresh hvalid
  | botCongr hlook hupd hty huniq => exact .botCongr hlook hupd hty huniq
  | borrowCongr hv hlook hupd hty huniq => exact .borrowCongr hv hlook hupd hty huniq
  | congr _ _ ih => exact ih

end LeanDev.LLBCSharp
