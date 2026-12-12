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
  | some (.sym σ _) | some (.symB σ _)
  | some (.borrowMut _ (.sym σ _)) | some (.borrowMut _ (.symB σ _)) =>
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
  | sym _ _ | symB _ _ => exact ⟨_, rfl⟩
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
  | symB (σ : SymId) (τ : Ty) :
      TranslateValITree Ω (.symB σ τ)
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

/-- Recursively bind any `.sym σ _` or `.symB σ _` inside `v` from concrete `dv : DataVal` into `SemEnv E` around `k`. -/
def bindValSymsValITree {E : Effect} {R : Type} : Val → DataVal → ContITree E R → ContITree E R
  | .sym σ _, dv, k | .symB σ _, dv, k => fun ρ => k (ρ.setVar (.sym σ) dv)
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

/-- Combine two optional give-back `DataVal`s for product / multi-field projections. -/
def combinePairBackVal : Option DataVal → Option DataVal → Option DataVal
  | none, none => none
  | some v₀, none => some v₀
  | none, some v₁ => some v₁
  | some v₀, some v₁ => some (.pair v₀ v₁)

/-- Convention-based give-back `DataVal` extraction for `.adt s` matching `combineAdtBackTys`
    and `adtForgetBackVal`: when `dv = .adt name mv` with `name = s.name` and a region
    entry has `bm = some s.model`, returns `modelValToBackDataVal s.name mv`. -/
def symAdtBackVal? (R : List RegionVar) (s : LLBC.AdtSpec) (dv : DataVal) : Option DataVal :=
  let regBack := (s.regionArgs.zip s.regionBackModels).foldl (fun acc (ρ, bm) =>
    match bm with
    | some m =>
      if R.contains ρ then
        let leaf := match dv with
          | .adt name mv =>
            if name == s.name && m == s.model then LLBC.modelValToBackDataVal s.name mv
            else defaultValOfDataTy (LLBC.modelTyToBackDataTy s.name m)
          | _ => defaultValOfDataTy (LLBC.modelTyToBackDataTy s.name m)
        combinePairBackVal acc (some leaf)
      else acc
    | none => acc) none
  combinePairBackVal regBack ((giveBackDataTyList? R s.typeArgs).map defaultValOfDataTy)

private theorem foldl_isSome_eq {α β γ : Type}
    (stepV : β → α → β) (stepT : γ → α → γ)
    (pV : β → Bool) (pT : γ → Bool)
    (hstep : ∀ b c x, pV b = pT c → pV (stepV b x) = pT (stepT c x)) :
    ∀ (xs : List α) (b : β) (c : γ),
      pV b = pT c → pV (xs.foldl stepV b) = pT (xs.foldl stepT c)
  | [], _, _, h => h
  | x :: xs, b, c, h =>
    foldl_isSome_eq stepV stepT pV pT hstep xs (stepV b x) (stepT c x) (hstep b c x h)

theorem symAdtBackVal?_isSome (R : List RegionVar) (s : LLBC.AdtSpec) (dv : DataVal) :
    (symAdtBackVal? R s dv).isSome = (combineAdtBackTys R s).isSome := by
  cases s with
  | mk name args szm1 model flags rs bms =>
    let stepV := fun (acc : Option DataVal) (p : RegionVar × Option LLBC.ModelTy) =>
      match p.2 with
      | some m =>
        if R.contains p.1 then
          let leaf := match dv with
            | .adt n mv =>
              if n == name && m == model then LLBC.modelValToBackDataVal name mv
              else defaultValOfDataTy (LLBC.modelTyToBackDataTy name m)
            | _ => defaultValOfDataTy (LLBC.modelTyToBackDataTy name m)
          combinePairBackVal acc (some leaf)
        else acc
      | none => acc
    let stepT := fun (acc : Option DataTy) (p : RegionVar × Option LLBC.ModelTy) =>
      match p.2 with
      | some m =>
        if R.contains p.1 then combinePairBackTy acc (some (LLBC.modelTyToBackDataTy name m))
        else acc
      | none => acc
    change (combinePairBackVal ((rs.zip bms).foldl stepV none)
        ((giveBackDataTyList? R args).map defaultValOfDataTy)).isSome =
      (combinePairBackTy ((rs.zip bms).foldl stepT none) (giveBackDataTyList? R args)).isSome
    have hreg : ((rs.zip bms).foldl stepV none).isSome =
        ((rs.zip bms).foldl stepT none).isSome := by
      refine foldl_isSome_eq stepV stepT Option.isSome Option.isSome ?_ (rs.zip bms) none none rfl
      intro accV accT ⟨ρ, bm⟩ h
      cases bm with
      | none => exact h
      | some m =>
        dsimp only [stepV, stepT]
        cases hr : R.contains ρ
        · simpa [hr] using h
        · cases accV <;> cases accT <;> simp [combinePairBackVal, combinePairBackTy] at h ⊢
    revert hreg
    generalize ((rs.zip bms).foldl stepV none) = rv
    generalize ((rs.zip bms).foldl stepT none) = rt
    intro hreg
    cases rv <;> cases rt <;> cases hargs : giveBackDataTyList? R args <;>
      simp_all [combinePairBackVal, combinePairBackTy]

/-- Extract deterministic give-back `DataVal` for a symbolic value `σ : τ` restricted to `R`
    from its concrete `DataVal` `dv` (using `symAdtBackVal?` on `.adt` leaves). -/
def symGiveBackData? (R : List RegionVar) : Ty → DataVal → Option DataVal
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .ref _ _, _ => none
  | .refMut ρ τ, dv => if R.contains ρ then some dv else symGiveBackData? R τ dv
  | .pair τ₀ τ₁, .pair dv₀ dv₁ =>
    combinePairBackVal (symGiveBackData? R τ₀ dv₀) (symGiveBackData? R τ₁ dv₁)
  | .pair τ₀ τ₁, _ => (giveBackDataTy? R (.pair τ₀ τ₁)).map defaultValOfDataTy
  | .sum τ₀ τ₁, dv =>
    match giveBackDataTy? R (.sum τ₀ τ₁) with
    | none => none
    | some dty =>
      match dv with
      | .inl dv₀ => some (.inl ((symGiveBackData? R τ₀ dv₀).getD (.lit .unit)))
      | .inr dv₁ => some (.inr ((symGiveBackData? R τ₁ dv₁).getD (.lit .unit)))
      | _ => some (defaultValOfDataTy dty)
  | .adt s, dv => symAdtBackVal? R s dv

theorem symGiveBackData?_isSome (R : List RegionVar) (τ : Ty) (dv : DataVal) :
    (symGiveBackData? R τ dv).isSome = (giveBackDataTy? R τ).isSome := by
  induction τ generalizing dv with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ =>
    simp [symGiveBackData?, giveBackDataTy?]
  | adt s =>
    simpa [symGiveBackData?, giveBackDataTy?] using symAdtBackVal?_isSome R s dv
  | refMut ρ τ ih =>
    simp only [symGiveBackData?, giveBackDataTy?]
    split
    · rfl
    · exact ih dv
  | pair τ₀ τ₁ ih₀ ih₁ =>
    cases dv with
    | pair dv₀ dv₁ =>
      simp only [symGiveBackData?, giveBackDataTy?]
      have h₀ := ih₀ dv₀
      have h₁ := ih₁ dv₁
      cases hg₀ : giveBackDataTy? R τ₀ <;> cases hg₁ : giveBackDataTy? R τ₁ <;>
        cases hs₀ : symGiveBackData? R τ₀ dv₀ <;> cases hs₁ : symGiveBackData? R τ₁ dv₁ <;>
        simp_all [combinePairBackVal, combinePairBackTy]
    | _ =>
      simp [symGiveBackData?, giveBackDataTy?]
  | sum τ₀ τ₁ _ _ =>
    simp only [symGiveBackData?, giveBackDataTy?]
    cases h₀ : giveBackDataTy? R τ₀ <;> cases h₁ : giveBackDataTy? R τ₁ <;>
      cases dv <;> simp

/-- Synthesize the `SemEnv E` backward-closure update for `ToAbsITree.symB`. -/
def synthesizeToAbsSymBITree {E : Effect} {R : Type}
    (m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal)
    (τ : Ty) (absId : AbsId) (k : ContITree E R) : ContITree E R :=
  fun ρ =>
    ITree.bind (m_u ρ) fun dv_u =>
      let outVals := τ.distinctRegions.filterMap (fun r => symGiveBackData? [r] τ dv_u)
      let back : BackClosure E := fun _ => .ret outVals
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
      (hplain : v.isPlainVal = Bool.true)
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide) :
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
      (regions : List RegionVar) (ℓ : Loan) (τ : Ty) {k : ContITree E R}
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide) :
      ToAbsITree m_u (.borrowShr ℓ τ)
        [{ absId := absId, regions := regions, vals := [.borrowShr ℓ τ] }] k
        (fun ρ => k (ρ.setBack absId (fun _ => .ret [])))
  | sharedLoan {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} (absId : AbsId)
      (regions : List RegionVar) (ℓ : Loan) (v : Val) {k : ContITree E R}
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide) :
      ToAbsITree m_u (.loanShr ℓ v)
        [{ absId := absId, regions := regions, vals := [.loanShr ℓ v] }] k
        (synthesizeToAbsSharedLoanITree m_u v absId k)
  | mutLoan {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} (absId : AbsId)
      (regions : List RegionVar) (ℓ : Loan) (τ : Ty := .int) {k : ContITree E R}
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide) :
      ToAbsITree m_u (.loanMut ℓ τ)
        [{ absId := absId, regions := regions, vals := [.loanMut ℓ τ] }] k
        (fun ρ => k (ρ.setBack absId (fun _ => .ret [])))
  | mutBorrow {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {ℓ : Loan} {v : Val}
      {As : List RegionAbs} (absId : AbsId) (regions : List RegionVar) {τ : Ty} {k : ContITree E R}
      (hnoBorBot : v.hasNoBorrowsOrBot = Bool.true)
      (hinner : ToAbs v As)
      (hnotMem : absId ∉ As.map RegionAbs.absId)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption)
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide) :
      ToAbsITree m_u (.borrowMut ℓ v)
        [{ absId := absId
           regions := regions
           vals := .borrowMut ℓ (.ignored τ) :: As.flatMap RegionAbs.vals
           projs := As.flatMap RegionAbs.projs }]
        k (synthesizeToAbsMutBorrowITree m_u v As absId k)
  | symB {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (absId : AbsId) (regions : List RegionVar) (σ : SymId) (τ : Ty)
      {k : ContITree E R}
      (hflat : τ.flatMut = Bool.true)
      (hforget : τ.isFlatSymForget = Bool.true)
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide)
      (hnoStaticTy : τ.containsRegion staticRegion = Bool.false := by decide) :
      ToAbsITree m_u (.symB σ τ)
        [{ absId := absId
           regions := regions
           vals := []
           projs := τ.distinctRegions.map (fun ρ => .projBorrows σ τ [ρ]) }]
        k (synthesizeToAbsSymBITree m_u τ absId k)

theorem ToAbsITree.toToAbs {E : Effect} {R : Type}
    {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {v : Val} {As : List RegionAbs}
    {k k_out : ContITree E R} (h : ToAbsITree m_u v As k k_out) : ToAbs v As := by
  induction h with
  | empty hplain => exact .empty hplain
  | plain absId regions hplain hnoStaticReg => exact .plain absId regions hplain hnoStaticReg
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ihl ihr => exact .pair ihl ihr hdisj
  | sharedBorrow absId regions ℓ τ hnoStaticReg =>
    exact .sharedBorrow absId regions ℓ τ hnoStaticReg
  | sharedLoan absId regions ℓ v hnoStaticReg =>
    exact .sharedLoan absId regions ℓ v hnoStaticReg
  | mutLoan absId regions ℓ τ hnoStaticReg =>
    exact .mutLoan absId regions ℓ τ hnoStaticReg
  | mutBorrow absId regions hnoBor hinner hnotMem hsize hty hnoStaticReg =>
    exact .mutBorrow absId regions hnoBor hinner hnotMem hsize hty hnoStaticReg
  | symB absId regions σ τ hflat hforget hnoStaticReg hnoStaticTy =>
    exact .symB absId regions σ τ hflat hforget hnoStaticReg hnoStaticTy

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
  | plain absId regions hplain hnoStaticReg =>
    intro m_u k; exact ⟨_, .plain absId regions hplain hnoStaticReg⟩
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
  | sharedBorrow absId regions ℓ τ hnoStaticReg =>
    intro m_u k; exact ⟨_, .sharedBorrow absId regions ℓ τ hnoStaticReg⟩
  | sharedLoan absId regions ℓ v hnoStaticReg =>
    intro m_u k; exact ⟨_, .sharedLoan absId regions ℓ v hnoStaticReg⟩
  | mutLoan absId regions ℓ τ hnoStaticReg =>
    intro m_u k; exact ⟨_, .mutLoan absId regions ℓ τ hnoStaticReg⟩
  | mutBorrow absId regions hnoBor hinner hnotMem hsize hty hnoStaticReg =>
    intro m_u k
    exact ⟨_, .mutBorrow absId regions hnoBor hinner hnotMem hsize hty hnoStaticReg⟩
  | symB absId regions σ τ hflat hforget hnoStaticReg hnoStaticTy =>
    intro m_u k
    exact ⟨_, .symB absId regions σ τ hflat hforget hnoStaticReg hnoStaticTy⟩

/-- Bridge `projBorrows` output slots from `A₁` (`outTable₁`) onto matching `projLoans` input slots
    of `A₀` (`SlotKey.symProj σ R`) when `projMaskMatch τ R τ' R' = true` (even if `R ≠ R'`). -/
def cancelProjOutTable (A₀ A₁ : RegionAbs)
    (outTable₁ : List ((SlotKey × DataTy) × DataVal)) :
    List ((SlotKey × DataTy) × DataVal) :=
  A₀.projs.filterMap fun
    | .projLoans σ τ R =>
      match giveBackDataTy? R τ with
      | some dty =>
        match A₁.projs.findSome? (fun
          | .projBorrows σ' τ' R' =>
            if (σ' == σ) && projMaskMatch τ R τ' R' then
              (giveBackDataTy? R' τ').map (fun dty' => lookupSlotDataVal outTable₁ (.symProj σ' R', dty'))
            else none
          | _ => none) with
        | some dv => some ((.symProj σ R, dty), dv)
        | none => none
      | none => none
    | _ => none

/-- Synthesize the `SemEnv E` backward-closure transformer for `MergeAbs A₀ A₁ A` around `k`
    (zero `.later`s). -/
def synthesizeMergeAbsITree {E : Effect} {R : Type} (A₀ A₁ A : RegionAbs)
    (k : ContITree E R) : ContITree E R :=
  fun ρ =>
    match ρ.getBack A₁.absId, ρ.getBack A₀.absId with
    | some back₁, some back₀ =>
      let back : BackClosure E := fun inVals =>
        let inTable := A.inSlotData.zip inVals
        let argsFor₁ := A₁.inSlotData.map (lookupSlotDataVal inTable)
        ITree.bind (back₁ argsFor₁) fun outVals₁ =>
          let outTable₁ := A₁.outSlotData.zip outVals₁
          let argsFor₀ := A₀.inSlotData.map
            (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable))
          ITree.bind (back₀ argsFor₀) fun outVals₀ =>
            let outTable₀ := A₀.outSlotData.zip outVals₀
            let mergedOutVals := A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))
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

/-- Remap `SlotKey.childOut a₀ cid idx` and `SlotKey.childOut a₁ cid idx` to `SlotKey.childOut a_new cid idx`
    inside a waiting parent abstraction's `BackClosure`. -/
def remapMergedChildOutBack {E : Effect} (a_new a₀ a₁ : AbsId)
    (origSlots newSlots : List (SlotKey × DataTy))
    (backC : BackClosure E) : BackClosure E :=
  fun newVals =>
    let remapKey : SlotKey → SlotKey
      | .childOut pid cid idx =>
        if pid == a₀ || pid == a₁ then .childOut a_new cid idx
        else .childOut pid cid idx
      | k => k
    let newTable := newSlots.zip newVals
    backC (origSlots.map (fun (k, τ) => lookupSlotDataVal newTable (remapKey k, τ)))

/-- Remap waiting parent abstractions' `BackClosure`s when merging `A₀, A₁ ↦ A`. -/
def remapWaitingBacks {E : Effect} (a_new a₀ a₁ : AbsId)
    (edgeTys : AbsId → AbsId → List DataTy) :
    List RegionAbs → SemEnv E → SemEnv E
  | [], ρ => ρ
  | C :: rest, ρ =>
    let edgeTys' : AbsId → AbsId → List DataTy := fun pid cid =>
      if pid == a_new then edgeTys a₀ cid ++ edgeTys a₁ cid
      else if cid == a_new then edgeTys pid a₀ ++ edgeTys pid a₁
      else edgeTys pid cid
    let C_after := (C.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁
    let ρ' :=
      if C.absId != a₀ && C.absId != a₁ && (C.waitsOn.contains a₀ || C.waitsOn.contains a₁) then
        match ρ.getBack C.absId with
        | some backC =>
          ρ.setBack C.absId (remapMergedChildOutBack a_new a₀ a₁
            (C.allInSlotData edgeTys) (C_after.allInSlotData edgeTys') backC)
        | none => ρ
      else ρ
    remapWaitingBacks a_new a₀ a₁ edgeTys rest ρ'

/-- Synthesize the `SemEnv E` backward-closure transformer for `mergeAbsWaits` (`MergeAbs` with
    waiting parent abstractions), operating over `allInSlotData` / `allOutSlotData` and
    `childVals₀ ++ childVals₁` while remapping per-edge `childOut` slots across waiting parents. -/
def synthesizeMergeAbsWaitsITree {E : Effect} {R : Type} (Ω_l : State) (A₀ A₁ A : RegionAbs)
    (k : ContITree E R) : ContITree E R :=
  let edgeTys := Ω_l.edgeChildTysOf
  let edgeTys' : AbsId → AbsId → List DataTy := fun pid cid =>
    if pid == A.absId then A₀.edgeOutTysFor cid ++ A₁.edgeOutTysFor cid
    else if cid == A.absId then edgeTys pid A₀.absId ++ edgeTys pid A₁.absId
    else edgeTys pid cid
  let remapCons (c_old : AbsId) : SlotKey → SlotKey
    | .childOut p c idx => if c == c_old then .childOut p A.absId idx else .childOut p c idx
    | k => k
  fun ρ =>
    match ρ.getBack A₁.absId, ρ.getBack A₀.absId with
    | some back₁, some back₀ =>
      let back : BackClosure E := fun allIns =>
        let inTable := (A.allInSlotData edgeTys').zip allIns
        let argsFor₁ := (A₁.allInSlotData edgeTys).map
          (fun (k, τ) => lookupSlotDataVal inTable (remapCons A₁.absId k, τ))
        ITree.bind (back₁ argsFor₁) fun allOuts₁ =>
          let outVals₁ := allOuts₁.take A₁.allOutSlotData.length
          let childVals₁ := allOuts₁.drop A₁.allOutSlotData.length
          let outTable₁ := A₁.allOutSlotData.zip outVals₁
          let outTable₁_nonPend := A₁.outSlotData.zip (outVals₁.take A₁.outSlotData.length)
          let argsFor₀ := (A₀.allInSlotData edgeTys).map
            (fun (k, τ) =>
              lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁_nonPend ++ inTable)
                (remapCons A₀.absId k, τ))
          ITree.bind (back₀ argsFor₀) fun allOuts₀ =>
            let outVals₀ := allOuts₀.take A₀.allOutSlotData.length
            let childVals₀ := allOuts₀.drop A₀.allOutSlotData.length
            let outTable₀ := A₀.allOutSlotData.zip outVals₀
            let mergedOutVals := A.allOutSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))
            .ret (mergedOutVals ++ childVals₀ ++ childVals₁)
      k (remapWaitingBacks A.absId A₀.absId A₁.absId
        edgeTys Ω_l.abs (ρ.setBack A.absId back))
    | _, _ => ITree.panic

/-- Remap waiting parent abstractions' `BackClosure`s when merging `A₀, A₁ ↦ A` via
    `mergeParentChildWaits` (preserving `edgeTys A₀.absId cid` on `A.absId`). -/
def remapParentWaitingBacks {E : Effect} (a_new a₀ a₁ : AbsId)
    (edgeTys : AbsId → AbsId → List DataTy) :
    List RegionAbs → SemEnv E → SemEnv E
  | [], ρ => ρ
  | C :: rest, ρ =>
    let edgeTys' : AbsId → AbsId → List DataTy := fun pid cid =>
      if pid == a_new then edgeTys a₀ cid
      else if cid == a_new then edgeTys pid a₀ ++ edgeTys pid a₁
      else edgeTys pid cid
    let C_after := (C.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁
    let ρ' :=
      if C.absId != a₀ && C.absId != a₁ && C.waitsOn.contains a₀ then
        match ρ.getBack C.absId with
        | some backC =>
          ρ.setBack C.absId (remapMergedChildOutBack a_new a₀ a₀
            (C.allInSlotData edgeTys) (C_after.allInSlotData edgeTys') backC)
        | none => ρ
      else ρ
    remapParentWaitingBacks a_new a₀ a₁ edgeTys rest ρ'

/-- Synthesize the `SemEnv E` backward-closure transformer for `mergeParentChildWaits`
    (`A₀` waits directly on `A₁`): runs `back₁` on `A₁`'s inputs, feeds `A₁`'s cancelled
    outputs and `childVals₁` into `back₀`, emits `mergedOutVals ++ childVals₀`, and remaps
    any abstractions waiting on `A₀` to wait on `A`. -/
def synthesizeMergeParentChildITree {E : Effect} {R : Type} (Ω_l : State) (A₀ A₁ A : RegionAbs)
    (k : ContITree E R) : ContITree E R :=
  let edgeTys := Ω_l.edgeChildTysOf
  let edgeTys' : AbsId → AbsId → List DataTy := fun pid cid =>
    if pid == A.absId then A₀.edgeOutTysFor cid
    else if cid == A.absId then edgeTys pid A₀.absId ++ edgeTys pid A₁.absId
    else edgeTys pid cid
  let remapCons (c_old : AbsId) : SlotKey → SlotKey
    | .childOut p c idx => if c == c_old then .childOut p A.absId idx else .childOut p c idx
    | k => k
  fun ρ =>
    match ρ.getBack A₁.absId, ρ.getBack A₀.absId with
    | some back₁, some back₀ =>
      let back : BackClosure E := fun allIns =>
        let inTable := (A.allInSlotData edgeTys').zip allIns
        let argsFor₁ := (A₁.allInSlotData edgeTys).map
          (fun (k, τ) => lookupSlotDataVal inTable (remapCons A₁.absId k, τ))
        ITree.bind (back₁ argsFor₁) fun allOuts₁ =>
          let outVals₁ := allOuts₁.take A₁.allOutSlotData.length
          let childVals₁ := allOuts₁.drop A₁.allOutSlotData.length
          let outTable₁ := A₁.allOutSlotData.zip outVals₁
          let outTable₁_nonPend := A₁.outSlotData.zip (outVals₁.take A₁.outSlotData.length)
          let childOutSlots₁ := (edgeTys A₁.absId A₀.absId).mapIdx fun idx dty => (.childOut A₁.absId A.absId idx, dty)
          let childOutTable₁ := childOutSlots₁.zip childVals₁
          let argsFor₀ := (A₀.allInSlotData edgeTys).map
            (fun (k, τ) =>
              lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁_nonPend ++ childOutTable₁ ++ inTable)
                (remapCons A₀.absId k, τ))
          ITree.bind (back₀ argsFor₀) fun allOuts₀ =>
            let outVals₀ := allOuts₀.take A₀.allOutSlotData.length
            let childVals₀ := allOuts₀.drop A₀.allOutSlotData.length
            let outTable₀ := A₀.allOutSlotData.zip outVals₀
            let mergedOutVals := A.allOutSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))
            .ret (mergedOutVals ++ childVals₀)
      k (remapParentWaitingBacks A.absId A₀.absId A₁.absId edgeTys Ω_l.abs (ρ.setBack A.absId back))
    | _, _ => ITree.panic

/-- Synthesize the `SemEnv E` backward-closure wrapper for `StateRelITree.absPerm` when permuting
    `A.vals` to `vals'` (zero `.later`s). -/
def synthesizeAbsPermITree {E : Effect} {R : Type} (A : RegionAbs) (vals' : List Val)
    (k : ContITree E R) : ContITree E R :=
  let A' : RegionAbs := { A with vals := vals' }
  fun ρ =>
    match ρ.getBack A.absId with
    | some backA =>
      let back : BackClosure E := fun inVals' =>
        let inTable' := A'.inSlotData.zip inVals'
        let argsForA := A.inSlotData.map (lookupSlotDataVal inTable') ++ inVals'.drop A'.inSlotData.length
        ITree.bind (backA argsForA) fun outVals =>
          let outTable := A.outSlotData.zip outVals
          let outVals' := A'.outSlotData.map (lookupSlotDataVal outTable) ++ outVals.drop A.outSlotData.length
          .ret outVals'
      k (ρ.setBack A.absId back)
    | none => ITree.panic

/-- Synthesize the `SemEnv E` backward-closure wrapper for `StateRelITree.absPermProjs` when
    permuting `A.projs` to `projs'` (zero `.later`s): permutes both non-pending (`inSlotData` /
    `outSlotData`) and pending (`pendingProjLoansData` / `pendingProjBorrowsData`) slots while
    passing any `childOut` tail verbatim. -/
def synthesizeAbsPermProjsITree {E : Effect} {R : Type} (A : RegionAbs) (projs' : List AbsProj)
    (k : ContITree E R) : ContITree E R :=
  let A' : RegionAbs := { A with projs := projs' }
  let inSlots := A.inSlotData ++ A.pendingProjLoansData
  let inSlots' := A'.inSlotData ++ A'.pendingProjLoansData
  let outSlots := A.outSlotData ++ A.pendingProjBorrowsData
  let outSlots' := A'.outSlotData ++ A'.pendingProjBorrowsData
  fun ρ =>
    match ρ.getBack A.absId with
    | some backA =>
      let back : BackClosure E := fun inVals' =>
        let inTable' := inSlots'.zip inVals'
        let argsForA := inSlots.map (lookupSlotDataVal inTable') ++ inVals'.drop inSlots'.length
        ITree.bind (backA argsForA) fun outVals =>
          let outTable := outSlots.zip outVals
          let outVals' := outSlots'.map (lookupSlotDataVal outTable) ++ outVals.drop outSlots.length
          .ret outVals'
      k (ρ.setBack A.absId back)
    | none => ITree.panic

/-- Whether every mutable borrow inside `v` has a plain pointee (`Val.isPlainVal`). -/
def Val.mutBorrowPayloadsPlain : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ | .sym _ _ | .symB _ _
  | .borrowShr _ _ | .borrowRes _ _ | .loanShr _ _ | .loanMut _ _ | .ignored _ => Bool.true
  | .pair v₀ v₁ => v₀.mutBorrowPayloadsPlain && v₁.mutBorrowPayloadsPlain
  | .left v _ | .right v _ => v.mutBorrowPayloadsPlain
  | .borrowMut _ v => v.isPlainVal

/-- Split a region-projected give-back `DataVal` across a pair `(τ₀, τ₁)` according to
    `giveBackDataTy?`. -/
def splitRegGBsPair (R : List RegionVar) (τ₀ τ₁ : Ty) (dv : DataVal) :
    Option DataVal × Option DataVal :=
  match giveBackDataTy? R τ₀, giveBackDataTy? R τ₁ with
  | some _, some _ =>
    match dv with
    | .pair dv₀ dv₁ => (some dv₀, some dv₁)
    | _ => (none, none)
  | some _, none => (some dv, none)
  | none, some _ => (none, some dv)
  | none, none => (none, none)

/-- Extract the left-branch give-back `DataVal` for a sum `(τ₀, τ₁)` projected onto `R`. -/
def splitRegGBsLeft (R : List RegionVar) (τ₀ _τ₁ : Ty) (dv : DataVal) : Option DataVal :=
  match giveBackDataTy? R τ₀ with
  | some _ =>
    match dv with
    | .inl dv₀ => some dv₀
    | _ => none
  | none => none

/-- Extract the right-branch give-back `DataVal` for a sum `(τ₀, τ₁)` projected onto `R`. -/
def splitRegGBsRight (R : List RegionVar) (_τ₀ τ₁ : Ty) (dv : DataVal) : Option DataVal :=
  match giveBackDataTy? R τ₁ with
  | some _ =>
    match dv with
    | .inr dv₁ => some dv₁
    | _ => none
  | none => none

/-- Region-argument indices of ADT spec `s` whose back-model is in `R` (matches `OwnVal.adtMutBackIdxs`). -/
def adtMutBackIdxsGB (R : List RegionVar) (s : LLBC.AdtSpec) : List Nat :=
  (List.range s.regionArgs.length).filter fun idx =>
    match s.regionArgs[idx]?, s.regionBackModels[idx]? with
    | some ρ, some (some _) => R.contains ρ
    | _, _ => Bool.false

private def peelAdtGBRevData : List Nat → DataVal → Option (List (Nat × DataVal))
  | [], _ => none
  | [i], gb => some [(i, gb)]
  | i :: rest, .pair gb_rest gb_last =>
      (peelAdtGBRevData rest gb_rest).map (fun l => l ++ [(i, gb_last)])
  | _ :: _, _ => none

/-- Peel left-associated pairs of ADT give-back values along `idxs` into `(idx, val)` pairs. -/
def peelAdtGBData (idxs : List Nat) (gb : DataVal) : Option (List (Nat × DataVal)) :=
  peelAdtGBRevData idxs.reverse gb

/-- Left-fold a non-empty list of ADT region give-back values into a nested `.pair` (inverse of `peelAdtGBData`). -/
def buildAdtGB : List DataVal → Option DataVal
  | [] => none
  | d :: ds => some (ds.foldl (fun acc x => .pair acc x) d)

/-- Combine optional left/right pair-field give-back `DataVal`s matching `combinePairBackTy`. -/
def combinePairGB (o₀ o₁ : Option DataVal) : Option DataVal :=
  match o₀, o₁ with
  | none, none => none
  | some d₀, none => some d₀
  | none, some d₁ => some d₁
  | some d₀, some d₁ => some (.pair d₀ d₁)

/-- Merge two disjointly-projected give-back `DataVal`s `(d₁, d₂)` for `(τ₁, R₁)` and `(τ₂, R₂)`
    into a single give-back `DataVal` for `(τ, R)` (returns `none` on shape/tag/order mismatch). -/
def mergeGB (R₁ R₂ : List RegionVar) (τ₁ τ₂ τ : Ty) (d₁ d₂ : DataVal) : Option DataVal :=
  match giveBackDataTy? R₁ τ₁, giveBackDataTy? R₂ τ₂ with
  | none, none => some (.lit .unit)
  | some _, none => some d₁
  | none, some _ => some d₂
  | some _, some _ =>
    match τ₁, τ₂, τ with
    | .refMut ρ₁ a₁, .refMut ρ₂ a₂, .refMut _ a =>
      if !(R₁.contains ρ₁) && !(R₂.contains ρ₂) then
        mergeGB R₁ R₂ a₁ a₂ a d₁ d₂
      else none
    | .pair a₁ b₁, .pair a₂ b₂, .pair a b =>
      let (l₁, r₁) := splitRegGBsPair R₁ a₁ b₁ d₁
      let (l₂, r₂) := splitRegGBsPair R₂ a₂ b₂ d₂
      if (l₁.isNone && r₁.isNone) || (l₂.isNone && r₂.isNone) then none
      else
        let ml := match l₁, l₂ with
          | none, none => some none
          | _, _ => (mergeGB R₁ R₂ a₁ a₂ a (l₁.getD (.lit .unit)) (l₂.getD (.lit .unit))).map some
        let mr := match r₁, r₂ with
          | none, none => some none
          | _, _ => (mergeGB R₁ R₂ b₁ b₂ b (r₁.getD (.lit .unit)) (r₂.getD (.lit .unit))).map some
        match ml, mr with
        | some ol, some or_ => combinePairGB ol or_
        | _, _ => none
    | .sum a₁ b₁, .sum a₂ b₂, .sum a b =>
      match d₁, d₂ with
      | .inl x₁, .inl x₂ => (mergeGB R₁ R₂ a₁ a₂ a x₁ x₂).map .inl
      | .inr y₁, .inr y₂ => (mergeGB R₁ R₂ b₁ b₂ b y₁ y₂).map .inr
      | _, _ => none
    | .adt s₁, .adt s₂, .adt s =>
      if !(giveBackDataTyList? R₁ s₁.typeArgs).isNone ||
         !(giveBackDataTyList? R₂ s₂.typeArgs).isNone then none
      else
        let idxs₁ := adtMutBackIdxsGB R₁ s₁
        let idxs₂ := adtMutBackIdxsGB R₂ s₂
        match peelAdtGBData idxs₁ d₁, peelAdtGBData idxs₂ d₂ with
        | some p₁, some p₂ =>
          let allPairs := p₁ ++ p₂
          let mergedIdxs :=
            (List.range s.regionArgs.length).filter fun idx =>
              idxs₁.contains idx || idxs₂.contains idx
          match mergedIdxs.mapM (fun idx => (allPairs.find? (·.1 == idx)).map Prod.snd) with
          | some vals => buildAdtGB vals
          | none => none
        | _, _ => none
    | _, _, _ => none
termination_by τ₁

/-- Split a give-back `DataVal` `d` for `(τ, R)` into disjointly-projected give-back `DataVal`s
    `(d₁, d₂)` for `(τ₁, R₁)` and `(τ₂, R₂)` (returns `none` on shape/tag/order mismatch). -/
def splitGB (R₁ R₂ : List RegionVar) (τ₁ τ₂ τ : Ty) (d : DataVal) : Option (DataVal × DataVal) :=
  match giveBackDataTy? R₁ τ₁, giveBackDataTy? R₂ τ₂ with
  | none, none => some (.lit .unit, .lit .unit)
  | some _, none => some (d, .lit .unit)
  | none, some _ => some (.lit .unit, d)
  | some _, some _ =>
    match τ₁, τ₂, τ with
    | .refMut ρ₁ a₁, .refMut ρ₂ a₂, .refMut _ a =>
      if !(R₁.contains ρ₁) && !(R₂.contains ρ₂) then
        splitGB R₁ R₂ a₁ a₂ a d
      else none
    | .pair a₁ b₁, .pair a₂ b₂, .pair a b =>
      let hasL := (giveBackDataTy? R₁ a₁).isSome || (giveBackDataTy? R₂ a₂).isSome
      let hasR := (giveBackDataTy? R₁ b₁).isSome || (giveBackDataTy? R₂ b₂).isSome
      let fieldsOpt : Option (DataVal × DataVal) :=
        if hasL && hasR then
          match d with
          | .pair dl dr => some (dl, dr)
          | _ => none
        else if hasL && !hasR then some (d, .lit .unit)
        else if !hasL && hasR then some (.lit .unit, d)
        else none
      match fieldsOpt with
      | none => none
      | some (dl, dr) =>
        let splitL := if hasL then splitGB R₁ R₂ a₁ a₂ a dl else some (.lit .unit, .lit .unit)
        let splitR := if hasR then splitGB R₁ R₂ b₁ b₂ b dr else some (.lit .unit, .lit .unit)
        match splitL, splitR with
        | some (l₁, l₂), some (r₁, r₂) =>
          let o₁ := combinePairGB
            (if (giveBackDataTy? R₁ a₁).isSome then some l₁ else none)
            (if (giveBackDataTy? R₁ b₁).isSome then some r₁ else none)
          let o₂ := combinePairGB
            (if (giveBackDataTy? R₂ a₂).isSome then some l₂ else none)
            (if (giveBackDataTy? R₂ b₂).isSome then some r₂ else none)
          match o₁, o₂ with
          | some d₁, some d₂ => some (d₁, d₂)
          | _, _ => none
        | _, _ => none
    | .sum a₁ b₁, .sum a₂ b₂, .sum a b =>
      match d with
      | .inl x => (splitGB R₁ R₂ a₁ a₂ a x).map (fun (x₁, x₂) => (.inl x₁, .inl x₂))
      | .inr y => (splitGB R₁ R₂ b₁ b₂ b y).map (fun (y₁, y₂) => (.inr y₁, .inr y₂))
      | _ => none
    | .adt s₁, .adt s₂, .adt s =>
      if !(giveBackDataTyList? R₁ s₁.typeArgs).isNone ||
         !(giveBackDataTyList? R₂ s₂.typeArgs).isNone then none
      else
        let idxs₁ := adtMutBackIdxsGB R₁ s₁
        let idxs₂ := adtMutBackIdxsGB R₂ s₂
        let mergedIdxs :=
          (List.range s.regionArgs.length).filter fun idx =>
            idxs₁.contains idx || idxs₂.contains idx
        match peelAdtGBData mergedIdxs d with
        | some pairs =>
          let vals₁ := (pairs.filter fun p => idxs₁.contains p.1).map Prod.snd
          let vals₂ := (pairs.filter fun p => idxs₂.contains p.1).map Prod.snd
          match buildAdtGB vals₁, buildAdtGB vals₂ with
          | some d₁, some d₂ => some (d₁, d₂)
          | _, _ => none
        | none => none
    | _, _, _ => none
termination_by τ₁

/-- Synthesize the updated backward closure of `A` after splitting `.projLoans σ τ Rs` into
    `.projLoans σ τ₁ R₁` and `.projLoans σ τ₂ R₂` in `A.projs`. -/
def synthesizeSplitProjLoansITree {E : Effect} {R : Type}
    (A : RegionAbs) (σ : SymId)
    (τ₁ : Ty) (R₁ : List RegionVar)
    (τ₂ : Ty) (R₂ : List RegionVar)
    (τ : Ty) (Rs : List RegionVar)
    (pre suf : List AbsProj)
    (k : ContITree E R) : ContITree E R :=
  let A' : RegionAbs := { A with projs := pre ++ [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf }
  let inSlots := A.inSlotData ++ A.pendingProjLoansData
  let inSlots' := A'.inSlotData ++ A'.pendingProjLoansData
  fun ρ =>
    match ρ.getBack A.absId with
    | some backA =>
      let back : BackClosure E := fun inVals' =>
        let inTable' := inSlots'.zip inVals'
        let d₁ : DataVal :=
          match giveBackDataTy? R₁ τ₁ with
          | some dty₁ => lookupSlotDataVal inTable' (.symProj σ R₁, dty₁)
          | none => .lit .unit
        let d₂ : DataVal :=
          match giveBackDataTy? R₂ τ₂ with
          | some dty₂ => lookupSlotDataVal inTable' (.symProj σ R₂, dty₂)
          | none => .lit .unit
        let mergeRes : Option (List ((SlotKey × DataTy) × DataVal)) :=
          match giveBackDataTy? Rs τ with
          | none => some []
          | some dty =>
            (mergeGB R₁ R₂ τ₁ τ₂ τ d₁ d₂).map fun d => [((SlotKey.symProj σ Rs, dty), d)]
        match mergeRes with
        | none => ITree.panic
        | some extraIn =>
          let argsForA := inSlots.map (lookupSlotDataVal (extraIn ++ inTable')) ++ inVals'.drop inSlots'.length
          backA argsForA
      k (ρ.setBack A.absId back)
    | none => ITree.panic

/-- Synthesize the updated backward closure of `A` after splitting `.projBorrows σ τ Rs` into
    `.projBorrows σ τ₁ R₁` and `.projBorrows σ τ₂ R₂` in `A.projs`. -/
def synthesizeSplitProjBorrowsITree {E : Effect} {R : Type}
    (A : RegionAbs) (σ : SymId)
    (τ₁ : Ty) (R₁ : List RegionVar)
    (τ₂ : Ty) (R₂ : List RegionVar)
    (τ : Ty) (Rs : List RegionVar)
    (pre suf : List AbsProj)
    (k : ContITree E R) : ContITree E R :=
  let A' : RegionAbs := { A with projs := pre ++ [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ++ suf }
  let outSlots := A.outSlotData ++ A.pendingProjBorrowsData
  let outSlots' := A'.outSlotData ++ A'.pendingProjBorrowsData
  fun ρ =>
    match ρ.getBack A.absId with
    | some backA =>
      let back : BackClosure E := fun inVals =>
        ITree.bind (backA inVals) fun outVals =>
          let outTable := outSlots.zip outVals
          let splitRes : Option (List ((SlotKey × DataTy) × DataVal)) :=
            match giveBackDataTy? Rs τ with
            | none => some []
            | some dty =>
              let d := lookupSlotDataVal outTable (.symProj σ Rs, dty)
              (splitGB R₁ R₂ τ₁ τ₂ τ d).map fun (d₁, d₂) =>
                let t₁ := match giveBackDataTy? R₁ τ₁ with
                  | some dty₁ => [((SlotKey.symProj σ R₁, dty₁), d₁)]
                  | none => []
                let t₂ := match giveBackDataTy? R₂ τ₂ with
                  | some dty₂ => [((SlotKey.symProj σ R₂, dty₂), d₂)]
                  | none => []
                t₁ ++ t₂
          match splitRes with
          | none => ITree.panic
          | some extraOut =>
            let outVals' := outSlots'.map (lookupSlotDataVal (extraOut ++ outTable)) ++ outVals.drop outSlots.length
            .ret outVals'
      k (ρ.setBack A.absId back)
    | none => ITree.panic

/-- Look up the region-projected give-back `DataVal` for region `r`. -/
def projSymBRegVal? (regVals : List (RegionVar × DataVal)) (r : RegionVar) : Option DataVal :=
  (regVals.find? fun p => p.1 == r).map Prod.snd

/-- Route region-projected give-back `DataVal`s for `.symB σ τ` to the `.loan ℓ` output slots
    of the helper abstraction produced by `toSymbolicWithBorrows`. -/
def collectHelperOutTable (regVals : List (RegionVar × DataVal)) :
    Val → Ty → Option (List ((SlotKey × DataTy) × DataVal))
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
    let regVals₀ := regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀ τ₁ dv).1.map (r, ·)
    let regVals₁ := regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀ τ₁ dv).2.map (r, ·)
    match collectHelperOutTable regVals₀ v₀ τ₀, collectHelperOutTable regVals₁ v₁ τ₁ with
    | some t₀, some t₁ => some (t₀ ++ t₁)
    | _, _ => none
  | .left v₀ _, .sum τ₀ τ₁ =>
    let regVals₀ := regVals.filterMap fun (r, dv) => (splitRegGBsLeft [r] τ₀ τ₁ dv).map (r, ·)
    collectHelperOutTable regVals₀ v₀ τ₀
  | .right v₁ _, .sum τ₀ τ₁ =>
    let regVals₁ := regVals.filterMap fun (r, dv) => (splitRegGBsRight [r] τ₀ τ₁ dv).map (r, ·)
    collectHelperOutTable regVals₁ v₁ τ₁
  | .borrowMut ℓ v', .refMut r _ =>
    match projSymBRegVal? regVals r with
    | some dv => some [((.loan ℓ, eraseTyData v'.ty), dv)]
    | none => none
  | .lit _, _ | .rawPtr _ _ _, _ | .sym _ _, _ | .symB _ _, _
  | .borrowShr _ _, _ | .borrowRes _ _, _ | .loanShr _ _, _ | .loanMut _ _, _
  | .bot _, _ | .ignored _, _ => some []
  | _, _ => none

/-- Synthesize the `SemEnv E` continuation transformer for `StateRelITree.toSymbolicWithBorrows`. -/
def synthesizeToAbsWithBorrowsITree {E : Effect} {R : Type}
    (σ : SymId) (τ : Ty) (absId : AbsId) (v : Val) (As : List RegionAbs)
    (f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) (k_r : ContITree E R)
    (regions : List RegionVar := []) : ContITree E R :=
  let A_helper : RegionAbs :=
    { absId := absId
      regions := regions
      vals := As.flatMap RegionAbs.vals
      projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) }
  fun ρ =>
    ITree.bind (f_v ρ) fun dv =>
      let backHelper : BackClosure E := fun inVals =>
        let inTable := A_helper.inSlotData.zip inVals
        let regVals := τ.distinctRegions.filterMap fun r =>
          match giveBackDataTy? [r] τ with
          | some dty => some (r, lookupSlotDataVal inTable (.symProj σ [r], dty))
          | none => none
        match collectHelperOutTable regVals v τ with
        | some outTable => .ret (A_helper.outSlotData.map (lookupSlotDataVal outTable))
        | none => ITree.panic
      k_r ((ρ.setVar (.sym σ) dv).setBack absId backHelper)

/-- Synthesize the `SemEnv E` continuation transformer for `StateRelITree.joinNestedMutBor`
    (joining `.borrowMut ℓ₀ v₀` with nested `τ_in` into `.borrowMut ℓ_pp (.symB σ_pp τ_in)`
    backed by `A_outer ← A_pipe ← A_main`). -/
def synthesizeJoinNestedMutBorITree {E : Effect} {R : Type}
    (ℓ₀ ℓ_pp : Loan) (σ_pp : SymId) (τ_in : Ty)
    (id_outer id_pipe id_main : AbsId) (regions_outer : List RegionVar)
    (v₀ : Val) (As : List RegionAbs)
    (f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) (k_r : ContITree E R) : ContITree E R :=
  let regs_in := τ_in.distinctRegions
  let A_pipe : RegionAbs :=
    { absId := id_pipe
      regions := regs_in
      vals := []
      projs := regs_in.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
               regs_in.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r])
      waitsOn := [id_outer]
      edgeOutTys := [(id_main, [])] }
  let A_main : RegionAbs :=
    { absId := id_main
      regions := regs_in
      vals := As.flatMap RegionAbs.vals
      projs := As.flatMap RegionAbs.projs ++ regs_in.map (fun r => .projLoans σ_pp τ_in [r])
      waitsOn := [id_pipe]
      edgeOutTys := [] }
  let _ := regions_outer
  fun ρ =>
    ITree.bind (f_v ρ) fun dv =>
      let backOuter : BackClosure E := fun inVals => .ret inVals
      let backPipe : BackClosure E := fun inVals =>
        let inTable := A_pipe.pendingProjLoansData.zip inVals
        let outVals := regs_in.filterMap fun r =>
          (giveBackDataTy? [r] τ_in).map fun dty =>
            lookupSlotDataVal inTable (.pending ℓ₀ [r], dty)
        .ret outVals
      let backMain : BackClosure E := fun inVals =>
        let inTable := A_main.inSlotData.zip inVals
        let regVals := regs_in.filterMap fun r =>
          match giveBackDataTy? [r] τ_in with
          | some dty => some (r, lookupSlotDataVal inTable (.symProj σ_pp [r], dty))
          | none => none
        match collectHelperOutTable regVals v₀ τ_in with
        | some outTable => .ret (A_main.outSlotData.map (lookupSlotDataVal outTable))
        | none => ITree.panic
      let ρ' := (((ρ.setVar (.sym σ_pp) dv).setBack id_outer backOuter).setBack id_pipe backPipe).setBack id_main backMain
      k_r ρ'

/-! ## 3. Guard Predicates & Unguarded Core Refinement (`StateRelCoreI`) & `StateRelITree` -/

/-- Computable check for `State.containsValsSym`: whether symbolic ID `σ` occurs in any
    value in `Ω.env` or in `A.vals` (ignoring `A.projs`). -/
def State.hasValsSym (Ω : State) (σ : SymId) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun p => p.2.containsSym σ) ||
  Ω.abs.any (fun A => A.containsValsSym σ)

theorem State.hasValsSym_iff_containsValsSym {Ω : State} {σ : SymId} :
    Ω.hasValsSym σ = Bool.true ↔ Ω.containsValsSym σ := by
  simp only [State.hasValsSym, State.containsValsSym, Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro (⟨⟨id, v⟩, hmem, hsym⟩ | ⟨A, hA, hsym⟩)
    · have hget := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
      exact Or.inl ⟨id, v, hget, hsym⟩
    · exact Or.inr ⟨A, hA, hsym⟩
  · rintro (⟨id, v, hget, hsym⟩ | ⟨A, hA, hsym⟩)
    · have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
      exact Or.inl ⟨⟨id, v⟩, hmem, hsym⟩
    · exact Or.inr ⟨A, hA, hsym⟩

theorem State.containsValsSym_of_hasValsSym_true {Ω : State} {σ : SymId}
    (h : Ω.hasValsSym σ = Bool.true := by decide) : Ω.containsValsSym σ :=
  State.hasValsSym_iff_containsValsSym.mp h

theorem State.not_containsValsSym_of_hasValsSym_false {Ω : State} {σ : SymId}
    (h : Ω.hasValsSym σ = Bool.false := by decide) : ¬ Ω.containsValsSym σ := by
  intro hc
  have ht := State.hasValsSym_iff_containsValsSym.mpr hc
  rw [h] at ht
  cases ht

/-- Whether a `Val` contains no `.symB` subterms. -/
def Val.hasNoSymB : Val → Bool
  | .symB _ _ => Bool.false
  | .pair v₀ v₁ => v₀.hasNoSymB && v₁.hasNoSymB
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.hasNoSymB
  | .lit _ | .rawPtr _ _ _ | .sym _ _ | .bot _ | .loanMut _ _
  | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => Bool.true

/-- Unique projector-cancellation guard for `mergeAbs A₀ A₁`:
    no `.projBorrows σ τ₁ R₁ ∈ A₁.projs` matches two distinct `.projLoans σ _ _` entries in `A₀.projs`,
    and symmetrically no `.projLoans σ τ₀ R₀ ∈ A₀.projs` matches two distinct `.projBorrows σ _ _` entries in `A₁.projs`. -/
def RegionAbs.uniqProjCancel (A₀ A₁ : RegionAbs) : Bool :=
  (List.range A₀.projs.length).all (fun i₀ =>
    (List.range A₀.projs.length).all (fun j₀ =>
      if i₀ == j₀ then Bool.true
      else match A₀.projs[i₀]?, A₀.projs[j₀]? with
      | some (.projLoans σ τ₀ R₀), some (.projLoans σ' τ₀' R₀') =>
        if σ == σ' then
          A₁.projs.all (fun p₁ =>
            match p₁ with
            | .projBorrows σ₁ τ₁ R₁ =>
              if σ₁ == σ then !(projMaskMatch τ₀ R₀ τ₁ R₁ && projMaskMatch τ₀' R₀' τ₁ R₁)
              else Bool.true
            | _ => Bool.true)
        else Bool.true
      | _, _ => Bool.true)) &&
  (List.range A₁.projs.length).all (fun i₁ =>
    (List.range A₁.projs.length).all (fun j₁ =>
      if i₁ == j₁ then Bool.true
      else match A₁.projs[i₁]?, A₁.projs[j₁]? with
      | some (.projBorrows σ τ₁ R₁), some (.projBorrows σ' τ₁' R₁') =>
        if σ == σ' then
          A₀.projs.all (fun p₀ =>
            match p₀ with
            | .projLoans σ₀ τ₀ R₀ =>
              if σ₀ == σ then !(projMaskMatch τ₀ R₀ τ₁ R₁ && projMaskMatch τ₀ R₀ τ₁' R₁')
              else Bool.true
            | _ => Bool.true)
        else Bool.true
      | _, _ => Bool.true))

theorem RegionAbs.uniqProjCancel_spec {A₀ A₁ : RegionAbs}
    (h : A₀.uniqProjCancel A₁ = Bool.true) :
    (∀ (i₀ j₀ : Nat) σ τ₀ R₀ τ₀' R₀', i₀ ≠ j₀ →
      A₀.projs[i₀]? = some (AbsProj.projLoans σ τ₀ R₀) →
      A₀.projs[j₀]? = some (AbsProj.projLoans σ τ₀' R₀') →
      ∀ τ₁ R₁, AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
        ¬ (projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true ∧ projMaskMatch τ₀' R₀' τ₁ R₁ = Bool.true)) ∧
    (∀ (i₁ j₁ : Nat) σ τ₁ R₁ τ₁' R₁', i₁ ≠ j₁ →
      A₁.projs[i₁]? = some (AbsProj.projBorrows σ τ₁ R₁) →
      A₁.projs[j₁]? = some (AbsProj.projBorrows σ τ₁' R₁') →
      ∀ τ₀ R₀, AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
        ¬ (projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true ∧ projMaskMatch τ₀ R₀ τ₁' R₁' = Bool.true)) := by
  simp only [RegionAbs.uniqProjCancel, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨h₀, h₁⟩
  constructor
  · intro i₀ j₀ σ τ₀ R₀ τ₀' R₀' hne hi₀ hj₀ τ₁ R₁ hm₁
    have hi₀_lt : i₀ < A₀.projs.length := (List.getElem?_eq_some_iff.mp hi₀).1
    have hj₀_lt : j₀ < A₀.projs.length := (List.getElem?_eq_some_iff.mp hj₀).1
    have hcell := h₀ i₀ hi₀_lt j₀ hj₀_lt
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hi₀, hj₀, beq_self_eq_true,
      List.all_eq_true] at hcell
    have hmatch := hcell (.projBorrows σ τ₁ R₁) hm₁
    simp only [beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at hmatch
    rintro ⟨hm₀, hm₀'⟩
    simp [hm₀, hm₀'] at hmatch
  · intro i₁ j₁ σ τ₁ R₁ τ₁' R₁' hne hi₁ hj₁ τ₀ R₀ hm₀
    have hi₁_lt : i₁ < A₁.projs.length := (List.getElem?_eq_some_iff.mp hi₁).1
    have hj₁_lt : j₁ < A₁.projs.length := (List.getElem?_eq_some_iff.mp hj₁).1
    have hcell := h₁ i₁ hi₁_lt j₁ hj₁_lt
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hi₁, hj₁, beq_self_eq_true,
      List.all_eq_true] at hcell
    have hmatch := hcell (.projLoans σ τ₀ R₀) hm₀
    simp only [beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at hmatch
    rintro ⟨hm₁, hm₁'⟩
    simp [hm₁, hm₁'] at hmatch

/-- Extract the relative `ValHole` path from any `Hole` below its root. -/
def holeToValHole : Hole → ValHole
  | .id _ | .abs _ _ => .here
  | .step h δ => .step (holeToValHole h) δ

/-- Whether a `ValHole` traverses through a `.borrowMut` constructor. -/
def valHoleHasBorrowMut : ValHole → Bool
  | .here => Bool.false
  | .step _ .borrowMut => Bool.true
  | .step vh _ => valHoleHasBorrowMut vh

theorem valHoleHasBorrowMut_prepend (δ : ValStep) (vh : ValHole) :
    valHoleHasBorrowMut (Hole.ValHole.prepend δ vh) =
      (match δ with | .borrowMut => Bool.true | _ => valHoleHasBorrowMut vh) := by
  induction vh with
  | here => cases δ <;> rfl
  | step vh' δ' ih =>
    cases δ' <;> cases δ <;> simp [Hole.ValHole.prepend, valHoleHasBorrowMut, ih]

/-- Values containing only plain data and shared borrows (no loans, mutable borrows,
    reserved borrows, or borrow-bearing `.symB`s), safe to drop when an abstraction's
    shared loan ends (`absEndSharedLoanDrop`). -/
def Val.isShrDropVal : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .sym _ _ | .ignored _ | .bot _ => Bool.true
  | .borrowShr _ _ => Bool.true
  | .pair v₀ v₁ => v₀.isShrDropVal && v₁.isShrDropVal
  | .left v _ | .right v _ => v.isShrDropVal
  | .loanShr _ _ | .loanMut _ _ | .borrowMut _ _ | .borrowRes _ _ | .symB _ _ => Bool.false

theorem Val.isShrDropVal_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) : v.isShrDropVal = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | pair _ _ ih₀ ih₁ =>
      simp only [Val.isPlainVal, Bool.and_eq_true] at h
      simp [Val.isShrDropVal, ih₀ h.1, ih₁ h.2]
  | left _ _ ih | right _ _ ih => exact ih h
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _
  | borrowRes _ _ | symB _ _ | ignored _ =>
      simp [Val.isPlainVal] at h

theorem Val.isShrDropVal_of_isStaticShrPayload_hasNoLoans {v : Val}
    (h : v.isStaticShrPayload = Bool.true) (hnl : v.hasNoLoans = Bool.true) :
    v.isShrDropVal = Bool.true :=
  Val.isShrDropVal_of_isPlainVal (Val.isPlainVal_of_isStaticShrPayload_hasNoLoans h hnl)

theorem Val.isShrDropVal_hasNoLoans {v : Val} (h : v.isShrDropVal = Bool.true) :
    v.hasNoLoans = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | ignored _ | bot _ | borrowShr _ _ => rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isShrDropVal, Bool.and_eq_true] at h
    simp [Val.hasNoLoans, ih₀ h.1, ih₁ h.2]
  | left _ _ ih | right _ _ ih =>
    simpa [Val.isShrDropVal, Val.hasNoLoans] using ih h
  | loanShr _ _ | loanMut _ _ | borrowMut _ _ | borrowRes _ _ | symB _ _ =>
    simp [Val.isShrDropVal] at h

theorem Val.isShrDropVal_containsLoanShr_false {v : Val} (h : v.isShrDropVal = Bool.true)
    (ℓ : Loan) : v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | ignored _ | bot _ | borrowShr _ _ => rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isShrDropVal, Bool.and_eq_true] at h
    simp [Val.containsLoanShr, ih₀ h.1, ih₁ h.2]
  | left _ _ ih | right _ _ ih =>
    simpa [Val.isShrDropVal, Val.containsLoanShr] using ih h
  | loanShr _ _ | loanMut _ _ | borrowMut _ _ | borrowRes _ _ | symB _ _ =>
    simp [Val.isShrDropVal] at h

theorem Val.isShrDropVal_containsLoanMut_false {v : Val} (h : v.isShrDropVal = Bool.true)
    (ℓ : Loan) : v.containsLoanMut ℓ = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | ignored _ | bot _ | borrowShr _ _ => rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isShrDropVal, Bool.and_eq_true] at h
    simp [Val.containsLoanMut, ih₀ h.1, ih₁ h.2]
  | left _ _ ih | right _ _ ih =>
    simpa [Val.isShrDropVal, Val.containsLoanMut] using ih h
  | loanShr _ _ | loanMut _ _ | borrowMut _ _ | borrowRes _ _ | symB _ _ =>
    simp [Val.isShrDropVal] at h

theorem Val.isShrDropVal_containsBorrowMut_false {v : Val} (h : v.isShrDropVal = Bool.true)
    (ℓ : Loan) : v.containsBorrowMut ℓ = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | ignored _ | bot _ | borrowShr _ _ => rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isShrDropVal, Bool.and_eq_true] at h
    simp [Val.containsBorrowMut, ih₀ h.1, ih₁ h.2]
  | left _ _ ih | right _ _ ih =>
    simpa [Val.isShrDropVal, Val.containsBorrowMut] using ih h
  | loanShr _ _ | loanMut _ _ | borrowMut _ _ | borrowRes _ _ | symB _ _ =>
    simp [Val.isShrDropVal] at h

theorem Val.isShrDropVal_hasNoSymB {v : Val} (h : v.isShrDropVal = Bool.true) :
    v.hasNoSymB = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | ignored _ | bot _ | borrowShr _ _ => rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isShrDropVal, Bool.and_eq_true] at h
    simp [Val.hasNoSymB, ih₀ h.1, ih₁ h.2]
  | left _ _ ih | right _ _ ih =>
    simpa [Val.isShrDropVal, Val.hasNoSymB] using ih h
  | loanShr _ _ | loanMut _ _ | borrowMut _ _ | borrowRes _ _ | symB _ _ =>
    simp [Val.isShrDropVal] at h

/-- Whether `v` contains a `.borrowShr` or `.borrowRes` at top level (not buried under `.loanShr`). -/
def Val.hasTopBorrowShrRes : Val → Bool
  | .borrowShr _ _ | .borrowRes _ _ => Bool.true
  | .pair v₀ v₁ => v₀.hasTopBorrowShrRes || v₁.hasTopBorrowShrRes
  | .left v _ | .right v _ | .borrowMut _ v => v.hasTopBorrowShrRes
  | .loanShr _ _ | .lit _ | .rawPtr _ _ _ | .sym _ _ | .symB _ _ | .bot _ | .loanMut _ _ | .ignored _ =>
    Bool.false

/-- Whether `v` contains `.borrowShr ℓ _` or `.borrowRes ℓ _` at top level (not buried under `.loanShr`). -/
def Val.containsTopBorrowShrRes (ℓ : Loan) : Val → Bool
  | .borrowShr ℓ' _ | .borrowRes ℓ' _ => ℓ' == ℓ
  | .pair v₀ v₁ => v₀.containsTopBorrowShrRes ℓ || v₁.containsTopBorrowShrRes ℓ
  | .left v _ | .right v _ | .borrowMut _ v => v.containsTopBorrowShrRes ℓ
  | .loanShr _ _ | .lit _ | .rawPtr _ _ _ | .sym _ _ | .symB _ _ | .bot _ | .loanMut _ _ | .ignored _ =>
    Bool.false

/-- Whether any value in `A.vals` contains `.borrowShr ℓ _` or `.borrowRes ℓ _` at top level. -/
def RegionAbs.containsTopBorrowShrRes (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.vals.any (Val.containsTopBorrowShrRes ℓ)

/-- Whether every `.borrowShr ℓ _` / `.borrowRes ℓ _` anywhere in `v` satisfies `p ℓ`. -/
def Val.allBorrowShrRes (p : Loan → Bool) : Val → Bool
  | .borrowShr ℓ _ | .borrowRes ℓ _ => p ℓ
  | .pair v₀ v₁ => v₀.allBorrowShrRes p && v₁.allBorrowShrRes p
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.allBorrowShrRes p
  | .lit _ | .rawPtr _ _ _ | .sym _ _ | .symB _ _ | .bot _ | .loanMut _ _ | .ignored _ =>
    Bool.true

theorem Val.allBorrowShrRes_eq_true_iff {p : Loan → Bool} {v : Val} :
    v.allBorrowShrRes p = Bool.true ↔
      ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → p ℓ = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | ignored _ =>
    simp [Val.allBorrowShrRes, Val.containsBorrowShrRes]
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp only [Val.allBorrowShrRes, Val.containsBorrowShrRes, beq_iff_eq]
    exact ⟨fun hp ℓ h => h ▸ hp, fun h => h ℓ' rfl⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.allBorrowShrRes, Val.containsBorrowShrRes] using ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.allBorrowShrRes, Bool.and_eq_true, Val.containsBorrowShrRes, Bool.or_eq_true]
    rw [ih₀, ih₁]
    exact ⟨fun ⟨h₀, h₁⟩ ℓ hb => hb.elim (h₀ ℓ) (h₁ ℓ),
      fun h => ⟨fun ℓ hb => h ℓ (.inl hb), fun ℓ hb => h ℓ (.inr hb)⟩⟩

theorem Val.containsTopBorrowShrRes_eq_false_of_hasTopBorrowShrRes_false {v : Val}
    (h : v.hasTopBorrowShrRes = Bool.false) (ℓ : Loan) :
    v.containsTopBorrowShrRes ℓ = Bool.false := by
  induction v with
  | loanShr _ _ | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | ignored _ => rfl
  | borrowShr _ _ | borrowRes _ _ => simp [Val.hasTopBorrowShrRes] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasTopBorrowShrRes, Bool.or_eq_false_iff] at h
    simp [Val.containsTopBorrowShrRes, ih₀ h.1, ih₁ h.2]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.hasTopBorrowShrRes, Val.containsTopBorrowShrRes] using ih h

theorem Val.containsBorrowShrRes_of_containsTopBorrowShrRes {ℓ : Loan} {v : Val}
    (h : v.containsTopBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true := by
  induction v with
  | loanShr _ _ | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | ignored _ =>
    simp [Val.containsTopBorrowShrRes] at h
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp only [Val.containsTopBorrowShrRes, beq_iff_eq] at h
    simp [Val.containsBorrowShrRes, h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsTopBorrowShrRes, Bool.or_eq_true] at h
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true]
    exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.containsBorrowShrRes] using ih h

theorem Val.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false {ℓ : Loan} {v : Val}
    (h : v.containsBorrowShrRes ℓ = Bool.false) :
    v.containsTopBorrowShrRes ℓ = Bool.false :=
  Bool.eq_false_iff.mpr fun ht => by
    rw [Val.containsBorrowShrRes_of_containsTopBorrowShrRes ht] at h; cases h

theorem Val.containsTopBorrowShrRes_eq_containsBorrowShrRes_of_no_loanShr {ℓ : Loan} {v : Val}
    (h : ∀ ℓ', v.containsLoanShr ℓ' = Bool.false) :
    v.containsTopBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | ignored _ => rfl
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp only [Val.containsTopBorrowShrRes, Val.containsBorrowShrRes]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)
  | loanShr ℓ' _ =>
    have hc := h ℓ'
    simp [Val.containsLoanShr] at hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsTopBorrowShrRes, Val.containsBorrowShrRes]
    have h₀ : ∀ ℓ', v₀.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
      have hc := h ℓ'; simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hc; exact hc.1
    have h₁ : ∀ ℓ', v₁.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
      have hc := h ℓ'; simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hc; exact hc.2
    rw [ih₀ h₀, ih₁ h₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.containsTopBorrowShrRes, Val.containsBorrowShrRes] using ih h

theorem RegionAbs.containsBorrowShrRes_of_containsTopBorrowShrRes {ℓ : Loan} {A : RegionAbs}
    (h : A.containsTopBorrowShrRes ℓ = Bool.true) :
    A.containsBorrowShrRes ℓ = Bool.true := by
  simp only [RegionAbs.containsTopBorrowShrRes, List.any_eq_true] at h
  obtain ⟨v, hv, ht⟩ := h
  exact List.any_eq_true.mpr ⟨v, hv, Val.containsBorrowShrRes_of_containsTopBorrowShrRes ht⟩

theorem RegionAbs.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false {ℓ : Loan}
    {A : RegionAbs} (h : A.containsBorrowShrRes ℓ = Bool.false) :
    A.containsTopBorrowShrRes ℓ = Bool.false :=
  Bool.eq_false_iff.mpr fun ht => by
    rw [RegionAbs.containsBorrowShrRes_of_containsTopBorrowShrRes ht] at h; cases h

theorem RegionAbs.containsTopBorrowShrRes_eq_containsBorrowShrRes_of_no_loanShr {ℓ : Loan}
    {A : RegionAbs} (h : ∀ ℓ', A.containsLoanShr ℓ' = Bool.false) :
    A.containsTopBorrowShrRes ℓ = A.containsBorrowShrRes ℓ := by
  refine Bool.eq_iff_iff.mpr ?_
  simp only [RegionAbs.containsTopBorrowShrRes, RegionAbs.containsBorrowShrRes, List.any_eq_true]
  constructor <;> rintro ⟨v, hv, hmv⟩ <;> refine ⟨v, hv, ?_⟩
  · rwa [← Val.containsTopBorrowShrRes_eq_containsBorrowShrRes_of_no_loanShr (fun ℓ' => by
      have ha := h ℓ'
      simp only [RegionAbs.containsLoanShr, List.any_eq_false] at ha
      exact Bool.eq_false_iff.mpr (ha v hv))]
  · rwa [Val.containsTopBorrowShrRes_eq_containsBorrowShrRes_of_no_loanShr (fun ℓ' => by
      have ha := h ℓ'
      simp only [RegionAbs.containsLoanShr, List.any_eq_false] at ha
      exact Bool.eq_false_iff.mpr (ha v hv))]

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
      (hnodup : (As.map RegionAbs.absId).Nodup) (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
      (hnonNested : ∀ A ∈ As, A.vals.all Val.noNestedMutSlots = Bool.true := by decide) :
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
          ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
      (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1 := by decide)
      (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true := by decide)
      (hnoWaiter : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
        A₀.absId ∉ C.waitsOn ∧ A₁.absId ∉ C.waitsOn := by decide)
      (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
        (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
          Val.borrowMut ℓ (.ignored τ) ∈ A.vals := by decide)
      (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
        (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
          A.containsLoanMut ℓ = Bool.true := by decide)
      (hwaits₀ : A₀.waitsOn = [] := by decide)
      (hwaits₁ : A₁.waitsOn = [] := by decide)
      (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false := by decide)
      (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false := by decide)
      (hchild₀ : A₀.childOutTys = [] := by decide)
      (hchild₁ : A₁.childOutTys = [] := by decide) :
      StateRelCoreI Ω_l (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)
  | mergeAbsWaits {Ω_l : State} {A₀ A₁ A : RegionAbs}
      (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId) (hmerge : MergeAbs A₀ A₁ A)
      (huniq₀ : Ω_l.UniqueAbsAt A₀.absId := by first | trivial | decide)
      (huniq₁ : Ω_l.UniqueAbsAt A₁.absId := by first | trivial | decide)
      (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId := by decide)
      (hnoDupShr : ∀ ℓ : Loan, A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
      (hnoDupMut : ∀ ℓ : Loan, A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
      (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1 := by decide)
      (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true := by decide)
      (hnoBoth : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
        ¬ (A₀.absId ∈ C.waitsOn ∧ A₁.absId ∈ C.waitsOn) := by decide)
      (hdisjWaits : ∀ w, w ∈ A₀.waitsOn → w ∉ A₁.waitsOn := by decide)
      (hdisjPendingLoans : ∀ p ∈ A₀.pendingProjLoansData, ∀ q ∈ A₁.pendingProjLoansData, p.1 ≠ q.1 := by decide)
      (hdisjPendingBorrows : ∀ p ∈ A₀.pendingProjBorrowsData, ∀ q ∈ A₁.pendingProjBorrowsData, p.1 ≠ q.1 := by decide)
      (hnoReach : Ω_l.waitsReachable A₀.absId A₁.absId = Bool.false ∧
        Ω_l.waitsReachable A₁.absId A₀.absId = Bool.false := by decide)
      (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
        (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
          Val.borrowMut ℓ (.ignored τ) ∈ A.vals := by decide)
      (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
        (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
          A.containsLoanMut ℓ = Bool.true := by decide) :
      StateRelCoreI Ω_l
        (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll
          A.absId A₁.absId).pushAbs A)
  | mergeParentChildWaits {Ω_l : State} {A₀ A₁ A' : RegionAbs}
      (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId) (hchild : A₁.absId ∈ A₀.waitsOn)
      (huniqW : A₀.waitsOn.Nodup := by decide)
      (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false := by decide)
      (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false := by decide)
      (hmerge : MergeAbs { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A')
      (huniq₀ : Ω_l.UniqueAbsAt A₀.absId := by first | trivial | decide)
      (huniq₁ : Ω_l.UniqueAbsAt A₁.absId := by first | trivial | decide)
      (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A'.absId := by decide)
      (hnoDupShr : ∀ ℓ : Loan, A₁.containsBorrowShrRes ℓ = Bool.true → A'.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
      (hnoDupMut : ∀ ℓ : Loan, A₀.containsLoanMut ℓ = Bool.true → A'.containsLoanMut ℓ = Bool.false →
          ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A'.containsLoan ℓ = Bool.false)
      (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1 := by decide)
      (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true := by decide)
      (hnoOtherWaiter₁ : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
        A₁.absId ∉ C.waitsOn := by decide)
      (hdisjWaits : ∀ w, w ∈ A₀.waitsOn → w ≠ A₁.absId → w ∉ A₁.waitsOn := by decide)
      (hnoReach₁₀ : Ω_l.waitsReachable A₁.absId A₀.absId = Bool.false := by decide)
      (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
        (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
          Val.borrowMut ℓ (.ignored τ) ∈ A'.vals := by decide)
      (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
        (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
          A'.containsLoanMut ℓ = Bool.true := by decide) :
      StateRelCoreI Ω_l
        (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll
          A'.absId A₁.absId).pushAbs { A' with edgeOutTys := A₀.edgeOutTys })
  | absTaintNoPureShr {Ω_l : State} {A : RegionAbs}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hfalse : A.noPureShr = Bool.false)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide)
      (hnoPureWaiter : ∀ C ∈ Ω_l.abs, A.absId ∈ C.waitsOn → C.noPureShr = Bool.true := by decide)
      (hnotStatic : A.isStatic = Bool.false := by decide) :
      StateRelCoreI Ω_l (Ω_l.updateAbsNoPureShr A.absId Bool.true)
  | clearAbs {Ω_l : State} {A : RegionAbs}
      (hA : Ω_l.findAbs? A.absId = some A) (hempty : A.vals = [] ∧ A.projs = [])
      (hwaits : A.waitsOn = [] := by decide)
      (hnoWaiter : ∀ C ∈ Ω_l.abs, A.absId ∉ C.waitsOn := by decide)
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
      (hcan : v.canTakeImmBor = Bool.true := by decide)
      (hnotTopAbs : h.insideAbs = Bool.false ∨ h.insideSharedValue = Bool.true := by decide) :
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
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃ := by first | exact .nil _ | assumption)
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide) :
      StateRelCoreI Ω_l
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
  | absEndSharedLoan {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hinAbs : h.insideAbs = Bool.true) (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ) (hupd : Ω_l.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ) (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnoTopBsr : v.hasTopBorrowShrRes = Bool.false := by first | rfl | decide)
      (hnotTopStatic : h.insideStaticAbs Ω_l = Bool.true → h.insideSharedValue = Bool.true := by decide) :
      StateRelCoreI Ω_l Ω_r
  | absEndSharedLoanDrop {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {v : Val} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.loanShr ℓ v] ++ suf)
      (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ)
      (hdrop : v.isShrDropVal = Bool.true)
      (hfreshLoan : (Ω_l.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide)
      (hborHasLoan : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → Ω_l.containsLoanShr ℓ') :
      StateRelCoreI Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf))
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
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r := by first | exact .nil _ | assumption)
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide) :
      StateRelCoreI Ω_l
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
  | absClearValue {Ω_l : State} {A : RegionAbs} {v : Val} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A) (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hvals : A.vals = pre ++ [v] ++ suf) (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelCoreI Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf))
  /-- Drop an owned `.symB σ τ` from an abstraction (`ToAbs.sharedLoan` dead-ends the lender's `projLoans σ`). -/
  | absClearSymB {Ω_l : State} {A : RegionAbs} {σ : SymId} {τ : Ty} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.symB σ τ] ++ suf)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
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
  | absPermProjs {Ω_l : State} {A : RegionAbs} {projs' : List AbsProj}
      (hA : Ω_l.findAbs? A.absId = some A) (hperm : A.projs.Perm projs')
      (hpendNodup : A.pendingProjLoansData.Nodup ∧ A.pendingProjBorrowsData.Nodup := by decide)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelCoreI Ω_l (Ω_l.updateAbsProjs A.absId projs')
  | substLoan {Ω_l : State} {ℓ_new ℓ_old : Loan}
      (hfresh : Ω_l.FreshLoan ℓ_new) (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
      StateRelCoreI Ω_l (Ω_l.substLoan ℓ_new ℓ_old)
  | botCongr {Ω_l Ω_r : State} {h : Hole} {τ₁ τ₂ : Ty}
      (hlook : Ω_l.lookup h = some (.bot τ₁)) (hupd : Ω_l.update h (.bot τ₂) = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnotInBor : h.insideAbs = Bool.true → valHoleHasBorrowMut (holeToValHole h) = Bool.false := by decide) :
      StateRelCoreI Ω_l Ω_r
  | borrowCongr {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {τ₁ τ₂ : Ty} {v₁ v₂ : Val}
      (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
            (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
      (hlook : Ω_l.lookup h = some v₁) (hupd : Ω_l.update h v₂ = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnotInBor : h.insideAbs = Bool.true → valHoleHasBorrowMut (holeToValHole h) = Bool.false := by decide) :
      StateRelCoreI Ω_l Ω_r
  | toSymbolicWithBorrows {Ω_l Ω_mid : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
      {absId : AbsId} {regions : List RegionVar} {As : List RegionAbs}
      (hlook : Ω_l.lookup h = some v)
      (hmove : v.canMove = Bool.true := by decide)
      (hmutPlain : v.mutBorrowPayloadsPlain = Bool.true := by decide)
      (hflat : τ.flatMut = Bool.true := by decide)
      (hhb : τ.hasBorrows = Bool.true := by decide)
      (hnotInBor : h.insideBorrowedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide)
      (hfreshSym : Ω_l.FreshSym σ) (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h (.symB σ τ) = some Ω_mid)
      (htoAbs : ToAbs v As)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : EqUpToRegions (stateValTy Ω_l v) τ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide)
      (hnoSymB : v.hasNoSymB = Bool.true := by decide)
      (haddr : h.hasLLBCAddr = Bool.true := by decide)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide)
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide)
      (hnoStaticTy : τ.containsRegion staticRegion = Bool.false := by decide) :
      StateRelCoreI Ω_l (Ω_mid.pushAbs
        { absId := absId
          regions := regions
          vals := As.flatMap RegionAbs.vals
          projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) })
  | substSymB {Ω_l : State} {σ_new σ_old : SymId}
      (hbound : Ω_l.containsSym σ_old = Bool.true)
      (hfresh : Ω_l.FreshSym σ_new)
      (hvals : Ω_l.hasValsSym σ_old = Bool.true := by decide) :
      StateRelCoreI Ω_l (Ω_l.substSymB σ_new σ_old)
  /-- Join-side nested mutable borrow reborrowing: lifts `.borrowMut ℓ₀ v₀` (`v₀ : τ_in`
      with `τ_in.hasBorrows ∧ τ_in.flatMut`) into `.borrowMut ℓ_pp (.symB σ_pp τ_in)` backed by
      `A_outer ← A_pipe ← A_main`. -/
  | joinNestedMutBor {Ω_l Ω_mid : State} {h : Hole} {ℓ₀ ℓ_pp : Loan} {v₀ : Val}
      {σ_pp : SymId} {τ_in : Ty} {id_outer id_pipe id_main : AbsId}
      {regions_outer : List RegionVar} {As : List RegionAbs}
      (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v₀))
      (hbor : τ_in.hasBorrows = Bool.true := by decide)
      (hflat : τ_in.flatMut = Bool.true := by decide)
      (hnotInBor : h.insideBorrowedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide)
      (hmutPlain : v₀.mutBorrowPayloadsPlain = Bool.true := by decide)
      (hfreshLoan : Ω_l.FreshLoan ℓ_pp) (hfreshSym : Ω_l.FreshSym σ_pp)
      (hupd : Ω_l.update h (.borrowMut ℓ_pp (.symB σ_pp τ_in)) = some Ω_mid)
      (htoAbs : ToAbs v₀ As)
      (hfreshOuter : Ω_mid.FreshAbsId id_outer)
      (hfreshPipe : Ω_mid.FreshAbsId id_pipe)
      (hfreshMain : Ω_mid.FreshAbsId id_main)
      (hne_op : id_outer ≠ id_pipe) (hne_om : id_outer ≠ id_main) (hne_pm : id_pipe ≠ id_main)
      (hsize : v₀.sizeof = τ_in.sizeof := by rfl)
      (hty : EqUpToRegions (stateValTy Ω_l v₀) τ_in := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnoRefInRef : τ_in.noRefInRef = Bool.true := by decide)
      (hnoSymB : v₀.hasNoSymB = Bool.true := by decide)
      (haddr : h.hasLLBCAddr = Bool.true := by decide)
      (hnr : τ_in.noRawPtrRegions = Bool.true := by decide)
      (hmove : v₀.canMove = Bool.true := by decide)
      (hnoStaticReg : regions_outer.contains staticRegion = Bool.false := by decide)
      (hnoStaticTy : τ_in.containsRegion staticRegion = Bool.false := by decide) :
      StateRelCoreI Ω_l
        (((Ω_mid.pushAbs
          { absId := id_outer
            regions := regions_outer
            vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in]
            projs := []
            waitsOn := []
            edgeOutTys := [(id_pipe, [])] }).pushAbs
          { absId := id_pipe
            regions := τ_in.distinctRegions
            vals := []
            projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
                     τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r])
            waitsOn := [id_outer]
            edgeOutTys := [(id_main, [])] }).pushAbs
          { absId := id_main
            regions := τ_in.distinctRegions
            vals := As.flatMap RegionAbs.vals
            projs := As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => .projLoans σ_pp τ_in [r])
            waitsOn := [id_pipe]
            edgeOutTys := [] })
  | splitProjLoans {Ω_l : State} {A : RegionAbs} {σ : SymId} {τ τ₁ τ₂ : Ty}
      {Rs R₁ R₂ : List RegionVar} {pre suf : List AbsProj}
      (hA : Ω_l.findAbs? A.absId = some A)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide)
      (hprojs : A.projs = pre ++ [.projLoans σ τ Rs] ++ suf)
      (hsplit : isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true := by decide)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide)
      (hflat : τ.flatMut = Bool.true := by decide)
      (hnotValSym : ¬ Ω_l.containsSymBInVals σ := by decide)
      (hne₁ : R₁ ≠ [] := by decide)
      (hne₂ : R₂ ≠ [] := by decide)
      (hndR : (R₁ ++ R₂).Nodup := by decide)
      (hfreshGlobal : ∀ r ∈ R₁ ++ R₂, ∀ B ∈ Ω_l.abs,
        ∀ p ∈ if B.absId == A.absId then pre ++ suf else B.projs,
        p.isProjLoans = Bool.true → p.symId = σ → r ∉ p.regions := by decide) :
      StateRelCoreI Ω_l (Ω_l.updateAbsProjs A.absId (pre ++ [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf))
  | splitProjBorrows {Ω_l : State} {A : RegionAbs} {σ : SymId} {τ τ₁ τ₂ : Ty}
      {Rs R₁ R₂ : List RegionVar} {pre suf : List AbsProj}
      (hA : Ω_l.findAbs? A.absId = some A)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide)
      (hprojs : A.projs = pre ++ [.projBorrows σ τ Rs] ++ suf)
      (hsplit : isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true := by decide)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide)
      (hflat : τ.flatMut = Bool.true := by decide)
      (hne₁ : R₁ ≠ [] := by decide)
      (hne₂ : R₂ ≠ [] := by decide)
      (hneR : R₁ ≠ R₂ := by decide)
      (hlocalFresh : ∀ p ∈ pre ++ suf,
        p.isProjBorrows = Bool.true → p.symId = σ → p.regions ≠ R₁ ∧ p.regions ≠ R₂ := by decide) :
      StateRelCoreI Ω_l (Ω_l.updateAbsProjs A.absId (pre ++ [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ++ suf))
  | dropStaticMut {Ω_l Ω_r : State} {h_bor : Hole} {ℓ : Loan} {v_plain : Val} {A : RegionAbs} {τ : Ty}
      (hlook : Ω_l.lookup h_bor = some (.borrowMut ℓ v_plain))
      (hnotInBor : h_bor.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_bor.insideAbs = Bool.false)
      (hplain : v_plain.isPlainVal = Bool.true)
      (hA : A ∈ Ω_l.abs)
      (hstatic : A.isStatic = Bool.true := by decide)
      (hloan : .loanMut ℓ τ ∈ A.vals)
      (hnoBor : τ.hasBorrows = Bool.false := by decide)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide)
      (hupd : Ω_l.update h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω_r) :
      StateRelCoreI Ω_l Ω_r
  | dropStaticLoanMut {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {τ : Ty} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hstatic : A.isStatic = Bool.true := by decide)
      (hvals : A.vals = pre ++ [.loanMut ℓ τ] ++ suf)
      (hnoBor : ¬ Ω_l.containsBorrowMut ℓ)
      (hfreshLoan : (Ω_l.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelCoreI Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf))
  | dropStaticShr {Ω_l Ω_r : State} {h : Hole} {ℓ_s : Loan} {τ : Ty} {A : RegionAbs}
      (hlook : Ω_l.lookup h = some (.borrowShr ℓ_s τ))
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hA : A ∈ Ω_l.abs)
      (hstatic : A.isStatic = Bool.true := by decide)
      (hloan : A.containsLoanShr ℓ_s = Bool.true)
      (hupd : Ω_l.update h (.bot (.ref 0 τ)) = some Ω_r) :
      StateRelCoreI Ω_l Ω_r
  | introEmptyAbs {Ω_l : State} {absId : AbsId} {regions : List RegionVar}
      (hfresh : Ω_l.FreshAbsId absId)
      (hstaticReg : (!regions.contains staticRegion || regions == [staticRegion]) = Bool.true := by decide) :
      StateRelCoreI Ω_l (Ω_l.pushAbs { absId := absId, regions := regions, vals := [] })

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
      (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
      (hnonNested : ∀ A ∈ As, A.vals.all Val.noNestedMutSlots = Bool.true := by decide) :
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
        by intro _ h₀ h₁; rw [h₀] at *; cases h₁)
      (hnoUncancProj : ∀ (σ : SymId) (τ₀ τ₁ : Ty) (R₀ R₁ : List RegionVar),
        AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
        AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
          AbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧
          AbsProj.projBorrows σ τ₁ R₁ ∉ A.projs :=
        by intro _ _ _ _ _ h₀; cases h₀)
      (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1 := by decide)
      (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true := by decide)
      (hnoWaiter : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
        A₀.absId ∉ C.waitsOn ∧ A₁.absId ∉ C.waitsOn := by decide)
      (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
        (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
          Val.borrowMut ℓ (.ignored τ) ∈ A.vals := by decide)
      (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
        (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
          A.containsLoanMut ℓ = Bool.true := by decide)
      (hwaits₀ : A₀.waitsOn = [] := by decide)
      (hwaits₁ : A₁.waitsOn = [] := by decide)
      (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false := by decide)
      (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false := by decide)
      (hchild₀ : A₀.childOutTys = [] := by decide)
      (hchild₁ : A₁.childOutTys = [] := by decide) :
      StateRelITree Ω_l (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) k_r k_l
  | mergeAbsWaits {Ω_l : State} {A₀ A₁ A : RegionAbs}
      {k_r : ContITree E R}
      (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId) (hmerge : MergeAbs A₀ A₁ A)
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
        by intro _ h₀ h₁; rw [h₀] at *; cases h₁)
      (hnoUncancProj : ∀ (σ : SymId) (τ₀ τ₁ : Ty) (R₀ R₁ : List RegionVar),
        AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
        AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
          AbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧
          AbsProj.projBorrows σ τ₁ R₁ ∉ A.projs :=
        by intro _ _ _ _ _ h₀; cases h₀)
      (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1 := by decide)
      (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true := by decide)
      (hnoBoth : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
        ¬ (A₀.absId ∈ C.waitsOn ∧ A₁.absId ∈ C.waitsOn) := by decide)
      (hdisjWaits : ∀ w, w ∈ A₀.waitsOn → w ∉ A₁.waitsOn := by decide)
      (hdisjPendingLoans : ∀ p ∈ A₀.pendingProjLoansData, ∀ q ∈ A₁.pendingProjLoansData, p.1 ≠ q.1 := by decide)
      (hdisjPendingBorrows : ∀ p ∈ A₀.pendingProjBorrowsData, ∀ q ∈ A₁.pendingProjBorrowsData, p.1 ≠ q.1 := by decide)
      (hnoReach : Ω_l.waitsReachable A₀.absId A₁.absId = Bool.false ∧
        Ω_l.waitsReachable A₁.absId A₀.absId = Bool.false := by decide)
      (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
        (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
          Val.borrowMut ℓ (.ignored τ) ∈ A.vals := by decide)
      (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
        (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
          A.containsLoanMut ℓ = Bool.true := by decide) :
      StateRelITree Ω_l
        (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll
          A.absId A₁.absId).pushAbs A)
        k_r (synthesizeMergeAbsWaitsITree Ω_l A₀ A₁ A k_r)
  | mergeParentChildWaits {Ω_l : State} {A₀ A₁ A' : RegionAbs}
      {k_r : ContITree E R}
      (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId) (hchild : A₁.absId ∈ A₀.waitsOn)
      (huniqW : A₀.waitsOn.Nodup := by decide)
      (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false := by decide)
      (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false := by decide)
      (hmerge : MergeAbs { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A')
      (huniq₀ : Ω_l.UniqueAbsAt A₀.absId := by first | trivial | decide)
      (huniq₁ : Ω_l.UniqueAbsAt A₁.absId := by first | trivial | decide)
      (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A'.absId := by decide)
      (hnoDupShr : ∀ ℓ : Loan,
        A₁.containsBorrowShrRes ℓ = Bool.true → A'.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂)
      (hnoDupMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A'.containsLoanMut ℓ = Bool.false →
          ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A'.containsLoan ℓ = Bool.false :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂)
      (hnoUncancMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
          A'.containsLoanMut ℓ = Bool.false :=
        by intro _ h₀ h₁; rw [h₀] at *; cases h₁)
      (hnoUncancProj : ∀ (σ : SymId) (τ₀ τ₁ : Ty) (R₀ R₁ : List RegionVar),
        AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
        AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
          AbsProj.projLoans σ τ₀ R₀ ∉ A'.projs ∧
          AbsProj.projBorrows σ τ₁ R₁ ∉ A'.projs :=
        by intro _ _ _ _ _ h₀; cases h₀)
      (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1 := by decide)
      (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true := by decide)
      (hnoOtherWaiter₁ : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
        A₁.absId ∉ C.waitsOn := by decide)
      (hdisjWaits : ∀ w, w ∈ A₀.waitsOn → w ≠ A₁.absId → w ∉ A₁.waitsOn := by decide)
      (hnoReach₁₀ : Ω_l.waitsReachable A₁.absId A₀.absId = Bool.false := by decide)
      (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
        (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
          Val.borrowMut ℓ (.ignored τ) ∈ A'.vals := by decide)
      (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
        (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
          A'.containsLoanMut ℓ = Bool.true := by decide) :
      StateRelITree Ω_l
        (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll
          A'.absId A₁.absId).pushAbs { A' with edgeOutTys := A₀.edgeOutTys })
        k_r (synthesizeMergeParentChildITree Ω_l A₀ A₁ { A' with edgeOutTys := A₀.edgeOutTys } k_r)
  | absTaintNoPureShr {Ω_l : State} {A : RegionAbs} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hfalse : A.noPureShr = Bool.false)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide)
      (hnoPureWaiter : ∀ C ∈ Ω_l.abs, A.absId ∈ C.waitsOn → C.noPureShr = Bool.true := by decide)
      (hnotStatic : A.isStatic = Bool.false := by decide) :
      StateRelITree Ω_l (Ω_l.updateAbsNoPureShr A.absId Bool.true) k_r k_r
  | clearAbs {Ω_l : State} {A : RegionAbs} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A) (hempty : A.vals = [] ∧ A.projs = [])
      (hwaits : A.waitsOn = [] := by decide)
      (hnoWaiter : ∀ C ∈ Ω_l.abs, A.absId ∉ C.waitsOn := by decide)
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
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃ := by first | exact .nil _ | assumption)
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide) :
      StateRelITree Ω_l
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
        k_r (bindValSymsITree v_fresh f_v (fun ρ => k_r (ρ.setBack absId (fun _ => .ret []))))
  | absEndSharedLoan {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val} {k_r : ContITree E R}
      (hinAbs : h.insideAbs = Bool.true) (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ) (hupd : Ω_l.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ) (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnoTopBsr : v.hasTopBorrowShrRes = Bool.false := by first | rfl | decide)
      (hnotTopStatic : h.insideStaticAbs Ω_l = Bool.true → h.insideSharedValue = Bool.true := by decide) :
      StateRelITree Ω_l Ω_r k_r k_r
  | absEndSharedLoanDrop {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {v : Val}
      {pre suf : List Val} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.loanShr ℓ v] ++ suf)
      (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ)
      (hdrop : v.isShrDropVal = Bool.true)
      (hfreshLoan : (Ω_l.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide)
      (hborHasLoan : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → Ω_l.containsLoanShr ℓ') :
      StateRelITree Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf)) k_r k_r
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
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r := by first | exact .nil _ | assumption)
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide) :
      StateRelITree Ω_l
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
        k_r (bindValSymsITree v_fresh f_v (fun ρ => k_r (ρ.setBack absId (fun _ => .ret []))))
  | absClearValue {Ω_l : State} {A : RegionAbs} {v : Val} {pre suf : List Val} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A) (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hvals : A.vals = pre ++ [v] ++ suf) (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelITree Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf)) k_r k_r
  /-- Drop an owned `.symB σ τ` from an abstraction (`ToAbs.sharedLoan` dead-ends the lender's `projLoans σ`). -/
  | absClearSymB {Ω_l : State} {A : RegionAbs} {σ : SymId} {τ : Ty} {pre suf : List Val}
      {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.symB σ τ] ++ suf)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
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
  | absPermProjs {Ω_l : State} {A : RegionAbs} {projs' : List AbsProj} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A) (hperm : A.projs.Perm projs')
      (hpendNodup : A.pendingProjLoansData.Nodup ∧ A.pendingProjBorrowsData.Nodup := by decide)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelITree Ω_l (Ω_l.updateAbsProjs A.absId projs') k_r
        (synthesizeAbsPermProjsITree A projs' k_r)
  | substLoan {Ω_l : State} {ℓ_new ℓ_old : Loan} {k_r : ContITree E R}
      (hfresh : Ω_l.FreshLoan ℓ_new) (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
      StateRelITree Ω_l (Ω_l.substLoan ℓ_new ℓ_old) k_r k_r
  | botCongr {Ω_l Ω_r : State} {h : Hole} {τ₁ τ₂ : Ty} {k_r : ContITree E R}
      (hlook : Ω_l.lookup h = some (.bot τ₁)) (hupd : Ω_l.update h (.bot τ₂) = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnotInBor : h.insideAbs = Bool.true → valHoleHasBorrowMut (holeToValHole h) = Bool.false := by decide) :
      StateRelITree Ω_l Ω_r k_r k_r
  | borrowCongr {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {τ₁ τ₂ : Ty} {v₁ v₂ : Val} {k_r : ContITree E R}
      (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
            (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
      (hlook : Ω_l.lookup h = some v₁) (hupd : Ω_l.update h v₂ = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnotInBor : h.insideAbs = Bool.true → valHoleHasBorrowMut (holeToValHole h) = Bool.false := by decide) :
      StateRelITree Ω_l Ω_r k_r k_r
  | toSymbolicWithBorrows {Ω_l Ω_mid : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
      {absId : AbsId} {regions : List RegionVar} {As : List RegionAbs}
      {k_r : ContITree E R} {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (hlook : Ω_l.lookup h = some v)
      (hmove : v.canMove = Bool.true := by decide)
      (hmutPlain : v.mutBorrowPayloadsPlain = Bool.true := by decide)
      (hflat : τ.flatMut = Bool.true := by decide)
      (hhb : τ.hasBorrows = Bool.true := by decide)
      (hnotInBor : h.insideBorrowedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide)
      (hfreshSym : Ω_l.FreshSym σ) (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h (.symB σ τ) = some Ω_mid)
      (htoAbs : ToAbs v As)
      (he : HoleOrValITree Ω_l h v f_v)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : EqUpToRegions (stateValTy Ω_l v) τ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide)
      (hnoSymB : v.hasNoSymB = Bool.true := by decide)
      (haddr : h.hasLLBCAddr = Bool.true := by decide)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide)
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide)
      (hnoStaticTy : τ.containsRegion staticRegion = Bool.false := by decide) :
      StateRelITree Ω_l (Ω_mid.pushAbs
        { absId := absId
          regions := regions
          vals := As.flatMap RegionAbs.vals
          projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) })
        k_r (synthesizeToAbsWithBorrowsITree σ τ absId v As f_v k_r regions)
  | substSymB {Ω_l : State} {σ_new σ_old : SymId} {k_r : ContITree E R}
      (hbound : Ω_l.containsSym σ_old = Bool.true)
      (hfresh : Ω_l.FreshSym σ_new)
      (hvals : Ω_l.hasValsSym σ_old = Bool.true := by decide) :
      StateRelITree Ω_l (Ω_l.substSymB σ_new σ_old) k_r
        (fun ρ => match ρ.getVar (.sym σ_old) with
          | some dv => k_r (ρ.setVar (.sym σ_new) dv)
          | none => k_r ρ)
  /-- Join-side nested mutable borrow reborrowing: lifts `.borrowMut ℓ₀ v₀` (`v₀ : τ_in`
      with `τ_in.hasBorrows ∧ τ_in.flatMut`) into `.borrowMut ℓ_pp (.symB σ_pp τ_in)` backed by
      `A_outer ← A_pipe ← A_main`. -/
  | joinNestedMutBor {Ω_l Ω_mid : State} {h : Hole} {ℓ₀ ℓ_pp : Loan} {v₀ : Val}
      {σ_pp : SymId} {τ_in : Ty} {id_outer id_pipe id_main : AbsId}
      {regions_outer : List RegionVar} {As : List RegionAbs}
      {k_r : ContITree E R} {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v₀))
      (hbor : τ_in.hasBorrows = Bool.true := by decide)
      (hflat : τ_in.flatMut = Bool.true := by decide)
      (hnotInBor : h.insideBorrowedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide)
      (hmutPlain : v₀.mutBorrowPayloadsPlain = Bool.true := by decide)
      (hfreshLoan : Ω_l.FreshLoan ℓ_pp) (hfreshSym : Ω_l.FreshSym σ_pp)
      (hupd : Ω_l.update h (.borrowMut ℓ_pp (.symB σ_pp τ_in)) = some Ω_mid)
      (htoAbs : ToAbs v₀ As)
      (he : HoleOrValITree Ω_l h v₀ f_v)
      (hfreshOuter : Ω_mid.FreshAbsId id_outer)
      (hfreshPipe : Ω_mid.FreshAbsId id_pipe)
      (hfreshMain : Ω_mid.FreshAbsId id_main)
      (hne_op : id_outer ≠ id_pipe) (hne_om : id_outer ≠ id_main) (hne_pm : id_pipe ≠ id_main)
      (hsize : v₀.sizeof = τ_in.sizeof := by rfl)
      (hty : EqUpToRegions (stateValTy Ω_l v₀) τ_in := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnoRefInRef : τ_in.noRefInRef = Bool.true := by decide)
      (hnoSymB : v₀.hasNoSymB = Bool.true := by decide)
      (haddr : h.hasLLBCAddr = Bool.true := by decide)
      (hnr : τ_in.noRawPtrRegions = Bool.true := by decide)
      (hmove : v₀.canMove = Bool.true := by decide)
      (hnoStaticReg : regions_outer.contains staticRegion = Bool.false := by decide)
      (hnoStaticTy : τ_in.containsRegion staticRegion = Bool.false := by decide) :
      StateRelITree Ω_l
        (((Ω_mid.pushAbs
          { absId := id_outer
            regions := regions_outer
            vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in]
            projs := []
            waitsOn := []
            edgeOutTys := [(id_pipe, [])] }).pushAbs
          { absId := id_pipe
            regions := τ_in.distinctRegions
            vals := []
            projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
                     τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r])
            waitsOn := [id_outer]
            edgeOutTys := [(id_main, [])] }).pushAbs
          { absId := id_main
            regions := τ_in.distinctRegions
            vals := As.flatMap RegionAbs.vals
            projs := As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => .projLoans σ_pp τ_in [r])
            waitsOn := [id_pipe]
            edgeOutTys := [] })
        k_r (synthesizeJoinNestedMutBorITree ℓ₀ ℓ_pp σ_pp τ_in id_outer id_pipe id_main regions_outer v₀ As f_v k_r)
  | splitProjLoans {Ω_l : State} {A : RegionAbs} {σ : SymId} {τ τ₁ τ₂ : Ty}
      {Rs R₁ R₂ : List RegionVar} {pre suf : List AbsProj} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide)
      (hprojs : A.projs = pre ++ [.projLoans σ τ Rs] ++ suf)
      (hsplit : isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true := by decide)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide)
      (hflat : τ.flatMut = Bool.true := by decide)
      (hnotValSym : ¬ Ω_l.containsSymBInVals σ := by decide)
      (hne₁ : R₁ ≠ [] := by decide)
      (hne₂ : R₂ ≠ [] := by decide)
      (hndR : (R₁ ++ R₂).Nodup := by decide)
      (hfreshGlobal : ∀ r ∈ R₁ ++ R₂, ∀ B ∈ Ω_l.abs,
        ∀ p ∈ if B.absId == A.absId then pre ++ suf else B.projs,
        p.isProjLoans = Bool.true → p.symId = σ → r ∉ p.regions := by decide) :
      StateRelITree Ω_l (Ω_l.updateAbsProjs A.absId (pre ++ [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf))
        k_r (synthesizeSplitProjLoansITree A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k_r)
  | splitProjBorrows {Ω_l : State} {A : RegionAbs} {σ : SymId} {τ τ₁ τ₂ : Ty}
      {Rs R₁ R₂ : List RegionVar} {pre suf : List AbsProj} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide)
      (hprojs : A.projs = pre ++ [.projBorrows σ τ Rs] ++ suf)
      (hsplit : isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true := by decide)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide)
      (hflat : τ.flatMut = Bool.true := by decide)
      (hne₁ : R₁ ≠ [] := by decide)
      (hne₂ : R₂ ≠ [] := by decide)
      (hneR : R₁ ≠ R₂ := by decide)
      (hlocalFresh : ∀ p ∈ pre ++ suf,
        p.isProjBorrows = Bool.true → p.symId = σ → p.regions ≠ R₁ ∧ p.regions ≠ R₂ := by decide) :
      StateRelITree Ω_l (Ω_l.updateAbsProjs A.absId (pre ++ [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ++ suf))
        k_r (synthesizeSplitProjBorrowsITree A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k_r)
  | dropStaticMut {Ω_l Ω_r : State} {h_bor : Hole} {ℓ : Loan} {v_plain : Val}
      {A : RegionAbs} {τ : Ty} {k_r : ContITree E R}
      (hlook : Ω_l.lookup h_bor = some (.borrowMut ℓ v_plain))
      (hnotInBor : h_bor.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_bor.insideAbs = Bool.false)
      (hplain : v_plain.isPlainVal = Bool.true)
      (hA : A ∈ Ω_l.abs)
      (hstatic : A.isStatic = Bool.true := by decide)
      (hloan : .loanMut ℓ τ ∈ A.vals)
      (hnoBor : τ.hasBorrows = Bool.false := by decide)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide)
      (hupd : Ω_l.update h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω_r) :
      StateRelITree Ω_l Ω_r k_r k_r
  | dropStaticLoanMut {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {τ : Ty}
      {pre suf : List Val} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hstatic : A.isStatic = Bool.true := by decide)
      (hvals : A.vals = pre ++ [.loanMut ℓ τ] ++ suf)
      (hnoBor : ¬ Ω_l.containsBorrowMut ℓ)
      (hfreshLoan : (Ω_l.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelITree Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf)) k_r k_r
  | dropStaticShr {Ω_l Ω_r : State} {h : Hole} {ℓ_s : Loan} {τ : Ty}
      {A : RegionAbs} {k_r : ContITree E R}
      (hlook : Ω_l.lookup h = some (.borrowShr ℓ_s τ))
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hA : A ∈ Ω_l.abs)
      (hstatic : A.isStatic = Bool.true := by decide)
      (hloan : A.containsLoanShr ℓ_s = Bool.true)
      (hupd : Ω_l.update h (.bot (.ref 0 τ)) = some Ω_r) :
      StateRelITree Ω_l Ω_r k_r k_r
  | introEmptyAbs {Ω_l : State} {absId : AbsId} {regions : List RegionVar} {k_r : ContITree E R}
      (hfresh : Ω_l.FreshAbsId absId)
      (hstaticReg : (!regions.contains staticRegion || regions == [staticRegion]) = Bool.true := by decide) :
      StateRelITree Ω_l (Ω_l.pushAbs { absId := absId, regions := regions, vals := [] })
        k_r (fun ρ => k_r (ρ.setBack absId (fun _ => .ret [])))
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
  | toAbs hlook htoAbs hnodup hfresh hnonNested =>
    exact .toAbs hlook htoAbs.toToAbs hnodup hfresh hnonNested
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut _ _ hdisjProjBorrows huniqProjCancel hnoWaiter hnoCB hnoCL hw₀ hw₁ hnp₀ hnp₁ hc₀ hc₁ =>
    exact .mergeAbs hA₀ hA₁ hne hmerge.toMergeAbs huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hdisjProjBorrows huniqProjCancel hnoWaiter hnoCB hnoCL hw₀ hw₁ hnp₀ hnp₁ hc₀ hc₁
  | mergeAbsWaits hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut _ _ hdisjProjBorrows huniqProjCancel hnoBoth hdisjWaits hdisjPendingLoans hdisjPendingBorrows hnoReach hnoCB hnoCL =>
    exact .mergeAbsWaits hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hdisjProjBorrows huniqProjCancel hnoBoth hdisjWaits hdisjPendingLoans hdisjPendingBorrows hnoReach hnoCB hnoCL
  | mergeParentChildWaits hA₀ hA₁ hne hchild huniqW hnoPending₀ hnoPending₁ hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut _ _ hdisjProjBorrows huniqProjCancel hnoOtherWaiter₁ hdisjWaits hnoReach₁₀ hnoCB hnoCL =>
    exact .mergeParentChildWaits hA₀ hA₁ hne hchild huniqW hnoPending₀ hnoPending₁ hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hdisjProjBorrows huniqProjCancel hnoOtherWaiter₁ hdisjWaits hnoReach₁₀ hnoCB hnoCL
  | absTaintNoPureShr hA hfalse huniq hnoPureWaiter hnotStatic =>
    exact .absTaintNoPureShr hA hfalse huniq hnoPureWaiter hnotStatic
  | clearAbs hA hempty hwaits hnoWaiter huniq => exact .clearAbs hA hempty hwaits hnoWaiter huniq
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon _ hsize hnotInShr hnotInAbs hty _ =>
    exact .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan _ hnotInAbs _ =>
    exact .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan (Or.inl hnotInAbs)
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon _ hsize huniq hty _ _ =>
    exact .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hty
  | freshSharedBorrow hlook hfreshAnon _ hty => exact .freshSharedBorrow hlook hfreshAnon hty
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew _ hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hnoStaticReg =>
    exact .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hnoStaticReg
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq hnoTopBsr hnotTopStatic =>
    exact .absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq hnoTopBsr hnotTopStatic
  | absEndSharedLoanDrop hA hvals hnoBor hdrop hfreshLoan huniq hborHasLoan =>
    exact .absEndSharedLoanDrop hA hvals hnoBor hdrop hfreshLoan huniq hborHasLoan
  | absEndDupSharedBorrow hA hvals hloan huniq => exact .absEndDupSharedBorrow hA hvals hloan huniq
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew _ hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hnoStaticReg =>
    exact .reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hnoStaticReg
  | absClearValue hA hplain hvals huniq => exact .absClearValue hA hplain hvals huniq
  | absClearSymB hA hvals huniq => exact .absClearSymB hA hvals huniq
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq => exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum hA hw hvals hplain huniq => exact .absDeconstructSum hA hw hvals hplain huniq
  | anonValue hfreshAnon hclear _ => exact .anonValue hfreshAnon hclear
  | absPerm hA hperm huniq => exact .absPerm hA hperm huniq
  | absPermProjs hA hperm hpendNodup huniq => exact .absPermProjs hA hperm hpendNodup huniq
  | substLoan hfresh hvalid => exact .substLoan hfresh hvalid
  | botCongr hlook hupd hty huniq hnotInBor => exact .botCongr hlook hupd hty huniq hnotInBor
  | borrowCongr hv hlook hupd hty huniq hnotInBor => exact .borrowCongr hv hlook hupd hty huniq hnotInBor
  | toSymbolicWithBorrows hlook hmove hmutPlain hflat hhb hnotInBor hnotInAbs hfreshSym hfreshAbs hupd htoAbs _ hsize hty huniq hnoRefInRef hnoSymB haddr hnr hnsr hnst =>
    exact .toSymbolicWithBorrows hlook hmove hmutPlain hflat hhb hnotInBor hnotInAbs hfreshSym hfreshAbs hupd htoAbs hsize hty huniq hnoRefInRef hnoSymB haddr hnr hnsr hnst
  | substSymB hbound hfresh hvals => exact .substSymB hbound hfresh hvals
  | joinNestedMutBor hlook hbor hflat hnb hna hmp hfl hfs hupd hta _ hfo hfp hfm hnop hnom hnpm hsz hty hu hnrr hns ha hnr hmove hnsr hnst =>
    exact .joinNestedMutBor hlook hbor hflat hnb hna hmp hfl hfs hupd hta hfo hfp hfm hnop hnom hnpm hsz hty hu hnrr hns ha hnr hmove hnsr hnst
  | splitProjLoans hA huniq hprojs hsplit hnr hflat hnotValSym hne₁ hne₂ hndR hfreshGlobal =>
    exact .splitProjLoans hA huniq hprojs hsplit hnr hflat hnotValSym hne₁ hne₂ hndR hfreshGlobal
  | splitProjBorrows hA huniq hprojs hsplit hnr hflat hne₁ hne₂ hneR hlocalFresh =>
    exact .splitProjBorrows hA huniq hprojs hsplit hnr hflat hne₁ hne₂ hneR hlocalFresh
  | dropStaticMut hlook hnb hna hplain hA hst hloan hnoBor hnr hupd =>
    exact .dropStaticMut hlook hnb hna hplain hA hst hloan hnoBor hnr hupd
  | dropStaticLoanMut hA hst hvals hnoBor hfl huniq =>
    exact .dropStaticLoanMut hA hst hvals hnoBor hfl huniq
  | dropStaticShr hlook hnb hna hA hst hloan hupd =>
    exact .dropStaticShr hlook hnb hna hA hst hloan hupd
  | introEmptyAbs hfresh hstReg =>
    exact .introEmptyAbs hfresh hstReg
  | congr _ _ ih => exact ih

end LeanDev.LLBCSharp
