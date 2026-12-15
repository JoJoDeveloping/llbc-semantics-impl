import LeanDev.LLBCSharp.IrisWP.OwnState
import LeanDev.LLBCSharp.IrisWP.OwnStateProj
import LeanDev.LLBCSharp.IrisWP.PureReorgRelFacts
import LeanDev.LLBCSharp.IrisWP.ITreeSemRules
import LeanDev.LLBCSharp.IrisWP.ReorgSoundProj
import LeanDev.LLBCSharp.IrisWP.ReorgSoundExpand
import LeanDev.LLBCSharp.StateWF.SemanticsLoanShr

/-!
# Reorganization Soundness (`ReorgSound`)

Bridges `ReorgITreeM` transitions to Iris view shifts (`|={M}=>`) over `OwnStateFrame` / `OwnState`
and `ITree.Iris.wpMWithFail` rewriting on the ITree continuation, while preserving `State.WF`,
`State.UniqueLoanShr`, `State.LoanShrClean`, `StateSymWT`, and `StateNoNestedRef`.
-/

namespace LeanDev.LLBCSharp

/-- Non-nested fragment of `ReorgITreeM` (excluding `.endAbstractionNested` and `.splitPendingMutBorrow`). -/
inductive ReorgITreeM.IsNonNested {E : LeanDev.ITree.Effect} {R : Type} :
    ∀ {m : SymMode} {Ω Ω' : State} {k e : ContITree E R},
      ReorgITreeM m Ω Ω' k e → Prop where
  | endMutBorrow {m : SymMode} {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
      {k : ContITree E R}
      (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
      (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
      (hupd₂ : Ω₁.update h_loan v = some Ω')
      (hsize : v.sizeof = τ.sizeof)
      (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
      (huniq : h_loan.UniqueAbsIn Ω)
      (hty : EqUpToRegions (stateValTy Ω v) τ)
      (hnoPending : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs,
        ¬ (p.isPendingProjBorrows = Bool.true ∧ p.containsLoan ℓ = Bool.true))
      (hnonNestedSlot : h_loan.insideAbs = Bool.true → (τ.hasBorrows && τ.nestedMutShapeOk) = Bool.false)
      (hnotStatic : h_loan.insideStaticAbs Ω = Bool.false) :
      IsNonNested (.endMutBorrow (E := E) (R := R) (m := m) hloan hbor hnotInBor hnotInAbs hvalid
        hupd₁ hupd₂ hsize hplain_abs huniq hty hnoPending hnonNestedSlot hnotStatic (k := k))
  | endSharedReservedBorrow {m : SymMode} {Ω Ω' : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
      {k : ContITree E R}
      (hlook : Ω.lookup h = some v)
      (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
      (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v')) (hupd : Ω.update h (.bot v.ty) = some Ω') :
      IsNonNested (.endSharedReservedBorrow (E := E) (R := R) (m := m) hlook hv hnotInBor hnotInAbs hloan hupd (k := k))
  | endSharedLoan {m : SymMode} {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val} {k : ContITree E R}
      (hlook : Ω.lookup h = some (.loanShr ℓ v)) (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hupd : Ω.update h v = some Ω')
      (hfres_abs : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ)
      (huniq : h.UniqueAbsIn Ω)
      (hnoTopBsr : h.insideAbs = Bool.true → v.hasTopBorrowShrRes = Bool.false)
      (hnotTopStatic : h.insideStaticAbs Ω = Bool.true → h.insideSharedValue = Bool.true) :
      IsNonNested (.endSharedLoan (E := E) (R := R) (m := m) hlook hnoBor hupd hfres_abs huniq hnoTopBsr hnotTopStatic (k := k))
  | activateReserved {m : SymMode} {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_borrow : Hole}
      {ℓ : Loan} {τ τ_b : Ty} {v : Val} {k : ContITree E R}
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
      (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
      (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
      (hclear₁ : Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
      (hclear₂ : Ω₁.update h_loan v = some Ω₂) (hnoLoan : Ω₂.FreshLoan ℓ)
      (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
      (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω') (hsize : v.sizeof = τ.sizeof)
      (hty : EqUpToRegions (stateValTy Ω v) τ) :
      IsNonNested (.activateReserved (E := E) (R := R) (m := m) hloan hbor hloanNotAbs hborNotAbs
        hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty (k := k))
  | expandPair {m : SymMode} {Ω Ω' : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {k : ContITree E R}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
      (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
      (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
      (huniq : h.UniqueAbsIn Ω) :
      IsNonNested (.expandPair (E := E) (R := R) (m := m) hm hlook hfresh₀ hfresh₁ hne hupd huniq (k := k))
  | expandSymPair {m : SymMode} {Ω Ω₁ : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {k : ContITree E R}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.symB σ (.pair τ₀ τ₁)))
      (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
      (hupd : Ω.update h (.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)) = some Ω₁)
      (huniq : h.UniqueAbsIn Ω)
      (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true) :
      IsNonNested (.expandSymPair (E := E) (R := R) (m := m) hm hlook hfresh₀ hfresh₁ hne hupd huniq habsShr (k := k))
  | expandSymRefMut {m : SymMode} {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {A_owner : RegionAbs}
      {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {R_reg : List RegionVar}
      {pre suf : List AbsProj} {k : ContITree E R}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
      (hnoBor : τ₀.hasBorrows = Bool.false)
      (hfreshLoan : Ω.FreshLoan ℓ) (hfreshSym₀ : Ω.FreshSym σ₀)
      (hupd : Ω.update h (.borrowMut ℓ (.sym σ₀ τ₀)) = some Ω₁)
      (huniq : h.UniqueAbsIn Ω)
      (howner : Ω₁.findAbs? ownerId = some A_owner)
      (huniqOwner : Ω₁.UniqueAbsAt ownerId)
      (hprojs : A_owner.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf)
      (hmemReg : r ∈ R_reg)
      (hnoOther : ∀ B ∈ Ω₁.abs, ∀ p ∈ (if B.absId == ownerId then pre ++ suf else B.projs),
        ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ))
      (hnotAbs : h.insideAbs = Bool.false) :
      IsNonNested (.expandSymRefMut (E := E) (R := R) (m := m) hm hlook hnoBor hfreshLoan hfreshSym₀ hupd
        huniq howner huniqOwner hprojs hmemReg hnoOther hnotAbs (k := k))
  | expandSymRef {m : SymMode} {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {A_owner : RegionAbs}
      {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {k : ContITree E R}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
      (hflat : τ₀.flatMut = Bool.true)
      (hnoMut : τ₀.hasMutBorrowsIn τ₀.allRegions = Bool.false)
      (hfreshLoan : Ω.FreshLoan ℓ) (hfreshSym₀ : Ω.FreshSym σ₀)
      (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
      (huniq : h.UniqueAbsIn Ω)
      (howner : Ω₁.findAbs? ownerId = some A_owner)
      (huniqOwner : Ω₁.UniqueAbsAt ownerId)
      (hhasOwn : (A_owner.projs.any fun p => p.isProjLoans && (p.symId == σ) && (r ∈ p.regions)) = Bool.true)
      (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true) :
      IsNonNested (.expandSymRef (E := E) (R := R) (m := m) hm hlook hflat hnoMut hfreshLoan hfreshSym₀ hupd
        huniq howner huniqOwner hhasOwn habsShr (k := k))
  | endAbstraction {m : SymMode} {Ω Ω_mid Ω' : State} {A : RegionAbs}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      {links : List ProjReleaseLink}
      {k k_shr : ContITree E R}
      (hm : m = .llbcPlus ∨ m = .llbcSharp) (hA : Ω.findAbs? A.absId = some A)
      (hnoLoans : A.hasNoActiveLoans = Bool.true)
      (hwaits : A.waitsOn = [])
      (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn)
      (hrel : ReleaseAbsValsI (Ω.removeAbs A.absId) A.vals Ω_mid pairs shrPairs)
      (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs Ω' links)
      (hshr : BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr)
      (huniq : Ω.UniqueAbsAt A.absId)
      (hnotStatic : A.isStatic = Bool.false) :
      IsNonNested (.endAbstraction (E := E) (R := R) (m := m) hm hA hnoLoans hwaits hnoWaiter
        hrel hrelProjs hshr huniq hnotStatic)
  | seq {m : SymMode} {Ω₀ Ω₁ Ω₂ : State} {k k₁ k₂ : ContITree E R}
      {h₁ : ReorgITreeM m Ω₀ Ω₁ k₁ k₂} {h₂ : ReorgITreeM m Ω₁ Ω₂ k k₁}
      (hn₁ : IsNonNested h₁) (hn₂ : IsNonNested h₂) :
      IsNonNested (.seq h₁ h₂)
  | none {m : SymMode} {Ω : State} {k : ContITree E R} :
      IsNonNested (.none (E := E) (R := R) (m := m) (Ω := Ω) (k := k))
  | congr {m : SymMode} {Ω₀ Ω₁ : State} {k k_out k_out' : ContITree E R}
      {h : ReorgITreeM m Ω₀ Ω₁ k k_out} (hn : IsNonNested h) (heq : ∀ ρ, k_out' ρ = k_out ρ) :
      IsNonNested (.congr h heq)

end LeanDev.LLBCSharp

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: `OwnStateFrame` and Pure State Reorganization Invariants -/

/-- External symbolic-projector pin preserved across `ReorgITreeM`, `StateRelITree`, and `SymEvalStmtITree`.
    Pins `S_sym σ_ext` for `InitExtern.symProj` IDs (which occur only in `.projBorrows σ_ext`,
    never in `Ω.env`/`A.vals`, and never as `.projLoans`). -/
def ExtSymCtxPin (S_sym_ext S_sym : SymCtx) (Ω : State) : Prop :=
  ∀ σ sr, S_sym_ext σ = some sr →
    (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) ∧
    (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isProjLoans = Bool.true → p.symId ≠ σ) ∧
    ¬ Ω.containsValsSym σ ∧
    S_sym σ = some sr
/-- Whether `.sym σ τ` or `.symB σ τ` occurs anywhere inside `v`. -/
def valContainsSymWithTy : Val → SymId → Ty → Bool
  | .sym σ' τ', σ, τ => (σ' == σ) && (τ' == τ)
  | .symB σ' τ', σ, τ => (σ' == σ) && (τ' == τ)
  | .pair v₀ v₁, σ, τ => valContainsSymWithTy v₀ σ τ || valContainsSymWithTy v₁ σ τ
  | .left v _ , σ, τ | .right v _, σ, τ
  | .borrowMut _ v, σ, τ | .loanShr _ v, σ, τ => valContainsSymWithTy v σ τ
  | _, _, _ => Bool.false

/-- Whether `(σ, τ)` occurs anywhere in `Ω` (`Ω.env` or `A.vals`). -/
def stateContainsSymWithTy (Ω : State) (σ : SymId) (τ : Ty) : Prop :=
  (∃ id v, Ω id = some v ∧ valContainsSymWithTy v σ τ = Bool.true) ∨
  (∃ A ∈ Ω.abs, ∃ v ∈ A.vals, valContainsSymWithTy v σ τ = Bool.true)

/-- Symbolic environment typing invariant matching `SemWF.sym_wt`: every `.sym σ τ` occurring
    in `Ω` binds a closed well-typed `DataVal` value of type `eraseTyData τ` in `ρ`. -/
def StateSymWT {Eff : LeanDev.ITree.Effect} (Ω : State) (ρ : SemEnv Eff) : Prop :=
  ∀ σ τ, stateContainsSymWithTy Ω σ τ →
    ∃ hv, ρ.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)

/-- Allowed payload inside `.borrowMut` in region-abstraction values: plain/symbolic/ignored
    composites and `.loanShr` wrappers, forbidding `.bot`, `.loanMut`, `.borrowMut`, `.borrowShr`,
    and `.borrowRes`. -/
def absBorrowMutPayloadOK : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .sym _ _ | .ignored _ => Bool.true
  | .pair v₀ v₁ => absBorrowMutPayloadOK v₀ && absBorrowMutPayloadOK v₁
  | .left v _ | .right v _ | .loanShr _ v => absBorrowMutPayloadOK v
  | .bot _ | .symB _ _ | .loanMut _ _ | .borrowMut _ _ | .borrowShr _ _ | .borrowRes _ _ => Bool.false

/-- Every region-abstraction value in `A.vals` avoids nested loans/borrows under `borrowMut`. -/
def absValNoNestedRef : Val → Bool
  | .borrowMut _ v => absBorrowMutPayloadOK v
  | .left v _ | .right v _ | .loanShr _ v => absValNoNestedRef v
  | .pair v₀ v₁ => absValNoNestedRef v₀ && absValNoNestedRef v₁
  | .lit _ | .rawPtr _ _ _ | .sym _ _ | .symB _ _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .bot _ => Bool.true

/-- Partial well-formedness for symbolic states (including `InitSym`/`FinalSym` states with
    external borrows that have no backing loans inside `Ω`): the 8 fields of `State.WF`
    excluding `borrowShrResHasLoan` and `borrowMutHasLoan`. -/
structure PartialStateWF (Ω : State) : Prop where
  allUniqueAbs : Ω.AllUniqueAbs
  noMixedLoans : Ω.NoMixedLoans
  uniqueSym : Ω.UniqueSym
  uniqueLoanMut : Ω.UniqueLoanMut
  uniqueBorrowMut : Ω.UniqueBorrowMut
  noStackedLoanShr : Ω.NoStackedLoanShr
  envIsEnvVal : Ω.EnvIsEnvVal
  sharedLoansTyped : Ω.SharedLoansTyped

/-! ## Section 2: Pure Helper Lemmas (`valContainsSymWithTy`, `StateNoNestedRef`) -/

section PureHelpers

theorem containsSym_of_valContainsSymWithTy {v : Val} {σ : SymId} {τ : Ty}
    (h : valContainsSymWithTy v σ τ = Bool.true) : v.containsSym σ = Bool.true := by
  induction v <;> simp_all [valContainsSymWithTy, Val.containsSym]
  exact h.imp ‹_› ‹_›

theorem abs_eq_of_nodup_absId {As : List RegionAbs} (hnodup : (As.map RegionAbs.absId).Nodup)
    {A₁ A₂ : RegionAbs} (h₁ : A₁ ∈ As) (h₂ : A₂ ∈ As) (hid : A₁.absId = A₂.absId) :
    A₁ = A₂ := by
  induction As with
  | nil => cases h₁
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact False.elim (hnodup.1 ⟨A₂, h₂', hid.symm⟩)
    · exact False.elim (hnodup.1 ⟨A₁, h₁', hid⟩)
    · exact ih hnodup.2 h₁' h₂'

theorem valContainsSymWithTy_of_lookup {v u : Val} {vh : ValHole} {σ : SymId} {τ : Ty}
    (hlook : v.lookup vh = some u) (hc : valContainsSymWithTy u σ τ = Bool.true) :
    valContainsSymWithTy v σ τ = Bool.true := by
  induction v generalizing vh with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;>
        try contradiction
      · simp [valContainsSymWithTy, ih₀ hlook]
      · simp [valContainsSymWithTy, ih₁ hlook]
  | left v₀ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;>
        try contradiction
      exact ih hlook
  | right v₀ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;>
        try contradiction
      exact ih hlook
  | borrowMut _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;>
        try contradiction
      exact ih hlook
  | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;>
        try contradiction
      exact ih hlook
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hc
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

theorem stateContainsSymWithTy_of_lookup {Ω : State} {h : Hole} {u : Val} {σ : SymId} {τ : Ty}
    (hlook : Ω.lookup h = some u) (hc : valContainsSymWithTy u σ τ = Bool.true) :
    stateContainsSymWithTy Ω σ τ := by
  rw [State.lookup_eq_root_valLookup] at hlook
  cases hr : Ω.lookup (Hole.ofRoot h.root) with
  | none => rw [hr] at hlook; cases hlook
  | some v_r =>
    rw [hr, Option.bind_some] at hlook
    have hc_r := valContainsSymWithTy_of_lookup hlook hc
    cases hr_case : h.root with
    | id id =>
      have hget : Ω id = some v_r := by simpa [Hole.ofRoot, hr_case, State.lookup] using hr
      exact Or.inl ⟨id, v_r, hget, hc_r⟩
    | abs absId idx =>
      simp only [Hole.ofRoot, hr_case, State.lookup] at hr
      cases hfind : Ω.findAbs? absId with
      | none => rw [hfind] at hr; cases hr
      | some A =>
        rw [hfind] at hr
        exact Or.inr ⟨A, List.mem_of_find?_eq_some hfind, v_r, List.mem_of_getElem? hr, hc_r⟩

theorem valContainsSymWithTy_of_update {v w v' : Val} {vh : ValHole} {σ : SymId} {τ : Ty}
    (hupd : v.update vh w = some v') (hc : valContainsSymWithTy v' σ τ = Bool.true) :
    valContainsSymWithTy v σ τ = Bool.true ∨ valContainsSymWithTy w σ τ = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      · obtain ⟨v₀', hupd₀, rfl⟩ := hupd
        simp only [valContainsSymWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with hc₀ | hc₁
        · exact (ih₀ hupd₀ hc₀).imp_left Or.inl
        · exact Or.inl (Or.inr hc₁)
      · obtain ⟨v₁', hupd₁, rfl⟩ := hupd
        simp only [valContainsSymWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with hc₀ | hc₁
        · exact Or.inl (Or.inl hc₀)
        · exact (ih₁ hupd₁ hc₁).imp_left Or.inr
  | left v₀ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd; exact ih hupd₀ hc
  | right v₀ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd; exact ih hupd₀ hc
  | borrowMut _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd; exact ih hupd₀ hc
  | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd; exact ih hupd₀ hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp only at hupd <;> cases hupd

theorem stateContainsSymWithTy_of_update {Ω Ω' : State} {h : Hole} {w : Val}
    {σ : SymId} {τ : Ty} (hall : Ω.AllUniqueAbs) (hupd : Ω.update h w = some Ω')
    (hc : stateContainsSymWithTy Ω' σ τ) :
    stateContainsSymWithTy Ω σ τ ∨ valContainsSymWithTy w σ τ = Bool.true := by
  rcases State.update_eq_root_cases hupd with
    ⟨id, rfl, _, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
  · rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
    · by_cases hid : id' = id
      · subst hid; rw [State.set_self] at hg; cases hg; exact Or.inr hcu
      · rw [State.set_ne _ _ hid] at hg; exact Or.inl (Or.inl ⟨id', u', hg, hcu⟩)
    · exact Or.inl (Or.inr ⟨A', hA', u', hu', hcu⟩)
  · cases hr : h.root with
    | id id =>
      simp only [Hole.ofRoot, hr, State.lookup, State.update, Option.some.injEq] at hlook_r hrupd
      subst hrupd
      rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
      · by_cases hid : id' = id
        · subst hid; rw [State.set_self] at hg; cases hg
          exact (valContainsSymWithTy_of_update hv_upd hcu).imp_left fun h₀ =>
            Or.inl ⟨id', v_r, hlook_r, h₀⟩
        · rw [State.set_ne _ _ hid] at hg; exact Or.inl (Or.inl ⟨id', u', hg, hcu⟩)
      · exact Or.inl (Or.inr ⟨A', hA', u', hu', hcu⟩)
    | abs absId idx =>
      simp only [Hole.ofRoot, hr, State.lookup] at hlook_r
      simp only [Hole.ofRoot, hr, State.update] at hrupd
      cases hfind : Ω.findAbs? absId with
      | none => rw [hfind] at hlook_r; cases hlook_r
      | some A =>
        rw [hfind] at hlook_r hrupd
        by_cases hlt : idx < A.vals.length
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd; subst hrupd
          rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
          · exact Or.inl (Or.inl ⟨id', u', hg, hcu⟩)
          · simp only [State.updateAbsVals, List.mem_map] at hA'
            obtain ⟨B, hB, rfl⟩ := hA'
            by_cases hBeq : B.absId == absId
            · have hAeq : B = A := abs_eq_of_nodup_absId hall hB (List.mem_of_find?_eq_some hfind)
                ((eq_of_beq hBeq).trans
                  (eq_of_beq (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hfind)).symm)
              subst hAeq
              simp only [hBeq, ↓reduceIte] at hu'
              rcases List.mem_or_eq_of_mem_set hu' with hu_old | rfl
              · exact Or.inl (Or.inr ⟨B, hB, u', hu_old, hcu⟩)
              · exact (valContainsSymWithTy_of_update hv_upd hcu).imp_left fun h₀ =>
                  Or.inr ⟨B, hB, v_r, List.mem_of_getElem? hlook_r, h₀⟩
            · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hu'
              exact Or.inl (Or.inr ⟨B, hB, u', hu', hcu⟩)
        · simp [hlt] at hrupd

theorem absBorrowMutPayloadOK_of_isPlainVal {v : Val}
    (hp : v.isPlainVal = Bool.true) :
    absBorrowMutPayloadOK v = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    simp [absBorrowMutPayloadOK, ih₀ hp.1, ih₁ hp.2]
  | left v₀ _ ih | right v₀ _ ih => exact ih hp
  | bot _ | symB _ _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

theorem absValNoNestedRef_of_absBorrowMutPayloadOK {v : Val}
    (hv : absBorrowMutPayloadOK v = Bool.true) :
    absValNoNestedRef v = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | ignored _ => rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [absBorrowMutPayloadOK, Bool.and_eq_true] at hv
    simp [absValNoNestedRef, ih₀ hv.1, ih₁ hv.2]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih hv
  | bot _ | symB _ _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [absBorrowMutPayloadOK] at hv

theorem absValNoNestedRef_of_isPlainVal {v : Val}
    (hp : v.isPlainVal = Bool.true) :
    absValNoNestedRef v = Bool.true :=
  absValNoNestedRef_of_absBorrowMutPayloadOK (absBorrowMutPayloadOK_of_isPlainVal hp)

theorem absBorrowMutPayloadOK_of_lookup {v u : Val} {vh : ValHole}
    (hv : absBorrowMutPayloadOK v = Bool.true) (hlook : v.lookup vh = some u) :
    absBorrowMutPayloadOK u = Bool.true := by
  induction v generalizing vh with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hv
    · rw [Val.lookup_prepend] at hlook
      simp only [absBorrowMutPayloadOK, Bool.and_eq_true] at hv
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;> try contradiction
      · exact ih₀ hv.1 hlook
      · exact ih₁ hv.2 hlook
  | left v₀ _ ih | right v₀ _ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hv
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;> try contradiction
      exact ih hv hlook
  | lit _ | rawPtr _ _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hv
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | bot _ | symB _ _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [absBorrowMutPayloadOK] at hv

theorem absBorrowMutPayloadOK_of_update {v w v' : Val} {vh : ValHole}
    (hv : absBorrowMutPayloadOK v = Bool.true) (hw : absBorrowMutPayloadOK w = Bool.true)
    (hupd : v.update vh w = some v') :
    absBorrowMutPayloadOK v' = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw
    · rw [Val.update_prepend] at hupd
      simp only [absBorrowMutPayloadOK, Bool.and_eq_true] at hv
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      · obtain ⟨v₀', hupd₀, rfl⟩ := hupd; simp [absBorrowMutPayloadOK, ih₀ hv.1 hupd₀, hv.2]
      · obtain ⟨v₁', hupd₁, rfl⟩ := hupd; simp [absBorrowMutPayloadOK, hv.1, ih₁ hv.2 hupd₁]
  | left v₀ _ ih | right v₀ _ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd; simpa [absBorrowMutPayloadOK] using ih hv hupd₀
  | lit _ | rawPtr _ _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp only at hupd <;> cases hupd
  | bot _ | symB _ _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [absBorrowMutPayloadOK] at hv

theorem absValNoNestedRef_of_lookup {v u : Val} {vh : ValHole}
    (hv : absValNoNestedRef v = Bool.true) (hlook : v.lookup vh = some u) :
    absValNoNestedRef u = Bool.true := by
  induction v generalizing vh with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hv
    · rw [Val.lookup_prepend] at hlook
      simp only [absValNoNestedRef, Bool.and_eq_true] at hv
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;> try contradiction
      · exact ih₀ hv.1 hlook
      · exact ih₁ hv.2 hlook
  | left v₀ _ ih | right v₀ _ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hv
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;> try contradiction
      exact ih hv hlook
  | borrowMut _ v₀ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hv
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;> try contradiction
      exact absValNoNestedRef_of_absBorrowMutPayloadOK
        (absBorrowMutPayloadOK_of_lookup (by simpa [absValNoNestedRef] using hv) hlook)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hv
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

theorem absValNoNestedRef_of_update {v w v' : Val} {vh : ValHole}
    (hv : absValNoNestedRef v = Bool.true) (hw : absValNoNestedRef w = Bool.true)
    (hw_bor : ∀ u, v.lookup vh = some u → absBorrowMutPayloadOK u = Bool.true →
      absBorrowMutPayloadOK w = Bool.true)
    (hupd : v.update vh w = some v') :
    absValNoNestedRef v' = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw
    · rw [Val.update_prepend] at hupd
      simp only [absValNoNestedRef, Bool.and_eq_true] at hv
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      · obtain ⟨v₀', hupd₀, rfl⟩ := hupd
        have hb₀ : ∀ u, v₀.lookup vh' = some u → absBorrowMutPayloadOK u = Bool.true →
            absBorrowMutPayloadOK w = Bool.true := fun u hl =>
          hw_bor u (by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl)
        simp [absValNoNestedRef, ih₀ hv.1 hb₀ hupd₀, hv.2]
      · obtain ⟨v₁', hupd₁, rfl⟩ := hupd
        have hb₁ : ∀ u, v₁.lookup vh' = some u → absBorrowMutPayloadOK u = Bool.true →
            absBorrowMutPayloadOK w = Bool.true := fun u hl =>
          hw_bor u (by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl)
        simp [absValNoNestedRef, hv.1, ih₁ hv.2 hb₁ hupd₁]
  | left v₀ _ ih | right v₀ _ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      have hb₀ : ∀ u, v₀.lookup vh' = some u → absBorrowMutPayloadOK u = Bool.true →
          absBorrowMutPayloadOK w = Bool.true := fun u hl =>
        hw_bor u (by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl)
      simpa [absValNoNestedRef] using ih hv hb₀ hupd₀
  | borrowMut _ v₀ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      dsimp only [absValNoNestedRef] at hv ⊢
      have hlu_ex : ∃ u, v₀.lookup vh' = some u := by
        clear hw_bor
        induction vh' generalizing v₀ v₀' with
        | here => exact ⟨v₀, rfl⟩
        | step vh'' δ'' _ =>
          rcases hlk : v₀.lookup vh'' with _ | w₀
          · exfalso; cases δ'' <;> simp [Val.update, hlk] at hupd₀
          · cases δ'' <;> simp only [Val.update, hlk] at hupd₀ <;>
              cases w₀ <;> simp only at hupd₀ <;> try contradiction
            all_goals simp [Val.lookup, hlk]
      obtain ⟨u, hu⟩ := hlu_ex
      have hw_ok : absBorrowMutPayloadOK w = Bool.true :=
        hw_bor u (by rw [Val.lookup_prepend]; simpa [Val.lookup] using hu)
          (absBorrowMutPayloadOK_of_lookup hv hu)
      exact absBorrowMutPayloadOK_of_update hv hw_ok hupd₀
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp only at hupd <;> cases hupd

theorem insideAbs_true_of_root_abs {h : Hole} {a : AbsId} {idx : Nat}
    (hr : h.root = .abs a idx) : h.insideAbs = Bool.true := by
  induction h with
  | id _ => cases hr
  | abs _ _ => rfl
  | step _ _ ih => exact ih hr

theorem insideAbs_false_of_root_id {h : Hole} {id : Ident}
    (hr : h.root = .id id) : h.insideAbs = Bool.false := by
  induction h with
  | id _ => rfl
  | abs _ _ => cases hr
  | step _ _ ih => exact ih hr

end PureHelpers

/-! ## Section 3: Hole ↔ Data Evaluation & LLBC Ghost-State Helpers -/

section HoleAndLLBCHelpers

theorem evalHolePrevData?_eq_dataValLookup? {ρ : DataEnv} {h : Hole} {id : Ident} {hv_root : DataVal}
    (hr : h.root = .id id) (hρ : ρ.lookup? (identKey id) = some hv_root) :
    evalHolePrevData? ρ h = dataValLookup? hv_root (holeToValHole h) := by
  induction h with
  | id x =>
    simp only [Hole.root, HoleRoot.id.injEq] at hr; subst hr
    simpa [evalHolePrevData?, holeToValHole, dataValLookup?] using hρ
  | abs _ _ => cases hr
  | step h δ ih =>
    have ih' := ih hr
    cases δ <;> simp only [evalHolePrevData?, holeToValHole, dataValLookup?, ih'] <;>
      cases hlk : dataValLookup? hv_root (holeToValHole h) with
      | none => rfl
      | some w =>
        cases w <;> rfl

theorem holeUpdateData?_eq_dataValUpdate? {ρ : DataEnv} {h : Hole} {id : Ident}
    {hv_root hu rhs hv' : DataVal}
    (hr : h.root = .id id) (hρ : ρ.lookup? (identKey id) = some hv_root)
    (hlook : dataValLookup? hv_root (holeToValHole h) = some hu)
    (hupd : dataValUpdate? hv_root (holeToValHole h) rhs = some hv') :
    holeUpdateData? ρ h rhs = some (id, hv') := by
  induction h generalizing rhs hv' hu with
  | id x =>
    simp only [Hole.root, HoleRoot.id.injEq] at hr; subst hr
    simp only [holeToValHole, dataValUpdate?, Option.some.injEq] at hupd; subst hupd
    rfl
  | abs _ _ => cases hr
  | step h δ ih =>
    have hprev : evalHolePrevData? ρ h = dataValLookup? hv_root (holeToValHole h) :=
      evalHolePrevData?_eq_dataValLookup? hr hρ
    cases δ with
    | borrowMut | loanShr => exact ih hr hlook hupd
    | fst =>
      dsimp only [holeToValHole, dataValLookup?] at hlook
      dsimp only [holeToValHole, dataValUpdate?] at hupd
      cases hlk : dataValLookup? hv_root (holeToValHole h) with
      | none => rw [hlk] at hlook; cases hlook
      | some w =>
        rw [hlk] at hlook hupd
        cases w with
        | pair p₀ p₁ =>
          dsimp only [holeUpdateData?]; rw [hprev, hlk]
          exact ih hr hlk hupd
        | lit _ | rawPtr _ _ | cellId _ | adt _ _ | inl _ | inr _ => cases hlook
    | snd =>
      dsimp only [holeToValHole, dataValLookup?] at hlook
      dsimp only [holeToValHole, dataValUpdate?] at hupd
      cases hlk : dataValLookup? hv_root (holeToValHole h) with
      | none => rw [hlk] at hlook; cases hlook
      | some w =>
        rw [hlk] at hlook hupd
        cases w with
        | pair p₀ p₁ =>
          dsimp only [holeUpdateData?]; rw [hprev, hlk]
          exact ih hr hlk hupd
        | lit _ | rawPtr _ _ | cellId _ | adt _ _ | inl _ | inr _ => cases hlook
    | left =>
      dsimp only [holeToValHole, dataValLookup?] at hlook
      dsimp only [holeToValHole, dataValUpdate?] at hupd
      cases hlk : dataValLookup? hv_root (holeToValHole h) with
      | none => rw [hlk] at hlook; cases hlook
      | some w =>
        rw [hlk] at hlook hupd
        cases w with
        | inl a => exact ih hr hlk hupd
        | lit _ | rawPtr _ _ | cellId _ | adt _ _ | pair _ _ | inr _ => cases hlook
    | right =>
      dsimp only [holeToValHole, dataValLookup?] at hlook
      dsimp only [holeToValHole, dataValUpdate?] at hupd
      cases hlk : dataValLookup? hv_root (holeToValHole h) with
      | none => rw [hlk] at hlook; cases hlook
      | some w =>
        rw [hlk] at hlook hupd
        cases w with
        | inr b => exact ih hr hlk hupd
        | lit _ | rawPtr _ _ | cellId _ | adt _ _ | pair _ _ | inl _ => cases hlook

theorem holeToITreeState_ne_none_borrowMut {E : LeanDev.ITree.Effect} {Ω : State} {h : Hole}
    {ℓ : Loan} {v : Val} (hna : h.insideAbs = Bool.false) (hbor : Ω.lookup h = some (.borrowMut ℓ v)) :
    ∃ f_v, holeToITreeState (E := E) Ω h = some f_v := by
  have ⟨ef, hef⟩ := evalHoleITree_ne_none (E := E) hna
  dsimp only [holeToITreeState]
  rw [hbor]; dsimp only [Option.map_some, Val.stripLoans]
  cases v with
  | sym σ _ => exact ⟨_, rfl⟩
  | symB σ _ => exact ⟨_, rfl⟩
  | _ => exact ⟨ef, hef⟩

end HoleAndLLBCHelpers

/-! ## Section 4: Pure `ReorgWF` Preservation Across Reorganization Constructors -/

section ReorgWFPreservation

private theorem PartialStateWF.eqUpToRegions_of_loanShr_borrowShrRes
    {Ω : State} (hΩ : PartialStateWF Ω) {h₁ h₂ : Hole} {ℓ : Loan} {v : Val} {τ_b : Ty}
    (hlook₁ : Ω.lookup h₁ = some (.loanShr ℓ v))
    (hlook₂ : Ω.lookup h₂ = some (.borrowShr ℓ τ_b) ∨ Ω.lookup h₂ = some (.borrowRes ℓ τ_b)) :
    EqUpToRegions v.ty τ_b := by
  obtain ⟨τ_ref, hz_l, hz_b⟩ := hΩ.sharedLoansTyped ℓ
  exact (eqUpToRegions_of_isZeroOf_badLoanShrTy hz_l
      (hΩ.allUniqueAbs.uniqueAbsIn h₁) hlook₁).trans
    (eqUpToRegions_of_isZeroOf_badBorrowShrResTy hz_b
      (hΩ.allUniqueAbs.uniqueAbsIn h₂) hlook₂).symm

private theorem PartialStateWF.preserves_endSharedReservedBorrow
    {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hΩ : PartialStateWF Ω) (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h (.bot v.ty) = some Ω') : PartialStateWF Ω' := by
  have h_all : Ω'.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hΩ.allUniqueAbs
  have huniq : h.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  have h_noMixed : Ω'.NoMixedLoans := fun ℓ' hshr => by
    rw [State.containsLoanShr_iff_anyValTree] at hshr
    rcases State.AnyValTree.of_update hupd hshr with hshr_Ω | hshr_bot
    · obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' ((State.containsLoanShr_iff_anyValTree _ _).mpr hshr_Ω)
      refine ⟨fun hlm' => ?_, fun hbm' => ?_⟩
      · rw [State.containsLoanMut_iff_anyValTree] at hlm'
        rcases State.AnyValTree.of_update hupd hlm' with h₀ | hbot
        · exact hlm ((State.containsLoanMut_iff_anyValTree _ _).mpr h₀)
        · simp [Val.treeSum, fLoanMut] at hbot
      · rw [State.containsBorrowMut_iff_anyValTree] at hbm'
        rcases State.AnyValTree.of_update hupd hbm' with h₀ | hbot
        · exact hbm ((State.containsBorrowMut_iff_anyValTree _ _).mpr h₀)
        · simp [Val.treeSum, fBorMut] at hbot
    · simp [Val.treeSum, fLoanShr] at hshr_bot
  exact ⟨h_all, h_noMixed,
    fun σ => (atMostOneSym_iff).mpr (((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_update_le
      (valStepAdditive_countSym σ) hlook hupd huniq (by simp [Val.countSym])),
    fun ℓ' => (atMostOneLoanMut_iff).mpr (((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_update_le
      (valStepAdditive_countLoanMut ℓ') hlook hupd huniq (by simp [Val.countLoanMut])),
    fun ℓ' => (atMostOneBorrowMut_iff).mpr (((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_update_le
      (valStepAdditive_countBorrowMut ℓ') hlook hupd huniq (by simp [Val.countBorrowMut])),
    hΩ.noStackedLoanShr.of_update hupd rfl (Or.inl rfl),
    hΩ.envIsEnvVal.of_update hupd (fun _ => by rcases hv with ⟨_, rfl | rfl⟩ <;> rfl),
    fun ℓ' => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
      ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inr (.refl _)) (Nat.zero_le _),
        hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook hupd huniq (Nat.zero_le _)⟩⟩

private theorem PartialStateWF.preserves_endSharedLoan
    {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hΩ : PartialStateWF Ω) (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hupd : Ω.update h v = some Ω') (huniq : h.UniqueAbsIn Ω) : PartialStateWF Ω' := by
  have h_all : Ω'.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hΩ.allUniqueAbs
  have h_noMixed : Ω'.NoMixedLoans := fun ℓ' hshr => by
    have hshr_Ω : Ω.containsLoanShr ℓ' := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases State.AnyValTree.of_update hupd hshr with h₀ | _
      · exact h₀
      · exact State.AnyValTree.of_lookup hlook (by have := Val.treeSum_loanShr_ge (fLoanShr ℓ') ℓ v; omega)
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
    refine ⟨fun hlm' => hlm ?_, fun hbm' => hbm ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at hlm' ⊢
      rcases State.AnyValTree.of_update hupd hlm' with h₀ | _
      · exact h₀
      · exact State.AnyValTree.of_lookup hlook (by have := Val.treeSum_loanShr_ge (fLoanMut ℓ') ℓ v; omega)
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
      rcases State.AnyValTree.of_update hupd hbm' with h₀ | _
      · exact h₀
      · exact State.AnyValTree.of_lookup hlook (by have := Val.treeSum_loanShr_ge (fBorMut ℓ') ℓ v; omega)
  have hl_ns := hΩ.noStackedLoanShr.of_lookup hlook
  simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hl_ns
  exact ⟨h_all, h_noMixed,
    fun σ => (atMostOneSym_iff).mpr (((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_update_le
      (valStepAdditive_countSym σ) hlook hupd huniq (by simp [Val.countSym])),
    fun ℓ' => (atMostOneLoanMut_iff).mpr (((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_update_le
      (valStepAdditive_countLoanMut ℓ') hlook hupd huniq (by simp [Val.countLoanMut])),
    fun ℓ' => (atMostOneBorrowMut_iff).mpr (((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_update_le
      (valStepAdditive_countBorrowMut ℓ') hlook hupd huniq (by simp [Val.countBorrowMut])),
    hΩ.noStackedLoanShr.of_update hupd hl_ns.2 (Or.inr (hΩ.noStackedLoanShr.ne_step_loanShr_of_lookup_loanShr hlook)),
    hΩ.envIsEnvVal.of_update hupd (fun hna => by simpa [Val.isEnvVal] using hΩ.envIsEnvVal.of_lookup hlook hna),
    fun ℓ' => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
      ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inr (.refl _)) (by simp only [Val.badLoanShrTy]; omega),
        hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook hupd huniq (Nat.le_refl _)⟩⟩

private theorem PartialStateWF.preserves_expandPair
    {Ω Ω' : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hΩ : PartialStateWF Ω) (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω) : PartialStateWF Ω' := by
  have h_all : Ω'.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hΩ.allUniqueAbs
  have h_noMixed : Ω'.NoMixedLoans := fun ℓ' hshr => by
    have hshr_Ω : Ω.containsLoanShr ℓ' := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases State.AnyValTree.of_update hupd hshr with h₀ | hpos
      · exact h₀
      · simp [Val.treeSum, fLoanShr] at hpos
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
    refine ⟨fun hlm' => hlm ?_, fun hbm' => hbm ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at hlm' ⊢
      rcases State.AnyValTree.of_update hupd hlm' with h₀ | hpos
      · exact h₀
      · simp [Val.treeSum, fLoanMut] at hpos
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
      rcases State.AnyValTree.of_update hupd hbm' with h₀ | hpos
      · exact h₀
      · simp [Val.treeSum, fBorMut] at hpos
  have h_sym : Ω'.UniqueSym := fun σ' => by
    rw [atMostOneSym_iff]; have hadd := valStepAdditive_countSym σ'
    by_cases h0 : σ' = σ₀
    · exact AtMostOneOf.of_zero_update hadd (h0 ▸ isZeroOf_countSym_of_freshSym hfresh₀) hlook hupd huniq
        (by simp [Val.countSym, h0, beq_false_of_ne hne])
    · by_cases h1 : σ' = σ₁
      · exact AtMostOneOf.of_zero_update hadd (h1 ▸ isZeroOf_countSym_of_freshSym hfresh₁) hlook hupd huniq
          (by simp [Val.countSym, h1, beq_false_of_ne (Ne.symm hne)])
      · exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ')).of_update_le hadd hlook hupd huniq
          (by simp [Val.countSym, beq_false_of_ne h0, beq_false_of_ne h1])
  exact ⟨h_all, h_noMixed, h_sym,
    fun ℓ' => (atMostOneLoanMut_iff).mpr (((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_update_le
      (valStepAdditive_countLoanMut ℓ') hlook hupd huniq (by simp [Val.countLoanMut])),
    fun ℓ' => (atMostOneBorrowMut_iff).mpr (((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_update_le
      (valStepAdditive_countBorrowMut ℓ') hlook hupd huniq (by simp [Val.countBorrowMut])),
    hΩ.noStackedLoanShr.of_update hupd rfl (Or.inl rfl),
    hΩ.envIsEnvVal.of_update hupd (fun _ => rfl),
    fun ℓ' => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
      ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inr (.refl _)) (Nat.zero_le 0),
        hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook hupd huniq (Nat.le_refl 0)⟩⟩

private theorem PartialStateWF.preserves_endMutBorrow
    {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hΩ : PartialStateWF Ω) (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInAbs : h_borrow.insideAbs = Bool.false) (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁) (hupd₂ : Ω₁.update h_loan v = some Ω')
    (huniq : h_loan.UniqueAbsIn Ω) (hty : EqUpToRegions (stateValTy Ω v) τ) : PartialStateWF Ω' := by
  have h_all : Ω'.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₂, State.abs_map_absId_update hupd₁]; exact hΩ.allUniqueAbs
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
      · have hln := hloan; rw [State.lookup_append hbor, Val.lookup_prepend] at hln
        cases δ <;> try simp [Val.lookup] at hln
        have := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hln); simp [Val.canEndMutBor] at this
    · exact hd
  have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ) := by rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
  have huniq₁ : h_loan.UniqueAbsIn Ω₁ := huniq.of_update hupd₁
  have huniq_b : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  have h_noMixed : Ω'.NoMixedLoans := fun ℓ' hshr => by
    rw [State.containsLoanShr_iff_anyValTree] at hshr
    rcases State.AnyValTree.of_update hupd₂ hshr with h1 | hv
    · rcases State.AnyValTree.of_update hupd₁ h1 with h0 | hb
      · obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' ((State.containsLoanShr_iff_anyValTree _ _).mpr h0)
        refine ⟨fun hlm' => ?_, fun hbm' => ?_⟩
        · rw [State.containsLoanMut_iff_anyValTree] at hlm'
          rcases State.AnyValTree.of_update hupd₂ hlm' with h1' | hv'
          · rcases State.AnyValTree.of_update hupd₁ h1' with h0' | hb'
            · exact hlm ((State.containsLoanMut_iff_anyValTree _ _).mpr h0')
            · simp [Val.treeSum, fLoanMut] at hb'
          · rw [Val.treeSum_fLoanMut_of_canEndMutBor hvalid] at hv'; omega
        · rw [State.containsBorrowMut_iff_anyValTree] at hbm'
          rcases State.AnyValTree.of_update hupd₂ hbm' with h1' | hv'
          · rcases State.AnyValTree.of_update hupd₁ h1' with h0' | hb'
            · exact hbm ((State.containsBorrowMut_iff_anyValTree _ _).mpr h0')
            · simp [Val.treeSum, fBorMut] at hb'
          · apply hbm; rw [State.containsBorrowMut_iff_anyValTree]
            exact State.AnyValTree.of_lookup hbor (by have := Val.treeSum_fBorMut_borrowMut ℓ v ℓ'; omega)
      · simp [Val.treeSum, fLoanShr] at hb
    · rw [Val.treeSum_fLoanShr_of_canEndMutBor hvalid] at hv; omega
  have h_lm : Ω'.UniqueLoanMut := fun ℓ' => by
    rw [atMostOneLoanMut_iff]; have hamo := (atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')
    have hadd := valStepAdditive_countLoanMut ℓ'
    by_cases hEq : ℓ' = ℓ
    · subst hEq; have hvz := Val.countLoanMut_of_canEndMutBor hvalid ℓ'
      exact (hamo.of_update_le hadd hbor hupd₁ huniq_b (by simp [Val.countLoanMut, hvz])).of_update_le
        hadd hlook₁ hupd₂ huniq₁ (by simp [Val.countLoanMut, hvz])
    · exact AtMostOneOf.of_relocate_seq hadd hamo hbor hlook₁ hupd₁ hupd₂ huniq_b huniq₁
        (hadd.bot_zero _) (by simp [Val.countLoanMut, beq_false_of_ne hEq]) (by simp [Val.countLoanMut])
  obtain ⟨hv_out, hv_ns⟩ := Val.noStackedLoanShr_of_treeSum_fLoanShr_zero (Val.treeSum_fLoanShr_of_canEndMutBor hvalid)
  have h_slt : Ω'.SharedLoansTyped := fun ℓ' => by
    obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
    have hvl : v.badLoanShrTy ℓ' τ_ref = 0 := Classical.byContradiction fun _ =>
      not_isZeroOf_badLoanShrTy_of_lookup_pos hbor huniq_b (by simp [Val.badLoanShrTy]; omega) hzl
    have hvb : v.badBorrowShrResTy ℓ' τ_ref = 0 := Classical.byContradiction fun _ =>
      IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hbor huniq_b
        (by simp [Val.badBorrowShrResTy]; omega) hzb
    have hzl₁ := isZeroOf_badLoanShrTy_of_update_le hzl hbor hupd₁ huniq_b (Or.inr (.refl _)) (Nat.zero_le _)
    have hzb₁ := hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hbor hupd₁ huniq_b (Nat.zero_le _)
    exact ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl₁ hlook₁ hupd₂ huniq₁
        (Or.inr (eqUpToRegions_stateValTy_iff.mp hty).symm) (by rw [hvl]; exact Nat.le_refl 0),
      hzb₁.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook₁ hupd₂ huniq₁
        (by rw [hvb]; exact Nat.le_refl 0)⟩
  exact ⟨h_all, h_noMixed,
    fun σ => (atMostOneSym_iff).mpr (AtMostOneOf.of_relocate_seq (valStepAdditive_countSym σ)
      ((atMostOneSym_iff).mp (hΩ.uniqueSym σ)) hbor hlook₁ hupd₁ hupd₂ huniq_b huniq₁
      ((valStepAdditive_countSym σ).bot_zero _) rfl (by simp [Val.countSym])),
    h_lm,
    fun ℓ' => (atMostOneBorrowMut_iff).mpr (AtMostOneOf.of_relocate_seq (valStepAdditive_countBorrowMut ℓ')
      ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')) hbor hlook₁ hupd₁ hupd₂ huniq_b huniq₁
      ((valStepAdditive_countBorrowMut ℓ').bot_zero _) rfl (by simp only [Val.countBorrowMut]; split <;> omega)),
    (hΩ.noStackedLoanShr.of_update hupd₁ rfl (Or.inl rfl)).of_update hupd₂ hv_ns (Or.inl hv_out),
    (hΩ.envIsEnvVal.of_update hupd₁ (fun _ => rfl)).of_update hupd₂ (fun _ => Val.isEnvVal_of_canEndMutBor hvalid),
    h_slt⟩

private theorem PartialStateWF.preserves_activateReserved
    {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hΩ : PartialStateWF Ω) (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
    (hclear₂ : Ω₁.update h_loan v = some Ω₂) (hnoLoan : Ω₂.FreshLoan ℓ)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω') : PartialStateWF Ω' := by
  have h_all : Ω'.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₂, State.abs_map_absId_update hupd₁]; exact hΩ.allUniqueAbs
  have hdisj : h_borrow.Disjoint h_loan := by
    rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hloan with ⟨vh, rfl⟩ | hd
    · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hbor; rw [hbor] at hloan; cases hloan
      · have hbr := hbor; rw [State.lookup_append hloan, Val.lookup_prepend] at hbr
        cases δ <;> try simp [Val.lookup] at hbr
        have := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hbr); simp [Val.canEndMutBor] at this
    · exact hd
  obtain ⟨Ω_mid', hupd_loan, _⟩ := State.update_lookup_self hloan (.loanMut ℓ τ)
  obtain ⟨Ω_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd₁ hupd_loan
  rw [hupd₂] at hc₁; injection hc₁ with hEq; subst hEq
  have hlook_bor_mid' : Ω_mid'.lookup h_borrow = some (.borrowRes ℓ τ_b) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd_loan, hbor]
  have huniq_loan : h_loan.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs
  have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs
  have huniq_bor_mid' : h_borrow.UniqueAbsIn Ω_mid' := Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs
  obtain ⟨Ω_mid, hm₁, hm₂⟩ := State.update_comm_of_disjoint hdisj.symm hclear₂ ((State.update_idem hclear₁ _).trans hupd₁)
  have hm_end : Ω_mid.update h_loan (.loanMut ℓ τ) = some Ω' := (State.update_idem hm₂ _).trans hupd₂
  have hlook_2_bor : Ω₂.lookup h_borrow = some (.bot (.refMut 0 τ_b)) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hclear₂]; exact State.lookup_of_update hclear₁
  have hlook_mid_loan : Ω_mid.lookup h_loan = some v := by
    rw [State.lookup_of_update_disjoint hdisj hm₁]; exact State.lookup_of_update hclear₂
  have huniq_bor_2 : h_borrow.UniqueAbsIn Ω₂ := Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs
  have huniq_loan_mid : h_loan.UniqueAbsIn Ω_mid := Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs
  have h_noMixed : Ω'.NoMixedLoans := fun ℓ' hshr => by
    by_cases hEq : ℓ' = ℓ
    · subst hEq; exfalso; rw [State.containsLoanShr_iff_anyValTree] at hshr
      rcases State.AnyValTree.of_update hm_end hshr with hmid | hmut
      · rcases State.AnyValTree.of_update hm₁ hmid with h₂ | hbt
        · exact State.not_containsLoanShr_of_freshLoan hnoLoan ((State.containsLoanShr_iff_anyValTree _ _).mpr h₂)
        · simp only [Val.treeSum, fLoanShr, Nat.zero_add] at hbt
          rw [Val.treeSum_fLoanShr_of_canEndMutBor hvalid] at hbt; omega
      · simp [Val.treeSum, fLoanShr] at hmut
    · have hshr_Ω : Ω.containsLoanShr ℓ' := by
        rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
        rcases State.AnyValTree.of_update hupd₂ hshr with h₃ | hmut
        · rcases State.AnyValTree.of_update hupd₁ h₃ with h₀ | hbt
          · exact h₀
          · simp only [Val.treeSum, fLoanShr, Nat.zero_add] at hbt
            rw [Val.treeSum_fLoanShr_of_canEndMutBor hvalid] at hbt; omega
        · simp [Val.treeSum, fLoanShr] at hmut
      obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
      refine ⟨fun hlm' => hlm ?_, fun hbm' => hbm ?_⟩
      · rw [State.containsLoanMut_iff_anyValTree] at hlm' ⊢
        rcases State.AnyValTree.of_update hupd₂ hlm' with h₃ | hmut
        · rcases State.AnyValTree.of_update hupd₁ h₃ with h₀ | hbt
          · exact h₀
          · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hbt
            rw [Val.treeSum_fLoanMut_of_canEndMutBor hvalid] at hbt; omega
        · simp only [Val.treeSum, fLoanMut] at hmut; rw [beq_false_of_ne hEq] at hmut; simp at hmut
      · rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
        rcases State.AnyValTree.of_update hupd₂ hbm' with h₃ | hmut
        · rcases State.AnyValTree.of_update hupd₁ h₃ with h₀ | hbt
          · exact h₀
          · exact State.AnyValTree.of_lookup hloan (by
              simp only [Val.treeSum, fBorMut] at hbt ⊢
              rw [beq_false_of_ne hEq] at hbt; simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at hbt
              have := Val.treeSum_loanShr_ge (fBorMut ℓ') ℓ v; omega)
        · simp [Val.treeSum, fBorMut] at hmut
  have h_lm : Ω'.UniqueLoanMut := fun ℓ' => by
    rw [atMostOneLoanMut_iff]; have hadd := valStepAdditive_countLoanMut ℓ'
    by_cases hEq : ℓ' = ℓ
    · subst hEq
      exact AtMostOneOf.of_zero_update hadd
        ((isZeroOf_countLoanMut_of_freshLoan hnoLoan).of_update_zero hadd hlook_2_bor hm₁ huniq_bor_2
          (by simp [Val.countLoanMut, Val.countLoanMut_of_canEndMutBor hvalid ℓ']))
        hlook_mid_loan hm_end huniq_loan_mid (by simp [Val.countLoanMut])
    · exact AtMostOneOf.of_relocate_seq hadd ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ'))
        hloan hlook_bor_mid' hupd_loan hc₂ huniq_loan huniq_bor_mid'
        (by simp [Val.countLoanMut, beq_false_of_ne hEq]) rfl (by simp [Val.countLoanMut])
  have h_bm : Ω'.UniqueBorrowMut := fun ℓ' => by
    rw [atMostOneBorrowMut_iff]; have hadd := valStepAdditive_countBorrowMut ℓ'
    by_cases hEq : ℓ' = ℓ
    · subst hEq; have hv_no := State.FreshLoan.containsLoan_false_of_lookup hnoLoan (State.lookup_of_update hclear₂)
      have hv_bm : v.countBorrowMut ℓ' = 0 := by
        cases hc : v.countBorrowMut ℓ' with
        | zero => rfl
        | succ _ =>
          have := Val.containsLoan_of_containsBorrowMut (Val.containsBorrowMut_iff_countBorrowMut_pos.mpr (by rw [hc]; omega))
          rw [hv_no] at this; cases this
      exact (AtMostOneOf.of_zero_update hadd (isZeroOf_countBorrowMut_of_freshLoan hnoLoan) hlook_2_bor hm₁ huniq_bor_2
        (by simp [Val.countBorrowMut, hv_bm])).of_update_le hadd hlook_mid_loan hm_end huniq_loan_mid (by simp [Val.countBorrowMut])
    · exact AtMostOneOf.of_relocate_seq hadd ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ'))
        hloan hlook_bor_mid' hupd_loan hc₂ huniq_loan huniq_bor_mid' rfl rfl (by simp [Val.countBorrowMut, beq_false_of_ne hEq])
  have hl_ns := hΩ.noStackedLoanShr.of_lookup hloan; simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hl_ns
  have hty_b := hΩ.eqUpToRegions_of_loanShr_borrowShrRes hloan (Or.inr hbor)
  exact ⟨h_all, h_noMixed,
    fun σ => (atMostOneSym_iff).mpr (AtMostOneOf.of_relocate_seq (valStepAdditive_countSym σ)
      ((atMostOneSym_iff).mp (hΩ.uniqueSym σ)) hloan hlook_bor_mid' hupd_loan hc₂ huniq_loan huniq_bor_mid'
      rfl rfl (by simp [Val.countSym])),
    h_lm, h_bm,
    (hΩ.noStackedLoanShr.of_update hupd_loan rfl (Or.inl rfl)).of_update hc₂ hl_ns.2 (Or.inl rfl),
    (hΩ.envIsEnvVal.of_update hupd_loan (fun _ => rfl)).of_update hc₂
      (fun _ => by simpa [Val.isEnvVal] using Val.isEnvVal_of_canEndMutBor hvalid),
    fun ℓ' => by
      obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
      have hvl : v.badLoanShrTy ℓ' τ_ref = 0 := Classical.byContradiction fun _ =>
        not_isZeroOf_badLoanShrTy_of_lookup_pos hloan huniq_loan (by simp [Val.badLoanShrTy]; omega) hzl
      have hvb : v.badBorrowShrResTy ℓ' τ_ref = 0 := Classical.byContradiction fun _ =>
        IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hloan huniq_loan
          (by simp [Val.badBorrowShrResTy]; omega) hzb
      have hzl_m := isZeroOf_badLoanShrTy_of_update_le hzl hloan hupd_loan huniq_loan (Or.inl hnotInShr) (Nat.zero_le _)
      have hzb_m := hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hloan hupd_loan huniq_loan (Nat.zero_le _)
      exact ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl_m hlook_bor_mid' hc₂ huniq_bor_mid'
          (Or.inr (.refMut 0 0 hty_b.symm)) (by simp [Val.badLoanShrTy, hvl]),
        hzb_m.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook_bor_mid' hc₂ huniq_bor_mid'
          (by simp [Val.badBorrowShrResTy, hvb])⟩⟩

private theorem PartialStateWF.preserves_endAbstraction
    {Ω Ω_mid Ω' : State} {A : RegionAbs} {pairs : List (Unnamed × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    {links : List ProjReleaseLink}
    (hΩ : PartialStateWF Ω) (hA : Ω.findAbs? A.absId = some A)
    (hrel : ReleaseAbsValsI (Ω.removeAbs A.absId) A.vals Ω_mid pairs shrPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs Ω' links)
    (_huniq : Ω.UniqueAbsAt A.absId) : PartialStateWF Ω' := by
  have h_all_mid : Ω_mid.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [hrel.abs_eq]; exact hΩ.allUniqueAbs.removeAbs A.absId
  have h_noMixed_mid : Ω_mid.NoMixedLoans := fun ℓ hshr => by
    have hshr_rem : (Ω.removeAbs A.absId).containsLoanShr ℓ := by
      by_cases h : (Ω.removeAbs A.absId).containsLoanShr ℓ
      · exact h
      · exfalso; exact (hrel.not_containsLoanShr h) hshr
    have hshr_Ω : Ω.containsLoanShr ℓ := by
      rcases hshr_rem with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact Or.inl ⟨id, v, hg, hc⟩
      · exact Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ hshr_Ω
    refine ⟨fun hlm' => hlm ?_, fun hbm' => ?_⟩
    · have hlm_rem : (Ω.removeAbs A.absId).containsLoanMut ℓ := by
        by_cases h : (Ω.removeAbs A.absId).containsLoanMut ℓ
        · exact h
        · exfalso; exact (hrel.not_containsLoanMut h) hlm'
      rcases hlm_rem with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact Or.inl ⟨id, v, hg, hc⟩
      · exact Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩
    · have hno_rem : ¬ (Ω.removeAbs A.absId).containsBorrowMut ℓ := fun h => by
        rcases h with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
        · exact hbm (Or.inl ⟨id, v, hg, hc⟩)
        · exact hbm (Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
      have hno_vals : ∀ w ∈ A.vals, w.containsBorrowMut ℓ = Bool.false := fun w hw => by
        cases hc : w.containsBorrowMut ℓ
        · rfl
        · exfalso; exact hbm (Or.inr ⟨A, List.mem_of_find?_eq_some hA, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩)
      exact (hrel.not_containsBorrowMut hno_rem hno_vals) hbm'
  have h_sym_mid : Ω_mid.UniqueSym := fun σ' => by
    rw [atMostOneSym_iff]; rcases (atMostOneSym_iff).mp (hΩ.uniqueSym σ') with ⟨hc, hp, ha, hcr⟩
    have hle := absSumCnt_removeAbs_le (Val.countSym σ') Ω.abs A.absId
    exact hrel.preserves_atMostOneSym σ' ⟨hc, hp, Nat.le_trans hle ha, fun ⟨he, ha'⟩ => hcr ⟨he, Nat.le_trans ha' hle⟩⟩
  have h_lm_mid : Ω_mid.UniqueLoanMut := fun ℓ' => by
    rw [atMostOneLoanMut_iff]; rcases (atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ') with ⟨hc, hp, ha, hcr⟩
    have hle := absSumCnt_removeAbs_le (Val.countLoanMut ℓ') Ω.abs A.absId
    exact hrel.preserves_atMostOneLoanMut ℓ' ⟨hc, hp, Nat.le_trans hle ha, fun ⟨he, ha'⟩ => hcr ⟨he, Nat.le_trans ha' hle⟩⟩
  have h_bm_mid : Ω_mid.UniqueBorrowMut := fun ℓ' => by
    rw [atMostOneBorrowMut_iff]; rcases (atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ') with ⟨hc, hp, ha, hcr⟩
    have hfind := absSumCnt_removeAbs_add_of_find (Val.countBorrowMut ℓ') (As := Ω.abs) hA
    by_cases hpos : 1 ≤ listSumCnt (Val.countBorrowMut ℓ') A.vals
    · have habs_z : absSumCnt (Val.countBorrowMut ℓ') (Ω.removeAbs A.absId).abs = 0 := by
        change absSumCnt (Val.countBorrowMut ℓ') (Ω.abs.filter (fun B => B.absId != A.absId)) = 0; omega
      have henv_z : ∀ id v, (Ω.removeAbs A.absId) id = some v → Val.countBorrowMut ℓ' v = 0 := fun id v hg => by
        cases hcv : Val.countBorrowMut ℓ' v with
        | zero => rfl
        | succ _ => exfalso; exact hcr ⟨⟨id, v, hg, by omega⟩, by omega⟩
      exact hrel.preserves_atMostOneBorrowMut_of_zero ⟨henv_z, habs_z⟩ (by omega)
    · have hle := absSumCnt_removeAbs_le (Val.countBorrowMut ℓ') Ω.abs A.absId
      exact hrel.preserves_atMostOneBorrowMut_of_zero_sum
        ⟨hc, hp, Nat.le_trans hle ha, fun ⟨he, ha'⟩ => hcr ⟨he, Nat.le_trans ha' hle⟩⟩ (by omega)
  have hΩ_mid : PartialStateWF Ω_mid := ⟨h_all_mid, h_noMixed_mid, h_sym_mid, h_lm_mid, h_bm_mid,
    hrel.preserves_noStackedLoanShr (hΩ.noStackedLoanShr.removeAbs A.absId),
    hrel.preserves_envIsEnvVal (hΩ.envIsEnvVal.removeAbs A.absId),
    hrel.preserves_sharedLoansTyped fun ℓ' => by
      obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
      have hfind := absSumCnt_removeAbs_add_of_find (Val.badBorrowShrResTy ℓ' τ_ref) (As := Ω.abs) hA
      have := hzb.2; exact ⟨τ_ref, hzl.of_removeAbs A.absId, hzb.of_removeAbs A.absId, by omega⟩⟩
  exact ⟨hrelProjs.preserves_allUniqueAbs hΩ_mid.allUniqueAbs,
    hrelProjs.preserves_noMixedLoans hΩ_mid.noMixedLoans,
    hrelProjs.preserves_uniqueSym hΩ_mid.uniqueSym,
    hrelProjs.preserves_uniqueLoanMut hΩ_mid.uniqueLoanMut,
    hrelProjs.preserves_uniqueBorrowMut hΩ_mid.uniqueBorrowMut,
    hrelProjs.preserves_noStackedLoanShr hΩ_mid.noStackedLoanShr,
    hrelProjs.preserves_envIsEnvVal hΩ_mid.envIsEnvVal,
    hrelProjs.preserves_sharedLoansTyped hΩ_mid.sharedLoansTyped⟩

private theorem PartialStateWF.preserves_expandSymPair
    {Ω Ω₁ : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hΩ : PartialStateWF Ω) (hlook : Ω.lookup h = some (.symB σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω) :
    PartialStateWF (Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁) := by
  have h_all : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hΩ.allUniqueAbs
  have h_noMixed : Ω₁.NoMixedLoans := fun ℓ' hshr => by
    have hshr_Ω : Ω.containsLoanShr ℓ' := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases State.AnyValTree.of_update hupd hshr with h₀ | hpos
      · exact h₀
      · simp [Val.treeSum, Val.mkSym_treeSum_fLoanShr] at hpos
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
    refine ⟨fun hlm' => hlm ?_, fun hbm' => hbm ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at hlm' ⊢
      rcases State.AnyValTree.of_update hupd hlm' with h₀ | hpos
      · exact h₀
      · simp [Val.treeSum, Val.mkSym_treeSum_fLoanMut] at hpos
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
      rcases State.AnyValTree.of_update hupd hbm' with h₀ | hpos
      · exact h₀
      · simp [Val.treeSum, Val.mkSym_treeSum_fBorMut] at hpos
  have h_sym : Ω₁.UniqueSym := fun σ' => by
    rw [atMostOneSym_iff]; have hadd := valStepAdditive_countSym σ'
    by_cases h0 : σ' = σ₀
    · exact AtMostOneOf.of_zero_update hadd (h0 ▸ isZeroOf_countSym_of_freshSym hfresh₀) hlook hupd huniq
        (by simp [Val.countSym, Val.mkSym_countSym, h0, beq_false_of_ne hne])
    · by_cases h1 : σ' = σ₁
      · exact AtMostOneOf.of_zero_update hadd (h1 ▸ isZeroOf_countSym_of_freshSym hfresh₁) hlook hupd huniq
          (by simp [Val.countSym, Val.mkSym_countSym, h1, beq_false_of_ne (Ne.symm hne)])
      · exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ')).of_update_le hadd hlook hupd huniq
          (by simp [Val.countSym, Val.mkSym_countSym, beq_false_of_ne h0, beq_false_of_ne h1])
  have hΩ₁ : PartialStateWF Ω₁ := ⟨h_all, h_noMixed, h_sym,
    fun ℓ' => (atMostOneLoanMut_iff).mpr (((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_update_le
      (valStepAdditive_countLoanMut ℓ') hlook hupd huniq
      (by simp [Val.countLoanMut, Val.mkSym_countLoanMut])),
    fun ℓ' => (atMostOneBorrowMut_iff).mpr (((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_update_le
      (valStepAdditive_countBorrowMut ℓ') hlook hupd huniq
      (by simp [Val.countBorrowMut, Val.mkSym_countBorrowMut])),
    hΩ.noStackedLoanShr.of_update hupd
      (by simp [Val.noStackedLoanShr])
      (Or.inl (by simp [Val.outerLoanShr?])),
    hΩ.envIsEnvVal.of_update hupd
      (fun _ => by simp [Val.isEnvVal]),
    fun ℓ' => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
      ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq
          (Or.inr (by simp [Val.ty, Val.mkSym_ty, EqUpToRegions.refl]))
          (by simp [Val.badLoanShrTy, Val.mkSym_badLoanShrTy]),
        hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook hupd huniq
          (by simp [Val.badBorrowShrResTy, Val.mkSym_badBorrowShrResTy])⟩⟩
  exact ⟨State.expandSymPairProjs_preserves_allUniqueAbs _ _ _ _ _ _ hΩ₁.allUniqueAbs,
    State.expandSymPairProjs_preserves_noMixedLoans _ _ _ _ _ _ hΩ₁.noMixedLoans,
    State.expandSymPairProjs_preserves_uniqueSym _ _ _ _ _ _ hΩ₁.uniqueSym,
    State.expandSymPairProjs_preserves_uniqueLoanMut _ _ _ _ _ _ hΩ₁.uniqueLoanMut,
    State.expandSymPairProjs_preserves_uniqueBorrowMut _ _ _ _ _ _ hΩ₁.uniqueBorrowMut,
    State.expandSymPairProjs_preserves_noStackedLoanShr _ _ _ _ _ _ hΩ₁.noStackedLoanShr,
    State.expandSymPairProjs_preserves_envIsEnvVal _ _ _ _ _ _ hΩ₁.envIsEnvVal,
    State.expandSymPairProjs_preserves_sharedLoansTyped _ _ _ _ _ _ hΩ₁.sharedLoansTyped⟩

private theorem PartialStateWF.preserves_expandSymRefMut
    {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {A_owner : RegionAbs}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (pre suf : List AbsProj)
    (hΩ : PartialStateWF Ω) (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
    (hfreshLoan : Ω.FreshLoan ℓ) (hfreshSym₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowMut ℓ (.sym σ₀ τ₀)) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (howner : Ω₁.findAbs? ownerId = some A_owner)
    (_huniqOwner : Ω₁.UniqueAbsAt ownerId) :
    PartialStateWF (Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)) := by
  have h_all₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hΩ.allUniqueAbs
  have h_noMixed₁ : Ω₁.NoMixedLoans := fun ℓ' hshr => by
    have hshr_Ω : Ω.containsLoanShr ℓ' := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases State.AnyValTree.of_update hupd hshr with h₀ | hpos
      · exact h₀
      · simp [Val.treeSum, fLoanShr] at hpos
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
    refine ⟨fun hlm' => hlm ?_, fun hbm' => hbm ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at hlm' ⊢
      rcases State.AnyValTree.of_update hupd hlm' with h₀ | hpos
      · exact h₀
      · simp [Val.treeSum, fLoanMut] at hpos
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
      rcases State.AnyValTree.of_update hupd hbm' with h₀ | hpos
      · exact h₀
      · simp [Val.treeSum, fBorMut] at hpos
        by_cases heq : ℓ' = ℓ
        · subst heq; exact False.elim (hfreshLoan (State.containsLoan_of_containsLoanShr hshr_Ω))
        · simp_all
  have h_sym₁ : Ω₁.UniqueSym := fun σ' => by
    rw [atMostOneSym_iff]; have hadd := valStepAdditive_countSym σ'
    by_cases h0 : σ' = σ₀
    · exact AtMostOneOf.of_zero_update hadd (h0 ▸ isZeroOf_countSym_of_freshSym hfreshSym₀) hlook hupd huniq
        (by simp [Val.countSym, h0])
    · exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ')).of_update_le hadd hlook hupd huniq
        (by simp [Val.countSym, beq_false_of_ne h0])
  have h_lm₁ : Ω₁.UniqueLoanMut := fun ℓ' => by
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_update_le
      (valStepAdditive_countLoanMut ℓ') hlook hupd huniq (by simp [Val.countLoanMut])
  have h_bm₁ : Ω₁.UniqueBorrowMut := fun ℓ' => by
    rw [atMostOneBorrowMut_iff]; have hadd := valStepAdditive_countBorrowMut ℓ'
    by_cases heq : ℓ' = ℓ
    · exact AtMostOneOf.of_zero_update hadd (heq ▸ isZeroOf_countBorrowMut_of_freshLoan hfreshLoan)
        hlook hupd huniq (by simp [Val.countBorrowMut, heq])
    · exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_update_le hadd hlook hupd huniq
        (by simp [Val.countBorrowMut, beq_false_of_ne heq])
  have h_ns₁ : Ω₁.NoStackedLoanShr := hΩ.noStackedLoanShr.of_update hupd rfl (Or.inl rfl)
  have h_ev₁ : Ω₁.EnvIsEnvVal := hΩ.envIsEnvVal.of_update hupd (fun _ => rfl)
  have h_slt₁ : Ω₁.SharedLoansTyped := fun ℓ' =>
    let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
    ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq
        (Or.inr (.refMut r 0 (EqUpToRegions.refl τ₀))) (Nat.zero_le 0),
      hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook hupd huniq (Nat.le_refl 0)⟩
  let Ω' := Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)
  have hAid : A_owner.absId = ownerId := by simpa [State.findAbs?] using List.find?_some howner
  have hupdAbs_mem : ∀ B ∈ Ω'.abs, B.vals = A_owner.vals ++ [.loanMut ℓ τ₀] ∨ B ∈ Ω₁.abs := by
    intro B hB
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    by_cases hBeq : B₀.absId = ownerId
    · have hBA : B₀ = A_owner := by
        have hfind := List.mem_of_find?_eq_some howner
        exact abs_eq_of_nodup_absId h_all₁ hB₀ hfind (hBeq.trans hAid.symm)
      subst hBA; simp [hBeq]
    · simp [beq_false_of_ne hBeq, hB₀]
  have h_all' : Ω'.AllUniqueAbs := by
    unfold State.AllUniqueAbs
    have hmap : Ω'.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
      simp only [Ω', State.updateAbs, List.map_map, Function.comp_def]
      exact List.map_congr_left fun B _ => by split <;> rfl
    rw [hmap]; exact h_all₁
  have h_absSum_eq : ∀ (cnt : Val → Nat), cnt (.loanMut ℓ τ₀) = 0 →
      absSumCnt cnt Ω'.abs = absSumCnt cnt Ω₁.abs := fun cnt hcz => by
    simp only [Ω', State.updateAbs, absSumCnt, List.map_map, Function.comp_def]
    congr 1; refine List.map_congr_left fun B hB => ?_
    by_cases hBeq : B.absId = ownerId
    · have hBA : B = A_owner := abs_eq_of_nodup_absId h_all₁ hB (List.mem_of_find?_eq_some howner)
        (hBeq.trans hAid.symm)
      subst hBA; simp [hBeq, listSumCnt, hcz]
    · simp [beq_false_of_ne hBeq]
  have h_absSum_add : ∀ (cnt : Val → Nat),
      absSumCnt cnt Ω'.abs = absSumCnt cnt Ω₁.abs + cnt (.loanMut ℓ τ₀) := fun cnt => by
    have hfind : A_owner ∈ Ω₁.abs := List.mem_of_find?_eq_some howner
    have hnd : (Ω₁.abs.map RegionAbs.absId).Nodup := h_all₁
    clear h_noMixed₁ h_sym₁ h_lm₁ h_bm₁ h_ns₁ h_ev₁ h_slt₁ h_all' hupdAbs_mem h_absSum_eq
    change absSumCnt cnt (Ω₁.abs.map fun B =>
        if B.absId == ownerId then { B with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf }
        else B) = absSumCnt cnt Ω₁.abs + cnt (.loanMut ℓ τ₀)
    generalize Ω₁.abs = abs at hfind hnd ⊢
    induction abs with
    | nil => cases hfind
    | cons B Bs ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hfind with hBA | hB'
      · subst hBA
        have hrest : Bs.map (fun C => if C.absId == ownerId then
            { C with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf } else C) = Bs :=
          (List.map_congr_left fun C hC => by
            have hne : C.absId ≠ ownerId := fun e => hnd.1 (by
              have : A_owner.absId ∈ List.map RegionAbs.absId Bs := by rw [hAid, ← e]; exact List.mem_map_of_mem hC
              exact this)
            simp [beq_false_of_ne hne]).trans (List.map_id Bs)
        simp only [List.map_cons, absSumCnt_cons, hAid, beq_self_eq_true, ↓reduceIte]
        rw [hrest]
        simp only [listSumCnt, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        omega
      · have hne : B.absId ≠ ownerId := fun e => hnd.1 (by simpa [e, ← hAid] using List.mem_map_of_mem hB')
        have ih' := ih hB' hnd.2
        simp only [List.map_cons, absSumCnt_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
        omega
  have h_noMixed' : Ω'.NoMixedLoans := fun ℓ' hshr => by
    have hshr₁ : Ω₁.containsLoanShr ℓ' := by
      rcases hshr with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id, v, hg, hc⟩
      · rcases hupdAbs_mem B hB with hval_eq | hB₁
        · simp only [RegionAbs.containsLoanShr, hval_eq, List.any_append, List.any_cons, List.any_nil,
            Bool.or_false, Val.containsLoanShr] at hc
          exact .inr ⟨A_owner, List.mem_of_find?_eq_some howner, hc⟩
        · exact .inr ⟨B, hB₁, hc⟩
    obtain ⟨hlm₁, hbm₁⟩ := h_noMixed₁ ℓ' hshr₁
    have hne : ℓ' ≠ ℓ := fun heq => by
      subst heq
      have ht := (State.containsLoanShr_iff_anyValTree _ _).mp hshr₁
      rcases State.AnyValTree.of_update hupd ht with h₀ | hpos
      · exact hfreshLoan (State.containsLoan_of_containsLoanShr ((State.containsLoanShr_iff_anyValTree _ _).mpr h₀))
      · simp [Val.treeSum, fLoanShr] at hpos
    refine ⟨fun hlm' => hlm₁ ?_, fun hbm' => hbm₁ ?_⟩
    · rcases hlm' with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id, v, hg, hc⟩
      · rcases hupdAbs_mem B hB with hval_eq | hB₁
        · simp only [RegionAbs.containsLoanMut, hval_eq, List.any_append, List.any_cons, List.any_nil,
            Bool.or_false, Val.containsLoanMut, beq_false_of_ne hne] at hc
          exact .inr ⟨A_owner, List.mem_of_find?_eq_some howner, hc⟩
        · exact .inr ⟨B, hB₁, hc⟩
    · rcases hbm' with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id, v, hg, hc⟩
      · rcases hupdAbs_mem B hB with hval_eq | hB₁
        · simp only [RegionAbs.containsBorrowMut, hval_eq, List.any_append, List.any_cons, List.any_nil,
            Bool.or_false, Val.containsBorrowMut] at hc
          exact .inr ⟨A_owner, List.mem_of_find?_eq_some howner, hc⟩
        · exact .inr ⟨B, hB₁, hc⟩
  have h_sym' : Ω'.UniqueSym := fun σ' => by
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (h_sym₁ σ') with ⟨h1, h2, h3, h4⟩
    have heq := h_absSum_eq (Val.countSym σ') (by simp [Val.countSym])
    exact ⟨h1, h2, heq.symm ▸ h3, fun ⟨he, ha⟩ => h4 ⟨he, heq ▸ ha⟩⟩
  have h_lm' : Ω'.UniqueLoanMut := fun ℓ' => by
    rw [atMostOneLoanMut_iff]
    by_cases heq : ℓ' = ℓ
    · subst heq
      have hz₁ : IsZeroOf (Val.countLoanMut ℓ') Ω₁ :=
        (isZeroOf_countLoanMut_of_freshLoan hfreshLoan).of_update_zero
          (valStepAdditive_countLoanMut ℓ') hlook hupd huniq (by simp [Val.countLoanMut])
      have hcnt₁ : (Val.loanMut ℓ' τ₀).countLoanMut ℓ' = 1 := by simp [Val.countLoanMut]
      have habs' : absSumCnt (Val.countLoanMut ℓ') Ω'.abs = 1 := by
        rw [h_absSum_add, hz₁.2, hcnt₁]
      refine ⟨fun id v hg => ?_, fun id₁ id₂ v₁ v₂ _ h₁ h₂ hp₁ => ?_, by omega, fun ⟨⟨id, v, hg, hp⟩, _⟩ => ?_⟩
      · simp only [Ω', State.updateAbs] at hg; rw [hz₁.1 id v hg]; omega
      · simp only [Ω', State.updateAbs] at h₁
        rw [hz₁.1 id₁ v₁ h₁] at hp₁; omega
      · simp only [Ω', State.updateAbs] at hg
        rw [hz₁.1 id v hg] at hp; omega
    · rcases (atMostOneLoanMut_iff).mp (h_lm₁ ℓ') with ⟨h1, h2, h3, h4⟩
      have heq_s := h_absSum_eq (Val.countLoanMut ℓ') (by simp [Val.countLoanMut, beq_false_of_ne heq])
      exact ⟨h1, h2, heq_s.symm ▸ h3, fun ⟨he, ha⟩ => h4 ⟨he, heq_s ▸ ha⟩⟩
  have h_bm' : Ω'.UniqueBorrowMut := fun ℓ' => by
    rw [atMostOneBorrowMut_iff]
    rcases (atMostOneBorrowMut_iff).mp (h_bm₁ ℓ') with ⟨h1, h2, h3, h4⟩
    have heq_s := h_absSum_eq (Val.countBorrowMut ℓ') (by simp [Val.countBorrowMut])
    exact ⟨h1, h2, heq_s.symm ▸ h3, fun ⟨he, ha⟩ => h4 ⟨he, heq_s ▸ ha⟩⟩
  have h_ns' : Ω'.NoStackedLoanShr :=
    h_ns₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf) fun v hv => by
      rcases List.mem_append.mp hv with hv | hv
      · exact h_ns₁.2 A_owner (List.mem_of_find?_eq_some howner) v hv
      · rcases List.mem_singleton.mp hv with rfl; rfl
  have h_ev' : Ω'.EnvIsEnvVal := h_ev₁
  have h_slt' : Ω'.SharedLoansTyped := fun ℓ' => by
    obtain ⟨τ_ref, hzl, hzb⟩ := h_slt₁ ℓ'
    refine ⟨τ_ref, ⟨hzl.1, ?_⟩, ⟨hzb.1, ?_⟩⟩
    · rw [h_absSum_eq _ (by simp [Val.badLoanShrTy])]; exact hzl.2
    · rw [h_absSum_eq _ (by simp [Val.badBorrowShrResTy])]; exact hzb.2
  exact ⟨h_all', h_noMixed', h_sym', h_lm', h_bm', h_ns', h_ev', h_slt'⟩

private theorem PartialStateWF.preserves_expandSymRef
    {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (hΩ : PartialStateWF Ω) (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hfreshLoan : Ω.FreshLoan ℓ) (hfreshSym₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω) (huniqOwner : Ω₁.UniqueAbsAt ownerId) :
    PartialStateWF (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀) := by
  have hbadL_zero : ∀ (v : Val) (ℓ' : Loan) (τ_ref : Ty), v.containsLoan ℓ' = Bool.false → v.badLoanShrTy ℓ' τ_ref = 0 := by
    intro v ℓ' τ_ref hno
    induction v <;> simp_all [Val.containsLoan, Val.badLoanShrTy]
  have hbadB_zero : ∀ (v : Val) (ℓ' : Loan) (τ_ref : Ty), v.containsLoan ℓ' = Bool.false → v.badBorrowShrResTy ℓ' τ_ref = 0 := by
    intro v ℓ' τ_ref hno
    induction v <;> simp_all [Val.containsLoan, Val.badBorrowShrResTy]
  have hzl_fresh : ∀ τ_ref, IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω := fun τ_ref => by
    refine ⟨fun id v hg => hbadL_zero v ℓ τ_ref (by
      cases hc : v.containsLoan ℓ
      · rfl
      · exact False.elim (hfreshLoan (.inl ⟨id, v, hg, hc⟩))), ?_⟩
    change absSumCnt (Val.badLoanShrTy ℓ τ_ref) Ω.abs = 0
    have hzero : ∀ B ∈ Ω.abs, listSumCnt (Val.badLoanShrTy ℓ τ_ref) B.vals = 0 := fun B hB => by
      have hnoB : ∀ v ∈ B.vals, v.containsLoan ℓ = Bool.false := fun v hv => by
        cases hc : v.containsLoan ℓ
        · rfl
        · exact False.elim (hfreshLoan (.inr ⟨B, hB, by
            simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
            exact Or.inl ⟨v, hv, hc⟩⟩))
      generalize B.vals = vs at hnoB ⊢
      induction vs with
      | nil => rfl
      | cons v vs ih =>
        simp only [listSumCnt_cons, hbadL_zero v ℓ τ_ref (hnoB v List.mem_cons_self), Nat.zero_add]
        exact ih (fun w hw => hnoB w (List.mem_cons_of_mem _ hw))
    generalize Ω.abs = abs at hzero ⊢
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [absSumCnt_cons, hzero B List.mem_cons_self, Nat.zero_add]
      exact ih (fun C hC => hzero C (List.mem_cons_of_mem _ hC))
  have hzb_fresh : ∀ τ_ref, IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω := fun τ_ref => by
    refine ⟨fun id v hg => hbadB_zero v ℓ τ_ref (by
      cases hc : v.containsLoan ℓ
      · rfl
      · exact False.elim (hfreshLoan (.inl ⟨id, v, hg, hc⟩))), ?_⟩
    change absSumCnt (Val.badBorrowShrResTy ℓ τ_ref) Ω.abs = 0
    have hzero : ∀ B ∈ Ω.abs, listSumCnt (Val.badBorrowShrResTy ℓ τ_ref) B.vals = 0 := fun B hB => by
      have hnoB : ∀ v ∈ B.vals, v.containsLoan ℓ = Bool.false := fun v hv => by
        cases hc : v.containsLoan ℓ
        · rfl
        · exact False.elim (hfreshLoan (.inr ⟨B, hB, by
            simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
            exact Or.inl ⟨v, hv, hc⟩⟩))
      generalize B.vals = vs at hnoB ⊢
      induction vs with
      | nil => rfl
      | cons v vs ih =>
        simp only [listSumCnt_cons, hbadB_zero v ℓ τ_ref (hnoB v List.mem_cons_self), Nat.zero_add]
        exact ih (fun w hw => hnoB w (List.mem_cons_of_mem _ hw))
    generalize Ω.abs = abs at hzero ⊢
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [absSumCnt_cons, hzero B List.mem_cons_self, Nat.zero_add]
      exact ih (fun C hC => hzero C (List.mem_cons_of_mem _ hC))
  have h_all₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hΩ.allUniqueAbs
  have h_noMixed₁ : Ω₁.NoMixedLoans := fun ℓ' hshr => by
    have hshr_Ω : Ω.containsLoanShr ℓ' := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases State.AnyValTree.of_update hupd hshr with h₀ | hpos
      · exact h₀
      · simp [Val.treeSum, fLoanShr] at hpos
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
    refine ⟨fun hlm' => hlm ?_, fun hbm' => hbm ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at hlm' ⊢
      rcases State.AnyValTree.of_update hupd hlm' with h₀ | hpos
      · exact h₀
      · simp [Val.treeSum, fLoanMut] at hpos
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
      rcases State.AnyValTree.of_update hupd hbm' with h₀ | hpos
      · exact h₀
      · simp [Val.treeSum, fBorMut] at hpos
  have h_sym₁ : Ω₁.UniqueSym := fun σ' =>
    (atMostOneSym_iff).mpr (((atMostOneSym_iff).mp (hΩ.uniqueSym σ')).of_update_le
      (valStepAdditive_countSym σ') hlook hupd huniq (by simp [Val.countSym]))
  have h_lm₁ : Ω₁.UniqueLoanMut := fun ℓ' =>
    (atMostOneLoanMut_iff).mpr (((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_update_le
      (valStepAdditive_countLoanMut ℓ') hlook hupd huniq (by simp [Val.countLoanMut]))
  have h_bm₁ : Ω₁.UniqueBorrowMut := fun ℓ' =>
    (atMostOneBorrowMut_iff).mpr (((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_update_le
      (valStepAdditive_countBorrowMut ℓ') hlook hupd huniq (by simp [Val.countBorrowMut]))
  have hzl₁ : IsZeroOf (Val.badLoanShrTy ℓ τ₀) Ω₁ :=
    isZeroOf_badLoanShrTy_of_update_le (hzl_fresh τ₀) hlook hupd huniq
      (Or.inr (.ref r 0 (EqUpToRegions.refl τ₀))) (by simp [Val.badLoanShrTy])
  have hzb₁ : IsZeroOf (Val.badBorrowShrResTy ℓ τ₀) Ω₁ :=
    (hzb_fresh τ₀).of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ τ₀) hlook hupd huniq
      (by simp [Val.badBorrowShrResTy, EqUpToRegions.refl])
  have h_slt₁ : Ω₁.SharedLoansTyped := fun ℓ' => by
    by_cases heq : ℓ' = ℓ
    · subst heq; exact ⟨τ₀, hzl₁, hzb₁⟩
    · obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
      exact ⟨τ_ref,
        isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq
          (Or.inr (.ref r 0 (EqUpToRegions.refl τ₀))) (by simp [Val.badLoanShrTy]),
        hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook hupd huniq
          (by simp [Val.badBorrowShrResTy, beq_false_of_ne heq])⟩
  have hz_sym₁ : IsZeroOf (Val.countSym σ₀) Ω₁ :=
    (isZeroOf_countSym_of_freshSym hfreshSym₀).of_update_zero
      (valStepAdditive_countSym σ₀) hlook hupd huniq (by simp [Val.countSym])
  have hfreshSym₁ : Ω₁.FreshSym σ₀ := fun hcs => by
    rcases hcs with ⟨id, v, hg, hc⟩ | ⟨B, hB, hBc⟩
    · have hpos := Val.containsSym_iff_countSym_pos.mp hc
      rw [hz_sym₁.1 id v hg] at hpos; omega
    · simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym,
        Bool.or_eq_true, List.any_eq_true] at hBc
      rcases hBc with ⟨v, hv, hvc⟩ | ⟨p, hp, hpc⟩
      · have hpos := Val.containsSym_iff_countSym_pos.mp hvc
        have hzero : listSumCnt (Val.countSym σ₀) B.vals = 0 := by
          have hs := hz_sym₁.2
          change absSumCnt (Val.countSym σ₀) Ω₁.abs = 0 at hs
          clear h_all₁ h_noMixed₁ h_sym₁ h_lm₁ h_bm₁ hzl₁ hzb₁ h_slt₁ hv hvc hpos
          revert hB hs
          generalize Ω₁.abs = abs
          induction abs with
          | nil => intro hB; cases hB
          | cons C Cs ih =>
            intro hB hs
            simp only [absSumCnt_cons] at hs
            rcases List.mem_cons.mp hB with rfl | hB'
            · omega
            · exact ih hB' (by omega)
        have hv0 : v.countSym σ₀ = 0 := by
          clear h_all₁ h_noMixed₁ h_sym₁ h_lm₁ h_bm₁ hzl₁ hzb₁ h_slt₁ hB hpos
          revert hv hzero
          generalize B.vals = vs
          induction vs with
          | nil => intro hv; cases hv
          | cons w ws ih =>
            intro hv hzero
            simp only [listSumCnt_cons] at hzero
            rcases List.mem_cons.mp hv with rfl | hv'
            · omega
            · exact ih hv' (by omega)
        omega
      · apply hfreshSym₀
        rcases State.update_eq_root_cases hupd with ⟨id, rfl, _, rfl⟩ | ⟨v_r, v_r', _, _, hrupd⟩
        · exact .inr ⟨B, hB, by
            simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
            exact Or.inr ⟨p, hp, hpc⟩⟩
        · cases hr : h.root with
          | id id =>
            simp only [Hole.ofRoot, hr, State.update, Option.some.injEq] at hrupd; subst hrupd
            exact .inr ⟨B, hB, by
              simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
              exact Or.inr ⟨p, hp, hpc⟩⟩
          | abs absId idx =>
            simp only [Hole.ofRoot, hr, State.update] at hrupd
            cases hfind : Ω.findAbs? absId with
            | none => rw [hfind] at hrupd; cases hrupd
            | some A =>
              rw [hfind] at hrupd
              by_cases hlt : idx < A.vals.length
              · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd; subst hrupd
                simp only [State.updateAbsVals, List.mem_map] at hB
                obtain ⟨B₀, hB₀, rfl⟩ := hB
                refine .inr ⟨B₀, hB₀, by
                  simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
                  exact Or.inr ⟨p, by split at hp <;> exact hp, hpc⟩⟩
              · simp [hlt] at hrupd
  have hnotMut₁ : ¬ Ω₁.containsLoanMut ℓ := fun hm => by
    have ht := (State.containsLoanMut_iff_anyValTree _ _).mp hm
    rcases State.AnyValTree.of_update hupd ht with h₀ | hpos
    · exact hfreshLoan (State.containsLoan_of_containsLoanMut ((State.containsLoanMut_iff_anyValTree _ _).mpr h₀))
    · simp [Val.treeSum, fLoanMut] at hpos
  have hnotBor₁ : ¬ Ω₁.containsBorrowMut ℓ := fun hb => by
    have ht := (State.containsBorrowMut_iff_anyValTree _ _).mp hb
    rcases State.AnyValTree.of_update hupd ht with h₀ | hpos
    · exact hfreshLoan (State.containsLoan_of_containsBorrowMut ((State.containsBorrowMut_iff_anyValTree _ _).mpr h₀))
    · simp [Val.treeSum, fBorMut] at hpos
  exact ⟨State.expandSymRefProjs_preserves_allUniqueAbs _ _ _ _ _ _ _ h_all₁,
    State.expandSymRefProjs_preserves_noMixedLoans _ _ _ _ _ _ h_noMixed₁ hnotMut₁ hnotBor₁,
    State.expandSymRefProjs_preserves_uniqueSym _ _ _ _ _ _ h_sym₁ huniqOwner hfreshSym₁,
    State.expandSymRefProjs_preserves_uniqueLoanMut _ _ _ _ _ _ h_lm₁,
    State.expandSymRefProjs_preserves_uniqueBorrowMut _ _ _ _ _ _ h_bm₁,
    State.expandSymRefProjs_preserves_noStackedLoanShr _ _ _ _ _ _
      (hΩ.noStackedLoanShr.of_update hupd rfl (Or.inl rfl)),
    State.expandSymRefProjs_preserves_envIsEnvVal _ _ _ _ _ _
      (hΩ.envIsEnvVal.of_update hupd (fun _ => rfl)),
    State.expandSymRefProjs_preserves_sharedLoansTyped _ _ _ _ _ _ h_slt₁ hzl₁ hzb₁⟩

theorem ReorgITreeM.preserves_partialWF {E : LeanDev.ITree.Effect} {R : Type} {m : SymMode}
    {Ω Ω' : State} {k e : ContITree E R}
    (hΩ : PartialStateWF Ω) {hreorg : ReorgITreeM m Ω Ω' k e} (hnn : hreorg.IsNonNested) :
    PartialStateWF Ω' := by
  induction hnn with
  | none => exact hΩ
  | congr _ _ ih => exact ih hΩ
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hΩ)
  | endMutBorrow hloan hbor _ hnotInAbs hvalid hupd₁ hupd₂ _ _ huniq hty _ _ =>
    exact hΩ.preserves_endMutBorrow hloan hbor hnotInAbs hvalid hupd₁ hupd₂ huniq hty
  | endSharedReservedBorrow hlook hv _ hnotInAbs _ hupd =>
    exact hΩ.preserves_endSharedReservedBorrow hv hnotInAbs hlook hupd
  | endSharedLoan hlook _ hupd _ huniq _ =>
    exact hΩ.preserves_endSharedLoan hlook hupd huniq
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ =>
    exact hΩ.preserves_activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂
  | expandPair _ hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact hΩ.preserves_expandPair hlook hfresh₀ hfresh₁ hne hupd huniq
  | expandSymPair _ hlook hfresh₀ hfresh₁ hne hupd huniq _ =>
    exact hΩ.preserves_expandSymPair hlook hfresh₀ hfresh₁ hne hupd huniq
  | expandSymRefMut _ hlook _ hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner _ _ _ _ =>
    exact hΩ.preserves_expandSymRefMut _ _ hlook hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner
  | expandSymRef _ hlook _ _ hfreshLoan hfreshSym₀ hupd huniq _ huniqOwner _ _ =>
    exact hΩ.preserves_expandSymRef hlook hfreshLoan hfreshSym₀ hupd huniq huniqOwner
  | endAbstraction _ hA _ _ _ hrel hrelProjs _ huniq =>
    exact hΩ.preserves_endAbstraction hA hrel hrelProjs huniq

theorem StateSymWT.congr_env_nonSym {Eff : LeanDev.ITree.Effect} {Ω : State} {ρ ρ' : SemEnv Eff}
    (hwt : StateSymWT Ω ρ) (hρ : ∀ σ, ρ'.getVar (.sym σ) = ρ.getVar (.sym σ)) :
    StateSymWT Ω ρ' := fun σ τ hc => by
  rw [hρ σ]; exact hwt σ τ hc

end ReorgWFPreservation

/-! ## Section 5: Hole/Fraction Accounting Helpers & Constructor Soundness -/

section ReorgConstructors

theorem id_lookup_update_of_insideAbs_false {Ω Ω' : State} {h : Hole} {u w : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') :
    ∃ (id : Ident) (v_root v_root' : Val),
      h.root = .id id ∧ Ω id = some v_root ∧
      v_root.lookup (holeToValHole h) = some u ∧
      v_root.update (holeToValHole h) w = some v_root' ∧
      Ω' = Ω.set id v_root' := by
  have hroot : ∃ id, h.root = .id id := by
    cases hr : h.root with
    | id id => exact ⟨id, rfl⟩
    | abs absId idx =>
      have ht := insideAbs_true_of_root_abs hr
      rw [hna] at ht; cases ht
  obtain ⟨id, hr⟩ := hroot
  rw [State.lookup_eq_root_valLookup] at hlook
  have hid : Ω.lookup (Hole.ofRoot h.root) = Ω id := by simp [Hole.ofRoot, hr, State.lookup]
  rw [hid] at hlook
  cases hv_root : Ω id with
  | none => rw [hv_root] at hlook; cases hlook
  | some v_root =>
    rw [hv_root, Option.bind_some] at hlook
    obtain ⟨v_root', hv_upd, hrupd⟩ := (State.update_eq_root_valUpdate_of_lookup
      (by simpa [Hole.ofRoot, hr, State.lookup] using hv_root)).mp hupd
    simp only [Hole.ofRoot, hr, State.update, Option.some.injEq] at hrupd
    exact ⟨id, v_root, v_root', hr, hv_root, hlook, hv_upd, hrupd.symm⟩

theorem abs_lookup_update_of_insideAbs_true {Ω Ω' : State} {h : Hole} {u w : Val}
    (hia : h.insideAbs = Bool.true) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') :
    ∃ (absId : AbsId) (idx : Nat) (A : RegionAbs) (v_r v_r' : Val),
      h.root = .abs absId idx ∧ Ω.findAbs? absId = some A ∧
      A.vals[idx]? = some v_r ∧ idx < A.vals.length ∧
      v_r.lookup (holeToValHole h) = some u ∧
      v_r.update (holeToValHole h) w = some v_r' ∧
      Ω' = Ω.updateAbsVals absId (A.vals.set idx v_r') := by
  have hroot : ∃ absId idx, h.root = .abs absId idx := by
    cases hr : h.root with
    | id id => have hf := insideAbs_false_of_root_id hr; rw [hia] at hf; cases hf
    | abs absId idx => exact ⟨absId, idx, rfl⟩
  obtain ⟨absId, idx, hr⟩ := hroot
  rw [State.lookup_eq_root_valLookup] at hlook
  have hroot_lk : Ω.lookup (Hole.ofRoot h.root) = (Ω.findAbs? absId).bind (fun A => A.vals[idx]?) := by
    simp [Hole.ofRoot, hr, State.lookup]; cases Ω.findAbs? absId <;> rfl
  rw [hroot_lk] at hlook
  cases hfind : Ω.findAbs? absId with
  | none => rw [hfind] at hlook; cases hlook
  | some A =>
    rw [hfind, Option.bind_some] at hlook
    cases hidx : A.vals[idx]? with
    | none => rw [hidx] at hlook; cases hlook
    | some v_r =>
      rw [hidx, Option.bind_some] at hlook
      obtain ⟨v_r', hv_upd, hrupd⟩ := (State.update_eq_root_valUpdate_of_lookup (v_r := v_r)
        (by simp [Hole.ofRoot, hr, State.lookup, hfind, hidx])).mp hupd
      simp only [Hole.ofRoot, hr, State.update, hfind] at hrupd
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd
        exact ⟨absId, idx, A, v_r, v_r', hr, hfind, hidx, hlt, hlook, hv_upd, hrupd.symm⟩
      · simp [hlt] at hrupd

theorem fracTotal_move_id_to_pool {Ω : State} {fracsEnv : Ident → FracMap}
    {id : Ident} {v w : Val} {f_u f_ctx f_pool F_abs : FracMap}
    (hget : Ω id = some v) (hf : fracsEnv id = FracMap.add f_u f_ctx) :
    FracMap.add (FracMap.add f_pool f_u)
      (FracMap.add (foldEnvFrac (Ω.set id w).env (fun id' => if id' == id then f_ctx else fracsEnv id')) F_abs) =
    FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) F_abs) := by
  dsimp only [State.set]
  rw [foldEnvFrac_set_of_some fracsEnv f_ctx hget]
  have hfold_orig := foldEnvFrac_delete fracsEnv hget
  rw [hf] at hfold_orig
  rw [hfold_orig]
  simp only [FracMap.add_assoc, FracMap.add_comm f_u]

theorem valHasNoBorrowMutAndLoans_of_lookup {v u : Val} {vh : ValHole}
    (hv : valHasNoBorrowMutAndLoans v = Bool.true) (hlook : v.lookup vh = some u) :
    valHasNoBorrowMutAndLoans u = Bool.true := by
  induction v generalizing vh with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hv
    · rw [Val.lookup_prepend] at hlook
      simp only [valHasNoBorrowMutAndLoans, Bool.and_eq_true] at hv
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;> try contradiction
      · exact ih₀ hv.1 hlook
      · exact ih₁ hv.2 hlook
  | left v₀ _ ih | right v₀ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hv
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;> try contradiction
      exact ih hv hlook
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowRes _ _ | symB _ _ =>
    simp [valHasNoBorrowMutAndLoans] at hv
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hv
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

theorem valHasNoBorrowMutAndLoans_of_update {v w v' : Val} {vh : ValHole}
    (hv : valHasNoBorrowMutAndLoans v = Bool.true)
    (hw : valHasNoBorrowMutAndLoans w = Bool.true) (hupd : v.update vh w = some v') :
    valHasNoBorrowMutAndLoans v' = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw
    · rw [Val.update_prepend] at hupd
      simp only [valHasNoBorrowMutAndLoans, Bool.and_eq_true] at hv
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      · obtain ⟨v₀', h₀, rfl⟩ := hupd; simp [valHasNoBorrowMutAndLoans, ih₀ hv.1 h₀, hv.2]
      · obtain ⟨v₁', h₁, rfl⟩ := hupd; simp [valHasNoBorrowMutAndLoans, hv.1, ih₁ hv.2 h₁]
  | left v₀ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      obtain ⟨v₀', h₀, rfl⟩ := hupd; simpa [valHasNoBorrowMutAndLoans] using ih hv h₀
  | right v₀ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      obtain ⟨v₀', h₀, rfl⟩ := hupd; simpa [valHasNoBorrowMutAndLoans] using ih hv h₀
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowRes _ _ | symB _ _ =>
    simp [valHasNoBorrowMutAndLoans] at hv
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp only at hupd <;> cases hupd

theorem containsLoanShr_of_val_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hupd : v.update vh w = some v') (hc : v'.containsLoanShr ℓ = Bool.true) :
    v.containsLoanShr ℓ = Bool.true ∨ w.containsLoanShr ℓ = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      · obtain ⟨v₀', h₀, rfl⟩ := hupd
        simp only [Val.containsLoanShr, Bool.or_eq_true] at hc ⊢
        exact hc.elim (fun h => (ih₀ h₀ h).imp_left Or.inl) (fun h => Or.inl (Or.inr h))
      · obtain ⟨v₁', h₁, rfl⟩ := hupd
        simp only [Val.containsLoanShr, Bool.or_eq_true] at hc ⊢
        exact hc.elim (fun h => Or.inl (Or.inl h)) (fun h => (ih₁ h₁ h).imp_left Or.inr)
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      obtain ⟨v₀', h₀, rfl⟩ := hupd; exact ih h₀ hc
  | loanShr ℓ₀ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      obtain ⟨v₀', h₀, rfl⟩ := hupd
      simp only [Val.containsLoanShr, Bool.or_eq_true] at hc ⊢
      exact hc.elim (fun h => Or.inl (Or.inl h)) (fun h => (ih h₀ h).imp_left Or.inr)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp only at hupd <;> cases hupd

@[simp]
theorem insideSharedValue_toLLBCValHole (vh : ValHole) :
    (toLLBCValHole vh).insideSharedValue = vh.insideSharedValue := by
  induction vh with
  | here => rfl
  | step vh δ ih =>
    cases δ <;>
      simp [ValHole.insideSharedValue, ValStep.isShared, toLLBCValHole, toLLBCValStep,
        LLBC.ValHole.insideSharedValue, LLBC.ValStep.isShared, ih]

theorem findSharedLoanVal?_eq_of_update_no_loanShr {Ω Ω' : State} {h : Hole} {u w : Val}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) (hns : h.insideSharedValue = Bool.false)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hcu : ∀ ℓ', u.containsLoanShr ℓ' = Bool.false) (hcw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ ℓ', Ω'.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' := fun ℓ' =>
  update_preserves_findSharedLoanVal?_of_find_eq hall hu hns hlook hupd
    (by rw [Val.countLoanShr_eq_zero_of_containsLoanShr_false (hcw ℓ')]; exact Nat.zero_le _)
    (by rw [Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hcu ℓ')),
            Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hcw ℓ'))])

theorem containsBorrowShrRes_of_val_lookup_update_false {v u w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v')
    (hu : u.containsBorrowShrRes ℓ = Bool.false) (hc : v.containsBorrowShrRes ℓ = Bool.true) :
    v'.containsBorrowShrRes ℓ = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; rw [hu] at hc; cases hc
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlook hupd <;>
        try contradiction
      · obtain ⟨v₀', h₀, rfl⟩ := hupd
        simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc ⊢
        exact hc.elim (fun h => Or.inl (ih₀ hlook h₀ h)) Or.inr
      · obtain ⟨v₁', h₁, rfl⟩ := hupd
        simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc ⊢
        exact hc.elim Or.inl (fun h => Or.inr (ih₁ hlook h₁ h))
  | left v₀ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; rw [hu] at hc; cases hc
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlook hupd <;>
        try contradiction
      obtain ⟨v₀', h₀, rfl⟩ := hupd; simpa [Val.containsBorrowShrRes] using ih hlook h₀ hc
  | right v₀ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; rw [hu] at hc; cases hc
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlook hupd <;>
        try contradiction
      obtain ⟨v₀', h₀, rfl⟩ := hupd; simpa [Val.containsBorrowShrRes] using ih hlook h₀ hc
  | borrowMut _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; rw [hu] at hc; cases hc
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlook hupd <;>
        try contradiction
      obtain ⟨v₀', h₀, rfl⟩ := hupd; simpa [Val.containsBorrowShrRes] using ih hlook h₀ hc
  | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; rw [hu] at hc; cases hc
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlook hupd <;>
        try contradiction
      obtain ⟨v₀', h₀, rfl⟩ := hupd; simpa [Val.containsBorrowShrRes] using ih hlook h₀ hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; rw [hu] at hc; cases hc
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

theorem containsLoan_of_val_lookup_update_false {v u w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v')
    (hu : u.containsLoan ℓ = Bool.false) (hc : v.containsLoan ℓ = Bool.true) :
    v'.containsLoan ℓ = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; rw [hu] at hc; cases hc
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlook hupd <;>
        try contradiction
      · obtain ⟨v₀', h₀, rfl⟩ := hupd
        simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
        exact hc.elim (fun h => Or.inl (ih₀ hlook h₀ h)) Or.inr
      · obtain ⟨v₁', h₁, rfl⟩ := hupd
        simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
        exact hc.elim Or.inl (fun h => Or.inr (ih₁ hlook h₁ h))
  | left v₀ _ ih | right v₀ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; rw [hu] at hc; cases hc
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlook hupd <;>
        try contradiction
      obtain ⟨v₀', h₀, rfl⟩ := hupd; simpa [Val.containsLoan] using ih hlook h₀ hc
  | borrowMut ℓ₀ v₀ ih | loanShr ℓ₀ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; rw [hu] at hc; cases hc
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlook hupd <;>
        try contradiction
      obtain ⟨v₀', h₀, rfl⟩ := hupd
      simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
      exact hc.elim Or.inl (fun h => Or.inr (ih hlook h₀ h))
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; rw [hu] at hc; cases hc
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

theorem containsLoanMut_of_val_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hupd : v.update vh w = some v') (hc : v'.containsLoanMut ℓ = Bool.true) :
    v.containsLoanMut ℓ = Bool.true ∨ w.containsLoanMut ℓ = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      · obtain ⟨v₀', h₀, rfl⟩ := hupd
        simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
        exact hc.elim (fun h => (ih₀ h₀ h).imp_left Or.inl) (fun h => Or.inl (Or.inr h))
      · obtain ⟨v₁', h₁, rfl⟩ := hupd
        simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
        exact hc.elim (fun h => Or.inl (Or.inl h)) (fun h => (ih₁ h₁ h).imp_left Or.inr)
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      obtain ⟨v₀', h₀, rfl⟩ := hupd; exact ih h₀ hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp only at hupd <;> cases hupd

theorem valAllSymBs_update_perm {v w v' u : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v') :
    (valAllSymBs v' ++ valAllSymBs u).Perm (valAllSymBs v ++ valAllSymBs w) := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd; exact List.perm_append_comm
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlook hupd <;>
        try contradiction
      · obtain ⟨v₀', h₀, rfl⟩ := hupd
        simp only [valAllSymBs]
        have hrot : ∀ a b c : List SymId, ((a ++ b) ++ c).Perm (b ++ (a ++ c)) := fun a b c => by
          simpa only [List.append_assoc] using List.perm_append_comm.append_right c
        exact (hrot (valAllSymBs v₀') (valAllSymBs v₁) (valAllSymBs u)).trans
          (((ih₀ hlook h₀).append_left (valAllSymBs v₁)).trans
            (hrot (valAllSymBs v₀) (valAllSymBs v₁) (valAllSymBs w)).symm)
      · obtain ⟨v₁', h₁, rfl⟩ := hupd
        simp only [valAllSymBs]
        have hp := ih₁ hlook h₁
        simpa only [List.append_assoc] using hp.append_left (valAllSymBs v₀)
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd; exact List.perm_append_comm
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlook hupd <;>
        try contradiction
      obtain ⟨v₀', h₀, rfl⟩ := hupd
      simpa only [valAllSymBs] using ih hlook h₀
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd; exact List.perm_append_comm
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

theorem OwnIdEntry.congr_shrCtx_shrOnly {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {id : Ident} {v : Val}
    (hshr : ∀ ℓ, v.containsLoanShr ℓ = Bool.true → S' ℓ = S ℓ)
    (hbr : ∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.true → S' ℓ = S ℓ) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v ⊢
      OwnIdEntry γt L S' S_sym ρ uMap bMap fracs loanFracs id v := by
  iintro Hid
  icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%v_llbc, %hv, %hp, Hpt, Hv⟩
  iapply (OwnIdEntry_equiv id v).mpr
  iexists v_llbc, hv
  isplitl []; · ipureintro; exact hp
  iframe Hpt
  iapply (OwnValLoanFrac.congr_shrCtx fun ℓ hc => hc.elim (fun h => (hshr ℓ h).symm) (fun h => (hbr ℓ h).symm)) $$ Hv

theorem toLLBCValStep_inj {δ₁ δ₂ : ValStep} (h : toLLBCValStep δ₁ = toLLBCValStep δ₂) :
    δ₁ = δ₂ := by
  cases δ₁ <;> cases δ₂ <;> simp_all [toLLBCValStep]

theorem toLLBCValHole_inj {vh₁ vh₂ : ValHole} (h : toLLBCValHole vh₁ = toLLBCValHole vh₂) :
    vh₁ = vh₂ := by
  induction vh₁ generalizing vh₂ with
  | here => cases vh₂ <;> simp_all [toLLBCValHole]
  | step vh₁ δ₁ ih =>
    cases vh₂ with
    | here => simp [toLLBCValHole] at h
    | step vh₂ δ₂ =>
      simp only [toLLBCValHole, LLBC.ValHole.step.injEq] at h
      rw [ih h.1, toLLBCValStep_inj h.2]

theorem holeToValHole_inj_of_same_root {h₁ h₂ : Hole} (hr : h₁.root = h₂.root)
    (hv : holeToValHole h₁ = holeToValHole h₂) : h₁ = h₂ := by
  induction h₁ generalizing h₂ with
  | id i =>
    cases h₂ <;> simp_all [Hole.root, holeToValHole]
  | abs a k =>
    cases h₂ <;> simp_all [Hole.root, holeToValHole]
  | step h₁ δ₁ ih =>
    cases h₂ with
    | id _ | abs _ _ => simp [holeToValHole] at hv
    | step h₂ δ₂ =>
      simp only [holeToValHole, ValHole.step.injEq] at hv
      rw [ih (h₂ := h₂) hr hv.1, hv.2]

theorem isPrefixOf_of_toLLBCValHole {h₁ h₂ : Hole} (hr : h₁.root = h₂.root)
    (hp : (toLLBCValHole (holeToValHole h₁)).IsPrefixOf (toLLBCValHole (holeToValHole h₂))) :
    h₁.IsPrefixOf h₂ := by
  induction h₂ with
  | id _ | abs _ _ =>
    simp only [holeToValHole, toLLBCValHole, LLBC.ValHole.IsPrefixOf] at hp
    rw [holeToValHole_inj_of_same_root hr (toLLBCValHole_inj hp)]
    cases h₁ <;> simp [Hole.IsPrefixOf]
  | step h₂ δ₂ ih =>
    simp only [holeToValHole, toLLBCValHole, LLBC.ValHole.IsPrefixOf] at hp
    rcases hp with heq | hsub
    · rw [holeToValHole_inj_of_same_root hr (toLLBCValHole_inj heq)]
      exact Or.inl rfl
    · exact Or.inr (ih hr hsub)

theorem toLLBCValHole_disjoint_of_same_root {h₁ h₂ : Hole} (hr : h₁.root = h₂.root)
    (hd : h₁.Disjoint h₂) :
    (toLLBCValHole (holeToValHole h₁)).Disjoint (toLLBCValHole (holeToValHole h₂)) :=
  ⟨fun h => hd.1 (isPrefixOf_of_toLLBCValHole hr h),
   fun h => hd.2 (isPrefixOf_of_toLLBCValHole hr.symm h)⟩

theorem valContainsBorrowShrRes_eq_containsBorrowShrRes (ℓ : Loan) (v : Val) :
    valContainsBorrowShrRes ℓ v = v.containsBorrowShrRes ℓ := by
  induction v with
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp only [valContainsBorrowShrRes, Val.containsBorrowShrRes]
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
  | _ => simp_all [valContainsBorrowShrRes, Val.containsBorrowShrRes]

theorem Val.containsLoan_of_findSharedLoan? {z w : Val} {ℓ' ℓ : Loan}
    (hfind : z.findSharedLoan? ℓ' = some w) (hc : w.containsLoan ℓ = Bool.true) :
    z.containsLoan ℓ = Bool.true := by
  induction z with
  | loanShr ℓ₀ u ih =>
    simp only [Val.findSharedLoan?] at hfind
    by_cases h : ℓ₀ == ℓ'
    · simp only [h, ↓reduceIte, Option.some.injEq] at hfind; subst hfind
      simp [Val.containsLoan, hc]
    · simp only [h] at hfind; simp [Val.containsLoan, ih hfind]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hfind
    cases h₀ : v₀.findSharedLoan? ℓ' with
    | some _ => rw [h₀] at hfind; cases hfind; simp [Val.containsLoan, ih₀ h₀]
    | none => rw [h₀] at hfind; simp [Val.containsLoan, ih₁ hfind]
  | left _ _ ih | right _ _ ih =>
    simp only [Val.findSharedLoan?] at hfind
    simpa [Val.containsLoan] using ih hfind
  | borrowMut _ _ ih =>
    simp only [Val.findSharedLoan?] at hfind
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact Or.inr (ih hfind)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hfind

theorem State.findSharedLoanVal?_eq_none_of_no_loanShr {Ω : State} {ℓ : Loan}
    (henv : ∀ id w, Ω id = some w → w.containsLoanShr ℓ = Bool.false)
    (habs : ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.false) :
    Ω.findSharedLoanVal? ℓ = none := by
  dsimp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse]
  have he : List.findSome? (fun x => Val.findSharedLoan? ℓ x.2) (FiniteMap.toList Ω.env) = none := by
    rw [List.findSome?_eq_none_iff]
    rintro ⟨id, w⟩ hmem
    have hg : Ω id = some w := (LawfulFiniteMap.toList_get).mp hmem
    exact Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false (henv id w hg))
  have ha : List.findSome? (fun A => List.findSome? (fun v => Val.findSharedLoan? ℓ v) A.vals) Ω.abs = none := by
    rw [List.findSome?_eq_none_iff]
    intro A hA
    rw [List.findSome?_eq_none_iff]
    intro v hv
    have hcs := habs A hA
    simp only [RegionAbs.containsLoanShr, List.any_eq_false] at hcs
    exact Val.findSharedLoan?_eq_none_iff.mpr
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false (Bool.eq_false_iff.mpr (hcs v hv)))
  rw [he, ha]; rfl

theorem evalVal_congr_ne_loan {Ω Ω' : State} {ρ : DataEnv} {ℓ : Loan} {w : Val} {hv? : Option DataVal}
    (he : EvalValData Ω ρ w hv?) (hw : w.containsLoan ℓ = Bool.false)
    (hstep : ∀ ℓ' w', ℓ' ≠ ℓ → Ω.findSharedLoanVal? ℓ' = some w' →
      w'.containsLoan ℓ = Bool.false ∧ Ω'.findSharedLoanVal? ℓ' = some w') :
    EvalValData Ω' ρ w hv? := by
  induction he with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => exact .sym σ τ
  | symB σ τ => exact .symB σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ₀ τ => exact .loanMut ℓ₀ τ
  | ignored τ => exact .ignored τ
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hw
    exact .pair (ih₀ hw.1) (ih₁ hw.2)
  | left τ _ ih => exact .left τ (ih hw)
  | right τ _ ih => exact .right τ (ih hw)
  | borrowMut ℓ₀ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hw
    exact .borrowMut ℓ₀ (ih hw.2)
  | loanShr ℓ₀ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hw
    exact .loanShr ℓ₀ (ih hw.2)
  | @borrowShr ℓ₀ τ w₀ _ hfind _ ih =>
    simp only [Val.containsLoan, Bool.eq_false_iff, ne_eq, beq_iff_eq] at hw
    obtain ⟨hw', hfind'⟩ := hstep ℓ₀ _ (Ne.symm hw) hfind
    exact .borrowShr τ hfind' (ih hw')
  | @borrowRes ℓ₀ τ w₀ _ hfind _ ih =>
    simp only [Val.containsLoan, Bool.eq_false_iff, ne_eq, beq_iff_eq] at hw
    obtain ⟨hw', hfind'⟩ := hstep ℓ₀ _ (Ne.symm hw) hfind
    exact .borrowRes τ hfind' (ih hw')

theorem State.containsLoan_of_findSharedLoanVal? {Ω : State} {ℓ' ℓ : Loan} {w : Val}
    (hfind : Ω.findSharedLoanVal? ℓ' = some w) (hc : w.containsLoan ℓ = Bool.true) :
    Ω.containsLoan ℓ := by
  dsimp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hfind
  cases he : List.findSome? (fun x => Val.findSharedLoan? ℓ' x.2) (FiniteMap.toList Ω.env) with
  | some w' =>
    rw [he] at hfind; injection hfind with hEq; subst hEq
    obtain ⟨⟨id, v⟩, hmem, hf⟩ := List.exists_of_findSome?_eq_some he
    have hg : Ω.get? id = some v := (LawfulFiniteMap.toList_get).mp hmem
    exact Or.inl ⟨id, v, hg, Val.containsLoan_of_findSharedLoan? hf hc⟩
  | none =>
    rw [he] at hfind
    obtain ⟨A, hA, hfA⟩ := List.exists_of_findSome?_eq_some hfind
    obtain ⟨v, hv, hf⟩ := List.exists_of_findSome?_eq_some hfA
    refine Or.inr ⟨A, hA, ?_⟩
    simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
    exact Or.inl ⟨v, hv, Val.containsLoan_of_findSharedLoan? hf hc⟩

theorem Val.treeSum_fBorShrRes_zero_iff (ℓ : Loan) (v : Val) :
    v.treeSum (fBorShrRes ℓ) = 0 ↔ valContainsBorrowShrRes ℓ v = Bool.false := by
  induction v with
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    by_cases h : ℓ = ℓ' <;> simp [Val.treeSum, fBorShrRes, valContainsBorrowShrRes, h, Ne.symm]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.treeSum, valContainsBorrowShrRes, Bool.or_eq_false_iff, ih₀, ih₁]
  | borrowMut _ _ ih | loanShr _ _ ih | left _ _ ih | right _ _ ih =>
    simpa [Val.treeSum, fBorShrRes, valContainsBorrowShrRes] using ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.treeSum, fBorShrRes, valContainsBorrowShrRes]

theorem Val.treeSum_fLoanShr_zero_iff (ℓ : Loan) (v : Val) :
    v.treeSum (fLoanShr ℓ) = 0 ↔ v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | loanShr ℓ' _ ih =>
    by_cases h : ℓ = ℓ' <;>
      simp [Val.treeSum, fLoanShr, Val.containsLoanShr, Bool.or_eq_false_iff, h, Ne.symm, ih]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.treeSum, Val.containsLoanShr, Bool.or_eq_false_iff, ih₀, ih₁]
  | borrowMut _ _ ih | left _ _ ih | right _ _ ih =>
    simpa [Val.treeSum, fLoanShr, Val.containsLoanShr] using ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.treeSum, fLoanShr, Val.containsLoanShr]

theorem Val.treeSum_zero_of_containsLoan_false (ℓ : Loan) {v : Val}
    (h : v.containsLoan ℓ = Bool.false) :
    v.treeSum (fBorShrRes ℓ) = 0 ∧ v.treeSum (fLoanShr ℓ) = 0 := by
  rw [Val.treeSum_fBorShrRes_zero_iff, Val.treeSum_fLoanShr_zero_iff,
      valContainsBorrowShrRes_eq_containsBorrowShrRes]
  constructor
  · induction v <;> simp_all [Val.containsBorrowShrRes, Val.containsLoan]
  · induction v <;> simp_all [Val.containsLoanShr, Val.containsLoan]

theorem OwnIdEntry.open_raw {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {id : Ident} {v : Val} :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v ⊢
      ∃ (v_llbc : LLBC.Val) (hv : DataVal) (loc? : Option LLBC.Iris.RtLoc),
        ⌜loc? = idRtLoc? uMap bMap id ∧
         (match id with | .var _ => loc?.isSome = Bool.true | .unnamed _ => True) ∧
         (v.isBot = Bool.false → ρ.lookup? (identKey id) = some hv) ∧
         (loc? = none → valHasNoBorrowMutAndLoans v = Bool.true)⌝ ∗
        optPointsToLoc γt loc? v_llbc ∗
        OwnValLoanFrac γt L S ρ (fracs id) (loanFracs id) v v_llbc hv S_sym ∗
        (∀ (v' : Val) (v_llbc' : LLBC.Val) (hv' : DataVal) (fb' fl' : FracMap),
          ⌜(v'.isBot = Bool.false → ρ.lookup? (identKey id) = some hv') ∧
           (loc? = none → valHasNoBorrowMutAndLoans v' = Bool.true)⌝ -∗
          optPointsToLoc γt loc? v_llbc' -∗ OwnValLoanFrac γt L S ρ fb' fl' v' v_llbc' hv' S_sym -∗
          OwnIdEntry γt L S S_sym ρ uMap bMap
            (fun id' => if id' == id then fb' else fracs id')
            (fun id' => if id' == id then fl' else loanFracs id') id v') := by
  iintro Hid
  icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%v_llbc, %hv, ⟨%hvar, %hno, %hρ⟩, Hpt, Hvf⟩
  iexists v_llbc, hv, (idRtLoc? uMap bMap id)
  isplitl []; · ipureintro; exact ⟨rfl, hvar, hρ, hno⟩
  iframe Hpt Hvf
  iintro %v' %v_llbc' %hv' %fb' %fl' ⟨%hρ', %hno'⟩ Hpt' Hvf'
  iapply (OwnIdEntry_equiv id v').mpr
  iexists v_llbc', hv'
  isplitl []; · ipureintro; exact ⟨hvar, hno', hρ'⟩
  iframe Hpt'
  simp only [beq_self_eq_true, ↓reduceIte]; iexact Hvf'

theorem OwnValLoanFrac.lookup_update_acc_same {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} {f_bor f_loan : FracMap}
    {v u : Val} {v_llbc : LLBC.Val} {hv : DataVal} {vh : ValHole}
    (hlook : v.lookup vh = some u) (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      ∃ u_llbc hu fb_u fb_ctx fl_u fl_ctx,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          dataValLookup? hv vh = some hu ∧
          f_bor = FracMap.add fb_u fb_ctx ∧
          f_loan = FracMap.add fl_u fl_ctx⌝ ∗
        OwnValLoanFrac γt L S ρ fb_u fl_u u u_llbc hu S_sym ∗
        (∀ w w_llbc hw fb_w fl_w v',
          ⌜v.update vh w = some v'⌝ -∗
          OwnValLoanFrac γt L S ρ fb_w fl_w w w_llbc hw S_sym -∗
          ∃ v_llbc' hv',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
              dataValUpdate? hv vh hw = some hv'⌝ ∗
            OwnValLoanFrac γt L S ρ (FracMap.add fb_w fb_ctx) (FracMap.add fl_w fl_ctx) v' v_llbc' hv' S_sym) := by
  iintro Hv
  icases (OwnValLoanFrac.lookup_update_acc hlook hnotShr) $$ Hv with
    ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%h1, %h2, %h3, %h4, _⟩, Hu, Hcl⟩
  iexists u_llbc, hu, fb_u, fb_ctx, fl_u, fl_ctx
  isplitl []; · ipureintro; exact ⟨h1, h2, h3, h4⟩
  iframe Hu
  iintro %w %w_llbc %hw %fb_w %fl_w %v' %hupd Hw
  iapply Hcl $$ %L %S %ρ %w %w_llbc %hw %fb_w %fl_w %v'
    %⟨hupd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hw

theorem combine_bor_and_pool_shrTok {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} (L : Loan → LLBC.Loan) (S : ShrCtx) {f_pool : FracMap} {ls_pool : List Loan}
    {ℓ : Loan} {q_bor : ShrFrac} {q_target : Option ShrFrac}
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ', (f_pool ℓ').isSome = Bool.true → ℓ' ∈ ls_pool)
    (hsum : optQpAdd (f_pool ℓ) (some q_bor) = q_target) :
    optShrTok (GF := GF) γt L S ℓ (some q_bor) ∗ shrTokBag γt L S f_pool ls_pool ⊢
      optShrTok γt L S ℓ q_target ∗ shrTokBag γt L S (fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ') ls_pool := by
  iintro ⟨Hbor, Hpool⟩
  cases hfp : f_pool ℓ with
  | none =>
    simp only [hfp, optQpAdd] at hsum; subst hsum
    have hfeq : (fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ') = f_pool := by
      funext ℓ'; by_cases h : ℓ' = ℓ <;> simp [h, hfp]
    rw [hfeq]; iframe Hbor Hpool
  | some q_pool =>
    rw [hfp] at hsum; subst hsum
    have hmem : ℓ ∈ ls_pool := hcov ℓ (by simp [hfp])
    icases (shrTokBag_extract_single (GF := GF) γt L S hfp hmem hls).1 $$ Hpool with ⟨Htok₂, Hpool'⟩
    iframe Hpool'
    iapply (optShrTok_split γt L S ℓ (some q_pool) (some q_bor)).mpr
    iframe Htok₂ Hbor

theorem OwnValLoanFrac.of_loanMut {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} (L : Loan → LLBC.Loan) (S : ShrCtx) (ρ : DataEnv) (ℓ : Loan) (τ : Ty) (hv : DataVal)
    {S_sym : SymCtx} :
    ⊢@{IProp GF} OwnValLoanFrac γt L S ρ FracMap.empty FracMap.empty (.loanMut ℓ τ) (.loanMut (L ℓ) (toLLBCTy τ)) hv S_sym := by
  dsimp only [OwnValLoanFrac]; iexists toLLBCTy τ; ipureintro; exact ⟨rfl, sizeof_toLLBCTy τ, rfl, rfl⟩

theorem OwnValLoanFrac.of_borrowMut {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} {fb fl : FracMap}
    {ℓ : Loan} {v : Val} {u_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx} :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v u_llbc hv S_sym ⊢
      OwnValLoanFrac γt L S ρ fb fl (.borrowMut ℓ v) (.borrowMut (L ℓ) u_llbc) hv S_sym := by
  dsimp only [OwnValLoanFrac]; iintro H; iexists u_llbc
  isplitl []; · ipureintro; rfl
  iexact H

theorem OwnValLoanFrac.inv_borrowRes {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} {fb fl : FracMap}
    {ℓ : Loan} {τ_b : Ty} {u_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx} :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl (.borrowRes ℓ τ_b) u_llbc hv S_sym ⊢
      ∃ (q : PosFrac) (u_pl : LLBC.Val) (hv_s : DataVal),
        ⌜u_llbc = .borrowRes (L ℓ) ∧ S ℓ = some (u_pl, hv_s) ∧ hv = hv_s ∧
          fb = FracMap.single ℓ q.toShrFrac ∧ fl = FracMap.empty⌝ ∗
        optShrTok γt L S ℓ (some q.toShrFrac) := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%q, %a_pl, %u_pl, %hv_s, ⟨%hu, %hS, %hhv, %hfb, %hfl⟩, Hshr, #Haddr⟩
  iexists q, u_pl, hv_s; isplitl []; · ipureintro; exact ⟨hu, hS, hhv, hfb, hfl⟩
  dsimp only [optShrTok]; iexists a_pl, u_pl, hv_s; iframe Hshr Haddr; ipureintro; exact hS

theorem OwnIdEntry.bigSepM_frac_eq_none {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {m : Env} {ℓ : Loan}
    (hn : ∀ id w, m.get? id = some w → valContainsBorrowShrRes ℓ w = Bool.false) :
    ([∗map] id ↦ w ∈ m, OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id w) ⊢
      ⌜∀ id w, m.get? id = some w → fracs id ℓ = none⌝ ∗
        ([∗map] id ↦ w ∈ m, OwnIdEntry γt L S S_sym ρ uMap bMap fracs loanFracs id w) := by
  have hpure : ([∗map] id ↦ w ∈ m, OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id w) ⊢
      ⌜∀ id w, m.get? id = some w → fracs id ℓ = none⌝ := by
    refine (BI.forall_intro fun id =>
      (BI.forall_intro fun w =>
        (BI.forall_intro fun hg => ?_).trans BI.pure_forall.mpr).trans BI.pure_forall.mpr).trans
      BI.pure_forall.mpr
    iintro H
    icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hg).1 $$ H with ⟨Hid, _⟩
    have hnb : w.containsBorrowShrRes ℓ = Bool.false := by
      rw [← valContainsBorrowShrRes_eq_containsBorrowShrRes]; exact hn id w hg
    iapply (OwnIdEntry.frac_eq_none_of_not_containsBorrowShrRes hnb) $$ Hid
  iintro H
  icases (BI.and_intro hpure .rfl) $$ H with ⟨#Hq, H'⟩
  iframe Hq H'

theorem OwnIdEntry.bigSepM_loanFrac_eq_none {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {m : Env} {ℓ : Loan}
    (hn : ∀ id w, m.get? id = some w → w.containsLoanShr ℓ = Bool.false) :
    ([∗map] id ↦ w ∈ m, OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id w) ⊢
      ⌜∀ id w, m.get? id = some w → loanFracs id ℓ = none⌝ ∗
        ([∗map] id ↦ w ∈ m, OwnIdEntry γt L S S_sym ρ uMap bMap fracs loanFracs id w) := by
  have hpure : ([∗map] id ↦ w ∈ m, OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id w) ⊢
      ⌜∀ id w, m.get? id = some w → loanFracs id ℓ = none⌝ := by
    refine (BI.forall_intro fun id =>
      (BI.forall_intro fun w =>
        (BI.forall_intro fun hg => ?_).trans BI.pure_forall.mpr).trans BI.pure_forall.mpr).trans
      BI.pure_forall.mpr
    iintro H
    icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hg).1 $$ H with ⟨Hid, _⟩
    iapply (OwnIdEntry.loanFrac_eq_none_of_not_containsLoanShr (hn id w hg)) $$ Hid
  iintro H
  icases (BI.and_intro hpure .rfl) $$ H with ⟨#Hq, H'⟩
  iframe Hq H'

theorem foldEnvFrac_eval_none {env : Env} {fracs : Ident → FracMap} {ℓ : Loan}
    (h : ∀ id w, env.get? id = some w → fracs id ℓ = none) :
    foldEnvFrac env fracs ℓ = none := by
  dsimp only [foldEnvFrac]
  have hm : ∀ p ∈ Iris.Std.FiniteMap.toList env, fracs p.1 ℓ = none := fun ⟨id, w⟩ hmem =>
    h id w (Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF).mp hmem)
  suffices ∀ ps : List (Ident × Val), (∀ p ∈ ps, fracs p.1 ℓ = none) →
      (List.foldr (fun p acc => (fracs p.1).add acc) FracMap.empty ps) ℓ = none from
    this _ hm
  intro ps hps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldr_cons]
    have h1 := hps p List.mem_cons_self
    have h2 := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    dsimp only [FracMap.add]; rw [h1, h2]; rfl

theorem foldEnvFrac_eval_single {env : Env} (fracs : Ident → FracMap) {id : Ident} {v : Val} {ℓ : Loan}
    (hget : env.get? id = some v)
    (hother : ∀ id' w', id' ≠ id → env.get? id' = some w' → fracs id' ℓ = none) :
    foldEnvFrac env fracs ℓ = fracs id ℓ := by
  rw [foldEnvFrac_delete fracs hget]
  have hdel : foldEnvFrac (Iris.Std.delete env id) fracs ℓ = none :=
    foldEnvFrac_eval_none fun id' w' hg => by
      change Iris.Std.get? (Iris.Std.delete env id) id' = some w' at hg
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
      split at hg
      · cases hg
      · exact hother id' w' (Ne.symm ‹_›) hg
  dsimp only [FracMap.add]; rw [hdel]; cases fracs id ℓ <;> rfl

theorem foldAbsFrac_eval_none {abs : List RegionAbs} {fracs : AbsId → FracMap} {ℓ : Loan}
    (h : ∀ A ∈ abs, fracs A.absId ℓ = none) :
    foldAbsFrac abs fracs ℓ = none := by
  dsimp only [foldAbsFrac]
  induction abs with
  | nil => rfl
  | cons A As ih =>
    simp only [List.foldr_cons]
    have h1 := h A List.mem_cons_self
    have h2 := ih (fun B hB => h B (List.mem_cons_of_mem _ hB))
    dsimp only [FracMap.add]; rw [h1, h2]; rfl

theorem activateReserved_containsLoanShr_back {Ω Ω₃ Ω' : State} {h_loan h_borrow : Hole}
    {ℓ ℓ' : Loan} {τ τ_b : Ty} {v : Val}
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hborNotAbs : h_borrow.insideAbs = Bool.false) (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v))
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (henv_no : ∀ id' w', Ω' id' = some w' → w'.containsLoanShr ℓ = Bool.false)
    {id' : Ident} {w' : Val} (hget' : Ω' id' = some w') (hcs : w'.containsLoanShr ℓ' = Bool.true) :
    ℓ' ≠ ℓ ∧ ∃ id₀ w₀, Ω id₀ = some w₀ ∧ w₀.containsLoanShr ℓ' = Bool.true := by
  have hne : ℓ' ≠ ℓ := fun heq => by subst heq; rw [henv_no id' w' hget'] at hcs; cases hcs
  refine ⟨hne, ?_⟩
  have hv_no : v.containsLoanShr ℓ' = Bool.false := Val.containsLoanShr_false_of_canEndMutBor ℓ' hvalid
  obtain ⟨id_b, v_rb, v_rb₃, hr_b, hget_b, _, hvu_b₃, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hborNotAbs hbor hupd₁
  obtain ⟨id_l, v_rl₃, v_rl', hr_l, hget₃_l, _, hvu_l', rfl⟩ :=
    id_lookup_update_of_insideAbs_false hloanNotAbs hlook₃ hupd₂
  by_cases hid_l : id' = id_l
  · subst hid_l; rw [State.set_self] at hget'; cases hget'
    rcases containsLoanShr_of_val_update hvu_l' hcs with h₃ | hlm
    · by_cases heq_lb : id' = id_b
      · subst heq_lb; rw [State.set_self] at hget₃_l; cases hget₃_l
        rcases containsLoanShr_of_val_update hvu_b₃ h₃ with hb | hbm
        · exact ⟨id', v_rb, hget_b, hb⟩
        · simp [Val.containsLoanShr, hv_no] at hbm
      · rw [State.set_ne _ _ heq_lb] at hget₃_l
        exact ⟨id', v_rl₃, hget₃_l, h₃⟩
    · simp [Val.containsLoanShr] at hlm
  · rw [State.set_ne _ _ hid_l] at hget'
    by_cases hid_b : id' = id_b
    · subst hid_b; rw [State.set_self] at hget'; cases hget'
      rcases containsLoanShr_of_val_update hvu_b₃ hcs with hb | hbm
      · exact ⟨id', v_rb, hget_b, hb⟩
      · simp [Val.containsLoanShr, hv_no] at hbm
    · rw [State.set_ne _ _ hid_b] at hget'; exact ⟨id', w', hget', hcs⟩

theorem containsLoanShr_of_val_findSharedLoan? {v w : Val} {ℓ ℓ' : Loan}
    (hf : v.findSharedLoan? ℓ = some w) (hc : w.containsLoanShr ℓ' = Bool.true) :
    v.containsLoanShr ℓ' = Bool.true := by
  induction v with
  | loanShr ℓ₀ u ih =>
    simp only [Val.findSharedLoan?] at hf; split at hf
    · cases hf; simp [Val.containsLoanShr, hc]
    · simp [Val.containsLoanShr, ih hf]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases h₀ : v₀.findSharedLoan? ℓ with
    | some _ => rw [h₀] at hf; cases hf; simp [Val.containsLoanShr, ih₀ h₀]
    | none => rw [h₀] at hf; simp [Val.containsLoanShr, ih₁ hf]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.containsLoanShr] using ih (by simpa [Val.findSharedLoan?] using hf)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf

theorem containsLoanShr_of_findSharedLoanVal? {Ω : State} {w : Val} {ℓ ℓ' : Loan}
    (hf : Ω.findSharedLoanVal? ℓ = some w) (hc : w.containsLoanShr ℓ' = Bool.true) :
    Ω.containsLoanShr ℓ' := by
  simp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
  cases h₁ : (Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF) Ω.env).findSome?
      (fun (_, v) => v.findSharedLoan? ℓ) with
  | some _ =>
    rw [h₁] at hf; cases hf
    obtain ⟨⟨id, v⟩, hmem, hfv⟩ := List.exists_of_findSome?_eq_some h₁
    exact Or.inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF)).mp hmem,
      containsLoanShr_of_val_findSharedLoan? hfv hc⟩
  | none =>
    rw [h₁] at hf
    obtain ⟨A, hmemA, hfA⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨v, hmemv, hfv⟩ := List.exists_of_findSome?_eq_some hfA
    exact Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨v, hmemv, containsLoanShr_of_val_findSharedLoan? hfv hc⟩⟩

theorem ValMatchesLLBCShr.congr_shrCtx_shrOnly {L : Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ : DataEnv}
    {v : Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hshr : ∀ ℓ, v.containsLoanShr ℓ = Bool.true → S₀ ℓ = S₁ ℓ)
    (hbr : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → S₀ ℓ = S₁ ℓ)
    (h : ValMatchesLLBCShr L S₀ ρ v v_llbc hv S_sym) : ValMatchesLLBCShr L S₁ ρ v v_llbc hv S_sym := by
  induction v generalizing v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ => exact h
  | pair _ _ ih₀ ih₁ =>
    rcases h with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
    exact ⟨u₀, u₁, h₀, h₁, rfl, rfl,
      ih₀ (fun ℓ hc => hshr ℓ (by simp [Val.containsLoanShr, hc]))
          (fun ℓ hc => hbr ℓ (by simp [Val.containsBorrowShrRes, hc])) hm₀,
      ih₁ (fun ℓ hc => hshr ℓ (by simp [Val.containsLoanShr, hc]))
          (fun ℓ hc => hbr ℓ (by simp [Val.containsBorrowShrRes, hc])) hm₁⟩
  | left _ _ ih =>
    rcases h with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl, ih (fun ℓ hc => hshr ℓ (by simpa [Val.containsLoanShr] using hc))
      (fun ℓ hc => hbr ℓ (by simpa [Val.containsBorrowShrRes] using hc)) hm₀⟩
  | right _ _ ih =>
    rcases h with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl, ih (fun ℓ hc => hshr ℓ (by simpa [Val.containsLoanShr] using hc))
      (fun ℓ hc => hbr ℓ (by simpa [Val.containsBorrowShrRes] using hc)) hm₀⟩
  | borrowMut _ _ ih =>
    rcases h with ⟨u₀, rfl, hm₀⟩
    exact ⟨u₀, rfl, ih (fun ℓ hc => hshr ℓ (by simpa [Val.containsLoanShr] using hc))
      (fun ℓ hc => hbr ℓ (by simpa [Val.containsBorrowShrRes] using hc)) hm₀⟩
  | loanShr ℓ _ ih =>
    rcases h with ⟨hS₀, hm₀⟩
    exact ⟨by rw [← hshr ℓ (by simp [Val.containsLoanShr]), hS₀],
      ih (fun ℓ' hc => hshr ℓ' (by simp [Val.containsLoanShr, hc]))
         (fun ℓ' hc => hbr ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hm₀⟩
  | borrowShr ℓ _ =>
    rcases h with ⟨u_pl, rfl, hS₀⟩
    exact ⟨u_pl, rfl, by rw [← hbr ℓ (by simp [Val.containsBorrowShrRes]), hS₀]⟩
  | borrowRes ℓ _ =>
    rcases h with ⟨u_pl, rfl, hS₀⟩
    exact ⟨u_pl, rfl, by rw [← hbr ℓ (by simp [Val.containsBorrowShrRes]), hS₀]⟩

theorem RegionAbs.containsLoanShr_false_of_containsLoan_false {A : RegionAbs} {ℓ : Loan}
    (ha : A.containsLoan ℓ = Bool.false) : A.containsLoanShr ℓ = Bool.false :=
  Bool.eq_false_iff.mpr fun hcs => by
    have hc : A.containsLoan ℓ = Bool.true := by
      simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hcs
      simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
      obtain ⟨u, hu, hcu⟩ := hcs; refine Or.inl ⟨u, hu, ?_⟩; clear hu
      induction u with
      | loanShr _ _ ih =>
        simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hcu
        simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq]
        exact hcu.elim Or.inl (fun h => Or.inr (ih h))
      | borrowMut _ _ ih =>
        simp only [Val.containsLoanShr] at hcu; simp [Val.containsLoan, ih hcu]
      | pair _ _ ih₀ ih₁ =>
        simp only [Val.containsLoanShr, Bool.or_eq_true] at hcu
        simp only [Val.containsLoan, Bool.or_eq_true]
        exact hcu.elim (fun h => Or.inl (ih₀ h)) (fun h => Or.inr (ih₁ h))
      | left _ _ ih | right _ _ ih => simpa [Val.containsLoanShr, Val.containsLoan] using ih hcu
      | _ => simp [Val.containsLoanShr] at hcu
    rw [ha] at hc; cases hc

end ReorgConstructors

end LeanDev.LLBCSharp.IrisWP
