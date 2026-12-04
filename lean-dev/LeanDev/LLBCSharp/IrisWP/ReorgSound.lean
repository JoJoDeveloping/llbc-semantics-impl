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
and `ITree.Iris.wpMWith` rewriting on the ITree continuation, while preserving `State.WF`,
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
      (hnonNestedSlot : h_loan.insideAbs = Bool.true → (τ.hasBorrows && τ.flatMut) = Bool.false) :
      IsNonNested (.endMutBorrow (E := E) (R := R) (m := m) hloan hbor hnotInBor hnotInAbs hvalid
        hupd₁ hupd₂ hsize hplain_abs huniq hty hnoPending hnonNestedSlot (k := k))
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
      (huniq : h.UniqueAbsIn Ω) :
      IsNonNested (.endSharedLoan (E := E) (R := R) (m := m) hlook hnoBor hupd hfres_abs huniq (k := k))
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
      (huniq : Ω.UniqueAbsAt A.absId) :
      IsNonNested (.endAbstraction (E := E) (R := R) (m := m) hm hA hnoLoans hwaits hnoWaiter
        hrel hrelProjs hshr huniq)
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

theorem ExtSymCtxPin.empty {S_sym : SymCtx} {Ω : State} :
    ExtSymCtxPin SymCtx.empty S_sym Ω :=
  fun _ _ h => by cases h

private theorem State.abs_map_projs_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map]
    exact List.map_congr_left fun B _ => by dsimp only [Function.comp]; split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem State.abs_map_waitsOn_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.waitsOn = Ω.abs.map RegionAbs.waitsOn := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map]
    exact List.map_congr_left fun B _ => by dsimp only [Function.comp]; split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem State.containsSym_of_projBorrows {Ω : State} {A : RegionAbs} {σ : SymId}
    {τ : Ty} {R : List RegionVar} (hA : A ∈ Ω.abs) (hp : AbsProj.projBorrows σ τ R ∈ A.projs) :
    Ω.containsSym σ :=
  .inr ⟨A, hA, by
    simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨.projBorrows σ τ R, hp, by simp [AbsProj.containsSym]⟩⟩

private theorem ExtSymCtxPin.of_update {S_sym_ext S_sym S_sym' : SymCtx} {Ω Ω' : State}
    {h : Hole} {w : Val} (hpin : ExtSymCtxPin S_sym_ext S_sym Ω) (hupd : Ω.update h w = some Ω')
    (hw : ∀ σ, (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) →
      ¬ Ω.containsValsSym σ → w.containsSym σ = Bool.false)
    (hS : ∀ σ sr, S_sym_ext σ = some sr →
      (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) →
      ¬ Ω.containsValsSym σ → S_sym' σ = S_sym σ) :
    ExtSymCtxPin S_sym_ext S_sym' Ω' := by
  intro σ sr hs
  obtain ⟨⟨A, hA, τ, R, hp⟩, hnl, hnv, hss⟩ := hpin σ sr hs
  have hprojs := State.abs_map_projs_update hupd
  refine ⟨?_, ?_, ?_, (hS σ sr hs ⟨A, hA, τ, R, hp⟩ hnv).trans hss⟩
  · obtain ⟨A', hA', hp'⟩ := List.mem_map.mp (hprojs ▸ List.mem_map_of_mem (f := RegionAbs.projs) hA)
    exact ⟨A', hA', τ, R, hp' ▸ hp⟩
  · intro A' hA' p hp' hpl hpid
    obtain ⟨B, hB, hpB⟩ := List.mem_map.mp (hprojs.symm ▸ List.mem_map_of_mem (f := RegionAbs.projs) hA')
    exact hnl B hB p (hpB ▸ hp') hpl hpid
  · intro hc
    rcases EnvStateITree.containsValsSym_of_update hupd hc with hwc | hΩc
    · have hwf := hw σ ⟨A, hA, τ, R, hp⟩ hnv
      rw [hwf] at hwc; cases hwc
    · exact hnv hΩc

private theorem ExtSymCtxPin.of_update₂ {S_sym_ext S_sym S_sym' : SymCtx} {Ω Ω₁ Ω₂ : State}
    {h₁ h₂ : Hole} {w₁ w₂ : Val} (hpin : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hupd₁ : Ω.update h₁ w₁ = some Ω₁) (hupd₂ : Ω₁.update h₂ w₂ = some Ω₂)
    (hw₁ : ∀ σ, (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) →
      ¬ Ω.containsValsSym σ → w₁.containsSym σ = Bool.false)
    (hw₂ : ∀ σ, (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) →
      ¬ Ω.containsValsSym σ → w₂.containsSym σ = Bool.false)
    (hS : ∀ σ sr, S_sym_ext σ = some sr →
      (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) →
      ¬ Ω.containsValsSym σ → S_sym' σ = S_sym σ) :
    ExtSymCtxPin S_sym_ext S_sym' Ω₂ := by
  intro σ sr hs
  obtain ⟨⟨A, hA, τ, R, hp⟩, hnl, hnv, hss⟩ := hpin σ sr hs
  have hprojs₁ := State.abs_map_projs_update hupd₁
  have hprojs₂ := State.abs_map_projs_update hupd₂
  refine ⟨?_, ?_, ?_, (hS σ sr hs ⟨A, hA, τ, R, hp⟩ hnv).trans hss⟩
  · obtain ⟨A', hA', hp'⟩ := List.mem_map.mp (hprojs₂ ▸ hprojs₁ ▸ List.mem_map_of_mem (f := RegionAbs.projs) hA)
    exact ⟨A', hA', τ, R, hp' ▸ hp⟩
  · intro A' hA' p hp' hpl hpid
    obtain ⟨B, hB, hpB⟩ := List.mem_map.mp (hprojs₁.symm ▸ hprojs₂.symm ▸ List.mem_map_of_mem (f := RegionAbs.projs) hA')
    exact hnl B hB p (hpB ▸ hp') hpl hpid
  · intro hc
    rcases EnvStateITree.containsValsSym_of_update hupd₂ hc with hw₂c | hΩ₁c
    · rw [hw₂ σ ⟨A, hA, τ, R, hp⟩ hnv] at hw₂c; cases hw₂c
    · rcases EnvStateITree.containsValsSym_of_update hupd₁ hΩ₁c with hw₁c | hΩc
      · rw [hw₁ σ ⟨A, hA, τ, R, hp⟩ hnv] at hw₁c; cases hw₁c
      · exact hnv hΩc

section Invariants

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-- Whole-state ownership parameterized by `(bMap, qTargets, L_ext, S_ext, S_sym_ext)` so callers (such as
    `StmtSound` carrying `EnvMatchesBMap env bMap` and external borrow/sym pins) preserve frame and
    external correspondence across `ReorgITreeM` and `StateRelITree`. -/
def OwnStateFrameAt (γt : LLBC.ThreadId) (M : CoPset)
    (bMap : LLBCSharp.Var → Option PL.BlockId) (qTargets : FracMap)
    (L_ext : LLBCSharp.Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (Ω : State) (ρ : SemEnv Eff) (S_sym_ext : SymCtx := SymCtx.empty) : IProp GF :=
  iprop(∃ (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
      (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed)
      (fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap)
      (fracsAbsReq fracsAbsOut : AbsId → FracMap)
      (f_pool : FracMap) (ls_pool : List LLBCSharp.Loan),
    ⌜ExtSymCtxPin S_sym_ext S_sym Ω⌝ ∗
    OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ)

end Invariants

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

/-- Trivial symbolic-borrow predicate (retained for downstream compatibility now that
    `OwnValFrac (.sym σ τ)` supports arbitrary `τ`, including borrow-bearing types). -/
def valSymHasNoBorrows : Val → Bool
  | _ => Bool.true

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

/-- No-nested-reference invariant on `Ω` needed for abstraction updates and release. -/
def StateNoNestedRef (Ω : State) : Prop :=
  (∀ id v, Ω id = some v → valSymHasNoBorrows v = Bool.true) ∧
  (∀ A ∈ Ω.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)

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

/-- Combined pure reorganization invariant on `(Ω, ρ)`. -/
structure ReorgWF {Eff : LeanDev.ITree.Effect} (Ω : State) (ρ : SemEnv Eff) : Prop where
  wf : PartialStateWF Ω
  uniqueLoanShr : Ω.UniqueLoanShr
  loanShrClean : Ω.LoanShrClean
  envBorrowsHaveLoan : Ω.EnvBorrowsHaveLoan
  sharedLoansBorrowsHaveLoan : Ω.SharedLoansBorrowsHaveLoan
  symWT : StateSymWT Ω ρ
  noNestedRef : StateNoNestedRef Ω
  projWF : StateProjWF Ω
  noPendingProjs : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false
  noWaitsOn : ∀ A ∈ Ω.abs, A.waitsOn = []

theorem ReorgWF.noPendingProjs_of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω')
    (hnp : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false) :
    ∀ A ∈ Ω'.abs, ∀ p ∈ A.projs, p.isPending = Bool.false := by
  intro A hA
  obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (State.abs_map_projs_update hupd ▸ List.mem_map_of_mem hA)
  rw [← hpeq]; exact hnp A₀ hA₀

theorem ReorgWF.noWaitsOn_of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω')
    (hnw : ∀ A ∈ Ω.abs, A.waitsOn = []) :
    ∀ A ∈ Ω'.abs, A.waitsOn = [] := by
  intro A hA
  obtain ⟨A₀, hA₀, hweq⟩ := List.mem_map.mp (State.abs_map_waitsOn_update hupd ▸ List.mem_map_of_mem hA)
  rw [← hweq]; exact hnw A₀ hA₀

theorem ReorgWF.noPendingBorrows_of_noPendingProjs {Eff : LeanDev.ITree.Effect}
    {Ω : State} {ρ : SemEnv Eff} (hwf : ReorgWF Ω ρ) (ℓ : Loan) :
    ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, ¬ (p.isPendingProjBorrows = Bool.true ∧ p.containsLoan ℓ = Bool.true) :=
  fun B hB p hp h => by
    have := hwf.noPendingProjs B hB p hp
    simp [AbsProj.isPending, h.1] at this

theorem ReorgWF.noWaiter_of_noWaitsOn {Eff : LeanDev.ITree.Effect}
    {Ω : State} {ρ : SemEnv Eff} (hwf : ReorgWF Ω ρ) (aid : AbsId) :
    ∀ C ∈ Ω.abs, aid ∉ C.waitsOn :=
  fun C hC hm => by rw [hwf.noWaitsOn C hC] at hm; cases hm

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

theorem valSymHasNoBorrows_of_lookup {v u : Val} {vh : ValHole}
    (_hv : valSymHasNoBorrows v = Bool.true) (_hlook : v.lookup vh = some u) :
    valSymHasNoBorrows u = Bool.true := rfl

theorem valSymHasNoBorrows_of_update {v w v' : Val} {vh : ValHole}
    (_hv : valSymHasNoBorrows v = Bool.true) (_hw : valSymHasNoBorrows w = Bool.true)
    (_hupd : v.update vh w = some v') :
    valSymHasNoBorrows v' = Bool.true := rfl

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

theorem absBorrowMutPayloadOK_substLoan {v : Val} (ℓ_new ℓ_old : Loan) :
    absBorrowMutPayloadOK (v.substLoan ℓ_new ℓ_old) = absBorrowMutPayloadOK v := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | ignored _ | sym _ _ | symB _ _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowMut _ _ _ =>
    simp [Val.substLoan, absBorrowMutPayloadOK]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, absBorrowMutPayloadOK] using ih
  | pair _ _ ih₀ ih₁ =>
    simp [Val.substLoan, absBorrowMutPayloadOK, ih₀, ih₁]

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

theorem StateNoNestedRef.lookup_valSym {Ω : State} {h : Hole} {u : Val}
    (hnn : StateNoNestedRef Ω) (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u) :
    valSymHasNoBorrows u = Bool.true := by
  rw [State.lookup_eq_root_valLookup] at hlook
  cases hr : h.root with
  | abs a idx =>
    have htrue := insideAbs_true_of_root_abs hr
    rw [hna] at htrue; cases htrue
  | id id =>
    simp only [Hole.ofRoot, hr, State.lookup] at hlook
    cases hid : Ω id with
    | none => rw [hid] at hlook; cases hlook
    | some v_r =>
      rw [hid, Option.bind_some] at hlook
      exact valSymHasNoBorrows_of_lookup (hnn.1 id v_r hid) hlook

theorem StateNoNestedRef.lookup_abs {Ω : State} {h : Hole} {u : Val}
    (hnn : StateNoNestedRef Ω) (hia : h.insideAbs = Bool.true) (hlook : Ω.lookup h = some u) :
    absValNoNestedRef u = Bool.true := by
  rw [State.lookup_eq_root_valLookup] at hlook
  cases hr : h.root with
  | id id =>
    have hfalse := insideAbs_false_of_root_id hr
    rw [hia] at hfalse; cases hfalse
  | abs absId idx =>
    simp only [Hole.ofRoot, hr, State.lookup] at hlook
    cases hfind : Ω.findAbs? absId with
    | none => rw [hfind] at hlook; cases hlook
    | some A =>
      rw [hfind] at hlook; dsimp only at hlook
      cases hget : A.vals[idx]? with
      | none => rw [hget] at hlook; cases hlook
      | some v_r =>
        rw [hget, Option.bind_some] at hlook
        exact absValNoNestedRef_of_lookup (hnn.2 A (List.mem_of_find?_eq_some hfind) v_r (List.mem_of_getElem? hget)) hlook

theorem StateNoNestedRef.update {Ω Ω' : State} {h : Hole} {w : Val}
    (hall : Ω.AllUniqueAbs) (hnn : StateNoNestedRef Ω)
    (hw_env : h.insideAbs = Bool.false → valSymHasNoBorrows w = Bool.true)
    (hw_abs : h.insideAbs = Bool.true → absValNoNestedRef w = Bool.true ∧
      ∀ u, Ω.lookup h = some u → absBorrowMutPayloadOK u = Bool.true → absBorrowMutPayloadOK w = Bool.true)
    (hupd : Ω.update h w = some Ω') :
    StateNoNestedRef Ω' := by
  rcases State.update_eq_root_cases hupd with
    ⟨id, rfl, _, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
  · refine ⟨fun id' u' hg => ?_, hnn.2⟩
    by_cases hid : id' = id
    · subst hid; rw [State.set_self] at hg; cases hg; exact hw_env rfl
    · rw [State.set_ne _ _ hid] at hg; exact hnn.1 id' u' hg
  · cases hr : h.root with
    | id id =>
      simp only [Hole.ofRoot, hr, State.lookup, State.update, Option.some.injEq] at hlook_r hrupd
      subst hrupd
      refine ⟨fun id' u' hg => ?_, hnn.2⟩
      by_cases hid : id' = id
      · subst hid; rw [State.set_self] at hg; cases hg
        exact valSymHasNoBorrows_of_update (hnn.1 id' v_r hlook_r) (hw_env (insideAbs_false_of_root_id hr)) hv_upd
      · rw [State.set_ne _ _ hid] at hg; exact hnn.1 id' u' hg
    | abs absId idx =>
      simp only [Hole.ofRoot, hr, State.lookup] at hlook_r
      simp only [Hole.ofRoot, hr, State.update] at hrupd
      cases hfind : Ω.findAbs? absId with
      | none => rw [hfind] at hlook_r; cases hlook_r
      | some A =>
        rw [hfind] at hlook_r hrupd; dsimp only at hlook_r
        by_cases hlt : idx < A.vals.length
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd; subst hrupd
          refine ⟨hnn.1, fun A' hA' w' hw' => ?_⟩
          simp only [State.updateAbsVals, List.mem_map] at hA'
          obtain ⟨B, hB, rfl⟩ := hA'
          by_cases hBeq : B.absId == absId
          · have hAeq : B = A := abs_eq_of_nodup_absId hall hB (List.mem_of_find?_eq_some hfind)
              ((eq_of_beq hBeq).trans (eq_of_beq (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hfind)).symm)
            subst hAeq
            simp only [hBeq, ↓reduceIte] at hw'
            rcases List.mem_or_eq_of_mem_set hw' with hw_old | rfl
            · exact hnn.2 B hB w' hw_old
            · obtain ⟨hwa, hwbor⟩ := hw_abs (insideAbs_true_of_root_abs hr)
              exact absValNoNestedRef_of_update (hnn.2 B hB v_r (List.mem_of_getElem? hlook_r)) hwa
                (fun u hl => hwbor u (by
                  rw [State.lookup_eq_root_valLookup]; simp [Hole.ofRoot, hr, State.lookup, hfind, hlook_r, hl])) hv_upd
          · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hw'
            exact hnn.2 B hB w' hw'
        · simp [hlt] at hrupd

private theorem BindShrReleasesITree.findSharedLoanVal?_of_mem {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_rem : State} {shrPairs : List (Unnamed × Loan × Ty)} {k k_shr : ContITree E R}
    (hshr : BindShrReleasesITree Ω_rem shrPairs k k_shr)
    {q : Unnamed × Loan × Ty} (hq : q ∈ shrPairs) :
    ∃ w, Ω_rem.findSharedLoanVal? q.2.1 = some w := by
  induction hshr with
  | nil _ => cases hq
  | cons he _ ih =>
    rcases List.mem_cons.mp hq with rfl | hm
    · cases he with | borrowShr _ hfind _ => exact ⟨_, hfind⟩
    · exact ih hm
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

private theorem Val.mkSym_noStackedLoanShr (σ : SymId) (τ : Ty) :
    (Val.mkSym σ τ).noStackedLoanShr = Bool.true := by
  unfold Val.mkSym; split <;> rfl

private theorem Val.mkSym_isEnvVal (σ : SymId) (τ : Ty) :
    (Val.mkSym σ τ).isEnvVal = Bool.true := by
  unfold Val.mkSym; split <;> rfl

private theorem Val.mkSym_outerLoanShr?_isNone (σ : SymId) (τ : Ty) :
    (Val.mkSym σ τ).outerLoanShr?.isNone = Bool.true := by
  unfold Val.mkSym; split <;> rfl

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
  | endSharedLoan hlook _ hupd _ huniq =>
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

theorem ReorgWF.step_stateWF_loanShr {Eff : LeanDev.ITree.Effect} {R : Type} {m : SymMode}
    {Ω Ω' : State} {ρ : SemEnv Eff} {k e : ContITree Eff R}
    (hwf : ReorgWF Ω ρ) {hreorg : ReorgITreeM m Ω Ω' k e} (hnn : hreorg.IsNonNested) :
    PartialStateWF Ω' ∧ Ω'.UniqueLoanShr ∧ Ω'.LoanShrClean ∧
      Ω'.EnvBorrowsHaveLoan ∧ Ω'.SharedLoansBorrowsHaveLoan := by
  have h1 := ReorgITreeM.preserves_partialWF hwf.wf hnn
  obtain ⟨_, h2, h3⟩ := hreorg.preserves_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨h4, h5⟩ := hreorg.preserves_borrowsHaveLoan hwf.uniqueLoanShr
    hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  exact ⟨h1, h2, h3, h4, h5⟩

theorem StateSymWT.congr_env_nonSym {Eff : LeanDev.ITree.Effect} {Ω : State} {ρ ρ' : SemEnv Eff}
    (hwt : StateSymWT Ω ρ) (hρ : ∀ σ, ρ'.getVar (.sym σ) = ρ.getVar (.sym σ)) :
    StateSymWT Ω ρ' := fun σ τ hc => by
  rw [hρ σ]; exact hwt σ τ hc

theorem ReorgWF.preserves_endSharedReservedBorrow {Eff : LeanDev.ITree.Effect}
    {Ω Ω' : State} {ρ : SemEnv Eff}
    {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
    (hwf : ReorgWF Ω ρ)
    (hlook : Ω.lookup h = some v) (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v')) (hupd : Ω.update h (.bot v.ty) = some Ω') :
    ReorgWF Ω' ρ := by
  have hreorg : ReorgITreeM (E := Eff) .llbcSharp Ω Ω' (fun _ => LeanDev.ITree.ITree.ret ())
      (fun _ => LeanDev.ITree.ITree.ret ()) :=
    .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.step_stateWF_loanShr (hreorg := hreorg)
    (.endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd)
  refine ⟨h1, h2, h3, h4, h5, fun σ τ hc => ?_, ?_,
    hwf.projWF.preserves_endSharedReservedBorrow hwf.wf.allUniqueAbs hlook hv hnotInAbs hupd,
    ReorgWF.noPendingProjs_of_update hupd hwf.noPendingProjs,
    ReorgWF.noWaitsOn_of_update hupd hwf.noWaitsOn⟩
  · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with h₀ | hbot
    · exact hwf.symWT σ τ h₀
    · simp [valContainsSymWithTy] at hbot
  · exact hwf.noNestedRef.update hwf.wf.allUniqueAbs
      (fun _ => rfl) (fun hia => by rw [hnotInAbs] at hia; cases hia) hupd

theorem ReorgWF.preserves_activateReserved {Eff : LeanDev.ITree.Effect}
    {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {ρ : SemEnv Eff}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hwf : ReorgWF Ω ρ)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
    (hclear₂ : Ω₁.update h_loan v = some Ω₂) (hnoLoan : Ω₂.FreshLoan ℓ)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hsize : v.sizeof = τ.sizeof) (hty : EqUpToRegions (stateValTy Ω v) τ) :
    ReorgWF Ω' ρ := by
  have hreorg : ReorgITreeM (E := Eff) .llbcSharp Ω Ω' (fun _ => LeanDev.ITree.ITree.ret ())
      (fun _ => LeanDev.ITree.ITree.ret ()) :=
    .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.step_stateWF_loanShr (hreorg := hreorg)
    (.activateReserved hloan hbor hloanNotAbs hborNotAbs
      hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty)
  have hall₃ : Ω₃.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₁]; exact hwf.wf.allUniqueAbs
  refine ⟨h1, h2, h3, h4, h5, fun σ τ' hc => ?_, ?_,
    hwf.projWF.preserves_activateReserved hwf.wf.allUniqueAbs hloan hbor hloanNotAbs hborNotAbs hvalid hupd₁ hupd₂,
    ReorgWF.noPendingProjs_of_update hupd₂ (ReorgWF.noPendingProjs_of_update hupd₁ hwf.noPendingProjs),
    ReorgWF.noWaitsOn_of_update hupd₂ (ReorgWF.noWaitsOn_of_update hupd₁ hwf.noWaitsOn)⟩
  · rcases stateContainsSymWithTy_of_update hall₃ hupd₂ hc with hc₃ | hlm
    · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd₁ hc₃ with h₀ | hbm
      · exact hwf.symWT σ τ' h₀
      · exact hwf.symWT σ τ' (stateContainsSymWithTy_of_lookup hloan (by simpa [valContainsSymWithTy] using hbm))
    · simp [valContainsSymWithTy] at hlm
  · have hnn₃ : StateNoNestedRef Ω₃ :=
      hwf.noNestedRef.update hwf.wf.allUniqueAbs (fun _ => rfl)
        (fun hia => by rw [hborNotAbs] at hia; cases hia) hupd₁
    exact hnn₃.update hall₃ (fun _ => rfl) (fun hia => by rw [hloanNotAbs] at hia; cases hia) hupd₂

theorem ReorgWF.preserves_endMutBorrow {Eff : LeanDev.ITree.Effect}
    {Ω Ω₁ Ω' : State} {ρ ρ' : SemEnv Eff}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hwf : ReorgWF Ω ρ)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq : h_loan.UniqueAbsIn Ω)
    (hty : EqUpToRegions (stateValTy Ω v) τ)
    (hnonNestedSlot : h_loan.insideAbs = Bool.true → (τ.hasBorrows && τ.flatMut) = Bool.false)
    (hρ : ∀ σ, ρ'.getVar (.sym σ) = ρ.getVar (.sym σ)) :
    ReorgWF Ω' ρ' := by
  let k : ContITree Eff Unit := fun _ => LeanDev.ITree.ITree.ret ()
  have hnoPend := hwf.noPendingBorrows_of_noPendingProjs ℓ
  have hreorg : ReorgITreeM (E := Eff) .llbcSharp Ω Ω' k (applyReorgEndMutITree Ω h_loan h_borrow k) :=
    .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty hnoPend hnonNestedSlot
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.step_stateWF_loanShr (hreorg := hreorg)
    (.endMutBorrow hloan hbor hnotInBor hnotInAbs
      hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty hnoPend hnonNestedSlot)
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₁]; exact hwf.wf.allUniqueAbs
  refine ⟨h1, h2, h3, h4, h5, StateSymWT.congr_env_nonSym (fun σ τ' hc => ?_) hρ, ?_,
    hwf.projWF.preserves_endMutBorrow hwf.wf.allUniqueAbs hloan hbor hnotInAbs hvalid hupd₁ hupd₂ hplain_abs,
    ReorgWF.noPendingProjs_of_update hupd₂ (ReorgWF.noPendingProjs_of_update hupd₁ hwf.noPendingProjs),
    ReorgWF.noWaitsOn_of_update hupd₂ (ReorgWF.noWaitsOn_of_update hupd₁ hwf.noWaitsOn)⟩
  · rcases stateContainsSymWithTy_of_update hall₁ hupd₂ hc with hc₁ | hv'
    · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd₁ hc₁ with h₀ | hbot
      · exact hwf.symWT σ τ' h₀
      · simp [valContainsSymWithTy] at hbot
    · exact hwf.symWT σ τ' (stateContainsSymWithTy_of_lookup hbor (by simpa [valContainsSymWithTy] using hv'))
  · have hnn₁ : StateNoNestedRef Ω₁ :=
      hwf.noNestedRef.update hwf.wf.allUniqueAbs
        (fun _ => rfl) (fun hia => by rw [hnotInAbs] at hia; cases hia) hupd₁
    refine hnn₁.update hall₁ (fun _ => rfl) (fun hia => ?_) hupd₂
    obtain ⟨hv_pl, _⟩ := Val.hasPlainTy_iff.mp (hplain_abs hia)
    exact ⟨absValNoNestedRef_of_isPlainVal hv_pl, fun _ _ _ => absBorrowMutPayloadOK_of_isPlainVal hv_pl⟩

theorem ReorgWF.preserves_expandPair {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {Ω Ω' : State} {ρ : SemEnv Eff}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {hv₀ hv₁ : DataVal}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hwt₀ : DataValHasTy hv₀ (eraseTyData τ₀))
    (hwt₁ : DataValHasTy hv₁ (eraseTyData τ₁)) :
    ReorgWF Ω' ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁) := by
  let k : ContITree Eff Unit := fun _ => LeanDev.ITree.ITree.ret ()
  have hreorg : ReorgITreeM (E := Eff) m Ω Ω' k (applyReorgExpandPairITree Ω h σ₀ σ₁ k) :=
    .expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.step_stateWF_loanShr (hreorg := hreorg)
    (.expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq)
  refine ⟨h1, h2, h3, h4, h5, fun σ' τ' hc => ?_, ?_,
    hwf.projWF.preserves_expandPair hwf.wf.allUniqueAbs hlook hfresh₀ hfresh₁ hupd,
    ReorgWF.noPendingProjs_of_update hupd hwf.noPendingProjs,
    ReorgWF.noWaitsOn_of_update hupd hwf.noWaitsOn⟩
  · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with hold | hnew
    · have hcs : Ω.containsSym σ' := by
        rcases hold with ⟨id, u, hg, hu⟩ | ⟨A, hA, u, hu, hu'⟩
        · exact Or.inl ⟨id, u, hg, containsSym_of_valContainsSymWithTy hu⟩
        · exact Or.inr ⟨A, hA, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact Or.inl ⟨u, hu, containsSym_of_valContainsSymWithTy hu'⟩⟩
      have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (he ▸ hcs)
      have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (he ▸ hcs)
      simp only [SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set]
      have hk₁ : VarKey.sym σ' ≠ VarKey.sym σ₁ := fun he => hne₁ (VarKey.sym.inj he)
      have hk₀ : VarKey.sym σ' ≠ VarKey.sym σ₀ := fun he => hne₀ (VarKey.sym.inj he)
      simp [hk₁, hk₀]
      exact hwf.symWT σ' τ' hold
    · simp only [valContainsSymWithTy, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hnew
      rcases hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hk₀₁ : VarKey.sym σ₀ ≠ VarKey.sym σ₁ := fun he => hne (VarKey.sym.inj he)
        exact ⟨hv₀, by simp [SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set, hk₀₁], hwt₀⟩
      · exact ⟨hv₁, by simp [SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set], hwt₁⟩
  · exact hwf.noNestedRef.update hwf.wf.allUniqueAbs (fun _ => rfl) (fun _ => ⟨rfl, fun _ _ _ => rfl⟩) hupd

theorem ReorgWF.preserves_expandSymPair {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {Ω Ω₁ : State} {ρ ρ_out : SemEnv Eff}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.symB σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true)
    (hρ_old : ∀ σ', Ω.containsSym σ' → ρ_out.getVar (.sym σ') = ρ.getVar (.sym σ'))
    (hρ₀ : ∃ hv₀, ρ_out.getVar (.sym σ₀) = some hv₀ ∧ DataValHasTy hv₀ (eraseTyData τ₀))
    (hρ₁ : ∃ hv₁, ρ_out.getVar (.sym σ₁) = some hv₁ ∧ DataValHasTy hv₁ (eraseTyData τ₁)) :
    ReorgWF (Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁) ρ_out := by
  let Ω' := Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁
  let k : ContITree Eff Unit := fun _ => LeanDev.ITree.ITree.ret ()
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.step_stateWF_loanShr
    (.expandSymPair (k := k) hm hlook hfresh₀ hfresh₁ hne hupd huniq habsShr)
  refine ⟨h1, h2, h3, h4, h5, fun σ' τ' hc => ?_, ?_,
    hwf.projWF.preserves_expandSymPair hwf.wf.allUniqueAbs hwf.wf.uniqueSym hlook hfresh₀ hfresh₁ hne hupd huniq,
    fun A' hA' q hq => by
      dsimp only [Ω', State.expandSymPairProjs] at hA'
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hq
      have hnpA := ReorgWF.noPendingProjs_of_update hupd hwf.noPendingProjs A hA p hp
      cases p with
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hnpA
      | projBorrows _ _ _ =>
        simp only [AbsProj.expandSymPair, List.mem_singleton] at hqp; subst hqp; rfl
      | projLoans s t R =>
        cases t with
        | pair a b =>
          dsimp only [AbsProj.expandSymPair] at hqp
          split at hqp
          · rcases List.mem_append.mp hqp with h0 | h1
            · split at h0 <;> simp at h0; subst h0; rfl
            · split at h1 <;> simp at h1; subst h1; rfl
          · simp at hqp; subst hqp; rfl
        | _ => simp only [AbsProj.expandSymPair, List.mem_singleton] at hqp; subst hqp; rfl,
    fun A' hA' => by
      dsimp only [Ω', State.expandSymPairProjs] at hA'
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      exact ReorgWF.noWaitsOn_of_update hupd hwf.noWaitsOn A hA⟩
  · have hc₁ : stateContainsSymWithTy Ω₁ σ' τ' := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', v, hv, hcv⟩
      · exact .inl ⟨id, v, hg, hv⟩
      · dsimp only [Ω', State.expandSymPairProjs] at hB'
        rw [List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        exact .inr ⟨B, hB, v, hv, hcv⟩
    rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc₁ with hold | hnew
    · have hcs : Ω.containsSym σ' := by
        rcases hold with ⟨id, u, hg, hu⟩ | ⟨A, hA, u, hu, hu'⟩
        · exact Or.inl ⟨id, u, hg, containsSym_of_valContainsSymWithTy hu⟩
        · exact Or.inr ⟨A, hA, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact Or.inl ⟨u, hu, containsSym_of_valContainsSymWithTy hu'⟩⟩
      obtain ⟨hv, hget, hty⟩ := hwf.symWT σ' τ' hold
      exact ⟨hv, (hρ_old σ' hcs).trans hget, hty⟩
    · simp only [valContainsSymWithTy, Bool.or_eq_true] at hnew
      have hmk : ∀ (s₀ : SymId) (t₀ : Ty),
          valContainsSymWithTy (Val.mkSym s₀ t₀) σ' τ' = Bool.true → σ' = s₀ ∧ τ' = t₀ := by
        intro s₀ t₀ hcm
        cases hb : t₀.hasBorrows <;> simp [Val.mkSym, hb, valContainsSymWithTy] at hcm <;>
          exact ⟨hcm.1.symm, hcm.2.symm⟩
      rcases hnew with hm₀ | hm₁
      · obtain ⟨rfl, rfl⟩ := hmk σ₀ τ₀ hm₀; exact hρ₀
      · obtain ⟨rfl, rfl⟩ := hmk σ₁ τ₁ hm₁; exact hρ₁
  · have hnn₁ : StateNoNestedRef Ω₁ := by
      refine hwf.noNestedRef.update hwf.wf.allUniqueAbs (fun _ => rfl) (fun _ => ⟨?_, ?_⟩) hupd
      · have hmk_nn : ∀ s₀ t₀, absValNoNestedRef (Val.mkSym s₀ t₀) = Bool.true := fun s₀ t₀ => by
          cases hb : t₀.hasBorrows <;> simp [Val.mkSym, hb, absValNoNestedRef]
        simp [absValNoNestedRef, hmk_nn]
      · intro u hu hok; rw [hlook] at hu; cases hu; simp [absBorrowMutPayloadOK] at hok
    exact ⟨fun id v hg => hnn₁.1 id v hg, fun A' hA' w hw => by
      dsimp only [Ω', State.expandSymPairProjs] at hA'
      rw [List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      exact hnn₁.2 A hA w hw⟩

theorem ReorgWF.preserves_expandSymRefMut {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {Ω Ω₁ : State} {ρ ρ_out : SemEnv Eff}
    {h : Hole} {ownerId : AbsId} {A_owner : RegionAbs}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {R_reg : List RegionVar}
    {pre suf : List AbsProj}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
    (hnoBor : τ₀.hasBorrows = Bool.false)
    (hfreshLoan : Ω.FreshLoan ℓ) (hfresh₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowMut ℓ (.sym σ₀ τ₀)) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (howner : Ω₁.findAbs? ownerId = some A_owner)
    (huniqOwner : Ω₁.UniqueAbsAt ownerId)
    (hprojs : A_owner.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf)
    (hmemReg : r ∈ R_reg)
    (hnoOther : ∀ B ∈ Ω₁.abs, ∀ p ∈ (if B.absId == ownerId then pre ++ suf else B.projs),
      ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ))
    (hnotAbs : h.insideAbs = Bool.false)
    (hρ_old : ∀ σ', Ω.containsSym σ' → ρ_out.getVar (.sym σ') = ρ.getVar (.sym σ'))
    (hρ₀ : ∃ hv₀, ρ_out.getVar (.sym σ₀) = some hv₀ ∧ DataValHasTy hv₀ (eraseTyData τ₀)) :
    ReorgWF (Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)) ρ_out := by
  let Ω' := Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)
  let k : ContITree Eff Unit := fun _ => LeanDev.ITree.ITree.ret ()
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.step_stateWF_loanShr
    (.expandSymRefMut (k := k) hm hlook hnoBor hfreshLoan hfresh₀ hupd huniq howner huniqOwner hprojs hmemReg hnoOther hnotAbs)
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hwf.wf.allUniqueAbs
  refine ⟨h1, h2, h3, h4, h5, fun σ' τ' hc => ?_, ?_,
    hwf.projWF.preserves_expandSymRefMut hwf.wf.allUniqueAbs hwf.wf.uniqueSym hlook hnoBor
      hfreshLoan hfresh₀ hupd huniq howner hprojs,
    fun A' hA' q hq => by
      dsimp only [Ω', State.updateAbs] at hA'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
      by_cases heq : B.absId == ownerId
      · have hB_eq : B = A_owner := abs_eq_of_nodup_absId hall₁ hB (List.mem_of_find?_eq_some howner)
          ((beq_iff_eq.mp heq).trans
            (beq_iff_eq.mp (List.find?_some (p := fun (C : RegionAbs) => C.absId == ownerId) howner)).symm)
        subst B
        simp only [heq, ↓reduceIte] at hq
        have hmem_orig : q ∈ A_owner.projs := by
          rw [hprojs]; rcases List.mem_append.mp hq with h1 | h1 <;> simp [h1]
        exact ReorgWF.noPendingProjs_of_update hupd hwf.noPendingProjs A_owner hB q hmem_orig
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hq
        exact ReorgWF.noPendingProjs_of_update hupd hwf.noPendingProjs B hB q hq,
    fun A' hA' => by
      dsimp only [Ω', State.updateAbs] at hA'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
      have hnw := ReorgWF.noWaitsOn_of_update hupd hwf.noWaitsOn B hB
      by_cases heq : B.absId == ownerId <;> simp [heq, hnw]⟩
  · have hc₁ : stateContainsSymWithTy Ω₁ σ' τ' := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', v, hv, hcv⟩
      · exact .inl ⟨id, v, hg, hv⟩
      · dsimp only [Ω', State.updateAbs] at hB'
        rw [List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases heq : B.absId == ownerId
        · have hB_eq : B = A_owner := abs_eq_of_nodup_absId hall₁ hB (List.mem_of_find?_eq_some howner)
            ((beq_iff_eq.mp heq).trans
              (beq_iff_eq.mp (List.find?_some (p := fun (C : RegionAbs) => C.absId == ownerId) howner)).symm)
          subst B
          simp only [heq, ↓reduceIte, List.mem_append, List.mem_singleton] at hv
          rcases hv with hvb | rfl
          · exact .inr ⟨A_owner, hB, v, hvb, hcv⟩
          · simp [valContainsSymWithTy] at hcv
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hv
          exact .inr ⟨B, hB, v, hv, hcv⟩
    rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc₁ with hold | hnew
    · have hcs : Ω.containsSym σ' := by
        rcases hold with ⟨id, u, hg, hu⟩ | ⟨A, hA, u, hu, hu'⟩
        · exact Or.inl ⟨id, u, hg, containsSym_of_valContainsSymWithTy hu⟩
        · exact Or.inr ⟨A, hA, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact Or.inl ⟨u, hu, containsSym_of_valContainsSymWithTy hu'⟩⟩
      obtain ⟨hv, hget, hty⟩ := hwf.symWT σ' τ' hold
      exact ⟨hv, (hρ_old σ' hcs).trans hget, hty⟩
    · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hnew
      rcases hnew with ⟨rfl, rfl⟩
      exact hρ₀
  · have hnn₁ : StateNoNestedRef Ω₁ := by
      refine hwf.noNestedRef.update hwf.wf.allUniqueAbs (fun _ => rfl) (fun _ => ⟨?_, ?_⟩) hupd
      · simp [absValNoNestedRef, absBorrowMutPayloadOK]
      · intro u hu hok; rw [hlook] at hu; cases hu; simp [absBorrowMutPayloadOK] at hok
    refine ⟨fun id v hg => hnn₁.1 id v hg, fun A' hA' w hw => ?_⟩
    dsimp only [Ω', State.updateAbs] at hA'
    rw [List.mem_map] at hA'
    obtain ⟨B, hB, rfl⟩ := hA'
    by_cases heq : B.absId == ownerId
    · have hB_eq : B = A_owner := abs_eq_of_nodup_absId hall₁ hB (List.mem_of_find?_eq_some howner)
        ((beq_iff_eq.mp heq).trans
          (beq_iff_eq.mp (List.find?_some (p := fun (C : RegionAbs) => C.absId == ownerId) howner)).symm)
      subst B
      simp only [heq, ↓reduceIte, List.mem_append, List.mem_singleton] at hw
      rcases hw with hwb | rfl
      · exact hnn₁.2 A_owner hB w hwb
      · rfl
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hw
      exact hnn₁.2 B hB w hw

theorem ReorgWF.preserves_expandSymRef {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {Ω Ω₁ : State} {ρ ρ_out : SemEnv Eff}
    {h : Hole} {ownerId : AbsId} {A_owner : RegionAbs}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hflat : τ₀.flatMut = Bool.true)
    (hnoMut : τ₀.hasMutBorrowsIn τ₀.allRegions = Bool.false)
    (hfreshLoan : Ω.FreshLoan ℓ) (hfresh₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (howner : Ω₁.findAbs? ownerId = some A_owner)
    (huniqOwner : Ω₁.UniqueAbsAt ownerId)
    (hhasOwn : (A_owner.projs.any fun p => p.isProjLoans && (p.symId == σ) && (r ∈ p.regions)) = Bool.true)
    (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true)
    (hρ_old : ∀ σ', Ω.containsSym σ' → ρ_out.getVar (.sym σ') = ρ.getVar (.sym σ'))
    (hρ₀ : ∃ hv₀, ρ_out.getVar (.sym σ₀) = some hv₀ ∧ DataValHasTy hv₀ (eraseTyData τ₀)) :
    ReorgWF (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀) ρ_out := by
  let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
  let k : ContITree Eff Unit := fun _ => LeanDev.ITree.ITree.ret ()
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.step_stateWF_loanShr
    (.expandSymRef (k := k) hm hlook hflat hnoMut hfreshLoan hfresh₀ hupd huniq howner huniqOwner hhasOwn habsShr)
  refine ⟨h1, h2, h3, h4, h5, fun σ' τ' hc => ?_, ?_,
    hwf.projWF.preserves_expandSymRef hwf.wf.allUniqueAbs hwf.wf.uniqueSym hlook hflat hnoMut
      hfreshLoan hfresh₀ hupd huniq howner,
    fun A' hA' q hq => by
      dsimp only [Ω', State.expandSymRefProjs] at hA'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
      have hq_exp : q ∈ (B.expandSymRef σ σ₀ r τ₀).projs := by split at hq <;> exact hq
      obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hq_exp
      have hnpB := ReorgWF.noPendingProjs_of_update hupd hwf.noPendingProjs B hB p hp
      cases p with
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hnpB
      | projBorrows _ _ _ =>
        simp only [AbsProj.expandSymRef, List.mem_singleton] at hqp; subst hqp; rfl
      | projLoans s t R =>
        cases t with
        | ref r' t' =>
          dsimp only [AbsProj.expandSymRef] at hqp
          split at hqp
          · split at hqp <;> simp at hqp; subst hqp; rfl
          · simp only [List.mem_singleton] at hqp; subst hqp; rfl
        | _ => simp only [AbsProj.expandSymRef, List.mem_singleton] at hqp; subst hqp; rfl,
    fun A' hA' => by
      dsimp only [Ω', State.expandSymRefProjs] at hA'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
      have hnw := ReorgWF.noWaitsOn_of_update hupd hwf.noWaitsOn B hB
      by_cases heq : B.absId == ownerId <;> simp [heq, RegionAbs.expandSymRef, hnw]⟩
  · have hc_cases : stateContainsSymWithTy Ω₁ σ' τ' ∨ (σ' = σ₀ ∧ τ' = τ₀) := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', v, hv, hcv⟩
      · exact .inl (.inl ⟨id, v, hg, hv⟩)
      · dsimp only [Ω', State.expandSymRefProjs] at hB'
        rw [List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases heq : B.absId == ownerId
        · simp only [heq, ↓reduceIte, RegionAbs.expandSymRef, List.mem_append, List.mem_singleton] at hv
          rcases hv with hvb | rfl
          · exact .inl (.inr ⟨B, hB, v, hvb, hcv⟩)
          · cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, valContainsSymWithTy] at hcv <;>
              exact .inr ⟨hcv.1.symm, hcv.2.symm⟩
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hv
          exact .inl (.inr ⟨B, hB, v, hv, hcv⟩)
    rcases hc_cases with hc₁ | ⟨rfl, rfl⟩
    · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc₁ with hold | hnew
      · have hcs : Ω.containsSym σ' := by
          rcases hold with ⟨id, u, hg, hu⟩ | ⟨A, hA, u, hu, hu'⟩
          · exact Or.inl ⟨id, u, hg, containsSym_of_valContainsSymWithTy hu⟩
          · exact Or.inr ⟨A, hA, by
              simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
              exact Or.inl ⟨u, hu, containsSym_of_valContainsSymWithTy hu'⟩⟩
        obtain ⟨hv, hget, hty⟩ := hwf.symWT σ' τ' hold
        exact ⟨hv, (hρ_old σ' hcs).trans hget, hty⟩
      · simp [valContainsSymWithTy] at hnew
    · exact hρ₀
  · have hnn₁ : StateNoNestedRef Ω₁ := by
      refine hwf.noNestedRef.update hwf.wf.allUniqueAbs (fun _ => rfl) (fun _ => ⟨rfl, ?_⟩) hupd
      intro u hu hok; rw [hlook] at hu; cases hu; simp [absBorrowMutPayloadOK] at hok
    refine ⟨fun id v hg => hnn₁.1 id v hg, fun A' hA' w hw => ?_⟩
    dsimp only [Ω', State.expandSymRefProjs] at hA'
    rw [List.mem_map] at hA'
    obtain ⟨B, hB, rfl⟩ := hA'
    by_cases heq : B.absId == ownerId
    · simp only [heq, ↓reduceIte, RegionAbs.expandSymRef, List.mem_append, List.mem_singleton] at hw
      rcases hw with hwb | rfl
      · exact hnn₁.2 B hB w hwb
      · cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, absValNoNestedRef]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hw
      exact hnn₁.2 B hB w hw

theorem StateNoNestedRef.releaseAbsValsI {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hnn : StateNoNestedRef Ω) (hvs : ∀ v ∈ vs, absValNoNestedRef v = Bool.true)
    (hrel : ReleaseAbsValsI Ω vs Ω' pairs shrPairs) :
    StateNoNestedRef Ω' := by
  induction hrel with
  | nil _ => exact hnn
  | plain _ _ ih => exact ih hnn (fun v hv => hvs v (.tail _ hv))
  | @sharedBorrow _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih ⟨fun _ _ _ => rfl, hnn.2⟩ (fun v hv => hvs v (.tail _ hv))
  | @mutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih ⟨fun _ _ _ => rfl, hnn.2⟩ (fun v hv => hvs v (.tail _ hv))

theorem StateNoNestedRef.removeAbs {Ω : State} (hnn : StateNoNestedRef Ω) (absId : AbsId) :
    StateNoNestedRef (Ω.removeAbs absId) :=
  ⟨hnn.1, fun A hA w hw => hnn.2 A (List.mem_filter.mp hA).1 w hw⟩

theorem StateNoNestedRef.releaseAbsProjsI {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hnn : StateNoNestedRef Ω) (hrel : ReleaseAbsProjsI Ω ps Ω' links) :
    StateNoNestedRef Ω' := by
  refine ⟨fun id v hg => hnn.1 id v ((ReleaseAbsProjsI.env_eq hrel id) ▸ hg), fun A' hA' w hw => ?_⟩
  obtain ⟨A, hA, _, _, hvals⟩ := (ReleaseAbsProjsI.abs_vals_mem hrel).1 A' hA'
  exact hnn.2 A hA w (hvals ▸ hw)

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

theorem reorg_endSharedReservedBorrow_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω Ω' : State} {ρ : SemEnv Eff}
    {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
    (hwf : ReorgWF Ω ρ) (hlook : Ω.lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v')) (hupd : Ω.update h (.bot v.ty) = some Ω') :
    OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt M
        iprop(⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ρ S_sym_ext) := by
  have hwf' := hwf.preserves_endSharedReservedBorrow
    hlook hv hnotInBor hnotInAbs hloan hupd
  obtain ⟨id, v_root, v_root', hr, hget, hvl, hvu, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have hns : h.insideSharedValue = Bool.false := insideSharedValue_of_insideBorrowedValue_false hnotInBor
  have hns_vh_s : (holeToValHole h).insideSharedValue = Bool.false := by
    rw [holeToValHole_insideSharedValue]; exact hns
  have hns_vh : (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
    rw [insideSharedValue_toLLBCValHole]; exact hns_vh_s
  have hno_u : ∀ ℓ', v.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
    rcases hv with ⟨τ_b, rfl | rfl⟩ <;> rfl
  have hfind : ∀ ℓ', (Ω.set id v_root').findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' :=
    findSharedLoanVal?_eq_of_update_no_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hns hlook
      (by simpa [State.set] using hupd) hno_u (fun _ => rfl)
  unfold OwnStateFrameAt OwnStateWith
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt,
    ⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    Henv, Habs, Hpool, Hsb⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases OwnIdEntry.lookup_acc hvl hns_vh_s $$ Hid with
    ⟨%v_llbc, %hv_root, %u_llbc, %hu, %f_u, %f_ctx, %fl_u, %fl_ctx, %loc?,
     ⟨%_, %_, %hρ_root, %hvl_llbc, %hhl_hv, %hf_id, %hfl_id, %hno_loc⟩, Hpt, Hu, Hclose_id⟩
  have htok_ex : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_u fl_u v u_llbc hu S_sym ⊢
      ∃ q : PosFrac,
        ⌜f_u = FracMap.single ℓ q.toShrFrac ∧ fl_u = FracMap.empty ∧
         ((∃ τ_b, v = .borrowShr ℓ τ_b ∧ u_llbc = .borrowShr (L ℓ)) ∨
          (∃ τ_b, v = .borrowRes ℓ τ_b ∧ u_llbc = .borrowRes (L ℓ)))⌝ ∗
        optShrTok (GF := GF) γt L S ℓ (some q.toShrFrac) := by
    rcases hv with ⟨τ_b, rfl | rfl⟩
    · dsimp only [OwnValLoanFrac]
      iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr⟩
      rcases hp with ⟨rfl, hSℓ, _, rfl, rfl⟩
      iexists q; isplitl []; · ipureintro; exact ⟨rfl, rfl, Or.inl ⟨τ_b, rfl, rfl⟩⟩
      dsimp only [optShrTok]; iexists a_pl, u_pl, hv_s; iframe Hshr Haddr; ipureintro; exact hSℓ
    · dsimp only [OwnValLoanFrac]
      iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr⟩
      rcases hp with ⟨rfl, hSℓ, _, rfl, rfl⟩
      iexists q; isplitl []; · ipureintro; exact ⟨rfl, rfl, Or.inr ⟨τ_b, rfl, rfl⟩⟩
      dsimp only [optShrTok]; iexists a_pl, u_pl, hv_s; iframe Hshr Haddr; ipureintro; exact hSℓ
  icases htok_ex $$ Hu with ⟨%q, ⟨%hf_u, %hfl_u, %hu_shape⟩, Htok⟩
  have hsz_bot : (toLLBCTy v.ty).sizeof = 1 := by
    rw [sizeof_toLLBCTy]; rcases hv with ⟨τ_b, rfl | rfl⟩ <;> rfl
  have hupd_pair : v_root.update (holeToValHole h) (.bot v.ty) = some v_root' ∧
      (loc? = none → valHasNoBorrowMutAndLoans v_root' = Bool.true) :=
    ⟨hvu, fun hnone => valHasNoBorrowMutAndLoans_of_update (hno_loc hnone) rfl hvu⟩
  ihave Hbot_f := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S) (ρ := ρ.vars) v.ty hu (S_sym := S_sym)
  icases Hclose_id $$ %(.bot v.ty) %(.bot (toLLBCTy v.ty)) %hu %FracMap.empty %FracMap.empty %v_root' %hupd_pair Hbot_f with
    ⟨%v_llbc', %hv', ⟨%hvl_upd, %hhl_upd⟩, Hre_id⟩
  have hv'_eq : hv' = hv_root :=
    (Option.some.inj ((dataValUpdate?_self hv_root (holeToValHole h) hhl_hv).symm.trans hhl_upd)).symm
  ihave Hpt' : LLBC.Iris.LUpd γt M (optPointsToLoc (GF := GF) γt loc? v_llbc') $$ [Hpt]
  · cases loc? with
    | none => dsimp only [optPointsToLoc]; iapply LLBC.Iris.LUpd_intro; ipureintro; trivial
    | some loc =>
      dsimp only [optPointsToLoc]
      rcases hu_shape with ⟨τ_b, rfl, hll⟩ | ⟨τ_b, rfl, hll⟩
      · subst hll
        iapply (LLBC.Iris.reorg_endSharedReservedBorrow hvl_llbc (Or.inl rfl) hvl_upd hsz_bot hns_vh) $$ Hpt
      · subst hll
        iapply (LLBC.Iris.reorg_endSharedReservedBorrow hvl_llbc (Or.inr rfl) hvl_upd hsz_bot hns_vh) $$ Hpt
  imod Hpt' with Hpt''
  have hρ_root' : v_root'.isBot = Bool.false → ρ.vars.lookup? (identKey id) = some hv' := fun hb => by
    have hvr_nb : v_root.isBot = Bool.false := by
      rcases Hole.ValHole.cases_head (holeToValHole h) with hh | ⟨δ₀, vh', hh⟩
      · rw [hh] at hvu; cases hvu; cases hb
      · rw [hh, Val.update_prepend] at hvu
        cases v_root with
        | bot _ => cases δ₀ <;> simp at hvu
        | _ => rfl
    rw [hv'_eq]; exact hρ_root hvr_nb
  ihave Hid' := Hre_id $$ Hpt'' %hρ_root'
  have hfl_ctx_eq : FracMap.add FracMap.empty fl_ctx = loanFracsEnv id := by
    rw [FracMap.empty_add, hfl_id, hfl_u, FracMap.empty_add]
  ihave Hid'' : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap
      (fun id' => if id' == id then f_ctx else fracsEnv id') loanFracsEnv id v_root' $$ [Hid']
  · iapply (OwnIdEntry.congr_frac (by simp [FracMap.empty_add]) (by simp [hfl_ctx_eq])) $$ Hid'
  ihave hpool' := shrTokBag_deposit_single γt L S ℓ q.toShrFrac hls hcov $$ [Htok Hpool]
  · iframe Htok Hpool
  have hf_id' : fracsEnv id = FracMap.add f_u f_ctx := hf_id
  let f_pool' := FracMap.add (FracMap.single ℓ q.toShrFrac) f_pool
  let ls_pool' := if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool
  have hnd_ls' : ls_pool'.Nodup := by
    by_cases hmem : ℓ ∈ ls_pool <;> simp [ls_pool', hmem, hls]
  have hcov' : ∀ ℓ', (f_pool' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool' := by
    intro ℓ' hs
    simp only [f_pool', FracMap.isSome_add, FracMap.isSome_single, Bool.or_eq_true, beq_iff_eq] at hs
    by_cases hmem : ℓ ∈ ls_pool <;> simp only [ls_pool', hmem, ↓reduceIte]
    · rcases hs with rfl | h'; exact hmem; exact hcov ℓ' h'
    · rcases hs with rfl | h'; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hcov ℓ' h')
  have htotal :
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id v_root').env
        (fun id' => if id' == id then f_ctx else fracsEnv id'))
        (foldAbsFrac (Ω.set id v_root').abs fracsOut)) =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv)
        (foldAbsFrac Ω.abs fracsOut)) := by
    dsimp only [f_pool', State.set_abs]
    rw [FracMap.add_comm (FracMap.single ℓ q.toShrFrac) f_pool, ← hf_u]
    exact fracTotal_move_id_to_pool hget hf_id'
  have hfold_l : foldEnvFrac (Ω.set id v_root').env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
    have hfeq : (fun id' => if id' == id then loanFracsEnv id else loanFracsEnv id') = loanFracsEnv :=
      funext fun id' => by by_cases he : id' = id <;> simp [he]
    have h1 := foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id) hget (w := v_root')
    rw [hfeq] at h1
    exact h1.trans (foldEnvFrac_delete loanFracsEnv hget).symm
  have hcls_back : ∀ ℓ', (Ω.set id v_root').containsLoanShr ℓ' → Ω.containsLoanShr ℓ' := by
    rintro ℓ' (⟨id', u', hg, hcs⟩ | ⟨B, hB, hcs⟩)
    · by_cases hid' : id' = id
      · subst hid'; rw [State.set_self] at hg; cases hg
        rcases containsLoanShr_of_val_update hvu hcs with h0 | hbot
        · exact .inl ⟨id', v_root, hget, h0⟩
        · cases hbot
      · rw [State.set_ne _ _ hid'] at hg; exact .inl ⟨id', u', hg, hcs⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hcs⟩
  have hℓ_has_shr : Ω.containsLoanShr ℓ :=
    (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
      (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr]))
  have hsb_v_perm : (valAllSymBs v_root').Perm (valAllSymBs v_root) := by
    have hsb_u : valAllSymBs v = [] := by rcases hv with ⟨τ_b, rfl | rfl⟩ <;> rfl
    have h := valAllSymBs_update_perm hvl hvu
    simpa [hsb_u, valAllSymBs] using h
  have hsb_perm : (stateValSymBs (Ω.set id v_root')).Perm (stateValSymBs Ω) := by
    dsimp only [stateValSymBs, State.set]
    have h1 := stateEnvSymBs_insert_delete (env := Ω.env) (id := id) (w := v_root')
    have h2 := stateEnvSymBs_delete hget
    exact ((h1.trans (hsb_v_perm.append_right _)).trans h2.symm).append_right _
  have hsb_nd' : (stateValSymBs (Ω.set id v_root')).Nodup := hsb_perm.nodup_iff.mpr hsb_nd
  have hsb_dom' : ∀ σ ∈ stateValSymBs (Ω.set id v_root'), (S_sym σ).isSome = Bool.true :=
    fun σ hm => hsb_dom σ (hsb_perm.subset hm)
  have hproj_dom' : ∀ A ∈ (Ω.set id v_root').abs, ∀ p ∈ A.projs, (S_sym p.symId).isSome = Bool.true := by
    simpa [State.set] using hproj_dom
  ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs (Ω.set id v_root')) $$ [Hsb]
  · iapply (symRawShrBagOf_perm hsb_perm.symm) $$ Hsb
  iapply LLBC.Iris.LUpd_intro
  isplitl []; · ipureintro; exact hwf'
  iexists L, S, S_sym, uMap, (fun id' => if id' == id then f_ctx else fracsEnv id'), loanFracsEnv,
    fracsReq, fracsOut, f_pool', ls_pool'
  isplitl []
  · ipureintro
    exact ExtSymCtxPin.of_update hExt hupd
      (fun _ _ _ => by rcases hv with ⟨τ_b, rfl | rfl⟩ <;> rfl)
      (fun _ _ _ _ _ => rfl)
  isplitl []
  · ipureintro
    refine ⟨by simpa [State.set] using hnd, hsb_nd', hsb_dom', hproj_dom', hnd_ls', hcov', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS_ext⟩
    · intro ℓ' hc'
      exact optFracIsPos_add_right (hpool_res ℓ' (hcls_back ℓ' hc'))
    · intro ℓ' ⟨id', u', hg, hcs⟩
      rw [htotal, hfold_l]
      by_cases hid' : id' = id
      · subst hid'; rw [State.set_self] at hg; cases hg
        rcases containsLoanShr_of_val_update hvu hcs with h0 | hbot
        · exact hshr_e ℓ' ⟨id', v_root, hget, h0⟩
        · cases hbot
      · rw [State.set_ne _ _ hid'] at hg; exact hshr_e ℓ' ⟨id', u', hg, hcs⟩
    · intro ℓ' A hA hcs
      rw [htotal]; exact hshr_a ℓ' A (by simpa [State.set] using hA) hcs
    · intro ℓ' q' hq
      obtain ⟨hbor_ℓ', hno_ℓ', hft_ℓ'⟩ := hqt ℓ' q' hq
      have hne_ℓ : ℓ' ≠ ℓ := fun heq => hno_ℓ' (heq ▸ hℓ_has_shr)
      refine ⟨?_, fun hc' => hno_ℓ' (hcls_back ℓ' hc'), by rw [htotal]; exact hft_ℓ'⟩
      rcases hbor_ℓ' with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
      · by_cases hid' : id' = id
        · subst hid'; rw [hget] at hg; cases hg
          refine .inl ⟨id', v_root', by rw [State.set_self],
            containsBorrowShrRes_of_val_lookup_update_false hvl hvu ?_ hc⟩
          rcases hv with ⟨τ_b, rfl | rfl⟩ <;> simp [Val.containsBorrowShrRes, hne_ℓ]
        · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid'], hc⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
    · intro ℓ' hs; rw [htotal] at hs; exact hS ℓ' hs
    · intro ℓ' v_shr hf'; rw [hfind] at hf'; exact hval ℓ' v_shr hf'
    · exact hagree.congr_state (fun ℓ' _ _ => hfind ℓ') (fun ℓ' _ => hfind ℓ')
    · intro ℓ' ℓ_pl hLe
      obtain ⟨hcl, hncs, hncm, hL_eq⟩ := hL_ext ℓ' ℓ_pl hLe
      have hne_ℓ : ℓ' ≠ ℓ := fun heq => hncs (heq ▸ hℓ_has_shr)
      refine ⟨?_, fun hc' => hncs (hcls_back ℓ' hc'), ?_, hL_eq⟩
      · rcases hcl with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
        · by_cases hid' : id' = id
          · subst hid'; rw [hget] at hg; cases hg
            refine .inl ⟨id', v_root', State.set_self .., containsLoan_of_val_lookup_update_false hvl hvu ?_ hc⟩
            rcases hv with ⟨τ_b, rfl | rfl⟩ <;> simp [Val.containsLoan, hne_ℓ]
          · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid'], hc⟩
        · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
      · rintro (⟨id', u', hg, hcm⟩ | ⟨B, hB, hcm⟩)
        · by_cases hid' : id' = id
          · subst hid'; rw [State.set_self] at hg; cases hg
            rcases containsLoanMut_of_val_update hvu hcm with h0 | hbot
            · exact hncm (.inl ⟨id', v_root, hget, h0⟩)
            · cases hbot
          · rw [State.set_ne _ _ hid'] at hg; exact hncm (.inl ⟨id', u', hg, hcm⟩)
        · exact hncm (.inr ⟨B, by simpa [State.set] using hB, hcm⟩)
  isplitl [Hid'' Hrest]
  · dsimp only [State.set]
    iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
    isplitl [Hid'']; · iexact Hid''
    · iapply (BI.BigSepM.bigSepM_mono fun {id' u'} hdel => by
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        split at hdel
        · cases hdel
        · rename_i hne
          exact OwnIdEntry.congr_frac (by simp [Ne.symm hne])) $$ Hrest
  · dsimp only [State.set]; iframe Habs hpool' Hsb'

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

private structure ActivateReservedFacts (Ω Ω' : State) (h_loan h_borrow : Hole)
    (ℓ : Loan) (v : Val) : Prop where
  disjoint : h_borrow.Disjoint h_loan
  borNotInShr : h_borrow.insideSharedValue = Bool.false
  vNoLoan : v.containsLoan ℓ = Bool.false
  absNoLoan : ∀ A ∈ Ω.abs, A.containsLoan ℓ = Bool.false
  findNe : ∀ ℓ', ℓ' ≠ ℓ → Ω'.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ'
  findSelf : Ω'.findSharedLoanVal? ℓ = none
  envNoLoanShr : ∀ id' w', Ω' id' = some w' → w'.containsLoanShr ℓ = Bool.false
  envNoBr : ∀ id' w', Ω' id' = some w' → valContainsBorrowShrRes ℓ w' = Bool.false
  idNeNoBr : ∀ id' w', HoleRoot.id id' ≠ h_loan.root → HoleRoot.id id' ≠ h_borrow.root →
    Ω id' = some w' → valContainsBorrowShrRes ℓ w' = Bool.false
  agree' : ∀ {qTargets ρ S}, ShrCtxLocalEvalAgree qTargets Ω ρ S →
    ShrCtxLocalEvalAgree qTargets Ω' ρ (S.put ℓ none)

private theorem activateReserved_facts {Eff : LeanDev.ITree.Effect}
    {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {ρ : SemEnv Eff}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hwf : ReorgWF Ω ρ)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
    (hclear₂ : Ω₁.update h_loan v = some Ω₂) (hnoLoan : Ω₂.FreshLoan ℓ)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω') :
    ActivateReservedFacts Ω Ω' h_loan h_borrow ℓ v := by
  obtain ⟨hdisj, hlook₃, _, _, _, _, hfind₃, hfind'⟩ :=
    reorg_activateReserved_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hupd₁ hupd₂
  have hborNotInShr : h_borrow.insideSharedValue = Bool.false :=
    insideSharedValue_false_of_lookup_badInShared_pos hwf.loanShrClean hbor
      (hwf.wf.allUniqueAbs.uniqueAbsIn h_borrow) (by simp [Val.badInShared])
  have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ v) := by
    rw [State.lookup_of_update_disjoint hdisj hclear₁, hloan]
  obtain ⟨id_b, v_rb, v_rb₁, hr_b, hget_b, hvl_b, hvu_b₁, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hborNotAbs hbor hclear₁
  obtain ⟨id_l, v_rl₁, v_rl₂, hr_l, hget₁_l, hvl₁_l, hvu_l₂, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hloanNotAbs hlook₁ hclear₂
  have hlook₂_v : ((Ω.set id_b v_rb₁).set id_l v_rl₂).lookup h_loan = some v := by
    obtain ⟨v', hu', hlk'⟩ := Val.update_lookup_self v_rl₁ (holeToValHole h_loan) hvl₁_l v
    rw [hvu_l₂] at hu'; cases hu'
    rw [State.lookup_eq_root_valLookup]
    simp only [Hole.ofRoot, hr_l, State.lookup]
    rw [State.set_self]; simp [hlk']
  have hv_no_loan : v.containsLoan ℓ = Bool.false :=
    Bool.eq_false_iff.mpr fun hc => hnoLoan (State.containsLoan_of_lookup hlook₂_v hc)
  have habs_no_loan : ∀ A ∈ Ω.abs, A.containsLoan ℓ = Bool.false := fun A hA =>
    Bool.eq_false_iff.mpr fun hc => hnoLoan (Or.inr ⟨A, by simpa [State.set] using hA, hc⟩)
  have hid_ne_no_loan : ∀ id' w', HoleRoot.id id' ≠ h_loan.root → HoleRoot.id id' ≠ h_borrow.root →
      Ω id' = some w' → w'.containsLoan ℓ = Bool.false := fun id' w' hl hb hget =>
    Bool.eq_false_iff.mpr fun hc => by
      have hnl : id' ≠ id_l := fun h => hl (by subst h; exact hr_l.symm)
      have hnb : id' ≠ id_b := fun h => hb (by subst h; exact hr_b.symm)
      exact hnoLoan (Or.inl ⟨id', w', by rw [State.set_ne _ _ hnl, State.set_ne _ _ hnb]; exact hget, hc⟩)
  obtain ⟨id_b', v_rb', v_rb₃, hr_b', hget_b', hvl_b', hvu_b₃, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hborNotAbs hbor hupd₁
  obtain ⟨id_l', v_rl₃, v_rl', hr_l', hget₃_l, hvl₃_l, hvu_l', rfl⟩ :=
    id_lookup_update_of_insideAbs_false hloanNotAbs hlook₃ hupd₂
  have h_id_b : id_b' = id_b := by rw [hr_b'] at hr_b; cases hr_b; rfl
  have h_id_l : id_l' = id_l := by rw [hr_l'] at hr_l; cases hr_l; rfl
  subst id_b'; subst id_l'
  rw [hget_b] at hget_b'; cases hget_b'
  have hv_ts := Val.treeSum_zero_of_containsLoan_false ℓ hv_no_loan
  have htree_Ω' : ∀ (f : Val → Nat),
      (∀ w₀ : Val, w₀.containsLoan ℓ = Bool.false → w₀.treeSum f = 0) →
      (Val.bot (.refMut 0 τ_b)).treeSum f = 0 → (Val.loanMut ℓ τ).treeSum f = 0 →
      v.treeSum f = 0 → (Val.borrowMut ℓ v).treeSum f = 0 →
      ∀ id' w', ((Ω.set id_b v_rb₃).set id_l v_rl') id' = some w' → w'.treeSum f = 0 := by
    intro f hclean hfb hfl hfv hfbm id' w' hget'
    have h₂_zero : ∀ id₀ w₀, ((Ω.set id_b v_rb₁).set id_l v_rl₂) id₀ = some w₀ →
        w₀.treeSum f = 0 := fun id₀ w₀ hg₀ =>
      hclean w₀ (Bool.eq_false_iff.mpr fun hc => hnoLoan (Or.inl ⟨id₀, w₀, hg₀, hc⟩))
    by_cases heq_lb : id_l = id_b
    · subst heq_lb
      by_cases hid' : id' = id_l
      · subst hid'; rw [State.set_self] at hget'; cases hget'
        rw [State.set_self] at hget₁_l hget₃_l; cases hget₁_l; cases hget₃_l
        have t1 := Val.treeSum_update_add f hvl_b hvu_b₁
        have t2 := Val.treeSum_update_add f hvl₁_l hvu_l₂
        have t3 := Val.treeSum_update_add f hvl_b' hvu_b₃
        have t4 := Val.treeSum_update_add f hvl₃_l hvu_l'
        have hz2 := h₂_zero _ v_rl₂ (by rw [State.set_self])
        omega
      · rw [State.set_ne _ _ hid', State.set_ne _ _ hid'] at hget'
        exact h₂_zero id' w' (by rw [State.set_ne _ _ hid', State.set_ne _ _ hid']; exact hget')
    · by_cases hid_l : id' = id_l
      · subst hid_l; rw [State.set_self] at hget'; cases hget'
        rw [State.set_ne _ _ heq_lb] at hget₁_l hget₃_l
        rw [hget₁_l] at hget₃_l; cases hget₃_l
        have t2 := Val.treeSum_update_add f hvl₁_l hvu_l₂
        have t4 := Val.treeSum_update_add f hvl₃_l hvu_l'
        have hz2 := h₂_zero _ v_rl₂ (by rw [State.set_self])
        omega
      · rw [State.set_ne _ _ hid_l] at hget'
        by_cases hid_b : id' = id_b
        · subst hid_b; rw [State.set_self] at hget'; cases hget'
          have t1 := Val.treeSum_update_add f hvl_b hvu_b₁
          have t3 := Val.treeSum_update_add f hvl_b' hvu_b₃
          have hz1 := h₂_zero _ v_rb₁ (by rw [State.set_ne _ _ (Ne.symm heq_lb), State.set_self])
          omega
        · rw [State.set_ne _ _ hid_b] at hget'
          exact h₂_zero id' w' (by rw [State.set_ne _ _ hid_l, State.set_ne _ _ hid_b]; exact hget')
  have henv_no_loanShr : ∀ id' w', ((Ω.set id_b v_rb₃).set id_l v_rl') id' = some w' →
      w'.containsLoanShr ℓ = Bool.false := fun id' w' hg =>
    (Val.treeSum_fLoanShr_zero_iff ℓ w').mp (htree_Ω' (fLoanShr ℓ)
      (fun _ hw => (Val.treeSum_zero_of_containsLoan_false ℓ hw).2) rfl
      (by simp [Val.treeSum, fLoanShr]) hv_ts.2 (by simpa [Val.treeSum, fLoanShr] using hv_ts.2) id' w' hg)
  have henv_no_br : ∀ id' w', ((Ω.set id_b v_rb₃).set id_l v_rl') id' = some w' →
      valContainsBorrowShrRes ℓ w' = Bool.false := fun id' w' hg =>
    (Val.treeSum_fBorShrRes_zero_iff ℓ w').mp (htree_Ω' (fBorShrRes ℓ)
      (fun _ hw => (Val.treeSum_zero_of_containsLoan_false ℓ hw).1) rfl
      (by simp [Val.treeSum, fBorShrRes]) hv_ts.1 (by simpa [Val.treeSum, fBorShrRes] using hv_ts.1) id' w' hg)
  refine ⟨hdisj, hborNotInShr, hv_no_loan, habs_no_loan, fun ℓ' hn => (hfind' ℓ' hn).trans (hfind₃ ℓ'),
    State.findSharedLoanVal?_eq_none_of_no_loanShr henv_no_loanShr (fun A hA => by
      have ha := habs_no_loan A (by simpa [State.set] using hA)
      exact Bool.eq_false_iff.mpr fun hc => by
        have hc' : A.containsLoan ℓ = Bool.true := by
          simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
          simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
          obtain ⟨u, hu, hcs⟩ := hc
          refine Or.inl ⟨u, hu, ?_⟩
          clear hu; induction u with
          | loanShr ℓ₀ u₀ ih =>
            simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hcs
            simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq]
            exact hcs.elim Or.inl (fun h => Or.inr (ih h))
          | borrowMut ℓ₀ u₀ ih =>
            simp only [Val.containsLoanShr] at hcs
            simp only [Val.containsLoan, Bool.or_eq_true]
            exact Or.inr (ih hcs)
          | pair u₀ u₁ ih₀ ih₁ =>
            simp only [Val.containsLoanShr, Bool.or_eq_true] at hcs
            simp only [Val.containsLoan, Bool.or_eq_true]
            exact hcs.elim (fun h => Or.inl (ih₀ h)) (fun h => Or.inr (ih₁ h))
          | left u₀ _ ih | right u₀ _ ih =>
            simpa [Val.containsLoanShr, Val.containsLoan] using ih hcs
          | _ => simp [Val.containsLoanShr] at hcs
        rw [ha] at hc'; cases hc'),
    henv_no_loanShr, henv_no_br, fun id' w' hl hb hg =>
      (Val.treeSum_fBorShrRes_zero_iff ℓ w').mp
        (Val.treeSum_zero_of_containsLoan_false ℓ (hid_ne_no_loan id' w' hl hb hg)).1,
    fun {qTargets ρ' S} hagree ℓ' u_pl hv_s hq hS => ?_⟩
  have hne : ℓ' ≠ ℓ := fun heq => by subst heq; simp [ShrCtx.put] at hS
  have hS_orig : S ℓ' = some (u_pl, hv_s) := by simpa [ShrCtx.put, hne] using hS
  obtain ⟨w, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq hS_orig
  have hstep : ∀ ℓ'' w'', ℓ'' ≠ ℓ → Ω.findSharedLoanVal? ℓ'' = some w'' →
      w''.containsLoan ℓ = Bool.false ∧ ((Ω.set id_b v_rb₃).set id_l v_rl').findSharedLoanVal? ℓ'' = some w'' := by
    intro ℓ'' w'' hne'' hfind''
    have hf₁ : (Ω.set id_b v_rb₁).findSharedLoanVal? ℓ'' = Ω.findSharedLoanVal? ℓ'' :=
      update_preserves_findSharedLoanVal?_of_find_eq hwf.wf.allUniqueAbs hwf.uniqueLoanShr
        hborNotInShr hbor hclear₁ (by simp [Val.countLoanShr]) rfl
    have hall₁ : (Ω.set id_b v_rb₁).AllUniqueAbs := by
      unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hclear₁]; exact hwf.wf.allUniqueAbs
    have hu₁ : (Ω.set id_b v_rb₁).UniqueLoanShr := fun ℓ₀ =>
      (hwf.uniqueLoanShr ℓ₀).of_hole_update_le (valHoleAdditive_countLoanShr ℓ₀) hbor hclear₁
        (hwf.wf.allUniqueAbs.uniqueAbsIn h_borrow) (by simp [Val.countLoanShr])
    have hvc : v.containsLoanShr ℓ'' = Bool.false := Val.containsLoanShr_false_of_canEndMutBor ℓ'' hvalid
    have hvf : v.findSharedLoan? ℓ'' = none :=
      Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false hvc)
    have hf₂ : ((Ω.set id_b v_rb₁).set id_l v_rl₂).findSharedLoanVal? ℓ'' =
        (Ω.set id_b v_rb₁).findSharedLoanVal? ℓ'' :=
      update_preserves_findSharedLoanVal?_of_find_eq hall₁ hu₁ hnotInShr hlook₁ hclear₂
        (by rw [Val.countLoanShr_eq_zero_of_containsLoanShr_false hvc]; exact Nat.zero_le _)
        (by simp [Val.findSharedLoan?, hne''.symm, hvf])
    have hnw : w''.containsLoan ℓ = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => hnoLoan (State.containsLoan_of_findSharedLoanVal?
        (by rw [hf₂, hf₁]; exact hfind'') hc)
    exact ⟨hnw, by rw [(hfind' ℓ'' hne'').trans (hfind₃ ℓ''), hfind'']⟩
  obtain ⟨hw_nl, hfw'⟩ := hstep ℓ' w hne hfw
  exact ⟨w, hfw', evalVal_congr_ne_loan hew hw_nl hstep⟩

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

theorem OwnAbsList.bigSepL_frac_eq_none {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs} {ℓ : Loan}
    (hn : ∀ A ∈ abs, A.containsBorrowShrRes ℓ = Bool.false) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut abs ⊢
      ⌜∀ A ∈ abs, fracsOut A.absId ℓ = none⌝ ∗
        OwnAbsList γt M L S S_sym ρ fracsReq fracsOut abs := by
  have hpure : OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut abs ⊢
      ⌜∀ A ∈ abs, fracsOut A.absId ℓ = none⌝ := by
    refine (BI.forall_intro fun A =>
      (BI.forall_intro fun hA => ?_).trans BI.pure_forall.mpr).trans BI.pure_forall.mpr
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hA
    dsimp only [OwnAbsList]
    iintro H
    icases (BI.BigSepL.bigSepL_lookup hi) $$ H with Hent
    icases OwnAbsEntry.extract_dom $$ Hent with ⟨_, ⟨_, %hfout⟩⟩
    ipureintro
    have hs := (hfout ℓ).trans (hn A hA)
    cases h : fracsOut A.absId ℓ with
    | none => rfl
    | some _ => simp [h] at hs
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

private theorem canEndMutBor_noLoan {v : Val} (hv : v.canEndMutBor = Bool.true) :
    valHasNoLoanShr v = Bool.true ∧ (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
      (∀ ℓ, v.containsLoanMut ℓ = Bool.false) := by
  refine ⟨?_, fun ℓ => Val.containsLoanShr_false_of_canEndMutBor ℓ hv, fun ℓ => ?_⟩
  · induction v <;> simp_all [Val.canEndMutBor, valHasNoLoanShr]
  · induction v <;> simp_all [Val.canEndMutBor, Val.containsLoanMut]

private theorem activateReserved_no_loanShr' {Ω Ω' : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {v : Val} (hfacts : ActivateReservedFacts Ω Ω' h_loan h_borrow ℓ v)
    (habs_eq : Ω'.abs = Ω.abs) : ¬ Ω'.containsLoanShr ℓ := by
  rintro (⟨id', w', hg', hcs⟩ | ⟨A, hA', hcs⟩)
  · rw [hfacts.envNoLoanShr id' w' hg'] at hcs; cases hcs
  · rw [RegionAbs.containsLoanShr_false_of_containsLoan_false (hfacts.absNoLoan A (habs_eq ▸ hA'))] at hcs; cases hcs

private theorem activateReserved_containsLoan_fwd {Ω Ω₃ Ω' : State} {h_loan h_borrow : Hole}
    {ℓ ℓ' : Loan} {τ τ_b : Ty} {v : Val}
    (hdisj : h_borrow.Disjoint h_loan)
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hborNotAbs : h_borrow.insideAbs = Bool.false) (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v))
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hne : ℓ' ≠ ℓ) (hcl : Ω.containsLoan ℓ') :
    Ω'.containsLoan ℓ' := by
  by_cases hv_cl : v.containsLoan ℓ' = Bool.true
  · obtain ⟨_, hlook₃_b⟩ := State.update_lookup_self hbor (.borrowMut ℓ v)
    rw [hupd₁] at hlook₃_b
    have hlook'_b : Ω'.lookup h_borrow = some (.borrowMut ℓ v) := by
      rw [State.lookup_of_update_disjoint ⟨hdisj.2, hdisj.1⟩ hupd₂]
      exact Option.some.inj hlook₃_b.1 ▸ hlook₃_b.2
    exact State.containsLoan_of_lookup hlook'_b (by simp [Val.containsLoan, hv_cl])
  · have hv_cl_f : v.containsLoan ℓ' = Bool.false := Bool.eq_false_iff.mpr hv_cl
    obtain ⟨id_b, v_rb, v_rb₃, _, hget_b, hvl_b, hvu_b₃, rfl⟩ :=
      id_lookup_update_of_insideAbs_false hborNotAbs hbor hupd₁
    obtain ⟨id_l, v_rl₃, v_rl', _, hget₃_l, hvl_l₃, hvu_l', rfl⟩ :=
      id_lookup_update_of_insideAbs_false hloanNotAbs hlook₃ hupd₂
    have hstep₁ : Ω.containsLoan ℓ' → (Ω.set id_b v_rb₃).containsLoan ℓ' := by
      rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases hid : id' = id_b
        · subst hid; rw [hget_b] at hg; cases hg
          exact .inl ⟨id', v_rb₃, State.set_self ..,
            containsLoan_of_val_lookup_update_false hvl_b hvu_b₃ (by simp [Val.containsLoan, hne]) hc⟩
        · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
    rcases hstep₁ hcl with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
    · by_cases hid : id' = id_l
      · subst hid; rw [hget₃_l] at hg; cases hg
        exact .inl ⟨id', v_rl', State.set_self ..,
          containsLoan_of_val_lookup_update_false hvl_l₃ hvu_l' (by simp [Val.containsLoan, hne, hv_cl_f]) hc⟩
      · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩

private theorem activateReserved_containsLoanMut_back {Ω Ω₃ Ω' : State} {h_loan h_borrow : Hole}
    {ℓ ℓ' : Loan} {τ τ_b : Ty} {v : Val}
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hborNotAbs : h_borrow.insideAbs = Bool.false) (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v))
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hne : ℓ' ≠ ℓ) (hcm : Ω'.containsLoanMut ℓ') :
    Ω.containsLoanMut ℓ' := by
  have hv_nm := (canEndMutBor_noLoan hvalid).2.2 ℓ'
  obtain ⟨id_b, v_rb, v_rb₃, _, hget_b, _, hvu_b₃, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hborNotAbs hbor hupd₁
  obtain ⟨id_l, v_rl₃, v_rl', _, hget₃_l, _, hvu_l', rfl⟩ :=
    id_lookup_update_of_insideAbs_false hloanNotAbs hlook₃ hupd₂
  have hstep₂ : ((Ω.set id_b v_rb₃).set id_l v_rl').containsLoanMut ℓ' → (Ω.set id_b v_rb₃).containsLoanMut ℓ' := by
    rintro (⟨id', w', hg', hc⟩ | ⟨B, hB, hc⟩)
    · by_cases hid : id' = id_l
      · subst hid; rw [State.set_self] at hg'; cases hg'
        rcases containsLoanMut_of_val_update hvu_l' hc with h0 | hlm
        · exact .inl ⟨id', v_rl₃, hget₃_l, h0⟩
        · simp [Val.containsLoanMut, hne] at hlm
      · rw [State.set_ne _ _ hid] at hg'; exact .inl ⟨id', w', hg', hc⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
  rcases hstep₂ hcm with ⟨id', w', hg', hc⟩ | ⟨B, hB, hc⟩
  · by_cases hid : id' = id_b
    · subst hid; rw [State.set_self] at hg'; cases hg'
      rcases containsLoanMut_of_val_update hvu_b₃ hc with h0 | hbm
      · exact .inl ⟨id', v_rb, hget_b, h0⟩
      · simp [Val.containsLoanMut, hv_nm] at hbm
    · rw [State.set_ne _ _ hid] at hg'; exact .inl ⟨id', w', hg', hc⟩
  · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩

private theorem activateReserved_containsBorrowShrRes_fwd {Ω Ω₃ Ω' : State} {h_loan h_borrow : Hole}
    {ℓ ℓ' : Loan} {τ τ_b : Ty} {v : Val}
    (hdisj : h_borrow.Disjoint h_loan)
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hborNotAbs : h_borrow.insideAbs = Bool.false) (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v))
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hne : ℓ' ≠ ℓ) (hbr : Ω.containsBorrowShrRes ℓ') :
    Ω'.containsBorrowShrRes ℓ' := by
  by_cases hv_br : v.containsBorrowShrRes ℓ' = Bool.true
  · obtain ⟨_, hlook₃_b⟩ := State.update_lookup_self hbor (.borrowMut ℓ v)
    rw [hupd₁] at hlook₃_b
    have hlook'_b : Ω'.lookup h_borrow = some (.borrowMut ℓ v) := by
      rw [State.lookup_of_update_disjoint ⟨hdisj.2, hdisj.1⟩ hupd₂]
      exact Option.some.inj hlook₃_b.1 ▸ hlook₃_b.2
    rw [State.containsBorrowShrRes_iff_anyValTree]
    exact State.AnyValTree.of_lookup hlook'_b (by
      have hp : 0 < v.treeSum (fBorShrRes ℓ') :=
        Nat.pos_of_ne_zero fun hz => by
          rw [← valContainsBorrowShrRes_eq, (Val.treeSum_fBorShrRes_zero_iff ℓ' v).mp hz] at hv_br
          cases hv_br
      simp only [Val.treeSum, fBorShrRes]; omega)
  · have hv_br_f : v.containsBorrowShrRes ℓ' = Bool.false := Bool.eq_false_iff.mpr hv_br
    obtain ⟨id_b, v_rb, v_rb₃, _, hget_b, hvl_b, hvu_b₃, rfl⟩ :=
      id_lookup_update_of_insideAbs_false hborNotAbs hbor hupd₁
    obtain ⟨id_l, v_rl₃, v_rl', _, hget₃_l, hvl_l₃, hvu_l', rfl⟩ :=
      id_lookup_update_of_insideAbs_false hloanNotAbs hlook₃ hupd₂
    have hstep₁ : Ω.containsBorrowShrRes ℓ' → (Ω.set id_b v_rb₃).containsBorrowShrRes ℓ' := by
      rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases hid : id' = id_b
        · subst hid; rw [hget_b] at hg; cases hg
          exact .inl ⟨id', v_rb₃, by rw [State.set_self],
            containsBorrowShrRes_of_val_lookup_update_false hvl_b hvu_b₃
              (by simp [Val.containsBorrowShrRes, hne]) hc⟩
        · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
    rcases hstep₁ hbr with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
    · by_cases hid : id' = id_l
      · subst hid; rw [hget₃_l] at hg; cases hg
        exact .inl ⟨id', v_rl', by rw [State.set_self],
          containsBorrowShrRes_of_val_lookup_update_false hvl_l₃ hvu_l'
            (by simpa [Val.containsBorrowShrRes] using hv_br_f) hc⟩
      · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩

private theorem list_perm_append_right_cancel {α : Type} {xs ys zs : List α}
    (hp : (xs ++ zs).Perm (ys ++ zs)) : xs.Perm ys := by
  classical
  rw [List.perm_iff_count] at hp ⊢
  intro a
  have h := hp a
  simp only [List.count_append] at h
  omega

private theorem valAllSymBs_lookup_nodup {v_r u : Val} {vh : ValHole}
    (hnd : (valAllSymBs v_r).Nodup) (hlk : v_r.lookup vh = some u) : (valAllSymBs u).Nodup := by
  induction v_r generalizing vh u with
  | symB _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact hnd
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact hnd
    · rw [Val.lookup_prepend] at hlk
      simp only [valAllSymBs, List.nodup_append] at hnd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlk <;> try contradiction
      · exact iha hnd.1 hlk
      · exact ihb hnd.2.1 hlk
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact hnd
    · rw [Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlk <;> try contradiction
      exact ih hnd hlk
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact hnd
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk

private theorem valSymBLinear_of_stateValSymBs_nodup {Ω : State} {id : Ident} {v_r u : Val} {vh : ValHole}
    (hnd : (stateValSymBs Ω).Nodup) (hget : Ω id = some v_r) (hlk : v_r.lookup vh = some u) :
    valSymBLinear u = Bool.true := by
  classical
  have hvr_nd : (valAllSymBs v_r).Nodup := by
    dsimp only [stateValSymBs] at hnd
    have hdel := (List.Perm.append_right _ (stateEnvSymBs_delete hget)).nodup_iff.mp hnd
    exact (List.nodup_append.mp (List.nodup_append.mp hdel).1).1
  simpa [valSymBLinear] using valAllSymBs_lookup_nodup hvr_nd hlk

private theorem nodup_stateValSymBs_disjoint_env {Ω : State} {id₁ id₂ : Ident} {v₁ v₂ : Val}
    (hnd : (stateValSymBs Ω).Nodup) (hg₁ : Ω id₁ = some v₁) (hg₂ : Ω id₂ = some v₂)
    (hne : id₁ ≠ id₂) (σ : SymId) (h₁ : σ ∈ valAllSymBs v₁) (h₂ : σ ∈ valAllSymBs v₂) : False := by
  classical
  dsimp only [stateValSymBs] at hnd
  have hdel₁ := (List.Perm.append_right _ (stateEnvSymBs_delete hg₁)).nodup_iff.mp hnd
  have hg₂' : Iris.Std.get? (Iris.Std.delete Ω.env id₁) id₂ = some v₂ := by
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
    split
    · next he => subst he; exact absurd rfl hne
    · exact hg₂
  have hdel₂ := (List.Perm.append_right _ ((stateEnvSymBs_delete hg₂').append_left _)).nodup_iff.mp hdel₁
  have hdisj := (List.nodup_append.mp (List.nodup_append.mp hdel₂).1).2.2
  exact hdisj σ h₁ σ (List.mem_append.mpr (.inl h₂)) rfl

private theorem nodup_stateValSymBs_disjoint_env_abs {Ω : State} {id : Ident} {v : Val}
    {B : RegionAbs} {w : Val} (hnd : (stateValSymBs Ω).Nodup)
    (hg : Ω id = some v) (hB : B ∈ Ω.abs) (hw : w ∈ B.vals)
    (σ : SymId) (h₁ : σ ∈ valAllSymBs v) (h₂ : σ ∈ valAllSymBs w) : False := by
  classical
  dsimp only [stateValSymBs] at hnd
  have hdel := (List.Perm.append_right _ (stateEnvSymBs_delete hg)).nodup_iff.mp hnd
  have hdisj := (List.nodup_append.mp hdel).2.2
  exact hdisj σ (List.mem_append.mpr (.inl h₁)) σ (List.mem_flatMap.mpr ⟨B, hB, List.mem_flatMap.mpr ⟨w, hw, h₂⟩⟩) rfl

private theorem valContainsSymB_of_val_findSharedLoan? {v w : Val} {ℓ : Loan} {σ : SymId}
    (hf : v.findSharedLoan? ℓ = some w) (hc : valContainsSymB σ w = Bool.true) :
    valContainsSymB σ v = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih (by simpa [Val.findSharedLoan?] using hf)
  | loanShr ℓ' a ih =>
    simp only [Val.findSharedLoan?] at hf
    split at hf
    · cases hf; simpa [valContainsSymB] using hc
    · exact ih hf
  | pair a b iha ihb =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases hfa : a.findSharedLoan? ℓ with
    | some _ => rw [hfa] at hf; cases hf; simp [valContainsSymB, iha hfa]
    | none => rw [hfa] at hf; simp [valContainsSymB, ihb hf]

private theorem mem_valAllSymBs_of_val_findSharedLoan? {v w : Val} {ℓ : Loan} {σ : SymId}
    (hf : v.findSharedLoan? ℓ = some w) (hm : σ ∈ valAllSymBs w) : σ ∈ valAllSymBs v :=
  mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_findSharedLoan? hf (mem_valAllSymBs_iff.mp hm))

private theorem valContainsOwnedSymB_false_of_findSharedLoan? {v w : Val} {ℓ : Loan} {σ : SymId}
    (hlin : valSymBLinear v = Bool.true) (hf : v.findSharedLoan? ℓ = some w)
    (hm : σ ∈ valAllSymBs w) : valContainsOwnedSymB σ v = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | loanShr _ _ => rfl
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    exact ih hlin (by simpa [Val.findSharedLoan?] using hf)
  | pair a b iha ihb =>
    have hlin_a : valSymBLinear a = Bool.true := decide_eq_true (List.nodup_append.mp (of_decide_eq_true hlin)).1
    have hlin_b : valSymBLinear b = Bool.true := decide_eq_true (List.nodup_append.mp (of_decide_eq_true hlin)).2.1
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases hfa : a.findSharedLoan? ℓ with
    | some _ =>
      rw [hfa] at hf; cases hf
      have hnb : valContainsOwnedSymB σ b = Bool.false := Bool.eq_false_iff.mpr fun ho =>
        valSymBLinear_pair_disjoint_sym hlin σ (mem_valAllSymBs_of_val_findSharedLoan? hfa hm)
          (mem_valAllSymBs_iff.mpr (valContainsOwnedSymB_imp ho))
      simp [valContainsOwnedSymB, iha hlin_a hfa, hnb]
    | none =>
      rw [hfa] at hf
      have hna : valContainsOwnedSymB σ a = Bool.false := Bool.eq_false_iff.mpr fun ho =>
        valSymBLinear_pair_disjoint hlin σ (mem_valAllSymBs_of_val_findSharedLoan? hf hm)
          (mem_valAllSymBs_iff.mpr (valContainsOwnedSymB_imp ho))
      simp [valContainsOwnedSymB, hna, ihb hlin_b hf]

private theorem insideSharedValue_prepend (δ : ValStep) (vh : ValHole) :
    (Hole.ValHole.prepend δ vh).insideSharedValue = (if δ = .loanShr then Bool.true else vh.insideSharedValue) := by
  induction vh with
  | here => cases δ <;> rfl
  | step vh δ' ih =>
    cases δ' <;> simp only [Hole.ValHole.prepend, ValHole.insideSharedValue, ih]
    · split <;> rfl
    · split <;> rfl
    · split <;> rfl
    · split <;> rfl
    · split <;> rfl
    · split <;> rfl

private theorem valContainsOwnedSymB_false_of_findSharedLoan?_lookup
    {v_r v w : Val} {vh : ValHole} {ℓ ℓ' : Loan} {σ : SymId}
    (hlin : valSymBLinear v_r = Bool.true)
    (hlook : v_r.lookup vh = some (.loanShr ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false)
    (hne : ℓ' ≠ ℓ)
    (hf : v_r.findSharedLoan? ℓ' = some w)
    (hc : valContainsSymB σ w = Bool.true) :
    valContainsOwnedSymB σ v = Bool.false := by
  have hm : σ ∈ valAllSymBs w := mem_valAllSymBs_iff.mpr hc
  suffices H : ∀ (vh : ValHole) {v_r : Val}, valSymBLinear v_r = Bool.true →
      v_r.lookup vh = some (.loanShr ℓ v) → vh.insideSharedValue = Bool.false →
      v_r.findSharedLoan? ℓ' = some w → valContainsOwnedSymB σ v = Bool.false from
    H vh hlin hlook hnotShr hf
  intro vh
  refine agHole_prepend_induction
    (motive := fun vh => ∀ {v_r : Val}, valSymBLinear v_r = Bool.true →
      v_r.lookup vh = some (.loanShr ℓ v) → vh.insideSharedValue = Bool.false →
      v_r.findSharedLoan? ℓ' = some w → valContainsOwnedSymB σ v = Bool.false)
    (fun {v_r} hlin hlook _ hf => by
      simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook
      have hfv : v.findSharedLoan? ℓ' = some w := by
        simpa [Val.findSharedLoan?, beq_false_of_ne hne.symm] using hf
      exact valContainsOwnedSymB_false_of_findSharedLoan?
        (by simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin) hfv hm)
    (fun δ₀ vh' ih {v_r} hlin hlook hnotShr hf => by
      rw [Val.lookup_prepend] at hlook
      rw [insideSharedValue_prepend] at hnotShr
      have hnotShr' : vh'.insideSharedValue = Bool.false := by split at hnotShr <;> simp_all
      cases δ₀ with
      | fst =>
        cases v_r with
        | pair a b =>
          simp only [Val.lookup, Option.bind_some] at hlook
          have hlin_a : valSymBLinear a = Bool.true := decide_eq_true (List.nodup_append.mp (of_decide_eq_true hlin)).1
          simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
          cases hfa : a.findSharedLoan? ℓ' with
          | some _ => rw [hfa] at hf; cases hf; exact ih hlin_a hlook hnotShr' hfa
          | none =>
            rw [hfa] at hf
            exact Bool.eq_false_iff.mpr fun ho =>
              valSymBLinear_pair_disjoint hlin σ (mem_valAllSymBs_of_val_findSharedLoan? hf hm)
                (mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hlook
                  (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho)))
        | _ => simp [Val.lookup] at hlook
      | snd =>
        cases v_r with
        | pair a b =>
          simp only [Val.lookup, Option.bind_some] at hlook
          have hlin_b : valSymBLinear b = Bool.true := decide_eq_true (List.nodup_append.mp (of_decide_eq_true hlin)).2.1
          simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
          cases hfa : a.findSharedLoan? ℓ' with
          | some _ =>
            rw [hfa] at hf; cases hf
            exact Bool.eq_false_iff.mpr fun ho =>
              valSymBLinear_pair_disjoint_sym hlin σ (mem_valAllSymBs_of_val_findSharedLoan? hfa hm)
                (mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hlook
                  (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho)))
          | none => rw [hfa] at hf; exact ih hlin_b hlook hnotShr' hf
        | _ => simp [Val.lookup] at hlook
      | left =>
        cases v_r with
        | left a _ =>
          simp only [Val.lookup, Option.bind_some] at hlook
          have hlin_a : valSymBLinear a = Bool.true := by
            simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin
          exact ih hlin_a hlook hnotShr' (by simpa [Val.findSharedLoan?] using hf)
        | _ => simp [Val.lookup] at hlook
      | right =>
        cases v_r with
        | right a _ =>
          simp only [Val.lookup, Option.bind_some] at hlook
          have hlin_a : valSymBLinear a = Bool.true := by
            simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin
          exact ih hlin_a hlook hnotShr' (by simpa [Val.findSharedLoan?] using hf)
        | _ => simp [Val.lookup] at hlook
      | borrowMut =>
        cases v_r with
        | borrowMut _ a =>
          simp only [Val.lookup, Option.bind_some] at hlook
          have hlin_a : valSymBLinear a = Bool.true := by
            simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin
          exact ih hlin_a hlook hnotShr' (by simpa [Val.findSharedLoan?] using hf)
        | _ => simp [Val.lookup] at hlook
      | loanShr => simp at hnotShr)
    vh

private theorem stateValSymBs_update_env_diff {Ω Ω' : State} {h : Hole} {u w : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') :
    (stateValSymBs Ω' ++ valAllSymBs u).Perm (stateValSymBs Ω ++ valAllSymBs w) := by
  obtain ⟨id, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  have hv_perm : (valAllSymBs v_r' ++ valAllSymBs u).Perm (valAllSymBs v_r ++ valAllSymBs w) :=
    valAllSymBs_update_perm hvl hvu
  dsimp only [stateValSymBs, State.set]
  have hcount : ∀ σ,
      (valAllSymBs v_r' ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs u).count σ =
      (valAllSymBs v_r ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs w).count σ := by
    intro σ
    have hc := List.perm_iff_count.mp hv_perm σ
    simp only [List.count_append] at hc ⊢
    omega
  have h1 : (stateEnvSymBs (Iris.Std.insert Ω.env id v_r') ++
      Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs u).Perm
      (valAllSymBs v_r' ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs u) :=
    (stateEnvSymBs_insert_delete.append_right _).append_right _
  have h2 : (valAllSymBs v_r' ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
      Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs u).Perm
      (valAllSymBs v_r ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs w) :=
    List.perm_iff_count.mpr hcount
  have h3 : (valAllSymBs v_r ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
      Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs w).Perm
      (stateEnvSymBs Ω.env ++ Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs w) :=
    ((stateEnvSymBs_delete hget).symm.append_right _).append_right _
  exact (h1.trans h2).trans h3

private theorem stateValSymBs_update_env_perm {Ω Ω' : State} {h : Hole} {u w : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') (hp : (valAllSymBs w).Perm (valAllSymBs u)) :
    (stateValSymBs Ω').Perm (stateValSymBs Ω) := by
  obtain ⟨id, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  have hv_perm : (valAllSymBs v_r' ++ valAllSymBs u).Perm (valAllSymBs v_r ++ valAllSymBs u) :=
    (valAllSymBs_update_perm hvl hvu).trans (List.Perm.append_left _ hp)
  have hv_r_perm : (valAllSymBs v_r').Perm (valAllSymBs v_r) :=
    list_perm_append_right_cancel hv_perm
  dsimp only [stateValSymBs, State.set]
  exact ((stateEnvSymBs_insert_delete.trans (hv_r_perm.append_right _)).trans
    (stateEnvSymBs_delete hget).symm).append_right _

private theorem activateReserved_finish {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym_old S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv fracsEnv' loanFracsEnv loanFracsEnv' : Ident → FracMap}
    {fracsReq fracsOut : AbsId → FracMap} {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω Ω₃ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole} {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hExt' : ExtSymCtxPin S_sym_ext S_sym Ω')
    (hwf' : ReorgWF Ω' ρ) (hfacts : ActivateReservedFacts Ω Ω' h_loan h_borrow ℓ v)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hborNotAbs : h_borrow.insideAbs = Bool.false) (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v))
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup)
    (hsb_nd : (stateValSymBs Ω).Nodup)
    (hsb_dom : ∀ σ ∈ stateValSymBs Ω, (S_sym_old σ).isSome = Bool.true)
    (hproj_dom : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, (S_sym_old p.symId).isSome = Bool.true)
    (hsym_dom_step : ∀ σ, (S_sym_old σ).isSome = Bool.true → (S_sym σ).isSome = Bool.true)
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ', (f_pool ℓ').isSome = Bool.true → ℓ' ∈ ls_pool)
    (hpool_res : ∀ ℓ', Ω.containsLoanShr ℓ' → optFracIsPos (f_pool ℓ'))
    (hshr_e : ∀ ℓ', (∃ id' u', Ω id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) →
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) ℓ' =
        foldEnvFrac Ω.env loanFracsEnv ℓ')
    (hshr_a : ∀ ℓ' A, A ∈ Ω.abs → A.containsLoanShr ℓ' = Bool.true →
      optQpLe (fracsReq A.absId ℓ')
        (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) ℓ'))
    (hqt : ∀ ℓ' q', qTargets ℓ' = some q' → Ω.containsBorrowShrRes ℓ' ∧ ¬ Ω.containsLoanShr ℓ' ∧
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) ℓ' = some q')
    (hS : ∀ ℓ', ((FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv)
      (foldAbsFrac Ω.abs fracsOut))) ℓ').isSome = Bool.true →
      (S ℓ').isSome = Bool.true)
    (hval : ∀ ℓ' v_shr, ℓ' ≠ ℓ → Ω.findSharedLoanVal? ℓ' = some v_shr →
      ∃ u_pl hv_s, S ℓ' = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧ ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym_old)
    (hval_sym : ∀ ℓ' w, ℓ' ≠ ℓ → Ω.findSharedLoanVal? ℓ' = some w →
      ∀ {u_pl hv_s}, ValMatchesLLBCShr L S ρ.vars w u_pl hv_s S_sym_old →
        ValMatchesLLBCShr L S ρ.vars w u_pl hv_s S_sym)
    (hagree : ShrCtxLocalEvalAgree qTargets Ω ρ.vars S)
    (hL_ext : ∀ ℓ' ℓ_pl, L_ext ℓ' = some ℓ_pl →
      Ω.containsLoan ℓ' ∧ ¬ Ω.containsLoanShr ℓ' ∧ ¬ Ω.containsLoanMut ℓ' ∧ L ℓ' = ℓ_pl)
    (hS_ext : ∀ ℓ' us, S_ext ℓ' = some us → (qTargets ℓ').isSome = Bool.true ∧ S ℓ' = some us)
    (habs_eq : Ω'.abs = Ω.abs)
    (hfold_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω'.env fracsEnv' ℓ' = foldEnvFrac Ω.env fracsEnv ℓ')
    (hfold_l_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω'.env loanFracsEnv' ℓ' = foldEnvFrac Ω.env loanFracsEnv ℓ') :
    ([∗map] id' ↦ w' ∈ Ω'.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv' loanFracsEnv' id' w') ∗
      OwnAbsList γt M L S S_sym ρ fracsReq fracsOut Ω.abs ∗
      shrTokBag γt L S (fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ') ls_pool ∗
      symRawShrBagOf γt S_sym (stateValSymBs Ω) ⊢
        ⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω' ρ S_sym_ext := by
  iintro ⟨Henv', Habs, Hpool', Hsb⟩
  have hsb_perm₁ : (stateValSymBs Ω₃).Perm (stateValSymBs Ω ++ valAllSymBs v) := by
    simpa [valAllSymBs] using stateValSymBs_update_env_diff hborNotAbs hbor hupd₁
  have hsb_perm₂ : (stateValSymBs Ω' ++ valAllSymBs v).Perm (stateValSymBs Ω₃) := by
    simpa [valAllSymBs] using stateValSymBs_update_env_diff hloanNotAbs hlook₃ hupd₂
  have hsb_perm : (stateValSymBs Ω').Perm (stateValSymBs Ω) :=
    list_perm_append_right_cancel (hsb_perm₂.trans hsb_perm₁)
  have hsb_nd' : (stateValSymBs Ω').Nodup := hsb_perm.nodup_iff.mpr hsb_nd
  have hsb_dom' : ∀ σ ∈ stateValSymBs Ω', (S_sym σ).isSome = Bool.true :=
    fun σ hm => hsym_dom_step σ (hsb_dom σ (hsb_perm.subset hm))
  have hproj_dom' : ∀ A ∈ Ω'.abs, ∀ p ∈ A.projs, (S_sym p.symId).isSome = Bool.true :=
    fun A hA p hp => hsym_dom_step p.symId (hproj_dom A (by simpa [habs_eq] using hA) p hp)
  ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs Ω') $$ [Hsb]
  · iapply (symRawShrBagOf_perm hsb_perm.symm) $$ Hsb
  icases (OwnIdEntry.bigSepM_frac_eq_none hfacts.envNoBr) $$ Henv' with ⟨%hfracsEnv'_ℓ, Henv'⟩
  have habs_no_br : ∀ A ∈ Ω.abs, A.containsBorrowShrRes ℓ = Bool.false := fun A hA =>
    Bool.eq_false_iff.mpr fun hc => by
      have hl := regionAbs_containsLoan_of_containsBorrowShrRes hc
      rw [hfacts.absNoLoan A hA] at hl; cases hl
  icases (OwnAbsList.bigSepL_frac_eq_none habs_no_br) $$ Habs with ⟨%hfracsOut_ℓ, Habs⟩
  have hΩ'_no_shr := activateReserved_no_loanShr' hfacts habs_eq
  have hℓ_has_shr : Ω.containsLoanShr ℓ :=
    (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
      (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr]))
  have hΩ'_no_br : ¬ Ω'.containsBorrowShrRes ℓ := by
    rintro (⟨id', w', hg', hc⟩ | ⟨A, hA', hc⟩)
    · rw [← valContainsBorrowShrRes_eq_containsBorrowShrRes, hfacts.envNoBr id' w' hg'] at hc; cases hc
    · rw [habs_no_br A (habs_eq ▸ hA')] at hc; cases hc
  let S' := S.put ℓ none
  let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
  have hft_ℓ : FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω'.env fracsEnv')
      (foldAbsFrac Ω'.abs fracsOut)) ℓ = none := by
    have hfp : f_pool' ℓ = none := by simp [f_pool']
    have he := foldEnvFrac_eval_none hfracsEnv'_ℓ
    have ha := foldAbsFrac_eval_none (fun A hA => hfracsOut_ℓ A (habs_eq ▸ hA))
    dsimp only [FracMap.add]; rw [hfp, he, ha]; rfl
  have hft_ne : ∀ ℓ', ℓ' ≠ ℓ →
      FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω'.env fracsEnv')
        (foldAbsFrac Ω'.abs fracsOut)) ℓ' =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv)
        (foldAbsFrac Ω.abs fracsOut)) ℓ' := by
    intro ℓ' hne
    have hfp : f_pool' ℓ' = f_pool ℓ' := by simp [f_pool', hne]
    dsimp only [FracMap.add]; rw [hfp, hfold_ne ℓ' hne, habs_eq]
  have hcls_back : ∀ ℓ', Ω'.containsLoanShr ℓ' → ℓ' ≠ ℓ ∧ Ω.containsLoanShr ℓ' := by
    rintro ℓ' (⟨id', w', hg', hcs⟩ | ⟨A, hA', hcs⟩)
    · obtain ⟨hne, id₀, w₀, hg₀, hcs₀⟩ := activateReserved_containsLoanShr_back hbor hborNotAbs
        hloanNotAbs hvalid hupd₁ hlook₃ hupd₂ hfacts.envNoLoanShr hg' hcs
      exact ⟨hne, .inl ⟨id₀, w₀, hg₀, hcs₀⟩⟩
    · have hA₀ : A ∈ Ω.abs := habs_eq ▸ hA'
      refine ⟨fun heq => ?_, .inr ⟨A, hA₀, hcs⟩⟩
      subst heq; rw [RegionAbs.containsLoanShr_false_of_containsLoan_false (hfacts.absNoLoan A hA₀)] at hcs; cases hcs
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateFrameAt OwnStateWith
  iexists L, S', S_sym, uMap, fracsEnv', loanFracsEnv', fracsReq, fracsOut, f_pool', ls_pool
  isplitl []; · ipureintro; exact hExt'
  isplitl []
  · ipureintro
    refine ⟨by simpa [habs_eq] using hnd, hsb_nd', hsb_dom', hproj_dom', hls, fun ℓ' hs => ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hfacts.agree' hagree, ?_, ?_⟩
    · by_cases h : ℓ' = ℓ
      · subst h; simp [f_pool'] at hs
      · exact hcov ℓ' (by simpa [f_pool', h] using hs)
    · intro ℓ' hc'
      obtain ⟨hne, hc₀⟩ := hcls_back ℓ' hc'
      simpa [f_pool', hne] using hpool_res ℓ' hc₀
    · rintro ℓ' ⟨id', w', hg', hcs⟩
      obtain ⟨hne, id₀, w₀, hg₀, hcs₀⟩ := activateReserved_containsLoanShr_back hbor hborNotAbs
        hloanNotAbs hvalid hupd₁ hlook₃ hupd₂ hfacts.envNoLoanShr hg' hcs
      rw [hft_ne ℓ' hne, hfold_l_ne ℓ' hne]; exact hshr_e ℓ' ⟨id₀, w₀, hg₀, hcs₀⟩
    · intro ℓ' A hA hcs
      have hA₀ : A ∈ Ω.abs := habs_eq ▸ hA
      have hne : ℓ' ≠ ℓ := (hcls_back ℓ' (.inr ⟨A, hA, hcs⟩)).1
      rw [hft_ne ℓ' hne]; exact hshr_a ℓ' A hA₀ hcs
    · intro ℓ' q' hq
      obtain ⟨hbr_ℓ', hno_ℓ', hft_ℓ'⟩ := hqt ℓ' q' hq
      have hne : ℓ' ≠ ℓ := fun heq => hno_ℓ' (heq ▸ hℓ_has_shr)
      exact ⟨activateReserved_containsBorrowShrRes_fwd hfacts.disjoint hbor hborNotAbs hloanNotAbs
        hupd₁ hlook₃ hupd₂ hne hbr_ℓ',
        fun hc' => hno_ℓ' (hcls_back ℓ' hc').2, by rw [hft_ne ℓ' hne]; exact hft_ℓ'⟩
    · intro ℓ' hs
      change (FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω'.env fracsEnv')
        (foldAbsFrac Ω'.abs fracsOut)) ℓ').isSome = Bool.true at hs
      have hne : ℓ' ≠ ℓ := fun h => by subst h; rw [hft_ℓ] at hs; simp at hs
      rw [hft_ne ℓ' hne] at hs
      simpa [S', ShrCtx.put, hne] using hS ℓ' hs
    · intro ℓ' v_shr hf'
      have hne : ℓ' ≠ ℓ := fun heq => by subst heq; rw [hfacts.findSelf] at hf'; cases hf'
      obtain ⟨u_pl, hv_s, hSℓ', hno_ls, hvm⟩ := hval ℓ' v_shr hne ((hfacts.findNe ℓ' hne).symm.trans hf')
      refine ⟨u_pl, hv_s, by simpa [S', ShrCtx.put, hne] using hSℓ', hno_ls,
        ValMatchesLLBCShr.congr_shrCtx_shrOnly (fun ℓ₀ hc => ?_) (fun ℓ₀ hc => ?_)
          (hval_sym ℓ' v_shr hne ((hfacts.findNe ℓ' hne).symm.trans hf') hvm)⟩
      · have hne₀ : ℓ₀ ≠ ℓ := fun heq => hΩ'_no_shr (heq ▸ containsLoanShr_of_findSharedLoanVal? hf' hc)
        simp [S', hne₀]
      · have hne₀ : ℓ₀ ≠ ℓ := fun heq => hΩ'_no_br (heq ▸ containsBorrowShrRes_of_findSharedLoanVal? hf' hc)
        simp [S', hne₀]
    · intro ℓ' ℓ_pl hLe
      obtain ⟨hcl, hncs, hncm, hL_eq⟩ := hL_ext ℓ' ℓ_pl hLe
      have hne : ℓ' ≠ ℓ := fun heq => hncs (heq ▸ hℓ_has_shr)
      exact ⟨activateReserved_containsLoan_fwd hfacts.disjoint hbor hborNotAbs hloanNotAbs
        hupd₁ hlook₃ hupd₂ hne hcl,
        fun hc' => hncs (hcls_back ℓ' hc').2,
        fun hcm' => hncm (activateReserved_containsLoanMut_back hbor hborNotAbs hloanNotAbs hvalid
          hupd₁ hlook₃ hupd₂ hne hcm'),
        hL_eq⟩
    · intro ℓ' us hSe
      obtain ⟨hq_some, hS_eq⟩ := hS_ext ℓ' us hSe
      cases hq' : qTargets ℓ' with
      | none => rw [hq'] at hq_some; cases hq_some
      | some q' =>
        have hne : ℓ' ≠ ℓ := fun heq => (hqt ℓ' q' hq').2.1 (heq ▸ hℓ_has_shr)
        exact ⟨rfl, by simpa [S', ShrCtx.put, hne] using hS_eq⟩
  isplitl [Henv']
  · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg =>
      OwnIdEntry.congr_shrCtx_shrOnly
        (fun ℓ' hcs => by
          have hne : ℓ' ≠ ℓ := fun h => by subst h; rw [hfacts.envNoLoanShr id' w' hg] at hcs; cases hcs
          simp [S', hne])
        (fun ℓ' hbr => by
          have hne : ℓ' ≠ ℓ := fun h => by subst h; rw [hfacts.envNoBr id' w' hg] at hbr; cases hbr
          simp [S', hne])) $$ Henv'
  isplitl [Habs]
  · rw [habs_eq]
    iapply (OwnAbsList.congr_shrCtx fun A hA ℓ' hcl => by
      have hne : ℓ' ≠ ℓ := fun h => by
        subst h; rw [hfacts.absNoLoan A hA] at hcl; cases hcl
      simp [S', hne]) $$ Habs
  isplitl [Hpool']
  · iapply (shrTokBag_congr_shrCtx fun ℓ' _ hs => by
      have hne : ℓ' ≠ ℓ := fun h => by subst h; simp only [beq_self_eq_true, ↓reduceIte] at hs; cases hs
      simp [S', hne]) $$ Hpool'
  · iexact Hsb'

private theorem FracMap.add_empty_left (f : FracMap) : FracMap.add FracMap.empty f = f := by
  funext ℓ; rfl

private theorem Val.containsLoanShr_of_lookup {v : Val} {vh : ValHole} {ℓ : Loan} {w : Val}
    (hlook : v.lookup vh = some (.loanShr ℓ w)) : v.containsLoanShr ℓ = Bool.true := by
  induction v generalizing vh with
  | loanShr ℓ₀ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook
      simp [Val.containsLoanShr, hlook.1]
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;> try contradiction
      simp [Val.containsLoanShr, ih hlook]
  | pair _ _ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;> try contradiction
      · simp [Val.containsLoanShr, ih₀ hlook]
      · simp [Val.containsLoanShr, ih₁ hlook]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;> try contradiction
      exact ih hlook
  | _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

private theorem Val.isBot_false_of_lookup_ne_bot {v u : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u) (hu : u.isBot = Bool.false) : v.isBot = Bool.false := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hu
  · rw [Val.lookup_prepend] at hlook
    cases v with
    | bot _ => cases δ₀ <;> simp [Val.lookup] at hlook
    | _ => rfl

private theorem OwnStateFrameAt.destr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {Ω : State} {ρ : SemEnv Eff}
    {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext ⊢
      ∃ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (uMap : Unnamed → Option LLBC.Unnamed)
        (fracsEnv loanFracsEnv : Ident → FracMap) (fracsReq fracsOut : AbsId → FracMap)
        (f_pool : FracMap) (ls_pool : List Loan),
        ⌜ExtSymCtxPin S_sym_ext S_sym Ω⌝ ∗
        ⌜(Ω.abs.map RegionAbs.absId).Nodup ∧
         (stateValSymBs Ω).Nodup ∧
         (∀ σ ∈ stateValSymBs Ω, (S_sym σ).isSome = Bool.true) ∧
         (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, (S_sym p.symId).isSome = Bool.true) ∧
         ls_pool.Nodup ∧
         (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
         (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
         (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
           FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) ℓ =
             foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
         (∀ ℓ A, A ∈ Ω.abs → A.containsLoanShr ℓ = Bool.true →
           optQpLe (fracsReq A.absId ℓ)
             (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) ℓ)) ∧
         (∀ ℓ q, qTargets ℓ = some q → Ω.containsBorrowShrRes ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧
           FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) ℓ = some q) ∧
         (∀ ℓ, (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv)
           (foldAbsFrac Ω.abs fracsOut)) ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
         (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
           ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
             ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
         ShrCtxLocalEvalAgree qTargets Ω ρ.vars S ∧
         (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
           Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
         (∀ ℓ us, S_ext ℓ = some us →
           (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us)⌝ ∗
        ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ∗
        OwnAbsList γt M L S S_sym ρ fracsReq fracsOut Ω.abs ∗
        shrTokBag γt L S f_pool ls_pool ∗
        symRawShrBagOf γt S_sym (stateValSymBs Ω) := by
  unfold OwnStateFrameAt OwnStateWith; exact .rfl

private theorem llbcVal_update_idem {v v' : LLBC.Val} {vh : LLBC.ValHole} {w₁ : LLBC.Val}
    (hupd : v.update vh w₁ = some v') (w₂ : LLBC.Val) :
    v'.update vh w₂ = v.update vh w₂ := by
  induction vh generalizing w₁ w₂ v' with
  | here => simp [LLBC.Val.update] at hupd ⊢
  | step vh δ ih =>
    cases δ <;> simp only [LLBC.Val.update] at hupd ⊢
    all_goals
      split at hupd <;> try contradiction
      simp [LLBC.Val.lookup_of_update hupd, ih hupd]

private theorem env_other_containsLoanShr_false {Ω : State} {ℓ : Loan} {id₀ id : Ident} {v_r w : Val}
    (hu : Ω.UniqueLoanShr) (hid₀ : Ω id₀ = some v_r) (hc₀ : v_r.containsLoanShr ℓ = Bool.true)
    (hne : id ≠ id₀) (hw : Ω id = some w) : w.containsLoanShr ℓ = Bool.false :=
  Bool.eq_false_iff.mpr fun hc => by
    have hpos₀ : 1 ≤ v_r.countLoanShr ℓ := Val.containsLoanShr_iff_countLoanShr_pos.mp hc₀
    have hpos : 0 < w.countLoanShr ℓ := Val.containsLoanShr_iff_countLoanShr_pos.mp hc
    have hz : w.countLoanShr ℓ = 0 := (hu ℓ).2.1 id₀ id v_r w (Ne.symm hne) hid₀ hw hpos₀
    omega

private theorem RegionAbs.containsBorrowShrRes_false_of_containsLoan_false
    {A : RegionAbs} {ℓ : Loan} (ha : A.containsLoan ℓ = Bool.false) :
    A.containsBorrowShrRes ℓ = Bool.false :=
  Bool.eq_false_iff.mpr fun hbr => by
    have h1 : A.containsLoan ℓ = Bool.true := by
      simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hbr
      simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
      obtain ⟨u, hu, hb⟩ := hbr; refine Or.inl ⟨u, hu, ?_⟩; clear hu
      induction u with
      | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
        simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb; simp [Val.containsLoan]
      | borrowMut _ _ ih | loanShr _ _ ih =>
        simp only [Val.containsBorrowShrRes] at hb; simp [Val.containsLoan, ih hb]
      | left _ _ ih | right _ _ ih => simpa [Val.containsBorrowShrRes, Val.containsLoan] using ih hb
      | pair _ _ ih₀ ih₁ =>
        simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hb
        simp only [Val.containsLoan, Bool.or_eq_true]
        exact hb.elim (fun h => Or.inl (ih₀ h)) (fun h => Or.inr (ih₁ h))
      | _ => simp [Val.containsBorrowShrRes] at hb
    rw [ha] at h1; cases h1

private theorem Val.lookup_of_update_self {v v' w : Val} {vh : ValHole}
    (hupd : v.update vh w = some v') : v'.lookup vh = some w := by
  induction vh generalizing w v' with
  | here => simp [Val.update, Val.lookup] at hupd ⊢; exact hupd.symm
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd <;> split at hupd <;> try contradiction
    all_goals simp [Val.lookup, ih hupd]

private theorem Val.update_idem {v v' : Val} {vh : ValHole} {w₁ : Val}
    (hupd : v.update vh w₁ = some v') (w₂ : Val) :
    v'.update vh w₂ = v.update vh w₂ := by
  induction vh generalizing w₁ w₂ v' with
  | here => simp [Val.update] at hupd ⊢
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd ⊢
    all_goals
      split at hupd <;> try contradiction
      simp [Val.lookup_of_update_self hupd, ih hupd]

private theorem OwnValLoanFrac.loanShr_shrCtx_some {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {fb fl : FracMap} {ℓ : Loan} {v : Val} {u_llbc : LLBC.Val} {hu : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl (.loanShr ℓ v) u_llbc hu S_sym ⊢
      ⌜∃ u_pl, S ℓ = some (u_pl, hu)⌝ ∗
      OwnValLoanFrac γt L S ρ fb fl (.loanShr ℓ v) u_llbc hu S_sym := by
  have hp : OwnValLoanFrac (GF := GF) γt L S ρ fb fl (.loanShr ℓ v) u_llbc hu S_sym ⊢
      ⌜∃ u_pl, S ℓ = some (u_pl, hu)⌝ := by
    dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %_, %v_in, %_, ⟨_, _, %hS, _⟩, _⟩
    ipureintro; exact ⟨v_in.stripShrLoans, hS⟩
  iintro H; icases (BI.and_intro hp .rfl) $$ H with ⟨#Hs, H⟩; iframe Hs H

private theorem valContainsBorrowShrRes_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hc : valContainsBorrowShrRes ℓ u = Bool.true) :
    valContainsBorrowShrRes ℓ v = Bool.true := by
  rw [valContainsBorrowShrRes_eq_containsBorrowShrRes] at hc ⊢
  induction vh generalizing u with
  | here => simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hc
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> split at hlook <;> try contradiction
    · rename_i hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hc])
    · rename_i hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hc])
    · rename_i hl; cases hlook; exact ih hl (by simpa [Val.containsBorrowShrRes] using hc)
    · rename_i hr; cases hlook; exact ih hr (by simpa [Val.containsBorrowShrRes] using hc)
    · rename_i hb; cases hlook; exact ih hb (by simpa [Val.containsBorrowShrRes] using hc)
    · rename_i hs; cases hlook; exact ih hs (by simpa [Val.containsBorrowShrRes] using hc)

private theorem valContainsBorrowShrRes_le_of_update {z z₁ z₂ u₁ u₂ : Val} {vh : ValHole} {ℓ : Loan}
    (hu₁ : z.update vh u₁ = some z₁) (hu₂ : z.update vh u₂ = some z₂)
    (hle : valContainsBorrowShrRes ℓ u₁ = Bool.true → valContainsBorrowShrRes ℓ u₂ = Bool.true)
    (hc₁ : valContainsBorrowShrRes ℓ z₁ = Bool.true) :
    valContainsBorrowShrRes ℓ z₂ = Bool.true := by
  induction z generalizing vh z₁ z₂ with
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hu₁ hu₂; subst hu₁ hu₂; exact hle hc₁
    · rw [Val.update_prepend] at hu₁ hu₂
      cases δ <;> simp only [Option.map_eq_some_iff] at hu₁ hu₂ <;> try contradiction
      · obtain ⟨a₁, ha₁, rfl⟩ := hu₁; obtain ⟨a₂, ha₂, rfl⟩ := hu₂
        simp only [valContainsBorrowShrRes, Bool.or_eq_true] at hc₁ ⊢
        exact hc₁.imp (iha ha₁ ha₂) id
      · obtain ⟨b₁, hb₁, rfl⟩ := hu₁; obtain ⟨b₂, hb₂, rfl⟩ := hu₂
        simp only [valContainsBorrowShrRes, Bool.or_eq_true] at hc₁ ⊢
        exact hc₁.imp id (ihb hb₁ hb₂)
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hu₁ hu₂; subst hu₁ hu₂; exact hle hc₁
    · rw [Val.update_prepend] at hu₁ hu₂
      cases δ <;> simp only [Option.map_eq_some_iff] at hu₁ hu₂ <;> try contradiction
      obtain ⟨a₁, ha₁, rfl⟩ := hu₁; obtain ⟨a₂, ha₂, rfl⟩ := hu₂
      simpa [valContainsBorrowShrRes] using ih ha₁ ha₂ (by simpa [valContainsBorrowShrRes] using hc₁)
  | _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hu₁ hu₂; subst hu₁ hu₂; exact hle hc₁
    · rw [Val.update_prepend] at hu₁; cases δ <;> cases hu₁

private theorem containsLoanShr_false_of_valHasNoLoanShr {v : Val}
    (h : valHasNoLoanShr v = Bool.true) (ℓ : Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | loanShr _ _ _ => simp [valHasNoLoanShr] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [valHasNoLoanShr, Bool.and_eq_true] at h
    simp [Val.containsLoanShr, ih₀ h.1, ih₁ h.2]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simp only [valHasNoLoanShr] at h
    simpa [Val.containsLoanShr] using ih h
  | _ => simp [Val.containsLoanShr]

private theorem activateReserved_same_id_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} (hsub : ↑LLBC.Iris.syncN ⊆ M)
    {Ω Ω₃ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hwf : ReorgWF Ω ρ) (hu : Ω.UniqueLoanShr) (hwf' : ReorgWF Ω' ρ)
    (hfacts : ActivateReservedFacts Ω Ω' h_loan h_borrow ℓ v)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v))
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hsize : v.sizeof = τ.sizeof) (hr_eq : h_loan.root = h_borrow.root) :
    OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt M
        iprop(⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ρ S_sym_ext) := by
  obtain ⟨id₀, v_rb, v_rb₃, hr_b, hget, hvl_b, hvu_b₃, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hborNotAbs hbor hupd₁
  obtain ⟨id_l, v_rl₃, v_r', hr_l, hget₃, hvl_l₃, hvu_l', rfl⟩ :=
    id_lookup_update_of_insideAbs_false hloanNotAbs hlook₃ hupd₂
  have hid_eq : id_l = id₀ := by rw [← hr_eq, hr_l] at hr_b; cases hr_b; rfl
  subst id_l; rw [State.set_self] at hget₃; cases hget₃
  have hvl_l : v_rb.lookup (holeToValHole h_loan) = some (.loanShr ℓ v) := by
    have hl := hloan; rw [State.lookup_eq_root_valLookup] at hl
    simpa [Hole.ofRoot, hr_l, State.lookup, hget] using hl
  obtain ⟨v_rmid, hvu_mid⟩ : ∃ v_rmid, v_rb.update (holeToValHole h_loan) (.loanMut ℓ τ) = some v_rmid :=
    let ⟨w, hw, _⟩ := Val.update_lookup_self v_rb (holeToValHole h_loan) hvl_l (.loanMut ℓ τ); ⟨w, hw⟩
  have hupd_mid : Ω.update h_loan (.loanMut ℓ τ) = some (Ω.set id₀ v_rmid) :=
    (State.update_eq_root_valUpdate_of_lookup (v_r := v_rb)
      (by simp [Hole.ofRoot, hr_l, State.lookup, hget])).mpr
      ⟨v_rmid, hvu_mid, by simp [Hole.ofRoot, hr_l, State.update, State.set]⟩
  obtain ⟨Ω₁₂, hcomm₁, hcomm₂⟩ := State.update_comm_of_disjoint hfacts.disjoint hupd₁ hupd_mid
  rw [hupd₂] at hcomm₁; cases hcomm₁
  have hlook_mid_b : (Ω.set id₀ v_rmid).lookup h_borrow = some (.borrowRes ℓ τ_b) := by
    rw [State.lookup_of_update_disjoint hfacts.disjoint.symm hupd_mid, hbor]
  obtain ⟨id_m, v_rm, v_rm', hr_m, hget_m, hvl_mid_b, hvu_rm', hΩ'_m⟩ :=
    id_lookup_update_of_insideAbs_false hborNotAbs hlook_mid_b hcomm₂
  have hid_m : id_m = id₀ := by rw [hr_m] at hr_b; cases hr_b; rfl
  subst id_m; rw [State.set_self] at hget_m; cases hget_m
  have hvr'_eq : v_rm' = v_r' := by
    have hg : ((Ω.set id₀ v_rb₃).set id₀ v_r') id₀ = ((Ω.set id₀ v_rmid).set id₀ v_rm') id₀ := by
      rw [hΩ'_m]
    simpa [State.set_self] using hg.symm
  subst v_rm'
  have hns_vl : (holeToValHole h_loan).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hnotInShr
  have hns_vb : (holeToValHole h_borrow).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hfacts.borNotInShr
  have hvr'_no_br : valContainsBorrowShrRes ℓ v_r' = Bool.false :=
    hfacts.envNoBr id₀ v_r' (by rw [State.set_self])
  have hv_no_br : valContainsBorrowShrRes ℓ (.loanShr ℓ v) = Bool.false :=
    Bool.eq_false_iff.mpr fun hc => by
      have hc' : valContainsBorrowShrRes ℓ v_r' = Bool.true :=
        valContainsBorrowShrRes_of_lookup (Val.lookup_of_update_self hvu_rm')
          (by simpa [valContainsBorrowShrRes] using hc)
      rw [hvr'_no_br] at hc'; cases hc'
  have hv_no_shr : v.containsLoanShr ℓ = Bool.false :=
    containsLoanShr_false_of_valHasNoLoanShr (canEndMutBor_noLoan hvalid).1 ℓ
  obtain ⟨v_rmid_bot, hvu_bot, _⟩ :=
    Val.update_lookup_self v_rmid (holeToValHole h_borrow) hvl_mid_b (.bot τ_b)
  have hbot_no_br : valContainsBorrowShrRes ℓ v_rmid_bot = Bool.false :=
    Bool.eq_false_iff.mpr fun hc => by
      have hc' := valContainsBorrowShrRes_le_of_update hvu_bot hvu_rm' (fun h => nomatch h) hc
      rw [hvr'_no_br] at hc'; cases hc'
  iintro Hfrm
  icases OwnStateFrameAt.destr $$ Hfrm with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt,
      ⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      Henv, Habs, Hpool, Hsb⟩
  have habs_no_br : ∀ A ∈ Ω.abs, A.containsBorrowShrRes ℓ = Bool.false := fun A hA =>
    RegionAbs.containsBorrowShrRes_false_of_containsLoan_false (hfacts.absNoLoan A hA)
  icases (OwnAbsList.bigSepL_frac_eq_none habs_no_br) $$ Habs with ⟨%hfracsOut_ℓ, Habs⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  have hrest_no_br : ∀ id' w', (Iris.Std.delete Ω.env id₀).get? id' = some w' →
      valContainsBorrowShrRes ℓ w' = Bool.false := fun id' w' hg => by
    change Iris.Std.get? (Iris.Std.delete Ω.env id₀) id' = some w' at hg
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
    split at hg
    · cases hg
    · rename_i hne
      exact hfacts.idNeNoBr id' w' (fun h => hne (by rw [← h] at hr_l; cases hr_l; rfl))
        (fun h => hne (by rw [← h] at hr_b; cases hr_b; rfl)) hg
  have hrest_no_ls : ∀ id' w', (Iris.Std.delete Ω.env id₀).get? id' = some w' →
      w'.containsLoanShr ℓ = Bool.false := fun id' w' hg => by
    change Iris.Std.get? (Iris.Std.delete Ω.env id₀) id' = some w' at hg
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
    split at hg
    · cases hg
    · rename_i hne
      exact env_other_containsLoanShr_false hu hget (Val.containsLoanShr_of_lookup hvl_l) (Ne.symm hne) hg
  icases (OwnIdEntry.bigSepM_frac_eq_none hrest_no_br) $$ Hrest with ⟨%hrest_fracs, Hrest⟩
  icases (OwnIdEntry.bigSepM_loanFrac_eq_none hrest_no_ls) $$ Hrest with ⟨%hrest_lfracs, Hrest⟩
  icases OwnIdEntry.open_raw $$ Hid with
    ⟨%v_llbc, %hv_r, %loc?, ⟨%hvar, %hloc_eq, %hρ_r, %hno_loc⟩, Hpt, Hvf, Hclose⟩
  have hloc : ∃ loc, loc? = some loc := by
    cases h : loc? with
    | some loc => exact ⟨loc, rfl⟩
    | none =>
      exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_loc h) hvl_l
      simp [valHasNoBorrowMutAndLoans] at this
  obtain ⟨loc, rfl⟩ := hloc
  icases (OwnValLoanFrac.lookup_update_acc hvl_l hns_vl) $$ Hvf with
    ⟨%u_l_llbc, %hu_l, %f_ul, %f_ctx₁, %fl_ul, %fl_ctx₁,
      ⟨%hll_l, %hhl_l, %hf_eq₁, %hfl_eq₁, %hcnt_ctx₁⟩, Hu_l, Hclose_vf₁⟩
  icases OwnValLoanFrac.loanShr_shrCtx_some $$ Hu_l with ⟨⟨%u_pl_l, %hS_ℓ⟩, Hu_l⟩
  icases (BI.and_intro (OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes hv_no_br) .rfl) $$ Hu_l with
    ⟨#%hful_ℓ, Hu_l⟩
  have hfl_ctx₁_ℓ : fl_ctx₁ ℓ = none := by
    have huniq_rb : v_rb.countLoanShr ℓ ≤ 1 := (hu ℓ).1 id₀ v_rb hget
    cases hc : fl_ctx₁ ℓ with
    | none => rfl
    | some _ =>
      have hlt := hcnt_ctx₁ ℓ (by simp [hc])
      simp [Val.countLoanShr] at hlt; omega
  ihave Hlm_vf := OwnValLoanFrac.of_loanMut (GF := GF) (γt := γt) L S ρ.vars ℓ τ hu_l (S_sym := S_sym)
  icases Hclose_vf₁ $$ %L %S %ρ.vars %(.loanMut ℓ τ) %(.loanMut (L ℓ) (toLLBCTy τ)) %hu_l
      %FracMap.empty %FracMap.empty %v_rmid
      %⟨hvu_mid, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hlm_vf with
    ⟨%v_llbc_mid, %hv_mid, ⟨%hvl_mid, %hhl_mid⟩, Hvf_mid⟩
  have hv_mid_eq : hv_mid = hv_r :=
    (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h_loan) hhl_l).symm.trans hhl_mid)).symm
  ihave Hvf_mid' : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ctx₁ fl_ctx₁ v_rmid v_llbc_mid hv_r S_sym $$ [Hvf_mid]
  · rw [← hv_mid_eq, FracMap.add_empty_left, FracMap.add_empty_left]; iexact Hvf_mid
  icases (OwnValLoanFrac.lookup_update_acc_same hvl_mid_b hns_vb) $$ Hvf_mid' with
    ⟨%u_b_llbc, %hu_b, %f_ub, %f_ctx₂, %fl_ub, %fl_ctx₂, ⟨%hll_b_mid, %hhl_b, %hf_eq₂, %hfl_eq₂⟩, Hu_b, Hclose_vf₂⟩
  icases OwnValLoanFrac.inv_borrowRes $$ Hu_b with
    ⟨%q_bor, %u_pl_b, %hv_s_b, ⟨%hu_b_eq, %hS_b, %hhu_b, %hf_ub, %hfl_ub⟩, Htok_bor⟩
  subst hu_b_eq; rw [hS_ℓ] at hS_b; cases hS_b; subst hu_b
  ihave Hbot_vf := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S) (ρ := ρ.vars) τ_b hu_l (S_sym := S_sym)
  icases Hclose_vf₂ $$ %(.bot τ_b) %(.bot (toLLBCTy τ_b)) %hu_l %FracMap.empty %FracMap.empty
      %v_rmid_bot %hvu_bot Hbot_vf with ⟨%v_llbc_bot, %hv_bot, ⟨%hvl_bot, %hhl_bot⟩, Hvf_bot⟩
  have hv_bot_eq : hv_bot = hv_r :=
    (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h_borrow) hhl_b).symm.trans hhl_bot)).symm
  have hfl_ctx₂_eq : fl_ctx₂ = fl_ctx₁ := by rw [hfl_eq₂, hfl_ub, FracMap.add_empty_left]
  ihave Hvf_bot' : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ctx₂ fl_ctx₁ v_rmid_bot v_llbc_bot hv_r S_sym $$ [Hvf_bot]
  · rw [← hv_bot_eq, FracMap.add_empty_left, FracMap.add_empty_left, hfl_ctx₂_eq]; iexact Hvf_bot
  icases (BI.and_intro (OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes hbot_no_br) .rfl) $$ Hvf_bot' with
    ⟨#%hf_ctx₂_ℓ, Hvf_bot'⟩
  have hsum : optQpAdd (f_pool ℓ) (some q_bor.toShrFrac) = fl_ul ℓ := by
    have hft := hshr_e ℓ ⟨id₀, v_rb, hget, Val.containsLoanShr_of_lookup hvl_l⟩
    have ha := foldAbsFrac_eval_none hfracsOut_ℓ
    have he := foldEnvFrac_eval_single fracsEnv hget fun id' w' hne hg =>
      hrest_fracs id' w' (by
        change Iris.Std.get? (Iris.Std.delete Ω.env id₀) id' = some w'
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
        simp only [hne.symm, ↓reduceIte]; exact hg)
    have hle := foldEnvFrac_eval_single loanFracsEnv hget fun id' w' hne hg =>
      hrest_lfracs id' w' (by
        change Iris.Std.get? (Iris.Std.delete Ω.env id₀) id' = some w'
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
        simp only [hne.symm, ↓reduceIte]; exact hg)
    have hid_ℓ : fracsEnv id₀ ℓ = some q_bor.toShrFrac := by
      rw [hf_eq₁, hf_eq₂, hf_ub]; dsimp only [FracMap.add]
      rw [hful_ℓ, hf_ctx₂_ℓ]; simp [FracMap.single, optQpAdd]
    have hlid_ℓ : loanFracsEnv id₀ ℓ = fl_ul ℓ := by
      rw [hfl_eq₁, FracMap.add_apply, hfl_ctx₁_ℓ, optQpAdd_none_right]
    dsimp only [FracMap.add] at hft; rw [he, ha, hle, hid_ℓ, hlid_ℓ, optQpAdd_none_right] at hft
    exact hft
  ihave Hshr_pool := (combine_bor_and_pool_shrTok L S hls hcov hsum) $$ [Htok_bor Hpool]
  · iframe Htok_bor Hpool
  icases Hshr_pool with ⟨Htok_ul, Hpool'⟩
  have hv_lin : valSymBLinear v = Bool.true := by
    have h := valSymBLinear_of_stateValSymBs_nodup hsb_nd hget hvl_l
    simp only [valSymBLinear, decide_eq_true_eq] at h ⊢
    simpa [valAllSymBs] using h
  ihave Hunwrap : LLBC.Iris.LUpd γt M _ $$ [Htok_ul Hu_l]
  · iapply LLBC.Iris.fupd_LUpd
    iapply (OwnValLoanFrac.unwrap_loanShr_sym hsub hv_lin hv_no_shr) $$ Htok_ul Hu_l
  imod Hunwrap with ⟨%a_l, %u_in_shr, %v_in_llbc, %S_sym', ⟨%hu_l_eq, %hrel, %hrel_sym⟩, #Haddr_l, Hmut, Hv⟩
  have hrel' := hrel.to_shareRel
  subst hu_l_eq
  icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr (canEndMutBor_noLoan hvalid).1) $$ Hv with %hflv_eq
  icases OwnValLoanFrac.sizeof_eq $$ Hv with %hsz_v
  icases OwnValLoanFrac.isLLBC $$ Hv with %hisLLBC_v
  have hsz_llbc : u_in_shr.sizeof = (toLLBCTy τ).sizeof := by
    rw [hrel'.sizeof_eq, hsz_v, hsize, sizeof_toLLBCTy]
  have hdisj_bot : ∀ σ ∈ valAllSymBs v_rmid_bot, σ ∉ valAllSymBs v := by
    have hp1 : (valAllSymBs v_rmid ++ valAllSymBs v).Perm (valAllSymBs v_rb) := by
      simpa [valAllSymBs] using valAllSymBs_update_perm hvl_l hvu_mid
    have hp2 : (valAllSymBs v_rmid_bot).Perm (valAllSymBs v_rmid) := by
      simpa [valAllSymBs] using valAllSymBs_update_perm hvl_mid_b hvu_bot
    have hnd_bot := (List.nodup_append.mp (((hp2.append_right _).trans hp1).nodup_iff.mpr
      (of_decide_eq_true (valSymBLinear_of_stateValSymBs_nodup hsb_nd hget (vh := .here) rfl)))).2.2
    intro σ h1 h2; exact hnd_bot σ h1 σ h2 rfl
  ihave Hvf_bot'' : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ctx₂ fl_ctx₁ v_rmid_bot v_llbc_bot hv_r S_sym' $$ [Hvf_bot']
  · iapply (OwnValLoanFrac.of_unshareSymRel hrel_sym hdisj_bot) $$ Hvf_bot'
  icases (OwnValLoanFrac.lookup_update_acc_same (Val.lookup_of_update_self hvu_bot) hns_vb) $$ Hvf_bot'' with
    ⟨%u_bot_llbc, %hu_bot, %fb_bot, %fb_ctx₃, %fl_bot, %fl_ctx₃,
      ⟨%hll_bot, %hhl_bot', %hfb_eq₃, %hfl_eq₃⟩, Hbot_sub, Hclose_vf₃⟩
  icases (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows rfl) $$ Hbot_sub with %hfb_bot_eq
  icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr rfl) $$ Hbot_sub with %hfl_bot_eq
  subst hfb_bot_eq; subst hfl_bot_eq
  have hhu_bot_eq : hu_bot = hu_l := by
    rw [hhl_b] at hhl_bot'; cases hhl_bot'; rfl
  subst hu_bot
  ihave Hv_empty : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ul FracMap.empty v v_in_llbc hu_l S_sym' $$ [Hv]
  · rw [← hflv_eq]; iexact Hv
  ihave Hbm_vf := OwnValLoanFrac.of_borrowMut (GF := GF) (ℓ := ℓ) $$ Hv_empty
  have hvu_bot_rm' : v_rmid_bot.update (holeToValHole h_borrow) (.borrowMut ℓ v) = some v_r' := by
    rw [Val.update_idem hvu_bot]; exact hvu_rm'
  icases Hclose_vf₃ $$ %(.borrowMut ℓ v) %(.borrowMut (L ℓ) v_in_llbc) %hu_l %f_ul %FracMap.empty
      %v_r' %hvu_bot_rm' Hbm_vf with ⟨%v_llbc', %hv', ⟨%hvl', %hhl'⟩, Hvf'⟩
  have hvl'_mid : v_llbc_mid.update (toLLBCValHole (holeToValHole h_borrow)) (.borrowMut (L ℓ) v_in_llbc) = some v_llbc' := by
    rw [← llbcVal_update_idem hvl_bot]; exact hvl'
  have hv'_eq : hv' = hv_r :=
    (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h_borrow) hhl_b).symm.trans hhl')).symm
  have hfb_ctx₃_eq : fb_ctx₃ = f_ctx₂ := by rw [hfb_eq₃, FracMap.add_empty_left]
  have hfl_ctx₃_eq : fl_ctx₃ = fl_ctx₁ := by rw [hfl_eq₃, FracMap.add_empty_left]
  ihave Hvf'' : OwnValLoanFrac (GF := GF) γt L S ρ.vars (FracMap.add f_ul f_ctx₂) fl_ctx₁ v_r' v_llbc' hv_r S_sym' $$ [Hvf']
  · rw [← hv'_eq, ← hfb_ctx₃_eq, ← hfl_ctx₃_eq, FracMap.add_empty_left]; iexact Hvf'
  have hdisj_llbc := toLLBCValHole_disjoint_of_same_root hr_eq hfacts.disjoint.symm
  have hll_b : v_llbc.lookup (toLLBCValHole (holeToValHole h_borrow)) = some (.borrowRes (L ℓ)) := by
    rw [← LLBC.Val.lookup_of_update_disjoint hdisj_llbc hvl_mid, hll_b_mid]
  obtain ⟨v_llbc₁, hvl₁, _⟩ := LLBC.Val.update_lookup_self v_llbc (toLLBCValHole (holeToValHole h_borrow))
    hll_b (.borrowMut (L ℓ) v_in_llbc)
  obtain ⟨v_llbc'', hvl₁', hvl_mid''⟩ := LLBC.Val.update_comm_of_disjoint hdisj_llbc.symm hvl₁ hvl_mid
  rw [hvl'_mid] at hvl_mid''; cases hvl_mid''
  have hns_l : (toLLBCValHole (holeToValHole h_loan)).insideSharedValue = Bool.false := by
    rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hnotInShr
  have hns_b : (toLLBCValHole (holeToValHole h_borrow)).insideSharedValue = Bool.false := by
    rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hfacts.borNotInShr
  ihave Hpt₀ : ((loc ↦llbc[γt] v_llbc) : IProp GF) $$ [Hpt]
  · dsimp only [optPointsToLoc]; iexact Hpt
  ihave Hpt' : LLBC.Iris.LUpd γt M ((loc ↦llbc[γt] v_llbc') : IProp GF) $$ [Hpt₀ Hmut]
  · iapply (LLBC.Iris.reorg_activateReserved_same_mut hdisj_llbc hll_l hll_b hvl₁ hvl₁'
      hisLLBC_v hsz_llbc hns_l hns_b) $$ Hpt₀ Hmut
  imod Hpt' with Hpt'
  have hρ' : v_r'.isBot = Bool.false → ρ.vars.lookup? (identKey id₀) = some hv_r := fun _ =>
    hρ_r (Val.isBot_false_of_lookup_ne_bot hvl_l (by rfl))
  ihave Hid' : OwnIdEntry (GF := GF) γt L S S_sym' ρ.vars uMap bMap
      (fun id' => if id' == id₀ then FracMap.add f_ul f_ctx₂ else fracsEnv id')
      (fun id' => if id' == id₀ then fl_ctx₁ else loanFracsEnv id') id₀ v_r' $$ [Hpt' Hvf'']
  · iapply (OwnIdEntry_equiv id₀ v_r').mpr
    iexists v_llbc', hv_r
    isplitl []
    · ipureintro; refine ⟨?_, ?_, hρ'⟩
      · rw [← hvar]; cases id₀ <;> simp
      · intro hn; rw [← hvar] at hn; cases hn
    isplitl [Hpt']; · rw [← hvar]; dsimp only [optPointsToLoc]; iexact Hpt'
    · simp only [beq_self_eq_true, ↓reduceIte]; iexact Hvf''
  have hΩ'_eq : (Ω.set id₀ v_rb₃).set id₀ v_r' = Ω.set id₀ v_r' :=
    State.ext (fun k => by by_cases h : k = id₀ <;> simp [h]) rfl
  have hfold_ne : ∀ ℓ', ℓ' ≠ ℓ →
      foldEnvFrac ((Ω.set id₀ v_rb₃).set id₀ v_r').env (fun id' => if id' == id₀ then FracMap.add f_ul f_ctx₂ else fracsEnv id') ℓ' =
      foldEnvFrac Ω.env fracsEnv ℓ' := fun ℓ' hne => by
    rw [hΩ'_eq]; dsimp only [State.set]
    rw [foldEnvFrac_set_of_some fracsEnv (FracMap.add f_ul f_ctx₂) hget, foldEnvFrac_delete fracsEnv hget]
    have hid_ne : (FracMap.add f_ul f_ctx₂) ℓ' = fracsEnv id₀ ℓ' := by
      rw [hf_eq₁, hf_eq₂, hf_ub]; dsimp only [FracMap.add]
      have hs : FracMap.single ℓ q_bor.toShrFrac ℓ' = none := by simp [FracMap.single, hne]
      rw [hs]; cases h1 : f_ul ℓ' <;> cases h2 : f_ctx₂ ℓ' <;> rfl
    change optQpAdd ((FracMap.add f_ul f_ctx₂) ℓ') _ = optQpAdd (fracsEnv id₀ ℓ') _
    rw [hid_ne]
  have hfold_l_ne : ∀ ℓ', ℓ' ≠ ℓ →
      foldEnvFrac ((Ω.set id₀ v_rb₃).set id₀ v_r').env (fun id' => if id' == id₀ then fl_ctx₁ else loanFracsEnv id') ℓ' =
      foldEnvFrac Ω.env loanFracsEnv ℓ' := fun ℓ' hne => by
    rw [hΩ'_eq]; dsimp only [State.set]
    rw [foldEnvFrac_set_of_some loanFracsEnv fl_ctx₁ hget, foldEnvFrac_delete loanFracsEnv hget]
    have hl_ul_ne : fl_ul ℓ' = none := by
      have h0 := congrFun hflv_eq ℓ'
      simpa [FracMap.empty, hne] using h0
    have hid_ne : fl_ctx₁ ℓ' = loanFracsEnv id₀ ℓ' := by
      rw [hfl_eq₁, FracMap.add_apply, hl_ul_ne]; rfl
    change optQpAdd (fl_ctx₁ ℓ') _ = optQpAdd (loanFracsEnv id₀ ℓ') _
    rw [hid_ne]
  have hsym_dom_step : ∀ σ, (S_sym σ).isSome = Bool.true → (S_sym' σ).isSome = Bool.true := fun σ hs => by
    cases ho : valContainsOwnedSymB σ v with
    | true => obtain ⟨_, _, _, _, h2, _⟩ := hrel_sym.1 σ ho; simp [h2]
    | false => rw [hrel_sym.2 σ ho]; exact hs
  have hval_sym : ∀ ℓ' w, ℓ' ≠ ℓ → Ω.findSharedLoanVal? ℓ' = some w →
      ∀ {u_pl hv_s}, ValMatchesLLBCShr L S ρ.vars w u_pl hv_s S_sym →
        ValMatchesLLBCShr L S ρ.vars w u_pl hv_s S_sym' := by
    intro ℓ' w hne hf' u_pl hv_s hm
    refine ValMatchesLLBCShr.congr_symCtx (fun σ hc => (hrel_sym.2 σ ?_).symm) hm
    rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ')).mp hf' with
      ⟨id', z', hg', hzf⟩ | ⟨B, hB, z', hzm, hzf⟩
    · by_cases hid' : id' = id₀
      · subst hid'; rw [hget] at hg'; cases hg'
        exact valContainsOwnedSymB_false_of_findSharedLoan?_lookup
          (valSymBLinear_of_stateValSymBs_nodup hsb_nd hget (vh := .here) rfl) hvl_l hns_vl hne hzf hc
      · refine Bool.eq_false_iff.mpr fun ho => ?_
        have hmv := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hvl_l
          (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho))
        have hmz := mem_valAllSymBs_of_val_findSharedLoan? hzf (mem_valAllSymBs_iff.mpr hc)
        exact nodup_stateValSymBs_disjoint_env hsb_nd hget hg' (Ne.symm hid') σ hmv hmz
    · refine Bool.eq_false_iff.mpr fun ho => ?_
      have hmv := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hvl_l
        (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho))
      have hmz := mem_valAllSymBs_of_val_findSharedLoan? hzf (mem_valAllSymBs_iff.mpr hc)
      exact nodup_stateValSymBs_disjoint_env_abs hsb_nd hget hB hzm σ hmv hmz
  ihave Habs' : OwnAbsList γt M L S S_sym' ρ fracsReq fracsOut Ω.abs $$ [Habs]
  · iapply (OwnAbsList.of_unshareSymRel hrel_sym) $$ Habs
  ihave Hsb' : symRawShrBagOf γt S_sym' (stateValSymBs Ω) $$ [Hsb]
  · iapply (symRawShrBagOf_of_unshareSymRel hrel_sym (stateValSymBs Ω) hsb_dom) $$ Hsb
  iapply LLBC.Iris.LUpd_intro
  iapply (activateReserved_finish
    (ExtSymCtxPin.of_update₂ hExt hupd₁ hupd₂
      (fun σ _ hnv => Bool.eq_false_iff.mpr fun hvc =>
        hnv (EnvStateITree.containsValsSym_of_lookup hloan (by simp [Val.containsSym] at hvc; exact hvc)))
      (fun _ _ _ => rfl)
      (fun σ _ _ _ hnv => hrel_sym.2 σ (Bool.eq_false_iff.mpr fun ho =>
        hnv (EnvStateITree.containsValsSym_of_lookup hloan
          (by simp [Val.containsSym, valContainsSym_of_valContainsSymB (valContainsOwnedSymB_imp ho)])))))
    hwf' hfacts hloan hbor hborNotAbs hloanNotAbs hvalid hupd₁ hlook₃ hupd₂
    hnd hsb_nd hsb_dom hproj_dom hsym_dom_step hls hcov hpool_res hshr_e hshr_a hqt hS
    (fun ℓ' v_shr _ hf => hval ℓ' v_shr hf) hval_sym hagree hL_ext hS_ext
    (by rw [hΩ'_eq]; rfl) hfold_ne hfold_l_ne)
  isplitl [Hid' Hrest]
  · rw [hΩ'_eq]; dsimp only [State.set]
    iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
    isplitl [Hid']; · iexact Hid'
    · iapply (BI.BigSepM.bigSepM_mono fun {id' u'} hdel => by
        by_cases hne_id' : id' = id₀
        · subst hne_id'; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
          have hdel' : Ω id' = some u' := by
            by_cases he : id₀ = id'
            · simp [he] at hdel
            · exact show Iris.Std.get? Ω.env id' = some u' by simpa [he] using hdel
          have hc_f : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
              OwnIdEntry γt L S S_sym ρ.vars uMap bMap
                (fun id' => if id' == id₀ then FracMap.add f_ul f_ctx₂ else fracsEnv id')
                (fun id' => if id' == id₀ then fl_ctx₁ else loanFracsEnv id') id' u' :=
            OwnIdEntry.congr_frac (by simp [hne_id']) (by simp [hne_id'])
          refine hc_f.trans (OwnIdEntry.of_unshareSymRel hrel_sym fun σ hmu hmv => ?_)
          have hmv_r := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup (σ := σ) hvl_l
            (by simp [valContainsSymB, mem_valAllSymBs_iff.mp hmv]))
          exact nodup_stateValSymBs_disjoint_env hsb_nd hdel' hget hne_id' σ hmu hmv_r) $$ Hrest
  · iframe Habs' Hpool' Hsb'

private theorem env_delete_insert_ne {env : Env} {k₁ k₂ : Ident} {w : Val} (hne : k₁ ≠ k₂) :
    Iris.Std.delete (Iris.Std.insert env k₁ w) k₂ = Iris.Std.insert (Iris.Std.delete env k₂) k₁ w :=
  congrArg State.env (State.ext (Ω₁ := ⟨Iris.Std.delete (Iris.Std.insert env k₁ w) k₂, []⟩)
    (Ω₂ := ⟨Iris.Std.insert (Iris.Std.delete env k₂) k₁ w, []⟩) (fun k => by
      dsimp only [State.get?]
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
      by_cases h1 : k₁ = k <;> by_cases h2 : k₂ = k <;> simp [h1, h2]
      subst h1; subst h2; exact False.elim (hne rfl)) rfl)

private theorem env_delete_insert_self {env : Env} {k : Ident} {w : Val} :
    Iris.Std.delete (Iris.Std.insert env k w) k = Iris.Std.delete env k :=
  congrArg State.env (State.ext (Ω₁ := ⟨Iris.Std.delete (Iris.Std.insert env k w) k, []⟩)
    (Ω₂ := ⟨Iris.Std.delete env k, []⟩) (fun k' => by
      dsimp only [State.get?]
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
      by_cases h : k = k' <;> simp [h]) rfl)

private theorem env_delete_comm {env : Env} {k₁ k₂ : Ident} :
    Iris.Std.delete (Iris.Std.delete env k₁) k₂ = Iris.Std.delete (Iris.Std.delete env k₂) k₁ :=
  congrArg State.env (State.ext (Ω₁ := ⟨Iris.Std.delete (Iris.Std.delete env k₁) k₂, []⟩)
    (Ω₂ := ⟨Iris.Std.delete (Iris.Std.delete env k₂) k₁, []⟩) (fun k' => by
      dsimp only [State.get?]
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
      by_cases h1 : k₁ = k' <;> by_cases h2 : k₂ = k' <;> simp [h1, h2]) rfl)

private theorem foldEnvFrac_congr_env {env : Env} {f₁ f₂ : Ident → FracMap}
    (h : ∀ id w, Iris.Std.get? env id = some w → f₁ id = f₂ id) :
    foldEnvFrac env f₁ = foldEnvFrac env f₂ := by
  dsimp only [foldEnvFrac]
  have hm : ∀ p ∈ Iris.Std.FiniteMap.toList env, f₁ p.1 = f₂ p.1 := fun ⟨id, w⟩ hmem =>
    h id w (Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF).mp hmem)
  suffices ∀ ps : List (Ident × Val), (∀ p ∈ ps, f₁ p.1 = f₂ p.1) →
      List.foldr (fun p acc => (f₁ p.1).add acc) FracMap.empty ps =
      List.foldr (fun p acc => (f₂ p.1).add acc) FracMap.empty ps from this _ hm
  intro ps hps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldr_cons, hps p List.mem_cons_self,
      ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]

private theorem foldEnvFrac_set2_eq {env : Env} (fracs fracs' : Ident → FracMap)
    {id₁ id₂ : Ident} {v₁ v₂ w₁ w₂ : Val} {ℓ' : Loan}
    (hne : id₁ ≠ id₂) (hg₁ : env.get? id₁ = some v₁) (hg₂ : env.get? id₂ = some v₂)
    (hother : ∀ id', id' ≠ id₁ → id' ≠ id₂ → fracs' id' = fracs id')
    (hsum : FracMap.add (fracs' id₂) (fracs' id₁) ℓ' = FracMap.add (fracs id₂) (fracs id₁) ℓ') :
    foldEnvFrac (Iris.Std.insert (Iris.Std.insert env id₁ w₁) id₂ w₂) fracs' ℓ' =
      foldEnvFrac env fracs ℓ' := by
  have hg₂' : Iris.Std.get? (Iris.Std.insert (Iris.Std.insert env id₁ w₁) id₂ w₂) id₂ = some w₂ := by
    rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]; simp
  have hg₁' : Iris.Std.get? (Iris.Std.insert (Iris.Std.delete env id₂) id₁ w₁) id₁ = some w₁ := by
    rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]; simp
  have hg₁_del : Iris.Std.get? (Iris.Std.delete env id₂) id₁ = some v₁ := by
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
    simp only [hne.symm, ↓reduceIte]; exact hg₁
  rw [foldEnvFrac_delete fracs' hg₂', env_delete_insert_self, env_delete_insert_ne hne,
      foldEnvFrac_delete fracs' hg₁', env_delete_insert_self]
  rw [foldEnvFrac_delete fracs hg₂, foldEnvFrac_delete fracs hg₁_del]
  have hcongr : foldEnvFrac (Iris.Std.delete (Iris.Std.delete env id₂) id₁) fracs' =
      foldEnvFrac (Iris.Std.delete (Iris.Std.delete env id₂) id₁) fracs :=
    foldEnvFrac_congr_env fun id' _ hg => by
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
      split at hg; · cases hg
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
      split at hg; · cases hg
      exact hother id' (Ne.symm ‹_›) (Ne.symm ‹_›)
  rw [hcongr]
  change (FracMap.add (fracs' id₂) (FracMap.add (fracs' id₁) _)) ℓ' =
    (FracMap.add (fracs id₂) (FracMap.add (fracs id₁) _)) ℓ'
  rw [← FracMap.add_assoc, ← FracMap.add_assoc]
  exact congrArg (fun x : Option ShrFrac => optQpAdd x _) hsum

private theorem bigSepM_insert2_delete2 {GF : BundledGFunctors} (P : Ident → Val → IProp GF)
    {env : Env} {id₁ id₂ : Ident} {w₁ w₂ : Val} (hne : id₂ ≠ id₁) :
    P id₂ w₂ ∗ P id₁ w₁ ∗ ([∗map] id' ↦ u' ∈ Iris.Std.delete (Iris.Std.delete env id₁) id₂, P id' u') ⊢
      [∗map] id' ↦ u' ∈ Iris.Std.insert (Iris.Std.insert env id₁ w₁) id₂ w₂, P id' u' := by
  iintro ⟨H₂, H₁, Hrest⟩
  iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
  isplitl [H₂]; · iexact H₂
  rw [env_delete_insert_ne hne.symm]
  iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
  isplitl [H₁]; · iexact H₁
  rw [env_delete_comm]; iexact Hrest

private theorem activateReserved_diff_id_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} (hsub : ↑LLBC.Iris.syncN ⊆ M)
    {Ω Ω₃ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hwf : ReorgWF Ω ρ) (hu : Ω.UniqueLoanShr) (hwf' : ReorgWF Ω' ρ) (hfacts : ActivateReservedFacts Ω Ω' h_loan h_borrow ℓ v)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v))
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hsize : v.sizeof = τ.sizeof) (hr_ne : h_loan.root ≠ h_borrow.root)
    {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt M
        iprop(⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ρ S_sym_ext) := by
  obtain ⟨id_b, v_rb, v_rb', hr_b, hget_b, hvl_b, hvu_b, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hborNotAbs hbor hupd₁
  obtain ⟨id_l, v_rl, v_rl', hr_l, hget_l, hvl_l, hvu_l, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hloanNotAbs hlook₃ hupd₂
  have hne_id : id_l ≠ id_b := fun heq => hr_ne (by rw [hr_l, hr_b, heq])
  rw [State.set_ne _ _ hne_id] at hget_l
  have hns_vl : (holeToValHole h_loan).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hnotInShr
  have hns_vb : (holeToValHole h_borrow).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hfacts.borNotInShr
  have hvrb'_no_br : valContainsBorrowShrRes ℓ v_rb' = Bool.false :=
    hfacts.envNoBr id_b v_rb' (by rw [State.set_ne _ _ hne_id.symm, State.set_self])
  have hv_no_br : valContainsBorrowShrRes ℓ (.loanShr ℓ v) = Bool.false :=
    Bool.eq_false_iff.mpr fun hc => by
      have hc' : valContainsBorrowShrRes ℓ v_rb' = Bool.true :=
        valContainsBorrowShrRes_of_lookup (Val.lookup_of_update_self hvu_b)
          (by simpa [valContainsBorrowShrRes] using hc)
      rw [hvrb'_no_br] at hc'; cases hc'
  have hv_no_shr : v.containsLoanShr ℓ = Bool.false :=
    containsLoanShr_false_of_valHasNoLoanShr (canEndMutBor_noLoan hvalid).1 ℓ
  obtain ⟨v_rb_bot, hvu_bot, _⟩ :=
    Val.update_lookup_self v_rb (holeToValHole h_borrow) hvl_b (.bot τ_b)
  have hbot_no_br : valContainsBorrowShrRes ℓ v_rb_bot = Bool.false :=
    Bool.eq_false_iff.mpr fun hc => by
      have hc' := valContainsBorrowShrRes_le_of_update hvu_bot hvu_b (fun h => nomatch h) hc
      rw [hvrb'_no_br] at hc'; cases hc'
  iintro Hfrm
  icases OwnStateFrameAt.destr $$ Hfrm with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt,
      ⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      Henv, Habs, Hpool, Hsb⟩
  icases (OwnAbsList.bigSepL_frac_eq_none fun A hA =>
      RegionAbs.containsBorrowShrRes_false_of_containsLoan_false (hfacts.absNoLoan A hA)) $$ Habs with
    ⟨%hfracsOut_ℓ, Habs⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget_b).1 $$ Henv with ⟨Hid_b, Hrest₁⟩
  have hget_del_l : Iris.Std.get? (Iris.Std.delete Ω.env id_b) id_l = some v_rl := by
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
    simp only [hne_id.symm, ↓reduceIte]; exact hget_l
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget_del_l).1 $$ Hrest₁ with ⟨Hid_l, Hrest₂⟩
  have hrest_no_br : ∀ id' w', (Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l).get? id' = some w' →
      valContainsBorrowShrRes ℓ w' = Bool.false := fun id' w' hg => by
    change Iris.Std.get? (Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l) id' = some w' at hg
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
    split at hg; · cases hg
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
    split at hg; · cases hg
    rename_i hnl hnb
    exact hfacts.idNeNoBr id' w' (fun h => hnl (by rw [← h] at hr_l; cases hr_l; rfl))
      (fun h => hnb (by rw [← h] at hr_b; cases hr_b; rfl)) hg
  have hrest_no_ls : ∀ id' w', (Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l).get? id' = some w' →
      w'.containsLoanShr ℓ = Bool.false := fun id' w' hg => by
    change Iris.Std.get? (Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l) id' = some w' at hg
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
    split at hg; · cases hg
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
    split at hg; · cases hg
    rename_i hnl _
    exact env_other_containsLoanShr_false hu hget_l (Val.containsLoanShr_of_lookup hvl_l) (Ne.symm hnl) hg
  icases (OwnIdEntry.bigSepM_frac_eq_none hrest_no_br) $$ Hrest₂ with ⟨%hrest_fracs, Hrest₂⟩
  icases (OwnIdEntry.bigSepM_loanFrac_eq_none hrest_no_ls) $$ Hrest₂ with ⟨%hrest_lfracs, Hrest₂⟩
  have hrb_no_ls : v_rb.containsLoanShr ℓ = Bool.false :=
    env_other_containsLoanShr_false hu hget_l (Val.containsLoanShr_of_lookup hvl_l) hne_id.symm hget_b
  icases OwnIdEntry.open_raw $$ Hid_l with
    ⟨%v_llbc_l, %hv_rl, %loc_l?, ⟨%hvar_l, %hloc_eq_l, %hρ_rl, %hno_l⟩, Hpt_l, Hvf_l, Hclose_l⟩
  have hloc_l : ∃ loc_l, loc_l? = some loc_l := by
    cases h : loc_l? with
    | some loc_l => exact ⟨loc_l, rfl⟩
    | none => exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_l h) hvl_l; simp [valHasNoBorrowMutAndLoans] at this
  obtain ⟨loc_l, rfl⟩ := hloc_l
  icases (OwnValLoanFrac.lookup_update_acc hvl_l hns_vl) $$ Hvf_l with
    ⟨%u_l_llbc, %hu_l, %f_ul, %f_ctx_l, %fl_ul, %fl_ctx_l,
      ⟨%hll_l, %hhl_l, %hf_eq_l, %hfl_eq_l, %hcnt_ctx_l⟩, Hu_l, Hclose_vf_l⟩
  icases OwnValLoanFrac.loanShr_shrCtx_some $$ Hu_l with ⟨⟨%u_pl_l, %hS_ℓ⟩, Hu_l⟩
  icases (BI.and_intro (OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes hv_no_br) .rfl) $$ Hu_l with
    ⟨#%hful_ℓ, Hu_l⟩
  have hfl_ctx_l_ℓ : fl_ctx_l ℓ = none := by
    have huniq_rl : v_rl.countLoanShr ℓ ≤ 1 := (hu ℓ).1 id_l v_rl hget_l
    cases hc : fl_ctx_l ℓ with
    | none => rfl
    | some _ =>
      have hlt := hcnt_ctx_l ℓ (by simp [hc])
      simp [Val.countLoanShr] at hlt; omega
  ihave Hlm_vf := OwnValLoanFrac.of_loanMut (GF := GF) (γt := γt) L S ρ.vars ℓ τ hu_l (S_sym := S_sym)
  icases Hclose_vf_l $$ %L %S %ρ.vars %(.loanMut ℓ τ) %(.loanMut (L ℓ) (toLLBCTy τ)) %hu_l
      %FracMap.empty %FracMap.empty %v_rl'
      %⟨hvu_l, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hlm_vf with
    ⟨%v_llbc_l', %hv_l', ⟨%hvl_l', %hhl_l'⟩, Hvf_l'⟩
  have hv_l'_eq : hv_l' = hv_rl :=
    (Option.some.inj ((dataValUpdate?_self hv_rl (holeToValHole h_loan) hhl_l).symm.trans hhl_l')).symm
  ihave Hvf_l'' : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ctx_l fl_ctx_l v_rl' v_llbc_l' hv_rl S_sym $$ [Hvf_l']
  · rw [← hv_l'_eq, FracMap.add_empty_left, FracMap.add_empty_left]; iexact Hvf_l'
  icases (BI.and_intro (OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes
    (hfacts.envNoBr id_l v_rl' (by rw [State.set_self]))) .rfl) $$ Hvf_l'' with ⟨#%hf_ctx_l_ℓ, Hvf_l''⟩
  icases OwnIdEntry.open_raw $$ Hid_b with
    ⟨%v_llbc_b, %hv_rb, %loc_b?, ⟨%hvar_b, %hloc_eq_b, %hρ_rb, %hno_b⟩, Hpt_b, Hvf_b, Hclose_b⟩
  have hloc_b : ∃ loc_b, loc_b? = some loc_b := by
    cases h : loc_b? with
    | some loc_b => exact ⟨loc_b, rfl⟩
    | none => exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_b h) hvl_b; simp [valHasNoBorrowMutAndLoans] at this
  obtain ⟨loc_b, rfl⟩ := hloc_b
  icases (BI.and_intro (OwnValLoanFrac.frac_loan_eq_none_of_not_containsLoanShr hrb_no_ls) .rfl) $$ Hvf_b with
    ⟨#%hlfb_ℓ, Hvf_b⟩
  icases (OwnValLoanFrac.lookup_update_acc_same hvl_b hns_vb) $$ Hvf_b with
    ⟨%u_b_llbc, %hu_b, %f_ub, %f_ctx_b, %fl_ub, %fl_ctx_b,
      ⟨%hll_b, %hhl_b, %hf_eq_b, %hfl_eq_b⟩, Hu_b, Hclose_vf_b⟩
  icases OwnValLoanFrac.inv_borrowRes $$ Hu_b with
    ⟨%q_bor, %u_pl_b, %hv_s_b, ⟨%hu_b_eq, %hS_b, %hhu_b, %hf_ub, %hfl_ub⟩, Htok_bor⟩
  subst hu_b_eq; rw [hS_ℓ] at hS_b; cases hS_b; subst hu_b
  have hfl_ctx_b_eq : fl_ctx_b = loanFracsEnv id_b := by
    rw [hfl_eq_b, hfl_ub, FracMap.add_empty_left]
  ihave Hbot_vf := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S) (ρ := ρ.vars) τ_b hu_l (S_sym := S_sym)
  icases Hclose_vf_b $$ %(.bot τ_b) %(.bot (toLLBCTy τ_b)) %hu_l %FracMap.empty %FracMap.empty
      %v_rb_bot %hvu_bot Hbot_vf with ⟨%v_llbc_b_bot, %hv_b_bot, ⟨%hvl_b_bot, %hhl_b_bot⟩, Hvf_b_bot⟩
  have hv_b_bot_eq : hv_b_bot = hv_rb :=
    (Option.some.inj ((dataValUpdate?_self hv_rb (holeToValHole h_borrow) hhl_b).symm.trans hhl_b_bot)).symm
  ihave Hvf_b_bot' : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ctx_b (loanFracsEnv id_b) v_rb_bot v_llbc_b_bot hv_rb S_sym $$ [Hvf_b_bot]
  · rw [← hv_b_bot_eq, FracMap.add_empty_left, FracMap.add_empty_left, hfl_ctx_b_eq]; iexact Hvf_b_bot
  icases (BI.and_intro (OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes hbot_no_br) .rfl) $$ Hvf_b_bot' with
    ⟨#%hf_ctx_b_ℓ, Hvf_b_bot'⟩
  have hsum : optQpAdd (f_pool ℓ) (some q_bor.toShrFrac) = fl_ul ℓ := by
    have hft := hshr_e ℓ ⟨id_l, v_rl, hget_l, Val.containsLoanShr_of_lookup hvl_l⟩
    have ha := foldAbsFrac_eval_none hfracsOut_ℓ
    have he := foldEnvFrac_eval_single fracsEnv hget_b fun id' w' hne hg => by
      by_cases hid_l : id' = id_l
      · subst hid_l; change Ω.get? id' = some w' at hg; rw [hget_l] at hg; cases hg
        rw [hf_eq_l, FracMap.add_apply, hful_ℓ, hf_ctx_l_ℓ]; rfl
      · exact hrest_fracs id' w' (by
          change Iris.Std.get? (Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l) id' = some w'
          rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
              Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
          simp only [Ne.symm hid_l, ↓reduceIte, Ne.symm hne]; exact hg)
    have hle := foldEnvFrac_eval_single loanFracsEnv hget_l fun id' w' hne hg => by
      by_cases hid_b : id' = id_b
      · subst hid_b; exact hlfb_ℓ
      · exact hrest_lfracs id' w' (by
          change Iris.Std.get? (Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l) id' = some w'
          rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
              Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
          simp only [Ne.symm hne, ↓reduceIte, Ne.symm hid_b]; exact hg)
    have hb_ℓ : fracsEnv id_b ℓ = some q_bor.toShrFrac := by
      rw [hf_eq_b, hf_ub, FracMap.add_apply, hf_ctx_b_ℓ]; simp [FracMap.single, optQpAdd]
    have hl_ℓ : loanFracsEnv id_l ℓ = fl_ul ℓ := by
      rw [hfl_eq_l, FracMap.add_apply, hfl_ctx_l_ℓ, optQpAdd_none_right]
    dsimp only [FracMap.add] at hft; rw [he, ha, hle, hb_ℓ, hl_ℓ, optQpAdd_none_right] at hft
    exact hft
  ihave Hshr_pool := (combine_bor_and_pool_shrTok L S hls hcov hsum) $$ [Htok_bor Hpool]
  · iframe Htok_bor Hpool
  icases Hshr_pool with ⟨Htok_ul, Hpool'⟩
  have hv_lin : valSymBLinear v = Bool.true := by
    have h := valSymBLinear_of_stateValSymBs_nodup hsb_nd hget_l hvl_l
    simp only [valSymBLinear, decide_eq_true_eq] at h ⊢
    simpa [valAllSymBs] using h
  ihave Hunwrap : LLBC.Iris.LUpd γt M _ $$ [Htok_ul Hu_l]
  · iapply LLBC.Iris.fupd_LUpd
    iapply (OwnValLoanFrac.unwrap_loanShr_sym hsub hv_lin hv_no_shr) $$ Htok_ul Hu_l
  imod Hunwrap with ⟨%a_l, %u_in_shr, %v_in_llbc, %S_sym', ⟨%hu_l_eq, %hrel, %hrel_sym⟩, #Haddr_l, Hmut, Hv⟩
  have hrel' := hrel.to_shareRel
  subst hu_l_eq
  icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr (canEndMutBor_noLoan hvalid).1) $$ Hv with %hflv_eq
  icases OwnValLoanFrac.sizeof_eq $$ Hv with %hsz_v
  icases OwnValLoanFrac.isLLBC $$ Hv with %hisLLBC_v
  have hsz_llbc : u_in_shr.sizeof = (toLLBCTy τ).sizeof := by
    rw [hrel'.sizeof_eq, hsz_v, hsize, sizeof_toLLBCTy]
  have hdisj_rl' : ∀ σ ∈ valAllSymBs v_rl', σ ∉ valAllSymBs v := by
    have hp1 : (valAllSymBs v_rl' ++ valAllSymBs v).Perm (valAllSymBs v_rl) := by
      simpa [valAllSymBs] using valAllSymBs_update_perm hvl_l hvu_l
    have hnd_rl := (List.nodup_append.mp (hp1.nodup_iff.mpr
      (of_decide_eq_true (valSymBLinear_of_stateValSymBs_nodup hsb_nd hget_l (vh := .here) rfl)))).2.2
    intro σ h1 h2; exact hnd_rl σ h1 σ h2 rfl
  have hdisj_rb_bot : ∀ σ ∈ valAllSymBs v_rb_bot, σ ∉ valAllSymBs v := by
    have hp_bot : (valAllSymBs v_rb_bot).Perm (valAllSymBs v_rb) := by
      simpa [valAllSymBs] using valAllSymBs_update_perm hvl_b hvu_bot
    intro σ h1 h2
    exact nodup_stateValSymBs_disjoint_env hsb_nd hget_b hget_l hne_id.symm σ (hp_bot.subset h1)
      (mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hvl_l (by simpa [valContainsSymB] using mem_valAllSymBs_iff.mp h2)))
  ihave Hvf_l''' : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ctx_l fl_ctx_l v_rl' v_llbc_l' hv_rl S_sym' $$ [Hvf_l'']
  · iapply (OwnValLoanFrac.of_unshareSymRel hrel_sym hdisj_rl') $$ Hvf_l''
  ihave Hvf_b_bot'' : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ctx_b (loanFracsEnv id_b) v_rb_bot v_llbc_b_bot hv_rb S_sym' $$ [Hvf_b_bot']
  · iapply (OwnValLoanFrac.of_unshareSymRel hrel_sym hdisj_rb_bot) $$ Hvf_b_bot'
  icases (OwnValLoanFrac.lookup_update_acc_same (Val.lookup_of_update_self hvu_bot) hns_vb) $$ Hvf_b_bot'' with
    ⟨%u_bot_llbc, %hu_bot, %fb_bot, %fb_ctx_b₂, %fl_bot, %fl_ctx_b₂,
      ⟨%hll_bot, %hhl_bot', %hfb_eq_b₂, %hfl_eq_b₂⟩, Hbot_sub, Hclose_vf_b₂⟩
  icases (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows rfl) $$ Hbot_sub with %hfb_bot_eq
  icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr rfl) $$ Hbot_sub with %hfl_bot_eq
  subst hfb_bot_eq; subst hfl_bot_eq
  have hhu_bot_eq : hu_bot = hu_l := by rw [hhl_b] at hhl_bot'; cases hhl_bot'; rfl
  subst hu_bot
  ihave Hv_empty : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ul FracMap.empty v v_in_llbc hu_l S_sym' $$ [Hv]
  · rw [← hflv_eq]; iexact Hv
  ihave Hbm_vf := OwnValLoanFrac.of_borrowMut (GF := GF) (ℓ := ℓ) $$ Hv_empty
  have hvu_bot_b : v_rb_bot.update (holeToValHole h_borrow) (.borrowMut ℓ v) = some v_rb' := by
    rw [Val.update_idem hvu_bot]; exact hvu_b
  icases Hclose_vf_b₂ $$ %(.borrowMut ℓ v) %(.borrowMut (L ℓ) v_in_llbc) %hu_l %f_ul %FracMap.empty
      %v_rb' %hvu_bot_b Hbm_vf with ⟨%v_llbc_b', %hv_b', ⟨%hvl_b'_bot, %hhl_b'⟩, Hvf_b'⟩
  have hvl_b' : v_llbc_b.update (toLLBCValHole (holeToValHole h_borrow)) (.borrowMut (L ℓ) v_in_llbc) = some v_llbc_b' := by
    rw [← llbcVal_update_idem hvl_b_bot]; exact hvl_b'_bot
  have hv_b'_eq : hv_b' = hv_rb :=
    (Option.some.inj ((dataValUpdate?_self hv_rb (holeToValHole h_borrow) hhl_b).symm.trans hhl_b')).symm
  have hfb_ctx_b₂_eq : fb_ctx_b₂ = f_ctx_b := by rw [hfb_eq_b₂, FracMap.add_empty_left]
  have hfl_ctx_b₂_eq : fl_ctx_b₂ = loanFracsEnv id_b := by rw [hfl_eq_b₂, FracMap.add_empty_left]
  ihave Hvf_b'' : OwnValLoanFrac (GF := GF) γt L S ρ.vars (FracMap.add f_ul f_ctx_b) (loanFracsEnv id_b) v_rb' v_llbc_b' hv_rb S_sym' $$ [Hvf_b']
  · rw [← hv_b'_eq, ← hfb_ctx_b₂_eq, ← hfl_ctx_b₂_eq, FracMap.add_empty_left]; iexact Hvf_b'
  ihave Hpt_l₀ : ((loc_l ↦llbc[γt] v_llbc_l) : IProp GF) $$ [Hpt_l]
  · dsimp only [optPointsToLoc]; iexact Hpt_l
  ihave Hpt_b₀ : ((loc_b ↦llbc[γt] v_llbc_b) : IProp GF) $$ [Hpt_b]
  · dsimp only [optPointsToLoc]; iexact Hpt_b
  have hns_l : (toLLBCValHole (holeToValHole h_loan)).insideSharedValue = Bool.false := by
    rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hnotInShr
  have hns_b : (toLLBCValHole (holeToValHole h_borrow)).insideSharedValue = Bool.false := by
    rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hfacts.borNotInShr
  ihave Hpts' : LLBC.Iris.LUpd γt M iprop((loc_l ↦llbc[γt] v_llbc_l') ∗ (loc_b ↦llbc[γt] v_llbc_b')) $$
      [Hpt_l₀ Hpt_b₀ Hmut]
  · iapply (LLBC.Iris.reorg_activateReserved_mut hll_l hll_b hvl_l' hvl_b' hisLLBC_v hsz_llbc hns_l hns_b) $$
      Hpt_l₀ Hpt_b₀ Hmut
  imod Hpts' with ⟨Hpt_l', Hpt_b'⟩
  have hρ_l' : v_rl'.isBot = Bool.false → ρ.vars.lookup? (identKey id_l) = some hv_rl := fun _ =>
    hρ_rl (Val.isBot_false_of_lookup_ne_bot hvl_l rfl)
  have hρ_b' : v_rb'.isBot = Bool.false → ρ.vars.lookup? (identKey id_b) = some hv_rb := fun _ =>
    hρ_rb (Val.isBot_false_of_lookup_ne_bot hvl_b rfl)
  let fracsEnv' : Ident → FracMap := fun id' =>
    if id' == id_l then f_ctx_l else if id' == id_b then FracMap.add f_ul f_ctx_b else fracsEnv id'
  let loanFracsEnv' : Ident → FracMap := fun id' =>
    if id' == id_l then fl_ctx_l else loanFracsEnv id'
  ihave Hid_l' : OwnIdEntry (GF := GF) γt L S S_sym' ρ.vars uMap bMap fracsEnv' loanFracsEnv' id_l v_rl' $$ [Hpt_l' Hvf_l''']
  · iapply (OwnIdEntry_equiv id_l v_rl').mpr
    iexists v_llbc_l', hv_rl
    isplitl []
    · ipureintro; refine ⟨?_, ?_, hρ_l'⟩
      · rw [← hvar_l]; cases id_l <;> simp
      · intro hn; rw [← hvar_l] at hn; cases hn
    isplitl [Hpt_l']; · rw [← hvar_l]; dsimp only [optPointsToLoc]; iexact Hpt_l'
    · simp only [fracsEnv', loanFracsEnv', beq_self_eq_true, ↓reduceIte]; iexact Hvf_l'''
  ihave Hid_b' : OwnIdEntry (GF := GF) γt L S S_sym' ρ.vars uMap bMap fracsEnv' loanFracsEnv' id_b v_rb' $$ [Hpt_b' Hvf_b'']
  · iapply (OwnIdEntry_equiv id_b v_rb').mpr
    iexists v_llbc_b', hv_rb
    isplitl []
    · ipureintro; refine ⟨?_, ?_, hρ_b'⟩
      · rw [← hvar_b]; cases id_b <;> simp
      · intro hn; rw [← hvar_b] at hn; cases hn
    isplitl [Hpt_b']; · rw [← hvar_b]; dsimp only [optPointsToLoc]; iexact Hpt_b'
    · simp only [fracsEnv', loanFracsEnv', beq_false_of_ne hne_id.symm, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      iexact Hvf_b''
  have hfold_ne : ∀ ℓ', ℓ' ≠ ℓ →
      foldEnvFrac ((Ω.set id_b v_rb').set id_l v_rl').env fracsEnv' ℓ' =
      foldEnvFrac Ω.env fracsEnv ℓ' := fun ℓ' hne => by
    refine foldEnvFrac_set2_eq fracsEnv fracsEnv' hne_id.symm hget_b hget_l
      (fun id' hnb hnl => by simp [fracsEnv', hnl, hnb]) ?_
    have hs : FracMap.single ℓ q_bor.toShrFrac ℓ' = none := by simp [FracMap.single, hne]
    simp only [fracsEnv', ↓reduceIte, hne_id.symm, beq_iff_eq]
    rw [hf_eq_l, hf_eq_b, hf_ub]
    have hsb : FracMap.add (FracMap.single ℓ q_bor.toShrFrac) f_ctx_b ℓ' = f_ctx_b ℓ' := by
      dsimp only [FracMap.add]; rw [hs]; rfl
    change optQpAdd (f_ctx_l ℓ') (optQpAdd (f_ul ℓ') (f_ctx_b ℓ')) =
      optQpAdd (optQpAdd (f_ul ℓ') (f_ctx_l ℓ')) (FracMap.add (FracMap.single ℓ q_bor.toShrFrac) f_ctx_b ℓ')
    rw [hsb]
    change (FracMap.add f_ctx_l (FracMap.add f_ul f_ctx_b)) ℓ' =
      (FracMap.add (FracMap.add f_ul f_ctx_l) f_ctx_b) ℓ'
    rw [← FracMap.add_assoc, FracMap.add_comm f_ctx_l f_ul]
  have hfold_l_ne : ∀ ℓ', ℓ' ≠ ℓ →
      foldEnvFrac ((Ω.set id_b v_rb').set id_l v_rl').env loanFracsEnv' ℓ' =
      foldEnvFrac Ω.env loanFracsEnv ℓ' := fun ℓ' hne => by
    refine foldEnvFrac_set2_eq loanFracsEnv loanFracsEnv' hne_id.symm hget_b hget_l
      (fun id' _ hnl => by simp [loanFracsEnv', hnl]) ?_
    have hl_ul_ne : fl_ul ℓ' = none := by
      have h0 := congrFun hflv_eq ℓ'
      simpa [FracMap.empty, hne] using h0
    have hid_ne : fl_ctx_l ℓ' = loanFracsEnv id_l ℓ' := by
      rw [hfl_eq_l, FracMap.add_apply, hl_ul_ne]; rfl
    simp only [loanFracsEnv', beq_self_eq_true, beq_false_of_ne hne_id.symm, ↓reduceIte, Bool.false_eq_true]
    rw [FracMap.add_apply, FracMap.add_apply, hid_ne]
  have hsym_dom_step : ∀ σ, (S_sym σ).isSome = Bool.true → (S_sym' σ).isSome = Bool.true := fun σ hs => by
    cases ho : valContainsOwnedSymB σ v with
    | true => obtain ⟨_, _, _, _, h2, _⟩ := hrel_sym.1 σ ho; simp [h2]
    | false => rw [hrel_sym.2 σ ho]; exact hs
  have hval_sym : ∀ ℓ' w, ℓ' ≠ ℓ → Ω.findSharedLoanVal? ℓ' = some w →
      ∀ {u_pl hv_s}, ValMatchesLLBCShr L S ρ.vars w u_pl hv_s S_sym →
        ValMatchesLLBCShr L S ρ.vars w u_pl hv_s S_sym' := by
    intro ℓ' w hne hf' u_pl hv_s hm
    refine ValMatchesLLBCShr.congr_symCtx (fun σ hc => (hrel_sym.2 σ ?_).symm) hm
    rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ')).mp hf' with
      ⟨id', z', hg', hzf⟩ | ⟨B, hB, z', hzm, hzf⟩
    · by_cases hid' : id' = id_l
      · subst hid'; rw [hget_l] at hg'; cases hg'
        exact valContainsOwnedSymB_false_of_findSharedLoan?_lookup
          (valSymBLinear_of_stateValSymBs_nodup hsb_nd hget_l (vh := .here) rfl) hvl_l hns_vl hne hzf hc
      · refine Bool.eq_false_iff.mpr fun ho => ?_
        have hmv := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hvl_l
          (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho))
        have hmz := mem_valAllSymBs_of_val_findSharedLoan? hzf (mem_valAllSymBs_iff.mpr hc)
        exact nodup_stateValSymBs_disjoint_env hsb_nd hget_l hg' (Ne.symm hid') σ hmv hmz
    · refine Bool.eq_false_iff.mpr fun ho => ?_
      have hmv := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hvl_l
        (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho))
      have hmz := mem_valAllSymBs_of_val_findSharedLoan? hzf (mem_valAllSymBs_iff.mpr hc)
      exact nodup_stateValSymBs_disjoint_env_abs hsb_nd hget_l hB hzm σ hmv hmz
  ihave Habs' : OwnAbsList γt M L S S_sym' ρ fracsReq fracsOut Ω.abs $$ [Habs]
  · iapply (OwnAbsList.of_unshareSymRel hrel_sym) $$ Habs
  ihave Hsb' : symRawShrBagOf γt S_sym' (stateValSymBs Ω) $$ [Hsb]
  · iapply (symRawShrBagOf_of_unshareSymRel hrel_sym (stateValSymBs Ω) hsb_dom) $$ Hsb
  iapply LLBC.Iris.LUpd_intro
  iapply (activateReserved_finish
    (ExtSymCtxPin.of_update₂ hExt hupd₁ hupd₂
      (fun σ _ hnv => Bool.eq_false_iff.mpr fun hvc =>
        hnv (EnvStateITree.containsValsSym_of_lookup hloan (by simp [Val.containsSym] at hvc; exact hvc)))
      (fun _ _ _ => rfl)
      (fun σ _ _ _ hnv => hrel_sym.2 σ (Bool.eq_false_iff.mpr fun ho =>
        hnv (EnvStateITree.containsValsSym_of_lookup hloan
          (by simp [Val.containsSym, valContainsSym_of_valContainsSymB (valContainsOwnedSymB_imp ho)])))))
    hwf' hfacts hloan hbor hborNotAbs hloanNotAbs hvalid hupd₁ hlook₃ hupd₂
    hnd hsb_nd hsb_dom hproj_dom hsym_dom_step hls hcov hpool_res hshr_e hshr_a hqt hS
    (fun ℓ' v_shr _ hf => hval ℓ' v_shr hf) hval_sym hagree hL_ext hS_ext rfl hfold_ne hfold_l_ne)
  isplitl [Hid_l' Hid_b' Hrest₂]
  · dsimp only [State.set]
    iapply (bigSepM_insert2_delete2 (OwnIdEntry γt L S S_sym' ρ.vars uMap bMap fracsEnv' loanFracsEnv') hne_id)
    isplitl [Hid_l']; · iexact Hid_l'
    isplitl [Hid_b']; · iexact Hid_b'
    · iapply (BI.BigSepM.bigSepM_mono fun {id' u'} hdel => by
        by_cases hnl : id' = id_l
        · subst hnl
          change Iris.Std.get? (Iris.Std.delete (Iris.Std.delete Ω.env id_b) id') id' = some u' at hdel
          simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        · by_cases hnb : id' = id_b
          · subst hnb
            change Iris.Std.get? (Iris.Std.delete (Iris.Std.delete Ω.env id') id_l) id' = some u' at hdel
            rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
            split at hdel
            · cases hdel
            · simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
          · have hdel' : Ω id' = some u' := by
              change Iris.Std.get? (Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l) id' = some u' at hdel
              rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
              split at hdel; · cases hdel
              rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
              split at hdel; · cases hdel
              exact hdel
            have hc_f : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
                OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv' loanFracsEnv' id' u' :=
              OwnIdEntry.congr_frac (by simp [fracsEnv', hnl, hnb]) (by simp [loanFracsEnv', hnl])
            refine hc_f.trans (OwnIdEntry.of_unshareSymRel hrel_sym fun σ hmu hmv => ?_)
            have hmv_l := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup (σ := σ) hvl_l
              (by simp [valContainsSymB, mem_valAllSymBs_iff.mp hmv]))
            exact nodup_stateValSymBs_disjoint_env hsb_nd hdel' hget_l hnl σ hmu hmv_l) $$ Hrest₂
  · iframe Habs' Hpool' Hsb'

theorem reorg_activateReserved_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} (hsub : ↑LLBC.Iris.syncN ⊆ M)
    {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hwf : ReorgWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
    (hclear₂ : Ω₁.update h_loan v = some Ω₂) (hnoLoan : Ω₂.FreshLoan ℓ)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hsize : v.sizeof = τ.sizeof) (hty : EqUpToRegions (stateValTy Ω v) τ) :
    OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt M
        iprop(⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ρ S_sym_ext) := by
  have hwf' := hwf.preserves_activateReserved
    hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty
  have hfacts := activateReserved_facts hwf hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
    hclear₁ hclear₂ hnoLoan hupd₁ hupd₂
  have hlook₃ := (reorg_activateReserved_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
    hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hupd₁ hupd₂).2.1
  by_cases hr_eq : h_loan.root = h_borrow.root
  · exact activateReserved_same_id_sound hsub hwf hwf.uniqueLoanShr hwf' hfacts hloan hbor hloanNotAbs hborNotAbs hvalid
      hnotInShr hupd₁ hlook₃ hupd₂ hsize hr_eq
  · exact activateReserved_diff_id_sound hsub hwf hwf.uniqueLoanShr hwf' hfacts hloan hbor hloanNotAbs hborNotAbs hvalid
      hnotInShr hupd₁ hlook₃ hupd₂ hsize hr_eq


private theorem Val.countLoanShr_eq_treeSum (ℓ : Loan) (z : Val) :
    z.countLoanShr ℓ = z.treeSum (fLoanShr ℓ) := by
  induction z with
  | loanShr ℓ' v ih =>
    by_cases h : ℓ' = ℓ <;>
      simp [Val.countLoanShr, Val.treeSum, fLoanShr, h, Ne.symm, ih]
  | pair _ _ ih₀ ih₁ => simp [Val.countLoanShr, Val.treeSum, ih₀, ih₁]
  | borrowMut _ _ ih | left _ _ ih | right _ _ ih =>
    simpa [Val.countLoanShr, Val.treeSum, fLoanShr] using ih
  | _ => simp [Val.countLoanShr, Val.treeSum, fLoanShr]

private theorem Val.countLoanShr_expandPair {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {z z' : Val} {vh : ValHole} (ℓ : Loan)
    (hlook : z.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : z.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some z') :
    z'.countLoanShr ℓ = z.countLoanShr ℓ := by
  rw [Val.countLoanShr_eq_treeSum, Val.countLoanShr_eq_treeSum]
  have ts := Val.treeSum_update_add (fLoanShr ℓ) hlook hupd
  simp only [Val.treeSum, fLoanShr] at ts; omega

private theorem Val.findSharedLoan?_expandPair {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {z z' w : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : z.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : z.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some z')
    (hcnt : z.countLoanShr ℓ ≤ 1) (hf : z.findSharedLoan? ℓ = some w) :
    ∃ w', z'.findSharedLoan? ℓ = some w' ∧
      (w' = w ∨ ∃ vh_w, w.lookup vh_w = some (.sym σ (.pair τ₀ τ₁)) ∧
        w.update vh_w (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some w') := by
  induction z generalizing vh z' with
  | loanShr ℓ₀ z₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hupd
      simp only [Val.findSharedLoan?] at hf ⊢
      by_cases h : ℓ₀ == ℓ
      · simp only [h, ↓reduceIte, Option.some.injEq] at hf ⊢; subst hf
        exact ⟨z₀', rfl, Or.inr ⟨vh', hlook, hz₀⟩⟩
      · simp only [h] at hf ⊢
        simp only [Val.countLoanShr] at hcnt
        exact ih hlook hz₀ (Nat.le_trans (Nat.le_add_left _ _) hcnt) hf
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      simp only [Val.countLoanShr] at hcnt
      simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      · obtain ⟨z₀', hz₀, rfl⟩ := hupd
        simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse]
        cases hf₀ : z₀.findSharedLoan? ℓ with
        | some w₀ =>
          rw [hf₀] at hf; cases hf
          obtain ⟨w', hfw', hrel⟩ := ih₀ hlook hz₀ (by omega) hf₀
          rw [hfw']; exact ⟨w', rfl, hrel⟩
        | none =>
          rw [hf₀] at hf
          have hc₀ : z₀'.countLoanShr ℓ = 0 := by
            rw [Val.countLoanShr_expandPair ℓ hlook hz₀]; exact Val.findSharedLoan?_eq_none_iff.mp hf₀
          rw [Val.findSharedLoan?_eq_none_iff.mpr hc₀]; exact ⟨w, hf, Or.inl rfl⟩
      · obtain ⟨z₁', hz₁, rfl⟩ := hupd
        simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse]
        cases hf₀ : z₀.findSharedLoan? ℓ with
        | some w₀ =>
          rw [hf₀] at hf; cases hf; exact ⟨w, rfl, Or.inl rfl⟩
        | none =>
          rw [hf₀] at hf; exact ih₁ hlook hz₁ (by omega) hf
  | left z₀ _ ih | right z₀ _ ih | borrowMut _ z₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hupd
      simp only [Val.findSharedLoan?] at hf ⊢
      exact ih hlook hz₀ hcnt hf
  | _ => simp [Val.findSharedLoan?] at hf

private theorem State.findSharedLoanVal?_expandPair {Ω Ω' : State} {h : Hole}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {ℓ : Loan} {w : Val}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) (hu' : Ω'.UniqueLoanShr)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (_huniq : h.UniqueAbsIn Ω) (hf : Ω.findSharedLoanVal? ℓ = some w) :
    ∃ w', Ω'.findSharedLoanVal? ℓ = some w' ∧
      (w' = w ∨ ∃ vh_w, w.lookup vh_w = some (.sym σ (.pair τ₀ τ₁)) ∧
        w.update vh_w (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some w') := by
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id₀, v_r, v_r', hr₀, hget₀, hvl₀, hvu₀, rfl⟩ :=
      id_lookup_update_of_insideAbs_false hia hlook hupd
    rw [State.findSharedLoanVal?_eq_some_iff (hu ℓ)] at hf
    simp only [State.findSharedLoanVal?_eq_some_iff (hu' ℓ)]
    rcases hf with ⟨id', z, hg', hfz⟩ | ⟨A, hA, z, hz, hfz⟩
    · by_cases heq : id' = id₀
      · subst heq; rw [hget₀] at hg'; cases hg'
        have hle : v_r.countLoanShr ℓ ≤ 1 := (hu ℓ).1 id' v_r hget₀
        obtain ⟨w', hfw', hrel⟩ := Val.findSharedLoan?_expandPair hvl₀ hvu₀ hle hfz
        exact ⟨w', Or.inl ⟨id', v_r', State.set_self .., hfw'⟩, hrel⟩
      · exact ⟨w, Or.inl ⟨id', z, by rw [State.set_ne _ _ heq]; exact hg', hfz⟩, Or.inl rfl⟩
    · exact ⟨w, Or.inr ⟨A, hA, z, hz, hfz⟩, Or.inl rfl⟩
  | true =>
    obtain ⟨absId, idx, A, v_r, v_r', hr₀, hfind₀, hidx₀, hlt₀, hvl₀, hvu₀, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hA₀ : A ∈ Ω.abs := List.mem_of_find?_eq_some hfind₀
    have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind₀
    rw [State.findSharedLoanVal?_eq_some_iff (hu ℓ)] at hf
    simp only [State.findSharedLoanVal?_eq_some_iff (hu' ℓ)]
    rcases hf with ⟨id', z, hg', hfz⟩ | ⟨B, hB, z, hz, hfz⟩
    · exact ⟨w, Or.inl ⟨id', z, hg', hfz⟩, Or.inl rfl⟩
    · by_cases heq_id : B.absId = absId
      · have hBA : B = A := abs_eq_of_nodup_absId hall hB hA₀ (heq_id.trans hAid.symm)
        subst B
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
        by_cases heq_j : j = idx
        · subst heq_j
          have hzr : z = v_r := by
            have h₁ : A.vals[j]? = some z := by rw [← hj_eq]; exact getElem?_pos A.vals j hj_lt
            rw [hidx₀] at h₁; exact Option.some.inj h₁.symm
          have hle : z.countLoanShr ℓ ≤ 1 := by
            have hsum := (hu ℓ).2.2.1
            have le_sum : ∀ {x : Nat} {xs : List Nat}, x ∈ xs → x ≤ xs.sum := fun {x xs} hx => by
              induction xs with
              | nil => cases hx
              | cons a tl ih =>
                rcases List.mem_cons.mp hx with rfl | htl
                · simp
                · have := ih htl; simp only [List.sum_cons]; omega
            have hmemA := le_sum (List.mem_map_of_mem hA₀ (f := fun B => listSumCnt (Val.countLoanShr ℓ) B.vals))
            have hmemz := le_sum (List.mem_map_of_mem hz (f := Val.countLoanShr ℓ))
            exact Nat.le_trans hmemz (Nat.le_trans hmemA hsum)
          rw [← hzr] at hvl₀ hvu₀
          obtain ⟨w', hfw', hrel⟩ := Val.findSharedLoan?_expandPair hvl₀ hvu₀ hle hfz
          refine ⟨w', Or.inr ⟨{ A with vals := A.vals.set j v_r' }, ?_, v_r', ?_, hfw'⟩, hrel⟩
          · dsimp only [State.updateAbsVals]
            exact List.mem_map.mpr ⟨A, hA₀, by simp [hAid]⟩
          · exact List.mem_iff_getElem.mpr ⟨j, by simpa using hlt₀, by simp⟩
        · refine ⟨w, Or.inr ⟨{ A with vals := A.vals.set idx v_r' }, ?_, z, ?_, hfz⟩, Or.inl rfl⟩
          · dsimp only [State.updateAbsVals]; exact List.mem_map.mpr ⟨A, hA₀, by simp [hAid]⟩
          · rw [← hj_eq]; exact List.mem_iff_getElem.mpr
              ⟨j, by simpa using hj_lt, by simp [List.getElem_set_ne (Ne.symm heq_j)]⟩
      · refine ⟨w, Or.inr ⟨B, ?_, z, hz, hfz⟩, Or.inl rfl⟩
        dsimp only [State.updateAbsVals]
        exact List.mem_map.mpr ⟨B, hB, by simp [heq_id]⟩

private theorem evalVal_expandPair_both {Ω Ω' : State} {ρ ρ' : DataEnv}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : DataVal} {h : Hole}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) (hu' : Ω'.UniqueLoanShr)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hρ_σ : ρ.lookup? (.sym σ) = some (hv₀.pair hv₁))
    (hρ₀ : ρ'.lookup? (.sym σ₀) = some hv₀) (hρ₁ : ρ'.lookup? (.sym σ₁) = some hv₁)
    (hρ_old : ∀ σ', ¬ Ω.FreshSym σ' → ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ'))
    (hsym_in : ∀ ℓ' w', Ω.findSharedLoanVal? ℓ' = some w' → ∀ σ', w'.containsSym σ' = Bool.true → ¬ Ω.FreshSym σ') :
    ∀ w hv?, EvalValData Ω ρ w hv? →
      (∀ σ', w.containsSym σ' = Bool.true → ¬ Ω.FreshSym σ') →
      EvalValData Ω' ρ' w hv? ∧
        ∀ vh_w w', w.lookup vh_w = some (.sym σ (.pair τ₀ τ₁)) →
          w.update vh_w (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some w' →
          EvalValData Ω' ρ' w' hv? := by
  intro w hv? he hw_sym
  induction he with
  | lit l =>
    refine ⟨.lit l, fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | rawPtr bi off τ =>
    refine ⟨.rawPtr bi off τ, fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | bot τ =>
    refine ⟨.bot τ, fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | loanMut ℓ₀ τ =>
    refine ⟨.loanMut ℓ₀ τ, fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | ignored τ =>
    refine ⟨.ignored τ, fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | sym σ' τ' =>
    have heq' : ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ') :=
      hρ_old σ' (hw_sym σ' (by simp [Val.containsSym]))
    refine ⟨by rw [← heq']; exact .sym σ' τ', fun vh w' hlk hup => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq, Val.sym.injEq] at hlk hup
      rcases hlk with ⟨rfl, hτ⟩; cases hτ; subst hup
      have hs0 := EvalValData.sym (Ω := Ω') (ρ := ρ') σ₀ τ₀; rw [hρ₀] at hs0
      have hs1 := EvalValData.sym (Ω := Ω') (ρ := ρ') σ₁ τ₁; rw [hρ₁] at hs1
      have hp := EvalValData.pair hs0 hs1
      simpa [pairDataOpt, hρ_σ] using hp
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | symB σ' τ' =>
    have heq' : ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ') :=
      hρ_old σ' (hw_sym σ' (by simp [Val.containsSym]))
    refine ⟨by rw [← heq']; exact .symB σ' τ', fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair _ _ ih₀ ih₁ =>
    have h0 := ih₀ fun σ' hc => hw_sym σ' (by simp [Val.containsSym, hc])
    have h1 := ih₁ fun σ' hc => hw_sym σ' (by simp [Val.containsSym, hc])
    refine ⟨.pair h0.1 h1.1, fun vh w' hlk hup => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlk hup <;> try contradiction
      · obtain ⟨w₀', h₀, rfl⟩ := hup; exact .pair (h0.2 vh' w₀' hlk h₀) h1.1
      · obtain ⟨w₁', h₁, rfl⟩ := hup; exact .pair h0.1 (h1.2 vh' w₁' hlk h₁)
  | left τ _ ih =>
    have h0 := ih hw_sym
    refine ⟨.left τ h0.1, fun vh w' hlk hup => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlk hup <;> try contradiction
      obtain ⟨w₀', h₀, rfl⟩ := hup; exact .left τ (h0.2 vh' w₀' hlk h₀)
  | right τ _ ih =>
    have h0 := ih hw_sym
    refine ⟨.right τ h0.1, fun vh w' hlk hup => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlk hup <;> try contradiction
      obtain ⟨w₀', h₀, rfl⟩ := hup; exact .right τ (h0.2 vh' w₀' hlk h₀)
  | borrowMut ℓ₀ _ ih =>
    have h0 := ih hw_sym
    refine ⟨.borrowMut ℓ₀ h0.1, fun vh w' hlk hup => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlk hup <;> try contradiction
      obtain ⟨w₀', h₀, rfl⟩ := hup; exact .borrowMut ℓ₀ (h0.2 vh' w₀' hlk h₀)
  | loanShr ℓ₀ _ ih =>
    have h0 := ih hw_sym
    refine ⟨.loanShr ℓ₀ h0.1, fun vh w' hlk hup => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlk hup <;> try contradiction
      obtain ⟨w₀', h₀, rfl⟩ := hup; exact .loanShr ℓ₀ (h0.2 vh' w₀' hlk h₀)
  | @borrowShr ℓ₀ τ w₀ hv_w hfind _ ih =>
    obtain ⟨w₀', hfind', hrel⟩ := State.findSharedLoanVal?_expandPair hall hu hu' hlook hupd huniq hfind
    have h0 := ih (hsym_in ℓ₀ w₀ hfind)
    have hev : EvalValData Ω' ρ' (.borrowShr ℓ₀ τ) hv_w := by
      rcases hrel with rfl | ⟨vh_w, hlk, hup⟩
      · exact .borrowShr τ hfind' h0.1
      · exact .borrowShr τ hfind' (h0.2 vh_w w₀' hlk hup)
    refine ⟨hev, fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | @borrowRes ℓ₀ τ w₀ hv_w hfind _ ih =>
    obtain ⟨w₀', hfind', hrel⟩ := State.findSharedLoanVal?_expandPair hall hu hu' hlook hupd huniq hfind
    have h0 := ih (hsym_in ℓ₀ w₀ hfind)
    have hev : EvalValData Ω' ρ' (.borrowRes ℓ₀ τ) hv_w := by
      rcases hrel with rfl | ⟨vh_w, hlk, hup⟩
      · exact .borrowRes τ hfind' h0.1
      · exact .borrowRes τ hfind' (h0.2 vh_w w₀' hlk hup)
    refine ⟨hev, fun vh _ hlk _ => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk

private theorem Val.expandPair_abs_props {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {v v' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : v.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some v') :
    v'.ty = v.ty ∧
    activeLoanMutTys v' = activeLoanMutTys v ∧ activeBorrowMutTys v' = activeBorrowMutTys v ∧
    (∀ ℓ, v'.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, v'.containsLoanShr ℓ = v.containsLoanShr ℓ) := by
  induction v generalizing vh v' with
  | sym σ' τ' =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq, Val.sym.injEq] at hlook hupd
      rcases hlook with ⟨rfl, rfl⟩; subst hupd
      exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | pair _ _ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      · obtain ⟨v₀', h₀, rfl⟩ := hupd; obtain ⟨pty, p1, p2, p3, p4⟩ := ih₀ hlook h₀
        exact ⟨by simp [Val.ty, pty], by simp [activeLoanMutTys, p1],
          by simp [activeBorrowMutTys, p2],
          fun ℓ => by simp [Val.containsBorrowShrRes, p3 ℓ], fun ℓ => by simp [Val.containsLoanShr, p4 ℓ]⟩
      · obtain ⟨v₁', h₁, rfl⟩ := hupd; obtain ⟨pty, p1, p2, p3, p4⟩ := ih₁ hlook h₁
        exact ⟨by simp [Val.ty, pty], by simp [activeLoanMutTys, p1],
          by simp [activeBorrowMutTys, p2],
          fun ℓ => by simp [Val.containsBorrowShrRes, p3 ℓ], fun ℓ => by simp [Val.containsLoanShr, p4 ℓ]⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      obtain ⟨v₀', h₀, rfl⟩ := hupd; obtain ⟨pty, p1, p2, p3, p4⟩ := ih hlook h₀
      first
      | exact ⟨by simp [Val.ty, pty], p1, p2,
          fun ℓ => by simp [Val.containsBorrowShrRes, p3 ℓ], fun ℓ => by simp [Val.containsLoanShr, p4 ℓ]⟩
      | exact ⟨by simp [Val.ty, pty], p1, by simp [activeBorrowMutTys, pty],
          fun ℓ => by simp [Val.containsBorrowShrRes, p3 ℓ], fun ℓ => by simp [Val.containsLoanShr, p4 ℓ]⟩
      | exact ⟨pty, p1, p2,
          fun ℓ => by simp [Val.containsBorrowShrRes, p3 ℓ], fun ℓ => by simp [Val.containsLoanShr, p4 ℓ]⟩
  | _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

private theorem State.not_freshSym_of_findSharedLoanVal? {Ω : State} {ℓ : Loan} {w : Val}
    (hu : Ω.UniqueLoanShr) (hf : Ω.findSharedLoanVal? ℓ = some w) :
    ∀ σ', w.containsSym σ' = Bool.true → ¬ Ω.FreshSym σ' := fun σ' hc hfr => by
  rw [State.findSharedLoanVal?_eq_some_iff (hu ℓ)] at hf
  rcases hf with ⟨id, z, hg, hfz⟩ | ⟨A, hA, z, hz, hfz⟩
  · exact hfr (Or.inl ⟨id, z, hg, Val.containsSym_of_findSharedLoan? hfz hc⟩)
  · refine hfr (Or.inr ⟨A, hA, ?_⟩)
    simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
    exact Or.inl ⟨z, hz, Val.containsSym_of_findSharedLoan? hfz hc⟩

private theorem expandPair_agree' {Ω Ω' : State} {ρ : DataEnv}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : DataVal} {h : Hole}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) (hu' : Ω'.UniqueLoanShr)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hρ_σ : ρ.lookup? (.sym σ) = some (hv₀.pair hv₁))
    {qTargets : FracMap} {S : ShrCtx} (hagree : ShrCtxLocalEvalAgree qTargets Ω ρ S) :
    ShrCtxLocalEvalAgree qTargets Ω' ((ρ.set (.sym σ₀) hv₀).set (.sym σ₁) hv₁) S := by
  let ρ' := (ρ.set (.sym σ₀) hv₀).set (.sym σ₁) hv₁
  have hρ₀ : ρ'.lookup? (.sym σ₀) = some hv₀ := by
    simp [ρ', DataEnv.lookup?_set, hne]
  have hρ₁ : ρ'.lookup? (.sym σ₁) = some hv₁ := by simp [ρ', DataEnv.lookup?_set]
  have hρ_old : ∀ σ', ¬ Ω.FreshSym σ' → ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ') := fun σ' hnf => by
    have hne₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
    have hne₁ : σ' ≠ σ₁ := fun he => hnf (he.symm ▸ hfresh₁)
    simp [ρ', DataEnv.lookup?_set, hne₁, hne₀]
  intro ℓ u_pl hv_s hq hS
  obtain ⟨w, hfw, hew⟩ := hagree ℓ u_pl hv_s hq hS
  obtain ⟨w', hfw', hrel⟩ := State.findSharedLoanVal?_expandPair hall hu hu' hlook hupd huniq hfw
  have hboth := evalVal_expandPair_both hall hu hu' hlook hupd huniq hρ_σ hρ₀ hρ₁ hρ_old
    (fun ℓ' w'' hf'' => State.not_freshSym_of_findSharedLoanVal? hu hf'')
    w (some hv_s) hew (State.not_freshSym_of_findSharedLoanVal? hu hfw)
  rcases hrel with rfl | ⟨vh_w, hlk, hup⟩
  · exact ⟨w', hfw', hboth.1⟩
  · exact ⟨w', hfw', hboth.2 vh_w w' hlk hup⟩

private theorem State.containsLoanShr_of_findSharedLoanVal?_self {Ω : State} {ℓ : Loan} {w : Val}
    (hu : Ω.UniqueLoanShr) (hf : Ω.findSharedLoanVal? ℓ = some w) : Ω.containsLoanShr ℓ := by
  rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ)).mp hf with ⟨id, z, hg, hfz⟩ | ⟨A, hA, z, hz, hfz⟩
  · exact .inl ⟨id, z, hg, Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hfz)⟩
  · exact .inr ⟨A, hA, List.any_eq_true.mpr ⟨z, hz,
      Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hfz)⟩⟩

private theorem ValMatchesLLBCShr.expandPair {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ' : DataEnv}
    {S_sym : SymCtx} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : DataVal}
    (hρσ : ρ'.lookup? (.sym σ) = some (hv₀.pair hv₁))
    (hρ₀ : ρ'.lookup? (.sym σ₀) = some hv₀)
    (hρ₁ : ρ'.lookup? (.sym σ₁) = some hv₁) :
    ∀ {w w' : Val} {vh : ValHole} {u_pl : LLBC.Val} {hv_s : DataVal},
      w.lookup vh = some (.sym σ (.pair τ₀ τ₁)) →
      w.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some w' →
      ValMatchesLLBCShr L S ρ' w u_pl hv_s S_sym →
      ValMatchesLLBCShr L S ρ' w' u_pl hv_s S_sym := by
  intro w
  induction w with
  | sym σ' τ' =>
    intro w' vh u_pl hv_s hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq, Val.sym.injEq] at hlk hup
      rcases hlk with ⟨rfl, rfl⟩; subst hup
      dsimp only [ValMatchesLLBCShr] at hvm
      rcases hvm with ⟨hρ_s, hp_pair, _⟩
      rw [hρσ] at hρ_s; cases hρ_s
      obtain ⟨v₀, v₁, hv₀', hv₁', rfl, heq_p, hp₀, hp₁⟩ := ShrPlainValTy.inv_pair hp_pair
      cases heq_p
      exact ⟨v₀, v₁, hv₀, hv₁, rfl, rfl, ⟨hρ₀, hp₀, hp₀.sizeof_eq⟩, ⟨hρ₁, hp₁, hp₁.sizeof_eq⟩⟩
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | symB σ' τ' =>
    intro _ vh _ _ hlk _ _
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair z₀ z₁ ih₀ ih₁ =>
    intro w' vh u_pl hv_s hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      rcases hvm with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      · obtain ⟨z₀', hz₀, rfl⟩ := hup
        exact ⟨u₀, u₁, h₀, h₁, rfl, rfl, ih₀ hlk hz₀ hm₀, hm₁⟩
      · obtain ⟨z₁', hz₁, rfl⟩ := hup
        exact ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, ih₁ hlk hz₁ hm₁⟩
  | left z₀ _ ih =>
    intro w' vh u_pl hv_s hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      rcases hvm with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup
      exact ⟨u₀, τ', h₀, rfl, hsz, rfl, ih hlk hz₀ hm₀⟩
  | right z₀ _ ih =>
    intro w' vh u_pl hv_s hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      rcases hvm with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup
      exact ⟨u₀, τ', h₀, rfl, hsz, rfl, ih hlk hz₀ hm₀⟩
  | borrowMut _ z₀ ih =>
    intro w' vh u_pl hv_s hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      rcases hvm with ⟨u₀, rfl, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup
      exact ⟨u₀, rfl, ih hlk hz₀ hm₀⟩
  | loanShr _ z₀ ih =>
    intro w' vh u_pl hv_s hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      rcases hvm with ⟨hS₀, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup
      exact ⟨hS₀, ih hlk hz₀ hm₀⟩
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    intro _ vh _ _ hlk _ _
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk

private theorem Val.expandPair_loan_props {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {w w' : Val} {vh : ValHole}
    (hlk : w.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    (hup : w.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some w') (ℓ : Loan) :
    w'.containsLoan ℓ = w.containsLoan ℓ ∧ w'.containsLoanMut ℓ = w.containsLoanMut ℓ := by
  induction w generalizing vh w' with
  | sym _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hup; subst hup
      simp [Val.containsLoan, Val.containsLoanMut]
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      · obtain ⟨z₀', hz₀, rfl⟩ := hup; obtain ⟨p1, p2⟩ := ih₀ hlk hz₀
        simp [Val.containsLoan, Val.containsLoanMut, p1, p2]
      · obtain ⟨z₁', hz₁, rfl⟩ := hup; obtain ⟨p1, p2⟩ := ih₁ hlk hz₁
        simp [Val.containsLoan, Val.containsLoanMut, p1, p2]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨_, hz₀, rfl⟩ := hup; obtain ⟨p1, p2⟩ := ih hlk hz₀
      simp [Val.containsLoan, Val.containsLoanMut, p1, p2]
  | _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk

private theorem valAllSymBs_expandPair {v v' : Val} {vh : ValHole}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hlk : v.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : v.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some v') :
    valAllSymBs v' = valAllSymBs v := by
  induction v generalizing vh v' with
  | sym σ' τ' =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq, Val.sym.injEq] at hlk hupd
      rcases hlk with ⟨rfl, rfl⟩; subst hupd; rfl
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlk <;>
        simp only [Option.map_eq_some_iff] at hupd <;>
        try contradiction
      · obtain ⟨a', ha', rfl⟩ := hupd; simp only [valAllSymBs, iha hlk ha']
      · obtain ⟨b', hb', rfl⟩ := hupd; simp only [valAllSymBs, ihb hlk hb']
  | left a τ ih | right a τ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlk <;>
        simp only [Option.map_eq_some_iff] at hupd <;>
        try contradiction
      obtain ⟨a', ha', rfl⟩ := hupd; simp only [valAllSymBs, ih hlk ha']
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk

private theorem expandPair_abs_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : SymMode} {Ω Ω' : State} {ρ : SemEnv Eff}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : DataVal}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hia : h.insideAbs = Bool.true)
    (hρ_σ : ρ.getVar (.sym σ) = some (.pair hv₀ hv₁))
    (hwt₀ : DataValHasTy hv₀ (eraseTyData τ₀))
    (hwt₁ : DataValHasTy hv₁ (eraseTyData τ₁))
    {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      ⌜ReorgWF Ω' ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁)⌝ ∗
        OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁) S_sym_ext := by
  let ρ' := (ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁
  have hwf' := hwf.preserves_expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq hwt₀ hwt₁
  obtain ⟨absId, idx, A, v_r, v_r', _, hfind, hidx, hlt, hvl, hvu, rfl⟩ :=
    abs_lookup_update_of_insideAbs_true hia hlook hupd
  have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hfind
  have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind
  obtain ⟨hty_eq, hlm_eq, hbm_eq, hbr_eq, hls_eq⟩ := Val.expandPair_abs_props hvl hvu
  have hln_eq := Val.expandPair_loan_props hvl hvu
  have hflat_eq : ∀ {α : Type} (f : Val → List α) (vs : List Val) (i : Nat),
      vs[i]? = some v_r → f v_r' = f v_r → (vs.set i v_r').flatMap f = vs.flatMap f := by
    intro α f vs i; induction vs generalizing i <;> cases i <;> simp_all
  have hany_eq : ∀ (p : Val → Bool) (vs : List Val) (i : Nat),
      vs[i]? = some v_r → p v_r' = p v_r → (vs.set i v_r').any p = vs.any p := by
    intro p vs i; induction vs generalizing i <;> cases i <;> simp_all
  let A' : RegionAbs := { A with vals := A.vals.set idx v_r' }
  have hA'_lm : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := hflat_eq _ A.vals idx hidx hlm_eq
  have hA'_bm : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := hflat_eq _ A.vals idx hidx hbm_eq
  have hA'_br : ∀ ℓ, A'.containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ :=
    fun ℓ => hany_eq (Val.containsBorrowShrRes ℓ) A.vals idx hidx (hbr_eq ℓ)
  have hA'_ls : ∀ ℓ, A'.containsLoanShr ℓ = A.containsLoanShr ℓ :=
    fun ℓ => hany_eq (Val.containsLoanShr ℓ) A.vals idx hidx (hls_eq ℓ)
  have hA'_cl : ∀ ℓ, A'.containsLoan ℓ = A.containsLoan ℓ := fun ℓ => by
    simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan, A']
    rw [hany_eq (Val.containsLoan ℓ) A.vals idx hidx (hln_eq ℓ).1]
  have hA'_cm : ∀ ℓ, A'.containsLoanMut ℓ = A.containsLoanMut ℓ :=
    fun ℓ => hany_eq (Val.containsLoanMut ℓ) A.vals idx hidx (hln_eq ℓ).2
  have hA'_symbs : A'.vals.flatMap valAllSymBs = A.vals.flatMap valAllSymBs :=
    hflat_eq valAllSymBs A.vals idx hidx (valAllSymBs_expandPair hvl hvu)
  have hρ_old : ∀ σ', ¬ Ω.FreshSym σ' → ρ'.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hnf => by
    have hne₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
    have hne₁ : σ' ≠ σ₁ := fun he => hnf (he.symm ▸ hfresh₁)
    simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne₁, hne₀]
  have hρ_id : ∀ id v, Ω.get? id = some v → v.isBot = Bool.false →
      ρ'.vars.lookup? (identKey id) = ρ.vars.lookup? (identKey id) := fun id _ _ _ => by
    simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, identKey_ne_sym]
  have hρ_back : ∀ B ∈ Ω.abs, ρ'.getBack B.absId = ρ.getBack B.absId := fun _ _ => rfl
  have hagree' : ∀ {S : ShrCtx}, ShrCtxLocalEvalAgree qTargets Ω ρ.vars S →
      ShrCtxLocalEvalAgree qTargets (Ω.updateAbsVals absId (A.vals.set idx v_r')) ρ'.vars S := fun hagree => by
    have hρ₀ : ρ'.vars.lookup? (.sym σ₀) = some hv₀ := by
      simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne]
    have hρ₁ : ρ'.vars.lookup? (.sym σ₁) = some hv₁ := by
      simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]
    intro ℓ u_pl hv_s hq hS
    obtain ⟨w, hfw, hew⟩ := hagree ℓ u_pl hv_s hq hS
    obtain ⟨w', hfw', hrel⟩ := State.findSharedLoanVal?_expandPair hwf.wf.allUniqueAbs
      hwf.uniqueLoanShr hwf'.uniqueLoanShr hlook hupd huniq hfw
    have hboth := evalVal_expandPair_both hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf'.uniqueLoanShr
      hlook hupd huniq hρ_σ hρ₀ hρ₁ hρ_old
      (fun ℓ' w'' hf'' => State.not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hf'')
      w (some hv_s) hew (State.not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hfw)
    rcases hrel with rfl | ⟨vh_w, hlk, hup⟩
    · exact ⟨w', hfw', hboth.1⟩
    · exact ⟨w', hfw', hboth.2 vh_w w' hlk hup⟩
  have hnot_fresh_σ : ¬ Ω.FreshSym σ := fun hfr => by
    refine hfr (Or.inr ⟨A, hA, ?_⟩)
    simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
    exact Or.inl ⟨v_r, List.mem_of_getElem? hidx,
      containsSym_of_valContainsSymWithTy
        (valContainsSymWithTy_of_lookup (τ := τ₀.pair τ₁) hvl (by simp [valContainsSymWithTy]))⟩
  have hρ₀ : ρ'.vars.lookup? (.sym σ₀) = some hv₀ := by
    simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne]
  have hρ₁ : ρ'.vars.lookup? (.sym σ₁) = some hv₁ := by
    simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]
  have hρ'_σ : ρ'.vars.lookup? (.sym σ) = some (.pair hv₀ hv₁) := (hρ_old σ hnot_fresh_σ).trans hρ_σ
  iintro Hframe
  isplitl []; · ipureintro; exact hwf'
  icases OwnStateFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt,
      ⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
       %hq, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      Henv, Habs, Hpool, Hsb⟩
  have hall_abs : ∀ {abs : List RegionAbs}, (abs.map RegionAbs.absId).Nodup →
      ∀ B₀ ∈ abs, B₀.absId = A.absId → A ∈ abs → B₀ = A := by
    intro abs hnd; induction abs with
    | nil => intro _ h; cases h
    | cons X xs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd ⊢
      rintro B₀ (rfl | hB₀) hBid (rfl | hA₀)
      · rfl
      · exact False.elim (hnd.1 (hBid ▸ List.mem_map_of_mem hA₀))
      · exact False.elim (hnd.1 (hBid ▸ List.mem_map_of_mem hB₀))
      · exact ih hnd.2 B₀ hB₀ hBid hA₀
  dsimp only [OwnStateFrameAt]
  ihave Hstate_ρ' : OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ' $$ [Henv Habs Hpool Hsb]
  · iapply (OwnStateWith.congr_env hρ_old hρ_id hρ_back)
    dsimp only [OwnStateWith]
    isplitl []
    · ipureintro
      exact ⟨habs_nodup, hsb_nd, hsb_dom, hproj_dom, hls_nodup, hpool_mem, hpool_res, hshr_env, hshr_abs,
        hq, hS, hval, hagree, hL_ext, hS_ext⟩
    iframe Henv Habs Hpool Hsb
  icases (OwnStateWith.updateAbsVals hA) $$ Hstate_ρ' with ⟨HabsA, Hpool', Hclose⟩
  icases OwnAbsEntry.extract_dom $$ HabsA with ⟨HabsA, ⟨%hq_req, _⟩⟩
  ihave HabsA' : OwnAbsEntry γt M L S S_sym ρ' (fracsReq A.absId) (fracsOut A.absId) A' $$ [HabsA]
  · iapply (OwnAbsEntry.congr_abs (A := A) (A' := A') rfl hA'_lm hA'_bm hA'_br
      (fun ℓ hq' => by rw [hA'_ls]; exact hq_req ℓ hq')
      rfl
      (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu
        (ShrSkelLe.of_noLoanShr (by simp [valHasNoLoanShr]))))) $$ HabsA
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv,
    (fun a => if (a == A.absId) = true then fracsReq A.absId else fracsReq a),
    (fun a => if (a == A.absId) = true then fracsOut A.absId else fracsOut a),
    f_pool, ls_pool
  isplitl []
  · ipureintro
    exact ExtSymCtxPin.of_update hExt hupd
      (fun σ' ⟨B, hB, τ_b, R_b, hp⟩ _ => by
        have hcs := State.containsSym_of_projBorrows hB hp
        have hne₀ : σ₀ ≠ σ' := fun he => hfresh₀ (he ▸ hcs)
        have hne₁ : σ₁ ≠ σ' := fun he => hfresh₁ (he ▸ hcs)
        simp [Val.containsSym, hne₀.symm, hne₁.symm])
      (fun _ _ _ _ _ => rfl)
  rw [← hAid]
  iapply Hclose $$ %(A.vals.set idx v_r') %(fracsReq A.absId) %(fracsOut A.absId) %f_pool %ls_pool [] HabsA' Hpool'
  ipureintro
  have hreq_eq : (fun a => if (a == A.absId) = true then fracsReq A.absId else fracsReq a) = fracsReq :=
    funext fun a => by by_cases ha : a = A.absId <;> simp [ha]
  have hout_eq : (fun a => if (a == A.absId) = true then fracsOut A.absId else fracsOut a) = fracsOut :=
    funext fun a => by by_cases ha : a = A.absId <;> simp [ha]
  have hfold_eq : foldAbsFrac (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).abs
      (fun a => if (a == A.absId) = true then fracsOut A.absId else fracsOut a) =
      foldAbsFrac Ω.abs fracsOut := by
    rw [hout_eq]; exact foldAbsFrac_updateAbsVals fracsOut A.absId (A.vals.set idx v_r')
  have hcls_back : ∀ ℓ, (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).containsLoanShr ℓ → Ω.containsLoanShr ℓ := by
    rintro ℓ (⟨id, v, hg, hcs⟩ | ⟨B, hB, hcs⟩)
    · exact .inl ⟨id, v, hg, hcs⟩
    · dsimp only [State.updateAbsVals] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBid : B₀.absId = A.absId
      · have hBA : B₀ = A := hall_abs habs_nodup B₀ hB₀ hBid hA
        rw [hBA] at hcs; simp only [beq_self_eq_true, ↓reduceIte] at hcs
        have hcs' : A'.containsLoanShr ℓ = true := hcs
        rw [hA'_ls] at hcs'; exact .inr ⟨A, hA, hcs'⟩
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hcs
        exact .inr ⟨B₀, hB₀, hcs⟩
  have hbr_fwd : ∀ ℓ, Ω.containsBorrowShrRes ℓ → (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).containsBorrowShrRes ℓ := by
    rintro ℓ (⟨id, v, hg, hc⟩ | ⟨B₀, hB₀, hc⟩)
    · exact .inl ⟨id, v, hg, hc⟩
    · refine .inr ⟨if B₀.absId == A.absId then { B₀ with vals := A.vals.set idx v_r' } else B₀,
        List.mem_map_of_mem hB₀, ?_⟩
      by_cases hBid : B₀.absId = A.absId
      · have hBA : B₀ = A := hall_abs habs_nodup B₀ hB₀ hBid hA
        rw [hBA] at hc ⊢; simp only [beq_self_eq_true, ↓reduceIte]
        exact (hA'_br ℓ).trans hc
      · simp [beq_false_of_ne hBid, hc]
  have hfind_bwd : ∀ ℓ v_shr, (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).findSharedLoanVal? ℓ = some v_shr →
      ∃ w, Ω.findSharedLoanVal? ℓ = some w ∧
        (v_shr = w ∨ ∃ vh_w, w.lookup vh_w = some (.sym σ (τ₀.pair τ₁)) ∧
          w.update vh_w (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some v_shr) := by
    intro ℓ v_shr hf'
    have hΩ'_eq : Ω.updateAbsVals A.absId (A.vals.set idx v_r') = Ω.updateAbsVals absId (A.vals.set idx v_r') := by rw [hAid]
    have hc_Ω : Ω.containsLoanShr ℓ := hcls_back ℓ (State.containsLoanShr_of_findSharedLoanVal?_self
      (hΩ'_eq ▸ hwf'.uniqueLoanShr) hf')
    obtain ⟨w, hfw⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hwf.uniqueLoanShr ℓ) hc_Ω
    obtain ⟨w', hfw', hrel⟩ := State.findSharedLoanVal?_expandPair hwf.wf.allUniqueAbs
      hwf.uniqueLoanShr hwf'.uniqueLoanShr hlook hupd huniq hfw
    rw [← hΩ'_eq, hf'] at hfw'; cases hfw'
    exact ⟨w, hfw, hrel⟩
  refine ⟨hA'_symbs ▸ List.Perm.refl _, hls_nodup, hpool_mem, fun ℓ hc => hpool_res ℓ (hcls_back ℓ hc), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ⟨id, v, hg, hcs⟩; rw [hfold_eq]
    exact hshr_env ℓ ⟨id, v, hg, hcs⟩
  · intro ℓ B hB hcs
    rw [hfold_eq, hreq_eq]
    dsimp only [State.updateAbsVals] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    by_cases hBid : B₀.absId = A.absId
    · have hBA : B₀ = A := hall_abs habs_nodup B₀ hB₀ hBid hA
      rw [hBA] at hcs ⊢; simp only [beq_self_eq_true, ↓reduceIte] at hcs ⊢
      have hcs' : A'.containsLoanShr ℓ = true := hcs
      rw [hA'_ls] at hcs'; exact hshr_abs ℓ A hA hcs'
    · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hcs ⊢
      exact hshr_abs ℓ B₀ hB₀ hcs
  · intro ℓ q hqf
    obtain ⟨hbr_q, hnoc, hft⟩ := hq ℓ q hqf
    exact ⟨hbr_fwd ℓ hbr_q, fun hc' => hnoc (hcls_back ℓ hc'), by rw [hfold_eq]; exact hft⟩
  · intro ℓ hs; rw [hfold_eq] at hs; exact hS ℓ hs
  · intro ℓ v_shr hf'
    obtain ⟨w, hfw, hrel⟩ := hfind_bwd ℓ v_shr hf'
    obtain ⟨u_pl, hv_s, hSℓ, hno_ls, hvm⟩ := hval ℓ w hfw
    have hvm' : ValMatchesLLBCShr L S ρ'.vars w u_pl hv_s S_sym :=
      ValMatchesLLBCShr.congr_env (fun σ' hc => (hρ_old σ' (State.not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hfw σ' hc)).symm) hvm
    refine ⟨u_pl, hv_s, hSℓ, hno_ls, ?_⟩
    rcases hrel with rfl | ⟨vh_w, hlk, hup⟩
    · exact hvm'
    · exact ValMatchesLLBCShr.expandPair hρ'_σ hρ₀ hρ₁ hlk hup hvm'
  · rw [hAid]; exact hagree' hagree
  · intro ℓ ℓ_pl hLe
    obtain ⟨hcl, hnls, hnlm, _⟩ := hL_ext ℓ ℓ_pl hLe
    refine ⟨?_, ?_, ?_⟩
    · rcases hcl with ⟨id, v, hg, hc⟩ | ⟨B₀, hB₀, hc⟩
      · exact .inl ⟨id, v, hg, hc⟩
      · refine .inr ⟨if B₀.absId == A.absId then { B₀ with vals := A.vals.set idx v_r' } else B₀,
          List.mem_map_of_mem hB₀, ?_⟩
        by_cases hBid : B₀.absId = A.absId
        · rw [hall_abs habs_nodup B₀ hB₀ hBid hA] at hc ⊢
          simp only [beq_self_eq_true, ↓reduceIte]; exact (hA'_cl ℓ).trans hc
        · simp [beq_false_of_ne hBid, hc]
    · rw [hA'_ls]; exact Bool.eq_false_iff.mpr fun hc => hnls (.inr ⟨A, hA, hc⟩)
    · rw [hA'_cm]; exact Bool.eq_false_iff.mpr fun hc => hnlm (.inr ⟨A, hA, hc⟩)

private theorem OwnShrPayload.expandPair_at_hole {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ' : DataEnv}
    {S_sym : SymCtx} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : DataVal}
    (hρσ : ρ'.lookup? (.sym σ) = some (hv₀.pair hv₁))
    (hρ₀ : ρ'.lookup? (.sym σ₀) = some hv₀)
    (hρ₁ : ρ'.lookup? (.sym σ₁) = some hv₁) :
    ∀ {w w' : Val} {vh : ValHole} {q_amb : PosFrac} {a : PL.Addr} {fb fl : FracMap}
      {u_llbc : LLBC.Val} {hv : DataVal},
      w.lookup vh = some (.sym σ (.pair τ₀ τ₁)) →
      w.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some w' →
      OwnShrPayload (GF := GF) γt L S ρ' q_amb a fb fl w u_llbc hv S_sym ⊢
        OwnShrPayload γt L S ρ' q_amb a fb fl w' u_llbc hv S_sym := by
  intro w
  induction w with
  | sym σ' τ' =>
    intro w' vh q_amb a fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq, Val.sym.injEq] at hlk hup
      rcases hlk with ⟨rfl, rfl⟩; subst hup
      dsimp only [OwnShrPayload]
      iintro ⟨⟨%hρ_u, %hp_pair, _, %hfb, %hfl⟩, Hcells⟩
      rw [hρσ] at hρ_u; cases hρ_u
      obtain ⟨v₀, v₁, hv₀', hv₁', rfl, heq_p, hp₀, hp₁⟩ := ShrPlainValTy.inv_pair hp_pair
      cases heq_p
      dsimp only [shrValCellsN]
      icases Hcells with ⟨Hc₀, Hc₁⟩
      iexists v₀, v₁, hv₀, hv₁, FracMap.empty, FracMap.empty, FracMap.empty, FracMap.empty
      isplitl []
      · ipureintro; exact ⟨rfl, rfl, by rw [hfb, FracMap.add_empty_left], by rw [hfl, FracMap.add_empty_left]⟩
      isplitl [Hc₀]
      · dsimp only [PosFrac.step]; iframe Hc₀; ipureintro; exact ⟨hρ₀, hp₀, hp₀.sizeof_eq, rfl, rfl⟩
      · dsimp only [PosFrac.step]; iframe Hc₁; ipureintro; exact ⟨hρ₁, hp₁, hp₁.sizeof_eq, rfl, rfl⟩
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair z₀ z₁ ih₀ ih₁ =>
    intro w' vh q_amb a fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      dsimp only [OwnShrPayload]
      iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      · obtain ⟨z₀', hz₀, rfl⟩ := hup
        dsimp only [OwnShrPayload]
        iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        isplitl [H₀]; · iapply (ih₀ hlk hz₀) $$ H₀
        · iexact H₁
      · obtain ⟨z₁', hz₁, rfl⟩ := hup
        dsimp only [OwnShrPayload]
        iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        isplitl [H₀]; · iexact H₀
        · iapply (ih₁ hlk hz₁) $$ H₁
  | left z₀ _ ih | right z₀ _ ih =>
    intro w' vh q_amb a fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnShrPayload]
      iintro ⟨%u₀, %τ', %h₀, %hp, Htag, Hsub, Hpad⟩
      iexists u₀, τ', h₀; iframe Htag Hpad
      isplitl []; · ipureintro; exact hp
      iapply (ih hlk hz₀) $$ Hsub
  | borrowMut _ z₀ ih =>
    intro w' vh q_amb a fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnShrPayload]
      iintro ⟨%a', %v_in, %heq, #Haddr, Hptr, Hsub⟩
      iexists a', v_in; iframe Haddr Hptr
      isplitl []; · ipureintro; exact heq
      iapply (ih hlk hz₀) $$ Hsub
  | loanShr _ z₀ ih =>
    intro w' vh q_amb a fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnShrPayload]
      iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
      iexists q_k, q_o, v_in, fl_in; iframe Haddr
      isplitl []; · ipureintro; exact hp
      iapply (ih hlk hz₀) $$ Hsub
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    intro _ vh _ _ _ _ _ _ hlk _
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk

private theorem OwnValLoanFrac.expandPair_at_hole {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ' : DataEnv}
    {S_sym : SymCtx} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : DataVal}
    (hρσ : ρ'.lookup? (.sym σ) = some (hv₀.pair hv₁))
    (hρ₀ : ρ'.lookup? (.sym σ₀) = some hv₀)
    (hρ₁ : ρ'.lookup? (.sym σ₁) = some hv₁) :
    ∀ {w w' : Val} {vh : ValHole} {fb fl : FracMap} {u_llbc : LLBC.Val} {hv : DataVal},
      w.lookup vh = some (.sym σ (.pair τ₀ τ₁)) →
      w.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some w' →
      OwnValLoanFrac (GF := GF) γt L S ρ' fb fl w u_llbc hv S_sym ⊢
        OwnValLoanFrac γt L S ρ' fb fl w' u_llbc hv S_sym := by
  intro w
  induction w with
  | sym σ' τ' =>
    intro w' vh fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq, Val.sym.injEq] at hlk hup
      rcases hlk with ⟨rfl, rfl⟩; subst hup
      dsimp only [OwnValLoanFrac]
      iintro ⟨%hρ_u, %hp_pair, _, %hfb, %hfl⟩
      rw [hρσ] at hρ_u; cases hρ_u
      obtain ⟨v₀, v₁, hv₀', hv₁', rfl, heq_p, hp₀, hp₁⟩ := OwnPlainValTy.inv_pair hp_pair
      cases heq_p
      iexists v₀, v₁, hv₀, hv₁, FracMap.empty, FracMap.empty, FracMap.empty, FracMap.empty
      isplitl []
      · ipureintro; exact ⟨rfl, rfl, by rw [hfb, FracMap.add_empty_left], by rw [hfl, FracMap.add_empty_left]⟩
      isplitl []
      · ipureintro; exact ⟨hρ₀, hp₀, hp₀.sizeof_eq, rfl, rfl⟩
      · ipureintro; exact ⟨hρ₁, hp₁, hp₁.sizeof_eq, rfl, rfl⟩
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair z₀ z₁ ih₀ ih₁ =>
    intro w' vh fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      dsimp only [OwnValLoanFrac]
      iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      · obtain ⟨z₀', hz₀, rfl⟩ := hup
        dsimp only [OwnValLoanFrac]
        iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        isplitl [H₀]; · iapply (ih₀ hlk hz₀) $$ H₀
        · iexact H₁
      · obtain ⟨z₁', hz₁, rfl⟩ := hup
        dsimp only [OwnValLoanFrac]
        iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        isplitl [H₀]; · iexact H₀
        · iapply (ih₁ hlk hz₁) $$ H₁
  | left z₀ _ ih | right z₀ _ ih =>
    intro w' vh fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnValLoanFrac]
      iintro ⟨%u₀, %τ', %h₀, %hp, Hsub⟩
      iexists u₀, τ', h₀; isplitl []; · ipureintro; exact hp
      iapply (ih hlk hz₀) $$ Hsub
  | borrowMut _ z₀ ih =>
    intro w' vh fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnValLoanFrac]
      iintro ⟨%v_in, %heq, Hsub⟩
      iexists v_in; isplitl []; · ipureintro; exact heq
      iapply (ih hlk hz₀) $$ Hsub
  | loanShr _ z₀ _ =>
    intro w' vh fb fl u_llbc hv hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hlk hup <;>
        try contradiction
      obtain ⟨z₀', hz₀, rfl⟩ := hup
      dsimp only [OwnValLoanFrac]
      iintro ⟨%q_k, %q_o, %a, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
      iexists q_k, q_o, a, v_in, fl_in; iframe Haddr
      isplitl []; · ipureintro; exact hp
      iapply (OwnShrPayload.expandPair_at_hole hρσ hρ₀ hρ₁ hlk hz₀) $$ Hsub
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    intro _ vh _ _ _ _ hlk _
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk

private theorem expandPair_nonAbs_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : SymMode} {Ω Ω' : State} {ρ : SemEnv Eff}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : DataVal}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hna : h.insideAbs = Bool.false)
    (hρ_σ : ρ.getVar (.sym σ) = some (.pair hv₀ hv₁))
    (hwt₀ : DataValHasTy hv₀ (eraseTyData τ₀))
    (hwt₁ : DataValHasTy hv₁ (eraseTyData τ₁))
    {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      |={M}=> ⌜ReorgWF Ω' ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁)⌝ ∗
        OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁) S_sym_ext := by
  let ρ' := (ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁
  have hwf' := hwf.preserves_expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq hwt₀ hwt₁
  obtain ⟨id, v_r, v_r', hr, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  obtain ⟨_, _, _, hbr_eq, hls_eq⟩ := Val.expandPair_abs_props hvl hvu
  have hln_eq := Val.expandPair_loan_props hvl hvu
  have hcs_r : v_r.containsSym σ = Bool.true :=
    containsSym_of_valContainsSymWithTy (valContainsSymWithTy_of_lookup (τ := τ₀.pair τ₁) hvl (by simp [valContainsSymWithTy]))
  have hnot_fresh_σ : ¬ Ω.FreshSym σ := fun hfr => hfr (Or.inl ⟨id, v_r, hget, hcs_r⟩)
  have hρ_old : ∀ σ', ¬ Ω.FreshSym σ' → ρ'.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hnf => by
    have hne₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
    have hne₁ : σ' ≠ σ₁ := fun he => hnf (he.symm ▸ hfresh₁)
    simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne₁, hne₀]
  have hρ_id : ∀ id' v', Ω.get? id' = some v' → v'.isBot = Bool.false →
      ρ'.vars.lookup? (identKey id') = ρ.vars.lookup? (identKey id') := fun id' _ _ _ => by
    simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, identKey_ne_sym]
  have hρ_back : ∀ B ∈ Ω.abs, ρ'.getBack B.absId = ρ.getBack B.absId := fun _ _ => rfl
  have hρ'_σ : ρ'.vars.lookup? (.sym σ) = some (.pair hv₀ hv₁) := (hρ_old σ hnot_fresh_σ).trans hρ_σ
  have hρ₀ : ρ'.vars.lookup? (.sym σ₀) = some hv₀ := by
    simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne]
  have hρ₁ : ρ'.vars.lookup? (.sym σ₁) = some hv₁ := by
    simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]
  iintro Hframe
  icases OwnStateFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt,
      ⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
       %hq, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      Henv, Habs, Hpool, Hsb⟩
  ihave Hstate_ρ' : OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ' $$ [Henv Habs Hpool Hsb]
  · iapply (OwnStateWith.congr_env hρ_old hρ_id hρ_back)
    dsimp only [OwnStateWith]
    isplitl []
    · ipureintro
      exact ⟨habs_nodup, hsb_nd, hsb_dom, hproj_dom, hls_nodup, hpool_mem, hpool_res, hshr_env, hshr_abs,
        hq, hS, hval, hagree, hL_ext, hS_ext⟩
    iframe Henv Habs Hpool Hsb
  icases (OwnStateWith.focus_id_update_acc hget) $$ Hstate_ρ' with ⟨Hid, Hclose_st⟩
  icases OwnIdEntry.open_raw $$ Hid with ⟨%v_llbc, %hv_r, %loc?, ⟨%_, %_, %hρ_r, %hno_r⟩, Hpt, Hvf, Hclose_id⟩
  ihave Hvf' := (OwnValLoanFrac.expandPair_at_hole hρ'_σ hρ₀ hρ₁ hvl hvu) $$ Hvf
  ihave Hid' : OwnIdEntry γt L S S_sym ρ'.vars uMap bMap
      (fun id' => if id' == id then fracsEnv id else fracsEnv id')
      (fun id' => if id' == id then loanFracsEnv id else loanFracsEnv id') id v_r' $$ [Hclose_id Hpt Hvf']
  · iapply Hclose_id $$ %v_r' %v_llbc %hv_r %(fracsEnv id) %(loanFracsEnv id) [] Hpt Hvf'
    ipureintro
    exact ⟨fun _ => hρ_r (Val.isBot_false_of_lookup_ne_bot hvl rfl),
      fun hn => valHasNoBorrowMutAndLoans_of_update (hno_r hn) (by simp [valHasNoBorrowMutAndLoans]) hvu⟩
  have hsb_perm_id : (stateValSymBs (Ω.set id v_r')).Perm (stateValSymBs Ω) := by
    dsimp only [stateValSymBs, State.set]
    exact ((stateEnvSymBs_insert_delete.trans (by rw [valAllSymBs_expandPair hvl hvu])).trans
      (stateEnvSymBs_delete hget).symm).append_right _
  ihave Hout : (|={M}=> OwnStateWith γt M L S S_sym uMap bMap
      (fun id' => if id' == id then fracsEnv id else fracsEnv id')
      (fun id' => if id' == id then loanFracsEnv id else loanFracsEnv id')
      fracsReq fracsOut f_pool qTargets ls_pool L_ext S_ext (Ω.set id v_r') ρ') $$ [Hclose_st Hid']
  · iapply Hclose_st $$ %v_r' %(fracsEnv id) %(loanFracsEnv id) %uMap %bMap %f_pool %ls_pool [] [] Hid'
    · ipureintro
      have hfold_eq : foldEnvFrac (Ω.set id v_r').env
          (fun id' => if (id' == id) = true then fracsEnv id else fracsEnv id') =
          foldEnvFrac Ω.env fracsEnv := by
        dsimp only [State.set]
        rw [foldEnvFrac_set_of_some fracsEnv (fracsEnv id) hget, ← foldEnvFrac_delete fracsEnv hget]
      have hfold_l_eq : foldEnvFrac (Ω.set id v_r').env
          (fun id' => if (id' == id) = true then loanFracsEnv id else loanFracsEnv id') =
          foldEnvFrac Ω.env loanFracsEnv := by
        dsimp only [State.set]
        rw [foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id) hget, ← foldEnvFrac_delete loanFracsEnv hget]
      have hcls_back : ∀ ℓ, (Ω.set id v_r').containsLoanShr ℓ → Ω.containsLoanShr ℓ := by
        rintro ℓ (⟨id', u', hg', hcs⟩ | ⟨B, hB, hcs⟩)
        · by_cases hid' : id' = id
          · subst hid'; rw [State.set_self] at hg'; cases hg'; rw [hls_eq] at hcs
            exact .inl ⟨id', v_r, hget, hcs⟩
          · rw [State.set_ne _ _ hid'] at hg'; exact .inl ⟨id', u', hg', hcs⟩
        · exact .inr ⟨B, hB, hcs⟩
      have hbr_fwd : ∀ ℓ, Ω.containsBorrowShrRes ℓ → (Ω.set id v_r').containsBorrowShrRes ℓ := by
        rintro ℓ (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
        · by_cases hid' : id' = id
          · subst hid'; rw [hget] at hg; cases hg
            exact .inl ⟨id', v_r', State.set_self .., (hbr_eq ℓ).trans hc⟩
          · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid'], hc⟩
        · exact .inr ⟨B, hB, hc⟩
      have hfind_bwd : ∀ ℓ v_shr, (Ω.set id v_r').findSharedLoanVal? ℓ = some v_shr →
          ∃ w, Ω.findSharedLoanVal? ℓ = some w ∧
            (v_shr = w ∨ ∃ vh_w, w.lookup vh_w = some (.sym σ (τ₀.pair τ₁)) ∧
              w.update vh_w (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some v_shr) := by
        intro ℓ v_shr hf'
        have hc_Ω : Ω.containsLoanShr ℓ :=
          hcls_back ℓ (State.containsLoanShr_of_findSharedLoanVal?_self hwf'.uniqueLoanShr hf')
        obtain ⟨w, hfw⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hwf.uniqueLoanShr ℓ) hc_Ω
        obtain ⟨w', hfw', hrel⟩ := State.findSharedLoanVal?_expandPair hwf.wf.allUniqueAbs
          hwf.uniqueLoanShr hwf'.uniqueLoanShr hlook hupd huniq hfw
        rw [hf'] at hfw'; cases hfw'
        exact ⟨w, hfw, hrel⟩
      refine ⟨valAllSymBs_expandPair hvl hvu ▸ List.Perm.refl _, fun _ _ _ => rfl, fun _ _ _ => rfl, hls_nodup, hpool_mem,
        fun ℓ hc => hpool_res ℓ (hcls_back ℓ hc), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ℓ ⟨id', u', hg', hcs⟩; rw [hfold_eq, hfold_l_eq]
        by_cases hid' : id' = id
        · subst hid'; rw [State.set_self] at hg'; cases hg'; rw [hls_eq] at hcs; exact hshr_env ℓ ⟨id', v_r, hget, hcs⟩
        · rw [State.set_ne _ _ hid'] at hg'; exact hshr_env ℓ ⟨id', u', hg', hcs⟩
      · intro ℓ B hB hcs; rw [hfold_eq]; exact hshr_abs ℓ B hB hcs
      · intro ℓ q hqf
        obtain ⟨hbr_q, hnoc, hft⟩ := hq ℓ q hqf
        exact ⟨hbr_fwd ℓ hbr_q, fun hc' => hnoc (hcls_back ℓ hc'), by rw [hfold_eq]; exact hft⟩
      · intro ℓ hs; rw [hfold_eq] at hs; exact hS ℓ hs
      · intro ℓ v_shr hf'
        obtain ⟨w, hfw, hrel⟩ := hfind_bwd ℓ v_shr hf'
        obtain ⟨u_pl, hv_s, hSℓ, hno_ls, hvm⟩ := hval ℓ w hfw
        have hvm' : ValMatchesLLBCShr L S ρ'.vars w u_pl hv_s S_sym :=
          ValMatchesLLBCShr.congr_env (fun σ' hc => (hρ_old σ' (State.not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hfw σ' hc)).symm) hvm
        refine ⟨u_pl, hv_s, hSℓ, hno_ls, ?_⟩
        rcases hrel with rfl | ⟨vh_w, hlk, hup⟩
        · exact hvm'
        · exact ValMatchesLLBCShr.expandPair hρ'_σ hρ₀ hρ₁ hlk hup hvm'
      · exact expandPair_agree' hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf'.uniqueLoanShr hlook hfresh₀ hfresh₁ hne hupd huniq hρ_σ hagree
      · intro ℓ ℓ_pl hLe
        obtain ⟨hcl, hnls, hnlm, _⟩ := hL_ext ℓ ℓ_pl hLe
        refine ⟨?_, ?_, ?_⟩
        · rcases hcl with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
          · by_cases hid' : id' = id
            · subst hid'; rw [hget] at hg; cases hg
              exact .inl ⟨id', v_r', State.set_self .., (hln_eq ℓ).1.trans hc⟩
            · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid'], hc⟩
          · exact .inr ⟨B, hB, hc⟩
        · rw [hls_eq]; exact Bool.eq_false_iff.mpr fun hc => hnls (.inl ⟨id, v_r, hget, hc⟩)
        · rw [(hln_eq ℓ).2]; exact Bool.eq_false_iff.mpr fun hc => hnlm (.inl ⟨id, v_r, hget, hc⟩)
    · iintro Htp; imodintro; iexact Htp
  imod Hout with Hout; imodintro; isplitl []; · ipureintro; exact hwf'
  dsimp only [OwnStateFrameAt]; iexists L, S, S_sym, uMap, _, _, fracsReq, fracsOut, f_pool, ls_pool
  isplitl []
  · ipureintro
    exact ExtSymCtxPin.of_update hExt hupd
      (fun σ' ⟨B, hB, τ_b, R_b, hp⟩ _ => by
        have hcs := State.containsSym_of_projBorrows hB hp
        have hne₀ : σ₀ ≠ σ' := fun he => hfresh₀ (he ▸ hcs)
        have hne₁ : σ₁ ≠ σ' := fun he => hfresh₁ (he ▸ hcs)
        simp [Val.containsSym, hne₀.symm, hne₁.symm])
      (fun _ _ _ _ _ => rfl)
  · iexact Hout

theorem reorg_expandPair_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {m : SymMode} {Ω Ω' : State} {ρ : SemEnv Eff}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {R : Type} {Φ_panic : IProp GF} {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω) :
    ⊢ OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic (applyReorgExpandPairITree Ω h σ₀ σ₁ k ρ) Φ ={M}=∗
      ∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗ OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ := by
  have hsym_σ := hwf.symWT σ (.pair τ₀ τ₁)
    (stateContainsSymWithTy_of_lookup hlook (by simp [valContainsSymWithTy]))
  obtain ⟨hv, hρ_σ, hwt⟩ := hsym_σ
  cases hwt with
  | pair hwt₀ hwt₁ =>
    rename_i hv₀ hv₁
    have hrd : readHoleStateData? Ω ρ.vars h = some (.pair hv₀ hv₁) :=
      (readHoleStateData?_sym (τ := .pair τ₀ τ₁) (by simp [hlook, Val.stripLoans])).trans hρ_σ
    obtain ⟨f_h, hf_h⟩ := holeToITreeState_isSome_of_readHoleStateData (E := Eff) hrd
    have hfρ := holeToITreeState_eq_ret hf_h hrd
    iintro Hframe Hwp
    irevert Hwp
    dsimp only [LeanDev.ITree.Iris.wpMWith]
    rw [wpWith_applyReorgExpandPairITree _ M Φ_panic Ω h σ₀ σ₁ k ρ hf_h hfρ]
    iintro Hwp
    cases hia : h.insideAbs with
    | true =>
      ihave Hres : (⌜ReorgWF Ω' ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁)⌝ ∗
          OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁) S_sym_ext) $$ [Hframe]
      · iapply (expandPair_abs_sound hwf hm hlook hfresh₀ hfresh₁ hne hupd huniq hia hρ_σ hwt₀ hwt₁)
        iexact Hframe
      icases Hres with ⟨%hwf', Hframe'⟩; imodintro
      iexists _; isplitl []; · ipureintro; exact hwf'
      iframe Hframe' Hwp
    | false =>
      ihave Hres : (|={M}=> ⌜ReorgWF Ω' ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁)⌝ ∗
          OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ((ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁) S_sym_ext) $$ [Hframe]
      · iapply (expandPair_nonAbs_sound hwf hm hlook hfresh₀ hfresh₁ hne hupd huniq hia hρ_σ hwt₀ hwt₁)
        iexact Hframe
      imod Hres with ⟨%hwf', Hframe'⟩; imodintro
      iexists _; isplitl []; · ipureintro; exact hwf'
      iframe Hframe' Hwp

private theorem holeToITreeState_borrowMut_keep {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {Ω : State} {ρ : SemEnv Eff}
    {h : Hole} {id : Ident} {ℓ : Loan} {v : Val} {f_v fl_v : FracMap}
    {v_in_llbc : LLBC.Val} {hv_root hv_v : DataVal}
    {f_v_itree : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    (hr : h.root = .id id) (hbor : Ω.lookup h = some (.borrowMut ℓ v))
    (htr : holeToITreeState Ω h = some f_v_itree)
    (hρ : ρ.vars.lookup? (identKey id) = some hv_root)
    (hlk_hv : dataValLookup? hv_root (holeToValHole h) = some hv_v) :
    OwnValLoanFrac (GF := GF) γt L S ρ.vars f_v fl_v v v_in_llbc hv_v S_sym ⊢
      ⌜f_v_itree ρ = LeanDev.ITree.ITree.ret hv_v⌝ ∗
      OwnValLoanFrac (GF := GF) γt L S ρ.vars f_v fl_v v v_in_llbc hv_v S_sym := by
  have hprev : evalHolePrevData? ρ.vars h = some hv_v := (evalHolePrevData?_eq_dataValLookup? hr hρ).trans hlk_hv
  have hmap : (Ω.lookup h).map Val.stripLoans = some (.borrowMut ℓ v) := by simp [hbor, Val.stripLoans]
  cases v with
  | sym σ τ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%hσ, %hp, %hsz, %hf, %hfl⟩
    isplitl []
    · ipureintro
      exact holeToITreeState_eq_ret htr ((readHoleStateData?_borrowMut_sym hmap).trans hσ)
    · ipureintro; exact ⟨hσ, hp, hsz, hf, hfl⟩
  | symB σ τ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%shrOrig, %hσ, %hs, %hm, %htok, %hsz, %hf, %hfl⟩
    isplitl []
    · ipureintro
      exact holeToITreeState_eq_ret htr (by simp only [readHoleStateData?, hmap]; exact hσ)
    · iexists shrOrig; ipureintro; exact ⟨hσ, hs, hm, htok, hsz, hf, hfl⟩
  | _ =>
    iintro Hvf
    isplitl []
    · ipureintro
      exact holeToITreeState_eq_ret htr (by simp only [readHoleStateData?, hmap]; exact hprev)
    · iexact Hvf

private theorem OwnValLoanFrac.sizeof_eq_keep {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {v : Val} {f fl : FracMap} {v_llbc : LLBC.Val} {hv : DataVal},
      OwnValLoanFrac (GF := GF) γt L S ρ f fl v v_llbc hv S_sym ⊢
        ⌜v_llbc.sizeof = v.sizeof⌝ ∗ OwnValLoanFrac (GF := GF) γt L S ρ f fl v v_llbc hv S_sym := by
  intro v f fl v_llbc hv
  iintro Hvf
  icases OwnValLoanFrac.sizeof_eq $$ Hvf with %hsz
  isplitl []; · ipureintro; exact hsz
  · iexact Hvf

private theorem EvalValData.congr_findSharedLoanVal?_sym {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : DataEnv}
    (hfind : ∀ ℓ', Ω₂.findSharedLoanVal? ℓ' = Ω₁.findSharedLoanVal? ℓ')
    (hsym : ∀ σ, ρ₂.lookup? (.sym σ) = ρ₁.lookup? (.sym σ)) :
    ∀ {w : Val} {hv? : Option DataVal}, EvalValData Ω₁ ρ₁ w hv? → EvalValData Ω₂ ρ₂ w hv? := by
  intro w hv? hew
  induction hew with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => rw [← hsym σ]; exact .sym σ τ
  | symB σ τ => rw [← hsym σ]; exact .symB σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hfw _ ih => exact .borrowShr τ ((hfind _).trans hfw) ih
  | borrowRes τ hfw _ ih => exact .borrowRes τ ((hfind _).trans hfw) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem canEndMutBor_noLoanShr {v : Val} (hv : v.canEndMutBor = Bool.true) :
    valHasNoLoanShr v = Bool.true ∧ ∀ ℓ', v.containsLoanShr ℓ' = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ =>
    simp [valHasNoLoanShr, Val.containsLoanShr]
  | loanMut _ _ | loanShr _ _ | ignored _ => simp [Val.canEndMutBor] at hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.canEndMutBor, Bool.and_eq_true] at hv
    obtain ⟨h0, h0c⟩ := ih₀ hv.1; obtain ⟨h1, h1c⟩ := ih₁ hv.2
    exact ⟨by simp [valHasNoLoanShr, h0, h1], fun ℓ' => by simp [Val.containsLoanShr, h0c ℓ', h1c ℓ']⟩
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih =>
    simp only [Val.canEndMutBor] at hv
    obtain ⟨h0, h0c⟩ := ih hv
    exact ⟨by simpa [valHasNoLoanShr] using h0, fun ℓ' => by simpa [Val.containsLoanShr] using h0c ℓ'⟩

private theorem hasPlainTy_props {v : Val} {τ : Ty} (hp : v.hasPlainTy τ = Bool.true) :
    v.ty = τ ∧ activeLoanMutTys v = [] ∧ activeBorrowMutTys v = [] ∧
    v.activeBorrowsMut = [] ∧
    (∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.false) ∧
    (∀ ℓ', v.containsLoanShr ℓ' = Bool.false) := by
  induction v generalizing τ with
  | lit l =>
    cases l <;> cases τ <;> simp_all [Val.hasPlainTy, Val.ty, activeLoanMutTys, activeBorrowMutTys,
      Val.activeBorrowsMutI, Val.containsBorrowShrRes, Val.containsLoanShr]
  | rawPtr bi off τ' =>
    cases τ <;> simp_all [Val.hasPlainTy, Val.ty, activeLoanMutTys, activeBorrowMutTys,
      Val.activeBorrowsMutI, Val.containsBorrowShrRes, Val.containsLoanShr]
  | sym σ τ' =>
    simp only [Val.hasPlainTy, beq_iff_eq] at hp; subst hp
    simp [Val.ty, activeLoanMutTys, activeBorrowMutTys,
      Val.activeBorrowsMutI, Val.containsBorrowShrRes, Val.containsLoanShr]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true] at hp <;> try contradiction
    obtain ⟨t0, a1, a2, a4, a5, a6⟩ := ih₀ hp.1; obtain ⟨t1, b1, b2, b4, b5, b6⟩ := ih₁ hp.2
    refine ⟨by simp [Val.ty, t0, t1], by simp [activeLoanMutTys, a1, b1], by simp [activeBorrowMutTys, a2, b2],
      by simp [Val.activeBorrowsMutI, a4, b4],
      fun ℓ' => by simp [Val.containsBorrowShrRes, a5 ℓ', b5 ℓ'], fun ℓ' => by simp [Val.containsLoanShr, a6 ℓ', b6 ℓ']⟩
  | left v₀ τ₁' ih =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp <;> try contradiction
    obtain ⟨t0, a1, a2, a4, a5, a6⟩ := ih hp.2
    exact ⟨by simp [Val.ty, t0, hp.1], by simpa [activeLoanMutTys] using a1, by simpa [activeBorrowMutTys] using a2,
      by simpa [Val.activeBorrowsMutI] using a4, a5, a6⟩
  | right v₀ τ₀' ih =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp <;> try contradiction
    obtain ⟨t0, a1, a2, a4, a5, a6⟩ := ih hp.2
    exact ⟨by simp [Val.ty, t0, hp.1], by simpa [activeLoanMutTys] using a1, by simpa [activeBorrowMutTys] using a2,
      by simpa [Val.activeBorrowsMutI] using a4, a5, a6⟩
  | _ => simp [Val.hasPlainTy] at hp

private theorem Val.endMutBorrow_abs_split {v_rl v v_rl' : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hlook : v_rl.lookup vh = some (.loanMut ℓ τ)) (hupd : v_rl.update vh v = some v_rl')
    (hp : v.hasPlainTy τ = Bool.true) :
    v_rl'.ty = v_rl.ty ∧
    activeBorrowMutTys v_rl' = activeBorrowMutTys v_rl ∧
    v_rl'.activeBorrowsMut.length = v_rl.activeBorrowsMut.length ∧
    (∀ ℓ', v_rl'.containsBorrowShrRes ℓ' = v_rl.containsBorrowShrRes ℓ') ∧
    (∀ ℓ', v_rl'.containsLoanShr ℓ' = v_rl.containsLoanShr ℓ') ∧
    ∃ l₁ l₂, activeLoanMutTys v_rl = l₁ ++ [(ℓ, τ)] ++ l₂ ∧ activeLoanMutTys v_rl' = l₁ ++ l₂ := by
  obtain ⟨hty, hp1, hp2, hp4, hp5, hp6⟩ := hasPlainTy_props hp
  induction v_rl generalizing vh v_rl' with
  | loanMut ℓ' τ' =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; cases hlook; subst hupd
      exact ⟨by simp [Val.ty, hty], by simp [activeBorrowMutTys, hp2],
        by simp [Val.activeBorrowsMutI, hp4],
        fun ℓ' => by simp [Val.containsBorrowShrRes, hp5 ℓ'],
        fun ℓ' => by simp [Val.containsLoanShr, hp6 ℓ'], [], [], by simp [activeLoanMutTys], by simp [hp1]⟩
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      · obtain ⟨v₀', h0, rfl⟩ := hupd; obtain ⟨qt, q1, q2, q3, q4, l₁, l₂, hl1, hl2⟩ := ih₀ hlook h0
        exact ⟨by simp [Val.ty, qt], by simp [activeBorrowMutTys, q1],
          by simp [Val.activeBorrowsMutI, q2],
          fun ℓ' => by simp [Val.containsBorrowShrRes, q3 ℓ'],
          fun ℓ' => by simp [Val.containsLoanShr, q4 ℓ'],
          l₁, l₂ ++ activeLoanMutTys v₁, by simp [activeLoanMutTys, hl1, List.append_assoc],
          by simp [activeLoanMutTys, hl2, List.append_assoc]⟩
      · obtain ⟨v₁', h1, rfl⟩ := hupd; obtain ⟨qt, q1, q2, q3, q4, l₁, l₂, hl1, hl2⟩ := ih₁ hlook h1
        exact ⟨by simp [Val.ty, qt], by simp [activeBorrowMutTys, q1],
          by simp [Val.activeBorrowsMutI, q2],
          fun ℓ' => by simp [Val.containsBorrowShrRes, q3 ℓ'],
          fun ℓ' => by simp [Val.containsLoanShr, q4 ℓ'],
          activeLoanMutTys v₀ ++ l₁, l₂, by simp [activeLoanMutTys, hl1, List.append_assoc],
          by simp [activeLoanMutTys, hl2, List.append_assoc]⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      obtain ⟨v₀', h0, rfl⟩ := hupd; obtain ⟨qt, q1, q2, q3, q4, l₁, l₂, hl1, hl2⟩ := ih hlook h0
      refine ⟨?_, ?_, ?_,
        fun ℓ' => by simp [Val.containsBorrowShrRes, q3 ℓ'],
        fun ℓ' => by simp [Val.containsLoanShr, q4 ℓ'], l₁, l₂,
        by simpa [activeLoanMutTys] using hl1, by simpa [activeLoanMutTys] using hl2⟩
      · first | exact qt | simp [Val.ty, qt]
      · first | exact q1 | simp [activeBorrowMutTys, qt]
      · first | exact q2 | simp [Val.activeBorrowsMutI]
  | _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

private theorem OwnIdEntry.mk_some_loc {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {id : Ident} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal} {loc : LLBC.Iris.RtLoc}
    (hloc : some loc = idRtLoc? uMap bMap id)
    (hρ : v.isBot = Bool.false → ρ.lookup? (identKey id) = some hv) :
    (loc ↦llbc[γt] v_llbc) -∗ OwnValLoanFrac γt L S ρ (fracs id) (loanFracs id) v v_llbc hv S_sym -∗
      OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v := by
  cases id with
  | var x =>
    dsimp only [idRtLoc?] at hloc
    cases hb : bMap x with
    | none => simp [hb] at hloc
    | some bi =>
      simp [hb] at hloc; subst hloc
      dsimp only [OwnIdEntry, OwnVarEntry, LLBC.Iris.pointsToVar]
      iintro Hpt Hvf; iexists bi, v_llbc, hv
      isplitl []; · ipureintro; exact ⟨hb, hρ⟩
      iframe Hpt Hvf
  | unnamed u =>
    dsimp only [idRtLoc?] at hloc
    cases hu : uMap u with
    | none => simp [hu] at hloc
    | some u_pl =>
      simp [hu] at hloc; subst hloc
      dsimp only [OwnIdEntry, OwnAnonEntry, LLBC.Iris.pointsToAnon]
      rw [hu]; iintro Hpt Hvf; iexists v_llbc, hv
      isplitl []; · ipureintro; exact hρ
      iframe Hpt Hvf

private theorem Val.containsLoanShr_update_self_eq {u u₀ w u' : Val} {vh : ValHole}
    (hlook : u.lookup vh = some u₀) (hupd : u.update vh w = some u')
    (hu₀ : ∀ ℓ', u₀.containsLoanShr ℓ' = Bool.false)
    (hw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ ℓ', u'.containsLoanShr ℓ' = u.containsLoanShr ℓ' := by
  induction u generalizing vh u' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; cases hlook; subst hupd
      intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      · obtain ⟨v₀', h0, rfl⟩ := hupd; intro ℓ'; simp [Val.containsLoanShr, ih₀ hlook h0 ℓ']
      · obtain ⟨v₁', h1, rfl⟩ := hupd; intro ℓ'; simp [Val.containsLoanShr, ih₁ hlook h1 ℓ']
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; cases hlook; subst hupd
      intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      obtain ⟨v₀', h0, rfl⟩ := hupd; intro ℓ'; simpa [Val.containsLoanShr] using ih hlook h0 ℓ'
  | loanShr ℓ_s v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; cases hlook; subst hupd
      intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      obtain ⟨v₀', h0, rfl⟩ := hupd; intro ℓ'; simp [Val.containsLoanShr, ih hlook h0 ℓ']
  | _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; cases hlook; subst hupd
      intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

private theorem endMutBorrow_containsBorrowShrRes_fwd {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole}
    {ℓ ℓ' : Loan} {τ : Ty} {v : Val} (hall : Ω.AllUniqueAbs)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v)) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ))
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hbr : Ω.containsBorrowShrRes ℓ') : Ω'.containsBorrowShrRes ℓ' := by
  by_cases hv_br : v.containsBorrowShrRes ℓ' = Bool.true
  · obtain ⟨_, hlook'_l⟩ := State.update_lookup_self hlook₁ v
    rw [hupd₂] at hlook'_l
    rw [State.containsBorrowShrRes_iff_anyValTree]
    exact State.AnyValTree.of_lookup (Option.some.inj hlook'_l.1 ▸ hlook'_l.2) (by
      exact Nat.pos_of_ne_zero fun hz => by
        rw [← valContainsBorrowShrRes_eq, (Val.treeSum_fBorShrRes_zero_iff ℓ' v).mp hz] at hv_br
        cases hv_br)
  · have hv_br_f : v.containsBorrowShrRes ℓ' = Bool.false := Bool.eq_false_iff.mpr hv_br
    obtain ⟨id_b, v_rb, v_rb₁, _, hget_b, hvl_b, hvu_b, rfl⟩ :=
      id_lookup_update_of_insideAbs_false hnotInAbs hbor hupd₁
    have hstep₁ : Ω.containsBorrowShrRes ℓ' → (Ω.set id_b v_rb₁).containsBorrowShrRes ℓ' := by
      rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases hid : id' = id_b
        · subst hid; rw [hget_b] at hg; cases hg
          exact .inl ⟨id', v_rb₁, State.set_self ..,
            containsBorrowShrRes_of_val_lookup_update_false hvl_b hvu_b
              (by simpa [Val.containsBorrowShrRes] using hv_br_f) hc⟩
        · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
    cases hia : h_loan.insideAbs with
    | false =>
      obtain ⟨id_l, v_rl, v_rl', _, hget_l, hvl_l, hvu_l, rfl⟩ :=
        id_lookup_update_of_insideAbs_false hia hlook₁ hupd₂
      rcases hstep₁ hbr with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
      · by_cases hid : id' = id_l
        · subst hid; rw [hget_l] at hg; cases hg
          exact .inl ⟨id', v_rl', State.set_self ..,
            containsBorrowShrRes_of_val_lookup_update_false hvl_l hvu_l rfl hc⟩
        · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
    | true =>
      obtain ⟨absId, idx, A, v_rl, v_rl', _, hfind_A₁, hidx, _, hvl_l, hvu_l, rfl⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook₁ hupd₂
      have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some (by simpa [State.set, State.findAbs?] using hfind_A₁)
      have hAid : A.absId = absId := by simpa [State.set, State.findAbs?] using List.find?_some hfind_A₁
      rcases hstep₁ hbr with ⟨id', u', hg, hc⟩ | ⟨B₀, hB₀, hc⟩
      · exact .inl ⟨id', u', hg, hc⟩
      · refine .inr ⟨if B₀.absId == absId then { B₀ with vals := A.vals.set idx v_rl' } else B₀,
          List.mem_map_of_mem hB₀, ?_⟩
        by_cases hBid : B₀.absId = absId
        · have hBA : B₀ = A := abs_eq_of_nodup_absId hall hB₀ hA (hBid.trans hAid.symm)
          subst B₀; simp only [beq_self_eq_true, ↓reduceIte, hBid]
          simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc ⊢
          obtain ⟨z, hz, hcz⟩ := hc
          obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
          by_cases hj : j = idx
          · subst hj
            have hzr : z = v_rl := by
              have h₁ : A.vals[j]? = some z := by rw [← hj_eq]; exact getElem?_pos A.vals j hj_lt
              rw [hidx] at h₁; exact Option.some.inj h₁.symm
            subst hzr
            exact ⟨v_rl', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp⟩,
              containsBorrowShrRes_of_val_lookup_update_false hvl_l hvu_l rfl hcz⟩
          · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp [List.getElem_set_ne (Ne.symm hj), hj_eq]⟩, hcz⟩
        · simp [beq_false_of_ne hBid, hc]

private theorem endMutBorrow_hasLoanMut {Ω : State} {h_loan : Hole} {ℓ : Loan} {τ : Ty}
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ)) : Ω.containsLoanMut ℓ := by
  have hvl : ∀ {v : Val} {vh : ValHole}, v.lookup vh = some (.loanMut ℓ τ) → v.containsLoanMut ℓ = Bool.true := by
    intro v; induction v with
    | loanMut ℓ' _ =>
      intro vh hlk; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
      · simp only [Val.lookup, Option.some.injEq, Val.loanMut.injEq] at hlk
        simp [Val.containsLoanMut, hlk.1]
      · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
    | pair _ _ ih₀ ih₁ =>
      intro vh hlk; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hlk
      · rw [Val.lookup_prepend] at hlk
        cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlk <;> try contradiction
        · simp [Val.containsLoanMut, ih₀ hlk]
        · simp [Val.containsLoanMut, ih₁ hlk]
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      intro vh hlk; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hlk
      · rw [Val.lookup_prepend] at hlk
        cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlk <;> try contradiction
        exact ih hlk
    | _ =>
      intro vh hlk; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
      · simp [Val.lookup] at hlk
      · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  rw [State.lookup_eq_root_valLookup] at hloan
  cases hr : h_loan.root with
  | id id₀ =>
    rw [hr] at hloan; dsimp only [Hole.ofRoot, State.lookup] at hloan
    cases hg : Ω.get? id₀ with
    | none => simp [hg] at hloan
    | some v_r => simp only [hg, Option.bind_some] at hloan; exact .inl ⟨id₀, v_r, hg, hvl hloan⟩
  | abs absId idx =>
    rw [hr] at hloan; dsimp only [Hole.ofRoot, State.lookup] at hloan
    cases hf : Ω.findAbs? absId with
    | none => simp [hf] at hloan
    | some A =>
      simp only [hf] at hloan
      cases hi : A.vals[idx]? with
      | none => simp [hi] at hloan
      | some v_r =>
        simp only [hi, Option.bind_some] at hloan
        exact .inr ⟨A, List.mem_of_find?_eq_some hf, List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hi, hvl hloan⟩⟩

private theorem endMutBorrow_containsLoan_fwd {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole}
    {ℓ ℓ' : Loan} {τ : Ty} {v : Val} (hall : Ω.AllUniqueAbs)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v)) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ))
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hne : ℓ' ≠ ℓ) (hcl : Ω.containsLoan ℓ') : Ω'.containsLoan ℓ' := by
  by_cases hv_cl : v.containsLoan ℓ' = Bool.true
  · obtain ⟨_, hlook'_l⟩ := State.update_lookup_self hlook₁ v
    rw [hupd₂] at hlook'_l
    exact State.containsLoan_of_lookup (Option.some.inj hlook'_l.1 ▸ hlook'_l.2) hv_cl
  · have hv_cl_f : v.containsLoan ℓ' = Bool.false := Bool.eq_false_iff.mpr hv_cl
    obtain ⟨id_b, v_rb, v_rb₁, _, hget_b, hvl_b, hvu_b, rfl⟩ :=
      id_lookup_update_of_insideAbs_false hnotInAbs hbor hupd₁
    have hstep₁ : Ω.containsLoan ℓ' → (Ω.set id_b v_rb₁).containsLoan ℓ' := by
      rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases hid : id' = id_b
        · subst hid; rw [hget_b] at hg; cases hg
          exact .inl ⟨id', v_rb₁, State.set_self ..,
            containsLoan_of_val_lookup_update_false hvl_b hvu_b (by simp [Val.containsLoan, hne, hv_cl_f]) hc⟩
        · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
    cases hia : h_loan.insideAbs with
    | false =>
      obtain ⟨id_l, v_rl, v_rl', _, hget_l, hvl_l, hvu_l, rfl⟩ :=
        id_lookup_update_of_insideAbs_false hia hlook₁ hupd₂
      rcases hstep₁ hcl with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
      · by_cases hid : id' = id_l
        · subst hid; rw [hget_l] at hg; cases hg
          exact .inl ⟨id', v_rl', State.set_self ..,
            containsLoan_of_val_lookup_update_false hvl_l hvu_l (by simp [Val.containsLoan, hne]) hc⟩
        · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
    | true =>
      obtain ⟨absId, idx, A, v_rl, v_rl', _, hfind_A₁, hidx, _, hvl_l, hvu_l, rfl⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook₁ hupd₂
      have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some (by simpa [State.set, State.findAbs?] using hfind_A₁)
      have hAid : A.absId = absId := by simpa [State.set, State.findAbs?] using List.find?_some hfind_A₁
      rcases hstep₁ hcl with ⟨id', u', hg, hc⟩ | ⟨B₀, hB₀, hc⟩
      · exact .inl ⟨id', u', hg, hc⟩
      · refine .inr ⟨if B₀.absId == absId then { B₀ with vals := A.vals.set idx v_rl' } else B₀,
          List.mem_map_of_mem hB₀, ?_⟩
        by_cases hBid : B₀.absId = absId
        · have hBA : B₀ = A := abs_eq_of_nodup_absId hall hB₀ hA (hBid.trans hAid.symm)
          subst B₀; simp only [beq_self_eq_true, ↓reduceIte, hBid]
          simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan,
            Bool.or_eq_true, List.any_eq_true] at hc ⊢
          rcases hc with ⟨z, hz, hcz⟩ | hkp
          · refine Or.inl ?_
            obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
            by_cases hj : j = idx
            · subst hj
              have hzr : z = v_rl := by
                have h₁ : A.vals[j]? = some z := by rw [← hj_eq]; exact getElem?_pos A.vals j hj_lt
                rw [hidx] at h₁; exact Option.some.inj h₁.symm
              subst hzr
              exact ⟨v_rl', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp⟩,
                containsLoan_of_val_lookup_update_false hvl_l hvu_l (by simp [Val.containsLoan, hne]) hcz⟩
            · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp [List.getElem_set_ne (Ne.symm hj), hj_eq]⟩, hcz⟩
          · exact Or.inr hkp
        · simp [beq_false_of_ne hBid, hc]

private theorem endMutBorrow_containsLoanMut_back {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole}
    {ℓ ℓ' : Loan} {τ : Ty} {v : Val} (hall : Ω.AllUniqueAbs)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v)) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ))
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hcm : Ω'.containsLoanMut ℓ') : Ω.containsLoanMut ℓ' := by
  have hv_nm := (canEndMutBor_noLoan hvalid).2.2 ℓ'
  obtain ⟨id_b, v_rb, v_rb₁, _, hget_b, _, hvu_b, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hnotInAbs hbor hupd₁
  have hstep₂ : Ω'.containsLoanMut ℓ' → (Ω.set id_b v_rb₁).containsLoanMut ℓ' := by
    cases hia : h_loan.insideAbs with
    | false =>
      obtain ⟨id_l, v_rl, v_rl', _, hget_l, _, hvu_l, rfl⟩ :=
        id_lookup_update_of_insideAbs_false hia hlook₁ hupd₂
      rintro (⟨id', w', hg', hc⟩ | ⟨B, hB, hc⟩)
      · by_cases hid : id' = id_l
        · subst hid; rw [State.set_self] at hg'; cases hg'
          rcases containsLoanMut_of_val_update hvu_l hc with h0 | hv'
          · exact .inl ⟨id', v_rl, hget_l, h0⟩
          · rw [hv_nm] at hv'; cases hv'
        · rw [State.set_ne _ _ hid] at hg'; exact .inl ⟨id', w', hg', hc⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
    | true =>
      obtain ⟨absId, idx, A, v_rl, v_rl', _, hfind_A₁, hidx, _, _, hvu_l, rfl⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook₁ hupd₂
      have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some (by simpa [State.set, State.findAbs?] using hfind_A₁)
      have hAid : A.absId = absId := by simpa [State.set, State.findAbs?] using List.find?_some hfind_A₁
      rintro (⟨id', w', hg', hc⟩ | ⟨B, hB, hc⟩)
      · exact .inl ⟨id', w', hg', hc⟩
      · dsimp only [State.updateAbsVals, State.set] at hB
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases hBid : B₀.absId = absId
        · have hBA : B₀ = A := abs_eq_of_nodup_absId hall hB₀ hA (hBid.trans hAid.symm)
          subst B₀; simp only [beq_self_eq_true, ↓reduceIte, hBid] at hc
          simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc
          obtain ⟨z, hz, hcz⟩ := hc
          obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
          simp only [List.length_set] at hj_lt
          by_cases hj : j = idx
          · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
            rcases containsLoanMut_of_val_update hvu_l hcz with h0 | hv'
            · exact .inr ⟨A, hB₀, List.any_eq_true.mpr ⟨v_rl, List.mem_of_getElem? hidx, h0⟩⟩
            · rw [hv_nm] at hv'; cases hv'
          · simp only [List.getElem_set_ne (Ne.symm hj)] at hj_eq; subst hj_eq
            exact .inr ⟨A, hB₀, List.any_eq_true.mpr ⟨_, List.getElem_mem hj_lt, hcz⟩⟩
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc
          exact .inr ⟨B₀, hB₀, hc⟩
  rcases hstep₂ hcm with ⟨id', w', hg', hc⟩ | ⟨B, hB, hc⟩
  · by_cases hid : id' = id_b
    · subst hid; rw [State.set_self] at hg'; cases hg'
      rcases containsLoanMut_of_val_update hvu_b hc with h0 | hbot
      · exact .inl ⟨id', v_rb, hget_b, h0⟩
      · cases hbot
    · rw [State.set_ne _ _ hid] at hg'; exact .inl ⟨id', w', hg', hc⟩
  · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩

private theorem endMutBorrow_nonAbs_same_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω Ω₁ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    {R : Type} {Φ_panic : IProp GF} {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : ReorgWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hna_loan : h_loan.insideAbs = Bool.false) (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁) (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof) (huniq : h_loan.UniqueAbsIn Ω) (hty : EqUpToRegions (stateValTy Ω v) τ)
    (hr_eq : h_loan.root = h_borrow.root) :
    ⊢ OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗
        OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ) := by
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
      · rw [State.lookup_append hbor, Val.lookup_prepend] at hloan
        cases δ <;> try (simp [Val.lookup] at hloan)
        have hc := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hloan)
        simp [Val.canEndMutBor] at hc
    · exact hd
  obtain ⟨hlook₁, _, _, hu', hz', hfind₁, hfind₂⟩ := reorg_endMutBorrow_loanShr hwf.wf.allUniqueAbs
    hwf.uniqueLoanShr hwf.loanShrClean hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ huniq
  have hns_bor : h_borrow.insideSharedValue = Bool.false := insideSharedValue_of_insideBorrowedValue_false hnotInBor
  have hns_loan : h_loan.insideSharedValue = Bool.false :=
    insideSharedValue_false_of_lookup_badInShared_pos hwf.loanShrClean hloan huniq (by simp [Val.badInShared])
  have hns_vb : (holeToValHole h_borrow).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hns_bor
  have hns_vl : (holeToValHole h_loan).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hns_loan
  obtain ⟨id₀, v_rb, v_rb₁, hr_b, hget, hvl_b, hvu_b, rfl⟩ := id_lookup_update_of_insideAbs_false hnotInAbs hbor hupd₁
  have hr_l : h_loan.root = HoleRoot.id id₀ := hr_eq.trans hr_b
  obtain ⟨id₁, v_r₁, v_r', hr_l₁, hget₁, hvl_l₁, hvu_l, rfl⟩ := id_lookup_update_of_insideAbs_false hna_loan hlook₁ hupd₂
  have hid_eq : id₁ = id₀ := by rw [hr_l] at hr_l₁; cases hr_l₁; rfl
  subst id₁
  have hv₁_eq : v_r₁ = v_rb₁ := by rw [State.set_self] at hget₁; cases hget₁; rfl
  subst v_r₁
  obtain ⟨f_v, hf_v⟩ := holeToITreeState_ne_none_borrowMut (E := Eff) hnotInAbs hbor
  have ⟨hv_no_shr, hv_no_cs⟩ := canEndMutBor_noLoanShr hvalid
  have hdisj_llbc := toLLBCValHole_disjoint_of_same_root hr_eq hdisj
  have hcs_r_eq : ∀ ℓ', v_r'.containsLoanShr ℓ' = v_rb.containsLoanShr ℓ' := fun ℓ' =>
    (Val.containsLoanShr_update_self_eq hvl_l₁ hvu_l (fun _ => by simp [Val.containsLoanShr]) hv_no_cs ℓ').trans
      (Val.containsLoanShr_update_self_eq hvl_b hvu_b (fun ℓ'' => by simp [Val.containsLoanShr, hv_no_cs ℓ''])
        (fun _ => by simp [Val.containsLoanShr]) ℓ')
  iintro Hframe Hwp
  icases OwnStateFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt,
      ⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
       %hq, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      Henv, Habs, Hpool, Hsb⟩
  have hsb_perm : (stateValSymBs ((Ω.set id₀ v_rb₁).set id₀ v_r')).Perm (stateValSymBs Ω) := by
    have h1 : (stateValSymBs (Ω.set id₀ v_rb₁) ++ valAllSymBs (.borrowMut ℓ v)).Perm
        (stateValSymBs Ω ++ valAllSymBs (.bot (.refMut 0 v.ty))) :=
      stateValSymBs_update_env_diff hnotInAbs hbor hupd₁
    have h2 : (stateValSymBs ((Ω.set id₀ v_rb₁).set id₀ v_r') ++ valAllSymBs (.loanMut ℓ τ)).Perm
        (stateValSymBs (Ω.set id₀ v_rb₁) ++ valAllSymBs v) :=
      stateValSymBs_update_env_diff hna_loan hlook₁ hupd₂
    simp only [valAllSymBs, List.append_nil] at h1 h2
    exact h2.trans h1
  have hsb_nd' : (stateValSymBs ((Ω.set id₀ v_rb₁).set id₀ v_r')).Nodup := hsb_perm.nodup_iff.mpr hsb_nd
  have hsb_dom' : ∀ σ ∈ stateValSymBs ((Ω.set id₀ v_rb₁).set id₀ v_r'), (S_sym σ).isSome = Bool.true :=
    fun σ hm => hsb_dom σ (hsb_perm.subset hm)
  ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs ((Ω.set id₀ v_rb₁).set id₀ v_r')) $$ [Hsb]
  · iapply (symRawShrBagOf_perm hsb_perm.symm) $$ Hsb
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases OwnIdEntry.open_raw $$ Hid with ⟨%v_llbc, %hv_r, %loc?, ⟨%hloc, %hid_ok, %hρ_r, %hno_r⟩, Hpt, Hvf, _⟩
  cases loc? with
  | none => exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_r rfl) hvl_b; simp [valHasNoBorrowMutAndLoans] at this
  | some loc =>
    ihave Hpt₀ : (loc ↦llbc[γt] v_llbc) $$ [Hpt]
    · dsimp only [optPointsToLoc]; iexact Hpt
    have hρ_rb : ρ.vars.lookup? (identKey id₀) = some hv_r := hρ_r (Val.isBot_false_of_lookup_ne_bot hvl_b rfl)
    icases (OwnValLoanFrac.lookup_update_acc_same hvl_b hns_vb) $$ Hvf with
      ⟨%u_b_llbc, %hv_v, %f_bor, %f_ctx₁, %fl_bor, %fl_ctx₁, ⟨%hll_b, %hhv_b, %hf₁, %hfl₁⟩, Hvf_bor, Hclose_vf₁⟩
    ihave Hvf_bor_u : (∃ v_in_llbc, ⌜u_b_llbc = .borrowMut (L ℓ) v_in_llbc⌝ ∗ OwnValLoanFrac γt L S ρ.vars f_bor fl_bor v v_in_llbc hv_v S_sym) $$ [Hvf_bor]
    · dsimp only [OwnValLoanFrac]; iexact Hvf_bor
    icases Hvf_bor_u with ⟨%v_in_llbc, %hu_b_eq, Hvf_v⟩; subst hu_b_eq
    icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hv_no_shr) $$ Hvf_v with %hfl_bor_emp
    subst hfl_bor_emp
    icases holeToITreeState_borrowMut_keep hr_b hbor hf_v hρ_rb hhv_b $$ Hvf_v with
      ⟨%hfv_ret, Hvf_v⟩
    icases OwnValLoanFrac.sizeof_eq_keep $$ Hvf_v with ⟨%hsz_v, Hvf_v⟩
    ihave Hbot := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym) (ρ := ρ.vars) (.refMut 0 v.ty) hv_v
    icases Hclose_vf₁ $$ %(.bot (.refMut 0 v.ty)) %(.bot (toLLBCTy (.refMut 0 v.ty))) %hv_v %FracMap.empty %FracMap.empty %v_rb₁ %hvu_b Hbot with
      ⟨%v_llbc₁, %hv_r₁, ⟨%hvu_b_llbc, %hvu_b_hv⟩, Hvf₁⟩
    have hhv_r₁_eq : hv_r₁ = hv_r := by rw [dataValUpdate?_self hv_r (holeToValHole h_borrow) hhv_b] at hvu_b_hv; cases hvu_b_hv; rfl
    subst hv_r₁
    icases (OwnValLoanFrac.lookup_update_acc_same hvl_l₁ hns_vl) $$ Hvf₁ with
      ⟨%u_l_llbc, %hv_l_old, %f_l, %f_ctx₂, %fl_l, %fl_ctx₂, ⟨%hll_l₁, %hhv_l, %hf₂, %hfl₂⟩, Hvf_l, Hclose_vf₂⟩
    ihave Hvf_l_u : (∃ τ_l : LLBC.Ty, ⌜u_l_llbc = .loanMut (L ℓ) τ_l ∧ τ_l.sizeof = τ.sizeof ∧ f_l = FracMap.empty ∧ fl_l = FracMap.empty⌝) $$ [Hvf_l]
    · dsimp only [OwnValLoanFrac]; iexact Hvf_l
    icases Hvf_l_u with ⟨%τ_l, %hu_l_eq, %hτ_l, %hf_l, %hfl_l⟩; subst hu_l_eq
    icases Hclose_vf₂ $$ %v %v_in_llbc %hv_v %f_bor %FracMap.empty %v_r' %hvu_l Hvf_v with
      ⟨%v_llbc', %hv_upd, ⟨%hvu_l_llbc, %hvu_l_hv⟩, Hvf_out⟩
    have hfrac_id : f_bor.add f_ctx₂ = fracsEnv id₀ := by
      rw [← FracMap.add_empty_left f_ctx₂, ← hf_l, ← hf₂, FracMap.add_empty_left, ← hf₁]
    have hlfrac_id : FracMap.empty.add fl_ctx₂ = loanFracsEnv id₀ := by
      rw [← hfl_l, ← hfl₂, ← hfl₁]
    have hll_l : v_llbc.lookup (toLLBCValHole (holeToValHole h_loan)) = some (.loanMut (L ℓ) τ_l) := by
      rw [← LLBC.Val.lookup_of_update_disjoint hdisj_llbc.symm hvu_b_llbc]; exact hll_l₁
    have hns_l : (toLLBCValHole (holeToValHole h_loan)).insideSharedValue = Bool.false := by
      rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hns_loan
    have hns_b : (toLLBCValHole (holeToValHole h_borrow)).insideSharedValue = Bool.false := by
      rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hns_bor
    have hsz_bot : (toLLBCTy (.refMut 0 v.ty)).sizeof = 1 := by rw [sizeof_toLLBCTy]; rfl
    have hsz_llbc : v_in_llbc.sizeof = τ_l.sizeof := hsz_v.trans (hsize.trans hτ_l.symm)
    ihave Hpt' : LLBC.Iris.LUpd γt M (loc ↦llbc[γt] v_llbc') $$ [Hpt₀]
    · iapply (LLBC.Iris.reorg_endMutBorrow_same hdisj_llbc hll_l hll_b hvu_b_llbc hvu_l_llbc
        hsz_llbc hsz_bot hns_l hns_b) $$ Hpt₀
    let ρ' := ρ.setVar (identKey id₀) hv_upd
    have hupd_val : holeUpdateData? ρ.vars h_loan hv_v = some (id₀, hv_upd) := holeUpdateData?_eq_dataValUpdate? hr_l hρ_rb hhv_l hvu_l_hv
    have hwp_eq : LeanDev.ITree.Iris.wpMWith M Φ_panic (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ =
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ := by
      dsimp only [LeanDev.ITree.Iris.wpMWith]
      exact wpWith_applyReorgEndMutITree_env _ M Φ_panic Ω h_loan h_borrow k ρ hna_loan hf_v hfv_ret hupd_val Φ
    have hsym_ρ : ∀ σ, ρ.vars.lookup? (.sym σ) = ρ'.vars.lookup? (.sym σ) := fun σ => by
      simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, (identKey_ne_sym id₀ σ).symm]
    have hwf' := hwf.preserves_endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize
      (fun h => by rw [hna_loan] at h; cases h) huniq hty (fun h => by rw [hna_loan] at h; cases h) (fun σ => (hsym_ρ σ).symm)
    have hid_ρ : ∀ (id' : Ident), id' ≠ id₀ → ρ'.vars.lookup? (identKey id') = ρ.vars.lookup? (identKey id') :=
      fun id' hne => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, identKey_inj, hne]
    have hback_ρ : ∀ B ∈ Ω.abs, ρ'.getBack B.absId = ρ.getBack B.absId := fun _ _ => rfl
    ihave Hvf' : OwnValLoanFrac γt L S ρ'.vars (fracsEnv id₀) (loanFracsEnv id₀) v_r' v_llbc' hv_upd S_sym $$ [Hvf_out]
    · rw [← hfrac_id, ← hlfrac_id]; iapply (OwnValLoanFrac.congr_env (fun σ _ => hsym_ρ σ)); iexact Hvf_out
    ihave Hrest' : ([∗map] k ↦ w ∈ delete Ω.env id₀, OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv k w) $$ [Hrest]
    · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hdel =>
        OwnIdEntry.congr_env (fun _ => hid_ρ id' (fun h => by subst h; simp [Iris.Std.get?, Iris.Std.delete] at hdel))
          (fun σ _ => hsym_ρ σ)) $$ Hrest
    ihave Habs' : OwnAbsList γt M L S S_sym ρ' fracsReq fracsOut Ω.abs $$ [Habs]
    · iapply (OwnAbsList.congr_env hback_ρ) $$ Habs
    rw [hwp_eq]
    imod Hpt' with Hpt'
    ihave Hid' : OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hpt' Hvf']
    · iapply (OwnIdEntry.mk_some_loc hloc (fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set])) $$ Hpt' Hvf'
    ihave Henv' : ([∗map] k ↦ w ∈ ((Ω.set id₀ v_rb₁).set id₀ v_r').env,
        OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv k w) $$ [Hid' Hrest']
    · dsimp only [State.set]
      iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2
      rw [env_delete_insert_self]; iframe Hid' Hrest'
    iapply LLBC.Iris.LUpd_intro; iexists ρ'; isplitl []; · ipureintro; exact hwf'
    isplitr [Hwp]
    · unfold OwnStateFrameAt OwnStateWith
      iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
      have hExt' : ExtSymCtxPin S_sym_ext S_sym ((Ω.set id₀ v_rb₁).set id₀ v_r') :=
        ExtSymCtxPin.of_update₂ hExt hupd₁ hupd₂ (fun _ _ _ => rfl)
          (fun σ _ hnv => Bool.eq_false_iff.mpr fun hvc =>
            hnv (EnvStateITree.containsValsSym_of_lookup hbor (by simp [Val.containsSym, hvc])))
          (fun _ _ _ _ _ => rfl)
      have hfold_eq : foldEnvFrac ((Ω.set id₀ v_rb₁).set id₀ v_r').env fracsEnv = foldEnvFrac Ω.env fracsEnv := by
        have hget_fin : Iris.Std.get? (Iris.Std.insert (Iris.Std.insert Ω.env id₀ v_rb₁) id₀ v_r') id₀ = some v_r' :=
          State.set_self (Ω.set id₀ v_rb₁) id₀ v_r'
        dsimp only [State.set]
        rw [foldEnvFrac_delete fracsEnv hget_fin, env_delete_insert_self, env_delete_insert_self,
          ← foldEnvFrac_delete fracsEnv hget]
      have hfold_l_eq : foldEnvFrac ((Ω.set id₀ v_rb₁).set id₀ v_r').env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
        have hget_fin : Iris.Std.get? (Iris.Std.insert (Iris.Std.insert Ω.env id₀ v_rb₁) id₀ v_r') id₀ = some v_r' :=
          State.set_self (Ω.set id₀ v_rb₁) id₀ v_r'
        dsimp only [State.set]
        rw [foldEnvFrac_delete loanFracsEnv hget_fin, env_delete_insert_self, env_delete_insert_self,
          ← foldEnvFrac_delete loanFracsEnv hget]
      have hcls_back : ∀ ℓ', ((Ω.set id₀ v_rb₁).set id₀ v_r').containsLoanShr ℓ' → Ω.containsLoanShr ℓ' := by
        rintro ℓ' (⟨id', u', hg', hcs⟩ | ⟨B, hB, hcs⟩)
        · by_cases hid' : id' = id₀
          · subst hid'; rw [State.set_self] at hg'; cases hg'; rw [hcs_r_eq] at hcs
            exact .inl ⟨id', v_rb, hget, hcs⟩
          · rw [State.set_ne _ _ hid', State.set_ne _ _ hid'] at hg'
            exact .inl ⟨id', u', hg', hcs⟩
        · exact .inr ⟨B, hB, hcs⟩
      isplitl []; · ipureintro; exact hExt'
      isplitl []
      · ipureintro
        refine ⟨habs_nodup, hsb_nd', hsb_dom', hproj_dom, hls_nodup, hpool_mem,
          fun ℓ' hc => hpool_res ℓ' (hcls_back ℓ' hc), ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS_ext⟩
        · intro ℓ' ⟨id', u', hg', hcs⟩; dsimp only [State.set] at hfold_eq hfold_l_eq ⊢; rw [hfold_eq, hfold_l_eq]
          by_cases hid' : id' = id₀
          · subst hid'; rw [State.set_self] at hg'; cases hg'; rw [hcs_r_eq] at hcs; exact hshr_env ℓ' ⟨id', v_rb, hget, hcs⟩
          · rw [State.set_ne _ _ hid', State.set_ne _ _ hid'] at hg'; exact hshr_env ℓ' ⟨id', u', hg', hcs⟩
        · intro ℓ' B hB hcs; dsimp only [State.set] at hfold_eq ⊢; rw [hfold_eq]; exact hshr_abs ℓ' B hB hcs
        · intro ℓ' q hqf
          obtain ⟨hbr_q, hnoc, hft⟩ := hq ℓ' q hqf
          exact ⟨endMutBorrow_containsBorrowShrRes_fwd hwf.wf.allUniqueAbs hbor hnotInAbs hlook₁ hupd₁ hupd₂ hbr_q,
            fun hc' => hnoc (hcls_back ℓ' hc'), by dsimp only [State.set] at hfold_eq ⊢; rw [hfold_eq]; exact hft⟩
        · intro ℓ' hs; dsimp only [State.set] at hfold_eq hs; rw [hfold_eq] at hs; exact hS ℓ' hs
        · intro ℓ' v_shr hf'
          rw [hfind₂, hfind₁] at hf'
          obtain ⟨u_pl, hv_s, hSℓ, hno_ls, hvm⟩ := hval ℓ' v_shr hf'
          exact ⟨u_pl, hv_s, hSℓ, hno_ls, ValMatchesLLBCShr.congr_env (fun σ _ => hsym_ρ σ) hvm⟩
        · intro ℓ' u_pl hv_s hq' hS'
          obtain ⟨w, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq' hS'
          have hfw' : ((Ω.set id₀ v_rb₁).set id₀ v_r').findSharedLoanVal? ℓ' = some w := by
            rw [hfind₂, hfind₁]; exact hfw
          exact ⟨w, hfw', EvalValData.congr_findSharedLoanVal?_sym
            (fun ℓ'' => (hfind₂ ℓ'').trans (hfind₁ ℓ'')) (fun σ => (hsym_ρ σ).symm) hew⟩
        · intro ℓ' ℓ_pl hLe
          obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
          have hne_ℓ : ℓ' ≠ ℓ := fun heq => hnmut (heq ▸ endMutBorrow_hasLoanMut hloan)
          exact ⟨endMutBorrow_containsLoan_fwd hwf.wf.allUniqueAbs hbor hnotInAbs hlook₁ hupd₁ hupd₂ hne_ℓ hcl,
            fun hc' => hnshr (hcls_back ℓ' hc'),
            fun hcm' => hnmut (endMutBorrow_containsLoanMut_back hwf.wf.allUniqueAbs hbor hnotInAbs hvalid hlook₁ hupd₁ hupd₂ hcm'),
            hLeq⟩
      dsimp only [State.set]; iframe Henv' Habs' Hpool Hsb'
    · iexact Hwp

private theorem endMutBorrow_nonAbs_diff_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω Ω₁ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    {R : Type} {Φ_panic : IProp GF} {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : ReorgWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hna_loan : h_loan.insideAbs = Bool.false) (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁) (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof) (huniq : h_loan.UniqueAbsIn Ω) (hty : EqUpToRegions (stateValTy Ω v) τ)
    (hr_neq : h_loan.root ≠ h_borrow.root) :
    ⊢ OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗
        OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ) := by
  obtain ⟨hlook₁, _, _, hu', hz', hfind₁, hfind₂⟩ := reorg_endMutBorrow_loanShr hwf.wf.allUniqueAbs
    hwf.uniqueLoanShr hwf.loanShrClean hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ huniq
  have hns_bor : h_borrow.insideSharedValue = Bool.false := insideSharedValue_of_insideBorrowedValue_false hnotInBor
  have hns_loan : h_loan.insideSharedValue = Bool.false :=
    insideSharedValue_false_of_lookup_badInShared_pos hwf.loanShrClean hloan huniq (by simp [Val.badInShared])
  have hns_vb : (holeToValHole h_borrow).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hns_bor
  have hns_vl : (holeToValHole h_loan).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hns_loan
  obtain ⟨id_b, v_rb, v_rb₁, hr_b, hget_b, hvl_b, hvu_b, rfl⟩ := id_lookup_update_of_insideAbs_false hnotInAbs hbor hupd₁
  obtain ⟨id_l, v_rl, v_rl', hr_l, hget_l₁, hvl_l, hvu_l, rfl⟩ := id_lookup_update_of_insideAbs_false hna_loan hlook₁ hupd₂
  have hne : id_l ≠ id_b := fun h => hr_neq (by rw [hr_l, hr_b, h])
  have hget_l : Ω.get? id_l = some v_rl := by rw [← State.set_ne Ω v_rb₁ hne]; exact hget_l₁
  have hget_l_del : Iris.Std.get? (Iris.Std.delete Ω.env id_b) id_l = some v_rl := by
    rw [Iris.Std.get?_delete_ne hne.symm]; exact hget_l
  obtain ⟨f_v, hf_v⟩ := holeToITreeState_ne_none_borrowMut (E := Eff) hnotInAbs hbor
  have ⟨hv_no_shr, hv_no_cs⟩ := canEndMutBor_noLoanShr hvalid
  have hcs_b_eq : ∀ ℓ', v_rb₁.containsLoanShr ℓ' = v_rb.containsLoanShr ℓ' :=
    Val.containsLoanShr_update_self_eq hvl_b hvu_b (fun ℓ'' => by simp [Val.containsLoanShr, hv_no_cs ℓ''])
      (fun _ => by simp [Val.containsLoanShr])
  have hcs_l_eq : ∀ ℓ', v_rl'.containsLoanShr ℓ' = v_rl.containsLoanShr ℓ' :=
    Val.containsLoanShr_update_self_eq hvl_l hvu_l (fun _ => by simp [Val.containsLoanShr]) hv_no_cs
  iintro Hframe Hwp
  icases OwnStateFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt,
      ⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
       %hq, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      Henv, Habs, Hpool, Hsb⟩
  have hsb_perm : (stateValSymBs ((Ω.set id_b v_rb₁).set id_l v_rl')).Perm (stateValSymBs Ω) := by
    have h1 : (stateValSymBs (Ω.set id_b v_rb₁) ++ valAllSymBs (.borrowMut ℓ v)).Perm
        (stateValSymBs Ω ++ valAllSymBs (.bot (.refMut 0 v.ty))) :=
      stateValSymBs_update_env_diff hnotInAbs hbor hupd₁
    have h2 : (stateValSymBs ((Ω.set id_b v_rb₁).set id_l v_rl') ++ valAllSymBs (.loanMut ℓ τ)).Perm
        (stateValSymBs (Ω.set id_b v_rb₁) ++ valAllSymBs v) :=
      stateValSymBs_update_env_diff hna_loan hlook₁ hupd₂
    simp only [valAllSymBs, List.append_nil] at h1 h2
    exact h2.trans h1
  have hsb_nd' : (stateValSymBs ((Ω.set id_b v_rb₁).set id_l v_rl')).Nodup := hsb_perm.nodup_iff.mpr hsb_nd
  have hsb_dom' : ∀ σ ∈ stateValSymBs ((Ω.set id_b v_rb₁).set id_l v_rl'), (S_sym σ).isSome = Bool.true :=
    fun σ hm => hsb_dom σ (hsb_perm.subset hm)
  ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs ((Ω.set id_b v_rb₁).set id_l v_rl')) $$ [Hsb]
  · iapply (symRawShrBagOf_perm hsb_perm.symm) $$ Hsb
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget_b).1 $$ Henv with ⟨Hid_b, Hrest⟩
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget_l_del).1 $$ Hrest with ⟨Hid_l, Hrest₂⟩
  icases OwnIdEntry.open_raw $$ Hid_b with ⟨%v_b_llbc, %hv_rb, %loc_b?, ⟨%hloc_b, _, %hρ_b, %hno_b⟩, Hpt_b, Hvf_b, _⟩
  icases OwnIdEntry.open_raw $$ Hid_l with ⟨%v_l_llbc, %hv_rl, %loc_l?, ⟨%hloc_l, _, %hρ_l, %hno_l⟩, Hpt_l, Hvf_l, _⟩
  cases loc_b? with
  | none => exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_b rfl) hvl_b; simp [valHasNoBorrowMutAndLoans] at this
  | some loc_b => cases loc_l? with
    | none => exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_l rfl) hvl_l; simp [valHasNoBorrowMutAndLoans] at this
    | some loc_l =>
      ihave Hpt_b₀ : (loc_b ↦llbc[γt] v_b_llbc) $$ [Hpt_b]
      · dsimp only [optPointsToLoc]; iexact Hpt_b
      ihave Hpt_l₀ : (loc_l ↦llbc[γt] v_l_llbc) $$ [Hpt_l]
      · dsimp only [optPointsToLoc]; iexact Hpt_l
      have hρ_rb : ρ.vars.lookup? (identKey id_b) = some hv_rb := hρ_b (Val.isBot_false_of_lookup_ne_bot hvl_b rfl)
      have hρ_rl : ρ.vars.lookup? (identKey id_l) = some hv_rl := hρ_l (Val.isBot_false_of_lookup_ne_bot hvl_l rfl)
      icases (OwnValLoanFrac.lookup_update_acc_same hvl_b hns_vb) $$ Hvf_b with
        ⟨%u_b_llbc, %hv_v, %f_bor, %f_ctx_b, %fl_bor, %fl_ctx_b, ⟨%hll_b, %hhv_b, %hf_b, %hfl_b⟩, Hvf_bor, Hclose_vf_b⟩
      ihave Hvf_bor_u : (∃ v_in_llbc, ⌜u_b_llbc = .borrowMut (L ℓ) v_in_llbc⌝ ∗ OwnValLoanFrac γt L S ρ.vars f_bor fl_bor v v_in_llbc hv_v S_sym) $$ [Hvf_bor]
      · dsimp only [OwnValLoanFrac]; iexact Hvf_bor
      icases Hvf_bor_u with ⟨%v_in_llbc, %hu_b_eq, Hvf_v⟩; subst hu_b_eq
      icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hv_no_shr) $$ Hvf_v with %hfl_bor_emp
      subst hfl_bor_emp
      icases holeToITreeState_borrowMut_keep hr_b hbor hf_v hρ_rb hhv_b $$ Hvf_v with
        ⟨%hfv_ret, Hvf_v⟩
      icases OwnValLoanFrac.sizeof_eq_keep $$ Hvf_v with ⟨%hsz_v, Hvf_v⟩
      ihave Hbot := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym) (ρ := ρ.vars) (.refMut 0 v.ty) hv_v
      icases Hclose_vf_b $$ %(.bot (.refMut 0 v.ty)) %(.bot (toLLBCTy (.refMut 0 v.ty))) %hv_v %FracMap.empty %FracMap.empty %v_rb₁ %hvu_b Hbot with
        ⟨%v_b_llbc', %hv_rb', ⟨%hvu_b_llbc, %hvu_b_hv⟩, Hvf_b'⟩
      have hhv_rb'_eq : hv_rb' = hv_rb := by rw [dataValUpdate?_self hv_rb (holeToValHole h_borrow) hhv_b] at hvu_b_hv; cases hvu_b_hv; rfl
      subst hv_rb'
      icases (OwnValLoanFrac.lookup_update_acc_same hvl_l hns_vl) $$ Hvf_l with
        ⟨%u_l_llbc, %hv_l_old, %f_l, %f_ctx_l, %fl_l, %fl_ctx_l, ⟨%hll_l, %hhv_l, %hf_l, %hfl_l⟩, Hvf_l_in, Hclose_vf_l⟩
      ihave Hvf_l_u : (∃ τ_l : LLBC.Ty, ⌜u_l_llbc = .loanMut (L ℓ) τ_l ∧ τ_l.sizeof = τ.sizeof ∧ f_l = FracMap.empty ∧ fl_l = FracMap.empty⌝) $$ [Hvf_l_in]
      · dsimp only [OwnValLoanFrac]; iexact Hvf_l_in
      icases Hvf_l_u with ⟨%τ_l, %hu_l_eq, %hτ_l, %hf_l_emp, %hfl_l_emp⟩; subst hu_l_eq; subst hfl_l_emp
      icases Hclose_vf_l $$ %v %v_in_llbc %hv_v %f_bor %FracMap.empty %v_rl' %hvu_l Hvf_v with
        ⟨%v_l_llbc', %hv_upd, ⟨%hvu_l_llbc, %hvu_l_hv⟩, Hvf_l'⟩
      have hns_l : (toLLBCValHole (holeToValHole h_loan)).insideSharedValue = Bool.false := by
        rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hns_loan
      have hns_b : (toLLBCValHole (holeToValHole h_borrow)).insideSharedValue = Bool.false := by
        rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hns_bor
      have hsz_bot : (toLLBCTy (.refMut 0 v.ty)).sizeof = 1 := by rw [sizeof_toLLBCTy]; rfl
      have hsz_llbc : v_in_llbc.sizeof = τ_l.sizeof := hsz_v.trans (hsize.trans hτ_l.symm)
      ihave Hpts' : LLBC.Iris.LUpd γt M iprop(loc_l ↦llbc[γt] v_l_llbc' ∗ loc_b ↦llbc[γt] v_b_llbc') $$ [Hpt_l₀ Hpt_b₀]
      · iapply (LLBC.Iris.reorg_endMutBorrow hll_l hll_b hvu_l_llbc hvu_b_llbc hsz_llbc hsz_bot hns_l hns_b) $$ Hpt_l₀ Hpt_b₀
      let ρ' := ρ.setVar (identKey id_l) hv_upd
      let fracsEnv' : Ident → FracMap := fun id' =>
        if (id' == id_l) = Bool.true then f_bor.add f_ctx_l else if (id' == id_b) = Bool.true then FracMap.empty.add f_ctx_b else fracsEnv id'
      have hupd_val : holeUpdateData? ρ.vars h_loan hv_v = some (id_l, hv_upd) := holeUpdateData?_eq_dataValUpdate? hr_l hρ_rl hhv_l hvu_l_hv
      have hwp_eq : LeanDev.ITree.Iris.wpMWith M Φ_panic (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ =
          LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ := by
        dsimp only [LeanDev.ITree.Iris.wpMWith]
        exact wpWith_applyReorgEndMutITree_env _ M Φ_panic Ω h_loan h_borrow k ρ hna_loan hf_v hfv_ret hupd_val Φ
      have hsym_ρ : ∀ σ, ρ.vars.lookup? (.sym σ) = ρ'.vars.lookup? (.sym σ) := fun σ => by
        simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, (identKey_ne_sym id_l σ).symm]
      have hwf' := hwf.preserves_endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize
        (fun h => by rw [hna_loan] at h; cases h) huniq hty (fun h => by rw [hna_loan] at h; cases h) (fun σ => (hsym_ρ σ).symm)
      have hid_ρ : ∀ (id' : Ident), id' ≠ id_l → ρ'.vars.lookup? (identKey id') = ρ.vars.lookup? (identKey id') :=
        fun id' hne' => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, identKey_inj, hne']
      have hback_ρ : ∀ B ∈ Ω.abs, ρ'.getBack B.absId = ρ.getBack B.absId := fun _ _ => rfl
      ihave Hvf_b'' : OwnValLoanFrac γt L S ρ'.vars (fracsEnv' id_b) (loanFracsEnv id_b) v_rb₁ v_b_llbc' hv_rb S_sym $$ [Hvf_b']
      · simp only [fracsEnv', beq_self_eq_true, beq_false_of_ne hne.symm, ↓reduceIte, Bool.false_eq_true, hfl_b]
        iapply (OwnValLoanFrac.congr_env (fun σ _ => hsym_ρ σ)); iexact Hvf_b'
      ihave Hvf_l'' : OwnValLoanFrac γt L S ρ'.vars (fracsEnv' id_l) (loanFracsEnv id_l) v_rl' v_l_llbc' hv_upd S_sym $$ [Hvf_l']
      · simp only [fracsEnv', beq_self_eq_true, ↓reduceIte, hfl_l]
        iapply (OwnValLoanFrac.congr_env (fun σ _ => hsym_ρ σ)); iexact Hvf_l'
      ihave Hrest₂' : ([∗map] k ↦ w ∈ Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l,
          OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv k w) $$ [Hrest₂]
      · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hdel => by
          have hnl : id' ≠ id_l := fun h => by subst h; simp [Iris.Std.get?, Iris.Std.delete] at hdel
          have hnb : id' ≠ id_b := fun h => by subst h; rw [env_delete_comm] at hdel; simp [Iris.Std.get?, Iris.Std.delete] at hdel
          refine OwnIdEntry.congr_env (fun _ => hid_ρ id' hnl) (fun σ _ => hsym_ρ σ) |>.trans ?_
          exact OwnIdEntry.congr_frac (by simp [fracsEnv', hnl, hnb]) rfl) $$ Hrest₂
      ihave Habs' : OwnAbsList γt M L S S_sym ρ' fracsReq fracsOut Ω.abs $$ [Habs]
      · iapply (OwnAbsList.congr_env hback_ρ) $$ Habs
      rw [hwp_eq]
      imod Hpts' with ⟨Hpt_l', Hpt_b'⟩
      ihave Hid_b' : OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv id_b v_rb₁ $$ [Hpt_b' Hvf_b'']
      · iapply (OwnIdEntry.mk_some_loc hloc_b (fun _ => (hid_ρ id_b hne.symm).trans hρ_rb)) $$ Hpt_b' Hvf_b''
      ihave Hid_l' : OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv id_l v_rl' $$ [Hpt_l' Hvf_l'']
      · iapply (OwnIdEntry.mk_some_loc hloc_l (fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set])) $$ Hpt_l' Hvf_l''
      ihave Henv' : ([∗map] k ↦ w ∈ ((Ω.set id_b v_rb₁).set id_l v_rl').env,
          OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv k w) $$ [Hid_l' Hid_b' Hrest₂']
      · dsimp only [State.set]
        iapply (bigSepM_insert2_delete2 (OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv) hne)
        iframe Hid_l' Hid_b' Hrest₂'
      iapply LLBC.Iris.LUpd_intro; iexists ρ'; isplitl []; · ipureintro; exact hwf'
      isplitr [Hwp]
      · unfold OwnStateFrameAt OwnStateWith
        iexists L, S, S_sym, uMap, fracsEnv', loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
        have hExt' : ExtSymCtxPin S_sym_ext S_sym ((Ω.set id_b v_rb₁).set id_l v_rl') :=
          ExtSymCtxPin.of_update₂ hExt hupd₁ hupd₂ (fun _ _ _ => rfl)
            (fun σ _ hnv => Bool.eq_false_iff.mpr fun hvc =>
              hnv (EnvStateITree.containsValsSym_of_lookup hbor (by simp [Val.containsSym, hvc])))
            (fun _ _ _ _ _ => rfl)
        have hfold_eq : foldEnvFrac ((Ω.set id_b v_rb₁).set id_l v_rl').env fracsEnv' = foldEnvFrac Ω.env fracsEnv :=
          funext fun ℓ' => by
            dsimp only [State.set]
            refine foldEnvFrac_set2_eq fracsEnv fracsEnv' hne.symm hget_b hget_l
              (fun id' hb hl => by simp [fracsEnv', hl, hb]) ?_
            simp only [fracsEnv', beq_self_eq_true, ↓reduceIte, beq_false_of_ne hne.symm, Bool.false_eq_true]
            rw [FracMap.add_empty_left, hf_l, hf_l_emp, FracMap.add_empty_left, hf_b, ← FracMap.add_assoc,
              FracMap.add_comm f_bor f_ctx_l, FracMap.add_assoc]
        have hfold_l_eq : foldEnvFrac ((Ω.set id_b v_rb₁).set id_l v_rl').env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv :=
          funext fun ℓ' => by
            dsimp only [State.set]
            exact foldEnvFrac_set2_eq loanFracsEnv loanFracsEnv hne.symm hget_b hget_l (fun _ _ _ => rfl) rfl
        have hcls_back : ∀ ℓ', ((Ω.set id_b v_rb₁).set id_l v_rl').containsLoanShr ℓ' → Ω.containsLoanShr ℓ' := by
          rintro ℓ' (⟨id', u', hg', hcs⟩ | ⟨B, hB, hcs⟩)
          · by_cases hidl : id' = id_l
            · subst hidl; rw [State.set_self] at hg'; cases hg'; rw [hcs_l_eq] at hcs
              exact .inl ⟨id', v_rl, hget_l, hcs⟩
            · rw [State.set_ne _ _ hidl] at hg'
              by_cases hidb : id' = id_b
              · subst hidb; rw [State.set_self] at hg'; cases hg'; rw [hcs_b_eq] at hcs
                exact .inl ⟨id', v_rb, hget_b, hcs⟩
              · rw [State.set_ne _ _ hidb] at hg'; exact .inl ⟨id', u', hg', hcs⟩
          · exact .inr ⟨B, hB, hcs⟩
        isplitl []; · ipureintro; exact hExt'
        isplitl []
        · ipureintro
          refine ⟨habs_nodup, hsb_nd', hsb_dom', hproj_dom, hls_nodup, hpool_mem,
            fun ℓ' hc => hpool_res ℓ' (hcls_back ℓ' hc), ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS_ext⟩
          · intro ℓ' ⟨id', u', hg', hcs⟩; dsimp only [State.set] at hfold_eq hfold_l_eq ⊢; rw [hfold_eq, hfold_l_eq]
            by_cases hidl : id' = id_l
            · subst hidl; rw [State.set_self] at hg'; cases hg'; rw [hcs_l_eq] at hcs; exact hshr_env ℓ' ⟨id', v_rl, hget_l, hcs⟩
            · rw [State.set_ne _ _ hidl] at hg'
              by_cases hidb : id' = id_b
              · subst hidb; rw [State.set_self] at hg'; cases hg'; rw [hcs_b_eq] at hcs; exact hshr_env ℓ' ⟨id', v_rb, hget_b, hcs⟩
              · rw [State.set_ne _ _ hidb] at hg'; exact hshr_env ℓ' ⟨id', u', hg', hcs⟩
          · intro ℓ' B hB hcs; dsimp only [State.set] at hfold_eq ⊢; rw [hfold_eq]; exact hshr_abs ℓ' B hB hcs
          · intro ℓ' q hqf
            obtain ⟨hbr_q, hnoc, hft⟩ := hq ℓ' q hqf
            exact ⟨endMutBorrow_containsBorrowShrRes_fwd hwf.wf.allUniqueAbs hbor hnotInAbs hlook₁ hupd₁ hupd₂ hbr_q,
              fun hc' => hnoc (hcls_back ℓ' hc'), by dsimp only [State.set] at hfold_eq ⊢; rw [hfold_eq]; exact hft⟩
          · intro ℓ' hs; dsimp only [State.set] at hfold_eq hs; rw [hfold_eq] at hs; exact hS ℓ' hs
          · intro ℓ' v_shr hf'
            rw [hfind₂, hfind₁] at hf'
            obtain ⟨u_pl, hv_s, hSℓ, hno_ls, hvm⟩ := hval ℓ' v_shr hf'
            exact ⟨u_pl, hv_s, hSℓ, hno_ls, ValMatchesLLBCShr.congr_env (fun σ _ => hsym_ρ σ) hvm⟩
          · intro ℓ' u_pl hv_s hq' hS'
            obtain ⟨w, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq' hS'
            have hfw' : ((Ω.set id_b v_rb₁).set id_l v_rl').findSharedLoanVal? ℓ' = some w := by
              rw [hfind₂, hfind₁]; exact hfw
            exact ⟨w, hfw', EvalValData.congr_findSharedLoanVal?_sym
              (fun ℓ'' => (hfind₂ ℓ'').trans (hfind₁ ℓ'')) (fun σ => (hsym_ρ σ).symm) hew⟩
          · intro ℓ' ℓ_pl hLe
            obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
            have hne_ℓ : ℓ' ≠ ℓ := fun heq => hnmut (heq ▸ endMutBorrow_hasLoanMut hloan)
            exact ⟨endMutBorrow_containsLoan_fwd hwf.wf.allUniqueAbs hbor hnotInAbs hlook₁ hupd₁ hupd₂ hne_ℓ hcl,
              fun hc' => hnshr (hcls_back ℓ' hc'),
              fun hcm' => hnmut (endMutBorrow_containsLoanMut_back hwf.wf.allUniqueAbs hbor hnotInAbs hvalid hlook₁ hupd₁ hupd₂ hcm'),
              hLeq⟩
        dsimp only [State.set]; iframe Henv' Habs' Hpool Hsb'
      · iexact Hwp

private theorem endMutBorrow_nonAbs_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω Ω₁ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    {R : Type} {Φ_panic : IProp GF} {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : ReorgWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hna_loan : h_loan.insideAbs = Bool.false) (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁) (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof) (huniq : h_loan.UniqueAbsIn Ω) (hty : EqUpToRegions (stateValTy Ω v) τ) :
    ⊢ OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗
        OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ) := by
  by_cases hr_eq : h_loan.root = h_borrow.root
  · exact endMutBorrow_nonAbs_same_sound hwf hloan hbor hnotInBor hnotInAbs hna_loan hvalid hupd₁ hupd₂ hsize huniq hty hr_eq
  · exact endMutBorrow_nonAbs_diff_sound hwf hloan hbor hnotInBor hnotInAbs hna_loan hvalid hupd₁ hupd₂ hsize huniq hty hr_eq

private theorem val_activeLoansMutData_eq (v : Val) :
    v.activeLoansMutData = (activeLoanMutTys v).map (fun p => (p.1, eraseTyData p.2)) := by
  induction v <;> simp [Val.activeLoansMutData, activeLoanMutTys, List.map_append] <;> simp [*]

private theorem val_activeLoansMut_eq (v : Val) :
    v.activeLoansMut = (activeLoanMutTys v).map Prod.fst := by
  induction v <;> simp [Val.activeLoansMut, Val.activeLoansMutI, activeLoanMutTys, List.map_append] <;> simp [*]

private theorem val_countLoanMut_eq (ℓ : Loan) (v : Val) :
    v.countLoanMut ℓ = ((activeLoanMutTys v).map Prod.fst).count ℓ := by
  induction v with
  | loanMut ℓ' τ =>
    by_cases h : ℓ' = ℓ
    · subst h; simp [Val.countLoanMut, activeLoanMutTys]
    · simp [Val.countLoanMut, activeLoanMutTys, h, Ne.symm h]
  | pair v₀ v₁ ih₀ ih₁ => simp [Val.countLoanMut, activeLoanMutTys, ih₀, ih₁, List.map_append, List.count_append]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.countLoanMut, activeLoanMutTys] using ih
  | _ => simp [Val.countLoanMut, activeLoanMutTys]

private theorem RegionAbs.loansMut_nodup_of_uniqueLoanMut {Ω : State} (hu : Ω.UniqueLoanMut)
    {A : RegionAbs} (hA : A ∈ Ω.abs) : ((regionAbsLoanMutTys A).map Prod.fst).Nodup := by
  have hle_sum : ∀ {x : Nat} {xs : List Nat}, x ∈ xs → x ≤ xs.sum := by
    intro x xs h; induction xs with
    | nil => cases h
    | cons y ys ih => rcases List.mem_cons.mp h with rfl | h'; exact Nat.le_add_right _ _; exact Nat.le_trans (ih h') (Nat.le_add_left _ _)
  have hcnt : ∀ ℓ', ((regionAbsLoanMutTys A).map Prod.fst).count ℓ' ≤ 1 := fun ℓ' => by
    have hsum := (hu ℓ').2.2.1
    dsimp only [State.absCountLoanMut] at hsum
    have hA_le := hle_sum (List.mem_map_of_mem hA (f := RegionAbs.countLoanMut ℓ'))
    have hce : A.countLoanMut ℓ' = ((regionAbsLoanMutTys A).map Prod.fst).count ℓ' := by
      dsimp only [RegionAbs.countLoanMut, regionAbsLoanMutTys]
      induction A.vals with
      | nil => simp
      | cons v vs ih => simp [val_countLoanMut_eq, List.map_append, List.count_append, ih]
    omega
  have hnodup_of_cnt : ∀ l : List Loan, (∀ y, l.count y ≤ 1) → l.Nodup := fun l => by
    induction l with
    | nil => intro _; exact .nil
    | cons x xs ih =>
      intro hc; rw [List.nodup_cons]; refine ⟨fun hm => ?_, ih fun y => ?_⟩
      · have hcx := hc x; have hp := List.count_pos_iff.mpr hm
        simp at hcx; omega
      · have hcy := hc y; simp only [List.count_cons] at hcy; split at hcy <;> omega
  exact hnodup_of_cnt _ hcnt

private theorem RegionAbs.endMutBorrow_split {A : RegionAbs} {idx : Nat} {v_rl v v_rl' : Val}
    {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hidx : A.vals[idx]? = some v_rl) (hvl : v_rl.lookup vh = some (.loanMut ℓ τ))
    (hvu : v_rl.update vh v = some v_rl') (hp : v.hasPlainTy τ = Bool.true) :
    let A' : RegionAbs := { A with vals := A.vals.set idx v_rl' }
    regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A ∧
    A'.numBorrowsMut = A.numBorrowsMut ∧
    (∀ ℓ', A'.containsBorrowShrRes ℓ' = A.containsBorrowShrRes ℓ') ∧
    (∀ ℓ', A'.containsLoanShr ℓ' = A.containsLoanShr ℓ') ∧
    ∃ L₁ L₂, regionAbsLoanMutTys A = L₁ ++ [(ℓ, τ)] ++ L₂ ∧ regionAbsLoanMutTys A' = L₁ ++ L₂ := by
  obtain ⟨_, q1, q2, q3, q4, l₁, l₂, hl1, hl2⟩ := Val.endMutBorrow_abs_split hvl hvu hp
  have hflat : ∀ {α : Type} (f : Val → List α) (vs : List Val) (i : Nat),
      vs[i]? = some v_rl → f v_rl' = f v_rl → (vs.set i v_rl').flatMap f = vs.flatMap f := by
    intro α f vs i; induction vs generalizing i <;> cases i <;> simp_all
  have hany : ∀ (p : Val → Bool) (vs : List Val) (i : Nat),
      vs[i]? = some v_rl → p v_rl' = p v_rl → (vs.set i v_rl').any p = vs.any p := by
    intro p vs i; induction vs generalizing i <;> cases i <;> simp_all
  have hnb : (List.flatMap Val.activeBorrowsMut (A.vals.set idx v_rl')).length =
      (List.flatMap Val.activeBorrowsMut A.vals).length := by
    have hlen : ∀ (vs : List Val) (i : Nat), vs[i]? = some v_rl →
        (List.flatMap Val.activeBorrowsMut (vs.set i v_rl')).length =
          (List.flatMap Val.activeBorrowsMut vs).length := by
      intro vs i; induction vs generalizing i with
      | nil => intro h; cases h
      | cons x xs ih =>
        cases i with
        | zero => intro h; cases h; simp [List.length_append, q2]
        | succ j => intro h; simp [List.set, List.length_append, ih j h]
    exact hlen A.vals idx hidx
  have hls : ∃ L₁ L₂, List.flatMap activeLoanMutTys A.vals = L₁ ++ [(ℓ, τ)] ++ L₂ ∧
      List.flatMap activeLoanMutTys (A.vals.set idx v_rl') = L₁ ++ L₂ := by
    have hgen : ∀ (vs : List Val) (i : Nat), vs[i]? = some v_rl →
        ∃ L₁ L₂, List.flatMap activeLoanMutTys vs = L₁ ++ [(ℓ, τ)] ++ L₂ ∧
          List.flatMap activeLoanMutTys (vs.set i v_rl') = L₁ ++ L₂ := by
      intro vs i; induction vs generalizing i with
      | nil => intro h; cases h
      | cons x xs ih =>
        cases i with
        | zero =>
          intro h; cases h
          exact ⟨l₁, l₂ ++ List.flatMap activeLoanMutTys xs,
            by simp [hl1, List.append_assoc], by simp [hl2, List.append_assoc]⟩
        | succ j =>
          intro h; obtain ⟨L₁, L₂, h₁, h₂⟩ := ih j h
          exact ⟨activeLoanMutTys x ++ L₁, L₂,
            by simp [h₁, List.append_assoc], by simp [List.set, h₂, List.append_assoc]⟩
    exact hgen A.vals idx hidx
  exact ⟨hflat _ A.vals idx hidx q1, hnb, fun ℓ' => hany _ A.vals idx hidx (q3 ℓ'),
    fun ℓ' => hany _ A.vals idx hidx (q4 ℓ'), hls⟩

private theorem RegionAbs.loansMutData_eq (A : RegionAbs) :
    A.loansMutData = (regionAbsLoanMutTys A).map (fun p => (p.1, eraseTyData p.2)) := by
  dsimp only [RegionAbs.loansMutData, regionAbsLoanMutTys]
  induction A.vals with
  | nil => simp
  | cons v vs ih => simp [val_activeLoansMutData_eq, List.map_append, ih]

private theorem RegionAbs.numLoansMut_eq (A : RegionAbs) :
    A.numLoansMut = (regionAbsLoanMutTys A).length :=
  (regionAbsLoanMutTys_length A).symm

private theorem map_lookupLoanDataVal_cons
    {pre : List ((Loan × DataTy) × DataVal)}
    {xs : List (Loan × DataTy)} {ys : List DataVal}
    (hl : xs.length = ys.length) (hnd : (xs.map Prod.fst).Nodup)
    (hdisj : ∀ p ∈ xs, ∀ q ∈ pre, q.1.1 ≠ p.1) :
    xs.map (lookupLoanDataVal (pre ++ xs.zip ys)) = ys := by
  induction xs generalizing pre ys with
  | nil => cases ys with | nil => rfl | cons _ _ => cases hl
  | cons p xs' ih =>
    cases ys with
    | nil => cases hl
    | cons y ys' =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      have hhd : lookupLoanDataVal (pre ++ (p, y) :: xs'.zip ys') p = y := by
        have hpre : ∀ q ∈ pre, (if (q.1 == p) = Bool.true then some q.2 else none) = none := fun q hq => by
          have hne := hdisj p (List.mem_cons_self) q hq
          have hpne : q.1 ≠ p := fun he => hne (congrArg Prod.fst he)
          simp [beq_false_of_ne hpne]
        have hfs : List.findSome? (fun (x : (Loan × DataTy) × DataVal) =>
            if (x.1 == p) = Bool.true then some x.2 else none) (pre ++ (p, y) :: xs'.zip ys') = some y := by
          clear ih hl hnd hdisj
          induction pre with
          | nil => simp
          | cons q qs ihp =>
            simp only [List.cons_append, List.findSome?]
            rw [hpre q List.mem_cons_self]
            exact ihp fun q' hq' => hpre q' (List.mem_cons_of_mem _ hq')
        simp only [lookupLoanDataVal, hfs]
      have htl := @ih (pre ++ [(p, y)]) ys' hl hnd.2 fun p' hp' q hq => by
        rcases List.mem_append.mp hq with hqp | hqp
        · exact hdisj p' (List.mem_cons_of_mem _ hp') q hqp
        · simp only [List.mem_singleton] at hqp; subst hqp
          exact fun he => hnd.1 ⟨p', hp', he.symm⟩
      simp only [List.append_assoc, List.singleton_append] at htl
      simp only [List.zip_cons_cons] at hhd htl ⊢
      simp only [List.map_cons, hhd, htl]

private theorem valAllSymBs_eq_nil_of_hasPlainTy {v : Val} {τ : Ty}
    (hp : v.hasPlainTy τ = Bool.true) : valAllSymBs v = [] := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left v₀ _ ih =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true] at hp <;> try contradiction
    simpa [valAllSymBs] using ih hp.2
  | right v₀ _ ih =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true] at hp <;> try contradiction
    simpa [valAllSymBs] using ih hp.2
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true] at hp <;> try contradiction
    simp [valAllSymBs, ih₀ hp.1, ih₁ hp.2]
  | _ => simp [Val.hasPlainTy] at hp

private theorem endMutBorrow_abs_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω Ω₁ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    {R : Type} {Φ_panic : IProp GF} {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : ReorgWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hia_loan : h_loan.insideAbs = Bool.true) (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁) (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof) (hplain : v.hasPlainTy τ = Bool.true)
    (huniq : h_loan.UniqueAbsIn Ω) (hty : EqUpToRegions (stateValTy Ω v) τ)
    (hnonNestedSlot : (τ.hasBorrows && τ.flatMut) = Bool.false) :
    ⊢ OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗
        OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ) := by
  obtain ⟨hlook₁, _, _, hu', hz', hfind₁, hfind₂⟩ := reorg_endMutBorrow_loanShr hwf.wf.allUniqueAbs
    hwf.uniqueLoanShr hwf.loanShrClean hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ huniq
  have hns_bor : h_borrow.insideSharedValue = Bool.false := insideSharedValue_of_insideBorrowedValue_false hnotInBor
  have hns_vb : (holeToValHole h_borrow).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hns_bor
  obtain ⟨id_b, v_rb, v_rb₁, hr_b, hget_b, hvl_b, hvu_b, rfl⟩ := id_lookup_update_of_insideAbs_false hnotInAbs hbor hupd₁
  obtain ⟨absId, idx, A, v_rl, v_rl', hr_l, hfind_A₁, hidx, _, hvl_l, hvu_l, rfl⟩ :=
    abs_lookup_update_of_insideAbs_true hia_loan hlook₁ hupd₂
  have hfind_A : Ω.findAbs? absId = some A := by simpa [State.set, State.findAbs?] using hfind_A₁
  have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hfind_A
  have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind_A
  let A' : RegionAbs := { A with vals := A.vals.set idx v_rl' }
  have hfind_A' : ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).findAbs? absId = some A' := by
    have hmap : ∀ {abs : List RegionAbs},
        abs.find? (fun B => B.absId == absId) = some A →
        (abs.map fun B => if (B.absId == absId) = Bool.true then
          { B with vals := A.vals.set idx v_rl' } else B).find?
            (fun B => B.absId == absId) = some A' := by
      intro abs; induction abs with
      | nil => intro h; cases h
      | cons B Bs ih =>
        intro h; simp only [List.find?_cons] at h
        cases hb : (B.absId == absId) with
        | true =>
          rw [hb] at h; cases h
          simp only [List.map_cons, List.find?_cons, hb, ↓reduceIte, A']
        | false =>
          rw [hb] at h; simp only [List.map_cons, List.find?_cons, hb, Bool.false_eq_true, ↓reduceIte]; exact ih h
    exact hmap hfind_A
  obtain ⟨f_v, hf_v⟩ := holeToITreeState_ne_none_borrowMut (E := Eff) hnotInAbs hbor
  iintro Hframe Hwp
  icases OwnStateFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt,
      ⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
       %hq, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      Henv, Habs, Hpool, Hsb⟩
  have hv_sb_nil : valAllSymBs v = [] := valAllSymBs_eq_nil_of_hasPlainTy hplain
  have hsb_perm : (stateValSymBs ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl'))).Perm (stateValSymBs Ω) := by
    have h1 : (stateValSymBs (Ω.set id_b v_rb₁)).Perm (stateValSymBs Ω) := by
      simpa [valAllSymBs, hv_sb_nil] using stateValSymBs_update_env_diff hnotInAbs hbor hupd₁
    have hvl_perm : (valAllSymBs v_rl').Perm (valAllSymBs v_rl) := by
      simpa [valAllSymBs, hv_sb_nil] using valAllSymBs_update_perm hvl_l hvu_l
    have h2 : (stateValSymBs ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl'))).Perm
        (stateValSymBs (Ω.set id_b v_rb₁)) := by
      dsimp only [stateValSymBs, State.updateAbsVals, State.set]
      refine List.Perm.append_left _ ?_
      have hflat : ∀ (xs : List RegionAbs),
          (xs.map fun B => if (B.absId == absId) = Bool.true then { B with vals := A.vals.set idx v_rl' } else B).flatMap
            (fun B => B.vals.flatMap valAllSymBs) =
          (xs.flatMap fun B => if B.absId == absId then (A.vals.set idx v_rl').flatMap valAllSymBs
            else B.vals.flatMap valAllSymBs) := by
        intro xs; induction xs with
        | nil => rfl
        | cons X xs ih =>
          simp only [List.map_cons, List.flatMap_cons]
          by_cases hX : X.absId = absId
          · simp only [beq_iff_eq.mpr hX, ↓reduceIte, ih]
          · simp only [beq_false_of_ne hX, Bool.false_eq_true, ↓reduceIte, ih]
      have hA_vals_perm : ((A.vals.set idx v_rl').flatMap valAllSymBs).Perm (A.vals.flatMap valAllSymBs) := by
        clear h1 hflat
        have hgen : ∀ (vs : List Val) (i : Nat), vs[i]? = some v_rl →
            ((vs.set i v_rl').flatMap valAllSymBs).Perm (vs.flatMap valAllSymBs) := by
          intro vs; induction vs with
          | nil => intro i hi; cases hi
          | cons x xs ih =>
            intro i hi; cases i with
            | zero => simp at hi; subst hi; exact hvl_perm.append_right _
            | succ j => exact List.Perm.append_left _ (ih j hi)
        exact hgen A.vals idx hidx
      have hper_list : ∀ {xs : List RegionAbs}, (xs.map RegionAbs.absId).Nodup →
          A ∈ xs →
          (xs.flatMap (fun B => if B.absId == absId then (A.vals.set idx v_rl').flatMap valAllSymBs
            else B.vals.flatMap valAllSymBs)).Perm (xs.flatMap fun B => B.vals.flatMap valAllSymBs) := by
        intro xs hnd hm
        induction xs with
        | nil => cases hm
        | cons X xs ih =>
          rw [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp hm with rfl | hm'
          · simp only [hAid, beq_self_eq_true, ↓reduceIte, List.flatMap_cons]
            refine List.Perm.append hA_vals_perm ?_
            have hmap_ne : ∀ (l : List RegionAbs), (∀ B ∈ l, B.absId ≠ absId) →
                (l.flatMap fun B => if B.absId == absId then (A.vals.set idx v_rl').flatMap valAllSymBs
                  else B.vals.flatMap valAllSymBs) = l.flatMap fun B => B.vals.flatMap valAllSymBs := by
              intro l hl
              induction l with
              | nil => rfl
              | cons Y ys ihy =>
                simp only [List.flatMap_cons]
                rw [beq_false_of_ne (hl Y List.mem_cons_self)]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [ihy (fun Z hZ => hl Z (List.mem_cons_of_mem _ hZ))]
            rw [hmap_ne xs fun Z hZ he => hnd.1 (hAid ▸ he ▸ List.mem_map_of_mem hZ)]
          · simp only [List.flatMap_cons]
            have hne : X.absId ≠ absId := fun he => hnd.1 (by rw [he, ← hAid]; exact List.mem_map_of_mem hm')
            rw [beq_false_of_ne hne]
            exact List.Perm.append_left _ (ih hnd.2 hm')
      rw [hflat]; exact hper_list habs_nodup hA
    exact h2.trans h1
  have hsb_nd' : (stateValSymBs ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl'))).Nodup :=
    hsb_perm.nodup_iff.mpr hsb_nd
  have hsb_dom' : ∀ σ ∈ stateValSymBs ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')),
      (S_sym σ).isSome = Bool.true := fun σ hm => hsb_dom σ (hsb_perm.subset hm)
  ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym
      (stateValSymBs ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl'))) $$ [Hsb]
  · iapply (symRawShrBagOf_perm hsb_perm.symm) $$ Hsb
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget_b).1 $$ Henv with ⟨Hid_b, Hrest⟩
  icases OwnIdEntry.open_raw $$ Hid_b with ⟨%v_b_llbc, %hv_rb, %loc_b?, ⟨%hloc_b, _, %hρ_b, %hno_b⟩, Hpt_b, Hvf_b, _⟩
  cases loc_b? with
  | none => exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_b rfl) hvl_b; simp [valHasNoBorrowMutAndLoans] at this
  | some loc_b =>
    ihave Hpt_b₀ : (loc_b ↦llbc[γt] v_b_llbc) $$ [Hpt_b]
    · dsimp only [optPointsToLoc]; iexact Hpt_b
    have hρ_rb : ρ.vars.lookup? (identKey id_b) = some hv_rb := hρ_b (Val.isBot_false_of_lookup_ne_bot hvl_b rfl)
    icases (OwnValLoanFrac.lookup_update_acc_same hvl_b hns_vb) $$ Hvf_b with
      ⟨%u_b_llbc, %hv_v, %f_bor, %f_ctx_b, %fl_bor, %fl_ctx_b, ⟨%hll_b, %hhv_b, %hf_b, %hfl_b⟩, Hvf_bor, Hclose_vf_b⟩
    ihave Hvf_bor_u : (∃ v_in_llbc, ⌜u_b_llbc = .borrowMut (L ℓ) v_in_llbc⌝ ∗ OwnValLoanFrac γt L S ρ.vars f_bor fl_bor v v_in_llbc hv_v S_sym) $$ [Hvf_bor]
    · dsimp only [OwnValLoanFrac]; iexact Hvf_bor
    icases Hvf_bor_u with ⟨%v_in_llbc, %hu_b_eq, Hvf_v⟩; subst hu_b_eq
    icases holeToITreeState_borrowMut_keep hr_b hbor hf_v hρ_rb hhv_b $$ Hvf_v with
      ⟨%hfv_ret, Hvf_v⟩
    icases OwnValLoanFrac.ownPlainValTy_of_hasPlainTy hplain $$ Hvf_v with ⟨%hp_v, %hf_bor_emp, %hfl_bor_emp⟩
    have hf_b_ctx : fracsEnv id_b = FracMap.empty.add f_ctx_b := by rw [hf_b, hf_bor_emp]
    have hfl_b_ctx : loanFracsEnv id_b = FracMap.empty.add fl_ctx_b := by rw [hfl_b, hfl_bor_emp]
    ihave Hbot := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym) (ρ := ρ.vars) (.refMut 0 v.ty) hv_v
    icases Hclose_vf_b $$ %(.bot (.refMut 0 v.ty)) %(.bot (toLLBCTy (.refMut 0 v.ty))) %hv_v %FracMap.empty %FracMap.empty %v_rb₁ %hvu_b Hbot with
      ⟨%v_b_llbc', %hv_rb', ⟨%hvu_b_llbc, %hvu_b_hv⟩, Hvf_b'⟩
    have hhv_rb'_eq : hv_rb' = hv_rb := by rw [dataValUpdate?_self hv_rb (holeToValHole h_borrow) hhv_b] at hvu_b_hv; cases hvu_b_hv; rfl
    subst hv_rb'
    have hns_b : (toLLBCValHole (holeToValHole h_borrow)).insideSharedValue = Bool.false := by
      rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hns_bor
    have hsz_bot : (toLLBCTy (.refMut 0 v.ty)).sizeof = 1 := by rw [sizeof_toLLBCTy]; rfl
    ihave Hmove : LLBC.Iris.LUpd γt M iprop((loc_b ↦llbc[γt] v_b_llbc') ∗ ((L ℓ) ↦mut[γt] v_in_llbc)) $$ [Hpt_b₀]
    · iapply (LLBC.Iris.reorg_detachMutBorrow hll_b hvu_b_llbc hsz_bot hns_b) $$ Hpt_b₀
    imod Hmove with ⟨Hpt_b', Hmut⟩
    have hA'_props := RegionAbs.endMutBorrow_split hidx hvl_l hvu_l hplain
    obtain ⟨hA'_bm, hA'_nb, hA'_br, hA'_ls, L₁, L₂, hL_A, hL_A'⟩ := hA'_props
    have hnd_A := RegionAbs.loansMut_nodup_of_uniqueLoanMut hwf.wf.uniqueLoanMut hA
    icases (OwnAbsList.focus_abs habs_nodup hA).1 $$ Habs with ⟨HabsA, HabsRest⟩
    ihave HabsA_u : (TriplesAddrAgree L S (NestedShrTriple A.vals) ∗
        ∃ (oldBack : BackClosure Eff) (rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val))
          (projShrHeld projMutHeld : IProp GF),
        ⌜ρ.getBack A.absId = some oldBack ∧
          ∀ ℓ', (fracsReq A.absId ℓ').isSome = Bool.true → A.containsLoanShr ℓ' = Bool.true⌝ ∗
        rawShrTokBag γt rawHeld ∗ projShrHeld ∗ projMutHeld ∗
        InterpAbs γt M L S S_sym A oldBack (fracsReq A.absId) rawHeld projShrHeld projMutHeld (fracsOut A.absId)) $$ [HabsA]
    · dsimp only [OwnAbsEntry]; iexact HabsA
    icases HabsA_u with ⟨#HagA, %oldBack, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hv_back, %hq_req⟩,
      Hraw, Hpsh_own, Hpmh_own, Hinterp⟩
    irevert Hinterp; dsimp only [InterpAbs]; iintro ⟨%hbr_old, Hinterp_both⟩
    let newBack : BackClosure Eff := fun remVals =>
      oldBack (A.inSlotData.map (lookupSlotDataVal (((SlotKey.loan ℓ, eraseTyData τ), hv_v) :: A'.inSlotData.zip remVals)) ++
        remVals.drop A'.inSlotData.length)
    let ρ' := ρ.setBack absId newBack
    have hback_abs : ρ.getBack absId = some oldBack := hAid ▸ hv_back
    have hwp_eq : LeanDev.ITree.Iris.wpMWith M Φ_panic (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ =
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ := by
      dsimp only [LeanDev.ITree.Iris.wpMWith]
      exact wpWith_applyReorgEndMutITree_abs _ M Φ_panic k ρ hf_v hfv_ret hr_l hfind_A hloan hbor hupd₁ hupd₂ hfind_A' hback_abs Φ
    have hsym_ρ : ∀ σ, ρ.vars.lookup? (.sym σ) = ρ'.vars.lookup? (.sym σ) := fun _ => rfl
    have hwf' := hwf.preserves_endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize
      (fun _ => hplain) huniq hty (fun _ => hnonNestedSlot) (fun σ => (hsym_ρ σ).symm)
    have hback_ne : ∀ B : RegionAbs, B ∈ Ω.abs.filter (fun B => B.absId != A.absId) →
        ρ'.getBack B.absId = ρ.getBack B.absId := fun B hB => by
      simp only [List.mem_filter, bne_iff_ne, ne_eq] at hB
      simp [ρ', SemEnv.getBack_setBack, hAid ▸ hB.2]
    ihave Hvf_b'' : OwnValLoanFrac γt L S ρ'.vars (fracsEnv id_b) (loanFracsEnv id_b) v_rb₁ v_b_llbc' hv_rb S_sym $$ [Hvf_b']
    · dsimp only [ρ', SemEnv.setBack]; rw [hf_b_ctx, hfl_b_ctx]; iexact Hvf_b'
    have hρ_rb' : ρ'.vars.lookup? (identKey id_b) = some hv_rb := hρ_rb
    ihave Hid_b' : OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id_b v_rb₁ $$ [Hpt_b' Hvf_b'']
    · iapply (OwnIdEntry.mk_some_loc hloc_b (fun _ => hρ_rb')) $$ Hpt_b' Hvf_b''
    ihave Hrest' : ([∗map] k ↦ w ∈ Iris.Std.delete Ω.env id_b, OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv k w) $$ [Hrest]
    · dsimp only [ρ', SemEnv.setBack]; iexact Hrest
    ihave Henv' : ([∗map] k ↦ w ∈ (Ω.set id_b v_rb₁).env, OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv k w) $$ [Hid_b' Hrest']
    · dsimp only [State.set]; iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2; iframe Hid_b' Hrest'
    ihave HabsRest' : OwnAbsList γt M L S S_sym ρ' fracsReq fracsOut (Ω.abs.filter (fun B => B.absId != A.absId)) $$ [HabsRest]
    · iapply (OwnAbsList.congr_env hback_ne) $$ HabsRest
    ihave HabsA' : OwnAbsEntry γt M L S S_sym ρ' (fracsReq A.absId) (fracsOut A.absId) A' $$ [Hraw Hpsh_own Hpmh_own Hmut Hinterp_both]
    · dsimp only [OwnAbsEntry]
      isplitl []
      · iapply (TriplesAddrAgree.mono (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl_l hvu_l
          (ShrSkelLe.of_noLoanShr (valHasNoLoanShr_of_canEndMutBor hvalid))))) $$ HagA
      iexists newBack, rawHeld, projShrHeld, projMutHeld
      isplitl []
      · ipureintro; exact ⟨by simp [ρ', A', hAid, SemEnv.getBack_setBack], fun ℓ' h => by rw [hA'_ls]; exact hq_req ℓ' h⟩
      iframe Hraw Hpsh_own Hpmh_own; dsimp only [InterpAbs]
      isplitl []
      · ipureintro; intro ℓ'; rw [hA'_br]; exact hbr_old ℓ'
      isplit
      · iapply BI.and_elim_l $$ Hinterp_both
      icases BI.and_elim_r $$ Hinterp_both with Hinterp_fn
      iintro %remHVs %Φp %Ψ %ls_in ⟨%hrem, %hls_in⟩ Hwp_new Hinputs Hpmut Hpm Hbag Hraw_in Hpsh Hpsi
      let M₁ := L₁.map (fun p => (p.1, eraseTyData p.2))
      let M₂ := L₂.map (fun p => (p.1, eraseTyData p.2))
      let loanRem := remHVs.take A'.numLoansMut
      let projRem := remHVs.drop A'.numLoansMut
      let hvs₁ := loanRem.take M₁.length
      let hvs₂ := loanRem.drop M₁.length
      have hlen_A' : A'.numLoansMut = M₁.length + M₂.length := by
        rw [RegionAbs.numLoansMut_eq A', hL_A']; simp [M₁, M₂]
      have hnumIn_split : A'.numInSlots = A'.numLoansMut + (A.projs.filterMap AbsProj.projLoansSlotData?).length := by
        simp [RegionAbs.numInSlots_eq, A']
      have hrem_ge : A'.numLoansMut ≤ remHVs.length := by rw [hrem, hnumIn_split]; omega
      have hloanRem_len : loanRem.length = A'.numLoansMut := List.length_take_of_le hrem_ge
      have hrem_sum : loanRem.length = M₁.length + M₂.length := hloanRem_len.trans hlen_A'
      have hlen_hvs₁ : hvs₁.length = M₁.length := by simp [hvs₁, hrem_sum]
      have hlen_hvs₂ : hvs₂.length = M₂.length := by simp [hvs₂, hrem_sum]
      have hrem_split : loanRem = hvs₁ ++ hvs₂ := (List.take_append_drop M₁.length loanRem).symm
      have hM_A : A.loansMutData = M₁ ++ [(ℓ, eraseTyData τ)] ++ M₂ := by
        rw [RegionAbs.loansMutData_eq A, hL_A]; simp [M₁, M₂]
      have hM_A' : A'.loansMutData = M₁ ++ M₂ := by
        rw [RegionAbs.loansMutData_eq A', hL_A']; simp [M₁, M₂]
      let fullTable := ((ℓ, eraseTyData τ), hv_v) :: A'.loansMutData.zip loanRem
      let fullHVs := List.map (lookupLoanDataVal fullTable) A.loansMutData
      have hfull_len : fullHVs.length = A.numLoansMut := by
        simp [fullHVs, RegionAbs.numLoansMut_eq A, RegionAbs.loansMutData_eq A]
      have hfull_eq : fullHVs = hvs₁ ++ [hv_v] ++ hvs₂ := by
        have hnodup_swap : ∀ {α : Type} {xs₁ xs₂ : List α} {a : α},
            (xs₁ ++ a :: xs₂).Nodup → (a :: (xs₁ ++ xs₂)).Nodup := by
          intro α xs₁ xs₂ a; induction xs₁ with
          | nil => intro h; exact h
          | cons x xs ih =>
            intro h; rw [List.cons_append, List.nodup_cons] at h
            have hn₁ : ¬ x ∈ xs := fun hm => h.1 (List.mem_append_left _ hm)
            have hxa : x ≠ a := fun he => h.1 (List.mem_append_right _ (he ▸ List.mem_cons_self))
            have hn₂ : ¬ x ∈ xs₂ := fun hm => h.1 (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
            obtain ⟨ha_n, hrest_n⟩ := List.nodup_cons.mp (ih h.2)
            refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, hrest_n⟩⟩
            · rcases List.mem_cons.mp hm with rfl | hm'; exact hxa rfl; exact ha_n hm'
            · rcases List.mem_append.mp hm with hm' | hm'; exact hn₁ hm'; exact hn₂ hm'
        have hnd' : (ℓ :: ((M₁ ++ M₂).map Prod.fst)).Nodup := by
          have hnd_L : (L₁.map Prod.fst ++ ℓ :: L₂.map Prod.fst).Nodup := by
            simpa [hL_A, List.map_append] using hnd_A
          have hnd_sw := hnodup_swap hnd_L
          have hm1 : M₁.map Prod.fst = L₁.map Prod.fst := by simp [M₁, List.map_map, Function.comp]
          have hm2 : M₂.map Prod.fst = L₂.map Prod.fst := by simp [M₂, List.map_map, Function.comp]
          simpa [List.map_append, hm1, hm2] using hnd_sw
        have h12_eq := map_lookupLoanDataVal_cons (pre := [((ℓ, eraseTyData τ), hv_v)])
          (xs := M₁ ++ M₂) (ys := hvs₁ ++ hvs₂) (by simp [hlen_hvs₁, hlen_hvs₂])
          (List.nodup_cons.mp hnd').2 fun p hp q hq => by
            simp only [List.mem_singleton] at hq; subst hq
            exact fun he => (List.nodup_cons.mp hnd').1 (List.mem_map.mpr ⟨p, hp, he.symm⟩)
        have htable_eq : [((ℓ, eraseTyData τ), hv_v)] ++ (M₁ ++ M₂).zip (hvs₁ ++ hvs₂) = fullTable := by
          simp [fullTable, hM_A', hrem_split]
        rw [htable_eq, List.map_append] at h12_eq
        obtain ⟨hm1, hm2⟩ := List.append_inj h12_eq (by simp [hlen_hvs₁])
        have hhead : lookupLoanDataVal fullTable (ℓ, eraseTyData τ) = hv_v := by simp [lookupLoanDataVal, fullTable]
        simp only [fullHVs, hM_A, List.map_append, List.map_cons, List.map_nil, hm1, hm2, hhead]
      have hnew_back : newBack remHVs = oldBack (fullHVs ++ projRem) := by
        dsimp only [newBack]
        have hin_len : A'.inSlotData.length = remHVs.length := by
          dsimp only [RegionAbs.inSlotData]
          rw [List.length_append, List.length_map, RegionAbs.loansMutData_eq A', List.length_map,
            ← RegionAbs.numLoansMut_eq A', hrem, hnumIn_split]; rfl
        rw [List.drop_of_length_le (Nat.le_of_eq hin_len.symm), List.append_nil]
        congr 1
        have htable_slot : ((SlotKey.loan ℓ, eraseTyData τ), hv_v) :: A'.inSlotData.zip remHVs =
            ([((SlotKey.loan ℓ, eraseTyData τ), hv_v)] ++
              (A'.loansMutData.map (fun p => (SlotKey.loan p.1, p.2))).zip loanRem) ++
              A.projLoansData.zip projRem := by
          have hzip_sp : A'.inSlotData.zip remHVs =
              (A'.loansMutData.map (fun p => (SlotKey.loan p.1, p.2))).zip loanRem ++
              A.projLoansData.zip projRem := by
            have hrem_ap : remHVs = loanRem ++ projRem := (List.take_append_drop A'.numLoansMut remHVs).symm
            have hlen_l : (A'.loansMutData.map (fun p => (SlotKey.loan p.1, p.2))).length = loanRem.length := by
              rw [List.length_map, RegionAbs.loansMutData_eq A', List.length_map, ← RegionAbs.numLoansMut_eq A']
              exact hloanRem_len.symm
            rw [RegionAbs.inSlotData, hrem_ap, List.zip_append hlen_l]; rfl
          simp [hzip_sp]
        have hin_nd := hwf.projWF.inSlotNodup A hA
        have hproj_nd : A.projLoansData.Nodup :=
          (List.nodup_append.mp (by simpa [RegionAbs.inSlotData] using hin_nd)).2.1
        have hdisj_proj : ∀ x ∈ A.projLoansData,
            ∀ q ∈ ([((SlotKey.loan ℓ, eraseTyData τ), hv_v)] ++
              (A'.loansMutData.map (fun p => (SlotKey.loan p.1, p.2))).zip loanRem), q.1 ≠ x := by
          intro x hx q hq heq
          have hx_sp : ∃ σ t, x.1 = .symProj σ t := by
            simp only [RegionAbs.projLoansData, List.mem_filterMap] at hx
            obtain ⟨p, _, hp⟩ := hx
            cases p <;> simp [AbsProj.projLoansSlotData?] at hp
            obtain ⟨_, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
          have hq_l : ∃ ℓ', q.1.1 = .loan ℓ' := by
            simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with rfl | hq'
            · exact ⟨ℓ, rfl⟩
            · have hq1 := List.of_mem_zip hq'
              rw [List.mem_map] at hq1
              rcases hq1.1 with ⟨p, _, hp1⟩; exact ⟨p.1, by simp [← hp1]⟩
          rcases hx_sp with ⟨_, _, h1⟩; rcases hq_l with ⟨_, h2⟩
          rw [← heq, h2] at h1; cases h1
        have hmap_proj : A.projLoansData.map (lookupSlotDataVal
            (((SlotKey.loan ℓ, eraseTyData τ), hv_v) :: A'.inSlotData.zip remHVs)) = projRem := by
          rw [htable_slot]
          simpa [List.append_nil] using map_lookupSlotDataVal_pfx_zip_append _ A.projLoansData projRem [] hdisj_proj hproj_nd (by
            have h1 := RegionAbs.numInSlots_eq A'
            simp only [List.length_drop, projRem, hrem, h1, RegionAbs.projLoansData, A']; omega)
        have hmap_zip_loan : (A'.loansMutData.map (fun p => (SlotKey.loan p.1, p.2))).zip loanRem =
            (A'.loansMutData.zip loanRem).map (fun p => ((SlotKey.loan p.1.1, p.1.2), p.2)) := by
          clear hmap_proj htable_slot hdisj_proj
          generalize A'.loansMutData = ms; generalize loanRem = vs
          induction ms generalizing vs with
          | nil => simp
          | cons m ms ih => cases vs with | nil => simp | cons v vs => simp [ih]
        have hlookup_loan : ∀ (tbl_l : List ((Loan × DataTy) × DataVal))
            (tbl_p : List ((SlotKey × DataTy) × DataVal)),
            (∀ q ∈ tbl_p, ∃ σ t, q.1.1 = .symProj σ t) →
            ∀ (p : Loan × DataTy),
              lookupSlotDataVal (tbl_l.map (fun e => ((SlotKey.loan e.1.1, e.1.2), e.2)) ++ tbl_p)
                (SlotKey.loan p.1, p.2) = lookupLoanDataVal tbl_l p := by
          intro tbl_l tbl_p hp_sp p
          induction tbl_l with
          | nil =>
            simp only [List.map_nil, List.nil_append, lookupSlotDataVal, lookupLoanDataVal]
            have hnone : tbl_p.findSome? (fun (x : (SlotKey × DataTy) × DataVal) =>
                if (x.1 == (SlotKey.loan p.1, p.2)) = Bool.true then some x.2 else none) = none := by
              clear hmap_proj htable_slot hdisj_proj hmap_zip_loan
              induction tbl_p with
              | nil => rfl
              | cons q qs ihq =>
                simp only [List.findSome?_cons]
                obtain ⟨_, _, hqsp⟩ := hp_sp q List.mem_cons_self
                have hne : (q.1 == (SlotKey.loan p.1, p.2)) = Bool.false :=
                  beq_false_of_ne (fun he => by have := congrArg Prod.fst he; rw [hqsp] at this; cases this)
                rw [hne]
                exact ihq (fun q' hq' => hp_sp q' (List.mem_cons_of_mem _ hq'))
            rw [hnone]; rfl
          | cons e es ihe =>
            simp only [List.map_cons, List.cons_append, lookupSlotDataVal, lookupLoanDataVal, List.findSome?_cons]
            by_cases heq : e.1 = p
            · simp [heq]
            · have hf1 : (((SlotKey.loan e.1.1, e.1.2) == (SlotKey.loan p.1, p.2)) = Bool.false) :=
                beq_false_of_ne (fun h => by
                  rcases e with ⟨⟨e1, e2⟩, edv⟩; rcases p with ⟨p1, p2⟩
                  injection h with h1 h2; cases SlotKey.loan.inj h1; cases h2; exact heq rfl)
              have hf2 : (e.1 == p) = Bool.false := beq_false_of_ne heq
              simpa [hf1, hf2, lookupSlotDataVal, lookupLoanDataVal] using ihe
        have hp_sp : ∀ q ∈ A.projLoansData.zip projRem, ∃ σ t, q.1.1 = .symProj σ t := by
          intro q hq
          have hq1 := (List.of_mem_zip hq).1
          simp only [RegionAbs.projLoansData, List.mem_filterMap] at hq1
          obtain ⟨p, _, hp⟩ := hq1
          cases p <;> simp [AbsProj.projLoansSlotData?] at hp
          obtain ⟨_, _, hp_eq⟩ := hp; exact ⟨_, _, by rw [← hp_eq]⟩
        have hmap_loans : (A.loansMutData.map (fun p => (SlotKey.loan p.1, p.2))).map (lookupSlotDataVal
            (((SlotKey.loan ℓ, eraseTyData τ), hv_v) :: A'.inSlotData.zip remHVs)) = fullHVs := by
          rw [htable_slot, List.cons_append, hmap_zip_loan]
          change ((A.loansMutData.map (fun p => (SlotKey.loan p.1, p.2))).map
            (lookupSlotDataVal (fullTable.map (fun e => ((SlotKey.loan e.1.1, e.1.2), e.2)) ++
              A.projLoansData.zip projRem))) = fullHVs
          rw [List.map_map]
          refine List.map_congr_left fun p _ => ?_
          exact hlookup_loan fullTable (A.projLoansData.zip projRem) hp_sp p
        simp only [RegionAbs.inSlotData, List.map_append, hmap_loans, hmap_proj]
      irevert Hwp_new
      rw [hnew_back]
      iintro Hwp_old
      ihave Hinp12 : (absMutLoanInputs γt L L₁ hvs₁ ∗ absMutLoanInputs γt L L₂ hvs₂) $$ [Hinputs]
      · dsimp only [loanRem] at hrem_split; rw [hL_A', hrem_split]
        iapply (absMutLoanInputs_append (by simp [M₁, hlen_hvs₁])).1; iexact Hinputs
      icases Hinp12 with ⟨Hinp1, Hinp2⟩
      ihave Hinputs_full : absMutLoanInputs γt L (regionAbsLoanMutTys A) fullHVs $$ [Hinp1 Hinp2 Hmut]
      · rw [hL_A, hfull_eq, List.append_assoc, List.append_assoc]
        iapply (absMutLoanInputs_append (by simp [M₁, hlen_hvs₁])).2
        isplitl [Hinp1]; · iexact Hinp1
        dsimp only [absMutLoanInputs, List.cons_append]; isplitr [Hinp2]
        · iexists v_in_llbc; iframe Hmut; ipureintro; exact hp_v
        · dsimp only [List.nil_append]; iexact Hinp2
      have hfull_in_len : (fullHVs ++ projRem).length = A.numInSlots := by
        simp only [List.length_append, hfull_len, projRem, List.length_drop, hrem, RegionAbs.numInSlots_eq, A']
        omega
      have htake_full : (fullHVs ++ projRem).take A.numLoansMut = fullHVs :=
        List.take_left' hfull_len
      have hdrop_full : (fullHVs ++ projRem).drop A.numLoansMut = projRem :=
        List.drop_left' hfull_len
      ihave Hres_vs : (|={M}=> ∃ retHVs ls_out,
          ⌜retHVs.length = A.numOutSlots ∧
            ls_out.Nodup ∧ (∀ ℓ', (fracsOut A.absId ℓ').isSome = Bool.true → ℓ' ∈ ls_out)⌝ ∗
          Ψ retHVs ∗
          absMutBorrowOutputs γt L (regionAbsBorrowMutTys A) (retHVs.take A.numBorrowsMut) ∗
          absProjMutOutputs γt S_sym A.projs (retHVs.drop A.numBorrowsMut) ∗
          shrTokBag γt L S (fracsOut A.absId) ls_out ∗
          absProjShrOutputs γt S_sym A.projs) $$ [Hinterp_fn Hwp_old Hinputs_full Hpmut Hpm Hbag Hraw_in Hpsh Hpsi]
      · ihave Hinputs_full' : absMutLoanInputs γt L (regionAbsLoanMutTys A) ((fullHVs ++ projRem).take A.numLoansMut) $$ [Hinputs_full]
        · rw [htake_full]; iexact Hinputs_full
        ihave Hpmut' : absProjMutInputs γt S_sym A.projs ((fullHVs ++ projRem).drop A.numLoansMut) $$ [Hpmut]
        · rw [hdrop_full]; iexact Hpmut
        iapply Hinterp_fn $$ %(fullHVs ++ projRem) %Φp %Ψ %ls_in %⟨hfull_in_len, hls_in⟩
          Hwp_old Hinputs_full' Hpmut' Hpm Hbag Hraw_in Hpsh Hpsi
      imod Hres_vs with ⟨%retHVs, %ls_out, ⟨%hret_len, %hls_out⟩, HΨ, Hkp, Hpout, Hbag_out, Hpso⟩
      have hA'_nout : A'.numOutSlots = A.numOutSlots := by
        simp only [RegionAbs.numOutSlots_eq, hA'_nb, A']
      imodintro; iexists retHVs, ls_out
      isplitl []; · ipureintro; exact ⟨hret_len.trans hA'_nout.symm, hls_out⟩
      rw [hA'_bm, hA'_nb]; iframe HΨ Hkp Hpout Hbag_out Hpso
    ihave Habs' : OwnAbsList γt M L S S_sym ρ' fracsReq fracsOut
        ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).abs $$ [HabsA' HabsRest']
    · dsimp only [State.updateAbsVals, State.set]; rw [← hAid]
      iapply (OwnAbsList.updateAbsVals habs_nodup hA).2; iframe HabsA' HabsRest'
    rw [hwp_eq]; iapply LLBC.Iris.LUpd_intro; iexists ρ'; isplitl []; · ipureintro; exact hwf'
    isplitr [Hwp]
    · unfold OwnStateFrameAt OwnStateWith
      iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
      have hExt' : ExtSymCtxPin S_sym_ext S_sym ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')) :=
        ExtSymCtxPin.of_update₂ hExt hupd₁ hupd₂ (fun _ _ _ => rfl)
          (fun σ _ hnv => Bool.eq_false_iff.mpr fun hvc =>
            hnv (EnvStateITree.containsValsSym_of_lookup hbor (by simp [Val.containsSym, hvc])))
          (fun _ _ _ _ _ => rfl)
      have hfold_env : foldEnvFrac ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).env fracsEnv =
          foldEnvFrac Ω.env fracsEnv := by
        have hfeq : (fun id' => if (id' == id_b) = Bool.true then fracsEnv id_b else fracsEnv id') = fracsEnv :=
          funext fun id' => by by_cases h : id' = id_b <;> simp [h]
        have hstep := foldEnvFrac_set_of_some (w := v_rb₁) fracsEnv (fracsEnv id_b) hget_b
        rw [hfeq] at hstep
        dsimp only [State.updateAbsVals, State.set]
        rw [hstep, ← foldEnvFrac_delete fracsEnv hget_b]
      have hfold_l_env : foldEnvFrac ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).env loanFracsEnv =
          foldEnvFrac Ω.env loanFracsEnv := by
        have hfeq : (fun id' => if (id' == id_b) = Bool.true then loanFracsEnv id_b else loanFracsEnv id') = loanFracsEnv :=
          funext fun id' => by by_cases h : id' = id_b <;> simp [h]
        have hstep := foldEnvFrac_set_of_some (w := v_rb₁) loanFracsEnv (loanFracsEnv id_b) hget_b
        rw [hfeq] at hstep
        dsimp only [State.updateAbsVals, State.set]
        rw [hstep, ← foldEnvFrac_delete loanFracsEnv hget_b]
      have hfold_abs : foldAbsFrac ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).abs fracsOut =
          foldAbsFrac Ω.abs fracsOut := by
        dsimp only [State.updateAbsVals, State.set]; exact foldAbsFrac_updateAbsVals fracsOut absId _
      have habs_nodup' : (List.map RegionAbs.absId
          ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).abs).Nodup := by
        have hmap : List.map RegionAbs.absId
            ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).abs =
            List.map RegionAbs.absId Ω.abs := by
          dsimp only [State.updateAbsVals, State.set]; rw [List.map_map]; congr 1; funext B
          dsimp only [Function.comp]; cases (B.absId == absId) <;> rfl
        rw [hmap]; exact habs_nodup
      have ⟨_, hv_no_cs⟩ := canEndMutBor_noLoanShr hvalid
      have hcs_b_eq : ∀ ℓ', v_rb₁.containsLoanShr ℓ' = v_rb.containsLoanShr ℓ' :=
        Val.containsLoanShr_update_self_eq hvl_b hvu_b (fun ℓ'' => by simp [Val.containsLoanShr, hv_no_cs ℓ''])
          (fun _ => by simp [Val.containsLoanShr])
      have hcls_back : ∀ ℓ', ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).containsLoanShr ℓ' →
          Ω.containsLoanShr ℓ' := by
        rintro ℓ' (⟨id', u', hg', hcs⟩ | ⟨B, hB, hcs⟩)
        · change (Ω.set id_b v_rb₁).get? id' = some u' at hg'
          by_cases hidb : id' = id_b
          · subst hidb; rw [State.set_self] at hg'; cases hg'
            rw [hcs_b_eq] at hcs; exact .inl ⟨id', v_rb, hget_b, hcs⟩
          · rw [State.set_ne _ _ hidb] at hg'; exact .inl ⟨id', u', hg', hcs⟩
        · dsimp only [State.updateAbsVals, State.set] at hB
          obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
          by_cases hBid : B₀.absId = absId
          · have hBA : B₀ = A := abs_eq_of_nodup_absId habs_nodup hB₀ hA (hBid.trans hAid.symm)
            rw [hBA] at hcs; simp only [hAid, beq_self_eq_true, ↓reduceIte] at hcs
            have hcs' : A'.containsLoanShr ℓ' = Bool.true := hcs
            rw [hA'_ls] at hcs'; exact .inr ⟨A, hA, hcs'⟩
          · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hcs
            exact .inr ⟨B₀, hB₀, hcs⟩
      have hproj_dom' : ∀ B ∈ ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).abs,
          ∀ p ∈ B.projs, (S_sym p.symId).isSome = Bool.true := by
        intro B hB p hp
        dsimp only [State.updateAbsVals, State.set] at hB
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases hBeq : B₀.absId == absId
        · simp only [hBeq, ↓reduceIte] at hp; exact hproj_dom B₀ hB₀ p hp
        · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hp; exact hproj_dom B₀ hB₀ p hp
      isplitl []; · ipureintro; exact hExt'
      isplitl []
      · ipureintro
        refine ⟨habs_nodup', hsb_nd', hsb_dom', hproj_dom', hls_nodup, hpool_mem,
          fun ℓ' hc => hpool_res ℓ' (hcls_back ℓ' hc), ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS_ext⟩
        · intro ℓ' ⟨id', u', hg', hcs⟩; rw [hfold_env, hfold_l_env, hfold_abs]
          change (Ω.set id_b v_rb₁).get? id' = some u' at hg'
          by_cases hidb : id' = id_b
          · subst hidb; rw [State.set_self] at hg'; cases hg'
            rw [hcs_b_eq] at hcs; exact hshr_env ℓ' ⟨id', v_rb, hget_b, hcs⟩
          · rw [State.set_ne _ _ hidb] at hg'
            exact hshr_env ℓ' ⟨id', u', hg', hcs⟩
        · intro ℓ' B hB hcs; rw [hfold_env, hfold_abs]
          dsimp only [State.updateAbsVals, State.set] at hB
          obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
          by_cases hBid : B₀.absId = absId
          · have hBA : B₀ = A := abs_eq_of_nodup_absId habs_nodup hB₀ hA (hBid.trans hAid.symm)
            rw [hBA] at hcs ⊢
            simp only [hAid, beq_self_eq_true, ↓reduceIte] at hcs ⊢
            have hcs' : A'.containsLoanShr ℓ' = Bool.true := hcs
            rw [hA'_ls] at hcs'; rw [← hAid]; exact hshr_abs ℓ' A hA hcs'
          · have hne_b : (B₀.absId == absId) = Bool.false := beq_false_of_ne hBid
            simp only [hne_b, Bool.false_eq_true, ↓reduceIte] at hcs ⊢
            exact hshr_abs ℓ' B₀ hB₀ hcs
        · intro ℓ' q hqf
          obtain ⟨hbr_q, hnoc, hft⟩ := hq ℓ' q hqf
          exact ⟨endMutBorrow_containsBorrowShrRes_fwd hwf.wf.allUniqueAbs hbor hnotInAbs hlook₁ hupd₁ hupd₂ hbr_q,
            fun hc' => hnoc (hcls_back ℓ' hc'), by rw [hfold_env, hfold_abs]; exact hft⟩
        · intro ℓ' hs; rw [hfold_env, hfold_abs] at hs; exact hS ℓ' hs
        · intro ℓ' v_shr hf'
          rw [hfind₂, hfind₁] at hf'
          obtain ⟨u_pl, hv_s, hSℓ, hno_ls, hvm⟩ := hval ℓ' v_shr hf'
          exact ⟨u_pl, hv_s, hSℓ, hno_ls, ValMatchesLLBCShr.congr_env (fun σ _ => hsym_ρ σ) hvm⟩
        · intro ℓ' u_pl hv_s hq' hS'
          obtain ⟨w, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq' hS'
          have hfw' : ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).findSharedLoanVal? ℓ' = some w := by
            rw [hfind₂, hfind₁]; exact hfw
          exact ⟨w, hfw', EvalValData.congr_findSharedLoanVal?_sym
            (fun ℓ'' => (hfind₂ ℓ'').trans (hfind₁ ℓ'')) (fun σ => (hsym_ρ σ).symm) hew⟩
        · intro ℓ' ℓ_pl hLe
          obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
          have hne_ℓ : ℓ' ≠ ℓ := fun heq => hnmut (heq ▸ endMutBorrow_hasLoanMut hloan)
          exact ⟨endMutBorrow_containsLoan_fwd hwf.wf.allUniqueAbs hbor hnotInAbs hlook₁ hupd₁ hupd₂ hne_ℓ hcl,
            fun hc' => hnshr (hcls_back ℓ' hc'),
            fun hcm' => hnmut (endMutBorrow_containsLoanMut_back hwf.wf.allUniqueAbs hbor hnotInAbs hvalid hlook₁ hupd₁ hupd₂ hcm'),
            hLeq⟩
      dsimp only [State.set, State.updateAbsVals]; iframe Henv' Habs' Hpool Hsb'
    · iexact Hwp

theorem reorg_endMutBorrow_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω Ω₁ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    {R : Type} {Φ_panic : IProp GF} {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : ReorgWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁) (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof) (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq : h_loan.UniqueAbsIn Ω) (hty : EqUpToRegions (stateValTy Ω v) τ)
    (hnonNestedSlot : h_loan.insideAbs = Bool.true → (τ.hasBorrows && τ.flatMut) = Bool.false) :
    ⊢ OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗
        OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ) := by
  cases hia : h_loan.insideAbs with
  | true =>
    exact endMutBorrow_abs_sound hwf hloan hbor hnotInBor hnotInAbs hia hvalid hupd₁ hupd₂
      hsize (hplain_abs hia) huniq hty (hnonNestedSlot hia)
  | false =>
    exact endMutBorrow_nonAbs_sound hwf hloan hbor hnotInBor hnotInAbs hia hvalid hupd₁ hupd₂
      hsize huniq hty

private def mergeLoanList (ls₁ ls₂ : List Loan) : List Loan :=
  ls₂.foldr (fun ℓ acc => if ℓ ∈ acc then acc else ℓ :: acc) ls₁

private theorem mergeLoanList_nodup {ls₁ ls₂ : List Loan} (hn₁ : ls₁.Nodup) :
    (mergeLoanList ls₁ ls₂).Nodup := by
  induction ls₂ with
  | nil => exact hn₁
  | cons ℓ tl ih =>
    dsimp only [mergeLoanList, List.foldr_cons]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨‹_›, ih⟩

private theorem mem_mergeLoanList {ls₁ ls₂ : List Loan} {ℓ : Loan} :
    ℓ ∈ mergeLoanList ls₁ ls₂ ↔ ℓ ∈ ls₁ ∨ ℓ ∈ ls₂ := by
  induction ls₂ with
  | nil => simp [mergeLoanList]
  | cons hd tl ih =>
    dsimp only [mergeLoanList, List.foldr_cons]
    split
    · rename_i hmem
      rw [List.mem_cons]
      constructor
      · intro h; rcases ih.mp h with h₁ | h₂; exact Or.inl h₁; exact Or.inr (Or.inr h₂)
      · intro h; apply ih.mpr
        rcases h with h₁ | (rfl | h₂)
        · exact Or.inl h₁
        · exact ih.mp hmem
        · exact Or.inr h₂
    · rw [List.mem_cons]
      dsimp only [mergeLoanList] at ih
      rw [ih, List.mem_cons]
      constructor
      · intro h
        rcases h with rfl | h₁ | h₂
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h₁
        · exact Or.inr (Or.inr h₂)
      · intro h
        rcases h with h₁ | (rfl | h₂)
        · exact Or.inr (Or.inl h₁)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h₂)

private theorem shrTokBag_merge {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {f₁ f₂ : FracMap} {ls₁ ls₂ : List Loan}
    (hn₁ : ls₁.Nodup) (hn₂ : ls₂.Nodup)
    (hcov₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ ls₁)
    (hcov₂ : ∀ ℓ, (f₂ ℓ).isSome = Bool.true → ℓ ∈ ls₂) :
    shrTokBag (GF := GF) γt L S f₁ ls₁ ∗ shrTokBag γt L S f₂ ls₂ ⊢
      shrTokBag γt L S (FracMap.add f₁ f₂) (mergeLoanList ls₁ ls₂) := by
  have hnd : (mergeLoanList ls₁ ls₂).Nodup := mergeLoanList_nodup hn₁
  have hm₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ mergeLoanList ls₁ ls₂ :=
    fun ℓ hs => mem_mergeLoanList.mpr (.inl (hcov₁ ℓ hs))
  have hm₂ : ∀ ℓ, (f₂ ℓ).isSome = Bool.true → ℓ ∈ mergeLoanList ls₁ ls₂ :=
    fun ℓ hs => mem_mergeLoanList.mpr (.inr (hcov₂ ℓ hs))
  iintro ⟨H₁, H₂⟩
  iapply (shrTokBag_add γt L S f₁ f₂ (mergeLoanList ls₁ ls₂)).mpr
  isplitl [H₁]
  · iapply (shrTokBag_relist hn₁ hnd hcov₁ hm₁).1 $$ H₁
  · iapply (shrTokBag_relist hn₂ hnd hcov₂ hm₂).1 $$ H₂

private theorem activeLoanMutTys_eq_nil_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) : activeLoanMutTys v = [] := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, activeLoanMutTys]

private theorem activeBorrowMutTys_eq_nil_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) : activeBorrowMutTys v = [] := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, activeBorrowMutTys]

private theorem ReleaseAbsValsI.abs_props {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsI Ω vs Ω' pairs shrPairs) :
    (∀ z ∈ vs, ∀ ℓ, z.containsLoanShr ℓ = Bool.false) ∧
    vs.flatMap activeLoanMutTys = [] ∧
    (vs.flatMap activeBorrowMutTys).length = pairs.length ∧
    (∀ q ∈ shrPairs, Val.borrowShr q.2.1 q.2.2 ∈ vs) := by
  induction hrel with
  | nil _ => exact ⟨by simp, rfl, rfl, by simp⟩
  | plain hnl _ ih =>
    rcases ih with ⟨hshr, hlm, hbm, hmem⟩
    have hno : ∀ ℓ, _ := fun ℓ => by
      have : ∀ z : Val, z.hasNoLoansOrBorrows = Bool.true → z.containsLoanShr ℓ = Bool.false := by
        intro z hz; induction z <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanShr]
      exact this _ hnl
    refine ⟨fun z hz ℓ => ?_, ?_, ?_, fun q hq => .tail _ (hmem q hq)⟩
    · rcases List.mem_cons.mp hz with rfl | htl; exact hno ℓ; exact hshr z htl ℓ
    · simp [activeLoanMutTys_eq_nil_of_hasNoLoansOrBorrows hnl, hlm]
    · simp [activeBorrowMutTys_eq_nil_of_hasNoLoansOrBorrows hnl, hbm]
  | sharedBorrow _ _ ih =>
    rcases ih with ⟨hshr, hlm, hbm, hmem⟩
    refine ⟨fun z hz ℓ => ?_, ?_, ?_, fun q hq => ?_⟩
    · rcases List.mem_cons.mp hz with rfl | htl; rfl; exact hshr z htl ℓ
    · simp [activeLoanMutTys, hlm]
    · simp [activeBorrowMutTys, hbm]
    · rcases List.mem_cons.mp hq with rfl | htl; exact .head _; exact .tail _ (hmem q htl)
  | mutBorrow _ _ _ _ _ hpl _ ih =>
    rcases ih with ⟨hshr, hlm, hbm, hmem⟩
    have hnl := Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hpl
    have hno : ∀ ℓ, _ := fun ℓ => by
      have : ∀ z : Val, z.hasNoLoansOrBorrows = Bool.true → z.containsLoanShr ℓ = Bool.false := by
        intro z hz; induction z <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanShr]
      exact this _ hnl
    refine ⟨fun z hz ℓ => ?_, ?_, ?_, fun q hq => .tail _ (hmem q hq)⟩
    · rcases List.mem_cons.mp hz with rfl | htl; exact hno ℓ; exact hshr z htl ℓ
    · simp [activeLoanMutTys, activeLoanMutTys_eq_nil_of_hasNoLoansOrBorrows hnl, hlm]
    · simp [activeBorrowMutTys, hbm]

private theorem BindShrReleasesEnvI.exists_of_eval {Eff : LeanDev.ITree.Effect} {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {ρ : SemEnv Eff}
    (hnd : (shrPairs.map Prod.fst).Nodup)
    (heval : ∀ p ∈ shrPairs, ∃ hv, EvalValData Ω_rem ρ.vars (.borrowShr p.2.1 p.2.2) (some hv)) :
    ∃ ρ_out : SemEnv Eff, BindShrReleasesEnvI Ω_rem shrPairs ρ ρ_out ∧
      (∀ σ, ρ_out.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) ∧
      (∀ x, (∀ q ∈ shrPairs, x ≠ .anon q.1) → ρ_out.vars.lookup? x = ρ.vars.lookup? x) ∧
      (∀ a, ρ_out.getBack a = ρ.getBack a) ∧
      (∀ p ∈ shrPairs, ∃ hv, EvalValData Ω_rem ρ.vars (.borrowShr p.2.1 p.2.2) (some hv) ∧
        ρ_out.vars.lookup? (.anon p.1) = some hv) := by
  induction shrPairs generalizing ρ with
  | nil => exact ⟨ρ, .nil ρ, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ h => nomatch h⟩
  | cons p rest ih =>
    rcases p with ⟨u, ℓ, τ⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hv, hev⟩ := heval (u, ℓ, τ) (.head _)
    let ρ₁ := ρ.setVarOpt (.anon u) (some hv)
    have hrest_ev : ∀ q ∈ rest, ∃ hv', EvalValData Ω_rem ρ₁.vars (.borrowShr q.2.1 q.2.2) (some hv') := by
      intro q hq
      obtain ⟨hv', h'⟩ := heval q (.tail _ hq)
      exact ⟨hv', EvalValData.congr_findSharedLoanVal?_sym (fun _ => rfl)
        (fun σ => by simp [ρ₁, SemEnv.setVarOpt, DataEnv.lookup?_set]) h'⟩
    obtain ⟨ρ_out, hbind, hsym, hunk, hback, hmem⟩ := ih hnd.2 hrest_ev
    refine ⟨ρ_out, .cons hev hbind, fun σ => ?_, fun x hx => ?_, fun a => ?_, fun q hq => ?_⟩
    · exact (hsym σ).trans (by simp [ρ₁, SemEnv.setVarOpt, DataEnv.lookup?_set])
    · exact (hunk x fun q hq => hx q (.tail _ hq)).trans (by
        simp [ρ₁, SemEnv.setVarOpt, DataEnv.lookup?_set, hx _ (.head _)])
    · exact (hback a).trans rfl
    · rcases List.mem_cons.mp hq with rfl | htl
      · refine ⟨hv, hev, (hunk (.anon u) fun q hq => ?_).trans (by simp [ρ₁, SemEnv.setVarOpt])⟩
        intro heq; exact hnd.1 (List.mem_map.mpr ⟨q, hq, (VarKey.anon.inj heq).symm⟩)
      · obtain ⟨hv', hev', hlook'⟩ := hmem q htl
        obtain ⟨hv₀, hev₀⟩ := heval q (.tail _ htl)
        have hd := EvalValData.det hev' (EvalValData.congr_findSharedLoanVal?_sym (fun _ => rfl)
          (fun σ => by simp [ρ₁, SemEnv.setVarOpt, DataEnv.lookup?_set]) hev₀)
        cases hd
        exact ⟨hv', hev₀, hlook'⟩

private theorem ReleaseAbsValsI.stateContainsSymWithTy_imp {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsI Ω vs Ω' pairs shrPairs) {σ' : SymId} {τ' : Ty}
    (hc : stateContainsSymWithTy Ω' σ' τ') :
    stateContainsSymWithTy Ω σ' τ' ∨ ∃ u, (u, σ', τ') ∈ pairs := by
  induction hrel with
  | nil _ => exact .inl hc
  | plain _ _ ih => exact ih hc
  | @sharedBorrow Ω₀ _ ℓ τ _ u₀ _ _ _ _ ih =>
    rcases ih hc with (⟨id, w, hg, hw⟩ | ⟨B, hB, v, hv, hcv⟩) | ⟨u, hm⟩
    · by_cases heq : id = .unnamed u₀
      · subst heq; rw [State.set_self] at hg; cases hg; simp [valContainsSymWithTy] at hw
      · rw [State.set_ne _ _ heq] at hg; exact .inl (.inl ⟨id, w, hg, hw⟩)
    · exact .inl (.inr ⟨B, by simpa using hB, v, hv, hcv⟩)
    · exact .inr ⟨u, hm⟩
  | @mutBorrow Ω₀ _ ℓ _ _ u₀ σ₀ τ₀ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih hc with (⟨id, w, hg, hw⟩ | ⟨B, hB, v, hv, hcv⟩) | ⟨u, hm⟩
    · by_cases heq : id = .unnamed u₀
      · subst heq; rw [State.set_self] at hg; cases hg
        simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hw
        rcases hw with ⟨rfl, rfl⟩
        exact .inr ⟨u₀, .head _⟩
      · rw [State.set_ne _ _ heq] at hg; exact .inl (.inl ⟨id, w, hg, hw⟩)
    · exact .inl (.inr ⟨B, by simpa using hB, v, hv, hcv⟩)
    · exact .inr ⟨u, .tail _ hm⟩

private theorem ReleaseAbsProjsI.preserves_noPendingProjs {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hnp : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) :
    ∀ A ∈ Ω'.abs, ∀ p ∈ A.projs, p.isPending = Bool.false := by
  induction hrel with
  | nil _ => exact hnp
  | @projBorrows _ _ _ _ _ _ _ _ ancId A_anc pre suf _ _ hanc _ hprojs _ _ _ _ _ _ _ ih =>
    refine ih fun B hB p hp => ?_
    dsimp only [State.updateAbsProjs] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    by_cases hBeq : (B₀.absId == ancId) = Bool.true
    · simp only [hBeq, ↓reduceIte] at hp
      have hmem : p ∈ A_anc.projs := by rw [hprojs]; rcases List.mem_append.mp hp with h1 | h1 <;> simp [h1]
      exact hnp A_anc (List.mem_of_find?_eq_some hanc) p hmem
    · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hp
      exact hnp B₀ hB₀ p hp
  | @projBorrowsEmpty _ _ _ _ _ _ _ _ ancId A_anc pre suf _ hanc _ hprojs _ _ _ _ _ _ _ ih =>
    refine ih fun B hB p hp => ?_
    dsimp only [State.updateAbsProjs] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    by_cases hBeq : (B₀.absId == ancId) = Bool.true
    · simp only [hBeq, ↓reduceIte] at hp
      have hmem : p ∈ A_anc.projs := by rw [hprojs]; rcases List.mem_append.mp hp with h1 | h1 <;> simp [h1]
      exact hnp A_anc (List.mem_of_find?_eq_some hanc) p hmem
    · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hp
      exact hnp B₀ hB₀ p hp

private theorem ReleaseAbsProjsI.preserves_noWaitsOn {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hnw : ∀ A ∈ Ω.abs, A.waitsOn = [])
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) :
    ∀ A ∈ Ω'.abs, A.waitsOn = [] := by
  induction hrel
  · exact hnw
  all_goals
    rename_i ih
    refine ih fun B hB => ?_
    dsimp only [State.updateAbsProjs] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    have hnw₀ := hnw B₀ hB₀
    split <;> exact hnw₀

private theorem ReorgWF.preserves_endAbstraction {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {Ω Ω_mid Ω' : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {links : List ProjReleaseLink}
    {R : Type} {k k_shr : ContITree Eff R}
    {ρ ρ_out : SemEnv Eff}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hA : Ω.findAbs? A.absId = some A)
    (hnoLoans : A.hasNoActiveLoans = Bool.true)
    (hrel : ReleaseAbsValsI (Ω.removeAbs A.absId) A.vals Ω_mid pairs shrPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs Ω' links)
    (hshr : BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hsym_pairs : ∀ p ∈ pairs, ∃ hv, ρ_out.getVar (.sym p.2.1) = some hv ∧
      DataValHasTy hv (eraseTyData p.2.2))
    (hρ_sym : ∀ σ, ¬ (Ω.removeAbs A.absId).FreshSym σ →
      ρ_out.getVar (.sym σ) = ρ.getVar (.sym σ)) :
    ReorgWF Ω' ρ_out := by
  have hwaits : A.waitsOn = [] := hwf.noWaitsOn A (List.mem_of_find?_eq_some hA)
  have hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn := hwf.noWaiter_of_noWaitsOn A.absId
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.step_stateWF_loanShr
    (.endAbstraction (k := k) hm hA hnoLoans hwaits hnoWaiter hrel hrelProjs hshr huniq)
  refine ⟨h1, h2, h3, h4, h5, fun σ' τ' hc => ?_, ?_,
    hwf.projWF.preserves_endAbstraction hwf.wf.allUniqueAbs hA hnoLoans hrel hrelProjs,
    ReleaseAbsProjsI.preserves_noPendingProjs
      (fun B hB => by rw [ReleaseAbsValsI.abs_eq hrel] at hB; exact hwf.noPendingProjs B (List.mem_filter.mp hB).1)
      hrelProjs,
    ReleaseAbsProjsI.preserves_noWaitsOn
      (fun B hB => by rw [ReleaseAbsValsI.abs_eq hrel] at hB; exact hwf.noWaitsOn B (List.mem_filter.mp hB).1)
      hrelProjs⟩
  · have hc_mid : stateContainsSymWithTy Ω_mid σ' τ' := by
      rcases hc with ⟨id, w, hg, hw⟩ | ⟨B, hB, v, hv, hcv⟩
      · exact .inl ⟨id, w, (ReleaseAbsProjsI.env_eq hrelProjs id) ▸ hg, hw⟩
      · obtain ⟨B_mid, hB_mid, _, _, hvals⟩ := (ReleaseAbsProjsI.abs_vals_mem hrelProjs).1 B hB
        exact .inr ⟨B_mid, hB_mid, v, hvals ▸ hv, hcv⟩
    rcases ReleaseAbsValsI.stateContainsSymWithTy_imp hrel hc_mid with hold | ⟨u, hmem⟩
    · rcases hold with ⟨id, w, hrem, hw⟩ | ⟨B, hB, v, hv, hcs⟩
      · have hnf : ¬ (Ω.removeAbs A.absId).FreshSym σ' := fun hf =>
          hf (Or.inl ⟨id, w, hrem, containsSym_of_valContainsSymWithTy hw⟩)
        obtain ⟨hv, hρ, hty⟩ := hwf.symWT σ' τ' (Or.inl ⟨id, w, hrem, hw⟩)
        exact ⟨hv, (hρ_sym σ' hnf).trans hρ, hty⟩
      · have hnf : ¬ (Ω.removeAbs A.absId).FreshSym σ' := fun hf =>
          hf (Or.inr ⟨B, hB, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact Or.inl ⟨v, hv, containsSym_of_valContainsSymWithTy hcs⟩⟩)
        obtain ⟨hv, hρ, hty⟩ := hwf.symWT σ' τ'
          (Or.inr ⟨B, (List.mem_filter.mp hB).1, v, hv, hcs⟩)
        exact ⟨hv, (hρ_sym σ' hnf).trans hρ, hty⟩
    · exact hsym_pairs (u, σ', τ') hmem
  · exact (StateNoNestedRef.releaseAbsValsI (hwf.noNestedRef.removeAbs A.absId)
      (fun v hv => hwf.noNestedRef.2 A (List.mem_of_find?_eq_some hA) v hv) hrel).releaseAbsProjsI hrelProjs

private theorem foldEnvFrac_set_of_none {env : Env} (fracs : Ident → FracMap)
    {id : Ident} {w : Val} (f_new : FracMap)
    (hnone : Iris.Std.PartialMap.get? (M := StateF) env id = none) :
    let fracs' := fun id' => if id' == id then f_new else fracs id'
    foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) env id w) fracs' =
      FracMap.add f_new (foldEnvFrac env fracs) := by
  have hperm : (Iris.Std.FiniteMap.toList (M := StateF)
      (Iris.Std.PartialMap.insert (M := StateF) env id w)).Perm
      ((id, w) :: Iris.Std.FiniteMap.toList (M := StateF) env) :=
    Iris.Std.LawfulFiniteMap.toList_insert (M := StateF) hnone
  dsimp only [foldEnvFrac]
  rw [foldr_fracMap_perm _ hperm, List.foldr_cons]
  simp only [beq_self_eq_true, ↓reduceIte]
  congr 1
  refine foldr_fracMap_congr fun p hp => ?_
  have hget' := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hp
  have hne : p.1 ≠ id := fun heq => by rw [heq, hnone] at hget'; cases hget'
  simp [hne]

private theorem OwnValLoanFrac.of_optShrTok {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} {ℓ : Loan} (τ : Ty) {q : PosFrac} {hv : DataVal}
    (hS : ∃ u_pl, S ℓ = some (u_pl, hv)) :
    optShrTok (GF := GF) γt L S ℓ (some q.toShrFrac) ⊢
      OwnValLoanFrac γt L S ρ (FracMap.single ℓ q.toShrFrac) FracMap.empty (.borrowShr ℓ τ) (.borrowShr (L ℓ)) hv S_sym := by
  dsimp only [optShrTok, OwnValLoanFrac]
  iintro ⟨%a_pl, %u_pl, %hv_s, %hSℓ, Hshr, #Haddr⟩
  rcases hS with ⟨u_pl', hS'⟩
  have heq : hv = hv_s := by rw [hS'] at hSℓ; exact (Prod.mk.inj (Option.some.inj hSℓ)).2
  subst heq
  iexists q, a_pl, u_pl, hv; iframe Hshr Haddr; ipureintro; exact ⟨rfl, hSℓ, rfl, rfl, rfl⟩

private theorem OwnStateWith.insert_shr_borrow {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {u₀ : Unnamed} {ℓ₀ : Loan} {τ₀ : Ty} {hv : DataVal}
    (hu : Ω.UniqueLoanShr) (hnone : Ω (.unnamed u₀) = none)
    (hρ : ρ.vars.lookup? (.anon u₀) = some hv) (hS_hv : ∃ u_pl, S ℓ₀ = some (u_pl, hv))
    (hf_pool_ℓ₀ : optFracIsPos (f_pool ℓ₀)) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ∃ uMap' fracsEnv' loanFracsEnv' f_pool' ls_pool',
        ⌜∀ ℓ', optFracIsPos (f_pool ℓ') → optFracIsPos (f_pool' ℓ')⌝ ∗
        OwnStateWith γt M L S S_sym uMap' bMap fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
          f_pool' qTargets ls_pool' L_ext S_ext (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)) ρ := by
  obtain ⟨q₀, hfq⟩ := optFracIsPos_iff.mp hf_pool_ℓ₀
  let f_mid : FracMap := fun ℓ => if ℓ == ℓ₀ then none else f_pool ℓ
  let f_pool' := FracMap.add (FracMap.single ℓ₀ q₀.half.toShrFrac) f_mid
  let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u₀ then none else uMap u'
  let fracsEnv' : Ident → FracMap := fun id' =>
    if id' == .unnamed u₀ then FracMap.single ℓ₀ q₀.half.toShrFrac else fracsEnv id'
  let loanFracsEnv' : Ident → FracMap := fun id' =>
    if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id'
  have hadd_half : FracMap.add f_pool' (FracMap.single ℓ₀ q₀.half.toShrFrac) = f_pool := by
    funext ℓ'; by_cases h : ℓ' = ℓ₀
    · subst h; simp [f_pool', f_mid, hfq, FracMap.add_apply, FracMap.single, optQpAdd]
    · simp [f_pool', f_mid, h, FracMap.add_apply, FracMap.single]
  have hpe : FracMap.add f_pool'
      (foldEnvFrac (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).env fracsEnv') =
      FracMap.add f_pool (foldEnvFrac Ω.env fracsEnv) := by
    change FracMap.add f_pool'
      (foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω.env (.unnamed u₀) (.borrowShr ℓ₀ τ₀)) fracsEnv') = _
    rw [foldEnvFrac_set_of_none fracsEnv (FracMap.single ℓ₀ q₀.half.toShrFrac) hnone,
      ← FracMap.add_assoc f_pool' (FracMap.single ℓ₀ q₀.half.toShrFrac), hadd_half]
  have hfle : foldEnvFrac (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).env loanFracsEnv' =
      foldEnvFrac Ω.env loanFracsEnv := by
    change foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω.env (.unnamed u₀) (.borrowShr ℓ₀ τ₀)) loanFracsEnv' = _
    rw [foldEnvFrac_set_of_none loanFracsEnv FracMap.empty hnone, FracMap.empty_add]
  have hft' : FracMap.add f_pool' (FracMap.add
      (foldEnvFrac (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).env fracsEnv')
      (foldAbsFrac (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).abs fracsAbsOut)) =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) := by
    change FracMap.add f_pool' (FracMap.add
      (foldEnvFrac (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).env fracsEnv')
      (foldAbsFrac Ω.abs fracsAbsOut)) = _
    rw [← FracMap.add_assoc f_pool', hpe, FracMap.add_assoc f_pool]
  have hisSome : ∀ ℓ', (f_pool' ℓ').isSome = (f_pool ℓ').isSome := fun ℓ' => by
    by_cases h : ℓ' = ℓ₀
    · subst h; simp [f_pool', f_mid, hfq, FracMap.add_apply, FracMap.single, optQpAdd]
    · simp [f_pool', f_mid, h, FracMap.add_apply, FracMap.single]
  have hisPos : ∀ ℓ', optFracIsPos (f_pool ℓ') → optFracIsPos (f_pool' ℓ') := fun ℓ' hpos => by
    by_cases h : ℓ' = ℓ₀
    · subst h; simp only [f_pool', f_mid, FracMap.add_apply, FracMap.single_apply, beq_self_eq_true, ↓reduceIte,
        optQpAdd_none_right]
      exact optFracIsPos_some_toShrFrac q₀.half
    · simpa [f_pool', f_mid, h, FracMap.add_apply, FracMap.single_apply] using hpos
  have hfind_set : ∀ ℓ, (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).findSharedLoanVal? ℓ =
      Ω.findSharedLoanVal? ℓ := fun ℓ =>
    State.findSharedLoanVal?_eq_of_set_no_loanShr (hu ℓ)
      (fun w hw => by rw [hnone] at hw; cases hw) rfl
  have hcls_imp : ∀ ℓ, (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).containsLoanShr ℓ →
      Ω.containsLoanShr ℓ := by
    rintro ℓ (⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩)
    · by_cases hid : id = .unnamed u₀
      · subst hid; rw [State.set_self] at hg; cases hg; simp [Val.containsLoanShr] at hcw
      · rw [State.set_ne _ _ hid] at hg; exact Or.inl ⟨id, w, hg, hcw⟩
    · exact Or.inr ⟨B, hB, hcw⟩
  have hcbr_mono : ∀ ℓ, Ω.containsBorrowShrRes ℓ →
      (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).containsBorrowShrRes ℓ := by
    rintro ℓ (⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩)
    · have hid : id ≠ .unnamed u₀ := fun heq => by rw [heq, hnone] at hg; cases hg
      exact Or.inl ⟨id, w, by rw [State.set_ne _ _ hid]; exact hg, hcw⟩
    · exact Or.inr ⟨B, hB, hcw⟩
  unfold OwnStateWith
  iintro ⟨⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    Henv, Habs, Hpool, Hsb⟩
  have hsb_perm : (stateValSymBs (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀))).Perm (stateValSymBs Ω) := by
    dsimp only [State.set, stateValSymBs]
    have h1 := stateEnvSymBs_insert (v := Val.borrowShr ℓ₀ τ₀) hnone
    rw [show valAllSymBs (.borrowShr ℓ₀ τ₀) = [] from rfl, List.nil_append] at h1
    exact List.Perm.append_right _ h1
  have hsb_nd' : (stateValSymBs (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀))).Nodup :=
    hsb_perm.nodup_iff.mpr hsb_nd
  have hsb_dom' : ∀ σ ∈ stateValSymBs (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)), (S_sym σ).isSome = Bool.true :=
    fun σ hm => hsb_dom σ (hsb_perm.subset hm)
  have hmem : ℓ₀ ∈ ls_pool := hcov ℓ₀ hf_pool_ℓ₀.isSome
  icases (shrTokBag_extract_single γt L S hfq hmem hls).mp $$ Hpool with ⟨Htok, Hmid⟩
  have hsplit_eq : some q₀.toShrFrac = optQpAdd (some q₀.half.toShrFrac) (some q₀.half.toShrFrac) := by
    simp [optQpAdd]
  rw [hsplit_eq]
  icases (optShrTok_split γt L S ℓ₀ (some q₀.half.toShrFrac) (some q₀.half.toShrFrac)).mp $$ Htok with ⟨H₁, H₂⟩
  ihave Hbag' : shrTokBag (GF := GF) γt L S f_pool' ls_pool $$ [H₁ Hmid]
  · ihave Hdep : shrTokBag (GF := GF) γt L S ((FracMap.single ℓ₀ q₀.half.toShrFrac).add f_mid)
        (if ℓ₀ ∈ ls_pool then ls_pool else ℓ₀ :: ls_pool) $$ [H₁ Hmid]
    · iapply (shrTokBag_deposit_single (GF := GF) γt L S (f := f_mid) ℓ₀ q₀.half.toShrFrac hls fun ℓ' hs => by
        by_cases h : ℓ' = ℓ₀
        · subst h; exact hmem
        · refine hcov ℓ' ?_; simpa [f_mid, h] using hs)
      isplitl [H₁]; · iexact H₁
      · iexact Hmid
    · simp only [hmem, ↓reduceIte]; iexact Hdep
  have hagree' : ShrCtxLocalEvalAgree qTargets (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)) ρ.vars S :=
    hagree.congr_state (fun ℓ _ _ => hfind_set ℓ) (fun ℓ _ => hfind_set ℓ)
  iexists uMap', fracsEnv', loanFracsEnv', f_pool', ls_pool
  isplitl []; · ipureintro; exact hisPos
  isplitl []
  · ipureintro
    refine ⟨hnd, hsb_nd', hsb_dom', hproj_dom, hls, fun ℓ' hs => hcov ℓ' (hisSome ℓ' ▸ hs),
      fun ℓ hc => hisPos ℓ (hpool_res ℓ (hcls_imp ℓ hc)),
      fun ℓ h => ?_, fun ℓ B hB hcB => ?_,
      fun ℓ q hq => ?_, fun ℓ hs => ?_, fun ℓ v_shr hf => ?_,
      hagree', fun ℓ ℓ_pl hLe => ?_, hS_ext⟩
    · rw [hft', hfle]; apply hshr_e; rcases h with ⟨id, w, hg, hcw⟩
      by_cases hid : id = .unnamed u₀
      · subst hid; rw [State.set_self] at hg; cases hg; simp [Val.containsLoanShr] at hcw
      · rw [State.set_ne _ _ hid] at hg; exact ⟨id, w, hg, hcw⟩
    · rw [hft']; exact hshr_a ℓ B hB hcB
    · obtain ⟨hcbr, hnoc, hft_q⟩ := hqt ℓ q hq
      exact ⟨hcbr_mono ℓ hcbr, fun hc => hnoc (hcls_imp ℓ hc), by rw [hft']; exact hft_q⟩
    · rw [hft'] at hs; exact hS ℓ hs
    · rw [hfind_set] at hf; exact hval ℓ v_shr hf
    · obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨?_, fun hc => hnshr (hcls_imp ℓ hc), ?_, heqL⟩
      · rcases hcl with ⟨id, w, hg, hcw⟩ | hA
        · have hid : id ≠ .unnamed u₀ := fun heq => by rw [heq, hnone] at hg; cases hg
          exact Or.inl ⟨id, w, by rw [State.set_ne _ _ hid]; exact hg, hcw⟩
        · exact Or.inr hA
      · rintro (⟨id, w, hg, hcm⟩ | hA)
        · by_cases hid : id = .unnamed u₀
          · subst hid; rw [State.set_self] at hg; cases hg; simp [Val.containsLoanMut] at hcm
          · rw [State.set_ne _ _ hid] at hg; exact hnmut (Or.inl ⟨id, w, hg, hcm⟩)
        · exact hnmut (Or.inr hA)
  dsimp only [State.set]
  isplitl [Henv H₂]
  · iapply (BI.BigSepM.bigSepM_insert (M := StateF) hnone).2
    isplitl [H₂]
    · dsimp only [OwnIdEntry, OwnAnonEntry]
      have hu'_none : uMap' u₀ = none := by simp [uMap']
      have hfrac_eq : fracsEnv' (.unnamed u₀) = FracMap.single ℓ₀ q₀.half.toShrFrac := by simp [fracsEnv']
      have hlfrac_eq : loanFracsEnv' (.unnamed u₀) = FracMap.empty := by simp [loanFracsEnv']
      rw [hu'_none, hfrac_eq, hlfrac_eq]
      iexists LLBC.Val.borrowShr (L ℓ₀), hv
      isplitl []; · ipureintro; exact ⟨rfl, fun _ => hρ⟩
      · iapply (OwnValLoanFrac.of_optShrTok τ₀ hS_hv) $$ H₂
    · iapply (BI.BigSepM.bigSepM_mono fun {id' u'} hget' => ?_) $$ Henv
      have hget'_s : Ω id' = some u' := hget'
      have hne' : Ident.unnamed u₀ ≠ id' := fun heq => by rw [← heq, hnone] at hget'_s; cases hget'_s
      exact ((OwnIdEntry.congr_uMap (uMap' := uMap') fun u heq => by
          subst heq; simp [uMap', mt (fun (he : u = u₀) => congrArg Ident.unnamed he.symm) hne']).trans
        (OwnIdEntry.congr_frac (by simp [fracsEnv', hne'.symm]) (by simp [loanFracsEnv', hne'.symm])))
  · isplitl [Habs]; · iexact Habs
    isplitl [Hbag']; · iexact Hbag'
    · dsimp only [State.set] at hsb_perm ⊢; iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb

private theorem OwnStateWith.insert_mut_borrow_sym {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {u₀ : Unnamed} {ℓ₀ : Loan} {σ₀ : SymId} {τ₀ : Ty}
    {v_out_llbc : LLBC.Val} {hv : DataVal}
    (hu : Ω.UniqueLoanShr) (hnone : Ω (.unnamed u₀) = none)
    (hρ_anon : ρ.vars.lookup? (.anon u₀) = some hv)
    (hρ_sym : ρ.vars.lookup? (.sym σ₀) = some hv)
    (hpl : OwnPlainValTy τ₀ v_out_llbc hv) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      ((L ℓ₀) ↦mut[γt] v_out_llbc) -∗
      LLBC.Iris.LUpd γt M iprop(∃ uMap' fracsEnv' loanFracsEnv',
        OwnStateWith γt M L S S_sym uMap' bMap fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))) ρ) := by
  have hfe : ∀ (u_pl : LLBC.Unnamed),
      let fracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id'
      foldEnvFrac (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))).env fracsEnv' =
      foldEnvFrac Ω.env fracsEnv := fun _ => by
    change foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω.env (.unnamed u₀)
      (.borrowMut ℓ₀ (.sym σ₀ τ₀))) _ = _
    rw [foldEnvFrac_set_of_none fracsEnv FracMap.empty hnone, FracMap.empty_add]
  have hfle :
      let loanFracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id'
      foldEnvFrac (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))).env loanFracsEnv' =
      foldEnvFrac Ω.env loanFracsEnv := by
    change foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω.env (.unnamed u₀)
      (.borrowMut ℓ₀ (.sym σ₀ τ₀))) _ = _
    rw [foldEnvFrac_set_of_none loanFracsEnv FracMap.empty hnone, FracMap.empty_add]
  have hfind_set : ∀ ℓ, (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))).findSharedLoanVal? ℓ =
      Ω.findSharedLoanVal? ℓ := fun ℓ =>
    State.findSharedLoanVal?_eq_of_set_no_loanShr (hu ℓ) (fun w hw => by rw [hnone] at hw; cases hw) rfl
  have hcls_imp : ∀ ℓ, (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))).containsLoanShr ℓ →
      Ω.containsLoanShr ℓ := by
    rintro ℓ (⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩)
    · by_cases hid : id = .unnamed u₀
      · subst hid; rw [State.set_self] at hg; cases hg; simp [Val.containsLoanShr] at hcw
      · rw [State.set_ne _ _ hid] at hg; exact Or.inl ⟨id, w, hg, hcw⟩
    · exact Or.inr ⟨B, hB, hcw⟩
  have hcbr_mono : ∀ ℓ, Ω.containsBorrowShrRes ℓ →
      (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))).containsBorrowShrRes ℓ := by
    rintro ℓ (⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩)
    · have hid : id ≠ .unnamed u₀ := fun heq => by rw [heq, hnone] at hg; cases hg
      exact Or.inl ⟨id, w, by rw [State.set_ne _ _ hid]; exact hg, hcw⟩
    · exact Or.inr ⟨B, hB, hcw⟩
  iintro Hst Hmut
  ihave Hpack : LLBC.Iris.LUpd γt M (∃ u_pl : LLBC.Unnamed, (u_pl ↦anon[γt] (.borrowMut (L ℓ₀) v_out_llbc))) $$ [Hmut]
  · iapply (LLBC.Iris.LUpd_bupd (LLBC.Iris.llbcThread_pack_anon (v := .borrowMut (L ℓ₀) v_out_llbc)
      (by simp [LLBC.Val.isLLBC, hpl.to_ownPlainVal.isLLBC])))
    dsimp only [LLBC.Iris.mutLoanTok, LLBC.Iris.ownValCellsNoAddr]
    iexact Hmut
  imod Hpack with ⟨%u_pl, Hpt⟩
  iapply LLBC.Iris.fupd_LUpd
  let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u₀ then some u_pl else uMap u'
  let fracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id'
  let loanFracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id'
  icases OwnStateWith.extract_pure $$ Hst with
    ⟨⟨_, _, _, _, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Hst⟩
  have hagree' : ShrCtxLocalEvalAgree qTargets (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))) ρ.vars S :=
    hagree.congr_state (fun ℓ _ _ => hfind_set ℓ) (fun ℓ _ => hfind_set ℓ)
  iexists uMap', fracsEnv', loanFracsEnv'
  iapply (OwnStateWith.insert_id (γt := γt) (M := M) (L := L) (S := S) (S_sym := S_sym)
    (uMap := uMap) (uMap' := uMap') (bMap := bMap) (bMap' := bMap)
    (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv)
    (fracsAbsReq := fracsAbsReq) (fracsAbsOut := fracsAbsOut)
    (f_pool := f_pool) (f_pool' := f_pool) (qTargets := qTargets)
    (ls_pool := ls_pool) (ls_pool' := ls_pool) (L_ext := L_ext) (S_ext := S_ext)
    (id := .unnamed u₀) (w := .borrowMut ℓ₀ (.sym σ₀ τ₀))
    (f_w := FracMap.empty) (fl_w := FracMap.empty) hnone rfl
    (fun u' hne _ => by simp [uMap', mt (fun (he : u' = u₀) => congrArg Ident.unnamed he.symm) hne])
    (fun _ _ _ => rfl) hls hcov (fun ℓ hc => hpool_res ℓ (hcls_imp ℓ hc))
    (fun ℓ h => by
      have hfe' := hfe u_pl
      dsimp only [fracsEnv'] at hfe'; dsimp only [loanFracsEnv'] at hfle; rw [hfe', hfle]; apply hshr_e
      rcases h with ⟨id, w, hg, hcw⟩
      by_cases hid : id = .unnamed u₀
      · subst hid; rw [State.set_self] at hg; cases hg; simp [Val.containsLoanShr] at hcw
      · rw [State.set_ne _ _ hid] at hg; exact ⟨id, w, hg, hcw⟩)
    (fun ℓ B hB hcB => by have hfe' := hfe u_pl; dsimp only [fracsEnv'] at hfe'; rw [hfe']; exact hshr_a ℓ B hB hcB)
    (fun ℓ q hq => let ⟨hcbr, hnoc, hft_q⟩ := hqt ℓ q hq
      have hfe' := hfe u_pl
      ⟨hcbr_mono ℓ hcbr, fun hc => hnoc (hcls_imp ℓ hc), by dsimp only [fracsEnv'] at hfe'; rw [hfe']; exact hft_q⟩)
    (fun ℓ hs => by have hfe' := hfe u_pl; dsimp only [fracsEnv'] at hfe'; rw [hfe'] at hs; exact hS ℓ hs)
    (fun ℓ v_shr hf => by rw [hfind_set] at hf; exact hval ℓ v_shr hf)
    hagree'
    (fun _ _ _ => ⟨rfl, rfl⟩)) $$ Hst
  · iintro Hbag; imodintro; iexact Hbag
  · ihave Hpt' : (LLBC.Iris.RtLoc.anon u_pl ↦llbc[γt] (.borrowMut (L ℓ₀) v_out_llbc)) $$ [Hpt]
    · dsimp only [LLBC.Iris.pointsToAnon]; iexact Hpt
    iapply (OwnIdEntry.mk_some_loc (uMap := uMap') (bMap := bMap)
      (fracs := fracsEnv') (loanFracs := loanFracsEnv')
      (id := .unnamed u₀) (v := .borrowMut ℓ₀ (.sym σ₀ τ₀))
      (loc := .anon u_pl) (v_llbc := .borrowMut (L ℓ₀) v_out_llbc)
      (by simp [idRtLoc?, uMap']) (fun _ => hρ_anon)) $$ Hpt'
    simp only [fracsEnv', loanFracsEnv', beq_self_eq_true, ↓reduceIte]
    iapply OwnValLoanFrac.of_borrowMut
    iapply (OwnValLoanFrac.of_sym hρ_sym hpl)

private theorem OwnStateWith.insert_mut_borrow_symB {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {u₀ : Unnamed} {ℓ₀ : Loan} {σ_new : SymId} {τ₀ : Ty}
    {v_out_llbc : LLBC.Val} {shr_new : ShrList} {hv : DataVal}
    (hu : Ω.UniqueLoanShr) (hnone : Ω (.unnamed u₀) = none) (hfresh_σ : Ω.FreshSym σ_new)
    (hρ_anon : ρ.vars.lookup? (.anon u₀) = some hv)
    (hρ_sym : ρ.vars.lookup? (.sym σ_new) = some hv)
    (hmatch : SymTyMatchesOwn τ₀ v_out_llbc hv)
    (htok : SymShrTokMatch shr_new (symShrLeaves τ₀ v_out_llbc hv)) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      ((L ℓ₀) ↦mut[γt] v_out_llbc) -∗
      symRawShrTokBag γt shr_new -∗
      LLBC.Iris.LUpd γt M iprop(∃ uMap' fracsEnv' loanFracsEnv',
        OwnStateWith γt M L S (S_sym.put σ_new (.owned v_out_llbc shr_new)) uMap' bMap
          fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ_new τ₀))) ρ) := by
  let w : Val := .borrowMut ℓ₀ (.symB σ_new τ₀)
  let S_sym' : SymCtx := S_sym.put σ_new (.owned v_out_llbc shr_new)
  have hfe :
      let fracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id'
      foldEnvFrac (Ω.set (.unnamed u₀) w).env fracsEnv' = foldEnvFrac Ω.env fracsEnv := by
    change foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω.env (.unnamed u₀) w) _ = _
    rw [foldEnvFrac_set_of_none fracsEnv FracMap.empty hnone, FracMap.empty_add]
  have hfle :
      let loanFracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id'
      foldEnvFrac (Ω.set (.unnamed u₀) w).env loanFracsEnv' = foldEnvFrac Ω.env loanFracsEnv := by
    change foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω.env (.unnamed u₀) w) _ = _
    rw [foldEnvFrac_set_of_none loanFracsEnv FracMap.empty hnone, FracMap.empty_add]
  have hfind_set : ∀ ℓ, (Ω.set (.unnamed u₀) w).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := fun ℓ =>
    State.findSharedLoanVal?_eq_of_set_no_loanShr (hu ℓ) (fun z hz => by rw [hnone] at hz; cases hz) rfl
  have hcls_imp : ∀ ℓ, (Ω.set (.unnamed u₀) w).containsLoanShr ℓ → Ω.containsLoanShr ℓ := by
    rintro ℓ (⟨id, z, hg, hcw⟩ | ⟨B, hB, hcw⟩)
    · by_cases hid : id = .unnamed u₀
      · subst hid; rw [State.set_self] at hg; cases hg; simp [w, Val.containsLoanShr] at hcw
      · rw [State.set_ne _ _ hid] at hg; exact Or.inl ⟨id, z, hg, hcw⟩
    · exact Or.inr ⟨B, hB, hcw⟩
  have hcbr_mono : ∀ ℓ, Ω.containsBorrowShrRes ℓ → (Ω.set (.unnamed u₀) w).containsBorrowShrRes ℓ := by
    rintro ℓ (⟨id, z, hg, hcw⟩ | ⟨B, hB, hcw⟩)
    · have hid : id ≠ .unnamed u₀ := fun heq => by rw [heq, hnone] at hg; cases hg
      exact Or.inl ⟨id, z, by rw [State.set_ne _ _ hid]; exact hg, hcw⟩
    · exact Or.inr ⟨B, hB, hcw⟩
  iintro Hst Hmut Hsb_tok
  ihave Hpack : LLBC.Iris.LUpd γt M (∃ u_pl : LLBC.Unnamed, (u_pl ↦anon[γt] (.borrowMut (L ℓ₀) v_out_llbc))) $$ [Hmut]
  · iapply (LLBC.Iris.LUpd_bupd (LLBC.Iris.llbcThread_pack_anon (v := .borrowMut (L ℓ₀) v_out_llbc)
      (by simp [LLBC.Val.isLLBC, hmatch.isLLBC])))
    dsimp only [LLBC.Iris.mutLoanTok, LLBC.Iris.ownValCellsNoAddr]
    iexact Hmut
  imod Hpack with ⟨%u_pl, Hpt⟩
  iapply LLBC.Iris.fupd_LUpd
  let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u₀ then some u_pl else uMap u'
  let fracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id'
  let loanFracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id'
  icases OwnStateWith.extract_pure $$ Hst with
    ⟨⟨_, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Hst⟩
  have hnot_sb : σ_new ∉ stateValSymBs Ω := fun hm => by
    apply hfresh_σ
    rcases mem_stateValSymBs_iff.mp hm with ⟨id', u', hg', hcb⟩ | ⟨B, hB, u', hu', hcb⟩
    · exact .inl ⟨id', u', hg', valContainsSym_of_valContainsSymB hcb⟩
    · exact .inr ⟨B, hB, by
        simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inl ⟨u', hu', valContainsSym_of_valContainsSymB hcb⟩⟩
  have hsb_perm : (stateValSymBs (Ω.set (.unnamed u₀) w)).Perm (σ_new :: stateValSymBs Ω) := by
    dsimp only [State.set, stateValSymBs]
    have h1 := stateEnvSymBs_insert (v := w) hnone
    have hw_sym : valAllSymBs w = [σ_new] := rfl
    rw [hw_sym] at h1
    exact List.Perm.append_right _ h1
  have hsb_nd' : (stateValSymBs (Ω.set (.unnamed u₀) w)).Nodup :=
    hsb_perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnot_sb, hsb_nd⟩)
  have hsb_dom' : ∀ σ ∈ stateValSymBs (Ω.set (.unnamed u₀) w), (S_sym' σ).isSome = Bool.true := by
    intro σ hm
    rcases List.mem_cons.mp (hsb_perm.subset hm) with rfl | hm₀
    · simp [S_sym', SymCtx.put_self]
    · have hne : σ ≠ σ_new := fun he => hnot_sb (he ▸ hm₀)
      dsimp only [S_sym']
      rw [SymCtx.put_ne S_sym hne]
      exact hsb_dom σ hm₀
  have hproj_dom' : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, (S_sym' p.symId).isSome = Bool.true := by
    intro A hA p hp
    by_cases he : p.symId = σ_new
    · rw [he]; simp [S_sym', SymCtx.put_self]
    · dsimp only [S_sym']; rw [SymCtx.put_ne S_sym he]; exact hproj_dom A hA p hp
  have hsym_env' : ∀ id' u', Ω id' = some u' → ∀ σ, u'.containsSym σ = Bool.true → S_sym' σ = S_sym σ := by
    intro id' u' hg' σ hcs
    have hne : σ ≠ σ_new := fun he => hfresh_σ (.inl ⟨id', u', hg', he ▸ hcs⟩)
    exact SymCtx.put_ne S_sym hne _
  have hsym_abs' : ∀ A ∈ Ω.abs, ∀ σ, A.containsSym σ = Bool.true → S_sym' σ = S_sym σ := by
    intro A hA σ hcs
    have hne : σ ≠ σ_new := fun he => hfresh_σ (.inr ⟨A, hA, he ▸ hcs⟩)
    exact SymCtx.put_ne S_sym hne _
  have hagree' : ShrCtxLocalEvalAgree qTargets (Ω.set (.unnamed u₀) w) ρ.vars S :=
    hagree.congr_state (fun ℓ _ _ => hfind_set ℓ) (fun ℓ _ => hfind_set ℓ)
  ihave Hpool_id : (shrTokBag (GF := GF) γt L S f_pool ls_pool -∗ |={M}=> shrTokBag γt L S f_pool ls_pool) $$ []
  · iintro Hbag; imodintro; iexact Hbag
  ihave Hsb_w : symRawShrBagOf (GF := GF) γt S_sym' (valAllSymBs w) $$ [Hsb_tok]
  · dsimp only [w, valAllSymBs, symRawShrBagOf]
    rw [show S_sym' σ_new = some (.owned v_out_llbc shr_new) from SymCtx.put_self S_sym ..]
    dsimp only [SymReal.shrOrig]
    isplitl [Hsb_tok]; · iexact Hsb_tok
    · ipureintro; trivial
  iexists uMap', fracsEnv', loanFracsEnv'
  iapply (OwnStateWith.insert_id_sym (γt := γt) (M := M) (L := L) (S := S)
    (S_sym := S_sym) (S_sym' := S_sym')
    (uMap := uMap) (uMap' := uMap') (bMap := bMap) (bMap' := bMap)
    (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv)
    (fracsAbsReq := fracsAbsReq) (fracsAbsOut := fracsAbsOut)
    (f_pool := f_pool) (f_pool' := f_pool) (qTargets := qTargets)
    (ls_pool := ls_pool) (ls_pool' := ls_pool) (L_ext := L_ext) (S_ext := S_ext)
    (id := .unnamed u₀) (w := w)
    (f_w := FracMap.empty) (fl_w := FracMap.empty) hnone hsb_nd' hsb_dom' hproj_dom'
    hsym_env' hsym_abs'
    (fun u' hne _ => by simp [uMap', mt (fun (he : u' = u₀) => congrArg Ident.unnamed he.symm) hne])
    (fun _ _ _ => rfl) hls hcov (fun ℓ hc => hpool_res ℓ (hcls_imp ℓ hc))
    (fun ℓ h => by
      dsimp only [fracsEnv', loanFracsEnv'] at hfe hfle ⊢; rw [hfe, hfle]; apply hshr_e
      rcases h with ⟨id, z, hg, hcw⟩
      by_cases hid : id = .unnamed u₀
      · subst hid; rw [State.set_self] at hg; cases hg; simp [w, Val.containsLoanShr] at hcw
      · rw [State.set_ne _ _ hid] at hg; exact ⟨id, z, hg, hcw⟩)
    (fun ℓ B hB hcB => by dsimp only [fracsEnv'] at hfe ⊢; rw [hfe]; exact hshr_a ℓ B hB hcB)
    (fun ℓ q hq => let ⟨hcbr, hnoc, hft_q⟩ := hqt ℓ q hq
      ⟨hcbr_mono ℓ hcbr, fun hc => hnoc (hcls_imp ℓ hc), by dsimp only [fracsEnv'] at hfe ⊢; rw [hfe]; exact hft_q⟩)
    (fun ℓ hs => by dsimp only [fracsEnv'] at hfe ⊢; rw [hfe] at hs; exact hS ℓ hs)
    (fun ℓ v_shr hf => by
      rw [hfind_set] at hf
      obtain ⟨u_pl_s, hv_s, hSℓ, hns, hm⟩ := hval ℓ v_shr hf
      refine ⟨u_pl_s, hv_s, hSℓ, hns, hm.congr_symCtx (fun σ hc => ?_)⟩
      have hne : σ ≠ σ_new := fun he =>
        not_freshSym_of_findSharedLoanVal? hf (valContainsSym_of_valContainsSymB (he ▸ hc)) hfresh_σ
      exact (SymCtx.put_ne S_sym hne _).symm)
    hagree'
    (fun _ _ _ => ⟨rfl, rfl⟩)) $$ Hst Hpool_id Hsb_w
  · ihave Hpt' : (LLBC.Iris.RtLoc.anon u_pl ↦llbc[γt] (.borrowMut (L ℓ₀) v_out_llbc)) $$ [Hpt]
    · dsimp only [LLBC.Iris.pointsToAnon]; iexact Hpt
    iapply (OwnIdEntry.mk_some_loc (uMap := uMap') (bMap := bMap)
      (fracs := fracsEnv') (loanFracs := loanFracsEnv')
      (id := .unnamed u₀) (v := w)
      (loc := .anon u_pl) (v_llbc := .borrowMut (L ℓ₀) v_out_llbc)
      (by simp [idRtLoc?, uMap']) (fun _ => hρ_anon)) $$ Hpt'
    simp only [fracsEnv', loanFracsEnv', beq_self_eq_true, ↓reduceIte]
    iapply OwnValLoanFrac.of_borrowMut
    iapply (OwnValLoanFrac.of_symB hρ_sym (SymCtx.put_self S_sym ..) hmatch htok)

private theorem releaseAbsVals_insert_loop {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {bMap : Var → Option PL.BlockId}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {projs : List AbsProj} {Ω_cur Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {ρ_out : SemEnv Eff}
    (hrel : ReleaseAbsValsI Ω_cur vs Ω' pairs shrPairs) :
    ∀ {S_sym : SymCtx} {uMap : Unnamed → Option LLBC.Unnamed} {fracsEnv loanFracsEnv : Ident → FracMap}
      {f_pool qTargets : FracMap} {ls_pool : List Loan} {retHVs : List DataVal},
      Ω_cur.UniqueLoanShr →
      (∀ z ∈ vs, absValNoNestedRef z = Bool.true) →
      (∀ p ∈ shrPairs, optFracIsPos (f_pool p.2.1) ∧
        ∃ u_pl hv_s, S p.2.1 = some (u_pl, hv_s) ∧ ρ_out.vars.lookup? (.anon p.1) = some hv_s) →
      List.Forall₂ (fun p hv => ρ_out.vars.lookup? (.sym p.2.1) = some hv ∧
        ρ_out.vars.lookup? (.anon p.1) = some hv) pairs retHVs →
      retHVs.length = (vs.flatMap activeBorrowMutTys).length →
      OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω_cur ρ_out -∗
      absMutBorrowOutputs γt L (vs.flatMap activeBorrowMutTys) retHVs -∗
      LLBC.Iris.LUpd γt M iprop(∃ S_sym' uMap' fracsEnv' loanFracsEnv' f_pool' ls_pool',
        ⌜(∀ p ∈ pairs, ∃ hv, ρ_out.vars.lookup? (.sym p.2.1) = some hv ∧
            DataValHasTy hv (eraseTyData p.2.2)) ∧
          (∀ s, (¬ Ω_cur.FreshSym s ∨ ∃ p ∈ projs, p.symId = s) → S_sym' s = S_sym s)⌝ ∗
        OwnStateWith γt M L S S_sym' uMap' bMap fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
          f_pool' qTargets ls_pool' L_ext S_ext Ω' ρ_out) := by
  induction hrel with
  | nil _ =>
    intro S_sym uMap fracsEnv loanFracsEnv f_pool qTargets ls_pool retHVs _ _ _ _ hlen
    cases retHVs with
    | cons => simp at hlen
    | nil =>
      iintro Hst _
      iapply LLBC.Iris.LUpd_intro; iexists S_sym, uMap, fracsEnv, loanFracsEnv, f_pool, ls_pool
      isplitl []
      · ipureintro
        exact ⟨fun _ hm => False.elim (List.not_mem_nil hm), fun _ _ => rfl⟩
      · iexact Hst
  | plain hnl _ ih =>
    intro S_sym uMap fracsEnv loanFracsEnv f_pool qTargets ls_pool retHVs hu hnn hshr hfor hlen
    rw [List.flatMap_cons, activeBorrowMutTys_eq_nil_of_hasNoLoansOrBorrows hnl, List.nil_append]
    exact ih hu (fun z hz => hnn z (.tail _ hz)) hshr hfor
      (by simpa [List.flatMap_cons, activeBorrowMutTys_eq_nil_of_hasNoLoansOrBorrows hnl] using hlen)
  | @sharedBorrow Ω₀ _ ℓ₀ τ₀ vs₀ u₀ p₀ s₀ hfresh _ ih =>
    intro S_sym uMap fracsEnv loanFracsEnv f_pool qTargets ls_pool retHVs hu hnn hshr hfor hlen
    obtain ⟨hf_ℓ₀, u_pl, hv_s, hS_hv, hρ_u₀⟩ := hshr (u₀, ℓ₀, τ₀) (.head _)
    rw [List.flatMap_cons, activeBorrowMutTys, List.nil_append]
    iintro Hst Hout
    icases (OwnStateWith.insert_shr_borrow hu hfresh hρ_u₀ ⟨u_pl, hS_hv⟩ hf_ℓ₀) $$ Hst with
      ⟨%uMap₁, %fracsEnv₁, %loanFracsEnv₁, %f_pool₁, %ls_pool₁, %hisPos, Hst₁⟩
    ihave Hres : LLBC.Iris.LUpd γt M iprop(∃ S_sym' uMap' fracsEnv' loanFracsEnv' f_pool' ls_pool',
        ⌜(∀ p ∈ p₀, ∃ hv, ρ_out.vars.lookup? (.sym p.2.1) = some hv ∧
            DataValHasTy hv (eraseTyData p.2.2)) ∧
          (∀ s, (¬ (Ω₀.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).FreshSym s ∨ ∃ p ∈ projs, p.symId = s) →
            S_sym' s = S_sym s)⌝ ∗
        OwnStateWith γt M L S S_sym' uMap' bMap fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
          f_pool' qTargets ls_pool' L_ext S_ext _ ρ_out) $$ [Hst₁ Hout]
    · iapply (ih (fun ℓ => (hu ℓ).of_set_zero_general _ rfl) (fun z hz => hnn z (.tail _ hz))
        (fun q hq => let ⟨hfq, rest⟩ := hshr q (.tail _ hq); ⟨hisPos q.2.1 hfq, rest⟩)
        hfor (by simpa [List.flatMap_cons, activeBorrowMutTys] using hlen)) $$ Hst₁
      iexact Hout
    imod Hres with ⟨%S_sym', %uMap', %fracsEnv', %loanFracsEnv', %f_pool', %ls_pool', ⟨%hsym', %hS_keep⟩, Hst'⟩
    iapply LLBC.Iris.LUpd_intro
    iexists S_sym', uMap', fracsEnv', loanFracsEnv', f_pool', ls_pool'
    isplitl []
    · ipureintro
      refine ⟨hsym', fun s hs => hS_keep s ?_⟩
      rcases hs with hnf | hp
      · left; intro hf; apply hnf; intro hc; apply hf
        rcases hc with ⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩
        · by_cases heq : id = .unnamed u₀
          · subst heq; rw [hfresh] at hg; cases hg
          · exact .inl ⟨id, w, by rwa [State.set_ne _ _ heq], hc⟩
        · exact .inr ⟨B, by simpa using hB, hc⟩
      · exact .inr hp
    · iexact Hst'
  | @mutBorrow Ω₀ _ ℓ₀ v' vs₀ u₀ σ₀ τ₀ p₀ s₀ hfreshAnon hfreshSym _ _ hty _ _ ih =>
    intro S_sym uMap fracsEnv loanFracsEnv f_pool qTargets ls_pool retHVs hu hnn hshr hfor hlen
    cases hfor with
    | cons hhd htl =>
      rename_i hv retHVs'
      rw [List.flatMap_cons, activeBorrowMutTys, List.singleton_append]
      dsimp only [absMutBorrowOutputs]
      iintro Hst ⟨⟨%v_out_llbc, Hmut, %hpl_ty⟩, Hout⟩
      rw [hty] at hpl_ty
      ihave Hst₁ : LLBC.Iris.LUpd γt M iprop(∃ uMap₁ fracsEnv₁ loanFracsEnv₁,
          OwnStateWith γt M L S S_sym uMap₁ bMap fracsEnv₁ loanFracsEnv₁ fracsAbsReq fracsAbsOut
            f_pool qTargets ls_pool L_ext S_ext (Ω₀.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))) ρ_out) $$ [Hst Hmut]
      · iapply (OwnStateWith.insert_mut_borrow_sym hu hfreshAnon hhd.2 hhd.1 hpl_ty) $$ Hst
        iexact Hmut
      imod Hst₁ with ⟨%uMap₁, %fracsEnv₁, %loanFracsEnv₁, Hst₁⟩
      ihave Hres : LLBC.Iris.LUpd γt M iprop(∃ S_sym' uMap' fracsEnv' loanFracsEnv' f_pool' ls_pool',
          ⌜(∀ p ∈ p₀, ∃ hv, ρ_out.vars.lookup? (.sym p.2.1) = some hv ∧
              DataValHasTy hv (eraseTyData p.2.2)) ∧
            (∀ s, (¬ (Ω₀.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))).FreshSym s ∨ ∃ p ∈ projs, p.symId = s) →
              S_sym' s = S_sym s)⌝ ∗
          OwnStateWith γt M L S S_sym' uMap' bMap fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
            f_pool' qTargets ls_pool' L_ext S_ext _ ρ_out) $$ [Hst₁ Hout]
      · iapply (ih (fun ℓ => (hu ℓ).of_set_zero_general _ rfl) (fun z hz => hnn z (.tail _ hz))
          hshr htl (by simpa [activeBorrowMutTys] using hlen)) $$ Hst₁
        iexact Hout
      imod Hres with ⟨%S_sym', %uMap', %fracsEnv', %loanFracsEnv', %f_pool', %ls_pool', ⟨%hsym', %hS_keep⟩, Hst'⟩
      iapply LLBC.Iris.LUpd_intro
      iexists S_sym', uMap', fracsEnv', loanFracsEnv', f_pool', ls_pool'
      isplitl []
      · ipureintro
        refine ⟨fun p hp => ?_, fun s hs => hS_keep s ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hmem
          · exact ⟨hv, hhd.1, hpl_ty.valHasType⟩
          · exact hsym' p hmem
        · rcases hs with hnf | hp
          · left; intro hf; apply hnf; intro hc; apply hf
            rcases hc with ⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩
            · by_cases heq : id = .unnamed u₀
              · subst heq; rw [hfreshAnon] at hg; cases hg
              · exact .inl ⟨id, w, by rwa [State.set_ne _ _ heq], hc⟩
            · exact .inr ⟨B, by simpa using hB, hc⟩
          · exact .inr hp
      · iexact Hst'

private theorem absProjShrInputs_emp_of_noProjLoans {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, p.isProjLoans = Bool.false) →
      (emp : IProp GF) ⊢ absProjShrInputs γt S_sym ps
  | [], _ => .rfl
  | .projBorrows _ _ _ :: ps, h | .pendingProjLoans _ _ _ :: ps, h
  | .pendingProjBorrows _ _ _ :: ps, h =>
    absProjShrInputs_emp_of_noProjLoans (ps := ps) (fun p hp => h p (.tail _ hp))
  | .projLoans _ _ _ :: _, h => by
    have hf := h _ (.head _)
    simp [AbsProj.isProjLoans] at hf

private theorem lookupSlotDataVal_zip_mid (preSlots sufSlots : List (SlotKey × DataTy))
    (k : SlotKey) (dty : DataTy) (preHVs sufHVs : List DataVal) (dv : DataVal)
    (hnd : (preSlots ++ (k, dty) :: sufSlots).Nodup)
    (hlen_pre : preSlots.length = preHVs.length) :
    lookupSlotDataVal ((preSlots ++ (k, dty) :: sufSlots).zip (preHVs ++ dv :: sufHVs)) (k, dty) = dv := by
  have hnot : (k, dty) ∉ preSlots := fun hm =>
    (List.nodup_append.mp hnd).2.2 (k, dty) hm (k, dty) (.head _) rfl
  have hzip : (preSlots ++ (k, dty) :: sufSlots).zip (preHVs ++ dv :: sufHVs) =
      preSlots.zip preHVs ++ ((k, dty), dv) :: sufSlots.zip sufHVs := by
    rw [List.zip_append hlen_pre, List.zip_cons_cons]
  have hnone : (preSlots.zip preHVs).findSome?
      (fun (q, d) => if q == (k, dty) then some d else none) = none := by
    rw [List.findSome?_eq_none_iff]
    rintro ⟨q, d⟩ hmem
    have hq_in : q ∈ preSlots := (List.of_mem_zip hmem).1
    have hne : q ≠ (k, dty) := fun he => hnot (he ▸ hq_in)
    simp [hne]
  simp only [lookupSlotDataVal, hzip, List.findSome?_append, hnone, Option.none_or,
    List.findSome?_cons, beq_self_eq_true, ↓reduceIte]

private theorem OwnStateWith.updateAbsProjs_setBack {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {A : RegionAbs} {projs' : List AbsProj}
    {back' : BackClosure Eff}
    (hmem : A ∈ Ω.abs)
    (hp_some : ∀ p ∈ projs', (S_sym p.symId).isSome = Bool.true) :
    let ρ' := ρ.setBack A.absId back'
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool (fun _ => none) S_ext Ω ρ -∗
      (OwnAbsEntry γt M L S S_sym ρ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A -∗
        OwnAbsEntry γt M L S S_sym ρ' (fracsAbsReq A.absId) (fracsAbsOut A.absId)
          { A with projs := projs' }) -∗
      OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool (fun _ => none) S_ext (Ω.updateAbsProjs A.absId projs') ρ' := by
  intro ρ'
  unfold OwnStateWith
  iintro ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_env, %hshr_abs,
      %hqt, %hS, %hval, %hagree, _, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩ Hstep
  icases (OwnAbsList.focus_abs hnd hmem).mp $$ Habs with ⟨HA, Habs_rem⟩
  ihave HA' := Hstep $$ HA
  have hmap_id : (Ω.updateAbsProjs A.absId projs').abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
    dsimp only [State.updateAbsProjs]; rw [List.map_map]
    refine List.map_congr_left fun B _ => by by_cases h : B.absId = A.absId <;> simp [h]
  have hnd' : ((Ω.updateAbsProjs A.absId projs').abs.map RegionAbs.absId).Nodup := hmap_id ▸ hnd
  have hsb_eq : stateValSymBs (Ω.updateAbsProjs A.absId projs') = stateValSymBs Ω :=
    stateValSymBs_updateAbsProjs Ω A.absId projs'
  have hcbr_eq : ∀ ℓ, (Ω.updateAbsProjs A.absId projs').containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
    intro ℓ; simp only [State.containsBorrowShrRes, State.updateAbsProjs, RegionAbs.containsBorrowShrRes]
    constructor <;> rintro (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB; exact .inr ⟨B₀, hB₀, by split at hc <;> exact hc⟩
    · exact .inl h
    · exact .inr ⟨_, List.mem_map_of_mem hB, by split <;> exact hc⟩
  have hcls_eq : ∀ ℓ, (Ω.updateAbsProjs A.absId projs').containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := by
    intro ℓ; simp only [State.containsLoanShr, State.updateAbsProjs, RegionAbs.containsLoanShr]
    constructor <;> rintro (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB; exact .inr ⟨B₀, hB₀, by split at hc <;> exact hc⟩
    · exact .inl h
    · exact .inr ⟨_, List.mem_map_of_mem hB, by split <;> exact hc⟩
  have hfind_eq' : ∀ ℓ, (Ω.updateAbsProjs A.absId projs').findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
    intro ℓ; dsimp only [State.findSharedLoanVal?, State.updateAbsProjs]
    congr 1; simp only [List.findSome?_map]; funext _
    apply congrArg (fun fn => List.findSome? fn Ω.abs)
    funext B; dsimp only [Function.comp_apply]; split <;> rfl
  have hfold_eq : foldAbsFrac (Ω.updateAbsProjs A.absId projs').abs fracsAbsOut = foldAbsFrac Ω.abs fracsAbsOut := by
    dsimp only [foldAbsFrac, State.updateAbsProjs]; rw [List.foldr_map]
    congr 1; funext B; split <;> simp
  isplitl []
  · ipureintro
    refine ⟨hnd', hsb_eq ▸ hsb_nd, fun σ hm => hsb_some σ (hsb_eq ▸ hm),
      fun B hB p hp => ?_,
      hls, hcov, fun ℓ hc => hpool_res ℓ ((hcls_eq ℓ).mp hc),
      fun ℓ h => by rw [hfold_eq]; exact hshr_env ℓ h,
      fun ℓ B hB hc => ?_,
      fun ℓ q hq => by
        rw [hfold_eq]
        exact ⟨(hcbr_eq ℓ).mpr (hqt ℓ q hq).1, fun hc => (hqt ℓ q hq).2.1 ((hcls_eq ℓ).mp hc), (hqt ℓ q hq).2.2⟩,
      fun ℓ hs => by rw [hfold_eq] at hs; exact hS ℓ hs,
      fun ℓ v_shr hf => hval ℓ v_shr ((hfind_eq' ℓ).symm.trans hf),
      hagree.congr_state (fun ℓ _ _ => hfind_eq' ℓ) (fun ℓ _ => hfind_eq' ℓ),
      (fun _ _ h => by cases h),
      hS_ext⟩
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      split at hp
      · exact hp_some p hp
      · exact hproj_some B₀ hB₀ p hp
    · rw [hfold_eq]; obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases heq : B₀.absId = A.absId
      · simp only [beq_iff_eq.mpr heq, ↓reduceIte] at hc ⊢; exact hshr_abs ℓ B₀ hB₀ hc
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hc ⊢; exact hshr_abs ℓ B₀ hB₀ hc
  dsimp only [State.updateAbsProjs]
  isplitl [Henv]
  · dsimp only [ρ', SemEnv.setBack]; iexact Henv
  isplitl [Habs_rem HA']
  · iapply (OwnAbsList.updateAbsProjs hnd hmem).mpr
    isplitl [HA']; · iexact HA'
    · iapply (OwnAbsList.congr_env fun B hB => by
        have hne : B.absId ≠ A.absId := bne_iff_ne.mp (List.mem_filter.mp hB).2
        simp [ρ', SemEnv.getBack_setBack, hne]) $$ Habs_rem
  isplitl [Hpool]; · iexact Hpool
  · have hsb_eq' : stateValSymBs { Ω with
        abs := Ω.abs.map (fun B => if B.absId == A.absId then { B with projs := projs' } else B) } =
        stateValSymBs Ω := hsb_eq
    rw [hsb_eq']; iexact Hsb

private theorem updateAbsProjs_abs_map_absId (Ω : State) (ancId : AbsId) (projs' : List AbsProj) :
    (Ω.updateAbsProjs ancId projs').abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  simp only [State.updateAbsProjs, List.map_map]
  congr 1; funext A; dsimp only [Function.comp_def]
  by_cases h : A.absId == ancId <;> simp [h]

private theorem filterMap_projLoansSlotData?_map_rename (σ_old σ_new : SymId) :
    ∀ ps : List AbsProj,
      (ps.map (fun (p : AbsProj) => match p with
        | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
        | p => p)).filterMap AbsProj.projLoansSlotData? =
      (ps.filterMap AbsProj.projLoansSlotData?).map (fun (x : SlotKey × DataTy) =>
        (match x.1 with
         | .symProj s R => .symProj (if s == σ_old then σ_new else s) R
         | k' => k', x.2))
  | [] => rfl
  | q :: qs => by
    have ih := filterMap_projLoansSlotData?_map_rename σ_old σ_new qs
    cases q with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [List.map_cons, List.filterMap_cons, AbsProj.projLoansSlotData?]
      exact ih
    | projLoans σ' τ' R' =>
      by_cases hso : σ' = σ_old
      · cases hso
        simp only [List.map_cons, beq_self_eq_true, ↓reduceIte, List.filterMap_cons,
          AbsProj.projLoansSlotData?]
        cases hgb : giveBackDataTy? R' τ'
        · simp only [Option.map_none]; exact ih
        · simp only [Option.map_some, List.map_cons, beq_self_eq_true, ↓reduceIte]
          exact congrArg (_ :: ·) ih
      · simp only [List.map_cons, beq_false_of_ne hso, Bool.false_eq_true, ↓reduceIte,
          List.filterMap_cons, AbsProj.projLoansSlotData?]
        cases hgb : giveBackDataTy? R' τ'
        · simp only [Option.map_none]; exact ih
        · simp only [Option.map_some, List.map_cons, beq_false_of_ne hso, Bool.false_eq_true, ↓reduceIte]
          exact congrArg (_ :: ·) ih

private theorem inSlotData_nodup_rename (A_anc : RegionAbs) (σ_old σ_new : SymId)
    (hin0 : A_anc.inSlotData.Nodup)
    (hno_σ_new : ∀ p ∈ A_anc.projs, p.isProjLoans = Bool.true → p.symId ≠ σ_new) :
    ({ A_anc with
        projs := A_anc.projs.map (fun (p : AbsProj) => match p with
          | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
          | p => p) }).inSlotData.Nodup := by
  simp only [RegionAbs.inSlotData, RegionAbs.projLoansData] at hin0 ⊢
  let f : SlotKey × DataTy → SlotKey × DataTy := fun x =>
    (match x.1 with
     | .symProj s R => .symProj (if s == σ_old then σ_new else s) R
     | k' => k', x.2)
  have hin_map := filterMap_projLoansSlotData?_map_rename σ_old σ_new A_anc.projs
  have hmap_all : (A_anc.loansMutData.map (fun x => (SlotKey.loan x.1, x.2)) ++
        A_anc.projs.filterMap AbsProj.projLoansSlotData?).map f =
      A_anc.loansMutData.map (fun x => (SlotKey.loan x.1, x.2)) ++
        (A_anc.projs.map (fun (p : AbsProj) => match p with
          | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
          | p => p)).filterMap AbsProj.projLoansSlotData? := by
    rw [hin_map, List.map_append]; congr 1
    rw [List.map_map]; exact List.map_congr_left fun x _ => rfl
  have nodup_map_on : ∀ {α β : Type} {f : α → β} {l : List α},
      l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
    intro α β f l hnd hinj
    induction l with
    | nil => exact .nil
    | cons a l ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2 fun x hx y hy => hinj x (.tail _ hx) y (.tail _ hy)⟩
      obtain ⟨y, hy, heqf⟩ := List.mem_map.mp hm
      exact hnd.1 ((hinj a (.head _) y (.tail _ hy) heqf.symm) ▸ hy)
  have hnd_f : ((A_anc.loansMutData.map (fun x => (SlotKey.loan x.1, x.2)) ++
        A_anc.projs.filterMap AbsProj.projLoansSlotData?).map f).Nodup := by
    refine nodup_map_on hin0 fun ⟨k₁, d₁⟩ hp ⟨k₂, d₂⟩ hq heqf => ?_
    have hnd_n : ∀ (s : SymId) (R : List RegionVar) (d : DataTy),
        (SlotKey.symProj s R, d) ∈ A_anc.loansMutData.map (fun x => (SlotKey.loan x.1, x.2)) ++
          A_anc.projs.filterMap AbsProj.projLoansSlotData? →
        s ≠ σ_new := by
      intro s R d hm hes
      simp only [List.mem_append, List.mem_map, List.mem_filterMap] at hm
      rcases hm with ⟨_, _, hc⟩ | ⟨p', hp', hfl⟩
      · cases hc
      · cases p' with
        | projLoans s' t' R' =>
          simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hfl
          obtain ⟨_, _, heqp⟩ := hfl; cases heqp
          exact hno_σ_new _ hp' rfl hes
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp [AbsProj.projLoansSlotData?] at hfl
    dsimp only [f] at heqf
    cases k₁ <;> cases k₂ <;> simp only [Prod.mk.injEq] at heqf <;> try (cases heqf.1; done)
    · cases heqf.1; cases heqf.2; rfl
    · rename_i s₁ R₁ s₂ R₂
      cases heqf.2
      have hproj_eq := SlotKey.symProj.inj heqf.1
      have hReq := hproj_eq.2
      have hseq : s₁ = s₂ := by
        have hs := hproj_eq.1
        by_cases h1 : s₁ = σ_old <;> by_cases h2 : s₂ = σ_old
        · exact h1.trans h2.symm
        · simp only [h1, beq_self_eq_true, ↓reduceIte, beq_false_of_ne h2, Bool.false_eq_true] at hs
          exact False.elim (hnd_n s₂ R₂ d₁ hq hs.symm)
        · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, h2, beq_self_eq_true] at hs
          exact False.elim (hnd_n s₁ R₁ d₁ hp hs)
        · simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at hs
          exact hs
      subst hseq; subst hReq; rfl
    · cases heqf.1; cases heqf.2; rfl
    · cases heqf.1; cases heqf.2; rfl
  rw [hmap_all] at hnd_f
  exact hnd_f

private theorem inSlotData_nodup_remove (A_anc : RegionAbs)
    (pre suf : List AbsProj) (σ : SymId) (τ' : Ty) (R' : List RegionVar)
    (hprojs : A_anc.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (hin0 : A_anc.inSlotData.Nodup) :
    ({ A_anc with projs := pre ++ suf }).inSlotData.Nodup := by
  simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, RegionAbs.loansMutData, hprojs,
    List.filterMap_append, List.filterMap_cons, AbsProj.projLoansSlotData?] at hin0 ⊢
  cases hgb : giveBackDataTy? R' τ' with
  | none =>
    simp only [hgb, Option.map_none, List.filterMap_nil, List.append_nil] at hin0
    exact hin0
  | some dty =>
    simp only [hgb, Option.map_some, List.filterMap_nil] at hin0
    have hsub : (A_anc.vals.flatMap Val.activeLoansMutData |>.map (fun x => (SlotKey.loan x.1, x.2)) |>.append
        (pre.filterMap AbsProj.projLoansSlotData? ++ suf.filterMap AbsProj.projLoansSlotData?)).Sublist
        (A_anc.vals.flatMap Val.activeLoansMutData |>.map (fun x => (SlotKey.loan x.1, x.2)) |>.append
          (pre.filterMap AbsProj.projLoansSlotData? ++ [(SlotKey.symProj σ R', dty)] ++
            suf.filterMap AbsProj.projLoansSlotData?)) := by
      refine List.Sublist.append (.refl _) ?_
      rw [List.append_assoc]
      exact List.Sublist.append (.refl _) (by simp)
    simpa [RegionAbs.loansMutData] using hsub.nodup hin0

private theorem releaseAbsProjs_loop {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan} {S_ext : ShrCtx}
    {outTable : List ((SlotKey × DataTy) × DataVal)}
    {Ω_cur Ω_fin : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrelP : ReleaseAbsProjsI Ω_cur ps Ω_fin links) :
    ∀ {ρ_cur ρ_fin : SemEnv Eff} {prefSlots : List (SlotKey × DataTy)}
      {prefHVs remMutHVs : List DataVal},
      Ω_cur.AllUniqueAbs →
      (∀ B ∈ Ω_cur.abs, B.inSlotData.Nodup) →
      (∀ p ∈ ps, p.isProjLoans = Bool.false) →
      outTable = (prefSlots ++ ps.filterMap AbsProj.projBorrowsSlotData?).zip (prefHVs ++ remMutHVs) →
      (prefSlots ++ ps.filterMap AbsProj.projBorrowsSlotData?).Nodup →
      prefSlots.length = prefHVs.length →
      remMutHVs.length = (ps.filterMap AbsProj.projBorrowsSlotData?).length →
      applyProjLinksITree outTable links ρ_cur = some ρ_fin →
      OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool (fun _ => none) S_ext Ω_cur ρ_cur -∗
      absProjShrOutputs γt S_sym ps -∗
      absProjMutOutputs γt S_sym ps remMutHVs -∗
      OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool (fun _ => none) S_ext Ω_fin ρ_fin := by
  induction hrelP with
  | nil _ =>
    intro ρ_cur ρ_fin prefSlots prefHVs remMutHVs _ _ _ _ _ _ _ happly
    simp only [applyProjLinksITree, Option.some.injEq] at happly
    subst happly
    iintro Hst _ _
    iexact Hst
  | @projBorrows Ω₀ _ σ τ τ' R R' ps_tail ancId A_anc pre suf dty _ hanc _ hprojs huniqSlot _ hmask hnr hdtyChild hdtyAnc hrest ih =>
    intro ρ_cur ρ_fin prefSlots prefHVs remMutHVs hall hin_nd hnoLoans hout_eq hnd_slots hlen_pre hlen_rem happly
    cases remMutHVs with
    | nil => simp [AbsProj.projBorrowsSlotData?, hdtyChild] at hlen_rem
    | cons dv_child remMutHVs_tail =>
      have hmem_anc : A_anc ∈ Ω₀.abs := List.mem_of_find?_eq_some hanc
      have hAid : A_anc.absId = ancId := eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == ancId) hanc)
      cases hback_anc : ρ_cur.getBack ancId with
      | none => simp [applyProjLinksITree, hback_anc] at happly
      | some backAnc =>
        dsimp only [applyProjLinksITree] at happly
        rw [hback_anc] at happly
        have hout_slots_eq : (AbsProj.projBorrows σ τ R :: ps_tail).filterMap AbsProj.projBorrowsSlotData? =
            (.symProj σ R, dty) :: ps_tail.filterMap AbsProj.projBorrowsSlotData? := by
          simp [AbsProj.projBorrowsSlotData?, hdtyChild]
        have hdv_lookup : lookupSlotDataVal outTable (.symProj σ R, dty) = dv_child := by
          rw [hout_eq, hout_slots_eq]
          exact lookupSlotDataVal_zip_mid prefSlots _ (.symProj σ R) dty prefHVs remMutHVs_tail dv_child
            (hout_slots_eq ▸ hnd_slots) hlen_pre
        dsimp only at happly
        rw [hdv_lookup] at happly
        have hnd_anc' : ({ A_anc with projs := pre ++ suf }).inSlotData.Nodup :=
          inSlotData_nodup_remove A_anc pre suf σ τ' R' hprojs (hin_nd A_anc hmem_anc)
        have hall₁ : (Ω₀.updateAbsProjs ancId (pre ++ suf)).AllUniqueAbs := by
          unfold State.AllUniqueAbs; rw [updateAbsProjs_abs_map_absId]; exact hall
        have hin_nd₁ : ∀ B ∈ (Ω₀.updateAbsProjs ancId (pre ++ suf)).abs, B.inSlotData.Nodup := by
          intro B hB
          obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
          by_cases hBeq : B₀.absId = ancId
          · have hBA : B₀ = A_anc := abs_eq_of_nodup_absId hall hB₀ hmem_anc (hBeq.trans hAid.symm)
            subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte]; exact hnd_anc'
          · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte]; exact hin_nd B₀ hB₀
        let link : ProjReleaseLink :=
          { ancId := ancId
            inSlotsBefore := A_anc.inSlotData
            inSlotsAfter := ({ A_anc with projs := pre ++ suf }).inSlotData
            ancSlot := .symProj σ R'
            dty := dty
            childSlot := .symProj σ R }
        let ρ_next := ρ_cur.setBack ancId (wrapBackSlot link dv_child backAnc)
        dsimp only [absProjShrOutputs, absProjMutOutputs]
        rw [hdtyChild]
        dsimp only
        iintro Hst ⟨Hrs_atom, Hpsh_tl⟩ ⟨Hrm_atom, Hpmut_tl⟩
        icases OwnStateWith.extract_pure $$ Hst with ⟨⟨_, _, _, %hproj_dom, _⟩, Hst⟩
        have hp_some : ∀ p ∈ pre ++ suf, (S_sym p.symId).isSome = Bool.true := by
          intro p hp
          refine hproj_dom A_anc hmem_anc p ?_
          rw [hprojs]; simp only [List.mem_append] at hp ⊢
          rcases hp with h1 | h2
          · exact .inl (.inl h1)
          · exact .inr h2
        ihave Hst₁ : OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool qTargets ls_pool (fun _ => none) S_ext (Ω₀.updateAbsProjs A_anc.absId (pre ++ suf))
            (ρ_cur.setBack A_anc.absId (wrapBackSlot link dv_child backAnc)) $$
            [Hst Hrs_atom Hrm_atom]
        · iapply (OwnStateWith.updateAbsProjs_setBack (back' := wrapBackSlot link dv_child backAnc) hmem_anc hp_some) $$ Hst
          iintro HA
          have hres_shr : projShrAtom (GF := GF) γt S_sym σ τ R ⊢ projShrAtom γt S_sym σ τ' R' := by
            dsimp only [projShrAtom]
            cases S_sym σ with
            | none => exact .rfl
            | some r => exact (ProjResShr_eq_of_projMaskMatch hmask).mp
          have hres_mut : projMutAtom (GF := GF) γt S_sym σ τ R dv_child ⊢ projMutAtom γt S_sym σ τ' R' dv_child := by
            dsimp only [projMutAtom]
            cases S_sym σ with
            | none => exact .rfl
            | some r => exact (ProjResMut_eq_of_projMaskMatch hmask hnr).mp
          have hback_new : (ρ_cur.setBack A_anc.absId (wrapBackSlot link dv_child backAnc)).getBack A_anc.absId =
              some (wrapBackSlot link dv_child backAnc) := by
            simp [SemEnv.getBack_setBack]
          iapply (OwnAbsEntry.releaseProj' (link := link) hprojs hdtyAnc rfl rfl rfl rfl huniqSlot hnd_anc'
            hres_shr hres_mut (hAid ▸ hback_anc) hback_new) $$ Hrs_atom Hrm_atom HA
        irevert Hst₁; rw [hAid]; iintro Hst₁
        have hout_eq' : outTable = ((prefSlots ++ [(SlotKey.symProj σ R, dty)]) ++
            ps_tail.filterMap AbsProj.projBorrowsSlotData?).zip ((prefHVs ++ [dv_child]) ++ remMutHVs_tail) := by
          simpa [hout_slots_eq, List.append_assoc] using hout_eq
        have hnd_slots' : ((prefSlots ++ [(SlotKey.symProj σ R, dty)]) ++
            ps_tail.filterMap AbsProj.projBorrowsSlotData?).Nodup := by
          simpa [hout_slots_eq, List.append_assoc] using hnd_slots
        have hlen_pre' : (prefSlots ++ [(SlotKey.symProj σ R, dty)]).length = (prefHVs ++ [dv_child]).length := by
          simp [hlen_pre]
        have hlen_rem' : remMutHVs_tail.length = (ps_tail.filterMap AbsProj.projBorrowsSlotData?).length := by
          simpa [hout_slots_eq] using hlen_rem
        iapply (ih hall₁ hin_nd₁
          (fun p hp => hnoLoans p (.tail _ hp))
          hout_eq' hnd_slots' hlen_pre' hlen_rem' happly) $$ Hst₁ Hpsh_tl Hpmut_tl
  | @projBorrowsEmpty Ω₀ _ σ τ τ' R R' ps_tail ancId A_anc pre suf _ hanc _ hprojs huniqSlot _ hmask hnr hdtyChild hdtyAnc hrest ih =>
    intro ρ_cur ρ_fin prefSlots prefHVs remMutHVs hall hin_nd hnoLoans hout_eq hnd_slots hlen_pre hlen_rem happly
    have hmem_anc : A_anc ∈ Ω₀.abs := List.mem_of_find?_eq_some hanc
    have hAid : A_anc.absId = ancId := eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == ancId) hanc)
    have hall₁ : (Ω₀.updateAbsProjs ancId (pre ++ suf)).AllUniqueAbs := by
      unfold State.AllUniqueAbs; rw [updateAbsProjs_abs_map_absId]; exact hall
    have hin_nd₁ : ∀ B ∈ (Ω₀.updateAbsProjs ancId (pre ++ suf)).abs, B.inSlotData.Nodup := by
      intro B hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = ancId
      · have hBA : B₀ = A_anc := abs_eq_of_nodup_absId hall hB₀ hmem_anc (hBeq.trans hAid.symm)
        subst B₀; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte]
        exact inSlotData_nodup_remove A_anc pre suf σ τ' R' hprojs (hin_nd A_anc hmem_anc)
      · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte]; exact hin_nd B₀ hB₀
    have hout_slots_eq : (AbsProj.projBorrows σ τ R :: ps_tail).filterMap AbsProj.projBorrowsSlotData? =
        ps_tail.filterMap AbsProj.projBorrowsSlotData? := by
      simp [AbsProj.projBorrowsSlotData?, hdtyChild]
    dsimp only [absProjShrOutputs, absProjMutOutputs]
    rw [hdtyChild]
    dsimp only
    iintro Hst ⟨Hrs_atom, Hpsh_tl⟩ Hpmut_tl
    icases OwnStateWith.extract_pure $$ Hst with ⟨⟨_, _, _, %hproj_dom, _⟩, Hst⟩
    have hp_some : ∀ p ∈ pre ++ suf, (S_sym p.symId).isSome = Bool.true := by
      intro p hp
      refine hproj_dom A_anc hmem_anc p ?_
      rw [hprojs]; simp only [List.mem_append] at hp ⊢
      rcases hp with h1 | h2
      · exact .inl (.inl h1)
      · exact .inr h2
    icases (OwnStateWith.updateAbsProjs (S_ext := S_ext) (L_ext := fun _ => none) hmem_anc) $$ Hst with
      ⟨HA, Hclose_upd⟩
    ihave HA' : OwnAbsEntry (GF := GF) γt M L S S_sym ρ_cur (fracsAbsReq A_anc.absId) (fracsAbsOut A_anc.absId)
        { A_anc with projs := pre ++ suf } $$ [HA Hrs_atom]
    · have hres_shr : projShrAtom (GF := GF) γt S_sym σ τ R ⊢ projShrAtom γt S_sym σ τ' R' := by
        dsimp only [projShrAtom]
        cases S_sym σ with
        | none => exact .rfl
        | some r => exact (ProjResShr_eq_of_projMaskMatch hmask).mp
      iapply (OwnAbsEntry.releaseProjEmpty hprojs hdtyAnc hres_shr) $$ Hrs_atom HA
    ihave Hst₁ := Hclose_upd $$ %(pre ++ suf) %⟨hp_some, fun _ _ h => by cases h⟩ HA'
    irevert Hst₁; rw [hAid]; iintro Hst₁
    iapply (ih hall₁ hin_nd₁
      (fun p hp => hnoLoans p (.tail _ hp))
      (hout_slots_eq ▸ hout_eq) (hout_slots_eq ▸ hnd_slots) hlen_pre
      (hout_slots_eq ▸ hlen_rem) happly) $$ Hst₁ Hpsh_tl Hpmut_tl

private theorem forall₂_and {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h₁ : List.Forall₂ R xs ys) (h₂ : List.Forall₂ S xs ys) :
    List.Forall₂ (fun a b => R a b ∧ S a b) xs ys := by
  induction h₁ with
  | nil => cases h₂; exact .nil
  | cons ha htl ih => cases h₂ with | cons hb htl₂ => exact .cons ⟨ha, hb⟩ (ih htl₂)

private theorem forall₂_map_left' {α β γ : Type} {f : α → β} {R : β → γ → Prop}
    {l : List α} {ys : List γ} (h : List.Forall₂ R (l.map f) ys) :
    List.Forall₂ (fun a c => R (f a) c) l ys := by
  induction l generalizing ys with
  | nil => cases h; exact .nil
  | cons a l ih => cases h with | cons ha hl => exact .cons ha (ih hl)

private theorem forall₂_mem_imp {α β : Type} {l₁ : List α} {l₂ : List β}
    {R S : α → β → Prop} (h : List.Forall₂ R l₁ l₂)
    (himp : ∀ a ∈ l₁, ∀ b, R a b → S a b) : List.Forall₂ S l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | @cons a b l₁' l₂' ha _ ih =>
    exact .cons (himp a (.head _) b ha) (ih fun a' ha' => himp a' (.tail _ ha'))

private theorem ReleaseAbsValsI.mem_shrPairs_of_containsBorrowShrRes
    {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {z : Val} {ℓ : Loan}
    (hrel : ReleaseAbsValsI Ω vs Ω' pairs shrPairs)
    (hz : z ∈ vs) (hcz : z.containsBorrowShrRes ℓ = Bool.true) :
    ∃ u₀ τ₀, (u₀, ℓ, τ₀) ∈ shrPairs := by
  have hnb : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → w.containsBorrowShrRes ℓ = Bool.false := by
    intro w hw; induction w <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsBorrowShrRes]
  induction hrel with
  | nil _ => nomatch hz
  | plain hnl _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · rw [hnb _ hnl] at hcz; cases hcz
    · exact ih htl
  | @sharedBorrow _ _ ℓ₀ τ₀ _ u₀ _ _ _ _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hcz
      subst hcz; exact ⟨u₀, τ₀, .head _⟩
    · obtain ⟨u₁, τ₁, hm⟩ := ih htl; exact ⟨u₁, τ₁, .tail _ hm⟩
  | @mutBorrow _ _ _ v' _ _ _ _ _ _ _ _ _ _ _ hpl _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · dsimp only [Val.containsBorrowShrRes] at hcz
      rw [hnb _ (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hpl)] at hcz; cases hcz
    · exact ih htl

private theorem ReleaseAbsValsI.containsLoan_imp
    {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {z : Val} {ℓ : Loan}
    (hrel : ReleaseAbsValsI Ω vs Ω' pairs shrPairs)
    (hz : z ∈ vs) (hcz : z.containsLoan ℓ = Bool.true) :
    z.containsBorrowShrRes ℓ = Bool.true ∨ z.containsBorrowMut ℓ = Bool.true := by
  have hnb : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → w.containsLoan ℓ = Bool.false := by
    intro w hw; induction w <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoan]
  induction hrel with
  | nil _ => nomatch hz
  | plain hnl _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · rw [hnb _ hnl] at hcz; cases hcz
    · exact ih htl
  | sharedBorrow _ _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · simp only [Val.containsLoan, beq_iff_eq] at hcz
      subst hcz; exact Or.inl (by simp [Val.containsBorrowShrRes])
    · exact ih htl
  | mutBorrow _ _ _ _ _ hpl _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · simp only [Val.containsLoan, hnb _ (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hpl),
        Bool.or_false, beq_iff_eq] at hcz
      subst hcz; exact Or.inr (by simp [Val.containsBorrowMut])
    · exact ih htl

private theorem ReleaseAbsValsI.containsLoan_of_containsBorrowMut
    {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {z : Val} {ℓ : Loan}
    (hrel : ReleaseAbsValsI Ω vs Ω' pairs shrPairs)
    (hz : z ∈ vs) (hcz : z.containsBorrowMut ℓ = Bool.true) :
    Ω'.containsLoan ℓ := by
  have hnb : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → w.containsBorrowMut ℓ = Bool.false := by
    intro w hw; induction w <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsBorrowMut]
  induction hrel with
  | nil _ => nomatch hz
  | plain hnl _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · rw [hnb _ hnl] at hcz; cases hcz
    · exact ih htl
  | sharedBorrow _ _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · simp [Val.containsBorrowMut] at hcz
    · exact ih htl
  | @mutBorrow Ω₀ _ ℓ₀ v' _ u₀ σ₀ τ₀ _ _ _ _ hrest _ _ hpl _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · simp only [Val.containsBorrowMut, hnb _ (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hpl),
        Bool.or_false, beq_iff_eq] at hcz
      subst hcz
      have hlook₁ : (Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.sym σ₀ τ₀))) (.unnamed u₀) =
          some (.borrowMut ℓ (.sym σ₀ τ₀)) := by simp [State.set_apply]
      exact Or.inl ⟨.unnamed u₀, .borrowMut ℓ (.sym σ₀ τ₀),
        ReleaseAbsValsI.unnamed_preserved hrest hlook₁, by simp [Val.containsLoan]⟩
    · exact ih htl

private theorem ReleaseAbsValsI.containsLoan_mono
    {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {ℓ : Loan}
    (hrel : ReleaseAbsValsI Ω vs Ω' pairs shrPairs)
    (hcl : Ω.containsLoan ℓ) : Ω'.containsLoan ℓ := by
  rcases hcl with ⟨id, v, hid, hvs⟩ | ⟨B, hB, hBs⟩
  · cases id with
    | var x => exact Or.inl ⟨.var x, v, (ReleaseAbsValsI.var_eq hrel x).symm ▸ hid, hvs⟩
    | unnamed u => exact Or.inl ⟨.unnamed u, v, ReleaseAbsValsI.unnamed_preserved hrel hid, hvs⟩
  · exact Or.inr ⟨B, (ReleaseAbsValsI.abs_eq hrel).symm ▸ hB, hBs⟩

private theorem OwnStateWith.weaken_L_ext {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool qTargets : FracMap}
    {ls_pool : List Loan} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool (fun _ => none) S_ext Ω ρ := by
  unfold OwnStateWith
  iintro ⟨⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7, %h8, %h9, %h10, %h11, %h12, %h13, _, %h15⟩, Henv, Habs, Hpool, Hsb⟩
  isplitl []; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, (fun _ _ h => by cases h), h15⟩
  iframe Henv Habs Hpool Hsb

private theorem OwnStateWith.restore_L_ext {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool qTargets : FracMap}
    {ls_pool : List Loan} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff}
    (hL_ext : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool (fun _ => none) S_ext Ω ρ ⊢
      OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateWith
  iintro ⟨⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7, %h8, %h9, %h10, %h11, %h12, %h13, _, %h15⟩, Henv, Habs, Hpool, Hsb⟩
  isplitl []; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hL_ext, h15⟩
  iframe Henv Habs Hpool Hsb

private theorem bindEndAbsPairs_getBack {Eff : LeanDev.ITree.Effect} (outVals : List DataVal)
    (pairs : List (Unnamed × SymId × Ty)) (j : Nat) (ρ : SemEnv Eff) (a : AbsId) :
    (bindEndAbsPairs outVals pairs j ρ).getBack a = ρ.getBack a := by
  induction pairs generalizing j ρ with
  | nil => rfl
  | cons p rest ih => exact ih (j + 1) _

private theorem bindEndAbsPairs_lookup_ne {Eff : LeanDev.ITree.Effect} (outVals : List DataVal)
    (pairs : List (Unnamed × SymId × Ty)) (j : Nat) (ρ : SemEnv Eff) {x : VarKey}
    (hx : ∀ p ∈ pairs, x ≠ .sym p.2.1 ∧ x ≠ .anon p.1) :
    (bindEndAbsPairs outVals pairs j ρ).vars.lookup? x = ρ.vars.lookup? x := by
  induction pairs generalizing j ρ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, σ, τ⟩
    refine (ih (j + 1) _ fun q hq => hx q (.tail _ hq)).trans ?_
    simp [SemEnv.setVar, DataEnv.lookup?_set, (hx _ (.head _)).1, (hx _ (.head _)).2]

private theorem bindEndAbsPairs_forall₂ {Eff : LeanDev.ITree.Effect} (outVals : List DataVal)
    (pairs : List (Unnamed × SymId × Ty)) (j : Nat) (ρ : SemEnv Eff)
    (hnd_u : (pairs.map Prod.fst).Nodup) (hnd_sym : (pairs.map fun p => p.2.1).Nodup)
    (hlen : j + pairs.length ≤ outVals.length) :
    List.Forall₂ (fun p hv =>
      (bindEndAbsPairs outVals pairs j ρ).vars.lookup? (.sym p.2.1) = some hv ∧
      (bindEndAbsPairs outVals pairs j ρ).vars.lookup? (.anon p.1) = some hv)
      pairs ((outVals.drop j).take pairs.length) := by
  induction pairs generalizing j ρ with
  | nil => simp [bindEndAbsPairs]
  | cons p rest ih =>
    rcases p with ⟨u, σ, τ⟩
    simp only [List.length_cons, List.map_cons, List.nodup_cons, List.mem_map] at hnd_u hnd_sym hlen
    have hj : j < outVals.length := by omega
    have hsplit : (outVals.drop j).take (rest.length + 1) = outVals[j] :: (outVals.drop (j + 1)).take rest.length := by
      have hd : outVals.drop j = outVals[j] :: outVals.drop (j + 1) := List.drop_eq_getElem_cons hj
      rw [hd, List.take_succ_cons]
    dsimp only [List.length_cons]
    rw [hsplit]
    have hhead_dv : outVals[j]?.getD (defaultValOfDataTy (eraseTyData τ)) = outVals[j] := by simp [hj]
    refine .cons ⟨?_, ?_⟩ (ih (j + 1) _ hnd_u.2 hnd_sym.2 (by omega))
    · refine (bindEndAbsPairs_lookup_ne outVals rest (j + 1) _ fun q hq => ⟨fun he => ?_, (by cases ·)⟩).trans ?_
      · exact hnd_sym.1 ⟨q, hq, (VarKey.sym.inj he).symm⟩
      · simp [SemEnv.setVar, DataEnv.lookup?_set, hhead_dv]
    · refine (bindEndAbsPairs_lookup_ne outVals rest (j + 1) _ fun q hq => ⟨(by cases ·), fun he => ?_⟩).trans ?_
      · exact hnd_u.1 ⟨q, hq, (VarKey.anon.inj he).symm⟩
      · simp [SemEnv.setVar, DataEnv.lookup?_set, hhead_dv]

private theorem OwnAbsEntry.getBack_isSome {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {B : RegionAbs} :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out B ⊢
      ⌜(ρ.getBack B.absId).isSome = Bool.true⌝ ∗
      OwnAbsEntry γt M L S S_sym ρ q_req f_out B := by
  dsimp only [OwnAbsEntry]
  iintro ⟨Haddr, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hback, %hq⟩, Hraw, Hps, Hpm, Hinter⟩
  isplitl []; · ipureintro; simp [hback]
  isplitl [Haddr]; · iexact Haddr
  iexists v_back, rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; exact ⟨hback, hq⟩
  iframe Hraw Hps Hpm Hinter

private theorem OwnAbsList.getBack_isSome {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs} :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut abs ⊢
      ⌜∀ B ∈ abs, (ρ.getBack B.absId).isSome = Bool.true⌝ ∗
      OwnAbsList γt M L S S_sym ρ fracsReq fracsOut abs := by
  dsimp only [OwnAbsList]
  refine (BI.BigSepL.bigSepL_mono fun {_ B} _ => OwnAbsEntry.getBack_isSome).trans ?_
  refine BI.BigSepL.bigSepL_sep_eqv.1.trans (BI.sep_mono_left ?_)
  refine BI.BigSepL.bigSepL_pure_intro.trans (BI.pure_mono fun h B hB => ?_)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hB
  exact h i abs[i] (List.getElem?_eq_getElem hi)

private theorem OwnStateWith.extract_backs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜∀ B ∈ Ω.abs, (ρ.getBack B.absId).isSome = Bool.true⌝ ∗
      OwnStateWith γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateWith
  iintro ⟨%hp, Henv, Habs, Hpool, Hsb⟩
  icases OwnAbsList.getBack_isSome $$ Habs with ⟨%hb, Habs⟩
  isplitl []; · ipureintro; exact hb
  isplitl []; · ipureintro; exact hp
  iframe Henv Habs Hpool Hsb

private theorem vars_applyProjLinksITree {Eff : LeanDev.ITree.Effect}
    {outTable : List ((SlotKey × DataTy) × DataVal)}
    {links : List ProjReleaseLink} {ρ ρ' : SemEnv Eff}
    (h : applyProjLinksITree outTable links ρ = some ρ') :
    ρ'.vars = ρ.vars := by
  induction links generalizing ρ with
  | nil => simp only [applyProjLinksITree, Option.some.injEq] at h; subst h; rfl
  | cons link rest ih =>
    dsimp only [applyProjLinksITree] at h
    cases hb : ρ.getBack link.ancId with
    | none => rw [hb] at h; cases h
    | some backAnc =>
      rw [hb] at h
      exact (ih h).trans rfl

private theorem applyProjLinksITree_eq_getBack {Eff : LeanDev.ITree.Effect}
    {outTable : List ((SlotKey × DataTy) × DataVal)}
    {links : List ProjReleaseLink} {ρ₁ ρ₂ ρ₁' ρ₂' : SemEnv Eff}
    (hgb : ∀ a, ρ₁.getBack a = ρ₂.getBack a)
    (h₁ : applyProjLinksITree outTable links ρ₁ = some ρ₁')
    (h₂ : applyProjLinksITree outTable links ρ₂ = some ρ₂') :
    ∀ a, ρ₁'.getBack a = ρ₂'.getBack a := by
  induction links generalizing ρ₁ ρ₂ with
  | nil =>
    simp only [applyProjLinksITree, Option.some.injEq] at h₁ h₂
    subst h₁ h₂; exact hgb
  | cons link rest ih =>
    dsimp only [applyProjLinksITree] at h₁ h₂
    cases hb₁ : ρ₁.getBack link.ancId with
    | none => rw [hb₁] at h₁; cases h₁
    | some b₁ =>
      have hb₂ : ρ₂.getBack link.ancId = some b₁ := (hgb link.ancId).symm.trans hb₁
      rw [hb₁] at h₁; rw [hb₂] at h₂
      refine ih (fun a => ?_) h₁ h₂
      by_cases he : a = link.ancId
      · simp [SemEnv.getBack_setBack, he]
      · simp [SemEnv.getBack_setBack, he, hgb a]

private theorem filterMap_projLoansSlotData?_nil_of_noProjLoans :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, p.isProjLoans = Bool.false) →
      ps.filterMap AbsProj.projLoansSlotData? = []
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have htl := filterMap_projLoansSlotData?_nil_of_noProjLoans (ps := ps) fun q hq => h q (.tail _ hq)
    cases p with
    | projLoans _ _ _ => simp [AbsProj.isProjLoans] at hp
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simpa [AbsProj.projLoansSlotData?] using htl

private theorem State.containsSym_set_of_none {Ω : State} {id : Ident} {w : Val} {σ : SymId}
    (hnone : Ω id = none) (hc : Ω.containsSym σ) : (Ω.set id w).containsSym σ := by
  rcases hc with ⟨id', v, hid, hv⟩ | ⟨B, hB, hv⟩
  · refine .inl ⟨id', v, ?_, hv⟩
    rw [State.set_ne _ _ (fun he => by subst he; rw [hnone] at hid; cases hid)]
    exact hid
  · exact .inr ⟨B, by simpa [State.set] using hB, hv⟩

private theorem ReleaseAbsValsI.not_containsValsSym {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsI Ω vs Ω' pairs shrPairs) {σ : SymId}
    (hcs : Ω.containsSym σ) (hnv : ¬ Ω.containsValsSym σ) :
    ¬ Ω'.containsValsSym σ := by
  induction h with
  | nil _ => exact hnv
  | plain _ _ ih => exact ih hcs hnv
  | sharedBorrow hfresh _ ih =>
    refine ih (State.containsSym_set_of_none hfresh hcs) ?_
    intro hc
    rcases EnvStateITree.containsValsSym_set hc with hwc | hΩc
    · simp [Val.containsSym] at hwc
    · exact hnv hΩc
  | mutBorrow hfreshAnon hfreshSym _ _ _ _ _ ih =>
    refine ih (State.containsSym_set_of_none hfreshAnon hcs) ?_
    intro hc
    rcases EnvStateITree.containsValsSym_set hc with hwc | hΩc
    · simp only [Val.containsSym, beq_iff_eq] at hwc; subst hwc; exact hfreshSym hcs
    · exact hnv hΩc

private theorem ReleaseAbsProjsI.projBorrows_not_in_projs {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) {σ : SymId} {τ : Ty} {R : List RegionVar}
    (hmem : AbsProj.projBorrows σ τ R ∈ ps)
    (hnol : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, p.isProjLoans = Bool.true → p.symId ≠ σ) :
    False := by
  induction hrel with
  | nil _ => cases hmem
  | @projBorrows _ _ _ _ τ' _ R' _ ancId A_anc pre suf _ _ hanc _ hprojs _ _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
      exact hnol A_anc (List.mem_of_find?_eq_some hanc) (.projLoans σ τ' R')
        (by rw [hprojs]; simp) rfl rfl
    · refine ih htail ?_
      intro B hB p hp hpl hpid
      dsimp only [State.updateAbsProjs] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : (B₀.absId == ancId) = Bool.true
      · simp only [hBeq, ↓reduceIte] at hp
        exact hnol A_anc (List.mem_of_find?_eq_some hanc) p
          (by rw [hprojs]; rcases List.mem_append.mp hp with h1 | h1 <;> simp [h1]) hpl hpid
      · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hp
        exact hnol B₀ hB₀ p hp hpl hpid
  | @projBorrowsEmpty _ _ _ _ τ' _ R' _ ancId A_anc pre suf _ hanc _ hprojs _ _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
      exact hnol A_anc (List.mem_of_find?_eq_some hanc) (.projLoans σ τ' R')
        (by rw [hprojs]; simp) rfl rfl
    · refine ih htail ?_
      intro B hB p hp hpl hpid
      dsimp only [State.updateAbsProjs] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : (B₀.absId == ancId) = Bool.true
      · simp only [hBeq, ↓reduceIte] at hp
        exact hnol A_anc (List.mem_of_find?_eq_some hanc) p
          (by rw [hprojs]; rcases List.mem_append.mp hp with h1 | h1 <;> simp [h1]) hpl hpid
      · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hp
        exact hnol B₀ hB₀ p hp hpl hpid

private theorem ReleaseAbsProjsI.preserves_projBorrows_noProjLoans {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) {σ : SymId}
    (hall : Ω.AllUniqueAbs)
    (hbor : ∃ B ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs)
    (hnol : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, p.isProjLoans = Bool.true → p.symId ≠ σ) :
    (∃ B ∈ Ω'.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) ∧
    (∀ B ∈ Ω'.abs, ∀ p ∈ B.projs, p.isProjLoans = Bool.true → p.symId ≠ σ) := by
  induction hrel with
  | nil _ => exact ⟨hbor, hnol⟩
  | @projBorrows Ω_c _ _ _ _ _ _ _ ancId A_anc pre suf _ _ hanc _ hprojs _ _ _ _ _ _ _ ih =>
    have hall_next : (Ω_c.updateAbsProjs ancId (pre ++ suf)).AllUniqueAbs :=
      by unfold State.AllUniqueAbs; rw [State.abs_map_absId_updateAbsProjs]; exact hall
    refine ih hall_next ?_ ?_
    · obtain ⟨B, hB, τ_b, R_b, hpB⟩ := hbor
      refine ⟨_, List.mem_map_of_mem hB, τ_b, R_b, ?_⟩
      by_cases hBeq : (B.absId == ancId) = Bool.true
      · simp only [hBeq, ↓reduceIte]
        have hAncId : A_anc.absId = ancId := by simpa [State.findAbs?] using List.find?_some hanc
        have hBA := abs_eq_of_nodup_absId hall hB (List.mem_of_find?_eq_some hanc)
          ((beq_iff_eq.mp hBeq).trans hAncId.symm)
        rw [hBA, hprojs] at hpB
        rcases List.mem_append.mp hpB with hl | hsuf
        · rcases List.mem_append.mp hl with hpre | hmid
          · exact List.mem_append_left _ hpre
          · simp at hmid
        · exact List.mem_append_right _ hsuf
      · simp only [hBeq, Bool.false_eq_true, ↓reduceIte]; exact hpB
    · intro B hB p hp hpl hpid
      dsimp only [State.updateAbsProjs] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : (B₀.absId == ancId) = Bool.true
      · simp only [hBeq, ↓reduceIte] at hp
        exact hnol A_anc (List.mem_of_find?_eq_some hanc) p
          (by rw [hprojs]; rcases List.mem_append.mp hp with h1 | h1 <;> simp [h1]) hpl hpid
      · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hp
        exact hnol B₀ hB₀ p hp hpl hpid
  | @projBorrowsEmpty Ω_c _ _ _ _ _ _ _ ancId A_anc pre suf _ hanc _ hprojs _ _ _ _ _ _ _ ih =>
    have hall_next : (Ω_c.updateAbsProjs ancId (pre ++ suf)).AllUniqueAbs :=
      by unfold State.AllUniqueAbs; rw [State.abs_map_absId_updateAbsProjs]; exact hall
    refine ih hall_next ?_ ?_
    · obtain ⟨B, hB, τ_b, R_b, hpB⟩ := hbor
      refine ⟨_, List.mem_map_of_mem hB, τ_b, R_b, ?_⟩
      by_cases hBeq : (B.absId == ancId) = Bool.true
      · simp only [hBeq, ↓reduceIte]
        have hAncId : A_anc.absId = ancId := by simpa [State.findAbs?] using List.find?_some hanc
        have hBA := abs_eq_of_nodup_absId hall hB (List.mem_of_find?_eq_some hanc)
          ((beq_iff_eq.mp hBeq).trans hAncId.symm)
        rw [hBA, hprojs] at hpB
        rcases List.mem_append.mp hpB with hl | hsuf
        · rcases List.mem_append.mp hl with hpre | hmid
          · exact List.mem_append_left _ hpre
          · simp at hmid
        · exact List.mem_append_right _ hsuf
      · simp only [hBeq, Bool.false_eq_true, ↓reduceIte]; exact hpB
    · intro B hB p hp hpl hpid
      dsimp only [State.updateAbsProjs] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : (B₀.absId == ancId) = Bool.true
      · simp only [hBeq, ↓reduceIte] at hp
        exact hnol A_anc (List.mem_of_find?_eq_some hanc) p
          (by rw [hprojs]; rcases List.mem_append.mp hp with h1 | h1 <;> simp [h1]) hpl hpid
      · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hp
        exact hnol B₀ hB₀ p hp hpl hpid

private theorem ExtSymCtxPin.of_endAbstraction {S_sym_ext S_sym S_sym_mid : SymCtx}
    {Ω Ω_mid Ω' : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {links : List ProjReleaseLink}
    (hExt : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hmemA : A ∈ Ω.abs) (hnd_abs : (Ω.abs.map RegionAbs.absId).Nodup)
    (hall_mid : Ω_mid.AllUniqueAbs)
    (hrel : ReleaseAbsValsI (Ω.removeAbs A.absId) A.vals Ω_mid pairs shrPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs Ω' links)
    (hS_keep : ∀ s, (¬ (Ω.removeAbs A.absId).FreshSym s ∨ ∃ p ∈ A.projs, p.symId = s) → S_sym_mid s = S_sym s) :
    ExtSymCtxPin S_sym_ext S_sym_mid Ω' := by
  intro σ sr hs
  obtain ⟨⟨B, hB, τ_b, R_b, hpB⟩, hnl, hnv, hss⟩ := hExt σ sr hs
  have hnl_mid : ∀ C ∈ Ω_mid.abs, ∀ p ∈ C.projs, p.isProjLoans = Bool.true → p.symId ≠ σ := by
    intro C hC p hp hpl
    rw [ReleaseAbsValsI.abs_eq hrel] at hC
    exact hnl C (List.mem_filter.mp hC).1 p hp hpl
  have hBne : B.absId ≠ A.absId := fun hBA => by
    have hEq := abs_eq_of_nodup_absId hnd_abs hB hmemA hBA
    subst B
    exact ReleaseAbsProjsI.projBorrows_not_in_projs hrelProjs hpB hnl_mid
  have hB_rem : B ∈ (Ω.removeAbs A.absId).abs :=
    List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBne⟩
  have hcs_rem : (Ω.removeAbs A.absId).containsSym σ :=
    State.containsSym_of_projBorrows hB_rem hpB
  have hbor_mid : ∃ C ∈ Ω_mid.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ C.projs :=
    ⟨B, (ReleaseAbsValsI.abs_eq hrel).symm ▸ hB_rem, τ_b, R_b, hpB⟩
  obtain ⟨hbor', hnl'⟩ :=
    ReleaseAbsProjsI.preserves_projBorrows_noProjLoans hrelProjs hall_mid hbor_mid hnl_mid
  refine ⟨hbor', hnl', ?_, (hS_keep σ (.inl fun hfr => hfr hcs_rem)).trans hss⟩
  have hnv_rem : ¬ (Ω.removeAbs A.absId).containsValsSym σ := by
    intro hc; apply hnv
    rcases hc with ⟨id, v, hg, hv⟩ | ⟨C, hC, hv⟩
    · exact .inl ⟨id, v, hg, hv⟩
    · exact .inr ⟨C, (List.mem_filter.mp hC).1, hv⟩
  have hnv_mid := ReleaseAbsValsI.not_containsValsSym hrel hcs_rem hnv_rem
  intro hc'
  apply hnv_mid
  rcases hc' with ⟨id, v, hg, hv⟩ | ⟨C', hC', hv⟩
  · exact .inl ⟨id, v, (ReleaseAbsProjsI.env_eq hrelProjs id) ▸ hg, hv⟩
  · obtain ⟨C, hC, _, _, hvals⟩ := (ReleaseAbsProjsI.abs_vals_mem hrelProjs).1 C' hC'
    exact .inr ⟨C, hC, by simpa [RegionAbs.containsValsSym, hvals] using hv⟩

theorem reorg_endAbstraction_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {m : SymMode}
    {Ω Ω_mid Ω' : State} {ρ : SemEnv Eff} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {links : List ProjReleaseLink}
    {R : Type} {Φ_panic : IProp GF} {k k_shr : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hA : Ω.findAbs? A.absId = some A)
    (hnoLoans : A.hasNoActiveLoans = Bool.true)
    (hrel : ReleaseAbsValsI (Ω.removeAbs A.absId) A.vals Ω_mid pairs shrPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs Ω' links)
    (hshr : BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr)
    (huniq : Ω.UniqueAbsAt A.absId) :
    ⊢ OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic (applyReorgEndAbsITree A links pairs k_shr ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗
        OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ) := by
  have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hA_noProjLoans : ∀ p ∈ A.projs, p.isProjLoans = Bool.false := by
    have h := hnoLoans
    simp only [RegionAbs.hasNoActiveLoans, RegionAbs.hasNoLoans, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at h
    intro p hp; have := h.2 p hp; cases p <;> simp_all [AbsProj.isActiveProj, AbsProj.isProjLoans]
  have hA_nil_inSlots : A.projs.filterMap AbsProj.projLoansSlotData? = [] :=
    filterMap_projLoansSlotData?_nil_of_noProjLoans hA_noProjLoans
  obtain ⟨hnd_u_all, hnd_sym, hp_props, hq_props⟩ := ReleaseAbsValsI.props hrel
  have hnd_u : (pairs.map Prod.fst).Nodup := (List.nodup_append.mp hnd_u_all).1
  have hnd_shr_u : (shrPairs.map Prod.fst).Nodup := (List.nodup_append.mp hnd_u_all).2.1
  have hdisj_u : ∀ p ∈ pairs, ∀ q ∈ shrPairs, p.1 ≠ q.1 := fun p hp q hq heq =>
    (List.nodup_append.mp hnd_u_all).2.2 p.1 (List.mem_map_of_mem hp) q.1 (List.mem_map_of_mem hq) heq
  obtain ⟨hvals_no_shr, hvals_lm, hvals_bm_len, hshr_mem⟩ := ReleaseAbsValsI.abs_props hrel
  have hA_no_shr : ∀ ℓ, A.containsLoanShr ℓ = Bool.false := fun ℓ => by
    cases hc : A.containsLoanShr ℓ
    · rfl
    · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
      rcases hc with ⟨z, hz, hc⟩; rw [hvals_no_shr z hz ℓ] at hc; cases hc
  have hA_lm : regionAbsLoanMutTys A = [] := hvals_lm
  have hA_numLm : A.numLoansMut = 0 := by rw [← regionAbsLoanMutTys_length A, hA_lm]; rfl
  have hA_numIn : A.numInSlots = 0 := by
    rw [RegionAbs.numInSlots_eq, hA_numLm, hA_nil_inSlots]; rfl
  have hfind_rem : ∀ ℓ', (Ω.removeAbs A.absId).findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' :=
    fun ℓ' => findSharedLoanVal?_removeAbs_no_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hA
      fun z hz => ReleaseAbsValsI.vals_countLoanShr_zero hrel hz ℓ'
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt, Hst⟩ Hwp
  icases OwnStateWith.extract_backs $$ Hst with ⟨%hbacks, Hst⟩
  icases OwnStateWith.extract_pure $$ Hst with
    ⟨⟨%hnd_abs, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Hst⟩
  ihave Hst_w := OwnStateWith.weaken_L_ext $$ Hst
  icases (OwnStateWith.removeAbs_sym hmemA) $$ Hst_w with ⟨HA, _Hsb_A, Hpool, Hclose_rem⟩
  irevert HA; dsimp only [OwnAbsEntry, InterpAbs]
  iintro ⟨_, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hback_look, %hq_req_sub⟩,
    Hraw, Hpsh_held, Hpmut_held, %hf_out_sub, Hinter_both⟩
  icases BI.and_elim_r $$ Hinter_both with Hinter
  have hq_req_none : ∀ ℓ, fracsReq A.absId ℓ = none := fun ℓ => by
    cases h : fracsReq A.absId ℓ
    · rfl
    · have hc := hq_req_sub ℓ (by simp [h]); rw [hA_no_shr ℓ] at hc; cases hc
  let Ψ_end : List DataVal → IProp GF := fun outVals =>
    let ρ₁ := bindEndAbsPairs outVals pairs 0 ρ
    match applyProjLinksITree (A.outSlotData.zip outVals) links ρ₁ with
    | some ρ₂ => LeanDev.ITree.Iris.wpMWith M Φ_panic (k_shr ρ₂) Φ
    | none => iprop(|={M}=> Φ_panic)
  ihave Hwp_app' : LeanDev.ITree.Iris.wpMWith M Φ_panic (v_back []) Ψ_end $$ [Hwp]
  · irevert Hwp
    dsimp only [LeanDev.ITree.Iris.wpMWith, Ψ_end]
    rw [wpWith_applyReorgEndAbsITree _ M Φ_panic A links pairs k_shr ρ hback_look Φ]
    iintro Hwp; iexact Hwp
  ihave Hmi : absMutLoanInputs (GF := GF) γt L (regionAbsLoanMutTys A) (List.take 0 []) $$ []
  · rw [hA_lm, List.take_zero]; dsimp only [absMutLoanInputs]; ipureintro; trivial
  ihave Hpm_in : absProjMutInputs (GF := GF) γt S_sym A.projs (List.drop 0 []) $$ []
  · rw [List.drop_zero]; iapply (absProjMutInputs_emp_of_nil_slots hA_nil_inSlots); ipureintro; trivial
  ihave Hps_in : absProjShrInputs (GF := GF) γt S_sym A.projs $$ []
  · iapply absProjShrInputs_emp_of_noProjLoans hA_noProjLoans; ipureintro; trivial
  ihave Hsq : shrTokBag (GF := GF) γt L S (fracsReq A.absId) [] $$ []
  · dsimp only [shrTokBag]; ipureintro; trivial
  ihave Hvs_out : LLBC.Iris.LUpd γt M iprop(∃ retHVs ls_out,
      ⌜retHVs.length = A.numOutSlots ∧
        ls_out.Nodup ∧ (∀ ℓ, (fracsOut A.absId ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
      Ψ_end retHVs ∗
      absMutBorrowOutputs γt L (regionAbsBorrowMutTys A) (retHVs.take A.numBorrowsMut) ∗
      absProjMutOutputs γt S_sym A.projs (retHVs.drop A.numBorrowsMut) ∗
      shrTokBag γt L S (fracsOut A.absId) ls_out ∗
      absProjShrOutputs γt S_sym A.projs) $$
      [Hinter Hwp_app' Hmi Hpm_in Hpmut_held Hsq Hraw Hpsh_held Hps_in]
  · iapply LLBC.Iris.fupd_LUpd
    rw [hA_numLm]
    iapply Hinter $$ %([] : List DataVal) %Φ_panic %Ψ_end %([] : List Loan)
      %⟨hA_numIn.symm, .nil, fun ℓ hs => by simp [hq_req_none ℓ] at hs⟩
      Hwp_app' Hmi Hpm_in Hpmut_held Hsq Hraw Hpsh_held Hps_in
  imod Hvs_out with ⟨%retHVs, %ls_out, ⟨%hret_len, %hls_out, %hcov_out⟩,
    Hwp_end, Hout_mut, Hproj_mut_out, Hbag_out, Hproj_shr_out⟩
  have hbm_le : A.numBorrowsMut ≤ retHVs.length := by
    rw [hret_len, RegionAbs.numOutSlots_eq]; omega
  have htake_len : (retHVs.take A.numBorrowsMut).length = A.numBorrowsMut :=
    List.length_take_of_le hbm_le
  have hlen_pairs : (retHVs.take A.numBorrowsMut).length = pairs.length :=
    htake_len.trans ((regionAbsBorrowMutTys_length A).symm.trans hvals_bm_len)
  have hdrop_len : (retHVs.drop A.numBorrowsMut).length = (A.projs.filterMap AbsProj.projBorrowsSlotData?).length := by
    rw [List.length_drop, hret_len, RegionAbs.numOutSlots_eq]; omega
  let f_pool' := FracMap.add f_pool (fracsOut A.absId)
  let ls_pool' := mergeLoanList ls_pool ls_out
  have hft_rem : FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.removeAbs A.absId).env fracsEnv)
      (foldAbsFrac (Ω.removeAbs A.absId).abs fracsOut)) =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) := by
    dsimp only [State.removeAbs]
    rw [foldAbsFrac_removeAbs fracsOut hmemA hnd_abs]
    funext ℓ; simp only [f_pool', FracMap.add_apply]
    rw [optQpAdd_assoc (f_pool ℓ) (fracsOut A.absId ℓ),
      ← optQpAdd_assoc (fracsOut A.absId ℓ) (foldEnvFrac Ω.env fracsEnv ℓ),
      optQpAdd_comm (fracsOut A.absId ℓ) (foldEnvFrac Ω.env fracsEnv ℓ),
      optQpAdd_assoc]
  have hagree_rem : ShrCtxLocalEvalAgree qTargets (Ω.removeAbs A.absId) ρ.vars S :=
    hagree.congr_state (fun ℓ _ _ => hfind_rem ℓ) (fun ℓ _ => hfind_rem ℓ)
  ihave Hbag' : shrTokBag (GF := GF) γt L S f_pool' ls_pool' $$ [Hpool Hbag_out]
  · iapply (shrTokBag_merge hls hls_out hcov hcov_out); iframe Hpool Hbag_out
  have hshr_has_loan : ∀ q ∈ shrPairs, Ω.containsLoanShr q.2.1 := fun q hq_mem => by
    obtain ⟨w₀, hw₀⟩ := BindShrReleasesITree.findSharedLoanVal?_of_mem hshr hq_mem
    have hcs_find : ∀ (z : Val) {w : Val}, z.findSharedLoan? q.2.1 = some w → z.containsLoanShr q.2.1 = true := by
      intro z; induction z with
      | loanShr ℓ' v' ih =>
        intro w hfz; simp only [Val.findSharedLoan?] at hfz; split at hfz
        · rename_i hbeq; simp [Val.containsLoanShr, (beq_iff_eq.mp hbeq).symm]
        · simp [Val.containsLoanShr, ih hfz]
      | pair v₀ v₁ ih₀ ih₁ =>
        intro w hfz; simp only [Val.findSharedLoan?] at hfz
        cases h₀ : v₀.findSharedLoan? q.2.1 with
        | some _ => simp [Val.containsLoanShr, ih₀ h₀]
        | none => rw [h₀] at hfz; simp [Val.containsLoanShr, ih₁ hfz]
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih => intro w hfz; exact ih hfz
      | _ => intro w hfz; simp [Val.findSharedLoan?] at hfz
    rcases (State.findSharedLoanVal?_eq_some_iff ((hwf.uniqueLoanShr q.2.1).of_removeAbs A.absId)).mp hw₀ with
      ⟨id, z, hg, hfz⟩ | ⟨B, hB, z, hz, hfz⟩
    · exact Or.inl ⟨id, z, hg, hcs_find z hfz⟩
    · exact Or.inr ⟨B, (List.mem_filter.mp hB).1, List.any_eq_true.mpr ⟨z, hz, hcs_find z hfz⟩⟩
  have hqt_shr_none : ∀ q ∈ shrPairs, qTargets q.2.1 = none := fun q hq_mem => by
    cases hqt_q : qTargets q.2.1 with
    | none => rfl
    | some q₀ => exact False.elim ((hqt q.2.1 q₀ hqt_q).2.1 (hshr_has_loan q hq_mem))
  ihave Hst_rem : OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool' qTargets ls_pool' (fun _ => none) S_ext (Ω.removeAbs A.absId) ρ $$ [Hclose_rem Hbag']
  · iapply Hclose_rem
    · ipureintro
      refine ⟨mergeLoanList_nodup hls, fun ℓ hs => ?_, fun ℓ hc => ?_,
        fun ℓ h => by rw [hft_rem]; exact hshr_e ℓ h,
        fun ℓ B hB hcB => by rw [hft_rem]; exact hshr_a ℓ B (List.mem_filter.mp hB).1 hcB,
        fun ℓ q hq => ?_,
        fun ℓ hs => by rw [hft_rem] at hs; exact hS ℓ hs,
        fun ℓ v_shr hf => by rw [hfind_rem] at hf; exact hval ℓ v_shr hf,
        hagree_rem, (fun _ _ h => by cases h)⟩
      · rw [FracMap.isSome_add, Bool.or_eq_true] at hs
        rcases hs with h₁ | h₂
        · exact mem_mergeLoanList.mpr (.inl (hcov ℓ h₁))
        · exact mem_mergeLoanList.mpr (.inr (hcov_out ℓ h₂))
      · have hΩ_c : Ω.containsLoanShr ℓ := hc.elim Or.inl fun ⟨B, hB, hcB⟩ =>
          Or.inr ⟨B, (List.mem_filter.mp hB).1, hcB⟩
        exact optFracIsPos_add_left (hpool_res ℓ hΩ_c)
      · obtain ⟨hcbr, hnoc, hft_q⟩ := hqt ℓ q hq
        refine ⟨?_, fun hc => hnoc (hc.elim Or.inl fun ⟨B, hB, hcw⟩ => Or.inr ⟨B, (List.mem_filter.mp hB).1, hcw⟩),
          by rw [hft_rem]; exact hft_q⟩
        rcases hcbr with ⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩
        · exact Or.inl ⟨id, w, hg, hcw⟩
        · by_cases hBA : B.absId = A.absId
          · have heq := abs_eq_of_nodup_absId hnd_abs hB hmemA hBA
            subst heq
            obtain ⟨z, hz, hcz⟩ := List.any_eq_true.mp hcw
            obtain ⟨u₀, τ₀, hm_shr⟩ := ReleaseAbsValsI.mem_shrPairs_of_containsBorrowShrRes hrel hz hcz
            rw [hqt_shr_none (u₀, ℓ, τ₀) hm_shr] at hq; cases hq
          · exact Or.inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBA⟩, hcw⟩
    · iexact Hbag'
  · let ρ_pairs := bindEndAbsPairs retHVs pairs 0 ρ
    have hpairs_len : pairs.length = A.numBorrowsMut :=
      hvals_bm_len.symm.trans (regionAbsBorrowMutTys_length A)
    have hρ_pairs_unk : ∀ x, (∀ p ∈ pairs, x ≠ .sym p.2.1 ∧ x ≠ .anon p.1) →
        ρ_pairs.vars.lookup? x = ρ.vars.lookup? x := fun _ hx =>
      bindEndAbsPairs_lookup_ne retHVs pairs 0 ρ hx
    have hρ_pairs_for : List.Forall₂ (fun p hv => ρ_pairs.vars.lookup? (.sym p.2.1) = some hv ∧
        ρ_pairs.vars.lookup? (.anon p.1) = some hv) pairs (retHVs.take A.numBorrowsMut) := by
      have h := bindEndAbsPairs_forall₂ retHVs pairs 0 ρ hnd_u hnd_sym (by omega)
      simpa [List.drop_zero, hpairs_len] using h
    have hsym_pairs : ∀ σ, ¬ (Ω.removeAbs A.absId).FreshSym σ →
        ρ_pairs.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun σ hnf =>
      hρ_pairs_unk (.sym σ) fun p hp =>
        ⟨fun he => hnf ((VarKey.sym.inj he).symm ▸ (hp_props p hp).2.1), fun he => by cases he⟩
    have hagree_pairs := hagree_rem.congr_env fun σ hnf => (hsym_pairs σ hnf).symm
    have hshr_ev : ∀ q ∈ shrPairs, optFracIsPos (f_pool' q.2.1) ∧
        ∃ u_pl hv_s, S q.2.1 = some (u_pl, hv_s) ∧
          EvalValData (Ω.removeAbs A.absId) ρ_pairs.vars (.borrowShr q.2.1 q.2.2) (some hv_s) := by
      intro q hq
      have hfq_pool : optFracIsPos (f_pool' q.2.1) :=
        optFracIsPos_add_left (hpool_res q.2.1 (hshr_has_loan q hq))
      have hS_q : (S q.2.1).isSome = Bool.true := by
        refine hS q.2.1 ?_; rw [← hft_rem, FracMap.isSome_add, hfq_pool.isSome, Bool.true_or]
      cases hSq : S q.2.1 with
      | none => rw [hSq] at hS_q; cases hS_q
      | some p =>
        rcases p with ⟨u_pl, hv_s⟩
        obtain ⟨w, hfind_w, hev_w⟩ := hagree_pairs q.2.1 u_pl hv_s (hqt_shr_none q hq) hSq
        exact ⟨hfq_pool, u_pl, hv_s, rfl, .borrowShr q.2.2 hfind_w hev_w⟩
    have hlink_backs_pairs : ∀ link ∈ links, (ρ_pairs.getBack link.ancId).isSome = Bool.true := by
      intro link hl
      have hmem_anc := ReleaseAbsProjsI.links_ancId_mem hrelProjs link hl
      rw [ReleaseAbsValsI.abs_eq hrel] at hmem_anc
      obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hmem_anc
      rw [bindEndAbsPairs_getBack, ← hBid]
      exact hbacks B (List.mem_filter.mp hB).1
    obtain ⟨ρ₂, hlinks₂⟩ := applyProjLinksITree_exists_of_backs (A.outSlotData.zip retHVs) links ρ_pairs hlink_backs_pairs
    have hvars₂ : ρ₂.vars = ρ_pairs.vars := vars_applyProjLinksITree hlinks₂
    have hshr_ev₂ : ∀ q ∈ shrPairs, optFracIsPos (f_pool' q.2.1) ∧
        ∃ u_pl hv_s, S q.2.1 = some (u_pl, hv_s) ∧
          EvalValData (Ω.removeAbs A.absId) ρ₂.vars (.borrowShr q.2.1 q.2.2) (some hv_s) := by
      simpa [hvars₂] using hshr_ev
    obtain ⟨ρ_out, hbind_env, hsym_out, hunk_out, hback_out, hmem_out⟩ := BindShrReleasesEnvI.exists_of_eval hnd_shr_u
      fun q hq => let ⟨_, _, hv_s, _, hev⟩ := hshr_ev₂ q hq; ⟨hv_s, hev⟩
    obtain ⟨ρ_mid, hbind_mid, hsym_mid, hunk_mid, hback_mid, hmem_mid⟩ := BindShrReleasesEnvI.exists_of_eval hnd_shr_u
      fun q hq => let ⟨_, _, hv_s, _, hev⟩ := hshr_ev q hq; ⟨hv_s, hev⟩
    irevert Hwp_end
    dsimp only [LeanDev.ITree.Iris.wpMWith, Ψ_end]
    rw [hlinks₂]; dsimp only
    rw [wpWith_bindShrReleasesITree _ M Φ_panic hshr hbind_env
      (fun u ℓ τ hm => by obtain ⟨_, _, hv_s, _, hev⟩ := hshr_ev₂ (u, ℓ, τ) hm; exact ⟨hv_s, hev⟩) Φ]
    iintro Hwp
    have hsym_mid' : ∀ σ, ¬ (Ω.removeAbs A.absId).FreshSym σ →
        ρ_mid.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) :=
      fun σ hnf => (hsym_mid σ).trans (hsym_pairs σ hnf)
    have hsym_out' : ∀ σ, ¬ (Ω.removeAbs A.absId).FreshSym σ →
        ρ_out.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) :=
      fun σ hnf => (hsym_out σ).trans (by rw [hvars₂]; exact hsym_pairs σ hnf)
    have hid_mid' : ∀ id v, (Ω.removeAbs A.absId) id = some v → v.isBot = Bool.false →
        ρ_mid.vars.lookup? (identKey id) = ρ.vars.lookup? (identKey id) := fun id v hid _ => by
      refine (hunk_mid (identKey id) fun q hq heq => ?_).trans
        (hρ_pairs_unk (identKey id) fun p hp => ⟨identKey_ne_sym id p.2.1, fun heq => ?_⟩)
      · cases id with | var _ => simp [identKey] at heq | unnamed _ =>
        simp [identKey] at heq; subst heq; rw [(hq_props q hq).1] at hid; cases hid
      · cases id with | var _ => simp [identKey] at heq | unnamed _ =>
        simp [identKey] at heq; subst heq; rw [(hp_props p hp).1] at hid; cases hid
    have hback_mid' : ∀ B ∈ (Ω.removeAbs A.absId).abs,
        ρ_mid.getBack B.absId = ρ.getBack B.absId := fun B _ =>
      (hback_mid B.absId).trans (bindEndAbsPairs_getBack retHVs pairs 0 ρ B.absId)
    ihave Hst_rem_mid : OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsReq fracsOut
        f_pool' qTargets ls_pool' (fun _ => none) S_ext (Ω.removeAbs A.absId) ρ_mid $$ [Hst_rem]
    · iapply (OwnStateWith.congr_env hsym_mid' hid_mid' hback_mid') $$ Hst_rem
    have hfor_mid : List.Forall₂ (fun p hv => ρ_mid.vars.lookup? (.sym p.2.1) = some hv ∧
        ρ_mid.vars.lookup? (.anon p.1) = some hv) pairs (retHVs.take A.numBorrowsMut) := by
      have hm : ∀ p ∈ pairs, ρ_mid.vars.lookup? (.anon p.1) = ρ_pairs.vars.lookup? (.anon p.1) :=
        fun p hp => hunk_mid (.anon p.1) fun q hq heq => hdisj_u p hp q hq (VarKey.anon.inj heq)
      exact forall₂_mem_imp hρ_pairs_for fun p hp _ h => ⟨(hsym_mid p.2.1).trans h.1, (hm p hp).trans h.2⟩
    have hshr_loop : ∀ q ∈ shrPairs, optFracIsPos (f_pool' q.2.1) ∧
        ∃ u_pl hv_s, S q.2.1 = some (u_pl, hv_s) ∧ ρ_mid.vars.lookup? (.anon q.1) = some hv_s := fun q hq => by
      obtain ⟨hfq_pool, u_pl, hv_s, hSq, hev_s⟩ := hshr_ev q hq
      obtain ⟨hv_mid, hev_mid, hlook_mid⟩ := hmem_mid q hq
      cases EvalValData.det hev_s hev_mid
      exact ⟨hfq_pool, u_pl, hv_s, hSq, hlook_mid⟩
    have hu_rem : (Ω.removeAbs A.absId).UniqueLoanShr := fun ℓ => (hwf.uniqueLoanShr ℓ).of_removeAbs A.absId
    have hnn_rem : ∀ z ∈ A.vals, absValNoNestedRef z = Bool.true := fun z hz => hwf.noNestedRef.2 A hmemA z hz
    ihave Hloop : LLBC.Iris.LUpd γt M iprop(∃ S_sym_mid uMap' fracsEnv' loanFracsEnv' f_pool_fin ls_pool_fin,
        ⌜(∀ p ∈ pairs, ∃ hv, ρ_mid.vars.lookup? (.sym p.2.1) = some hv ∧
            DataValHasTy hv (eraseTyData p.2.2)) ∧
          (∀ s, (¬ (Ω.removeAbs A.absId).FreshSym s ∨ ∃ p ∈ A.projs, p.symId = s) → S_sym_mid s = S_sym s)⌝ ∗
        OwnStateWith γt M L S S_sym_mid uMap' bMap fracsEnv' loanFracsEnv' fracsReq fracsOut
          f_pool_fin qTargets ls_pool_fin (fun _ => none) S_ext Ω_mid ρ_mid) $$ [Hst_rem_mid Hout_mut]
    · iapply (releaseAbsVals_insert_loop hrel hu_rem hnn_rem hshr_loop hfor_mid
        (htake_len.trans (regionAbsBorrowMutTys_length A).symm)) $$ Hst_rem_mid
      irevert Hout_mut; dsimp only [regionAbsBorrowMutTys]; iintro Hout_mut; iexact Hout_mut
    imod Hloop with ⟨%S_sym_mid, %uMap', %fracsEnv', %loanFracsEnv', %f_pool_fin, %ls_pool_fin,
      ⟨%hsym_pairs_wf, %hS_keep⟩, Hst_mid⟩
    have hS_projs : ∀ σ τ R, AbsProj.projBorrows σ τ R ∈ A.projs → S_sym_mid σ = S_sym σ :=
      fun σ τ R hm => hS_keep σ (.inr ⟨.projBorrows σ τ R, hm, rfl⟩)
    ihave Hproj_shr_mid := (absProjShrOutputs_congr_symCtx hS_projs) $$ Hproj_shr_out
    ihave Hproj_mut_mid := (absProjMutOutputs_congr_symCtx fun σ τ R hm _ => hS_projs σ τ R hm) $$ Hproj_mut_out
    have hlink_backs_mid : ∀ link ∈ links, (ρ_mid.getBack link.ancId).isSome = Bool.true := by
      intro link hl
      have hmem_anc := ReleaseAbsProjsI.links_ancId_mem hrelProjs link hl
      rw [ReleaseAbsValsI.abs_eq hrel] at hmem_anc
      obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hmem_anc
      rw [← hBid, hback_mid' B hB]
      exact hbacks B (List.mem_filter.mp hB).1
    obtain ⟨ρ_fin, hlinks_fin⟩ := applyProjLinksITree_exists_of_backs (A.outSlotData.zip retHVs) links ρ_mid hlink_backs_mid
    have hall_mid : Ω_mid.AllUniqueAbs := by
      unfold State.AllUniqueAbs; rw [ReleaseAbsValsI.abs_eq hrel]
      exact (List.filter_sublist.map RegionAbs.absId).nodup hnd_abs
    have hin_nd_mid : ∀ B ∈ Ω_mid.abs, B.inSlotData.Nodup := fun B hB => by
      rw [ReleaseAbsValsI.abs_eq hrel] at hB
      exact hwf.projWF.inSlotNodup B (List.mem_filter.mp hB).1
    have hbm_num_eq : A.numBorrowsMutI = A.numBorrowsMut := by
      have h1 := RegionAbs.numOutSlots_eq A
      have h2 := RegionAbs.outSlotData_length A
      change A.numOutSlots = A.numBorrowsMutI + (A.projs.filterMap AbsProj.projBorrowsSlotData?).length at h2
      omega
    have hpref_len : (A.borrowsMutData.map fun x => (SlotKey.loan x.1, x.2)).length =
        (retHVs.take A.numBorrowsMut).length := by
      rw [List.length_map, RegionAbs.borrowsMutData_length, hbm_num_eq, htake_len]
    ihave Hst_fin : OwnStateWith (GF := GF) γt M L S S_sym_mid uMap' bMap fracsEnv' loanFracsEnv'
        fracsReq fracsOut f_pool_fin qTargets ls_pool_fin (fun _ => none) S_ext Ω' ρ_fin $$
        [Hst_mid Hproj_shr_mid Hproj_mut_mid]
    · iapply (releaseAbsProjs_loop hrelProjs hall_mid hin_nd_mid hA_noProjLoans
        (by unfold RegionAbs.outSlotData RegionAbs.projBorrowsData; rw [List.take_append_drop])
        (hwf.projWF.outSlotNodup A hmemA) hpref_len hdrop_len hlinks_fin) $$
        Hst_mid Hproj_shr_mid Hproj_mut_mid
    have hvars_fin_out : ∀ x, ρ_out.vars.lookup? x = ρ_fin.vars.lookup? x := by
      intro x
      rw [vars_applyProjLinksITree hlinks_fin]
      by_cases hex : ∃ q ∈ shrPairs, x = .anon q.1
      · obtain ⟨q, hq, rfl⟩ := hex
        obtain ⟨hv_o, hev_o, hlook_o⟩ := hmem_out q hq
        obtain ⟨hv_m, hev_m, hlook_m⟩ := hmem_mid q hq
        rw [hvars₂] at hev_o
        cases EvalValData.det hev_o hev_m
        exact hlook_o.trans hlook_m.symm
      · have hnot_q : ∀ q ∈ shrPairs, x ≠ .anon q.1 := fun q hq he => hex ⟨q, hq, he⟩
        rw [hunk_out x hnot_q, hunk_mid x hnot_q, hvars₂]
    have hback_fin_out : ∀ a, ρ_out.getBack a = ρ_fin.getBack a := by
      intro a
      rw [hback_out a]
      exact applyProjLinksITree_eq_getBack (fun b => by
        rw [bindEndAbsPairs_getBack, (hback_mid b).trans (bindEndAbsPairs_getBack retHVs pairs 0 ρ b)])
        hlinks₂ hlinks_fin a
    ihave Hst_out : OwnStateWith (GF := GF) γt M L S S_sym_mid uMap' bMap fracsEnv' loanFracsEnv'
        fracsReq fracsOut f_pool_fin qTargets ls_pool_fin (fun _ => none) S_ext Ω' ρ_out $$ [Hst_fin]
    · iapply (OwnStateWith.congr_env
        (fun σ _ => hvars_fin_out (.sym σ))
        (fun id _ _ _ => hvars_fin_out (identKey id))
        (fun B _ => hback_fin_out B.absId)) $$ Hst_fin
    have hsym_pairs_out : ∀ p ∈ pairs, ∃ hv, ρ_out.vars.lookup? (.sym p.2.1) = some hv ∧
        DataValHasTy hv (eraseTyData p.2.2) := fun p hp => by
      obtain ⟨hv, hm, hty⟩ := hsym_pairs_wf p hp
      have heq := hvars_fin_out (.sym p.2.1)
      rw [vars_applyProjLinksITree hlinks_fin] at heq
      exact ⟨hv, heq.trans hm, hty⟩
    have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
        Ω'.containsLoan ℓ ∧ ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
      intro ℓ ℓ_pl hLe
      obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨?_, ?_, ?_, heqL⟩
      · rw [ReleaseAbsProjsI.containsLoan_iff hrelProjs ℓ]
        rcases hcl with ⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩
        · exact ReleaseAbsValsI.containsLoan_mono hrel (Or.inl ⟨id, w, hg, hcw⟩)
        · by_cases hBA : B.absId = A.absId
          · have heq := abs_eq_of_nodup_absId hnd_abs hB hmemA hBA
            subst B
            simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan,
              Bool.or_eq_true, List.any_eq_true] at hcw
            rcases hcw with ⟨z, hz, hcz⟩ | ⟨p_kp, hp_kp, hcl_kp⟩
            · rcases ReleaseAbsValsI.containsLoan_imp hrel hz hcz with hcs | hcm
              · obtain ⟨u₀, τ₀, hm_shr⟩ := ReleaseAbsValsI.mem_shrPairs_of_containsBorrowShrRes hrel hz hcs
                exact False.elim (hnshr (hshr_has_loan (u₀, ℓ, τ₀) hm_shr))
              · exact ReleaseAbsValsI.containsLoan_of_containsBorrowMut hrel hz hcm
            · cases p_kp with
              | projLoans _ _ _ | projBorrows _ _ _ => simp [AbsProj.containsLoan] at hcl_kp
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                exact False.elim (by have := hwf.noPendingProjs A hmemA _ hp_kp; cases this)
          · exact ReleaseAbsValsI.containsLoan_mono hrel
              (Or.inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBA⟩, hcw⟩)
      · rw [ReleaseAbsProjsI.containsLoanShr_iff hrelProjs ℓ]
        intro hc
        rcases ReleaseAbsValsI.containsLoanShr_imp hrel hc with hE | ⟨B, hB, hcB⟩
        · exact hnshr (Or.inl hE)
        · exact hnshr (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcB⟩)
      · rw [ReleaseAbsProjsI.containsLoanMut_iff hrelProjs ℓ]
        intro hc
        rcases ReleaseAbsValsI.containsLoanMut_imp hrel hc with hE | ⟨B, hB, hcB⟩
        · exact hnmut (Or.inl hE)
        · exact hnmut (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcB⟩)
    ihave Hst_fin' := OwnStateWith.restore_L_ext hL_ext' $$ Hst_out
    iapply LLBC.Iris.LUpd_intro; iexists ρ_out
    isplitl []
    · ipureintro; exact hwf.preserves_endAbstraction hm hA hnoLoans hrel hrelProjs hshr huniq hsym_pairs_out hsym_out'
    isplitl [Hst_fin']
    · iexists L, S, S_sym_mid, uMap', fracsEnv', loanFracsEnv', fracsReq, fracsOut, f_pool_fin, ls_pool_fin
      isplitl []
      · ipureintro; exact ExtSymCtxPin.of_endAbstraction hExt hmemA hnd_abs hall_mid hrel hrelProjs hS_keep
      · iexact Hst_fin'
    · iexact Hwp

/-! ### `Reorg-End-SharedLoan` (`reorg_endSharedLoan_sound`) -/

theorem ReorgWF.preserves_endSharedLoan {Eff : LeanDev.ITree.Effect} {Ω Ω' : State} {ρ : SemEnv Eff}
    {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : ReorgWF Ω ρ)
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hupd : Ω.update h v = some Ω')
    (hfresh : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn Ω) :
    ReorgWF Ω' ρ := by
  have hreorg : ReorgITreeM (E := Eff) .llbcSharp Ω Ω' (fun _ => LeanDev.ITree.ITree.ret ())
      (applyReorgEndShrLoanITree Ω h (fun _ => LeanDev.ITree.ITree.ret ())) :=
    .endSharedLoan hlook hnoBor hupd hfresh huniq
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.step_stateWF_loanShr (hreorg := hreorg)
    (.endSharedLoan hlook hnoBor hupd hfresh huniq)
  refine ⟨h1, h2, h3, h4, h5, fun σ τ hc => ?_, ?_,
    hwf.projWF.preserves_endSharedLoan hwf.wf.allUniqueAbs hlook hupd,
    ReorgWF.noPendingProjs_of_update hupd hwf.noPendingProjs,
    ReorgWF.noWaitsOn_of_update hupd hwf.noWaitsOn⟩
  · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with h₀ | hv
    · exact hwf.symWT σ τ h₀
    · exact hwf.symWT σ τ (stateContainsSymWithTy_of_lookup hlook (by simpa [valContainsSymWithTy] using hv))
  · refine StateNoNestedRef.update hwf.wf.allUniqueAbs hwf.noNestedRef (fun _ => rfl) (fun hia => ?_) hupd
    refine ⟨by simpa [absValNoNestedRef] using hwf.noNestedRef.lookup_abs hia hlook, fun u hu hok => ?_⟩
    rw [hlook] at hu; cases hu; simpa [absBorrowMutPayloadOK] using hok

private theorem valContainsLoan_iff_four (v : Val) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.true ↔
      v.containsLoanShr ℓ = Bool.true ∨ v.containsBorrowShrRes ℓ = Bool.true ∨
      v.containsLoanMut ℓ = Bool.true ∨ v.containsBorrowMut ℓ = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes, Val.containsLoanMut, Val.containsBorrowMut]
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes, Val.containsLoanMut, Val.containsBorrowMut]
  | left _ _ ih | right _ _ ih =>
    simpa [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes, Val.containsLoanMut, Val.containsBorrowMut] using ih
  | borrowMut ℓ' _ ih =>
    simp only [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes, Val.containsLoanMut,
      Val.containsBorrowMut, Bool.or_eq_true] at ih ⊢
    rw [ih]; grind
  | loanShr ℓ' _ ih =>
    simp only [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes, Val.containsLoanMut,
      Val.containsBorrowMut, Bool.or_eq_true] at ih ⊢
    rw [ih]; grind
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes, Val.containsLoanMut,
      Val.containsBorrowMut, Bool.or_eq_true] at ih₀ ih₁ ⊢
    rw [ih₀, ih₁]; grind

private structure EndShrLoanPureFacts (Ω Ω' : State) (ℓ : Loan) (v : Val) : Prop where
  findSelf : Ω.findSharedLoanVal? ℓ = some v
  vNoSelf : v.containsLoanShr ℓ = Bool.false
  noLoanShr' : ¬ Ω'.containsLoanShr ℓ
  findSelf' : Ω'.findSharedLoanVal? ℓ = none
  containsLoanShrNe : ∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ')
  containsBorrowShrResEq : ∀ ℓ', Ω'.containsBorrowShrRes ℓ' ↔ Ω.containsBorrowShrRes ℓ'
  noBorrowShrRes' : ¬ Ω'.containsBorrowShrRes ℓ
  noValsLoan' : ¬ (∃ id w, Ω' id = some w ∧ w.containsLoan ℓ = Bool.true) ∧
    ¬ (∃ B ∈ Ω'.abs, B.containsValsLoan ℓ = Bool.true)

private theorem mkEndShrLoanPureFacts {Eff : LeanDev.ITree.Effect} {Ω Ω' : State} {ρ : SemEnv Eff}
    {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : ReorgWF Ω ρ)
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hupd : Ω.update h v = some Ω')
    (huniq : h.UniqueAbsIn Ω) :
    EndShrLoanPureFacts Ω Ω' ℓ v := by
  have hfind := State.findSharedLoanVal?_of_lookup_loanShr (hwf.uniqueLoanShr ℓ) hlook huniq
  have hle := lookup_countLoanShr_le_one (hwf.uniqueLoanShr ℓ) hlook huniq
  have hv_cnt : v.countLoanShr ℓ = 0 := by simp only [Val.countLoanShr, beq_self_eq_true, ↓reduceIte] at hle; omega
  have hv_no : v.containsLoanShr ℓ = Bool.false :=
    Bool.eq_false_iff.mpr fun hc => by have := Val.containsLoanShr_iff_countLoanShr_pos.mp hc; omega
  have hz' := (AtMostOneOf.zero_of_hole_update_pos (valHoleAdditive_countLoanShr ℓ)
    (hwf.uniqueLoanShr ℓ) hlook hupd huniq (by simp [Val.countLoanShr]) hv_cnt).2
  have hno_shr' : ¬ Ω'.containsLoanShr ℓ := isZeroOf_countLoanShr_iff.mp hz'
  have hfind' : Ω'.findSharedLoanVal? ℓ = none := by
    cases hf : Ω'.findSharedLoanVal? ℓ with
    | none => rfl
    | some w =>
      exfalso; apply hno_shr'
      rcases (State.findSharedLoanVal?_eq_some_iff (AtMostOneOf.of_zero hz')).mp hf with
        ⟨id', z', hg', hz''⟩ | ⟨B, hB, z', hz_m, hz''⟩
      · exact .inl ⟨id', z', hg', Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hz'')⟩
      · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z', hz_m,
          Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hz'')⟩⟩
  have hnot_iff : ∀ {P Q : Prop}, (¬ P ↔ ¬ Q) → (P ↔ Q) := fun h =>
    ⟨fun hp => Classical.byContradiction fun hnq => h.mpr hnq hp,
     fun hq => Classical.byContradiction fun hnp => h.mp hnp hq⟩
  have hc_ne : ∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ') := fun ℓ' hne =>
    hnot_iff <| by
      rw [← isZeroOf_countLoanShr_iff, ← isZeroOf_countLoanShr_iff]
      exact IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ') hlook hupd huniq
        (by simp [Val.countLoanShr, hne])
  have hc_br : ∀ ℓ', Ω'.containsBorrowShrRes ℓ' ↔ Ω.containsBorrowShrRes ℓ' := fun ℓ' =>
    hnot_iff <| by
      rw [← isZeroOf_countBorrowShrRes_iff, ← isZeroOf_countBorrowShrRes_iff]
      exact IsZeroOf.iff_of_update_eq (valHoleAdditive_countBorrowShrRes ℓ') hlook hupd huniq rfl
  have hc_shr₀ : Ω.containsLoanShr ℓ :=
    (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
      (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]))
  have ⟨hno_lm, hno_bm⟩ := hwf.wf.noMixedLoans ℓ hc_shr₀
  have hno_lm' : ¬ Ω'.containsLoanMut ℓ := by
    have hiff := isZeroOf_iff_not_exists (cnt := Val.countLoanMut ℓ) (pred := Val.containsLoanMut ℓ)
      (Ω := Ω') (fun _ => Val.containsLoanMut_iff_countLoanMut_pos)
    have hiff₀ := isZeroOf_iff_not_exists (cnt := Val.countLoanMut ℓ) (pred := Val.containsLoanMut ℓ)
      (Ω := Ω) (fun _ => Val.containsLoanMut_iff_countLoanMut_pos)
    exact hiff.mp ((IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ).toHoleAdditive hlook hupd huniq rfl).mpr
      (hiff₀.mpr hno_lm))
  have hno_bm' : ¬ Ω'.containsBorrowMut ℓ :=
    isZeroOf_countBorrowMut_iff.mp
      ((IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ).toHoleAdditive hlook hupd huniq rfl).mpr
        (isZeroOf_countBorrowMut_iff.mpr hno_bm))
  have hno_vals' : ¬ (∃ id w, Ω' id = some w ∧ w.containsLoan ℓ = Bool.true) ∧
      ¬ (∃ B ∈ Ω'.abs, B.containsValsLoan ℓ = Bool.true) := by
    constructor
    · rintro ⟨id, w, hg, hc⟩
      rcases (valContainsLoan_iff_four w ℓ).mp hc with h1 | h2 | h3 | h4
      · exact hno_shr' (.inl ⟨id, w, hg, h1⟩)
      · exact hnoBor ((hc_br ℓ).mp (.inl ⟨id, w, hg, h2⟩))
      · exact hno_lm' (.inl ⟨id, w, hg, h3⟩)
      · exact hno_bm' (.inl ⟨id, w, hg, h4⟩)
    · rintro ⟨B, hB, hc⟩
      simp only [RegionAbs.containsValsLoan, List.any_eq_true] at hc
      obtain ⟨w, hw, hcw⟩ := hc
      rcases (valContainsLoan_iff_four w ℓ).mp hcw with h1 | h2 | h3 | h4
      · exact hno_shr' (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, h1⟩⟩)
      · exact hnoBor ((hc_br ℓ).mp (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, h2⟩⟩))
      · exact hno_lm' (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, h3⟩⟩)
      · exact hno_bm' (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, h4⟩⟩)
  exact ⟨hfind, hv_no, hno_shr', hfind', hc_ne, hc_br, fun h => hnoBor ((hc_br ℓ).mp h), hno_vals'⟩

private theorem val_containsLoanShr_of_lookup_sub {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hc : u.containsLoanShr ℓ = Bool.true) :
    v.containsLoanShr ℓ = Bool.true := by
  induction vh generalizing u with
  | here => simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hc
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals cases hlook; exact ih ‹_› (by simp [Val.containsLoanShr, hc])

private theorem Val.endShrLoan_abs_props {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hty : w.ty = u.ty)
    (hlm : activeLoanMutTys w = activeLoanMutTys u)
    (hbm : activeBorrowMutTys w = activeBorrowMutTys u)
    (hbr : ∀ ℓ', w.containsBorrowShrRes ℓ' = u.containsBorrowShrRes ℓ')
    (hls : ∀ ℓ', ℓ' ≠ ℓ → w.containsLoanShr ℓ' = u.containsLoanShr ℓ') :
    v_r'.ty = v_r.ty ∧ activeLoanMutTys v_r' = activeLoanMutTys v_r ∧
      activeBorrowMutTys v_r' = activeBorrowMutTys v_r ∧
      (∀ ℓ', v_r'.containsBorrowShrRes ℓ' = v_r.containsBorrowShrRes ℓ') ∧
      (∀ ℓ', ℓ' ≠ ℓ → v_r'.containsLoanShr ℓ' = v_r.containsLoanShr ℓ') := by
  induction vh generalizing u w v_r' with
  | here =>
    simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu
    subst hvl; subst hvu; exact ⟨hty, hlm, hbm, hbr, hls⟩
  | step vh δ ih =>
    rcases hlk : v_r.lookup vh with _ | p
    · cases δ <;> simp [Val.lookup, hlk] at hvl
    · cases δ <;> simp only [Val.lookup, Val.update, hlk] at hvl hvu <;>
        cases p <;> simp only [Option.some.injEq] at hvl hvu <;> try contradiction
      all_goals
        subst hvl
        exact ih hlk hvu (by simp [Val.ty, hty]) (by simp [activeLoanMutTys, hlm])
          (by simp [activeBorrowMutTys, hty, hbm]) (fun ℓ' => by simp [Val.containsBorrowShrRes, hbr ℓ'])
          (fun ℓ' hne => by simp [Val.containsLoanShr, hls ℓ' hne])

private theorem Val.lookup_step_eq' {v : Val} {vh : ValHole} {p : Val} (δ : ValStep)
    (hlk : v.lookup vh = some p) :
    v.lookup (.step vh δ) = p.lookup (.step .here δ) := by
  cases δ <;> simp only [Val.lookup, hlk]

private theorem Val.update_step_eq' {v : Val} {vh : ValHole} {p : Val} (δ : ValStep) (w : Val)
    (hlk : v.lookup vh = some p) :
    v.update (.step vh δ) w = (p.update (.step .here δ) w).bind (v.update vh) := by
  cases δ <;> cases p <;> simp only [Val.update, Val.lookup, hlk, Option.bind_some, Option.bind_none]

/-! ### Nested `Reorg-End-SharedLoan`: inlining `.loanShr ℓ x` into `x` (`valInlineShr`) -/

/-- Replace every `.loanShr ℓ x` by `x` (`ℓ` occurs at most once in well-formed states). -/
private def valInlineShr (ℓ : Loan) : Val → Val
  | .loanShr ℓ' x => if ℓ' == ℓ then valInlineShr ℓ x else .loanShr ℓ' (valInlineShr ℓ x)
  | .pair a b => .pair (valInlineShr ℓ a) (valInlineShr ℓ b)
  | .left a τ => .left (valInlineShr ℓ a) τ
  | .right a τ => .right (valInlineShr ℓ a) τ
  | .borrowMut ℓ' a => .borrowMut ℓ' (valInlineShr ℓ a)
  | .lit l => .lit l
  | .rawPtr bi off τ => .rawPtr bi off τ
  | .bot τ => .bot τ
  | .loanMut ℓ' τ => .loanMut ℓ' τ
  | .borrowShr ℓ' τ => .borrowShr ℓ' τ
  | .borrowRes ℓ' τ => .borrowRes ℓ' τ
  | .sym σ τ => .sym σ τ
  | .symB σ τ => .symB σ τ
  | .ignored τ => .ignored τ

private theorem valInlineShr_of_not_contains {ℓ : Loan} :
    ∀ {v : Val}, v.containsLoanShr ℓ = Bool.false → valInlineShr ℓ v = v
  | .loanShr ℓ' x, h => by
    simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at h
    have hne : (ℓ' == ℓ) = Bool.false :=
      beq_false_of_ne fun he => by subst he; simp at h
    simp [valInlineShr, hne, valInlineShr_of_not_contains h.2]
  | .pair a b, h => by
    simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at h
    simp [valInlineShr, valInlineShr_of_not_contains h.1, valInlineShr_of_not_contains h.2]
  | .left a _, h | .right a _, h | .borrowMut _ a, h => by
    simp only [Val.containsLoanShr] at h; simp [valInlineShr, valInlineShr_of_not_contains h]
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .loanMut _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _
  | .sym _ _, _ | .symB _ _, _ | .ignored _, _ => rfl

private theorem valInlineShr_findSharedLoan {ℓ ℓ' : Loan} (hne : ℓ' ≠ ℓ) :
    ∀ v : Val, (valInlineShr ℓ v).findSharedLoan? ℓ' = (v.findSharedLoan? ℓ').map (valInlineShr ℓ)
  | .loanShr ℓ'' x => by
    have ih := valInlineShr_findSharedLoan hne x
    by_cases h₁ : ℓ'' = ℓ
    · subst h₁
      have : (ℓ'' == ℓ') = Bool.false := beq_false_of_ne (Ne.symm hne)
      simp [valInlineShr, Val.findSharedLoan?, this, ih]
    · by_cases h₂ : ℓ'' = ℓ'
      · subst h₂; simp [valInlineShr, Val.findSharedLoan?, h₁]
      · simp [valInlineShr, Val.findSharedLoan?, h₁, h₂, ih]
  | .pair a b => by
    have iha := valInlineShr_findSharedLoan hne a
    have ihb := valInlineShr_findSharedLoan hne b
    simp only [valInlineShr, Val.findSharedLoan?, iha, ihb]
    cases a.findSharedLoan? ℓ' <;> rfl
  | .left a _ | .right a _ | .borrowMut _ a => by
    simpa [valInlineShr, Val.findSharedLoan?] using valInlineShr_findSharedLoan hne a
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => rfl

private theorem valAllSymBs_valInlineShr (ℓ : Loan) (v : Val) :
    valAllSymBs (valInlineShr ℓ v) = valAllSymBs v := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih
  | pair _ _ iha ihb => simp [valInlineShr, valAllSymBs, iha, ihb]
  | loanShr ℓ' _ ih =>
    by_cases h : ℓ' = ℓ <;> simp [valInlineShr, h, valAllSymBs, ih]

private theorem val_countLoanShr_zero_inline {ℓ : Loan} {w : Val} (hw : w.countLoanShr ℓ = 0) :
    valInlineShr ℓ w = w :=
  valInlineShr_of_not_contains (Bool.eq_false_iff.mpr fun hc => by
    have := Val.containsLoanShr_iff_countLoanShr_pos.mp hc; omega)

private theorem val_countLoanShr_le_head {ℓ : Loan} {q p : Val} (δ : ValStep)
    (hl : q.lookup (.step .here δ) = some p) : p.countLoanShr ℓ ≤ q.countLoanShr ℓ := by
  cases δ <;> cases q <;> simp only [Val.lookup, Option.some.injEq, reduceCtorEq] at hl <;>
    subst hl <;> simp only [Val.countLoanShr] <;> omega

private theorem val_countLoanShr_le_of_lookup {ℓ : Loan} :
    ∀ {vh : ValHole} {v u : Val}, v.lookup vh = some u → u.countLoanShr ℓ ≤ v.countLoanShr ℓ
  | .here, v, u, hl => by simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
  | .step vh δ, v, u, hl => by
    rcases hq : v.lookup vh with _ | q
    · cases δ <;> simp [Val.lookup, hq] at hl
    · rw [Val.lookup_step_eq' δ hq] at hl
      exact Nat.le_trans (val_countLoanShr_le_head δ hl) (val_countLoanShr_le_of_lookup hq)

private theorem valInline_step_head {ℓ : Loan} {q p : Val} (δ : ValStep)
    (hl : q.lookup (.step .here δ) = some p) (hcnt : q.countLoanShr ℓ ≤ p.countLoanShr ℓ) :
    q.update (.step .here δ) (valInlineShr ℓ p) = some (valInlineShr ℓ q) := by
  cases δ <;> cases q <;> simp only [Val.lookup, Option.some.injEq, reduceCtorEq] at hl <;> subst hl <;>
    simp only [Val.countLoanShr] at hcnt <;>
    simp only [Val.update, Val.lookup, valInlineShr, Option.some.injEq]
  · rename_i a b; rw [val_countLoanShr_zero_inline (w := b) (by omega)]
  · rename_i a b; rw [val_countLoanShr_zero_inline (w := a) (by omega)]
  · split at hcnt
    · omega
    · rename_i hne
      have : ¬ (_ == ℓ) = Bool.true := fun h => hne (by rw [beq_iff_eq] at h ⊢; exact h.symm)
      simp [this]

/-- Updating the unique `.loanShr ℓ x` node to its payload is `valInlineShr ℓ`. -/
private theorem valInlineShr_eq_of_update_gen {ℓ : Loan} :
    ∀ {vh : ValHole} {v p v' : Val}, v.lookup vh = some p →
      v.update vh (valInlineShr ℓ p) = some v' → v.countLoanShr ℓ ≤ p.countLoanShr ℓ →
      v' = valInlineShr ℓ v
  | .here, v, p, v', hl, hu, _ => by
    simp only [Val.lookup, Option.some.injEq] at hl; subst hl
    simpa [Val.update] using hu.symm
  | .step vh δ, v, p, v', hl, hu, hcnt => by
    rcases hq : v.lookup vh with _ | q
    · cases δ <;> simp [Val.lookup, hq] at hl
    · rw [Val.lookup_step_eq' δ hq] at hl
      rw [Val.update_step_eq' δ _ hq] at hu
      have hpq := val_countLoanShr_le_head (ℓ := ℓ) δ hl
      have hqv := val_countLoanShr_le_of_lookup (ℓ := ℓ) hq
      rw [valInline_step_head δ hl (by omega), Option.bind_some] at hu
      exact valInlineShr_eq_of_update_gen hq hu (by omega)

private theorem valMatches_inline {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} {ℓ : Loan} :
    ∀ {v : Val} {u : LLBC.Val} {hv : DataVal},
      ValMatchesLLBCShr L S ρ v u hv S_sym →
      v.containsBorrowShrRes ℓ = Bool.false →
      ValMatchesLLBCShr L (S.put ℓ none) ρ (valInlineShr ℓ v) u hv S_sym
  | .loanShr ℓ' x, u, hv, ⟨hS, hm⟩, hb => by
    have ih := valMatches_inline hm (by simpa [Val.containsBorrowShrRes] using hb)
    by_cases he : ℓ' = ℓ
    · subst he; simpa [valInlineShr] using ih
    · have hb' : (ℓ' == ℓ) = Bool.false := beq_false_of_ne he
      simp only [valInlineShr, hb', Bool.false_eq_true, ↓reduceIte]
      exact ⟨by rw [ShrCtx.put_ne _ _ he]; exact hS, ih⟩
  | .pair a b, u, hv, ⟨u₀, u₁, h₀, h₁, hu, hhv, hm₀, hm₁⟩, hb => by
    simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hb
    exact ⟨u₀, u₁, h₀, h₁, hu, hhv, valMatches_inline hm₀ hb.1, valMatches_inline hm₁ hb.2⟩
  | .left a _, u, hv, ⟨u₀, τ', h₀, hu, hsz, hhv, hm⟩, hb =>
    ⟨u₀, τ', h₀, hu, hsz, hhv, valMatches_inline hm (by simpa [Val.containsBorrowShrRes] using hb)⟩
  | .right a _, u, hv, ⟨u₀, τ', h₀, hu, hsz, hhv, hm⟩, hb =>
    ⟨u₀, τ', h₀, hu, hsz, hhv, valMatches_inline hm (by simpa [Val.containsBorrowShrRes] using hb)⟩
  | .borrowMut _ a, u, hv, ⟨u₀, hu, hm⟩, hb =>
    ⟨u₀, hu, valMatches_inline hm (by simpa [Val.containsBorrowShrRes] using hb)⟩
  | .borrowShr ℓ' _, u, hv, ⟨u_pl, hu, hS⟩, hb | .borrowRes ℓ' _, u, hv, ⟨u_pl, hu, hS⟩, hb => by
    have hne : ℓ' ≠ ℓ := fun he => by subst he; simp [Val.containsBorrowShrRes] at hb
    exact ⟨u_pl, hu, by rw [ShrCtx.put_ne _ _ hne]; exact hS⟩
  | .lit _, _, _, h, _ | .rawPtr _ _ _, _, _, h, _ | .bot _, _, _, h, _ | .loanMut _ _, _, _, h, _
  | .sym _ _, _, _, h, _ | .symB _ _, _, _, h, _ | .ignored _, _, _, h, _ => h

private theorem evalVal_inline {Ω Ω' : State} {ρ : DataEnv} {ℓ : Loan}
    (hfind : ∀ ℓ' w, ℓ' ≠ ℓ → Ω.findSharedLoanVal? ℓ' = some w →
      Ω'.findSharedLoanVal? ℓ' = some (valInlineShr ℓ w))
    (hglob : ∀ ℓ' w, Ω.findSharedLoanVal? ℓ' = some w → w.containsBorrowShrRes ℓ = Bool.false) :
    ∀ {v : Val} {hv? : Option DataVal}, EvalValData Ω ρ v hv? → v.containsBorrowShrRes ℓ = Bool.false →
      EvalValData Ω' ρ (valInlineShr ℓ v) hv? := by
  intro v hv? hev
  induction hev with
  | lit l => intro _; exact .lit l
  | rawPtr bi off τ => intro _; exact .rawPtr bi off τ
  | sym σ τ => intro _; exact .sym σ τ
  | symB σ τ => intro _; exact .symB σ τ
  | pair _ _ ih₀ ih₁ =>
    intro hb; simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hb
    exact .pair (ih₀ hb.1) (ih₁ hb.2)
  | left τ _ ih => intro hb; exact .left τ (ih (by simpa [Val.containsBorrowShrRes] using hb))
  | right τ _ ih => intro hb; exact .right τ (ih (by simpa [Val.containsBorrowShrRes] using hb))
  | borrowMut ℓ' _ ih => intro hb; exact .borrowMut ℓ' (ih (by simpa [Val.containsBorrowShrRes] using hb))
  | loanShr ℓ' _ ih =>
    intro hb
    have ih' := ih (by simpa [Val.containsBorrowShrRes] using hb)
    by_cases he : ℓ' = ℓ
    · subst he; simpa [valInlineShr] using ih'
    · have hb' : (ℓ' == ℓ) = Bool.false := beq_false_of_ne he
      simp only [valInlineShr, hb', Bool.false_eq_true, ↓reduceIte]
      exact .loanShr ℓ' ih'
  | @borrowShr ℓ' τ w _ hf _ ih =>
    intro hb
    have hne : ℓ' ≠ ℓ := fun he => by subst he; simp [Val.containsBorrowShrRes] at hb
    exact .borrowShr τ (hfind ℓ' w hne hf) (ih (hglob ℓ' w hf))
  | @borrowRes ℓ' τ w _ hf _ ih =>
    intro hb
    have hne : ℓ' ≠ ℓ := fun he => by subst he; simp [Val.containsBorrowShrRes] at hb
    exact .borrowRes τ (hfind ℓ' w hne hf) (ih (hglob ℓ' w hf))
  | bot τ => intro _; exact .bot τ
  | loanMut ℓ' τ => intro _; exact .loanMut ℓ' τ
  | ignored τ => intro _; exact .ignored τ

private theorem countLoanShr_pos_of_contains {ℓ : Loan} {v : Val} (h : v.containsLoanShr ℓ = Bool.true) :
    1 ≤ v.countLoanShr ℓ := Val.containsLoanShr_iff_countLoanShr_pos.mp h

private theorem le_listSumCnt_of_mem {cnt : Val → Nat} :
    ∀ {vs : List Val} {z : Val}, z ∈ vs → cnt z ≤ listSumCnt cnt vs
  | [], _, h => nomatch h
  | x :: xs, z, h => by
    have ih : z ∈ xs → cnt z ≤ listSumCnt cnt xs := fun h' => le_listSumCnt_of_mem h'
    simp only [listSumCnt, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := ih h'; omega

private theorem le_absSumCnt_of_mem {cnt : Val → Nat} :
    ∀ {As : List RegionAbs} {B : RegionAbs} {z : Val}, B ∈ As → z ∈ B.vals → cnt z ≤ absSumCnt cnt As
  | [], _, _, h, _ => nomatch h
  | A :: As, B, z, hB, hz => by
    have ih : B ∈ As → cnt z ≤ absSumCnt cnt As := fun h' => le_absSumCnt_of_mem h' hz
    simp only [absSumCnt, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp hB with rfl | h'
    · have := le_listSumCnt_of_mem (cnt := cnt) hz; omega
    · have := ih h'; omega

private theorem env_other_count_zero {Ω : State} {ℓ : Loan} {id₀ id : Ident} {v_r w : Val}
    (hu : Ω.UniqueLoanShr) (hid₀ : Ω id₀ = some v_r) (hpos : 1 ≤ v_r.countLoanShr ℓ)
    (hne : id ≠ id₀) (hw : Ω id = some w) : w.countLoanShr ℓ = 0 :=
  (hu ℓ).2.1 id₀ id v_r w (Ne.symm hne) hid₀ hw hpos

private theorem abs_count_zero {Ω : State} {ℓ : Loan} {id₀ : Ident} {v_r : Val}
    (hu : Ω.UniqueLoanShr) (hid₀ : Ω id₀ = some v_r) (hpos : 1 ≤ v_r.countLoanShr ℓ)
    {B : RegionAbs} (hB : B ∈ Ω.abs) {z : Val} (hz : z ∈ B.vals) : z.countLoanShr ℓ = 0 := by
  have hcross := (hu ℓ).2.2.2
  cases hc : z.countLoanShr ℓ with
  | zero => rfl
  | succ n => exact absurd ⟨⟨id₀, v_r, hid₀, hpos⟩,
      Nat.le_trans (by omega) (le_absSumCnt_of_mem (cnt := Val.countLoanShr ℓ) hB hz)⟩ hcross

private theorem findSharedLoanVal_inline_env {Ω : State} {ℓ ℓ' : Loan} {id₀ : Ident} {v_r : Val}
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.set id₀ (valInlineShr ℓ v_r)).UniqueLoanShr)
    (hid₀ : Ω id₀ = some v_r) (hpos : 1 ≤ v_r.countLoanShr ℓ) (hne : ℓ' ≠ ℓ) :
    (Ω.set id₀ (valInlineShr ℓ v_r)).findSharedLoanVal? ℓ' =
      (Ω.findSharedLoanVal? ℓ').map (valInlineShr ℓ) := by
  have hz_other : ∀ id w x, id ≠ id₀ → Ω id = some w → w.findSharedLoan? ℓ' = some x →
      valInlineShr ℓ x = x := fun id w x hne' hw hx =>
    valInlineShr_of_not_contains (Bool.eq_false_iff.mpr fun hc => by
      have := countLoanShr_pos_of_contains (containsLoanShr_of_val_findSharedLoan? hx hc)
      have := env_other_count_zero hu hid₀ hpos hne' hw; omega)
  have hz_abs : ∀ B z x, B ∈ Ω.abs → z ∈ B.vals → z.findSharedLoan? ℓ' = some x →
      valInlineShr ℓ x = x := fun B z x hB hz hx =>
    valInlineShr_of_not_contains (Bool.eq_false_iff.mpr fun hc => by
      have := countLoanShr_pos_of_contains (containsLoanShr_of_val_findSharedLoan? hx hc)
      have := abs_count_zero hu hid₀ hpos hB hz; omega)
  cases hfo : Ω.findSharedLoanVal? ℓ' with
  | some x =>
    rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mp hfo with
      ⟨id, z, hz, hzf⟩ | ⟨B, hB, z, hzm, hzf⟩
    · by_cases hid : id = id₀
      · subst hid; rw [hid₀] at hz; cases hz
        refine (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inl ⟨id, valInlineShr ℓ v_r, ?_, ?_⟩)
        · rw [State.set_self]
        · simp [valInlineShr_findSharedLoan hne, hzf]
      · refine (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inl ⟨id, z, ?_, ?_⟩)
        · rw [State.set_ne _ _ hid]; exact hz
        · rw [hzf, hz_other id z x hid hz hzf]
    · exact (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
        (.inr ⟨B, hB, z, hzm, by rw [hzf, hz_abs B z x hB hzm hzf]⟩)
  | none =>
    cases hfn : (Ω.set id₀ (valInlineShr ℓ v_r)).findSharedLoanVal? ℓ' with
    | none => rfl
    | some w =>
      exfalso
      rcases (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mp hfn with
        ⟨id, z, hz, hzf⟩ | ⟨B, hB, z, hzm, hzf⟩
      · by_cases hid : id = id₀
        · subst hid; rw [State.set_self] at hz; cases hz
          rw [valInlineShr_findSharedLoan hne] at hzf
          cases hx : v_r.findSharedLoan? ℓ' with
          | none => rw [hx] at hzf; cases hzf
          | some x =>
            have := (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id, v_r, hid₀, hx⟩)
            rw [hfo] at this; cases this
        · rw [State.set_ne _ _ hid] at hz
          have := (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id, z, hz, hzf⟩)
          rw [hfo] at this; cases this
      · have := (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨B, hB, z, hzm, hzf⟩)
        rw [hfo] at this; cases this

private theorem listSumCnt_split_idx (cnt : Val → Nat) :
    ∀ (vs : List Val) (idx : Nat) (hlt : idx < vs.length),
      cnt vs[idx] + listSumCnt cnt (vs.set idx (.lit .unit)) =
        cnt (.lit .unit) + listSumCnt cnt vs
  | [], _, hlt => nomatch hlt
  | x :: xs, 0, _ => by simp [listSumCnt]; omega
  | x :: xs, idx + 1, hlt => by
    have ih := listSumCnt_split_idx cnt xs idx (Nat.lt_of_succ_lt_succ hlt)
    simp only [List.getElem_cons_succ, List.set_cons_succ, listSumCnt, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem le_absSumCnt_of_mem_list (cnt : Val → Nat) :
    ∀ {As : List RegionAbs} {D : RegionAbs}, D ∈ As → listSumCnt cnt D.vals ≤ absSumCnt cnt As
  | [], _, h => nomatch h
  | X :: Xs, D, h => by
    have ih : D ∈ Xs → listSumCnt cnt D.vals ≤ absSumCnt cnt Xs := fun h' => le_absSumCnt_of_mem_list cnt h'
    simp only [absSumCnt, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := ih h'; omega

private theorem absSumCnt_split_mem (cnt : Val → Nat) :
    ∀ {As : List RegionAbs} {A B : RegionAbs},
      (As.map RegionAbs.absId).Nodup → A ∈ As → B ∈ As → A.absId ≠ B.absId →
      listSumCnt cnt A.vals + listSumCnt cnt B.vals ≤ absSumCnt cnt As
  | [], _, _, _, hA, _, _ => nomatch hA
  | C :: Cs, A, B, hnd, hA, hB, hne => by
    have ih : A ∈ Cs → B ∈ Cs → listSumCnt cnt A.vals + listSumCnt cnt B.vals ≤ absSumCnt cnt Cs :=
      fun hA' hB' => absSumCnt_split_mem cnt (List.nodup_cons.mp hnd).2 hA' hB' hne
    simp only [absSumCnt, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp hA with rfl | hA'
    · rcases List.mem_cons.mp hB with rfl | hB'
      · exact absurd rfl hne
      · have h0 := le_absSumCnt_of_mem_list cnt hB'
        simp only [absSumCnt] at h0; omega
    · rcases List.mem_cons.mp hB with rfl | hB'
      · have h0 := le_absSumCnt_of_mem_list cnt hA'
        simp only [absSumCnt] at h0; omega
      · have := ih hA' hB'; omega

private theorem findSharedLoanVal_inline_abs {Ω : State} {ℓ ℓ' : Loan} {A : RegionAbs}
    {idx : Nat} {v_r : Val}
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup)
    (hu : Ω.UniqueLoanShr)
    (hu' : (Ω.updateAbsVals A.absId (A.vals.set idx (valInlineShr ℓ v_r))).UniqueLoanShr)
    (hA : A ∈ Ω.abs) (hlt : idx < A.vals.length) (hidx : A.vals[idx] = v_r)
    (hpos : 1 ≤ v_r.countLoanShr ℓ) (hne : ℓ' ≠ ℓ) :
    (Ω.updateAbsVals A.absId (A.vals.set idx (valInlineShr ℓ v_r))).findSharedLoanVal? ℓ' =
      (Ω.findSharedLoanVal? ℓ').map (valInlineShr ℓ) := by
  let Ω' := Ω.updateAbsVals A.absId (A.vals.set idx (valInlineShr ℓ v_r))
  have habs_pos : 1 ≤ absSumCnt (Val.countLoanShr ℓ) Ω.abs :=
    Nat.le_trans hpos (hidx ▸ le_absSumCnt_of_mem (cnt := Val.countLoanShr ℓ) hA (List.getElem_mem hlt))
  have hz_env : ∀ id w x, Ω id = some w → w.findSharedLoan? ℓ' = some x → valInlineShr ℓ x = x :=
    fun id w x hw hx => valInlineShr_of_not_contains (Bool.eq_false_iff.mpr fun hc =>
      (hu ℓ).2.2.2 ⟨⟨id, w, hw, countLoanShr_pos_of_contains (containsLoanShr_of_val_findSharedLoan? hx hc)⟩, habs_pos⟩)
  have hz_other_abs : ∀ B z x, B ∈ Ω.abs → B.absId ≠ A.absId → z ∈ B.vals →
      z.findSharedLoan? ℓ' = some x → valInlineShr ℓ x = x := fun B z x hB hne_id hz hx =>
    valInlineShr_of_not_contains (Bool.eq_false_iff.mpr fun hc => by
      have hpz := countLoanShr_pos_of_contains (containsLoanShr_of_val_findSharedLoan? hx hc)
      have h1 := le_listSumCnt_of_mem (cnt := Val.countLoanShr ℓ) (hidx ▸ List.getElem_mem hlt)
      have h2 := le_listSumCnt_of_mem (cnt := Val.countLoanShr ℓ) hz
      have h3 := absSumCnt_split_mem (Val.countLoanShr ℓ) hnd hA hB hne_id.symm
      have h4 := (hu ℓ).2.2.1; omega)
  have hz_other_idx : ∀ j (hj : j < A.vals.length) x, j ≠ idx →
      A.vals[j].findSharedLoan? ℓ' = some x → valInlineShr ℓ x = x := fun j hj x hne_j hx =>
    valInlineShr_of_not_contains (Bool.eq_false_iff.mpr fun hc => by
      have hpz := countLoanShr_pos_of_contains (containsLoanShr_of_val_findSharedLoan? hx hc)
      have hmem_set : A.vals[j] ∈ A.vals.set idx (.lit .unit) :=
        List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp [List.getElem_set_ne (Ne.symm hne_j)]⟩
      have h1 := le_listSumCnt_of_mem (cnt := Val.countLoanShr ℓ) hmem_set
      have h2 := listSumCnt_split_idx (Val.countLoanShr ℓ) A.vals idx hlt
      have h3 := le_absSumCnt_of_mem_list (Val.countLoanShr ℓ) hA
      have h4 := (hu ℓ).2.2.1
      simp only [hidx, Val.countLoanShr] at h2; omega)
  cases hfo : Ω.findSharedLoanVal? ℓ' with
  | some x =>
    rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mp hfo with
      ⟨id, z, hz, hzf⟩ | ⟨B, hB, z, hzm, hzf⟩
    · exact (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
        (.inl ⟨id, z, hz, by rw [hzf, hz_env id z x hz hzf]⟩)
    · by_cases hBid : B.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId hnd hB hA hBid; subst B
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hzm
        refine (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
          (.inr ⟨{ A with vals := A.vals.set idx (valInlineShr ℓ v_r) }, ?_, ?_⟩)
        · dsimp only [Ω', State.updateAbsVals]
          simpa using List.mem_map_of_mem (f := fun C => if C.absId == A.absId then
            { C with vals := A.vals.set idx (valInlineShr ℓ v_r) } else C) hB
        · by_cases hj_eq : j = idx
          · subst hj_eq; refine ⟨valInlineShr ℓ v_r, ?_, ?_⟩
            · exact List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp⟩
            · simp [valInlineShr_findSharedLoan hne, ← hidx, hzf]
          · refine ⟨A.vals[j], ?_, by rw [hzf, hz_other_idx j hj x hj_eq hzf]⟩
            exact List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp [List.getElem_set_ne (Ne.symm hj_eq)]⟩
      · refine (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inr ⟨B, ?_, z, hzm,
          by rw [hzf, hz_other_abs B z x hB hBid hzm hzf]⟩)
        dsimp only [Ω', State.updateAbsVals]
        have hm := List.mem_map_of_mem (f := fun C => if C.absId == A.absId then
          { C with vals := A.vals.set idx (valInlineShr ℓ v_r) } else C) hB
        simpa [beq_false_of_ne hBid] using hm
  | none =>
    cases hfn : Ω'.findSharedLoanVal? ℓ' with
    | none => rfl
    | some w =>
      exfalso
      rcases (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mp hfn with
        ⟨id, z, hz, hzf⟩ | ⟨B', hB', z, hzm, hzf⟩
      · have := (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id, z, hz, hzf⟩)
        rw [hfo] at this; cases this
      · dsimp only [Ω', State.updateAbsVals] at hB'
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB'
        by_cases hBid : B₀.absId = A.absId
        · have hBA := abs_eq_of_nodup_absId hnd hB₀ hA hBid; subst B₀
          simp only [beq_self_eq_true, ↓reduceIte] at hzm
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hzm
          have hj₀ : j < A.vals.length := by simpa using hj
          by_cases hj_eq : j = idx
          · subst hj_eq; simp only [List.getElem_set_self, valInlineShr_findSharedLoan hne] at hzf
            cases hx : v_r.findSharedLoan? ℓ' with
            | none => rw [hx] at hzf; cases hzf
            | some x =>
              have := (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr
                (.inr ⟨A, hB₀, v_r, hidx ▸ List.getElem_mem (l := A.vals) hj₀, hx⟩)
              rw [hfo] at this; cases this
          · simp only [List.getElem_set_ne (Ne.symm hj_eq)] at hzf
            have := (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr
              (.inr ⟨A, hB₀, A.vals[j], List.getElem_mem (l := A.vals) hj₀, hzf⟩)
            rw [hfo] at this; cases this
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hzm
          have := (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨B₀, hB₀, z, hzm, hzf⟩)
          rw [hfo] at this; cases this

private theorem endShrLoan_L_ext {Ω Ω' : State} {h : Hole} {ℓ ℓ' : Loan} {v : Val}
    (hall : Ω.AllUniqueAbs)
    (hlook : Ω.lookup h = some (.loanShr ℓ v)) (hupd : Ω.update h v = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hfacts : EndShrLoanPureFacts Ω Ω' ℓ v)
    {L : Loan → LLBC.Loan} {L_ext : Loan → Option LLBC.Loan} {ℓ_pl : LLBC.Loan}
    (hL_ext : ∀ ℓ₀ ℓ_pl₀, L_ext ℓ₀ = some ℓ_pl₀ →
      Ω.containsLoan ℓ₀ ∧ ¬ Ω.containsLoanShr ℓ₀ ∧ ¬ Ω.containsLoanMut ℓ₀ ∧ L ℓ₀ = ℓ_pl₀)
    (hLe : L_ext ℓ' = some ℓ_pl) :
    Ω'.containsLoan ℓ' ∧ ¬ Ω'.containsLoanShr ℓ' ∧ ¬ Ω'.containsLoanMut ℓ' ∧ L ℓ' = ℓ_pl := by
  obtain ⟨hcl, hncs, hncm, heq⟩ := hL_ext ℓ' ℓ_pl hLe
  have hℓ_shr : Ω.containsLoanShr ℓ :=
    (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
      (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]))
  have hne : ℓ' ≠ ℓ := fun he => hncs (he ▸ hℓ_shr)
  have hncm' : ¬ Ω'.containsLoanMut ℓ' := by
    have hiff := isZeroOf_iff_not_exists (cnt := Val.countLoanMut ℓ') (pred := Val.containsLoanMut ℓ')
      (Ω := Ω') (fun _ => Val.containsLoanMut_iff_countLoanMut_pos)
    have hiff₀ := isZeroOf_iff_not_exists (cnt := Val.countLoanMut ℓ') (pred := Val.containsLoanMut ℓ')
      (Ω := Ω) (fun _ => Val.containsLoanMut_iff_countLoanMut_pos)
    exact hiff.mp ((IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ').toHoleAdditive
      hlook hupd huniq rfl).mpr (hiff₀.mpr hncm))
  have hcl' : Ω'.containsLoan ℓ' := by
    by_cases hv_cl : v.containsLoan ℓ' = Bool.true
    · obtain ⟨_, hlk'⟩ := State.update_lookup_self hlook v
      rw [hupd] at hlk'
      exact State.containsLoan_of_lookup (Option.some.inj hlk'.1 ▸ hlk'.2) hv_cl
    · have hv_cl_f : v.containsLoan ℓ' = Bool.false := Bool.eq_false_iff.mpr hv_cl
      have hu_cl_f : (Val.loanShr ℓ v).containsLoan ℓ' = Bool.false := by simp [Val.containsLoan, hne, hv_cl_f]
      cases hia : h.insideAbs with
      | false =>
        obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
        rcases hcl with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
        · by_cases hid : id' = id₀
          · subst hid; rw [hget] at hg; cases hg
            exact .inl ⟨id', v_r', State.set_self .., containsLoan_of_val_lookup_update_false hvl hvu hu_cl_f hc⟩
          · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
        · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
      | true =>
        obtain ⟨absId, idx, A, v_r, v_r', _, hfA, hidx, _, hvl, hvu, rfl⟩ :=
          abs_lookup_update_of_insideAbs_true hia hlook hupd
        have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hfA
        have hAid : A.absId = absId :=
          beq_iff_eq.mp (List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hfA)
        rcases hcl with ⟨id', u', hg, hc⟩ | ⟨B₀, hB₀, hc⟩
        · exact .inl ⟨id', u', hg, hc⟩
        · refine .inr ⟨if B₀.absId == absId then { B₀ with vals := A.vals.set idx v_r' } else B₀,
            List.mem_map_of_mem hB₀, ?_⟩
          by_cases hBid : B₀.absId = absId
          · have hBA := abs_eq_of_nodup_absId hall hB₀ hA (hBid.trans hAid.symm); subst B₀
            simp only [beq_self_eq_true, ↓reduceIte, hBid, RegionAbs.containsLoan,
              RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan, Bool.or_eq_true] at hc ⊢
            rcases hc with hc_v | hc_kp
            · rw [List.any_eq_true] at hc_v
              obtain ⟨z, hz, hcz⟩ := hc_v
              obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
              by_cases hj : j = idx
              · subst hj
                rw [getElem?_pos A.vals j hj_lt, hj_eq] at hidx; cases hidx
                exact Or.inl (List.any_eq_true.mpr ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp⟩,
                  containsLoan_of_val_lookup_update_false hvl hvu hu_cl_f hcz⟩)
              · exact Or.inl (List.any_eq_true.mpr ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt,
                  by simp [List.getElem_set_ne (Ne.symm hj), hj_eq]⟩, hcz⟩)
            · exact Or.inr hc_kp
          · simp [beq_false_of_ne hBid, hc]
  exact ⟨hcl', fun hc => hncs ((hfacts.containsLoanShrNe ℓ' hne).mp hc), hncm', heq⟩

private theorem InterpAbs.congr_shrCtx_vals {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx}
    {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF} {f_out : FracMap}
    (hS : ∀ ℓ, A.containsValsLoan ℓ = Bool.true → S' ℓ = S ℓ)
    (hq : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) :
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt M L S' S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out := by
  have hcl_vals_of_shr : ∀ ℓ, A.containsLoanShr ℓ = Bool.true → A.containsValsLoan ℓ = Bool.true := fun ℓ hc => by
    simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
    simp only [RegionAbs.containsValsLoan, List.any_eq_true]
    obtain ⟨v, hv, hcv⟩ := hc
    exact ⟨v, hv, Val.containsLoan_of_containsLoanShr hcv⟩
  have hcl_vals_of_br : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true → A.containsValsLoan ℓ = Bool.true := fun ℓ hc => by
    simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc
    simp only [RegionAbs.containsValsLoan, List.any_eq_true]
    obtain ⟨v, hv, hcv⟩ := hc
    exact ⟨v, hv, (valContainsLoan_iff_four v ℓ).mpr (.inr (.inl hcv))⟩
  dsimp only [InterpAbs]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in ⟨%hnodup, %hcov⟩ Hshr Hraw Hpsh Hpsi
    have Hshr' : shrTokBag (GF := GF) γt L S' q_req ls_in ⊢ shrTokBag γt L S q_req ls_in :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome => hS ℓ (hcl_vals_of_shr ℓ (hq ℓ hsome))
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hrel $$ %hp %ls_in %⟨hnodup, hcov⟩ Hshr0 Hraw Hpsh Hpsi with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro
    iexists ls_out; isplitl []; · ipureintro; exact hls_out
    have Hshrout' : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        (hS ℓ (hcl_vals_of_br ℓ (by rw [← hfout]; exact hsome))).symm
    isplitl [Hshr_out]; · iapply Hshrout'; iexact Hshr_out
    · iexact Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Φ_panic %Ψ %ls_in ⟨%hlen, %hnodup, %hcov⟩ Hwp Hmut Hpmut Hpm Hshr Hraw Hpsh Hpsi
    have Hshr' : shrTokBag (GF := GF) γt L S' q_req ls_in ⊢ shrTokBag γt L S q_req ls_in :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome => hS ℓ (hcl_vals_of_shr ℓ (hq ℓ hsome))
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hfun $$ %loanHVs %Φ_panic %Ψ %ls_in %⟨hlen, hnodup, hcov⟩ Hwp Hmut Hpmut Hpm Hshr0 Hraw Hpsh Hpsi with
      ⟨%retHVs, %ls_out, ⟨%hret, %hnodup_out, %hcov_out⟩, HΨ, Hout, Hpout, Hshr_out, Hpso⟩
    imodintro
    iexists retHVs, ls_out; isplitl []; · ipureintro; exact ⟨hret, hnodup_out, hcov_out⟩
    have Hshrout' : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        (hS ℓ (hcl_vals_of_br ℓ (by rw [← hfout]; exact hsome))).symm
    iframe HΨ Hout Hpout Hpso
    iapply Hshrout'; iexact Hshr_out

private theorem OwnAbsList.congr_shrCtx_vals {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs}
    (hS : ∀ A ∈ abs, ∀ ℓ, A.containsValsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut abs ⊢
      OwnAbsList γt M L S' S_sym ρ fracsReq fracsOut abs := by
  dsimp only [OwnAbsList]
  refine BI.BigSepL.bigSepL_mono fun {k A} hget => ?_
  have hA := List.mem_of_getElem? hget
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  isplitl []
  · iapply (TriplesAddrAgree.transfer fun ℓ_s p ℓ hT => by
      obtain ⟨z, hz, hzt⟩ := hT
      refine ⟨ℓ_s, ℓ, ⟨z, hz, hzt⟩, rfl, rfl, hS A hA ℓ_s ?_⟩
      simp only [RegionAbs.containsValsLoan, List.any_eq_true]
      exact ⟨z, hz, Val.containsLoan_of_containsLoanShr (valShrTriples_containsLoanShr hzt).1⟩) $$ Hag
  iexists v_back, rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; exact ⟨hlook, hq⟩
  iframe Hraw Hpsh Hpmh
  · iapply (InterpAbs.congr_shrCtx_vals (GF := GF) (hS A hA) hq); iexact Hinterp

private theorem endSharedLoan_finish {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym_old S_sym : SymCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv loanFracsEnv loanFracsEnv' : Ident → FracMap}
    {fracsReq' fracsOut : AbsId → FracMap} {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω Ω' : State} {ρ : SemEnv Eff} {h : Hole} {ℓ : Loan} {v : Val}
    (hExt' : ExtSymCtxPin S_sym_ext S_sym Ω')
    (hwf : ReorgWF Ω ρ) (hwf' : ReorgWF Ω' ρ)
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hupd : Ω.update h v = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hfacts : EndShrLoanPureFacts Ω Ω' ℓ v)
    (hfind_inline : ∀ ℓ', ℓ' ≠ ℓ →
      Ω'.findSharedLoanVal? ℓ' = (Ω.findSharedLoanVal? ℓ').map (valInlineShr ℓ))
    (hnd' : (Ω'.abs.map RegionAbs.absId).Nodup)
    (hsb_nd' : (stateValSymBs Ω').Nodup)
    (hsb_dom' : ∀ σ ∈ stateValSymBs Ω', (S_sym σ).isSome = Bool.true)
    (hproj_dom' : ∀ B ∈ Ω'.abs, ∀ p ∈ B.projs, (S_sym p.symId).isSome = Bool.true)
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ', (f_pool ℓ').isSome = Bool.true → ℓ' ∈ ls_pool)
    (hpool_res : ∀ ℓ', Ω.containsLoanShr ℓ' → optFracIsPos (f_pool ℓ'))
    (hshr_e : ∀ ℓ', (∃ id' u', Ω id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) →
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) ℓ' =
        foldEnvFrac Ω.env loanFracsEnv ℓ')
    (hqt : ∀ ℓ' q', qTargets ℓ' = some q' → Ω.containsBorrowShrRes ℓ' ∧ ¬ Ω.containsLoanShr ℓ' ∧
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) ℓ' = some q')
    (hS : ∀ ℓ', (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv)
      (foldAbsFrac Ω.abs fracsOut)) ℓ').isSome = Bool.true → (S ℓ').isSome = Bool.true)
    (hval : ∀ ℓ' v_shr, Ω.findSharedLoanVal? ℓ' = some v_shr →
      ∃ u_pl hv_s, S ℓ' = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧ ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym_old)
    (hval_sym : ∀ ℓ' w, ℓ' ≠ ℓ → Ω.findSharedLoanVal? ℓ' = some w →
      ∀ {u_pl hv_s}, ValMatchesLLBCShr L S ρ.vars w u_pl hv_s S_sym_old →
        ValMatchesLLBCShr L S ρ.vars w u_pl hv_s S_sym)
    (hagree : ShrCtxLocalEvalAgree qTargets Ω ρ.vars S)
    (hL_ext : ∀ ℓ' ℓ_pl, L_ext ℓ' = some ℓ_pl →
      Ω.containsLoan ℓ' ∧ ¬ Ω.containsLoanShr ℓ' ∧ ¬ Ω.containsLoanMut ℓ' ∧ L ℓ' = ℓ_pl)
    (hS_ext : ∀ ℓ' us, S_ext ℓ' = some us → (qTargets ℓ').isSome = Bool.true ∧ S ℓ' = some us)
    (he_ℓ : foldEnvFrac Ω'.env fracsEnv ℓ = none)
    (ho_ℓ : foldAbsFrac Ω'.abs fracsOut ℓ = none)
    (hfe_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω'.env fracsEnv ℓ' = foldEnvFrac Ω.env fracsEnv ℓ')
    (hfo_ne : ∀ ℓ', ℓ' ≠ ℓ → foldAbsFrac Ω'.abs fracsOut ℓ' = foldAbsFrac Ω.abs fracsOut ℓ')
    (hfl_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω'.env loanFracsEnv' ℓ' = foldEnvFrac Ω.env loanFracsEnv ℓ')
    (henv_shr_back : ∀ ℓ', (∃ id' u', Ω' id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) →
      ℓ' ≠ ℓ ∧ ∃ id₀ u₀, Ω id₀ = some u₀ ∧ u₀.containsLoanShr ℓ' = Bool.true)
    (hshr_a' : ∀ ℓ' B, B ∈ Ω'.abs → B.containsLoanShr ℓ' = Bool.true →
      optQpLe (fracsReq' B.absId ℓ')
        (FracMap.add (fun ℓ₀ => if ℓ₀ == ℓ then none else f_pool ℓ₀)
          (FracMap.add (foldEnvFrac Ω'.env fracsEnv) (foldAbsFrac Ω'.abs fracsOut)) ℓ')) :
    ([∗map] id' ↦ w' ∈ Ω'.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv' id' w') ∗
      OwnAbsList γt M L S S_sym ρ fracsReq' fracsOut Ω'.abs ∗
      shrTokBag γt L S (fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ') ls_pool ∗
      symRawShrBagOf γt S_sym (stateValSymBs Ω') ⊢
        ⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω' ρ S_sym_ext := by
  let S' := S.put ℓ none
  let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
  have hℓ_shr : Ω.containsLoanShr ℓ :=
    (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
      (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]))
  have hglob_no_br : ∀ ℓ' w, Ω.findSharedLoanVal? ℓ' = some w → w.containsBorrowShrRes ℓ = Bool.false :=
    fun ℓ' w hf => Bool.eq_false_iff.mpr fun hc => hnoBor (containsBorrowShrRes_of_findSharedLoanVal? hf hc)
  have hft_ℓ : FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω'.env fracsEnv)
      (foldAbsFrac Ω'.abs fracsOut)) ℓ = none := by
    have hfp : f_pool' ℓ = none := by simp [f_pool']
    dsimp only [FracMap.add]; rw [hfp, he_ℓ, ho_ℓ]; rfl
  have hft_ne : ∀ ℓ', ℓ' ≠ ℓ →
      FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω'.env fracsEnv) (foldAbsFrac Ω'.abs fracsOut)) ℓ' =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) ℓ' := by
    intro ℓ' hne; have hfp : f_pool' ℓ' = f_pool ℓ' := by simp [f_pool', hne]
    dsimp only [FracMap.add]; rw [hfp, hfe_ne ℓ' hne, hfo_ne ℓ' hne]
  have hS_env : ∀ id' w' ℓ', Ω' id' = some w' → w'.containsLoan ℓ' = Bool.true → S' ℓ' = S ℓ' :=
    fun id' w' ℓ' hg hc =>
      ShrCtx.put_ne S none (fun he => hfacts.noValsLoan'.1 ⟨id', w', hg, he ▸ hc⟩)
  have hS_abs : ∀ B ∈ Ω'.abs, ∀ ℓ', B.containsValsLoan ℓ' = Bool.true → S' ℓ' = S ℓ' :=
    fun B hB ℓ' hc =>
      ShrCtx.put_ne S none (fun he => hfacts.noValsLoan'.2 ⟨B, hB, he ▸ hc⟩)
  iintro ⟨Henv', Habs', Hpool', Hsb'⟩
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateFrameAt OwnStateWith
  iexists L, S', S_sym, uMap, fracsEnv, loanFracsEnv', fracsReq', fracsOut, f_pool', ls_pool
  isplitl []; · ipureintro; exact hExt'
  isplitl []
  · ipureintro
    refine ⟨hnd', hsb_nd', hsb_dom', hproj_dom', hls, fun ℓ' hs => ?_, fun ℓ' hc' => ?_, fun ℓ' h => ?_, hshr_a',
      fun ℓ' q' hq => ?_, fun ℓ' hs => ?_, fun ℓ' v_shr' hf' => ?_, fun ℓ' u_pl hv_s hq hS' => ?_,
      fun ℓ' ℓ_pl hLe => endShrLoan_L_ext hwf.wf.allUniqueAbs hlook hupd huniq hfacts hL_ext hLe,
      fun ℓ' us hSe => ?_⟩
    · by_cases he : ℓ' = ℓ
      · subst he; simp [f_pool'] at hs
      · exact hcov ℓ' (by simpa [f_pool', he] using hs)
    · have hne : ℓ' ≠ ℓ := fun he => hfacts.noLoanShr' (he ▸ hc')
      simpa [f_pool', hne] using hpool_res ℓ' ((hfacts.containsLoanShrNe ℓ' hne).mp hc')
    · obtain ⟨hne, h₀⟩ := henv_shr_back ℓ' h
      rw [hft_ne ℓ' hne, hfl_ne ℓ' hne]; exact hshr_e ℓ' h₀
    · obtain ⟨hbr₀, hns₀, hft₀⟩ := hqt ℓ' q' hq
      have hne : ℓ' ≠ ℓ := fun he => hns₀ (he ▸ hℓ_shr)
      exact ⟨(hfacts.containsBorrowShrResEq ℓ').mpr hbr₀,
        fun hc' => hns₀ ((hfacts.containsLoanShrNe ℓ' hne).mp hc'),
        by rw [hft_ne ℓ' hne]; exact hft₀⟩
    · have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hft_ℓ] at hs; simp at hs
      rw [hft_ne ℓ' hne] at hs; simpa [S', ShrCtx.put_ne S none hne] using hS ℓ' hs
    · have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hfacts.findSelf'] at hf'; cases hf'
      rw [hfind_inline ℓ' hne, Option.map_eq_some_iff] at hf'
      obtain ⟨w, hfw, rfl⟩ := hf'
      obtain ⟨u_pl, hv_s, hSℓ', hns, hvm⟩ := hval ℓ' w hfw
      exact ⟨u_pl, hv_s, by dsimp only [S']; rw [ShrCtx.put_ne S none hne]; exact hSℓ', hns,
        valMatches_inline (hval_sym ℓ' w hne hfw hvm) (hglob_no_br ℓ' w hfw)⟩
    · have hne : ℓ' ≠ ℓ := fun he => by subst he; simp [S'] at hS'
      dsimp only [S'] at hS'; rw [ShrCtx.put_ne S none hne] at hS'
      obtain ⟨w, hfw, hev⟩ := hagree ℓ' u_pl hv_s hq hS'
      refine ⟨valInlineShr ℓ w, by rw [hfind_inline ℓ' hne, hfw]; rfl, ?_⟩
      exact evalVal_inline (fun ℓ₀ w₀ hne₀ hf₀ => by rw [hfind_inline ℓ₀ hne₀, hf₀]; rfl)
        hglob_no_br hev (hglob_no_br ℓ' w hfw)
    · obtain ⟨hq_some, hS_eq⟩ := hS_ext ℓ' us hSe
      obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hq_some
      have hne : ℓ' ≠ ℓ := fun he => (hqt ℓ' q' hq').2.1 (he ▸ hℓ_shr)
      exact ⟨hq_some, by dsimp only [S']; rw [ShrCtx.put_ne S none hne]; exact hS_eq⟩
  isplitl [Henv']
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω'.env) fun {id' w'} hg =>
      OwnIdEntry.congr_shrCtx fun ℓ' hc => hS_env id' w' ℓ' hg hc) $$ Henv'
  isplitl [Habs']
  · iapply (OwnAbsList.congr_shrCtx_vals fun B hB ℓ' hc => hS_abs B hB ℓ' hc) $$ Habs'
  isplitl [Hpool']
  · iapply (shrTokBag_congr_shrCtx fun ℓ' _ hs => by
      have hne : ℓ' ≠ ℓ := fun he => by subst he; simp at hs
      exact (ShrCtx.put_ne S none hne).symm) $$ Hpool'
  · iexact Hsb'

private theorem list_flatMap_set_eq {α β : Type _} (f : α → List β) :
    ∀ (xs : List α) (i : Nat) {x y : α}, xs[i]? = some x → f y = f x →
      (xs.set i y).flatMap f = xs.flatMap f
  | [], _, _, _, h, _ => by simp at h
  | _ :: tl, 0, _, _, h, hf => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [hf]
  | hd :: tl, i + 1, _, _, h, hf => by simp [List.set_cons_succ, list_flatMap_set_eq f tl i h hf]

private theorem list_any_set_eq {α : Type _} (p : α → Bool) :
    ∀ (xs : List α) (i : Nat) {x y : α}, xs[i]? = some x → p y = p x →
      (xs.set i y).any p = xs.any p
  | [], _, _, _, h, _ => by simp at h
  | _ :: tl, 0, _, _, h, hp => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [hp]
  | hd :: tl, i + 1, _, _, h, hp => by simp [List.set_cons_succ, list_any_set_eq p tl i h hp]

private theorem endSharedLoan_abs_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω Ω' : State} {ρ : SemEnv Eff} {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : ReorgWF Ω ρ) (hia : h.insideAbs = Bool.true)
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hupd : Ω.update h v = some Ω')
    (hfresh : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn Ω) :
    OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext ⊢
      |={M}=> ⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ρ S_sym_ext := by
  have hfacts := mkEndShrLoanPureFacts hwf hlook hnoBor hupd huniq
  have hwf' := hwf.preserves_endSharedLoan hlook hnoBor hupd hfresh huniq
  obtain ⟨absId, idx, A, v_r, v_r', _, hfA, hidx, hlt, hvl, hvu, rfl⟩ :=
    abs_lookup_update_of_insideAbs_true hia hlook hupd
  have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hfA
  have hAid : A.absId = absId :=
    beq_iff_eq.mp (List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hfA)
  subst absId
  have hidx_eq : A.vals[idx] = v_r := Option.some.inj ((getElem?_pos A.vals idx hlt).symm.trans hidx)
  have hpos : 1 ≤ v_r.countLoanShr ℓ :=
    countLoanShr_pos_of_contains (val_containsLoanShr_of_lookup_sub hvl (by simp [Val.containsLoanShr]))
  have hv_r_cnt : v_r.countLoanShr ℓ ≤ 1 :=
    Nat.le_trans (le_listSumCnt_of_mem (cnt := Val.countLoanShr ℓ) (hidx_eq ▸ List.getElem_mem (l := A.vals) hlt))
      (Nat.le_trans (le_absSumCnt_of_mem_list (Val.countLoanShr ℓ) hA) (hwf.uniqueLoanShr ℓ).2.2.1)
  have hv_r'_eq : v_r' = valInlineShr ℓ v_r :=
    valInlineShr_eq_of_update_gen hvl
      (by simpa [valInlineShr, valInlineShr_of_not_contains hfacts.vNoSelf] using hvu)
      (Nat.le_trans hv_r_cnt (by simp [Val.countLoanShr]))
  have hfind_inline : ∀ ℓ', ℓ' ≠ ℓ →
      (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).findSharedLoanVal? ℓ' =
        (Ω.findSharedLoanVal? ℓ').map (valInlineShr ℓ) := fun ℓ' hne => by
    rw [hv_r'_eq]
    exact findSharedLoanVal_inline_abs hwf.wf.allUniqueAbs hwf.uniqueLoanShr
      (hv_r'_eq ▸ hwf'.uniqueLoanShr) hA hlt hidx_eq hpos hne
  obtain ⟨_, hlm_eq, hbm_eq, hbr_eq, hls_ne⟩ :=
    Val.endShrLoan_abs_props (ℓ := ℓ) hvl hvu rfl rfl rfl (fun _ => rfl)
      (fun ℓ' hne => by simp [Val.containsLoanShr, hne])
  let A' : RegionAbs := { A with vals := A.vals.set idx v_r' }
  have hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A :=
    list_flatMap_set_eq activeLoanMutTys A.vals idx hidx hlm_eq
  have hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A :=
    list_flatMap_set_eq activeBorrowMutTys A.vals idx hidx hbm_eq
  have hbshr : ∀ ℓ', A'.containsBorrowShrRes ℓ' = A.containsBorrowShrRes ℓ' := fun ℓ' =>
    list_any_set_eq (Val.containsBorrowShrRes ℓ') A.vals idx hidx (hbr_eq ℓ')
  have hlshr_eq : ∀ ℓ', ℓ' ≠ ℓ → A'.containsLoanShr ℓ' = A.containsLoanShr ℓ' := fun ℓ' hne =>
    list_any_set_eq (Val.containsLoanShr ℓ') A.vals idx hidx (hls_ne ℓ' hne)
  have hA_ls : A.containsLoanShr ℓ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r, hidx_eq ▸ List.getElem_mem (l := A.vals) hlt,
      val_containsLoanShr_of_lookup_sub hvl (by simp [Val.containsLoanShr])⟩
  let Goal : IProp GF := iprop(|={M}=> ⌜ReorgWF (Ω.updateAbsVals A.absId (A.vals.set idx v_r')) ρ⌝ ∗
    OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext
      (Ω.updateAbsVals A.absId (A.vals.set idx v_r')) ρ S_sym_ext)
  change _ ⊢ Goal
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt, Hst⟩
  icases OwnStateWith.fracs_none_of_not_containsBorrowShrRes hnoBor $$ Hst with ⟨Hst, ⟨%he_ℓ, %ho_ℓ⟩⟩
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res,
      %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    Henv, Habs, Hpool, Hsb⟩
  have hsb_eq : stateValSymBs (Ω.updateAbsVals A.absId (A.vals.set idx v_r')) = stateValSymBs Ω := by
    dsimp only [stateValSymBs, State.updateAbsVals]
    congr 1
    have hA_flat : (A.vals.set idx v_r').flatMap valAllSymBs = A.vals.flatMap valAllSymBs :=
      list_flatMap_set_eq valAllSymBs A.vals idx hidx (by rw [hv_r'_eq]; exact valAllSymBs_valInlineShr ℓ v_r)
    clear hA_ls hmut hbor hbshr hlshr_eq hfind_inline hwf' hfacts hupd hlook hnoBor
    generalize Ω.abs = abs at hnd hA
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons]
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hA with rfl | hBs
      · simp only [beq_self_eq_true, ↓reduceIte, hA_flat]
        have htail_eq : ∀ (l : List RegionAbs), (∀ C ∈ l, C.absId ≠ A.absId) →
            (l.map fun A_1 => if A_1.absId == A.absId then
                { absId := A_1.absId, regions := A_1.regions, vals := A.vals.set idx v_r',
                  projs := A_1.projs, waitsOn := A_1.waitsOn, childOutTys := A_1.childOutTys }
              else A_1).flatMap (fun A => A.vals.flatMap valAllSymBs) =
              l.flatMap fun A_1 => A_1.vals.flatMap valAllSymBs := by
          intro l hl; induction l with
          | nil => rfl
          | cons C Cs ihC =>
            simp only [List.map_cons, List.flatMap_cons, beq_false_of_ne (hl C List.mem_cons_self),
              Bool.false_eq_true, ↓reduceIte]
            rw [ihC (fun D hD => hl D (List.mem_cons_of_mem _ hD))]
        rw [htail_eq Bs fun C hC he => hnd.1 (he ▸ List.mem_map_of_mem hC)]
      · have hne : B.absId ≠ A.absId := fun he => hnd.1 (he ▸ List.mem_map_of_mem hBs)
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        rw [ih hnd.2 hBs]
  have hsb_nd' : (stateValSymBs (Ω.updateAbsVals A.absId (A.vals.set idx v_r'))).Nodup := by
    rw [hsb_eq]; exact hsb_nd
  have hsb_dom' : ∀ σ ∈ stateValSymBs (Ω.updateAbsVals A.absId (A.vals.set idx v_r')),
      (S_sym σ).isSome = Bool.true := by
    rw [hsb_eq]; exact hsb_dom
  have hproj_dom' : ∀ B ∈ (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).abs,
      ∀ p ∈ B.projs, (S_sym p.symId).isSome = Bool.true := by
    intro B hB p hp
    dsimp only [State.updateAbsVals] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    by_cases hBeq : B₀.absId == A.absId
    · simp only [hBeq, ↓reduceIte] at hp; exact hproj_dom B₀ hB₀ p hp
    · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hp; exact hproj_dom B₀ hB₀ p hp
  let fracsReq' : AbsId → FracMap := fun aid =>
    if aid == A.absId then (fun ℓ' => if ℓ' == ℓ then none else fracsReq aid ℓ') else fracsReq aid
  icases (OwnAbsList.focus_abs hnd hA).mp $$ Habs with ⟨HA, Habs_rem⟩
  icases shrTokBag_extract_opt γt L S ℓ hls hcov $$ Hpool with ⟨Htok, Hpool'⟩
  have hle_req : optQpLe (fracsReq A.absId ℓ) (f_pool ℓ) := by
    have h1 := hshr_a ℓ A hA hA_ls
    dsimp only [FracMap.add] at h1; rw [he_ℓ, ho_ℓ] at h1
    simpa [optQpAdd_none_right] using h1
  ihave Htok_req := optShrTok_of_optQpLe γt L S ℓ hle_req $$ Htok
  ihave HA' := OwnAbsEntry.deposit_req_to_rawHeld (A := A) (A' := A') ℓ rfl hmut hbor hbshr
    (fun ℓ' hne hc => by rw [hlshr_eq ℓ' hne]; exact hc) rfl
    (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu (ShrSkelLe.endLoanShr ℓ v))) $$ Htok_req HA
  have hreq_A' : fracsReq' A'.absId = fun ℓ' => if ℓ' == ℓ then none else fracsReq A.absId ℓ' := by
    simp [fracsReq', A']
  ihave HA'' : OwnAbsEntry (GF := GF) γt M L S S_sym ρ (fracsReq' A'.absId) (fracsOut A'.absId) A' $$ [HA']
  · rw [hreq_A']; iexact HA'
  ihave Habs_rem' : OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq' fracsOut
      (Ω.abs.filter fun B => B.absId != A.absId) $$ [Habs_rem]
  · iapply (OwnAbsList.congr_fracs (fun C hC => by
      have hne : C.absId ≠ A.absId := bne_iff_ne.mp (List.mem_filter.mp hC).2
      simp [fracsReq', hne]) (fun _ _ => rfl)) $$ Habs_rem
  ihave Habs' := (OwnAbsList.updateAbsVals (vals' := A.vals.set idx v_r') hnd hA).mpr $$ [HA'' Habs_rem']
  · iframe HA'' Habs_rem'
  imodintro
  iapply (endSharedLoan_finish (S_sym_old := S_sym) (S_sym := S_sym)
    (loanFracsEnv' := loanFracsEnv) (fracsReq' := fracsReq')
    (ExtSymCtxPin.of_update hExt hupd
      (fun σ _ hnv => Bool.eq_false_iff.mpr fun hvc =>
        hnv (EnvStateITree.containsValsSym_of_lookup hlook (by simp [Val.containsSym, hvc])))
      (fun _ _ _ _ _ => rfl))
    hwf hwf' hlook hnoBor hupd huniq hfacts hfind_inline
    hwf'.wf.allUniqueAbs hsb_nd' hsb_dom' hproj_dom' hls hcov hpool_res hshr_e hqt hS hval
    (fun _ _ _ _ _ _ hm => hm) hagree hL_ext hS_ext
    he_ℓ (by rw [State.updateAbsVals, foldAbsFrac_updateAbsVals]; exact ho_ℓ)
    (fun _ _ => rfl)
    (fun _ _ => by rw [State.updateAbsVals, foldAbsFrac_updateAbsVals])
    (fun _ _ => rfl)
    (fun ℓ' h' => ⟨fun he => hfacts.noLoanShr' (he ▸ .inl h'), h'⟩)
    (fun ℓ' B hB hc => by
      have hne : ℓ' ≠ ℓ := fun he => hfacts.noLoanShr' (he ▸ .inr ⟨B, hB, hc⟩)
      have hreq_eq : fracsReq' B.absId ℓ' = fracsReq B.absId ℓ' := by
        by_cases hba : B.absId = A.absId <;> simp [fracsReq', hba, hne]
      have hfp : (if ℓ' == ℓ then none else f_pool ℓ') = f_pool ℓ' := by simp [hne]
      rw [hreq_eq]
      dsimp only [FracMap.add, State.updateAbsVals]
      rw [hfp, foldAbsFrac_updateAbsVals]
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hba : B₀.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId hnd hB₀ hA hba; subst B₀
        simp only [beq_self_eq_true, ↓reduceIte] at hc ⊢
        exact hshr_a ℓ' A hB₀ (by rwa [← hlshr_eq ℓ' hne])
      · simp only [beq_false_of_ne hba, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        exact hshr_a ℓ' B₀ hB₀ hc))
  rw [hsb_eq]; dsimp only [State.updateAbsVals]; iframe Henv Habs' Hpool' Hsb

private theorem endSharedLoan_env_sound {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (hsub : ↑LLBC.Iris.syncN ⊆ M)
    {Ω Ω' : State} {ρ : SemEnv Eff} {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : ReorgWF Ω ρ) (hia : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hupd : Ω.update h v = some Ω')
    (hfresh : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn Ω) :
    OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext ⊢
      LLBC.Iris.LUpd γt M
        iprop(⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ρ S_sym_ext) := by
  have hfacts := mkEndShrLoanPureFacts hwf hlook hnoBor hupd huniq
  have hwf' := hwf.preserves_endSharedLoan hlook hnoBor hupd hfresh huniq
  obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hia hlook hupd
  have hvr_ls : v_r.containsLoanShr ℓ = Bool.true :=
    val_containsLoanShr_of_lookup_sub hvl (by simp [Val.containsLoanShr])
  have hpos : 1 ≤ v_r.countLoanShr ℓ := countLoanShr_pos_of_contains hvr_ls
  have hv_r_cnt : v_r.countLoanShr ℓ ≤ 1 := (hwf.uniqueLoanShr ℓ).1 id₀ v_r hget
  have hv_r'_eq : v_r' = valInlineShr ℓ v_r :=
    valInlineShr_eq_of_update_gen hvl
      (by simpa [valInlineShr, valInlineShr_of_not_contains hfacts.vNoSelf] using hvu)
      (Nat.le_trans hv_r_cnt (by simp [Val.countLoanShr]))
  have hfind_inline : ∀ ℓ', ℓ' ≠ ℓ →
      (Ω.set id₀ v_r').findSharedLoanVal? ℓ' = (Ω.findSharedLoanVal? ℓ').map (valInlineShr ℓ) :=
    fun ℓ' hne => by
      rw [hv_r'_eq]
      exact findSharedLoanVal_inline_env hwf.uniqueLoanShr (hv_r'_eq ▸ hwf'.uniqueLoanShr) hget hpos hne
  have hvr_nb : v_r.isBot = Bool.false := by
    cases hb : v_r with
    | bot τ =>
      rw [hb] at hvl
      rcases Hole.ValHole.cases_head (holeToValHole h) with hh | ⟨δ₀, vh', hh⟩
      · rw [hh] at hvl; cases hvl
      · rw [hh, Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
    | _ => rfl
  let Goal : IProp GF := iprop(LLBC.Iris.LUpd γt M
    iprop(⌜ReorgWF (Ω.set id₀ v_r') ρ⌝ ∗
      OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext (Ω.set id₀ v_r') ρ S_sym_ext))
  change _ ⊢ Goal
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt, Hst⟩
  icases OwnStateWith.fracs_none_of_not_containsBorrowShrRes hnoBor $$ Hst with ⟨Hst, ⟨%he_ℓ, %ho_ℓ⟩⟩
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res,
      %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    Henv, Habs, Hpool, Hsb⟩
  have hsb_perm : (stateValSymBs (Ω.set id₀ v_r')).Perm (stateValSymBs Ω) :=
    (List.perm_append_right_iff (valAllSymBs v)).mp
      (by simpa [valAllSymBs] using stateValSymBs_update_env_diff hia hlook hupd)
  have hsb_nd' : (stateValSymBs (Ω.set id₀ v_r')).Nodup := hsb_perm.nodup_iff.mpr hsb_nd
  have hlin_vr : valSymBLinear v_r = Bool.true :=
    valSymBLinear_of_stateValSymBs_nodup hsb_nd hget (vh := .here) rfl
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases (bigSepM_OwnIdEntry_loanFrac_none (ℓ := ℓ) fun id' w' hg => by
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
    split at hg
    · cases hg
    · rename_i hne
      exact Bool.eq_false_iff.mpr fun hc => by
        have := countLoanShr_pos_of_contains hc
        have := env_other_count_zero hwf.uniqueLoanShr hget hpos (Ne.symm hne) hg; omega) $$ Hrest with
    ⟨Hrest, %hfl_del_ℓ⟩
  have hfp_eq : f_pool ℓ = loanFracsEnv id₀ ℓ := by
    have h1 := hshr_e ℓ ⟨id₀, v_r, hget, hvr_ls⟩
    have h2 : foldEnvFrac Ω.env loanFracsEnv ℓ = loanFracsEnv id₀ ℓ := by
      rw [foldEnvFrac_delete loanFracsEnv hget, FracMap.add_apply, hfl_del_ℓ, optQpAdd_none_right]
    dsimp only [FracMap.add] at h1; rw [he_ℓ, ho_ℓ] at h1
    simpa [optQpAdd_none_right, h2] using h1
  icases shrTokBag_extract_opt γt L S ℓ hls hcov $$ Hpool with ⟨Htok, Hpool'⟩
  ihave Htok' : optShrTok (GF := GF) γt L S ℓ (loanFracsEnv id₀ ℓ) $$ [Htok]
  · rw [← hfp_eq]; iexact Htok
  icases (OwnIdEntry_equiv id₀ v_r).mp $$ Hid with ⟨%v_llbc, %hv_root, ⟨%hvar, %hno_loc, %hρ_root⟩, Hpt, Hv⟩
  have hρ₀ : ρ.vars.lookup? (identKey id₀) = some hv_root := hρ_root hvr_nb
  have hloc_some : ∃ loc, idRtLoc? uMap bMap id₀ = some loc := by
    cases hloc : idRtLoc? uMap bMap id₀ with
    | none =>
      have := valHasNoBorrowMutAndLoans_of_lookup (hno_loc hloc) hvl
      simp [valHasNoBorrowMutAndLoans] at this
    | some loc => exact ⟨loc, rfl⟩
  obtain ⟨loc, hloc⟩ := hloc_some
  ihave Hpt₀ : (loc ↦llbc[γt] v_llbc) $$ [Hpt]
  · rw [hloc]; dsimp only [optPointsToLoc]; iexact Hpt
  let fl₀' : FracMap := fun ℓ' => if ℓ' == ℓ then none else loanFracsEnv id₀ ℓ'
  let loanFracsEnv' : Ident → FracMap := fun id' => if id' == id₀ then fl₀' else loanFracsEnv id'
  ihave Hupd_val : LLBC.Iris.LUpd γt M iprop(∃ v_llbc' S_sym',
      ⌜(∀ σ, (S_sym σ).isSome = Bool.true → (S_sym' σ).isSome = Bool.true) ∧
        (∀ σ, σ ∉ valAllSymBs v_r → S_sym' σ = S_sym σ) ∧
        (∀ ℓ' w, ℓ' ≠ ℓ → Ω.findSharedLoanVal? ℓ' = some w →
          ∀ σ, valContainsSymB σ w = Bool.true → S_sym' σ = S_sym σ) ∧
        (UnshareSymRel instGS.adtEnv v S_sym S_sym' ∨ S_sym' = S_sym)⌝ ∗
      (loc ↦llbc[γt] v_llbc') ∗
      OwnValLoanFrac (GF := GF) γt L S ρ.vars (fracsEnv id₀) fl₀' v_r' v_llbc' hv_root S_sym' ∗
      symRawShrBagOf γt S_sym' (stateValSymBs Ω)) $$ [Htok' Hpt₀ Hv Hsb]
  · cases hin : (holeToValHole h).insideSharedValue with
    | false =>
      ihave Hunwrap : LLBC.Iris.LUpd γt M _ $$ [Htok' Hv]
      · iapply LLBC.Iris.fupd_LUpd
        iapply (OwnValLoanFrac.end_top_loanShr_at_hole_sym hsub hvl hvu hin hv_r_cnt hlin_vr) $$ Htok' Hv
      imod Hunwrap with ⟨%u_in_shr, %w_own, %v_llbc', %a_l, %S_sym', ⟨%hvl_l, %hvu_l, %hsk, %hrel⟩, #Haddr_l, Hmut, Hv'⟩
      icases OwnValLoanFrac.isLLBC $$ Hv' with %hv'_llbc
      have hw_llbc : w_own.isLLBC = Bool.true :=
        LLBC.Val.lookup_isLLBC hv'_llbc (LLBC.Val.lookup_of_update hvu_l)
      ihave Hpt_upd : LLBC.Iris.LUpd γt M (loc ↦llbc[γt] v_llbc') $$ [Hpt₀ Hmut]
      · iapply (LLBC.Iris.reorg_endSharedLoan_mut hvl_l hvu_l hw_llbc hsk.to_shareRel.sizeof_eq.symm
          (by rw [insideSharedValue_toLLBCValHole]; exact hin)) $$ Hpt₀ Hmut
      imod Hpt_upd with Hpt'
      ihave Hsb' := (symRawShrBagOf_of_unshareSymRel hrel (stateValSymBs Ω) hsb_dom) $$ Hsb
      iapply LLBC.Iris.LUpd_intro
      iexists v_llbc', S_sym'
      isplitl []
      · ipureintro
        refine ⟨?_, ?_, ?_, .inl hrel⟩
        · intro σ hsome
          cases ho : valContainsOwnedSymB σ v with
          | true => obtain ⟨_, _, _, _, h2, _⟩ := hrel.1 σ ho; simp [h2]
          | false => rw [hrel.2 σ ho]; exact hsome
        · intro σ hnot
          have hnb : valContainsOwnedSymB σ v = Bool.false := Bool.eq_false_iff.mpr fun ho =>
            hnot (mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hvl
              (by simp [valContainsSymB, valContainsOwnedSymB_imp ho])))
          exact hrel.2 σ hnb
        · intro ℓ' w hne hf' σ hc
          have hnb : valContainsOwnedSymB σ v = Bool.false := by
            rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ')).mp hf' with
              ⟨id', z', hg', hzf⟩ | ⟨B, hB, z', hzm, hzf⟩
            · by_cases hid' : id' = id₀
              · subst hid'; rw [hget] at hg'; cases hg'
                exact valContainsOwnedSymB_false_of_findSharedLoan?_lookup hlin_vr hvl hin hne hzf hc
              · refine Bool.eq_false_iff.mpr fun ho => ?_
                have hmv := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hvl
                  (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho))
                have hmz := mem_valAllSymBs_of_val_findSharedLoan? hzf (mem_valAllSymBs_iff.mpr hc)
                exact nodup_stateValSymBs_disjoint_env hsb_nd hget hg' (Ne.symm hid') σ hmv hmz
            · refine Bool.eq_false_iff.mpr fun ho => ?_
              have hmv := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hvl
                (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho))
              have hmz := mem_valAllSymBs_of_val_findSharedLoan? hzf (mem_valAllSymBs_iff.mpr hc)
              exact nodup_stateValSymBs_disjoint_env_abs hsb_nd hget hB hzm σ hmv hmz
          exact hrel.2 σ hnb
      iframe Hpt' Hv' Hsb'
    | true =>
      icases (OwnValLoanFrac.end_subloan_at_hole hin hvl hvu hv_r_cnt) $$ Htok' Hv with
        ⟨%w_llbc, %v_llbc', ⟨%hvl_l, %hvu_l, %hw_llbc, _, _⟩, Hv'⟩
      ihave Hpt_upd : LLBC.Iris.LUpd γt M (loc ↦llbc[γt] v_llbc') $$ [Hpt₀]
      · iapply (LLBC.Iris.ghost_update_inside_sharedValue hvl_l hvu_l hw_llbc rfl
          (by rw [insideSharedValue_toLLBCValHole]; exact hin)) $$ Hpt₀
      imod Hpt_upd with Hpt'
      iapply LLBC.Iris.LUpd_intro
      iexists v_llbc', S_sym
      isplitl []
      · ipureintro; exact ⟨fun _ h => h, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, .inr rfl⟩
      iframe Hpt' Hv' Hsb
  imod Hupd_val with ⟨%v_llbc', %S_sym', ⟨%hsym_dom', %hsym_other, %hsym_val, %hrel_or⟩, Hpt', Hv', Hsb'⟩
  have hExt' : ExtSymCtxPin S_sym_ext S_sym' (Ω.set id₀ v_r') :=
    ExtSymCtxPin.of_update hExt hupd
      (fun σ _ hnv => Bool.eq_false_iff.mpr fun hvc =>
        hnv (EnvStateITree.containsValsSym_of_lookup hlook (by simp [Val.containsSym, hvc])))
      (fun σ _ _ _ hnv => by
        rcases hrel_or with hrel | rfl
        · refine hrel.2 σ (Bool.eq_false_iff.mpr fun ho => ?_)
          exact hnv (EnvStateITree.containsValsSym_of_lookup hlook
            (by simp [Val.containsSym, valContainsSym_of_valContainsSymB (valContainsOwnedSymB_imp ho)]))
        · rfl)
  have hsb_dom' : ∀ σ ∈ stateValSymBs (Ω.set id₀ v_r'), (S_sym' σ).isSome = Bool.true := fun σ hm =>
    hsym_dom' σ (hsb_dom σ (hsb_perm.subset hm))
  have hproj_dom' : ∀ B ∈ (Ω.set id₀ v_r').abs, ∀ p ∈ B.projs, (S_sym' p.symId).isSome = Bool.true :=
    fun B hB p hp => hsym_dom' p.symId (hproj_dom B (by simpa [State.set] using hB) p hp)
  ihave Hsb'' : symRawShrBagOf γt S_sym' (stateValSymBs (Ω.set id₀ v_r')) $$ [Hsb']
  · iapply (symRawShrBagOf_perm hsb_perm.symm) $$ Hsb'
  ihave Hid' : OwnIdEntry (GF := GF) γt L S S_sym' ρ.vars uMap bMap fracsEnv loanFracsEnv' id₀ v_r' $$ [Hpt' Hv']
  · iapply (OwnIdEntry_equiv id₀ v_r').mpr
    iexists v_llbc', hv_root
    isplitl []
    · ipureintro
      refine ⟨?_, ?_, fun _ => hρ₀⟩
      · cases id₀ <;> simp [hloc]
      · intro hn; rw [hloc] at hn; cases hn
    isplitl [Hpt']; · rw [hloc]; dsimp only [optPointsToLoc]; iexact Hpt'
    · simp only [loanFracsEnv', beq_self_eq_true, ↓reduceIte]; iexact Hv'
  ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
      OwnIdEntry (GF := GF) γt L S S_sym' ρ.vars uMap bMap fracsEnv loanFracsEnv' id' w') $$ [Hrest]
  · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
      by_cases hne : id' = id₀
      · subst hne; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
      · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
        have hg' : Ω id' = some w' := by
          by_cases he : id₀ = id'
          · simp [he] at hg
          · exact show Iris.Std.get? Ω.env id' = some w' by simpa [he] using hg
        have hc_f : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' ⊢
            OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv' id' w' :=
          OwnIdEntry.congr_frac rfl (by simp [loanFracsEnv', hne])
        refine hc_f.trans ?_
        rcases hrel_or with hrel | rfl
        · refine OwnIdEntry.of_unshareSymRel hrel fun σ hmu hmv => ?_
          have hmv_r := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup (σ := σ) hvl
            (by simp [valContainsSymB, mem_valAllSymBs_iff.mp hmv]))
          exact nodup_stateValSymBs_disjoint_env hsb_nd hg' hget hne σ hmu hmv_r
        · exact .rfl) $$ Hrest
  ihave Henv' := (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)
    (m := Ω.env) (i := id₀) (x := v_r')).2 $$ [Hid' Hrest']
  · iframe Hid' Hrest'
  ihave Habs' : OwnAbsList γt M L S S_sym' ρ fracsReq fracsOut Ω.abs $$ [Habs]
  · rcases hrel_or with hrel | rfl
    · iapply (OwnAbsList.of_unshareSymRel hrel) $$ Habs
    · iexact Habs
  have hfold_e : foldEnvFrac (Ω.set id₀ v_r').env fracsEnv = foldEnvFrac Ω.env fracsEnv := by
    have hfeq : (fun id' => if id' == id₀ then fracsEnv id₀ else fracsEnv id') = fracsEnv :=
      funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
    have h1 := foldEnvFrac_set_of_some fracsEnv (fracsEnv id₀) hget (w := v_r')
    rw [hfeq] at h1
    exact h1.trans (foldEnvFrac_delete fracsEnv hget).symm
  have hfl_ne : ∀ ℓ', ℓ' ≠ ℓ →
      foldEnvFrac (Ω.set id₀ v_r').env loanFracsEnv' ℓ' = foldEnvFrac Ω.env loanFracsEnv ℓ' :=
    fun ℓ' hne => by
      dsimp only [State.set]
      rw [foldEnvFrac_set_of_some loanFracsEnv fl₀' hget, foldEnvFrac_delete loanFracsEnv hget]
      simp [fl₀', FracMap.add_apply, hne]
  iapply LLBC.Iris.LUpd_intro
  iapply (endSharedLoan_finish (S_sym_old := S_sym) (S_sym := S_sym') hExt' hwf hwf' hlook hnoBor hupd huniq hfacts hfind_inline
    (by simpa [State.set] using hnd) hsb_nd' hsb_dom' hproj_dom' hls hcov hpool_res hshr_e hqt hS hval
    (fun ℓ' w hne hf' u_pl hv_s hm =>
      ValMatchesLLBCShr.congr_symCtx (fun σ hc => (hsym_val ℓ' w hne hf' σ hc).symm) hm)
    hagree hL_ext hS_ext
    (by rw [hfold_e]; exact he_ℓ) (by simpa [State.set] using ho_ℓ)
    (fun _ _ => by rw [hfold_e])
    (fun _ _ => rfl)
    hfl_ne
    (fun ℓ' ⟨id', u', hg, hcs⟩ => by
      have hne : ℓ' ≠ ℓ := fun he => hfacts.noLoanShr' (he ▸ .inl ⟨id', u', hg, hcs⟩)
      refine ⟨hne, ?_⟩
      by_cases hid' : id' = id₀
      · subst hid'; rw [State.set_self] at hg; cases hg
        rcases containsLoanShr_of_val_update hvu hcs with h0 | hv_c
        · exact ⟨id', v_r, hget, h0⟩
        · exact ⟨id', v_r, hget, val_containsLoanShr_of_lookup_sub hvl (by simp [Val.containsLoanShr, hv_c])⟩
      · rw [State.set_ne _ _ hid'] at hg; exact ⟨id', u', hg, hcs⟩)
    (fun ℓ' B hB hc => by
      have hne : ℓ' ≠ ℓ := fun he => hfacts.noLoanShr' (he ▸ .inr ⟨B, hB, hc⟩)
      have hfp : (if ℓ' == ℓ then none else f_pool ℓ') = f_pool ℓ' := by simp [hne]
      dsimp only [FracMap.add, State.set_abs]; rw [hfold_e, hfp]
      exact hshr_a ℓ' B (by simpa [State.set] using hB) hc))
  dsimp only [State.set]
  iframe Henv' Habs' Hpool' Hsb''

/-- Option A soundness of `Reorg-End-SharedLoan` on `OwnStateFrameAt`, handling both top-level
    and nested shared loans uniformly in variables (`insideAbs = false`) and region abstractions
    (`insideAbs = true`). -/
theorem reorg_endSharedLoan_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (hsub : ↑LLBC.Iris.syncN ⊆ M)
    {Ω Ω' : State} {ρ : SemEnv Eff} {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : ReorgWF Ω ρ)
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hupd : Ω.update h v = some Ω')
    (hfresh : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn Ω) :
    OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext ⊢
      LLBC.Iris.LUpd γt M
        iprop(⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ρ S_sym_ext) := by
  cases hia : h.insideAbs with
  | false => exact endSharedLoan_env_sound hsub hwf hia hlook hnoBor hupd hfresh huniq
  | true => exact (endSharedLoan_abs_sound hwf hia hlook hnoBor hupd hfresh huniq).trans LLBC.Iris.fupd_LUpd

private theorem absBorrowMutPayloadOK_lookup_symB {σ : SymId} {τ : Ty} :
    ∀ {v : Val} {vh : ValHole},
      absBorrowMutPayloadOK v = Bool.true → v.lookup vh = some (.symB σ τ) → False := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _
  | borrowRes _ _ | sym _ _ | ignored _ =>
    intro vh _ hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | symB _ _ | borrowMut _ _ _ =>
    intro vh hok _; simp [absBorrowMutPayloadOK] at hok
  | pair a b iha ihb =>
    intro vh hok hlk
    simp only [absBorrowMutPayloadOK, Bool.and_eq_true] at hok
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      · exact iha hok.1 hlk
      · exact ihb hok.2 hlk
  | left a _ iha | right a _ iha | loanShr _ a iha =>
    intro vh hok hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      exact iha hok hlk

private theorem valHoleHasBorrowMut_false_of_absValNoNestedRef_lookup_symB {σ : SymId} {τ : Ty} :
    ∀ {v : Val} {vh : ValHole},
      absValNoNestedRef v = Bool.true → v.lookup vh = some (.symB σ τ) →
      valHoleHasBorrowMut vh = Bool.false := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro vh _ hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · rfl
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair a b iha ihb =>
    intro vh hok hlk
    simp only [absValNoNestedRef, Bool.and_eq_true] at hok
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [valHoleHasBorrowMut_prepend]
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      · exact iha hok.1 hlk
      · exact ihb hok.2 hlk
  | left a _ iha | right a _ iha | loanShr _ a iha =>
    intro vh hok hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; rw [valHoleHasBorrowMut_prepend]
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      exact iha hok hlk
  | borrowMut _ a _ =>
    intro vh hok hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      exact False.elim (absBorrowMutPayloadOK_lookup_symB hok hlk)

private theorem SymReal.lv_shrOrig_ext {r₀ r₁ : SymReal}
    (hlv : r₀.lv = r₁.lv) (hshr : r₀.shrOrig = r₁.shrOrig) :
    (some r₀ : Option SymReal).map (fun r => (r.lv, r.shrOrig)) =
      (some r₁ : Option SymReal).map (fun r => (r.lv, r.shrOrig)) := by
  simp [hlv, hshr]

private theorem valMatchesLLBCShr_lookup {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} :
    ∀ {v u : Val} {vh : ValHole} {v_llbc : LLBC.Val} {hv : DataVal},
      v.lookup vh = some u →
      ValMatchesLLBCShr L S ρ v v_llbc hv S_sym →
      ∃ u_llbc hu, ValMatchesLLBCShr L S ρ u u_llbc hu S_sym := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro u vh v_llbc hv hlk hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact ⟨v_llbc, hv, hvm⟩
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair z₀ z₁ ih₀ ih₁ =>
    intro u vh v_llbc hv hlk hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact ⟨v_llbc, hv, hvm⟩
    · rw [Val.lookup_prepend] at hlk
      rcases hvm with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      · exact ih₀ hlk hm₀
      · exact ih₁ hlk hm₁
  | left z₀ _ ih | right z₀ _ ih =>
    intro u vh v_llbc hv hlk hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact ⟨v_llbc, hv, hvm⟩
    · rw [Val.lookup_prepend] at hlk
      rcases hvm with ⟨u₀, τ', h₀, rfl, _, rfl, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      exact ih hlk hm₀
  | borrowMut _ z₀ ih =>
    intro u vh v_llbc hv hlk hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact ⟨v_llbc, hv, hvm⟩
    · rw [Val.lookup_prepend] at hlk
      rcases hvm with ⟨u₀, rfl, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      exact ih hlk hm₀
  | loanShr _ z₀ ih =>
    intro u vh v_llbc hv hlk hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact ⟨v_llbc, hv, hvm⟩
    · rw [Val.lookup_prepend] at hlk
      rcases hvm with ⟨_, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      exact ih hlk hm₀

private theorem wrapBackExpandPair_congr_inSlotData {Eff : LeanDev.ITree.Effect}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {A₁ A₂ : RegionAbs} {back : BackClosure Eff}
    (hin : A₁.inSlotData = A₂.inSlotData) (hpr : A₁.projs = A₂.projs) :
    wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ A₁ back =
      wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ A₂ back := by
  funext remVals
  have hin_exp : (A₁.expandSymPair σ σ₀ σ₁ τ₀ τ₁).inSlotData =
      (A₂.expandSymPair σ σ₀ σ₁ τ₀ τ₁).inSlotData := by
    have hmap : A₁.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)) =
        A₂.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)) := by
      dsimp only [RegionAbs.inSlotData] at hin
      rw [show A₁.projLoansData = A₂.projLoansData by simp [RegionAbs.projLoansData, hpr]] at hin
      exact List.append_cancel_right hin
    simp only [RegionAbs.inSlotData, RegionAbs.expandSymPair, RegionAbs.loansMutData,
      RegionAbs.projLoansData, hpr]
    dsimp only [RegionAbs.loansMutData] at hmap
    exact congrArg (· ++ _) hmap
  rw [wrapBackExpandPair_eq, wrapBackExpandPair_eq, hin, hpr]
  dsimp only
  rw [hin_exp]

private theorem wrapBackExpandRef_congr_inSlotData {Eff : LeanDev.ITree.Effect}
    {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {A₁ A₂ : RegionAbs} {back : BackClosure Eff}
    (hin : A₁.inSlotData = A₂.inSlotData) (hpr : A₁.projs = A₂.projs) :
    wrapBackExpandRef σ σ₀ r τ₀ A₁ back =
      wrapBackExpandRef σ σ₀ r τ₀ A₂ back := by
  funext remVals
  have hin_exp : (A₁.expandSymRef σ σ₀ r τ₀).inSlotData =
      (A₂.expandSymRef σ σ₀ r τ₀).inSlotData := by
    have hmap : A₁.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)) =
        A₂.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)) := by
      dsimp only [RegionAbs.inSlotData] at hin
      rw [show A₁.projLoansData = A₂.projLoansData by simp [RegionAbs.projLoansData, hpr]] at hin
      exact List.append_cancel_right hin
    simp only [RegionAbs.inSlotData, RegionAbs.expandSymRef, RegionAbs.loansMutData,
      RegionAbs.projLoansData, hpr]
    dsimp only [RegionAbs.loansMutData] at hmap
    exact congrArg (· ++ _) hmap
  rw [wrapBackExpandRef_eq, wrapBackExpandRef_eq, hin]
  dsimp only
  rw [hin_exp]

private theorem val_contains_or_of_lookup_update {v u w v' : Val} {vh : ValHole}
    (hlk : v.lookup vh = some u) (hup : v.update vh w = some v') :
    (∀ ℓ, u.containsBorrowShrRes ℓ = Bool.false →
      v'.containsBorrowShrRes ℓ = (v.containsBorrowShrRes ℓ || w.containsBorrowShrRes ℓ)) ∧
    (∀ ℓ, u.containsLoanShr ℓ = Bool.false →
      v'.containsLoanShr ℓ = (v.containsLoanShr ℓ || w.containsLoanShr ℓ)) ∧
    (∀ ℓ, u.containsLoanMut ℓ = Bool.false →
      v'.containsLoanMut ℓ = (v.containsLoanMut ℓ || w.containsLoanMut ℓ)) ∧
    (∀ ℓ, u.containsLoan ℓ = Bool.false →
      v'.containsLoan ℓ = (v.containsLoan ℓ || w.containsLoan ℓ)) := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk
      simp only [Val.update, Option.some.injEq] at hup; subst hup
      exact ⟨fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h]⟩
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk
      simp only [Val.update, Option.some.injEq] at hup; subst hup
      exact ⟨fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h]⟩
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      · cases ha : a.update vh' w with
        | none => simp [ha] at hup
        | some a' =>
          simp only [ha, Option.map_some, Option.some.injEq] at hup; subst hup
          have ih := iha hlk ha
          exact ⟨fun ℓ h => by simp [Val.containsBorrowShrRes, ih.1 ℓ h, Bool.or_assoc, Bool.or_comm],
            fun ℓ h => by simp [Val.containsLoanShr, ih.2.1 ℓ h, Bool.or_assoc, Bool.or_comm],
            fun ℓ h => by simp [Val.containsLoanMut, ih.2.2.1 ℓ h, Bool.or_assoc, Bool.or_comm],
            fun ℓ h => by simp [Val.containsLoan, ih.2.2.2 ℓ h, Bool.or_assoc, Bool.or_comm]⟩
      · cases hb : b.update vh' w with
        | none => simp [hb] at hup
        | some b' =>
          simp only [hb, Option.map_some, Option.some.injEq] at hup; subst hup
          have ih := ihb hlk hb
          exact ⟨fun ℓ h => by simp [Val.containsBorrowShrRes, ih.1 ℓ h, Bool.or_assoc],
            fun ℓ h => by simp [Val.containsLoanShr, ih.2.1 ℓ h, Bool.or_assoc],
            fun ℓ h => by simp [Val.containsLoanMut, ih.2.2.1 ℓ h, Bool.or_assoc],
            fun ℓ h => by simp [Val.containsLoan, ih.2.2.2 ℓ h, Bool.or_assoc]⟩
  | left a τ iha | right a τ iha | borrowMut _ a iha | loanShr _ a iha =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk
      simp only [Val.update, Option.some.injEq] at hup; subst hup
      exact ⟨fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h]⟩
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      cases ha : a.update vh' w with
      | none => simp [ha] at hup
      | some a' =>
        simp only [ha, Option.map_some, Option.some.injEq] at hup; subst hup
        have ih := iha hlk ha
        exact ⟨fun ℓ h => by simp [Val.containsBorrowShrRes, ih.1 ℓ h],
          fun ℓ h => by simp [Val.containsLoanShr, ih.2.1 ℓ h, Bool.or_assoc],
          fun ℓ h => by simp [Val.containsLoanMut, ih.2.2.1 ℓ h],
          fun ℓ h => by simp [Val.containsLoan, ih.2.2.2 ℓ h, Bool.or_assoc]⟩

private theorem valAllSymBs_imp_containsSym {σ : SymId} :
    ∀ {w : Val}, σ ∈ valAllSymBs w → w.containsSym σ = Bool.true := by
  intro w
  induction w with
  | symB s _ =>
    simp only [valAllSymBs, List.mem_singleton, Val.containsSym, beq_iff_eq]
    intro h; subst h; rfl
  | pair a b iha ihb =>
    simp only [valAllSymBs, List.mem_append, Val.containsSym, Bool.or_eq_true]
    rintro (h | h); exact .inl (iha h); exact .inr (ihb h)
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    simpa [valAllSymBs, Val.containsSym] using ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | ignored _ =>
    simp [valAllSymBs]

private theorem stateContainsSym_of_mem_stateValSymBs {Ω : State} {σ : SymId}
    (hm : σ ∈ stateValSymBs Ω) : Ω.containsSym σ := by
  dsimp only [stateValSymBs] at hm
  rcases List.mem_append.mp hm with he | ha
  · obtain ⟨id', u', hg, hcs⟩ := mem_stateEnvSymBs_iff.mp he
    exact .inl ⟨id', u', hg, valContainsSym_of_valContainsSymB hcs⟩
  · rw [List.mem_flatMap] at ha; obtain ⟨A, hA, ha'⟩ := ha
    rw [List.mem_flatMap] at ha'; obtain ⟨w, hw, hwa⟩ := ha'
    refine .inr ⟨A, hA, ?_⟩
    simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
    exact .inl ⟨w, hw, valAllSymBs_imp_containsSym hwa⟩

private theorem State.findSharedLoanVal?_update_of_countZero {Ω Ω₁ : State} {h : Hole} {u w : Val}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) (hu₁ : Ω₁.UniqueLoanShr)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω₁)
    (hu_no : ∀ ℓ', u.countLoanShr ℓ' = 0) (hw_no : ∀ ℓ', w.countLoanShr ℓ' = 0)
    {ℓ : Loan} {v_shr : Val} (hf : Ω.findSharedLoanVal? ℓ = some v_shr) :
    ∃ v_shr', Ω₁.findSharedLoanVal? ℓ = some v_shr' ∧
      (v_shr' = v_shr ∨ ∃ vh_v, v_shr.lookup vh_v = some u ∧ v_shr.update vh_v w = some v_shr') := by
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    exact State.findSharedLoanVal?_set_of_countZero hu hu₁ hget hvl hvu (hu_no ℓ) (hw_no ℓ) hf
  | true =>
    obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    exact State.findSharedLoanVal?_updateAbsVals_of_countZero hall hu hu₁ hfA hidx hvl hvu
      (hu_no ℓ) (hw_no ℓ) hf


private theorem val_isBot_false_of_update_ne_bot {v w v' : Val} {vh : ValHole}
    (hup : v.update vh w = some v') (hw : w.isBot = Bool.false) :
    v'.isBot = Bool.false := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hup; subst hup; exact hw
    · rw [Val.update_prepend] at hup; cases δ <;> cases hup
  | pair a b _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hup; subst hup; exact hw
    · rw [Val.update_prepend] at hup
      cases δ <;> simp only at hup <;> try contradiction
      · cases ha : a.update vh' w with
        | none => simp [ha] at hup
        | some a' => simp only [ha, Option.map_some, Option.some.injEq] at hup; subst hup; rfl
      · cases hb : b.update vh' w with
        | none => simp [hb] at hup
        | some b' => simp only [hb, Option.map_some, Option.some.injEq] at hup; subst hup; rfl
  | left a _ _ | right a _ _ | borrowMut _ a _ | loanShr _ a _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hup; subst hup; exact hw
    · rw [Val.update_prepend] at hup
      cases δ <;> simp only at hup <;> try contradiction
      cases ha : a.update vh' w with
      | none => simp [ha] at hup
      | some a' => simp only [ha, Option.map_some, Option.some.injEq] at hup; subst hup; rfl

private theorem absProj_expandSymPair_containsLoan (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty)
    (ℓ : Loan) (p : AbsProj) :
    ((AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁ p).any (·.containsLoan ℓ)) = p.containsLoan ℓ := by
  cases p with
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    simp [AbsProj.expandSymPair]
  | projLoans s t r' =>
    cases t <;> simp only [AbsProj.expandSymPair]
    · by_cases hs : s = σ <;> simp [hs, AbsProj.containsLoan]
    · by_cases hs : s = σ <;> simp [hs, AbsProj.containsLoan]
    · by_cases hs : s = σ
      · simp only [hs]
        constructor <;> (split <;> simp [AbsProj.containsLoan])
      · simp [AbsProj.containsLoan]
    all_goals (by_cases hs : s = σ <;> simp [hs, AbsProj.containsLoan])

private theorem flatMap_list_set_eq {α β : Type} {f : α → List β} {xs : List α} {idx : Nat}
    {x x' : α} (hidx : xs[idx]? = some x) (hf : f x' = f x) :
    (xs.set idx x').flatMap f = xs.flatMap f := by
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons y ys ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hidx; subst hidx
      simp [List.set_cons_zero, hf]
    | succ n =>
      simp only [List.getElem?_cons_succ] at hidx
      simp [List.set_cons_succ, ih hidx]

private theorem ExtSymCtxPin.of_expandSymPair {S_sym_ext S_sym S_sym' : SymCtx}
    {Ω Ω₁ : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hExt : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    (hupd : Ω.update h (.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)) = some Ω₁)
    (hS : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ') :
    ExtSymCtxPin S_sym_ext S_sym' (Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁) := by
  intro σ_e sr hs
  obtain ⟨⟨B, hB, τ_b, R_b, hpB⟩, hnl, hnv, hss⟩ := hExt σ_e sr hs
  have hcs := State.containsSym_of_projBorrows hB hpB
  have hne₀ : σ₀ ≠ σ_e := fun he => hfresh₀ (he ▸ hcs)
  have hne₁ : σ₁ ≠ σ_e := fun he => hfresh₁ (he ▸ hcs)
  have hprojs₁ := State.abs_map_projs_update hupd
  obtain ⟨B₁, hB₁, hpeq₁⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem (f := RegionAbs.projs) hB)
  have hmk_sym : ∀ {s t}, (Val.mkSym s t).containsSym σ_e = Bool.true → s = σ_e := fun {s t} hc => by
    cases hb : t.hasBorrows <;> simp [Val.mkSym, hb, Val.containsSym] at hc <;> exact hc.symm
  refine ⟨?_, ?_, ?_, (hS σ_e (fun hfr => hfr hcs)).trans hss⟩
  · refine ⟨B₁.expandSymPair σ σ₀ σ₁ τ₀ τ₁, List.mem_map_of_mem hB₁, τ_b, R_b, ?_⟩
    exact List.mem_flatMap.mpr ⟨.projBorrows σ_e τ_b R_b, hpeq₁ ▸ hpB, by simp [AbsProj.expandSymPair]⟩
  · intro B' hB' p hp hpl hpid
    dsimp only [State.expandSymPairProjs] at hB'
    obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB'
    obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hp
    obtain ⟨C₀, hC₀, hpeq₀⟩ := List.mem_map.mp (hprojs₁.symm ▸ List.mem_map_of_mem (f := RegionAbs.projs) hC₁)
    cases q with
    | projLoans s t R_q =>
      cases t with
      | pair a b =>
        dsimp only [AbsProj.expandSymPair] at hpq
        split at hpq
        · rcases List.mem_append.mp hpq with h0 | h1
          · split at h0 <;> simp only [List.mem_singleton, List.not_mem_nil] at h0 <;> try contradiction
            subst h0; exact hne₀ hpid
          · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1 <;> try contradiction
            subst h1; exact hne₁ hpid
        · simp only [List.mem_singleton] at hpq; subst hpq
          exact hnl C₀ hC₀ (.projLoans s (.pair a b) R_q) (hpeq₀ ▸ hq) rfl hpid
      | _ =>
        simp only [AbsProj.expandSymPair, List.mem_singleton] at hpq; subst hpq
        exact hnl C₀ hC₀ (.projLoans s _ _) (hpeq₀ ▸ hq) rfl hpid
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp only [AbsProj.expandSymPair, List.mem_singleton] at hpq; subst hpq; cases hpl
  · intro hc
    have hc₁ : Ω₁.containsValsSym σ_e := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', hv⟩
      · exact .inl ⟨id, v, hg, hv⟩
      · dsimp only [State.expandSymPairProjs] at hB'
        obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB'
        exact .inr ⟨C₁, hC₁, hv⟩
    rcases EnvStateITree.containsValsSym_of_update hupd hc₁ with hwc | hΩc
    · simp only [Val.containsSym, Bool.or_eq_true] at hwc
      rcases hwc with h0 | h1
      · exact hne₀ (hmk_sym h0)
      · exact hne₁ (hmk_sym h1)
    · exact hnv hΩc

/-- Soundness of `Reorg-Expand-SymPair` on `OwnStateFrameAt` and `applyReorgExpandSymPairITree`. -/
theorem reorg_expandSymPair_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {m : SymMode} {Ω Ω₁ : State} {ρ : SemEnv Eff}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {R : Type} {Φ_panic : IProp GF} {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.symB σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true) :
    ⊢ OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic (applyReorgExpandSymPairITree Ω h σ σ₀ σ₁ τ₀ τ₁ k ρ) Φ ={M}=∗
      ∃ ρ', ⌜ReorgWF (Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁) ρ'⌝ ∗
        OwnStateFrameAt γt M bMap qTargets L_ext S_ext (Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ := by
  let w_new := Val.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)
  let Ω' := Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁
  have hσ_mem : σ ∈ stateValSymBs Ω :=
    mem_stateValSymBs_of_lookup hlook (by simp [valContainsSymB])
  have hne₀_σ : σ₀ ≠ σ := fun he =>
    hfresh₀ (he ▸ stateContainsSym_of_mem_stateValSymBs hσ_mem)
  have hne₁_σ : σ₁ ≠ σ := fun he =>
    hfresh₁ (he ▸ stateContainsSym_of_mem_stateValSymBs hσ_mem)
  have hsymB_τ : StateSymBType Ω σ (.pair τ₀ τ₁) :=
    stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])
  have hw_nls : ∀ ℓ, w_new.containsLoanShr ℓ = Bool.false := fun ℓ => by
    have hmk : ∀ s t, (Val.mkSym s t).containsLoanShr ℓ = Bool.false := fun s t => by
      dsimp only [Val.mkSym]; split <;> rfl
    simp [w_new, Val.containsLoanShr, hmk]
  have hw_nbr : ∀ ℓ, w_new.containsBorrowShrRes ℓ = Bool.false := fun ℓ => by
    have hmk : ∀ s t, (Val.mkSym s t).containsBorrowShrRes ℓ = Bool.false := fun s t => by
      dsimp only [Val.mkSym]; split <;> rfl
    simp [w_new, Val.containsBorrowShrRes, hmk]
  have hw_nln : ∀ ℓ, w_new.containsLoan ℓ = Bool.false := fun ℓ => by
    have hmk : ∀ s t, (Val.mkSym s t).containsLoan ℓ = Bool.false := fun s t => by
      dsimp only [Val.mkSym]; split <;> rfl
    simp [w_new, Val.containsLoan, hmk]
  have hw_lm : activeLoanMutTys w_new = [] := by
    have hmk : ∀ s t, activeLoanMutTys (Val.mkSym s t) = [] := fun s t => by
      dsimp only [Val.mkSym]; split <;> rfl
    simp [w_new, activeLoanMutTys, hmk]
  have hw_bm : activeBorrowMutTys w_new = [] := by
    have hmk : ∀ s t, activeBorrowMutTys (Val.mkSym s t) = [] := fun s t => by
      dsimp only [Val.mkSym]; split <;> rfl
    simp [w_new, activeBorrowMutTys, hmk]
  have hw_lmd : w_new.activeLoansMutData = [] := by
    have hmk : ∀ s t, (Val.mkSym s t).activeLoansMutData = [] := fun s t => by
      dsimp only [Val.mkSym]; split <;> rfl
    simp [w_new, Val.activeLoansMutData, hmk]
  have hw_bmd : w_new.activeBorrowsMutData = [] := by
    have hmk : ∀ s t, (Val.mkSym s t).activeBorrowsMutData = [] := fun s t => by
      dsimp only [Val.mkSym]; split <;> rfl
    simp [w_new, Val.activeBorrowsMutData, hmk]
  iintro Hframe Hwp
  icases OwnStateFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt,
      ⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
       %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      Henv, Habs, Hpool, Hsb⟩
  icases OwnAbsList.extract_hasBack $$ Habs with ⟨%hbacks, Habs⟩
  ihave Hprep : iprop(∃ (v₀ v₁ : LLBC.Val) (hv₀ hv₁ : DataVal) (shr₀ shr₁ : ShrList) (isOwn : Bool),
      ⌜DataValHasTy hv₀ (eraseTyData τ₀) ∧ DataValHasTy hv₁ (eraseTyData τ₁) ∧
       symShrLeafCount τ₀ v₀ = shr₀.length ∧
       (∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.pair τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
         τ₀'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shr₀ τ₀' v₀) ∧
       (∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.pair τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
         τ₁'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shr₁ τ₁' v₁) ∧
       S_sym σ = some (if isOwn then .owned (.pair v₀ v₁) (shr₀ ++ shr₁)
         else .shared (.pair v₀ v₁) (shr₀ ++ shr₁)) ∧
       ρ.vars.lookup? (.sym σ) = some (.pair hv₀ hv₁) ∧
       (h.insideSharedValue = Bool.true →
         isOwn = Bool.false ∧ SymTyMatchesShr τ₀ v₀ hv₀ ∧ SymTyMatchesShr τ₁ v₁ hv₁ ∧
         SymShrTokMatch (shr₀ ++ shr₁) (symShrLeaves (.pair τ₀ τ₁) (.pair v₀ v₁) (.pair hv₀ hv₁)))⌝ ∗
      let S_sym' := (S_sym.put σ₀ (if isOwn then .owned v₀ shr₀ else .shared v₀ shr₀)).put σ₁
        (if isOwn then .owned v₁ shr₁ else .shared v₁ shr₁)
      let ρ₁ := (ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁
      iprop(∀ (ρ₂ : SemEnv Eff), ⌜ρ₂.vars = ρ₁.vars ∧ ∀ B ∈ Ω.abs,
          ρ₂.getBack B.absId =
            if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
            then match ρ.getBack B.absId with
              | some backB => some (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ B backB)
              | none => none
            else ρ.getBack B.absId⌝ -∗
        ([∗map] id' ↦ w' ∈ Ω₁.env, OwnIdEntry γt L S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') ∗
        OwnAbsList γt M L S S_sym' ρ₂ fracsReq fracsOut Ω'.abs ∗
        symRawShrBagOf γt S_sym' (stateValSymBs Ω'))) $$ [Henv Habs Hsb]
  · cases h_inShr : h.insideSharedValue with
    | false =>
      have hna : h.insideAbs = Bool.false := by
        cases hia : h.insideAbs
        · rfl
        · rw [habsShr hia] at h_inShr; cases h_inShr
      obtain ⟨id₀, v_r, v_r', hr, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
      have hvh_ns : (holeToValHole h).insideSharedValue = Bool.false := by
        rw [holeToValHole_insideSharedValue]; exact h_inShr
      have hget_m : Iris.Std.get? Ω.env id₀ = some v_r := hget
      icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with
        ⟨Hid, Hrest⟩
      icases OwnIdEntry.open_raw $$ Hid with ⟨%v_llbc, %hv_r, %loc?, ⟨%hloc, %hvar, %hρ_r, %hno_r⟩, Hpt, Hvf, Hclose_id⟩
      icases (OwnValLoanFrac.lookup_update_acc_sym hvl hvh_ns) $$ Hvf with
        ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_l, %hhl_l, %hfb_e, %hfl_e, _⟩, Hsub, Hclose_vf⟩
      have Hρ_σ : OwnValLoanFrac (GF := GF) γt L S ρ.vars fb_u fl_u (.symB σ (.pair τ₀ τ₁)) u_llbc hu S_sym ⊢
          ⌜ρ.vars.lookup? (.sym σ) = some hu⌝ ∗
          OwnValLoanFrac γt L S ρ.vars fb_u fl_u (.symB σ (.pair τ₀ τ₁)) u_llbc hu S_sym := by
        dsimp only [OwnValLoanFrac]
        iintro ⟨%shr', %hp⟩
        isplitl []; · ipureintro; exact hp.1
        · iexists shr'; ipureintro; exact hp
      icases Hρ_σ $$ Hsub with ⟨%hρ_σ, Hsub⟩
      icases (OwnValLoanFrac.expandSymPair hne) $$ Hsub with
        ⟨%v₀, %v₁, %hv₀, %hv₁, %shrOrig, %shr₀, %shr₁,
          ⟨%rfl, %rfl, %hS_σ, %hshr_eq, %hc₀, %hfb_u, %hfl_u, %hm₀, %hm₁, %htok₀, %htok₁⟩, Hpair_vf⟩
      have hmem_σ_r : S_sym σ = some (.owned (.pair v₀ v₁) (shr₀ ++ shr₁)) := by
        rw [← hshr_eq]; exact hS_σ
      have hsb_split := symRawShrBagOf_erase_acc (GF := GF) (γt := γt) hσ_mem hsb_nd hmem_σ_r
      icases hsb_split.mp $$ Hsb with ⟨Htok_σ, Hsb_rem⟩
      ihave Htok₀₁ : symRawShrTokBag γt (shr₀ ++ shr₁) $$ [Htok_σ]
      · istop; dsimp only [SymReal.shrOrig]; exact .rfl
      icases (symRawShrTokBag_append γt shr₀ shr₁).mp $$ Htok₀₁ with ⟨Htok₀, Htok₁⟩
      have hshr_none₀ : ∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.pair τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
          τ₀'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shr₀ τ₀' v₀ := by
        intro τ₀' τ₁' R_p hm_p hnc
        rw [List.mem_flatMap] at hm_p; obtain ⟨A_p, hA_p, hp_in⟩ := hm_p
        have heq_p := hwf.projWF.projLoansEqUpToRegions A_p hA_p σ (.pair τ₀ τ₁) hsymB_τ (.pair τ₀' τ₁') R_p hp_in
        cases heq_p with | pair heq₀ _ => exact ProjResShr_of_not_containsAnyRegion_own hm₀ heq₀ hnc shr₀
      have hshr_none₁ : ∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.pair τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
          τ₁'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shr₁ τ₁' v₁ := by
        intro τ₀' τ₁' R_p hm_p hnc
        rw [List.mem_flatMap] at hm_p; obtain ⟨A_p, hA_p, hp_in⟩ := hm_p
        have heq_p := hwf.projWF.projLoansEqUpToRegions A_p hA_p σ (.pair τ₀ τ₁) hsymB_τ (.pair τ₀' τ₁') R_p hp_in
        cases heq_p with | pair _ heq₁ => exact ProjResShr_of_not_containsAnyRegion_own hm₁ heq₁ hnc shr₁
      iexists v₀, v₁, hv₀, hv₁, shr₀, shr₁, Bool.true
      isplitl []; · ipureintro; exact ⟨hm₀.valHasType, hm₁.valHasType, hc₀.symm, hshr_none₀, hshr_none₁, hmem_σ_r, hρ_σ, fun h_eq => by cases h_eq⟩
      iintro %ρ₂ ⟨%hρ₂_vars, %hρ₂_back⟩
      let S_sym' : SymCtx := (S_sym.put σ₀ (.owned v₀ shr₀)).put σ₁ (.owned v₁ shr₁)
      have hS₀ : S_sym' σ₀ = some (.owned v₀ shr₀) := by simp [S_sym', hne]
      have hS₁ : S_sym' σ₁ = some (.owned v₁ shr₁) := by simp [S_sym']
      have hS_old_erase : ∀ σ' ∈ (stateValSymBs Ω).erase σ, S_sym' σ' = S_sym σ' := fun σ' hm' => by
        have hmem_orig : σ' ∈ stateValSymBs Ω := List.mem_of_mem_erase hm'
        have hns₀ : σ' ≠ σ₀ := fun he => hfresh₀ (he ▸ stateContainsSym_of_mem_stateValSymBs hmem_orig)
        have hns₁ : σ' ≠ σ₁ := fun he => hfresh₁ (he ▸ stateContainsSym_of_mem_stateValSymBs hmem_orig)
        simp [S_sym', SymCtx.put, hns₀, hns₁]
      have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
          ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
        have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
        have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₁, hne₀]
      have hS_id_sym : ∀ σ', v_r.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' := fun σ' hc => by
        have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
        have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
        simp [S_sym', SymCtx.put, hne₀, hne₁]
      have hρ_pair_vars : ρ₂.vars = (ρ.vars.set (.sym σ₀) hv₀).set (.sym σ₁) hv₁ := by
        rw [hρ₂_vars]; rfl
      irevert Hpair_vf; rw [← hρ_pair_vars]; iintro Hpair_vf
      icases Hclose_vf $$ %L %S %ρ₂.vars %S_sym' %w_new %(.pair v₀ v₁) %(.pair hv₀ hv₁) %FracMap.empty %FracMap.empty %v_r'
          %⟨hvu, (fun _ _ => rfl), (fun _ _ => rfl), hρ_id_vars, hS_id_sym⟩ Hpair_vf with
        ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hvf'⟩
      have hv'_eq : hv' = hv_r := (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h) hhl_l).symm.trans hh_upd')).symm
      subst hv'
      rw [LLBC.Val.update_self_of_lookup hvl_l] at hv_upd'; injection hv_upd' with hveq; subst hveq
      have hfb_id : FracMap.add FracMap.empty fb_ctx = fracsEnv id₀ := by rw [hfb_e, hfb_u, FracMap.empty_add]
      have hfl_id : FracMap.add FracMap.empty fl_ctx = loanFracsEnv id₀ := by rw [hfl_e, hfl_u, FracMap.empty_add]
      ihave Hvf'' : OwnValLoanFrac γt L S ρ₂.vars (fracsEnv id₀) (loanFracsEnv id₀) v_r' v_llbc hv_r
          ((S_sym.put σ₀ (.owned v₀ shr₀)).put σ₁ (.owned v₁ shr₁)) $$ [Hvf']
      · rw [← hfb_id, ← hfl_id]; iexact Hvf'
      ihave Hid' : OwnIdEntry (GF := GF) γt L S ((S_sym.put σ₀ (.owned v₀ shr₀)).put σ₁ (.owned v₁ shr₁))
          ρ₂.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hpt Hvf'']
      · iapply (OwnIdEntry_equiv id₀ v_r').mpr
        iexists v_llbc, hv_r
        isplitl []
        · ipureintro
          refine ⟨hloc ▸ hvar, fun hn => False.elim (by
            have hnv := valHasNoBorrowMutAndLoans_of_lookup (hno_r (hloc ▸ hn)) hvl
            simp [valHasNoBorrowMutAndLoans] at hnv), fun _ => ?_⟩
          rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hρ_r (Val.isBot_false_of_lookup_ne_bot hvl rfl)]
        · isplitl [Hpt]
          · rw [hloc]; iexact Hpt
          · iexact Hvf''
      ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
          OwnIdEntry (GF := GF) γt L S ((S_sym.put σ₀ (.owned v₀ shr₀)).put σ₁ (.owned v₁ shr₁))
            ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') $$ [Hrest]
      · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
          by_cases hne_id : id' = id₀
          · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
          · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
            have hg' : Ω id' = some w' := by
              show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
            refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
              (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
              (fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₁, hne₀])).trans ?_
            exact OwnIdEntry.congr_symCtx fun σ' hc => by
              have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
              have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
              simp [SymCtx.put, hne₀, hne₁]) $$ Hrest
      isplitl [Hid' Hrest']
      · rw [hΩ₁]; dsimp only [State.expandSymPairProjs, State.set]
        iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2
        simp only [↓reduceIte]
        isplitl [Hid']; · iexact Hid'
        · iexact Hrest'
      isplitl [Habs]
      · dsimp only [Ω', State.expandSymPairProjs]; rw [hΩ₁]; dsimp only [State.set]
        dsimp only [OwnAbsList]; rw [BI.BigSepL.bigSepL_map]
        iapply (BI.BigSepL.bigSepL_mono fun {k B} hgetB => by
          have hB := List.mem_of_getElem? hgetB
          have hno_pb : ∀ τ' R_p, AbsProj.projBorrows σ τ' R_p ∈ B.projs → False := fun τ' R_p hp =>
            hwf.projWF.noProjBorrowsInValSymBs B hB σ τ' R_p hp hσ_mem
          have hS_other : ∀ p ∈ B.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId := fun p hp _ => by
            have hne₀ : p.symId ≠ σ₀ := fun he => hfresh₀ (Or.inr ⟨B, hB, by
              simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
              exact .inr ⟨p, hp, (AbsProj.containsSym_iff_symId_of_not_pending (hwf.noPendingProjs B hB p hp)).mpr he.symm⟩⟩)
            have hne₁ : p.symId ≠ σ₁ := fun he => hfresh₁ (Or.inr ⟨B, hB, by
              simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
              exact .inr ⟨p, hp, (AbsProj.containsSym_iff_symId_of_not_pending (hwf.noPendingProjs B hB p hp)).mpr he.symm⟩⟩)
            simp [S_sym', SymCtx.put, hne₀, hne₁]
          by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
          · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
            have hbk' : ρ₂.getBack B.absId = some (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ B backB) := by
              have hb2 := hρ₂_back B hB; simp only [hany, ↓reduceIte, hbk] at hb2; exact hb2
            have hwf_p := hwf.projWF.preserves_expandSymPair hwf.wf.allUniqueAbs hwf.wf.uniqueSym
              hlook hfresh₀ hfresh₁ hne hupd huniq
            have hB' : B.expandSymPair σ σ₀ σ₁ τ₀ τ₁ ∈ Ω'.abs := by
              dsimp only [Ω', State.expandSymPairProjs]; rw [List.mem_map]
              exact ⟨B, by rw [hΩ₁]; exact hB, rfl⟩
            exact OwnAbsEntry.expandSymPair (shr₀ := shr₀) (shr₁ := shr₁) (isOwn := Bool.true)
              hmem_σ_r hc₀.symm ⟨.owned v₀ shr₀, hS₀, rfl, rfl⟩ ⟨.owned v₁ shr₁, hS₁, rfl, rfl⟩
              hS_other (fun τ' R_p hp => hwf.projWF.projLoansEqUpToRegions B hB σ (.pair τ₀ τ₁) hsymB_τ τ' R_p hp)
              hno_pb (hwf.projWF.inSlotNodup B hB) (hwf_p.inSlotNodup _ hB') hne₀_σ hne₁_σ
              (fun τ₀' τ₁' R_p hp hnc => hshr_none₀ τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨B, hB, hp⟩) hnc)
              (fun τ₀' τ₁' R_p hp hnc => hshr_none₁ τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨B, hB, hp⟩) hnc)
              hbk hbk'
          · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
              Bool.eq_false_iff.mpr hany
            rw [RegionAbs.expandSymPair_eq_self_of_no_projLoans B σ σ₀ σ₁ τ₀ τ₁ hany_f]
            have hbk_eq : ρ₂.getBack B.absId = ρ.getBack B.absId := by
              have hb2 := hρ₂_back B hB; simp only [hany_f, Bool.false_eq_true, ↓reduceIte] at hb2; exact hb2
            refine (OwnAbsEntry.congr_env hbk_eq).trans (OwnAbsEntry.congr_symCtx fun σ' hc => ?_)
            simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
            obtain ⟨p, hp, hps⟩ := hc
            have hps_id : p.symId = σ' := by cases p <;> simp_all [AbsProj.symId, AbsProj.containsSym]
            subst hps_id
            have hne_σ : p.symId ≠ σ := fun he => by
              cases p with
              | projLoans s t r' =>
                simp only [AbsProj.symId] at he
                have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
                simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
              | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.containsSym] at hps
            exact hS_other p hp hne_σ) $$ Habs
      · rw [stateValSymBs_expandSymPairProjs, hΩ₁]
        have hperm : (stateValSymBs (Ω.set id₀ v_r')).Perm
            ((valAllSymBs (Val.mkSym σ₀ τ₀) ++ valAllSymBs (Val.mkSym σ₁ τ₁)) ++ (stateValSymBs Ω).erase σ) := by
          have h1 := stateValSymBs_set_perm_diff hget hvl hvu
          have h2 : valAllSymBs (.symB σ (.pair τ₀ τ₁)) = [σ] := rfl
          rw [h2] at h1
          have h3 : (stateValSymBs Ω).Perm ([σ] ++ (stateValSymBs Ω).erase σ) := by
            simpa using (List.perm_cons_erase hσ_mem)
          rw [List.perm_iff_count]; intro s
          have hc1 := List.perm_iff_count.mp h1 s
          have hc3 := List.perm_iff_count.mp h3 s
          simp only [List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢
          omega
        iapply (symRawShrBagOf_perm hperm.symm)
        iapply (symRawShrBagOf_append _ _).mpr
        simp only [eq_self, ↓reduceIte]
        isplitl [Htok₀ Htok₁]
        · iapply (symRawShrBagOf_append _ _).mpr
          isplitl [Htok₀]
          · iapply (symRawShrBagOf_mkSym (γt := γt) τ₀ hS₀); dsimp only [SymReal.shrOrig]; iexact Htok₀
          · iapply (symRawShrBagOf_mkSym (γt := γt) τ₁ hS₁); dsimp only [SymReal.shrOrig]; iexact Htok₁
        · iapply (symRawShrBagOf_congr_symCtx (γt := γt) hS_old_erase); iexact Hsb_rem
    | true =>
      obtain ⟨ℓ_shr, v_shr, vh_sub, hfind, hvl_s⟩ :=
        State.exists_findSharedLoanVal?_of_lookup hwf.wf.allUniqueAbs hwf.uniqueLoanShr hlook h_inShr
      obtain ⟨u_pl, hv_s, _, _, hvm⟩ := hval ℓ_shr v_shr hfind
      obtain ⟨u_llbc, hu_shr, hvm_u⟩ := valMatchesLLBCShr_lookup hvl_s hvm
      dsimp only [ValMatchesLLBCShr] at hvm_u
      rcases hvm_u with ⟨shrOrig, hρ_σ, hS_σ, hm_shr, htok_shr, _⟩
      cases hm_shr with | @pair _ _ v₀ v₁ hv₀ hv₁ hm₀ hm₁ =>
      let shr₀ := shrOrig.take (symShrLeaves τ₀ v₀ hv₀).length
      let shr₁ := shrOrig.drop (symShrLeaves τ₀ v₀ hv₀).length
      have hshr_eq : shrOrig = shr₀ ++ shr₁ := (List.take_append_drop _ _).symm
      have hS_σ' : S_sym σ = some (.shared (.pair v₀ v₁) (shr₀ ++ shr₁)) := by rw [← hshr_eq]; exact hS_σ
      have hc₀ : symShrLeafCount τ₀ v₀ = shr₀.length := by
        have hlen_tot := htok_shr.length_eq
        simp only [symShrLeaves, List.length_append] at hlen_tot
        have hle : (symShrLeaves τ₀ v₀ hv₀).length ≤ shrOrig.length := by omega
        have htake : shr₀.length = (symShrLeaves τ₀ v₀ hv₀).length := List.length_take_of_le hle
        have hlen := symShrLeaves_length_of_shr hm₀
        omega
      have hsb_split := symRawShrBagOf_erase_acc (GF := GF) (γt := γt) hσ_mem hsb_nd hS_σ'
      icases hsb_split.mp $$ Hsb with ⟨Htok_σ, Hsb_rem⟩
      ihave Htok₀₁ : symRawShrTokBag γt (shr₀ ++ shr₁) $$ [Htok_σ]
      · istop; dsimp only [SymReal.shrOrig]; exact .rfl
      icases (symRawShrTokBag_append γt shr₀ shr₁).mp $$ Htok₀₁ with ⟨Htok₀, Htok₁⟩
      have hshr_none₀ : ∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.pair τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
          τ₀'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shr₀ τ₀' v₀ := by
        intro τ₀' τ₁' R_p hm_p hnc
        rw [List.mem_flatMap] at hm_p; obtain ⟨A_p, hA_p, hp_in⟩ := hm_p
        have heq_p := hwf.projWF.projLoansEqUpToRegions A_p hA_p σ (.pair τ₀ τ₁) hsymB_τ (.pair τ₀' τ₁') R_p hp_in
        cases heq_p with | pair heq₀ _ => exact ProjResShr_of_not_containsAnyRegion_shr hm₀ heq₀ hnc shr₀
      have hshr_none₁ : ∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.pair τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
          τ₁'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shr₁ τ₁' v₁ := by
        intro τ₀' τ₁' R_p hm_p hnc
        rw [List.mem_flatMap] at hm_p; obtain ⟨A_p, hA_p, hp_in⟩ := hm_p
        have heq_p := hwf.projWF.projLoansEqUpToRegions A_p hA_p σ (.pair τ₀ τ₁) hsymB_τ (.pair τ₀' τ₁') R_p hp_in
        cases heq_p with | pair _ heq₁ => exact ProjResShr_of_not_containsAnyRegion_shr hm₁ heq₁ hnc shr₁
      iexists v₀, v₁, hv₀, hv₁, shr₀, shr₁, Bool.false
      isplitl []; · ipureintro; exact ⟨hm₀.valHasType, hm₁.valHasType, hc₀, hshr_none₀, hshr_none₁, hS_σ', hρ_σ, fun _ => ⟨rfl, hm₀, hm₁, hshr_eq ▸ htok_shr⟩⟩
      iintro %ρ₂ ⟨%hρ₂_vars, %hρ₂_back⟩
      let S_sym' : SymCtx := (S_sym.put σ₀ (.shared v₀ shr₀)).put σ₁ (.shared v₁ shr₁)
      have hS₀ : S_sym' σ₀ = some (.shared v₀ shr₀) := by simp [S_sym', hne]
      have hS₁ : S_sym' σ₁ = some (.shared v₁ shr₁) := by simp [S_sym']
      have hS_old_erase : ∀ σ' ∈ (stateValSymBs Ω).erase σ, S_sym' σ' = S_sym σ' := fun σ' hm' => by
        have hmem_orig : σ' ∈ stateValSymBs Ω := List.mem_of_mem_erase hm'
        have hns₀ : σ' ≠ σ₀ := fun he => hfresh₀ (he ▸ stateContainsSym_of_mem_stateValSymBs hmem_orig)
        have hns₁ : σ' ≠ σ₁ := fun he => hfresh₁ (he ▸ stateContainsSym_of_mem_stateValSymBs hmem_orig)
        simp [S_sym', SymCtx.put, hns₀, hns₁]
      have hρ₀_var : ρ₂.vars.lookup? (.sym σ₀) = some hv₀ := by
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne]
      have hρ₁_var : ρ₂.vars.lookup? (.sym σ₁) = some hv₁ := by
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set]
      cases hia : h.insideAbs with
      | false =>
        obtain ⟨id₀, v_r, v_r', hr, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
        have hvh_in : (holeToValHole h).insideSharedValue = Bool.true := by
          rw [holeToValHole_insideSharedValue]; exact h_inShr
        have hget_m : Iris.Std.get? Ω.env id₀ = some v_r := hget
        icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with
          ⟨Hid, Hrest⟩
        have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
            ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
          have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
          have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
          rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₁, hne₀]
        have hS_id_sym : ∀ σ', v_r.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' := fun σ' hc => by
          have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
          have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
          simp [S_sym', SymCtx.put, hne₀, hne₁]
        have htake : shrOrig.take (symShrLeaves τ₀ v₀ hv₀).length = shr₀ := rfl
        have hdrop : shrOrig.drop (symShrLeaves τ₀ v₀ hv₀).length = shr₁ := rfl
        ihave Hid' : OwnIdEntry (GF := GF) γt L S ((S_sym.put σ₀ (.shared v₀ shr₀)).put σ₁ (.shared v₁ shr₁))
            ρ₂.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hid]
        · have hfe_id : fracsEnv id₀ =
              (if id₀ == id₀ then FracMap.add FracMap.empty (fracsEnv id₀) else fracsEnv id₀) := by
            simp [FracMap.empty_add]
          iapply (OwnIdEntry.congr_frac
            (fracs := fun id' => if id' == id₀ then FracMap.add FracMap.empty (fracsEnv id₀) else fracsEnv id')
            hfe_id rfl)
          iapply (OwnIdEntry.update_at_shared_hole (P_tok := (emp : IProp GF)) (f_w := FracMap.empty)
            hvl hvu hvh_in
            (by rw [val_isBot_false_of_update_ne_bot hvu rfl, Val.isBot_false_of_lookup_ne_bot hvl rfl])
            (fun hno => False.elim (by
              have hnv := valHasNoBorrowMutAndLoans_of_lookup hno hvl
              simp [valHasNoBorrowMutAndLoans] at hnv))
            (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
            (fun _ _ => rfl) (fun _ _ => rfl) hρ_id_vars hS_id_sym
            (fun {q_amb a f_b f_l u_llbc hu} => by
              iintro ⟨Hsp, _⟩
              iapply (OwnShrPayload.expandSymPair hρ_σ hS_σ hm₀ hm₁ htok_shr hρ₀_var hρ₁_var
                (htake ▸ hS₀) (hdrop ▸ hS₁)) $$ Hsp))
          · isplitl [Hid]; · iexact Hid
            · ipureintro; trivial
        ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
            OwnIdEntry (GF := GF) γt L S ((S_sym.put σ₀ (.shared v₀ shr₀)).put σ₁ (.shared v₁ shr₁))
              ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') $$ [Hrest]
        · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
            by_cases hne_id : id' = id₀
            · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
            · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
              have hg' : Ω id' = some w' := by show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
              refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
                (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
                (fun σ' hc => by
                  have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                  have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                  rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₁, hne₀])).trans ?_
              exact OwnIdEntry.congr_symCtx fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                simp [SymCtx.put, hne₀, hne₁]) $$ Hrest
        isplitl [Hid' Hrest']
        · rw [hΩ₁]; dsimp only [State.expandSymPairProjs, State.set]
          iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2
          simp only [Bool.false_eq_true, ↓reduceIte]
          isplitl [Hid']; · iexact Hid'
          · iexact Hrest'
        isplitl [Habs]
        · dsimp only [Ω', State.expandSymPairProjs]; rw [hΩ₁]; dsimp only [State.set]
          dsimp only [OwnAbsList]; rw [BI.BigSepL.bigSepL_map]
          iapply (BI.BigSepL.bigSepL_mono fun {k B} hgetB => by
            have hB := List.mem_of_getElem? hgetB
            have hno_pb : ∀ τ' R_p, AbsProj.projBorrows σ τ' R_p ∈ B.projs → False := fun τ' R_p hp =>
              hwf.projWF.noProjBorrowsInValSymBs B hB σ τ' R_p hp hσ_mem
            have hS_other : ∀ p ∈ B.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId := fun p hp _ => by
              have hne₀ : p.symId ≠ σ₀ := fun he => hfresh₀ (Or.inr ⟨B, hB, by
                simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
                exact .inr ⟨p, hp, (AbsProj.containsSym_iff_symId_of_not_pending (hwf.noPendingProjs B hB p hp)).mpr he.symm⟩⟩)
              have hne₁ : p.symId ≠ σ₁ := fun he => hfresh₁ (Or.inr ⟨B, hB, by
                simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
                exact .inr ⟨p, hp, (AbsProj.containsSym_iff_symId_of_not_pending (hwf.noPendingProjs B hB p hp)).mpr he.symm⟩⟩)
              simp [S_sym', SymCtx.put, hne₀, hne₁]
            by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
            · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
              have hbk' : ρ₂.getBack B.absId = some (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ B backB) := by
                have hb2 := hρ₂_back B hB; simp only [hany, ↓reduceIte, hbk] at hb2; exact hb2
              have hwf_p := hwf.projWF.preserves_expandSymPair hwf.wf.allUniqueAbs hwf.wf.uniqueSym
                hlook hfresh₀ hfresh₁ hne hupd huniq
              have hB' : B.expandSymPair σ σ₀ σ₁ τ₀ τ₁ ∈ Ω'.abs := by
                dsimp only [Ω', State.expandSymPairProjs]; rw [List.mem_map]
                exact ⟨B, by rw [hΩ₁]; exact hB, rfl⟩
              exact OwnAbsEntry.expandSymPair (shr₀ := shr₀) (shr₁ := shr₁) (isOwn := Bool.false)
                hS_σ' hc₀ ⟨.shared v₀ shr₀, hS₀, rfl, rfl⟩ ⟨.shared v₁ shr₁, hS₁, rfl, rfl⟩
                hS_other (fun τ' R_p hp => hwf.projWF.projLoansEqUpToRegions B hB σ (.pair τ₀ τ₁) hsymB_τ τ' R_p hp)
                hno_pb (hwf.projWF.inSlotNodup B hB) (hwf_p.inSlotNodup _ hB') hne₀_σ hne₁_σ
                (fun τ₀' τ₁' R_p hp hnc => hshr_none₀ τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨B, hB, hp⟩) hnc)
                (fun τ₀' τ₁' R_p hp hnc => hshr_none₁ τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨B, hB, hp⟩) hnc)
                hbk hbk'
            · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
                Bool.eq_false_iff.mpr hany
              rw [RegionAbs.expandSymPair_eq_self_of_no_projLoans B σ σ₀ σ₁ τ₀ τ₁ hany_f]
              have hbk_eq : ρ₂.getBack B.absId = ρ.getBack B.absId := by
                have hb2 := hρ₂_back B hB; simp only [hany_f, Bool.false_eq_true, ↓reduceIte] at hb2; exact hb2
              refine (OwnAbsEntry.congr_env hbk_eq).trans (OwnAbsEntry.congr_symCtx fun σ' hc => ?_)
              simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
              obtain ⟨p, hp, hps⟩ := hc
              have hps_id : p.symId = σ' := by cases p <;> simp_all [AbsProj.symId, AbsProj.containsSym]
              subst hps_id
              have hne_σ : p.symId ≠ σ := fun he => by
                cases p with
                | projLoans s t r' =>
                  simp only [AbsProj.symId] at he
                  have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
                  simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
                | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.containsSym] at hps
              exact hS_other p hp hne_σ) $$ Habs
        · rw [stateValSymBs_expandSymPairProjs, hΩ₁]
          have hperm : (stateValSymBs (Ω.set id₀ v_r')).Perm
              ((valAllSymBs (Val.mkSym σ₀ τ₀) ++ valAllSymBs (Val.mkSym σ₁ τ₁)) ++ (stateValSymBs Ω).erase σ) := by
            have h1 := stateValSymBs_set_perm_diff hget hvl hvu
            have h3 : (stateValSymBs Ω).Perm ([σ] ++ (stateValSymBs Ω).erase σ) := by
              simpa using (List.perm_cons_erase hσ_mem)
            rw [List.perm_iff_count]; intro s
            have hc1 := List.perm_iff_count.mp h1 s
            have hc3 := List.perm_iff_count.mp h3 s
            simp only [List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢
            omega
          iapply (symRawShrBagOf_perm hperm.symm)
          iapply (symRawShrBagOf_append _ _).mpr
          simp only [Bool.false_eq_true, ↓reduceIte]
          isplitl [Htok₀ Htok₁]
          · iapply (symRawShrBagOf_append _ _).mpr
            isplitl [Htok₀]
            · iapply (symRawShrBagOf_mkSym (γt := γt) τ₀ hS₀); dsimp only [SymReal.shrOrig]; iexact Htok₀
            · iapply (symRawShrBagOf_mkSym (γt := γt) τ₁ hS₁); dsimp only [SymReal.shrOrig]; iexact Htok₁
          · iapply (symRawShrBagOf_congr_symCtx (γt := γt) hS_old_erase); iexact Hsb_rem
      | true =>
        obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
          abs_lookup_update_of_insideAbs_true hia hlook hupd
        have hA_h : A_h ∈ Ω.abs := List.mem_of_find?_eq_some hfA
        have hAid_h : A_h.absId = absId :=
          beq_iff_eq.mp (List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hfA)
        have hnb_path : valHoleHasBorrowMut (holeToValHole h) = Bool.false :=
          valHoleHasBorrowMut_false_of_absValNoNestedRef_lookup_symB
            (hwf.noNestedRef.2 A_h hA_h v_r (List.mem_of_getElem? hidx)) hvl
        have hu_ls : ∀ ℓ, (Val.symB σ (.pair τ₀ τ₁)).containsLoanShr ℓ = Bool.false := fun _ => rfl
        have hu_br : ∀ ℓ, (Val.symB σ (.pair τ₀ τ₁)).containsBorrowShrRes ℓ = Bool.false := fun _ => rfl
        have hu_lm : activeLoanMutTys (.symB σ (.pair τ₀ τ₁)) = [] := rfl
        have hu_bm : activeBorrowMutTys (.symB σ (.pair τ₀ τ₁)) = [] := rfl
        have hu_lmd : (Val.symB σ (.pair τ₀ τ₁)).activeLoansMutData = [] := rfl
        have hu_bmd : (Val.symB σ (.pair τ₀ τ₁)).activeBorrowsMutData = [] := rfl
        obtain ⟨hlm_v, hbm_v, hlmd_v, hbmd_v, hls_v, htr_v, hbr_v⟩ :=
          Val.update_insideSharedValue_props hu_ls hw_nls hu_br hu_lm hw_lm hu_bm hw_bm
            hu_lmd hw_lmd hu_bmd hw_bmd hvl hvu hnb_path
        have hset_any_eq : ∀ (P : Val → Bool), (∀ ℓ_u : Unit, P v_r' = P v_r) →
            (A_h.vals.set idx v_r').any P = A_h.vals.any P := fun P hP => by
          apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]; constructor
          · rintro ⟨z, hz, hpz⟩
            obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
            by_cases hj : j = idx
            · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
              exact ⟨v_r, List.mem_of_getElem? hidx, by simpa [hP ()] using hpz⟩
            · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
              exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hpz⟩
          · rintro ⟨z, hz, hpz⟩
            obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
            by_cases hj : j = idx
            · subst hj; have : z = v_r := by
                have hg : A_h.vals[j]? = some z := List.getElem?_eq_some_iff.mpr ⟨hj_lt, hj_eq⟩
                rw [hidx] at hg; cases hg; rfl
              subst this
              exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, List.getElem_set_self ..⟩,
                by simpa [hP ()] using hpz⟩
            · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by
                rw [List.getElem_set_ne (Ne.symm hj)]; exact hj_eq⟩, hpz⟩
        have hbr_A : ∀ ℓ, ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).containsBorrowShrRes ℓ =
            A_h.containsBorrowShrRes ℓ := fun ℓ =>
          hset_any_eq (·.containsBorrowShrRes ℓ) (fun _ => (hbr_v ℓ).trans (by simp [hw_nbr ℓ]))
        have hls_A : ∀ ℓ, ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).containsLoanShr ℓ =
            A_h.containsLoanShr ℓ := fun ℓ =>
          hset_any_eq (·.containsLoanShr ℓ) (fun _ => hls_v ℓ)
        have hmut_A : ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).loansMutData = A_h.loansMutData ∧
            regionAbsLoanMutTys { A_h with vals := A_h.vals.set idx v_r' } = regionAbsLoanMutTys A_h := by
          constructor
          · simp only [RegionAbs.loansMutData]; exact flatMap_list_set_eq hidx hlmd_v
          · exact flatMap_list_set_eq hidx hlm_v
        have hbor_A : ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).borrowsMutData = A_h.borrowsMutData ∧
            regionAbsBorrowMutTys { A_h with vals := A_h.vals.set idx v_r' } = regionAbsBorrowMutTys A_h := by
          constructor
          · simp only [RegionAbs.borrowsMutData]; exact flatMap_list_set_eq hidx hbmd_v
          · exact flatMap_list_set_eq hidx hbm_v
        have htrip_A : ∀ ℓ_s p ℓ', NestedShrTriple (A_h.vals.set idx v_r') ℓ_s p ℓ' → NestedShrTriple A_h.vals ℓ_s p ℓ' := by
          intro ℓ_s p ℓ' ⟨z, hz, hzt⟩
          obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
          by_cases hj : j = idx
          · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
            exact ⟨v_r, List.mem_of_getElem? hidx, (htr_v ℓ_s p ℓ').mp hzt⟩
          · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
            exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hzt⟩
        have hin_A_eq : ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).inSlotData = A_h.inSlotData := by
          simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, hmut_A.1]
        isplitl [Henv]
        · rw [hΩ₁]; dsimp only [State.updateAbsVals]
          iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
            have hg' : Ω id' = some w' := hg
            refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
              (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
              (fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₁, hne₀])).trans ?_
            exact OwnIdEntry.congr_symCtx fun σ' hc => by
              have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
              have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
              simp [SymCtx.put, hne₀, hne₁]) $$ Henv
        isplitl [Habs]
        · dsimp only [Ω', State.expandSymPairProjs]; rw [hΩ₁]; dsimp only [State.updateAbsVals]
          dsimp only [OwnAbsList]; rw [BI.BigSepL.bigSepL_map, BI.BigSepL.bigSepL_map]
          iapply (BI.BigSepL.bigSepL_mono fun {k B} hgetB => by
            have hB := List.mem_of_getElem? hgetB
            have hno_pb : ∀ τ' R_p, AbsProj.projBorrows σ τ' R_p ∈ B.projs → False := fun τ' R_p hp =>
              hwf.projWF.noProjBorrowsInValSymBs B hB σ τ' R_p hp hσ_mem
            have hS_other : ∀ p ∈ B.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId := fun p hp _ => by
              have hne₀ : p.symId ≠ σ₀ := fun he => hfresh₀ (Or.inr ⟨B, hB, by
                simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
                exact .inr ⟨p, hp, (AbsProj.containsSym_iff_symId_of_not_pending (hwf.noPendingProjs B hB p hp)).mpr he.symm⟩⟩)
              have hne₁ : p.symId ≠ σ₁ := fun he => hfresh₁ (Or.inr ⟨B, hB, by
                simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
                exact .inr ⟨p, hp, (AbsProj.containsSym_iff_symId_of_not_pending (hwf.noPendingProjs B hB p hp)).mpr he.symm⟩⟩)
              simp [S_sym', SymCtx.put, hne₀, hne₁]
            have hwf_p := hwf.projWF.preserves_expandSymPair hwf.wf.allUniqueAbs hwf.wf.uniqueSym
              hlook hfresh₀ hfresh₁ hne hupd huniq
            by_cases hBid : B.absId = absId
            · have hBA : B = A_h := abs_eq_of_nodup_absId habs_nodup hB hA_h (hBid.trans hAid_h.symm)
              subst B
              have hbeq : (A_h.absId == absId) = Bool.true := beq_iff_eq.mpr hBid
              simp only [hbeq, ↓reduceIte]
              let A_mid : RegionAbs := { A_h with vals := A_h.vals.set idx v_r' }
              have hstep1 : OwnAbsEntry (GF := GF) γt M L S S_sym ρ (fracsReq A_h.absId) (fracsOut A_h.absId) A_h ⊢
                  OwnAbsEntry γt M L S S_sym ρ (fracsReq A_mid.absId) (fracsOut A_mid.absId) A_mid :=
                OwnAbsEntry.update_insideSharedValue_eq (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                  rfl hmut_A hbor_A hbr_A hls_A htrip_A
              have hB' : A_mid.expandSymPair σ σ₀ σ₁ τ₀ τ₁ ∈ Ω'.abs := by
                dsimp only [Ω', State.expandSymPairProjs]; rw [List.mem_map]; refine ⟨A_mid, ?_, rfl⟩
                rw [hΩ₁]; exact List.mem_map.mpr ⟨A_h, hA_h, by simp [hBid, A_mid]⟩
              by_cases hany : A_h.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
              · obtain ⟨backA, hbk⟩ := Option.isSome_iff_exists.mp (hbacks A_h hA_h)
                have hbk' : ρ₂.getBack A_mid.absId = some (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ A_mid backA) := by
                  have hb2 := hρ₂_back A_h hA_h; simp only [hany, ↓reduceIte, hbk] at hb2
                  rwa [wrapBackExpandPair_congr_inSlotData hin_A_eq rfl]
                have hres := hstep1.trans (OwnAbsEntry.expandSymPair (shr₀ := shr₀) (shr₁ := shr₁) (isOwn := Bool.false)
                  hS_σ' hc₀ ⟨.shared v₀ shr₀, hS₀, rfl, rfl⟩ ⟨.shared v₁ shr₁, hS₁, rfl, rfl⟩
                  hS_other (fun τ' R_p hp => hwf.projWF.projLoansEqUpToRegions A_h hA_h σ (.pair τ₀ τ₁) hsymB_τ τ' R_p hp)
                  hno_pb (hin_A_eq ▸ hwf.projWF.inSlotNodup A_h hA_h) (hwf_p.inSlotNodup _ hB') hne₀_σ hne₁_σ
                  (fun τ₀' τ₁' R_p hp hnc => hshr_none₀ τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨A_h, hA_h, hp⟩) hnc)
                  (fun τ₀' τ₁' R_p hp hnc => hshr_none₁ τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨A_h, hA_h, hp⟩) hnc)
                  hbk hbk')
                simpa [A_mid] using hres
              · have hany_f : A_h.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
                  Bool.eq_false_iff.mpr hany
                have hhexp : A_mid.expandSymPair σ σ₀ σ₁ τ₀ τ₁ = A_mid :=
                  RegionAbs.expandSymPair_eq_self_of_no_projLoans A_mid σ σ₀ σ₁ τ₀ τ₁ hany_f
                have hbk_eq : ρ₂.getBack A_mid.absId = ρ.getBack A_mid.absId := by
                  have hb2 := hρ₂_back A_h hA_h; simp only [hany_f, Bool.false_eq_true, ↓reduceIte] at hb2; exact hb2
                have hres := hstep1.trans ((OwnAbsEntry.congr_env hbk_eq).trans (OwnAbsEntry.congr_symCtx fun σ' hc => by
                  simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
                  obtain ⟨p, hp, hps⟩ := hc
                  have hps_id : p.symId = σ' := by cases p <;> simp_all [AbsProj.symId, AbsProj.containsSym]
                  subst hps_id
                  have hne_σ : p.symId ≠ σ := fun he => by
                    cases p with
                    | projLoans s t r' =>
                      simp only [AbsProj.symId] at he
                      have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
                      simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
                    | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
                    | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.containsSym] at hps
                  exact hS_other p hp hne_σ))
                simpa [A_mid, hhexp] using hres
            · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte]
              by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
              · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
                have hbk' : ρ₂.getBack B.absId = some (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ B backB) := by
                  have hb2 := hρ₂_back B hB; simp only [hany, ↓reduceIte, hbk] at hb2; exact hb2
                have hB' : B.expandSymPair σ σ₀ σ₁ τ₀ τ₁ ∈ Ω'.abs := by
                  dsimp only [Ω', State.expandSymPairProjs]; rw [List.mem_map]; refine ⟨B, ?_, rfl⟩
                  rw [hΩ₁]; exact List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hBid]⟩
                exact OwnAbsEntry.expandSymPair (shr₀ := shr₀) (shr₁ := shr₁) (isOwn := Bool.false)
                  hS_σ' hc₀ ⟨.shared v₀ shr₀, hS₀, rfl, rfl⟩ ⟨.shared v₁ shr₁, hS₁, rfl, rfl⟩
                  hS_other (fun τ' R_p hp => hwf.projWF.projLoansEqUpToRegions B hB σ (.pair τ₀ τ₁) hsymB_τ τ' R_p hp)
                  hno_pb (hwf.projWF.inSlotNodup B hB) (hwf_p.inSlotNodup _ hB') hne₀_σ hne₁_σ
                  (fun τ₀' τ₁' R_p hp hnc => hshr_none₀ τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨B, hB, hp⟩) hnc)
                  (fun τ₀' τ₁' R_p hp hnc => hshr_none₁ τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨B, hB, hp⟩) hnc)
                  hbk hbk'
              · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
                  Bool.eq_false_iff.mpr hany
                rw [RegionAbs.expandSymPair_eq_self_of_no_projLoans B σ σ₀ σ₁ τ₀ τ₁ hany_f]
                have hbk_eq : ρ₂.getBack B.absId = ρ.getBack B.absId := by
                  have hb2 := hρ₂_back B hB; simp only [hany_f, Bool.false_eq_true, ↓reduceIte] at hb2; exact hb2
                refine (OwnAbsEntry.congr_env hbk_eq).trans (OwnAbsEntry.congr_symCtx fun σ' hc => ?_)
                simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
                obtain ⟨p, hp, hps⟩ := hc
                have hps_id : p.symId = σ' := by cases p <;> simp_all [AbsProj.symId, AbsProj.containsSym]
                subst hps_id
                have hne_σ : p.symId ≠ σ := fun he => by
                  cases p with
                  | projLoans s t r' =>
                    simp only [AbsProj.symId] at he
                    have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
                    simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
                  | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
                  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.containsSym] at hps
                exact hS_other p hp hne_σ) $$ Habs
        · rw [stateValSymBs_expandSymPairProjs, hΩ₁]
          have hperm : (stateValSymBs (Ω.updateAbsVals absId (A_h.vals.set idx v_r'))).Perm
              ((valAllSymBs (Val.mkSym σ₀ τ₀) ++ valAllSymBs (Val.mkSym σ₁ τ₁)) ++ (stateValSymBs Ω).erase σ) := by
            have h1 := stateValSymBs_updateAbsVals_perm_diff hwf.wf.allUniqueAbs hfA hidx hvl hvu
            have h3 : (stateValSymBs Ω).Perm ([σ] ++ (stateValSymBs Ω).erase σ) := by
              simpa using (List.perm_cons_erase hσ_mem)
            rw [List.perm_iff_count]; intro s
            have hc1 := List.perm_iff_count.mp h1 s
            have hc3 := List.perm_iff_count.mp h3 s
            simp only [List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢
            omega
          iapply (symRawShrBagOf_perm hperm.symm)
          iapply (symRawShrBagOf_append _ _).mpr
          simp only [Bool.false_eq_true, ↓reduceIte]
          isplitl [Htok₀ Htok₁]
          · iapply (symRawShrBagOf_append _ _).mpr
            isplitl [Htok₀]
            · iapply (symRawShrBagOf_mkSym (γt := γt) τ₀ hS₀); dsimp only [SymReal.shrOrig]; iexact Htok₀
            · iapply (symRawShrBagOf_mkSym (γt := γt) τ₁ hS₁); dsimp only [SymReal.shrOrig]; iexact Htok₁
          · iapply (symRawShrBagOf_congr_symCtx (γt := γt) hS_old_erase); iexact Hsb_rem
  icases Hprep with ⟨%v₀, %v₁, %hv₀, %hv₁, %shr₀, %shr₁, %isOwn,
      ⟨%hwt₀, %hwt₁, %hc₀, %hshr_none₀, %hshr_none₁, %hS_σ, %hρ_σ, %hshr_info⟩, Hcont⟩
  have hrd : readHoleStateData? Ω ρ.vars h = some (.pair hv₀ hv₁) := by
    have hmap : (Ω.lookup h).map Val.stripLoans = some (.symB σ (.pair τ₀ τ₁)) := by
      simp [hlook, Val.stripLoans]
    simpa [readHoleStateData?, hmap] using hρ_σ
  obtain ⟨f_h, hf_h⟩ := holeToITreeState_isSome_of_readHoleStateData (E := Eff) hrd
  have hfρ := holeToITreeState_eq_ret hf_h hrd
  let ρ₁ := (ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁
  obtain ⟨ρ₂, hwrap⟩ := applyAbsBackWrap?_exists_of_all_backs σ
    (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁) Ω.abs ρ₁ (fun B hB => hbacks B hB)
  have hρ₂_vars : ρ₂.vars = ρ₁.vars := applyAbsBackWrap?_vars hwrap
  have hρ₂_back : ∀ B ∈ Ω.abs, ρ₂.getBack B.absId =
      if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
      then match ρ.getBack B.absId with
        | some backB => some (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ B backB)
        | none => none
      else ρ.getBack B.absId := fun B hB => by
    by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
    · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
      have hbk1 : ρ₁.getBack B.absId = some backB := hbk
      simp only [hany, ↓reduceIte, hbk]
      exact getBack_applyAbsBackWrap?_of_nodup hwrap habs_nodup hB hany hbk1
    · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
        Bool.eq_false_iff.mpr hany
      simp only [hany_f, Bool.false_eq_true, ↓reduceIte]
      exact getBack_applyAbsBackWrap?_of_no_projLoans hwrap fun A hA he => by
        have hEq := abs_eq_of_nodup_absId habs_nodup hA hB he; subst hEq; exact hany_f
  have hρ_old_sym : ∀ σ', ¬ Ω.FreshSym σ' → ρ₂.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hnf => by
    have hne₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
    have hne₁ : σ' ≠ σ₁ := fun he => hnf (he.symm ▸ hfresh₁)
    change ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ')
    rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set, hne₁, hne₀]
  have hρ_old_cs : ∀ σ', Ω.containsSym σ' → ρ₂.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hc =>
    hρ_old_sym σ' (fun hfr => hfr hc)
  have hρ₀_get : ρ₂.getVar (.sym σ₀) = some hv₀ := by
    change ρ₂.vars.lookup? (.sym σ₀) = some hv₀
    rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set, hne]
  have hρ₁_get : ρ₂.getVar (.sym σ₁) = some hv₁ := by
    change ρ₂.vars.lookup? (.sym σ₁) = some hv₁
    rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set]
  have hwf' := hwf.preserves_expandSymPair hm hlook hfresh₀ hfresh₁ hne hupd huniq habsShr
    hρ_old_cs ⟨hv₀, hρ₀_get, hwt₀⟩ ⟨hv₁, hρ₁_get, hwt₁⟩
  irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWith]
  rw [wpWith_applyReorgExpandSymPairITree _ M Φ_panic Ω h σ σ₀ σ₁ τ₀ τ₁ k ρ hf_h hfρ hwrap]
  iintro Hwp
  icases Hcont $$ %ρ₂ %⟨hρ₂_vars, hρ₂_back⟩ with ⟨Henv', Habs', Hsb'⟩
  imodintro
  iexists ρ₂
  isplitl []; · ipureintro; exact hwf'
  isplitl [Henv' Habs' Hpool Hsb']
  · let S_sym' := (S_sym.put σ₀ (if isOwn then .owned v₀ shr₀ else .shared v₀ shr₀)).put σ₁
      (if isOwn then .owned v₁ shr₁ else .shared v₁ shr₁)
    dsimp only [OwnStateFrameAt]
    iexists L, S, S_sym', uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []
    · ipureintro
      exact ExtSymCtxPin.of_expandSymPair hExt hfresh₀ hfresh₁ hupd fun σ' hnf => by
        have hns₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
        have hns₁ : σ' ≠ σ₁ := fun he => hnf (he.symm ▸ hfresh₁)
        simp [S_sym', SymCtx.put, hns₀, hns₁]
    unfold OwnStateWith
    isplitl []
    · ipureintro
      have hmap_ids : Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
        dsimp only [Ω', State.expandSymPairProjs]
        rw [List.map_map]
        have hcomp : List.map (RegionAbs.absId ∘ RegionAbs.expandSymPair σ σ₀ σ₁ τ₀ τ₁) Ω₁.abs =
            Ω₁.abs.map RegionAbs.absId := List.map_congr_left (fun B _ => rfl)
        rw [hcomp, State.abs_map_absId_update hupd]
      have hfold_abs : foldAbsFrac Ω'.abs fracsOut = foldAbsFrac Ω.abs fracsOut :=
        foldAbsFrac_congr_absId hmap_ids fun _ _ => rfl
      have hfold_env : foldEnvFrac Ω'.env fracsEnv = foldEnvFrac Ω.env fracsEnv ∧
          foldEnvFrac Ω'.env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
        cases hia : h.insideAbs with
        | true =>
          obtain ⟨absId, idx, A_h, v_r, v_r', _, _, _, _, _, _, hΩ₁⟩ :=
            abs_lookup_update_of_insideAbs_true hia hlook hupd
          have henv_eq : Ω'.env = Ω.env := by dsimp only [Ω', State.expandSymPairProjs]; rw [hΩ₁]; rfl
          rw [henv_eq]; exact ⟨rfl, rfl⟩
        | false =>
          obtain ⟨id₀, v_r, v_r', _, hget, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
          have henv_eq : Ω'.env = (Ω.set id₀ v_r').env := by dsimp only [Ω', State.expandSymPairProjs]; rw [hΩ₁]
          rw [henv_eq]
          have hfe : (fun id' => if id' == id₀ then fracsEnv id₀ else fracsEnv id') = fracsEnv :=
            funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
          have hfl : (fun id' => if id' == id₀ then loanFracsEnv id₀ else loanFracsEnv id') = loanFracsEnv :=
            funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
          constructor
          · dsimp only [State.set]
            have h1 := foldEnvFrac_set_of_some fracsEnv (fracsEnv id₀) hget (w := v_r')
            rw [hfe] at h1; exact h1.trans (foldEnvFrac_delete fracsEnv hget).symm
          · dsimp only [State.set]
            have h1 := foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id₀) hget (w := v_r')
            rw [hfl] at h1; exact h1.trans (foldEnvFrac_delete loanFracsEnv hget).symm
      have hw_nlm : ∀ ℓ, w_new.containsLoanMut ℓ = Bool.false := fun ℓ => by
        have hmk : ∀ s t, (Val.mkSym s t).containsLoanMut ℓ = Bool.false := fun s t => by
          dsimp only [Val.mkSym]; split <;> rfl
        simp [w_new, Val.containsLoanMut, hmk]
      have hval_eqs : ∀ {v_r v_r' : Val} {vh : ValHole},
          v_r.lookup vh = some (.symB σ (.pair τ₀ τ₁)) → v_r.update vh w_new = some v_r' →
          (∀ ℓ, v_r'.containsBorrowShrRes ℓ = v_r.containsBorrowShrRes ℓ) ∧
          (∀ ℓ, v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ) ∧
          (∀ ℓ, v_r'.containsLoanMut ℓ = v_r.containsLoanMut ℓ) ∧
          (∀ ℓ, v_r'.containsLoan ℓ = v_r.containsLoan ℓ) := fun {v_r v_r' vh} hvl hvu => by
        obtain ⟨h1, h2, h3, h4⟩ := val_contains_or_of_lookup_update hvl hvu
        exact ⟨fun ℓ => by simpa [Val.containsBorrowShrRes, hw_nbr ℓ] using h1 ℓ rfl,
          fun ℓ => by simpa [Val.containsLoanShr, hw_nls ℓ] using h2 ℓ rfl,
          fun ℓ => by simpa [Val.containsLoanMut, hw_nlm ℓ] using h3 ℓ rfl,
          fun ℓ => by simpa [Val.containsLoan, hw_nln ℓ] using h4 ℓ rfl⟩
      have hstate_props :
          (∀ ℓ, Ω'.containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ) ∧
          (∀ ℓ, Ω'.containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ) ∧
          (∀ ℓ, Ω'.containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ) ∧
          (∀ ℓ, Ω'.containsLoan ℓ ↔ Ω.containsLoan ℓ) ∧
          (∀ ℓ, (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) ↔
            (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true)) ∧
          (∀ ℓ, (∃ B' ∈ Ω'.abs, B'.containsLoanShr ℓ = Bool.true) ↔
            (∃ B ∈ Ω.abs, B.containsLoanShr ℓ = Bool.true)) := by
        cases hia : h.insideAbs with
        | false =>
          obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
          obtain ⟨hbr, hls, hlm, hln⟩ := hval_eqs hvl hvu
          have henv_eq : ∀ id', Ω'.get? id' = (Ω.set id₀ v_r').get? id' := fun id' => by
            dsimp only [Ω', State.expandSymPairProjs, State.get?]; rw [hΩ₁]
          have habs_eq : Ω'.abs = Ω.abs.map (RegionAbs.expandSymPair σ σ₀ σ₁ τ₀ τ₁) := by
            dsimp only [Ω', State.expandSymPairProjs]; rw [hΩ₁]; rfl
          have h_env_ls : ∀ ℓ, (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) ↔
              (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) := fun ℓ => by
            constructor
            · rintro ⟨id', u', hg', hcu'⟩; rw [henv_eq] at hg'
              by_cases he : id' = id₀
              · subst he; rw [State.set_self] at hg'; cases hg'; exact ⟨id', v_r, hget, by rwa [← hls ℓ]⟩
              · rw [State.set_ne _ _ he] at hg'; exact ⟨id', u', hg', hcu'⟩
            · rintro ⟨id', u', hg, hcu⟩
              by_cases he : id' = id₀
              · subst he; rw [hget] at hg; cases hg
                exact ⟨id', v_r', by rw [henv_eq, State.set_self], by rwa [hls ℓ]⟩
              · exact ⟨id', u', by rw [henv_eq, State.set_ne _ _ he]; exact hg, hcu⟩
          have h_abs_ls : ∀ ℓ, (∃ B' ∈ Ω'.abs, B'.containsLoanShr ℓ = Bool.true) ↔
              (∃ B ∈ Ω.abs, B.containsLoanShr ℓ = Bool.true) := fun ℓ => by
            constructor
            · rintro ⟨B', hB', hc'⟩; rw [habs_eq, List.mem_map] at hB'; obtain ⟨B, hB, rfl⟩ := hB'
              exact ⟨B, hB, hc'⟩
            · rintro ⟨B, hB, hc⟩
              exact ⟨B.expandSymPair σ σ₀ σ₁ τ₀ τ₁, by rw [habs_eq]; exact List.mem_map_of_mem hB, hc⟩
          have hexp_kp : ∀ B : RegionAbs, ∀ ℓ,
              (B.expandSymPair σ σ₀ σ₁ τ₀ τ₁).containsProjsLoan ℓ = B.containsProjsLoan ℓ := fun B ℓ => by
            dsimp only [RegionAbs.containsProjsLoan, RegionAbs.expandSymPair]
            induction B.projs with
            | nil => rfl
            | cons p ps ih =>
              rw [List.flatMap_cons, List.any_append, absProj_expandSymPair_containsLoan, List.any_cons, ih]
          have hexp_ln : ∀ B : RegionAbs, ∀ ℓ,
              (B.expandSymPair σ σ₀ σ₁ τ₀ τ₁).containsLoan ℓ = B.containsLoan ℓ := fun B ℓ => by
            simp only [RegionAbs.containsLoan, hexp_kp]; rfl
          refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, h_env_ls, h_abs_ls⟩
          · simp only [State.containsLoanShr]; constructor <;> rintro (h | h)
            · exact .inl ((h_env_ls ℓ).mp h)
            · exact .inr ((h_abs_ls ℓ).mp h)
            · exact .inl ((h_env_ls ℓ).mpr h)
            · exact .inr ((h_abs_ls ℓ).mpr h)
          · simp only [State.containsBorrowShrRes, habs_eq, List.mem_map]; constructor
            · rintro (⟨id', u', hg', hc'⟩ | ⟨B', ⟨B, hB, rfl⟩, hc'⟩)
              · rw [henv_eq] at hg'; by_cases he : id' = id₀
                · subst he; rw [State.set_self] at hg'; cases hg'; exact .inl ⟨id', v_r, hget, by rwa [← hbr ℓ]⟩
                · rw [State.set_ne _ _ he] at hg'; exact .inl ⟨id', u', hg', hc'⟩
              · exact .inr ⟨B, hB, hc'⟩
            · rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
              · by_cases he : id' = id₀
                · subst he; rw [hget] at hg; cases hg
                  exact .inl ⟨id', v_r', by rw [henv_eq, State.set_self], by rwa [hbr ℓ]⟩
                · exact .inl ⟨id', u', by rw [henv_eq, State.set_ne _ _ he]; exact hg, hc⟩
              · exact .inr ⟨B.expandSymPair σ σ₀ σ₁ τ₀ τ₁, ⟨B, hB, rfl⟩, hc⟩
          · simp only [State.containsLoanMut, habs_eq, List.mem_map]; constructor
            · rintro (⟨id', u', hg', hc'⟩ | ⟨B', ⟨B, hB, rfl⟩, hc'⟩)
              · rw [henv_eq] at hg'; by_cases he : id' = id₀
                · subst he; rw [State.set_self] at hg'; cases hg'; exact .inl ⟨id', v_r, hget, by rwa [← hlm ℓ]⟩
                · rw [State.set_ne _ _ he] at hg'; exact .inl ⟨id', u', hg', hc'⟩
              · exact .inr ⟨B, hB, hc'⟩
            · rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
              · by_cases he : id' = id₀
                · subst he; rw [hget] at hg; cases hg
                  exact .inl ⟨id', v_r', by rw [henv_eq, State.set_self], by rwa [hlm ℓ]⟩
                · exact .inl ⟨id', u', by rw [henv_eq, State.set_ne _ _ he]; exact hg, hc⟩
              · exact .inr ⟨B.expandSymPair σ σ₀ σ₁ τ₀ τ₁, ⟨B, hB, rfl⟩, hc⟩
          · simp only [State.containsLoan, habs_eq, List.mem_map]; constructor
            · rintro (⟨id', u', hg', hc'⟩ | ⟨B', ⟨B, hB, rfl⟩, hc'⟩)
              · rw [henv_eq] at hg'; by_cases he : id' = id₀
                · subst he; rw [State.set_self] at hg'; cases hg'; exact .inl ⟨id', v_r, hget, by rwa [← hln ℓ]⟩
                · rw [State.set_ne _ _ he] at hg'; exact .inl ⟨id', u', hg', hc'⟩
              · exact .inr ⟨B, hB, by rwa [hexp_ln] at hc'⟩
            · rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
              · by_cases he : id' = id₀
                · subst he; rw [hget] at hg; cases hg
                  exact .inl ⟨id', v_r', by rw [henv_eq, State.set_self], by rwa [hln ℓ]⟩
                · exact .inl ⟨id', u', by rw [henv_eq, State.set_ne _ _ he]; exact hg, hc⟩
              · exact .inr ⟨B.expandSymPair σ σ₀ σ₁ τ₀ τ₁, ⟨B, hB, rfl⟩, by rwa [hexp_ln]⟩
        | true =>
          obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
            abs_lookup_update_of_insideAbs_true hia hlook hupd
          obtain ⟨hbr, hls, hlm, hln⟩ := hval_eqs hvl hvu
          have hA_h := List.mem_of_find?_eq_some hfA
          have hAid_h : A_h.absId = absId :=
            beq_iff_eq.mp (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hfA)
          have henv_eq : ∀ id', Ω'.get? id' = Ω.get? id' := fun id' => by
            dsimp only [Ω', State.expandSymPairProjs, State.get?]; rw [hΩ₁]; rfl
          have habs_eq : Ω'.abs = (Ω.updateAbsVals absId (A_h.vals.set idx v_r')).abs.map
              (RegionAbs.expandSymPair σ σ₀ σ₁ τ₀ τ₁) := by
            dsimp only [Ω', State.expandSymPairProjs]; rw [hΩ₁]
          have hset_any : ∀ (P : Val → Bool), P v_r' = P v_r →
              (A_h.vals.set idx v_r').any P = A_h.vals.any P := fun P hP => by
            apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]; constructor
            · rintro ⟨z, hz, hpz⟩
              obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
              by_cases hj : j = idx
              · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
                exact ⟨v_r, List.mem_of_getElem? hidx, by simpa [hP] using hpz⟩
              · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
                exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hpz⟩
            · rintro ⟨z, hz, hpz⟩
              obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
              by_cases hj : j = idx
              · subst hj; have : z = v_r := by
                  have hg : A_h.vals[j]? = some z := List.getElem?_eq_some_iff.mpr ⟨hj_lt, hj_eq⟩
                  rw [hidx] at hg; cases hg; rfl
                subst this
                exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, List.getElem_set_self ..⟩,
                  by simpa [hP] using hpz⟩
              · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by
                  rw [List.getElem_set_ne (Ne.symm hj)]; exact hj_eq⟩, hpz⟩
          have h_env_ls : ∀ ℓ, (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) ↔
              (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) := fun ℓ => by
            simp only [henv_eq]
          have h_abs_pred : ∀ (P : RegionAbs → Bool) (Pv : Val → Bool),
              (∀ B : RegionAbs, (B.expandSymPair σ σ₀ σ₁ τ₀ τ₁).vals = B.vals) →
              (∀ B : RegionAbs, P B = B.vals.any Pv) →
              Pv v_r' = Pv v_r →
              ((∃ B' ∈ Ω'.abs, P B' = Bool.true) ↔ (∃ B ∈ Ω.abs, P B = Bool.true)) := fun P Pv hexp hP hPv => by
            rw [habs_eq]; dsimp only [State.updateAbsVals]
            simp only [List.mem_map]; constructor
            · rintro ⟨B', ⟨B₁, ⟨B₀, hB₀, rfl⟩, rfl⟩, hc'⟩
              rw [hP, hexp] at hc'
              by_cases he : B₀.absId = absId
              · have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA_h (he.trans hAid_h.symm); subst B₀
                simp only [he, beq_self_eq_true, ↓reduceIte] at hc'
                rw [hset_any Pv hPv] at hc'
                exact ⟨A_h, hB₀, by rw [hP]; exact hc'⟩
              · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hc'
                exact ⟨B₀, hB₀, by rw [hP]; exact hc'⟩
            · rintro ⟨B₀, hB₀, hc⟩
              rw [hP] at hc
              by_cases he : B₀.absId = absId
              · have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA_h (he.trans hAid_h.symm); subst B₀
                refine ⟨({ A_h with vals := A_h.vals.set idx v_r' }).expandSymPair σ σ₀ σ₁ τ₀ τ₁,
                  ⟨{ A_h with vals := A_h.vals.set idx v_r' }, ⟨A_h, hB₀, by simp [he]⟩, rfl⟩, ?_⟩
                rw [hP, hexp, hset_any Pv hPv]; exact hc
              · refine ⟨B₀.expandSymPair σ σ₀ σ₁ τ₀ τ₁,
                  ⟨B₀, ⟨B₀, hB₀, by simp [beq_false_of_ne he]⟩, rfl⟩, ?_⟩
                rw [hP, hexp]; exact hc
          have h_ls : ∀ ℓ, (∃ B' ∈ Ω'.abs, B'.containsLoanShr ℓ = Bool.true) ↔
              (∃ B ∈ Ω.abs, B.containsLoanShr ℓ = Bool.true) := fun ℓ =>
            h_abs_pred (·.containsLoanShr ℓ) (·.containsLoanShr ℓ) (fun _ => rfl) (fun _ => rfl) (hls ℓ)
          have h_br : ∀ ℓ, (∃ B' ∈ Ω'.abs, B'.containsBorrowShrRes ℓ = Bool.true) ↔
              (∃ B ∈ Ω.abs, B.containsBorrowShrRes ℓ = Bool.true) := fun ℓ =>
            h_abs_pred (·.containsBorrowShrRes ℓ) (·.containsBorrowShrRes ℓ) (fun _ => rfl) (fun _ => rfl) (hbr ℓ)
          have h_lm : ∀ ℓ, (∃ B' ∈ Ω'.abs, B'.containsLoanMut ℓ = Bool.true) ↔
              (∃ B ∈ Ω.abs, B.containsLoanMut ℓ = Bool.true) := fun ℓ =>
            h_abs_pred (·.containsLoanMut ℓ) (·.containsLoanMut ℓ) (fun _ => rfl) (fun _ => rfl) (hlm ℓ)
          have h_ln : ∀ ℓ, (∃ B' ∈ Ω'.abs, B'.containsLoan ℓ = Bool.true) ↔
              (∃ B ∈ Ω.abs, B.containsLoan ℓ = Bool.true) := fun ℓ => by
            have h_vln : (∃ B' ∈ Ω'.abs, B'.containsValsLoan ℓ = Bool.true) ↔
                (∃ B ∈ Ω.abs, B.containsValsLoan ℓ = Bool.true) :=
              h_abs_pred (·.containsValsLoan ℓ) (·.containsLoan ℓ) (fun _ => rfl) (fun _ => rfl) (hln ℓ)
            have hexp_kp : ∀ B : RegionAbs,
                (B.expandSymPair σ σ₀ σ₁ τ₀ τ₁).containsProjsLoan ℓ = B.containsProjsLoan ℓ := fun B => by
              dsimp only [RegionAbs.containsProjsLoan, RegionAbs.expandSymPair]
              induction B.projs with
              | nil => rfl
              | cons p ps ih =>
                rw [List.flatMap_cons, List.any_append, absProj_expandSymPair_containsLoan, List.any_cons, ih]
            have h_kpln : (∃ B' ∈ Ω'.abs, B'.containsProjsLoan ℓ = Bool.true) ↔
                (∃ B ∈ Ω.abs, B.containsProjsLoan ℓ = Bool.true) := by
              rw [habs_eq]; dsimp only [State.updateAbsVals]
              simp only [List.mem_map]; constructor
              · rintro ⟨B', ⟨B₁, ⟨B₀, hB₀, rfl⟩, rfl⟩, hc'⟩
                rw [hexp_kp] at hc'
                by_cases he : B₀.absId = absId
                · simp only [he, beq_self_eq_true, ↓reduceIte] at hc'; exact ⟨B₀, hB₀, hc'⟩
                · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hc'; exact ⟨B₀, hB₀, hc'⟩
              · rintro ⟨B₀, hB₀, hc⟩
                by_cases he : B₀.absId = absId
                · refine ⟨({ B₀ with vals := A_h.vals.set idx v_r' }).expandSymPair σ σ₀ σ₁ τ₀ τ₁,
                    ⟨{ B₀ with vals := A_h.vals.set idx v_r' }, ⟨B₀, hB₀, by simp [he]⟩, rfl⟩, ?_⟩
                  rw [hexp_kp]; exact hc
                · refine ⟨B₀.expandSymPair σ σ₀ σ₁ τ₀ τ₁,
                    ⟨B₀, ⟨B₀, hB₀, by simp [beq_false_of_ne he]⟩, rfl⟩, ?_⟩
                  rw [hexp_kp]; exact hc
            simp only [RegionAbs.containsLoan, Bool.or_eq_true]
            constructor
            · rintro ⟨B', hB', h1 | h2⟩
              · obtain ⟨B, hB, hBv⟩ := h_vln.mp ⟨B', hB', h1⟩; exact ⟨B, hB, .inl hBv⟩
              · obtain ⟨B, hB, hBk⟩ := h_kpln.mp ⟨B', hB', h2⟩; exact ⟨B, hB, .inr hBk⟩
            · rintro ⟨B, hB, h1 | h2⟩
              · obtain ⟨B', hB', hBv⟩ := h_vln.mpr ⟨B, hB, h1⟩; exact ⟨B', hB', .inl hBv⟩
              · obtain ⟨B', hB', hBk⟩ := h_kpln.mpr ⟨B, hB, h2⟩; exact ⟨B', hB', .inr hBk⟩
          refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, h_env_ls, h_ls⟩
          · simp only [State.containsLoanShr, henv_eq, h_ls ℓ]
          · simp only [State.containsBorrowShrRes, henv_eq, h_br ℓ]
          · simp only [State.containsLoanMut, henv_eq, h_lm ℓ]
          · simp only [State.containsLoan, henv_eq, h_ln ℓ]
      have hsb_dom' : ∀ σ' ∈ stateValSymBs Ω', (S_sym' σ').isSome = Bool.true := fun σ' hm' => by
        rw [stateValSymBs_expandSymPairProjs] at hm'
        have hor : σ' = σ₀ ∨ σ' = σ₁ ∨ σ' ∈ stateValSymBs Ω := by
          have hmk : ∀ s₀ t₀, σ' ∈ valAllSymBs (Val.mkSym s₀ t₀) → σ' = s₀ := fun s₀ t₀ hmem => by
            cases hb : t₀.hasBorrows <;> simp [Val.mkSym, hb, valAllSymBs] at hmem
            exact hmem
          cases hia : h.insideAbs with
          | false =>
            obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
            rw [hΩ₁] at hm'
            have h1 := (stateValSymBs_set_perm_diff hget hvl hvu).mem_iff.mp (List.mem_append.mpr (.inl hm'))
            rcases List.mem_append.mp h1 with hm_Ω | hm_w
            · exact .inr (.inr hm_Ω)
            · simp only [valAllSymBs, List.mem_append] at hm_w
              rcases hm_w with h0 | h1'
              · exact .inl (hmk σ₀ τ₀ h0)
              · exact .inr (.inl (hmk σ₁ τ₁ h1'))
          | true =>
            obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
              abs_lookup_update_of_insideAbs_true hia hlook hupd
            rw [hΩ₁] at hm'
            have h1 := (stateValSymBs_updateAbsVals_perm_diff hwf.wf.allUniqueAbs hfA hidx hvl hvu).mem_iff.mp
              (List.mem_append.mpr (.inl hm'))
            rcases List.mem_append.mp h1 with hm_Ω | hm_w
            · exact .inr (.inr hm_Ω)
            · simp only [valAllSymBs, List.mem_append] at hm_w
              rcases hm_w with h0 | h1'
              · exact .inl (hmk σ₀ τ₀ h0)
              · exact .inr (.inl (hmk σ₁ τ₁ h1'))
        rcases hor with rfl | rfl | hm_Ω
        · simp [S_sym', SymCtx.put, hne]
        · simp [S_sym']
        · have hns₀ : σ' ≠ σ₀ := fun he => hfresh₀ (he ▸ stateContainsSym_of_mem_stateValSymBs hm_Ω)
          have hns₁ : σ' ≠ σ₁ := fun he => hfresh₁ (he ▸ stateContainsSym_of_mem_stateValSymBs hm_Ω)
          simpa [S_sym', SymCtx.put, hns₀, hns₁] using hsb_dom σ' hm_Ω
      have hproj_dom' : ∀ B' ∈ Ω'.abs, ∀ p ∈ B'.projs, (S_sym' p.symId).isSome = Bool.true := by
        intro B' hB' p hp
        dsimp only [Ω', State.expandSymPairProjs] at hB'
        rw [List.mem_map] at hB'; obtain ⟨B₁, hB₁, rfl⟩ := hB'
        have hB₀_projs : ∃ B₀ ∈ Ω.abs, B₁.projs = B₀.projs := by
          cases hia : h.insideAbs with
          | false =>
            obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
            rw [hΩ₁] at hB₁; exact ⟨B₁, hB₁, rfl⟩
          | true =>
            obtain ⟨absId, idx, A_h, v_r, v_r', _, _, _, _, _, _, hΩ₁⟩ :=
              abs_lookup_update_of_insideAbs_true hia hlook hupd
            rw [hΩ₁] at hB₁; dsimp only [State.updateAbsVals] at hB₁
            rw [List.mem_map] at hB₁; obtain ⟨B₀, hB₀, rfl⟩ := hB₁
            refine ⟨B₀, hB₀, by split <;> rfl⟩
        obtain ⟨B₀, hB₀, hpeq⟩ := hB₀_projs
        simp only [RegionAbs.expandSymPair, hpeq, List.mem_flatMap] at hp
        obtain ⟨p₀, hp₀, hp_in⟩ := hp
        have hp₀_ne₀ : p₀.symId ≠ σ₀ := fun he => hfresh₀ (Or.inr ⟨B₀, hB₀, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨p₀, hp₀, (AbsProj.containsSym_iff_symId_of_not_pending (hwf.noPendingProjs B₀ hB₀ p₀ hp₀)).mpr he.symm⟩⟩)
        have hp₀_ne₁ : p₀.symId ≠ σ₁ := fun he => hfresh₁ (Or.inr ⟨B₀, hB₀, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨p₀, hp₀, (AbsProj.containsSym_iff_symId_of_not_pending (hwf.noPendingProjs B₀ hB₀ p₀ hp₀)).mpr he.symm⟩⟩)
        cases p₀ with
        | projLoans s t R_p =>
          cases t with
          | pair a b =>
            simp only [AbsProj.expandSymPair] at hp_in
            split at hp_in
            · simp only [List.mem_append] at hp_in
              rcases hp_in with h0 | h1
              · split at h0 <;> simp only [List.mem_singleton, List.not_mem_nil] at h0 <;> try contradiction
                subst h0; simp [AbsProj.symId, S_sym', SymCtx.put, hne]
              · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1 <;> try contradiction
                subst h1; simp [AbsProj.symId, S_sym']
            · simp only [List.mem_singleton] at hp_in; subst hp_in
              simp [S_sym', SymCtx.put, hp₀_ne₀, hp₀_ne₁]
              exact hproj_dom B₀ hB₀ _ hp₀
          | _ =>
            simp only [AbsProj.expandSymPair, List.mem_singleton] at hp_in; subst hp_in
            simp [S_sym', SymCtx.put, hp₀_ne₀, hp₀_ne₁]; exact hproj_dom B₀ hB₀ _ hp₀
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp only [AbsProj.expandSymPair, List.mem_singleton] at hp_in; subst hp_in
          simp [S_sym', SymCtx.put, hp₀_ne₀, hp₀_ne₁]
          exact hproj_dom B₀ hB₀ _ hp₀
      have hw_nls_cnt : ∀ ℓ', w_new.countLoanShr ℓ' = 0 := fun ℓ' =>
        Val.countLoanShr_eq_zero_of_containsLoanShr_false (hw_nls ℓ')
      have huniq₁ : Ω₁.UniqueLoanShr := fun ℓ' => by
        have h := hwf'.uniqueLoanShr ℓ'
        have habs : absSumCnt (Val.countLoanShr ℓ') Ω'.abs = absSumCnt (Val.countLoanShr ℓ') Ω₁.abs := by
          dsimp only [Ω', State.expandSymPairProjs, absSumCnt]
          congr 1; simp [List.map_map]
        rcases h with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, by rw [← habs]; exact h3, by rw [← habs]; exact h4⟩
      have hfind_rel : ∀ ℓ' w₀, Ω.findSharedLoanVal? ℓ' = some w₀ →
          ∃ w₁, Ω'.findSharedLoanVal? ℓ' = some w₁ ∧
            (w₁ = w₀ ∨ ∃ vh_w, w₀.lookup vh_w = some (.symB σ (.pair τ₀ τ₁)) ∧ w₀.update vh_w w_new = some w₁) := by
        intro ℓ' w₀ hfw
        rw [State.findSharedLoanVal?_expandSymPairProjs]
        exact State.findSharedLoanVal?_update_of_countZero
          hwf.wf.allUniqueAbs hwf.uniqueLoanShr huniq₁ hlook hupd (fun _ => rfl) hw_nls_cnt hfw
      have hval' : ∀ ℓ v_shr, Ω'.findSharedLoanVal? ℓ = some v_shr →
          ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
            ValMatchesLLBCShr L S ρ₂.vars v_shr u_pl hv_s S_sym' := by
        intro ℓ' v_shr hf'
        have hf₁ : Ω₁.findSharedLoanVal? ℓ' = some v_shr := by
          simpa [Ω', State.findSharedLoanVal?_expandSymPairProjs] using hf'
        have hS_old_all : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ' := fun σ' hnf => by
          have hns₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
          have hns₁ : σ' ≠ σ₁ := fun he => hnf (he.symm ▸ hfresh₁)
          simp [S_sym', SymCtx.put, hns₀, hns₁]
        cases h_inShr' : h.insideSharedValue with
        | false =>
          have hf₀ : Ω.findSharedLoanVal? ℓ' = some v_shr := by
            rwa [← findSharedLoanVal?_eq_of_update_no_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr
              h_inShr' hlook hupd (fun _ => rfl) hw_nls ℓ']
          obtain ⟨u_pl, hv_s, hSℓ, hnls, hvm⟩ := hval ℓ' v_shr hf₀
          refine ⟨u_pl, hv_s, hSℓ, hnls, ?_⟩
          refine (ValMatchesLLBCShr.congr_env
            (fun σ' hc => (hρ_old_sym σ' (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hf₀ σ' hc)).symm)
            (ValMatchesLLBCShr.congr_symCtx
              (fun σ' hc => (hS_old_all σ'
                (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hf₀ σ' (valContainsSym_of_valContainsSymB hc))).symm)
              hvm))
        | true =>
          obtain ⟨hisOwn_f, hm₀, hm₁, htok⟩ := hshr_info h_inShr'
          have hc_Ω : Ω.containsLoanShr ℓ' := (hstate_props.1 ℓ').mp
            (State.containsLoanShr_of_findSharedLoanVal?_self hwf'.uniqueLoanShr hf')
          obtain ⟨w, hfw⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hwf.uniqueLoanShr ℓ') hc_Ω
          obtain ⟨w', hfw', hrel⟩ := State.findSharedLoanVal?_update_of_countZero
            hwf.wf.allUniqueAbs hwf.uniqueLoanShr huniq₁ hlook hupd (fun _ => rfl) hw_nls_cnt hfw
          rw [hf₁] at hfw'; cases hfw'
          obtain ⟨u_pl, hv_s, hSℓ, hnls_w, hvm⟩ := hval ℓ' w hfw
          have hvm' : ValMatchesLLBCShr L S ρ₂.vars w u_pl hv_s S_sym' :=
            ValMatchesLLBCShr.congr_env
              (fun σ' hc => (hρ_old_sym σ' (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hfw σ' hc)).symm)
              (ValMatchesLLBCShr.congr_symCtx
                (fun σ' hc => (hS_old_all σ'
                  (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hfw σ' (valContainsSym_of_valContainsSymB hc))).symm)
                hvm)
          rcases hrel with rfl | ⟨vh_w, hlk_w, hup_w⟩
          · exact ⟨u_pl, hv_s, hSℓ, hnls_w, hvm'⟩
          · refine ⟨u_pl, hv_s, hSℓ, hnls_w, ?_⟩
            have hρ_σ' : ρ₂.vars.lookup? (.sym σ) = some (.pair hv₀ hv₁) :=
              (hρ_old_sym σ (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs hσ_mem))).trans hρ_σ
            have hS_σ' : S_sym' σ = some (.shared (.pair v₀ v₁) (shr₀ ++ shr₁)) := by
              rw [hS_old_all σ (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs hσ_mem)), hS_σ, hisOwn_f]; rfl
            have htake : (shr₀ ++ shr₁).take (symShrLeaves τ₀ v₀ hv₀).length = shr₀ := by
              have hlen : (symShrLeaves τ₀ v₀ hv₀).length = shr₀.length :=
                (symShrLeaves_length_of_shr hm₀).trans hc₀
              rw [hlen, List.take_left]
            have hdrop : (shr₀ ++ shr₁).drop (symShrLeaves τ₀ v₀ hv₀).length = shr₁ := by
              have hlen : (symShrLeaves τ₀ v₀ hv₀).length = shr₀.length :=
                (symShrLeaves_length_of_shr hm₀).trans hc₀
              rw [hlen, List.drop_left]
            have hS₀' : S_sym' σ₀ = some (.shared v₀ ((shr₀ ++ shr₁).take (symShrLeaves τ₀ v₀ hv₀).length)) := by
              rw [htake]; simp [S_sym', SymCtx.put, hne, hisOwn_f]
            have hS₁' : S_sym' σ₁ = some (.shared v₁ ((shr₀ ++ shr₁).drop (symShrLeaves τ₀ v₀ hv₀).length)) := by
              rw [hdrop]; simp [S_sym', hisOwn_f]
            exact ValMatchesLLBCShr.update_at_hole (fun hvm_u =>
              ValMatchesLLBCShr.expandSymPair hρ_σ' hS_σ' hm₀ hm₁ htok
                (by simpa [SemEnv.getVar] using hρ₀_get)
                (by simpa [SemEnv.getVar] using hρ₁_get)
                hS₀' hS₁' hvm_u) hlk_w hup_w hvm'
      have hw_eval : EvalValData Ω' ρ₂.vars w_new (some (.pair hv₀ hv₁)) := by
        have hev_mk : ∀ s t hv, ρ₂.vars.lookup? (.sym s) = some hv →
            EvalValData Ω' ρ₂.vars (Val.mkSym s t) (some hv) := fun s t hv hlk => by
          cases hb : t.hasBorrows <;> dsimp only [Val.mkSym] <;> simp only [hb, Bool.false_eq_true, ↓reduceIte]
          · rw [← hlk]; exact .sym s t
          · rw [← hlk]; exact .symB s t
        exact .pair (hev_mk σ₀ τ₀ hv₀ (by simpa [SemEnv.getVar] using hρ₀_get))
          (hev_mk σ₁ τ₁ hv₁ (by simpa [SemEnv.getVar] using hρ₁_get))
      have hagree' : ShrCtxLocalEvalAgree qTargets Ω' ρ₂.vars S :=
        ShrCtxLocalEvalAgree.update_sym_hole hwf.uniqueLoanShr hagree hρ_σ
          (fun σ' hnf => hρ_old_sym σ' hnf) hw_eval hfind_rel
      have hshr_abs' : ∀ ℓ B', B' ∈ Ω'.abs → B'.containsLoanShr ℓ = Bool.true →
          optQpLe (fracsReq B'.absId ℓ)
            (f_pool.add ((foldEnvFrac Ω'.env fracsEnv).add (foldAbsFrac Ω'.abs fracsOut)) ℓ) := by
        intro ℓ B' hB' hc'
        rw [hfold_env.1, hfold_abs]
        have horig : ∃ B ∈ Ω.abs, B.absId = B'.absId ∧ B.containsLoanShr ℓ = Bool.true := by
          dsimp only [Ω', State.expandSymPairProjs] at hB'
          rw [List.mem_map] at hB'; obtain ⟨B₁, hB₁, rfl⟩ := hB'
          cases hia : h.insideAbs with
          | false =>
            obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
            rw [hΩ₁] at hB₁; exact ⟨B₁, hB₁, rfl, hc'⟩
          | true =>
            obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
              abs_lookup_update_of_insideAbs_true hia hlook hupd
            have hls := (hval_eqs hvl hvu).2.1 ℓ
            rw [hΩ₁] at hB₁; dsimp only [State.updateAbsVals] at hB₁
            rw [List.mem_map] at hB₁; obtain ⟨B₀, hB₀, rfl⟩ := hB₁
            by_cases he : B₀.absId = absId
            · have hA_h := List.mem_of_find?_eq_some hfA
              have hAid_h : A_h.absId = absId :=
                beq_iff_eq.mp (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hfA)
              have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA_h (he.trans hAid_h.symm); subst B₀
              simp only [he, beq_self_eq_true, ↓reduceIte, RegionAbs.expandSymPair, RegionAbs.containsLoanShr,
                List.any_eq_true] at hc' ⊢
              obtain ⟨z, hz, hzc⟩ := hc'
              obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
              by_cases hj : j = idx
              · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
                exact ⟨A_h, hA_h, hAid_h, ⟨v_r, List.mem_of_getElem? hidx, hls ▸ hzc⟩⟩
              · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
                exact ⟨A_h, hA_h, hAid_h,
                  ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hzc⟩⟩
            · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hc' ⊢
              exact ⟨B₀, hB₀, rfl, hc'⟩
        obtain ⟨B, hB, hBid, hc⟩ := horig
        rw [← hBid]
        exact hshr_abs ℓ B hB hc
      have hsb_nd' : (stateValSymBs Ω').Nodup := by
        have hperm_sb : (stateValSymBs Ω').Perm
            ((valAllSymBs (Val.mkSym σ₀ τ₀) ++ valAllSymBs (Val.mkSym σ₁ τ₁)) ++ (stateValSymBs Ω).erase σ) := by
          rw [stateValSymBs_expandSymPairProjs]
          have h3 : (stateValSymBs Ω).Perm ([σ] ++ (stateValSymBs Ω).erase σ) := by
            simpa using (List.perm_cons_erase hσ_mem)
          have h1 : (stateValSymBs Ω₁).Perm (valAllSymBs w_new ++ (stateValSymBs Ω).erase σ) := by
            cases hia : h.insideAbs with
            | false =>
              obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
              rw [hΩ₁]; have hperm := stateValSymBs_set_perm_diff hget hvl hvu
              rw [List.perm_iff_count]; intro s
              have hc1 := List.perm_iff_count.mp hperm s
              have hc3 := List.perm_iff_count.mp h3 s
              simp only [w_new, List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢; omega
            | true =>
              obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
                abs_lookup_update_of_insideAbs_true hia hlook hupd
              rw [hΩ₁]; have hperm := stateValSymBs_updateAbsVals_perm_diff hwf.wf.allUniqueAbs hfA hidx hvl hvu
              rw [List.perm_iff_count]; intro s
              have hc1 := List.perm_iff_count.mp hperm s
              have hc3 := List.perm_iff_count.mp h3 s
              simp only [w_new, List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢; omega
          exact h1
        rw [hperm_sb.nodup_iff]
        have hnd_er := hsb_nd.erase σ
        have hsub0 : valAllSymBs (Val.mkSym σ₀ τ₀) = [σ₀] ∨ valAllSymBs (Val.mkSym σ₀ τ₀) = [] := by
          cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, valAllSymBs]
        have hsub1 : valAllSymBs (Val.mkSym σ₁ τ₁) = [σ₁] ∨ valAllSymBs (Val.mkSym σ₁ τ₁) = [] := by
          cases hb : τ₁.hasBorrows <;> simp [Val.mkSym, hb, valAllSymBs]
        have hnotin0 : σ₀ ∉ (stateValSymBs Ω).erase σ := fun hm =>
          hfresh₀ (stateContainsSym_of_mem_stateValSymBs (List.mem_of_mem_erase hm))
        have hnotin1 : σ₁ ∉ (stateValSymBs Ω).erase σ := fun hm =>
          hfresh₁ (stateContainsSym_of_mem_stateValSymBs (List.mem_of_mem_erase hm))
        rcases hsub0 with h0 | h0 <;> rcases hsub1 with h1 | h1 <;>
          simp [h0, h1, hnd_er, hne, hnotin0, hnotin1]
      refine ⟨hmap_ids ▸ habs_nodup, hsb_nd', hsb_dom', hproj_dom', hls_nodup, hpool_mem,
        fun ℓ hc => hpool_res ℓ ((hstate_props.1 ℓ).mp hc),
        fun ℓ h => by rw [hfold_env.1, hfold_env.2, hfold_abs]; exact hshr_env ℓ ((hstate_props.2.2.2.2.1 ℓ).mp h),
        hshr_abs',
        fun ℓ q hqf => ⟨(hstate_props.2.1 ℓ).mpr (hqt ℓ q hqf).1,
          fun hc => (hqt ℓ q hqf).2.1 ((hstate_props.1 ℓ).mp hc),
          by rw [hfold_env.1, hfold_abs]; exact (hqt ℓ q hqf).2.2⟩,
        fun ℓ hs => by rw [hfold_env.1, hfold_abs] at hs; exact hS ℓ hs,
        hval', hagree',
        fun ℓ ℓ_pl hLe =>
          ⟨(hstate_props.2.2.2.1 ℓ).mpr (hL_ext ℓ ℓ_pl hLe).1,
           fun hc => (hL_ext ℓ ℓ_pl hLe).2.1 ((hstate_props.1 ℓ).mp hc),
           fun hc => (hL_ext ℓ ℓ_pl hLe).2.2.1 ((hstate_props.2.2.1 ℓ).mp hc),
           (hL_ext ℓ ℓ_pl hLe).2.2.2⟩,
        hS_ext⟩
    · irevert Habs' Hsb'
      dsimp only [Ω', S_sym', State.expandSymPairProjs]
      iintro Habs' Hsb'
      iframe Henv' Habs' Hpool Hsb'
  · iexact Hwp

private theorem OwnAbsList.extract_qReq_dom {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : SemEnv Eff} {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs} :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut abs ⊢
      ⌜∀ A ∈ abs, ∀ ℓ, (fracsReq A.absId ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true⌝ ∗
      OwnAbsList γt M L S S_sym ρ fracsReq fracsOut abs := by
  dsimp only [OwnAbsList]
  induction abs with
  | nil =>
    iintro Hemp; isplitl []; · ipureintro; intro A hA; cases hA
    · iexact Hemp
  | cons A abs ih =>
    iintro H
    icases (BI.BigSepL.bigSepL_cons (Φ := fun _ (a : RegionAbs) =>
      OwnAbsEntry (GF := GF) γt M L S S_sym ρ (fracsReq a.absId) (fracsOut a.absId) a)).mp $$ H with ⟨Hhd, Htl⟩
    icases ih $$ Htl with ⟨%htl, Htl⟩
    ihave ⟨%hq_dom, Hhd⟩ :
        ⌜∀ ℓ, (fracsReq A.absId ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true⌝ ∗
        OwnAbsEntry (GF := GF) γt M L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A $$ [Hhd]
    · dsimp only [OwnAbsEntry]
      icases Hhd with ⟨Htri, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq_dom⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
      isplitl []; · ipureintro; exact hq_dom
      · iframe Htri
        iexists v_back, rawHeld, projShrHeld, projMutHeld
        isplitl []; · ipureintro; exact ⟨hlook, hq_dom⟩
        · iframe Hraw Hpsh Hpmh Hinterp
    isplitl []
    · ipureintro
      intro B hB ℓ hs
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · exact hq_dom ℓ hs
      · exact htl B hB_tl ℓ hs
    · iapply (BI.BigSepL.bigSepL_cons (Φ := fun _ (a : RegionAbs) =>
        OwnAbsEntry (GF := GF) γt M L S S_sym ρ (fracsReq a.absId) (fracsOut a.absId) a)).mpr
      iframe Hhd Htl

private theorem shrTokBag_clear_single {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (S : ShrCtx)
    (f : FracMap) (ls : List Loan) (ℓ : Loan)
    (hnd : ls.Nodup) (hcov : ∀ ℓ', (f ℓ').isSome = Bool.true → ℓ' ∈ ls) :
    shrTokBag (GF := GF) γt L S f ls ⊢
      shrTokBag γt L S (fun ℓ' => if ℓ' == ℓ then none else f ℓ') ls := by
  cases hf : f ℓ with
  | none =>
    have hfun : (fun ℓ' => if ℓ' == ℓ then none else f ℓ') = f := funext fun ℓ' => by
      by_cases he : ℓ' = ℓ
      · subst he; simp [hf]
      · simp [beq_false_of_ne he]
    rw [hfun]
  | some q =>
    have hmem : ℓ ∈ ls := hcov ℓ (by simp [hf])
    iintro H
    icases (shrTokBag_extract_single (GF := GF) γt L S hf hmem hnd).mp $$ H with ⟨_, Hrest⟩
    iexact Hrest

private theorem OwnValLoanFrac.symB_lookup? {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} {f_bor f_loan : FracMap}
    {σ : SymId} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx} :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan (.symB σ τ) v_llbc hv S_sym ⊢
      ⌜ρ.lookup? (.sym σ) = some hv⌝ ∗
      OwnValLoanFrac γt L S ρ f_bor f_loan (.symB σ τ) v_llbc hv S_sym := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%shrOrig, %hp⟩
  isplitl []; · ipureintro; exact hp.1
  · iexists shrOrig; ipureintro; exact hp

private theorem shrCtxLocalEvalAgree_put {qTargets : FracMap} {Ω : State} {ρ : DataEnv}
    {S : ShrCtx} {ℓ : Loan} {u_pl : LLBC.Val} {hv : DataVal} {w : Val}
    (hagree : ShrCtxLocalEvalAgree qTargets Ω ρ S)
    (hfind : Ω.findSharedLoanVal? ℓ = some w)
    (heval : EvalValData Ω ρ w (some hv)) :
    ShrCtxLocalEvalAgree qTargets Ω ρ (S.put ℓ (some (u_pl, hv))) := by
  intro ℓ' u' hv' hq hS
  by_cases he : ℓ' = ℓ
  · subst he
    rw [ShrCtx.put_self] at hS
    injection hS with hp
    have heq_hv : hv = hv' := (Prod.mk.inj hp).2
    subst heq_hv
    exact ⟨w, hfind, heval⟩
  · rw [ShrCtx.put_ne _ _ he] at hS
    exact hagree ℓ' u' hv' hq hS

private theorem State.abs_map_id_projs_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map (fun A => (A.absId, A.projs)) = Ω.abs.map (fun A => (A.absId, A.projs)) := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map]
    exact List.map_congr_left fun B _ => by dsimp only [Function.comp]; split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem ExtSymCtxPin.of_expandSymRefMut {S_sym_ext S_sym : SymCtx}
    {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar}
    {τ₀ : Ty} {R_reg : List RegionVar} {A_owner : RegionAbs} {pre suf : List AbsProj}
    (hExt : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hfresh₀ : Ω.FreshSym σ₀) (hupd : Ω.update h (.borrowMut ℓ (.sym σ₀ τ₀)) = some Ω₁)
    (habs_nodup : (Ω.abs.map RegionAbs.absId).Nodup)
    (hA_mem : A_owner ∈ Ω.abs) (hAid : A_owner.absId = ownerId)
    (hprojs : A_owner.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf) :
    ExtSymCtxPin S_sym_ext S_sym (Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)) := by
  intro σ_e sr hs
  obtain ⟨⟨B, hB, τ_b, R_b, hpB⟩, hnl, hnv, hss⟩ := hExt σ_e sr hs
  have hcs := State.containsSym_of_projBorrows hB hpB
  have hne₀ : σ₀ ≠ σ_e := fun he => hfresh₀ (he ▸ hcs)
  have hidp := State.abs_map_id_projs_update hupd
  have hpair_mem : (B.absId, B.projs) ∈ Ω₁.abs.map (fun A => (A.absId, A.projs)) := by
    rw [hidp]; exact List.mem_map_of_mem hB
  obtain ⟨B₁, hB₁, hB₁_eq⟩ := List.mem_map.mp hpair_mem
  obtain ⟨hB₁_id, hB₁_projs⟩ := Prod.mk.inj hB₁_eq
  refine ⟨?_, ?_, ?_, hss⟩
  · refine ⟨_, List.mem_map_of_mem hB₁, τ_b, R_b, ?_⟩
    by_cases hoid : (B₁.absId == ownerId) = Bool.true
    · simp only [hoid, ↓reduceIte]
      have hB_eq : B = A_owner :=
        abs_eq_of_nodup_absId habs_nodup hB hA_mem (hB₁_id.symm.trans ((beq_iff_eq.mp hoid).trans hAid.symm))
      have hpA : AbsProj.projBorrows σ_e τ_b R_b ∈ pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf := by
        rw [← hprojs, ← hB_eq]; exact hpB
      rcases List.mem_append.mp hpA with hl | hsuf
      · rcases List.mem_append.mp hl with hpre | hmid
        · exact List.mem_append_left _ hpre
        · simp at hmid
      · exact List.mem_append_right _ hsuf
    · simp only [hoid, Bool.false_eq_true, ↓reduceIte]; exact hB₁_projs.symm ▸ hpB
  · intro B' hB' p hp hpl hpid
    dsimp only [State.updateAbs] at hB'
    obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB'
    obtain ⟨C₀, hC₀, hC_eq⟩ :=
      List.mem_map.mp (hidp.symm ▸ List.mem_map_of_mem (f := fun (A : RegionAbs) => (A.absId, A.projs)) hC₁)
    obtain ⟨hC_id, hC_projs⟩ := Prod.mk.inj hC_eq
    by_cases hoid : (C₁.absId == ownerId) = Bool.true
    · simp only [hoid, ↓reduceIte] at hp
      have hpA : p ∈ A_owner.projs := by
        rw [hprojs]; rcases List.mem_append.mp hp with h1 | h1 <;> simp [h1]
      exact hnl A_owner hA_mem p hpA hpl hpid
    · simp only [hoid, Bool.false_eq_true, ↓reduceIte] at hp
      exact hnl C₀ hC₀ p (hC_projs.symm ▸ hp) hpl hpid
  · intro hc
    have hc₁ : Ω₁.containsValsSym σ_e := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', hv⟩
      · exact .inl ⟨id, v, hg, hv⟩
      · dsimp only [State.updateAbs] at hB'
        obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB'
        by_cases hoid : (C₁.absId == ownerId) = Bool.true
        · simp only [hoid, ↓reduceIte, RegionAbs.containsValsSym, List.any_append, List.any_cons,
            List.any_nil, Bool.or_false, Bool.or_eq_true] at hv
          rcases hv with hA_v | hloan_v
          · exfalso; apply hnv; refine .inr ⟨A_owner, hA_mem, ?_⟩
            simp only [RegionAbs.containsValsSym, List.any_eq_true]
            exact List.any_eq_true.mp hA_v
          · simp [Val.containsSym] at hloan_v
        · simp only [hoid, Bool.false_eq_true, ↓reduceIte] at hv
          exact .inr ⟨C₁, hC₁, hv⟩
    rcases EnvStateITree.containsValsSym_of_update hupd hc₁ with hwc | hΩc
    · simp only [Val.containsSym, beq_iff_eq] at hwc; exact hne₀ hwc.symm
    · exact hnv hΩc

/-- Soundness of `Reorg-Expand-SymRefMut` on `OwnStateFrameAt` and `applyReorgExpandSymRefMutITree`. -/
theorem reorg_expandSymRefMut_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {m : SymMode} {Ω Ω₁ : State} {ρ : SemEnv Eff}
    {h : Hole} {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    {R_reg : List RegionVar} {A_owner : RegionAbs} {pre suf : List AbsProj}
    {R : Type} {Φ_panic : IProp GF} {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
    (hnoBor : τ₀.hasBorrows = Bool.false)
    (hfreshLoan : Ω.FreshLoan ℓ) (hfresh₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowMut ℓ (.sym σ₀ τ₀)) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (howner : Ω₁.findAbs? ownerId = some A_owner)
    (huniqOwner : Ω₁.UniqueAbsAt ownerId)
    (hprojs : A_owner.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf)
    (hmemReg : r ∈ R_reg)
    (hnoOther : ∀ B ∈ Ω₁.abs, ∀ p ∈ (if B.absId == ownerId then pre ++ suf else B.projs),
      ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ))
    (hnotAbs : h.insideAbs = Bool.false) :
    ⊢ OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic
        (applyReorgExpandSymRefMutITree Ω h ownerId ℓ σ σ₀ R_reg τ₀ k ρ) Φ ={M}=∗
      ∃ ρ', ⌜ReorgWF (Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)) ρ'⌝ ∗
        OwnStateFrameAt γt M bMap qTargets L_ext S_ext
          (Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ := by
  let w_new := Val.borrowMut ℓ (.sym σ₀ τ₀)
  let Ω' := Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)
  obtain ⟨id₀, v_r, v_r', hr, hget, hvl, hvu, hΩ₁⟩ :=
    id_lookup_update_of_insideAbs_false hnotAbs hlook hupd
  have hget_m : Iris.Std.get? Ω.env id₀ = some v_r := hget
  have hσ_mem : σ ∈ stateValSymBs Ω :=
    mem_stateValSymBs_of_lookup hlook (by simp [valContainsSymB])
  have hne₀_σ : σ₀ ≠ σ := fun he =>
    hfresh₀ (he ▸ stateContainsSym_of_mem_stateValSymBs hσ_mem)
  have howner_orig : Ω.findAbs? ownerId = some A_owner := by
    simpa [State.findAbs?, hΩ₁, State.set] using howner
  have hA_mem : A_owner ∈ Ω.abs := List.mem_of_find?_eq_some howner_orig
  have hAid : A_owner.absId = ownerId := by
    simpa [State.findAbs?] using List.find?_some howner_orig
  have hw_nls : ∀ ℓ', w_new.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
    simp [w_new, Val.containsLoanShr]
  have hw_nbr : ∀ ℓ', w_new.containsBorrowShrRes ℓ' = Bool.false := fun ℓ' => by
    simp [w_new, Val.containsBorrowShrRes]
  have hw_nls_cnt : ∀ ℓ', w_new.countLoanShr ℓ' = 0 := fun ℓ' =>
    Val.countLoanShr_eq_zero_of_containsLoanShr_false (hw_nls ℓ')
  have hv_r'_eqs :
      (∀ ℓ', v_r'.containsBorrowShrRes ℓ' = v_r.containsBorrowShrRes ℓ') ∧
      (∀ ℓ', v_r'.containsLoanShr ℓ' = v_r.containsLoanShr ℓ') ∧
      (∀ ℓ', v_r'.containsLoanMut ℓ' = v_r.containsLoanMut ℓ') ∧
      (∀ ℓ', ℓ' ≠ ℓ → v_r'.containsLoan ℓ' = v_r.containsLoan ℓ') := by
    obtain ⟨h1, h2, h3, h4⟩ := val_contains_or_of_lookup_update hvl hvu
    refine ⟨fun ℓ' => ?_, fun ℓ' => ?_, fun ℓ' => ?_, fun ℓ' hne => ?_⟩
    · simpa [Val.containsBorrowShrRes, hw_nbr ℓ'] using h1 ℓ' rfl
    · simpa [Val.containsLoanShr, hw_nls ℓ'] using h2 ℓ' rfl
    · simpa [w_new, Val.containsLoanMut] using h3 ℓ' rfl
    · have hwl : w_new.containsLoan ℓ' = Bool.false := by
        simp [w_new, Val.containsLoan, hne]
      rw [h4 ℓ' rfl, hwl, Bool.or_false]
  have hno_ℓ_env : ∀ id' u', Ω.get? id' = some u' → u'.containsLoan ℓ = Bool.false := fun id' u' hg =>
    Bool.eq_false_iff.mpr fun hc => hfreshLoan (.inl ⟨id', u', hg, hc⟩)
  have hno_ℓ_abs : ∀ B ∈ Ω.abs, B.containsLoan ℓ = Bool.false := fun B hB =>
    Bool.eq_false_iff.mpr fun hc => hfreshLoan (.inr ⟨B, hB, hc⟩)
  iintro Hframe Hwp
  icases OwnStateFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt,
      ⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
       %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      Henv, Habs, Hpool, Hsb⟩
  icases OwnAbsList.extract_hasBack $$ Habs with ⟨%hbacks, Habs⟩
  ihave Hprep : iprop(∃ (ℓ_pl : LLBC.Loan) (v_in : LLBC.Val) (hv : DataVal) (r_sym : SymReal),
      ⌜DataValHasTy hv (eraseTyData τ₀) ∧
       ρ.vars.lookup? (.sym σ) = some hv ∧ S_sym σ = some r_sym ∧ r_sym.lv = .borrowMut ℓ_pl v_in⌝ ∗
      let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
      let ρ₁ := ρ.setVar (.sym σ₀) hv
      iprop(∀ (ρ₂ : SemEnv Eff), ⌜ρ₂.vars = ρ₁.vars⌝ -∗
        ([∗map] id' ↦ w' ∈ Ω₁.env, OwnIdEntry γt L' S S_sym ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') ∗
        symRawShrBagOf γt S_sym (stateValSymBs Ω'))) $$ [Henv Hsb]
  · have hsb_erase : (stateValSymBs Ω).Perm (σ :: (stateValSymBs Ω).erase σ) :=
      List.perm_cons_erase hσ_mem
    have hsb_split_ent : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs Ω) ⊢
        (match S_sym σ with | some r => symRawShrTokBag γt r.shrOrig | none => iprop(False)) ∗
        symRawShrBagOf γt S_sym ((stateValSymBs Ω).erase σ) :=
      (symRawShrBagOf_perm hsb_erase).mp
    icases hsb_split_ent $$ Hsb with ⟨_, Hsb_rem⟩
    have hsb_perm' : (stateValSymBs Ω').Perm ((stateValSymBs Ω).erase σ) := by
      have h_u := stateValSymBs_updateAbs_loanMut (ownerId := ownerId) (A_owner := A_owner)
        (ℓ := ℓ) (τ₀ := τ₀) (projs' := pre ++ suf)
        (by simpa [hΩ₁, State.AllUniqueAbs] using hwf.wf.allUniqueAbs) howner
      have h_s := stateValSymBs_set_perm_diff hget hvl hvu
      have h_w : valAllSymBs w_new = [] := by simp [w_new, valAllSymBs]
      have h_o : valAllSymBs (.symB σ (.refMut r τ₀)) = [σ] := rfl
      rw [h_w, h_o, List.append_nil] at h_s
      have h_perm_er : (stateValSymBs (Ω.set id₀ v_r')).Perm ((stateValSymBs Ω).erase σ) := by
        rw [List.perm_iff_count] at h_s hsb_erase ⊢
        intro s; have hc1 := h_s s; have hc3 := hsb_erase s
        simp only [List.count_append, List.count_cons, List.count_nil] at hc1 hc3
        omega
      rw [← hΩ₁] at h_perm_er
      exact h_u.trans h_perm_er
    cases h_inShr : h.insideSharedValue with
    | false =>
      have hvh_ns : (holeToValHole h).insideSharedValue = Bool.false := by
        rw [holeToValHole_insideSharedValue]; exact h_inShr
      icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with
        ⟨Hid, Hrest⟩
      icases OwnIdEntry.open_raw $$ Hid with ⟨%v_llbc, %hv_r, %loc?, ⟨%hloc, %hvar, %hρ_r, %hno_r⟩, Hpt, Hvf, Hclose_id⟩
      icases (OwnValLoanFrac.lookup_update_acc_sym hvl hvh_ns) $$ Hvf with
        ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_l, %hhl_l, %hfb_e, %hfl_e, _⟩, Hsub, Hclose_vf⟩
      icases OwnValLoanFrac.symB_lookup? $$ Hsub with ⟨%hρ_σ, Hsub⟩
      icases (OwnValLoanFrac.expandSymRefMut hnoBor) $$ Hsub with
        ⟨%ℓ_pl, %v_in, %shrOrig, ⟨%hu_eq, %hS_σ, %hplain, %hfb_u, %hfl_u⟩, Hmut_vf⟩
      subst hu_eq
      have hwt_hv : DataValHasTy hu (eraseTyData τ₀) := by
        obtain ⟨hv_wt, hget_wt, hty_wt⟩ := hwf.symWT σ (.refMut r τ₀)
          (stateContainsSymWithTy_of_lookup hlook (by simp [valContainsSymWithTy]))
        have heq_hv : hv_wt = hu := by
          have : ρ.vars.lookup? (.sym σ) = some hv_wt := hget_wt
          rw [hρ_σ] at this; cases this; rfl
        subst heq_hv; simpa [eraseTyData] using hty_wt
      iexists ℓ_pl, v_in, hu, (.owned (.borrowMut ℓ_pl v_in) shrOrig)
      isplitl []; · ipureintro; exact ⟨hwt_hv, hρ_σ, hS_σ, rfl⟩
      iintro %ρ₂ %hρ₂_vars
      let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
      have hL'_old_id : ∀ ℓ', v_r.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun ℓ' hc => by
        have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id₀ v_r hget] at hc; cases hc
        dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
      have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
          ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
        have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀]
      have hρ_mut_vars : ρ₂.vars = ρ.vars.set (.sym σ₀) hu := by rw [hρ₂_vars]; rfl
      irevert Hmut_vf; rw [← hρ_mut_vars]; iintro Hmut_vf
      icases Hclose_vf $$ %L' %S %ρ₂.vars %S_sym %w_new %(.borrowMut ℓ_pl v_in) %hu %FracMap.empty %FracMap.empty %v_r'
          %⟨hvu, hL'_old_id, (fun _ _ => rfl), hρ_id_vars, (fun _ _ => rfl)⟩ Hmut_vf with
        ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hvf'⟩
      have hv'_eq : hv' = hv_r := (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h) hhl_l).symm.trans hh_upd')).symm
      subst hv'
      rw [LLBC.Val.update_self_of_lookup hvl_l] at hv_upd'; injection hv_upd' with hveq; subst hveq
      have hfb_id : FracMap.add FracMap.empty fb_ctx = fracsEnv id₀ := by rw [hfb_e, hfb_u, FracMap.empty_add]
      have hfl_id : FracMap.add FracMap.empty fl_ctx = loanFracsEnv id₀ := by rw [hfl_e, hfl_u, FracMap.empty_add]
      ihave Hvf'' : OwnValLoanFrac γt L' S ρ₂.vars (fracsEnv id₀) (loanFracsEnv id₀) v_r' v_llbc hv_r S_sym $$ [Hvf']
      · rw [← hfb_id, ← hfl_id]; iexact Hvf'
      ihave Hid' : OwnIdEntry (GF := GF) γt L' S S_sym ρ₂.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hpt Hvf'']
      · iapply (OwnIdEntry_equiv id₀ v_r').mpr
        iexists v_llbc, hv_r
        isplitl []
        · ipureintro
          refine ⟨hloc ▸ hvar, fun hn => False.elim (by
            have hnv := valHasNoBorrowMutAndLoans_of_lookup (hno_r (hloc ▸ hn)) hvl
            simp [valHasNoBorrowMutAndLoans] at hnv), fun _ => ?_⟩
          rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hρ_r (Val.isBot_false_of_lookup_ne_bot hvl rfl)]
        · isplitl [Hpt]
          · rw [hloc]; iexact Hpt
          · iexact Hvf''
      ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
          OwnIdEntry (GF := GF) γt L' S S_sym ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') $$ [Hrest]
      · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
          by_cases hne_id : id' = id₀
          · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
          · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
            have hg' : Ω id' = some w' := by
              show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
            refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
              (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
              (fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀])).trans ?_
            exact OwnIdEntry.congr_loanMap fun ℓ' hc => by
              have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id' w' hg'] at hc; cases hc
              dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl) $$ Hrest
      isplitl [Hid' Hrest']
      · rw [hΩ₁]; dsimp only [State.set]
        iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2
        isplitl [Hid']; · iexact Hid'
        · iexact Hrest'
      · iapply (symRawShrBagOf_perm hsb_perm'.symm) $$ Hsb_rem
    | true =>
      obtain ⟨ℓ_shr, w₀, vh_w, hfind_w, hlk_w⟩ :=
        State.exists_findSharedLoanVal?_of_lookup hwf.wf.allUniqueAbs hwf.uniqueLoanShr hlook h_inShr
      obtain ⟨u_pl, hv_s, hSℓ, hnls_w, hvm⟩ := hval ℓ_shr w₀ hfind_w
      obtain ⟨u_llbc, hu, hvm_u⟩ := valMatchesLLBCShr_lookup hlk_w hvm
      dsimp only [ValMatchesLLBCShr] at hvm_u
      rcases hvm_u with ⟨shrOrig, hρ_σ, hS_σ, hm_u, _, _⟩
      cases hm_u with | @refMut _ _ ℓ_pl v_in _ _ _ _ _ fplain =>
      have hwt_hv : DataValHasTy hu (eraseTyData τ₀) := by
        obtain ⟨hv_wt, hget_wt, hty_wt⟩ := hwf.symWT σ (.refMut r τ₀)
          (stateContainsSymWithTy_of_lookup hlook (by simp [valContainsSymWithTy]))
        have heq_hv : hv_wt = hu := by
          have : ρ.vars.lookup? (.sym σ) = some hv_wt := hget_wt
          rw [hρ_σ] at this; cases this; rfl
        subst heq_hv; simpa [eraseTyData] using hty_wt
      iexists ℓ_pl, v_in, hu, (.shared (.borrowMut ℓ_pl v_in) shrOrig)
      isplitl []; · ipureintro; exact ⟨hwt_hv, hρ_σ, hS_σ, rfl⟩
      iintro %ρ₂ %hρ₂_vars
      let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
      have hvh_s : (holeToValHole h).insideSharedValue = Bool.true := by
        rw [holeToValHole_insideSharedValue]; exact h_inShr
      have hL'_old_id : ∀ ℓ', v_r.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun ℓ' hc => by
        have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id₀ v_r hget] at hc; cases hc
        dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
      have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
          ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
        have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀]
      have hρ_top : v_r.isBot = Bool.false → ρ₂.vars.lookup? (identKey id₀) = ρ.vars.lookup? (identKey id₀) := fun _ => by
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set]
      have hρ₀ : ρ₂.vars.lookup? (.sym σ₀) = some hu := by
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set]
      have hid_eq : fracsEnv id₀ = (if id₀ == id₀ then FracMap.add FracMap.empty (fracsEnv id₀) else fracsEnv id₀) := by
        simp [FracMap.empty_add]
      icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with
        ⟨Hid, Hrest⟩
      ihave Hid' : OwnIdEntry (GF := GF) γt L' S S_sym ρ₂.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hid]
      · iapply (OwnIdEntry.congr_frac
          (fracs := fun id' => if id' == id₀ then FracMap.add FracMap.empty (fracsEnv id₀) else fracsEnv id')
          hid_eq rfl)
        iapply (OwnIdEntry.update_at_shared_hole (P_tok := (emp : IProp GF)) (f_w := FracMap.empty)
          (huw := fun {q_amb a f_b f_l u_llbc hu_p} => by
            iintro ⟨Hsh, _⟩
            have Hsh_rho : OwnShrPayload (GF := GF) γt L S ρ.vars q_amb a f_b f_l (.symB σ (.refMut r τ₀)) u_llbc hu_p S_sym ⊢
                ⌜hu_p = hu⌝ ∗ OwnShrPayload γt L S ρ.vars q_amb a f_b f_l (.symB σ (.refMut r τ₀)) u_llbc hu S_sym := by
              dsimp only [OwnShrPayload]
              iintro ⟨%shr', ⟨%hρ_p, %hp2⟩, Hcells⟩
              have heq_p : hu_p = hu := by rw [hρ_σ] at hρ_p; cases hρ_p; rfl
              subst heq_p
              isplitl []; · ipureintro; rfl
              · iexists shr'; isplitl []; · ipureintro; exact ⟨hρ_p, hp2⟩
                · iexact Hcells
            icases Hsh_rho $$ Hsh with ⟨%heq_p, Hsh⟩
            subst heq_p
            iapply (OwnShrPayload.expandSymRefMut (L' := L') (S_sym' := S_sym) (ρ' := ρ₂.vars)
              hnoBor hS_σ (by simp [L']) hρ₀)
            iexact Hsh)
          hvl hvu hvh_s ((val_isBot_false_of_update_ne_bot hvu rfl).trans (Val.isBot_false_of_lookup_ne_bot hvl rfl).symm)
          (fun hn => False.elim (by
            have hnv := valHasNoBorrowMutAndLoans_of_lookup hn hvl
            simp [valHasNoBorrowMutAndLoans] at hnv))
          hρ_top hL'_old_id (fun _ _ => rfl) hρ_id_vars (fun _ _ => rfl))
        · isplitl [Hid]; · iexact Hid
          · ipureintro; trivial
      ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
          OwnIdEntry (GF := GF) γt L' S S_sym ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') $$ [Hrest]
      · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
          by_cases hne_id : id' = id₀
          · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
          · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
            have hg' : Ω id' = some w' := by
              show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
            refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
              (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
              (fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀])).trans ?_
            exact OwnIdEntry.congr_loanMap fun ℓ' hc => by
              have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id' w' hg'] at hc; cases hc
              dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl) $$ Hrest
      isplitl [Hid' Hrest']
      · rw [hΩ₁]; dsimp only [State.set]
        iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2
        isplitl [Hid']; · iexact Hid'
        · iexact Hrest'
      · iapply (symRawShrBagOf_perm hsb_perm'.symm) $$ Hsb_rem
  icases Hprep with ⟨%ℓ_pl, %v_in, %hv, %r_sym,
      ⟨%hwt_hv, %hρ_σ, %hS_σ, %hlv_eq⟩, Hcont⟩
  have hrd : readHoleStateData? Ω ρ.vars h = some hv := by
    have hmap : (Ω.lookup h).map Val.stripLoans = some (.symB σ (.refMut r τ₀)) := by
      simp [hlook, Val.stripLoans]
    simpa [readHoleStateData?, hmap] using hρ_σ
  obtain ⟨f_h, hf_h⟩ := holeToITreeState_isSome_of_readHoleStateData (E := Eff) hrd
  have hfρ := holeToITreeState_eq_ret hf_h hrd
  obtain ⟨backA, hbackA⟩ := Option.isSome_iff_exists.mp (hbacks A_owner hA_mem)
  let A_owner_itree : RegionAbs :=
    { A_owner with
      vals := A_owner.vals ++ [.loanMut ℓ τ₀]
      projs := A_owner.projs.filter fun p => !(p.isProjLoans && (p.symId == σ)) }
  have hprojs_filter : (A_owner.projs.filter fun p => !(p.isProjLoans && (p.symId == σ))) = pre ++ suf := by
    have hno_own : ∀ p ∈ pre ++ suf, !(p.isProjLoans && (p.symId == σ)) = Bool.true := fun p hp => by
      have h1 := hnoOther A_owner (by rw [hΩ₁]; exact hA_mem) p (by simp [hAid, hp])
      by_cases hp1 : p.isProjLoans = Bool.true <;> by_cases hp2 : p.symId = σ <;>
        simp [hp1, hp2] at h1 ⊢
    have hflt : ∀ xs : List AbsProj, (∀ p ∈ xs, !(p.isProjLoans && (p.symId == σ)) = Bool.true) →
        xs.filter (fun p => !(p.isProjLoans && (p.symId == σ))) = xs := fun xs h =>
      List.filter_eq_self.mpr h
    rw [hprojs, List.filter_append, List.filter_append,
      hflt pre (fun p hp => hno_own p (List.mem_append_left _ hp)),
      hflt suf (fun p hp => hno_own p (List.mem_append_right _ hp))]
    simp [AbsProj.isProjLoans, AbsProj.symId]
  have hA_owner_eq : A_owner_itree = { A_owner with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf } := by
    dsimp only [A_owner_itree]; rw [hprojs_filter]
  obtain ⟨ρ₂, hρ₂_def⟩ : ∃ ρ₂ : SemEnv Eff, ρ₂ =
      (ρ.setVar (.sym σ₀) hv).setBack ownerId
        (wrapBackExpandRefMut σ R_reg ℓ τ₀ A_owner A_owner_itree backA) := ⟨_, rfl⟩
  have hρ₂_vars : ρ₂.vars = (ρ.setVar (.sym σ₀) hv).vars := by rw [hρ₂_def]; rfl
  have hρ₂_back_self : ρ₂.getBack ownerId = some (wrapBackExpandRefMut σ R_reg ℓ τ₀ A_owner
      { A_owner with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf } backA) := by
    rw [hρ₂_def, SemEnv.getBack_setBack]; simp [hA_owner_eq]
  have hρ₂_back_ne : ∀ bId : AbsId, bId ≠ ownerId → ρ₂.getBack bId = ρ.getBack bId := fun bId hne => by
    rw [hρ₂_def, SemEnv.getBack_setBack]; simp [hne]
  have hρ_old_sym : ∀ σ', ¬ Ω.FreshSym σ' → ρ₂.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hnf => by
    have hne₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
    change ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ')
    rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀]
  have hρ_old_cs : ∀ σ', Ω.containsSym σ' → ρ₂.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hc =>
    hρ_old_sym σ' (fun hfr => hfr hc)
  have hρ₀_get : ρ₂.getVar (.sym σ₀) = some hv := by
    change ρ₂.vars.lookup? (.sym σ₀) = some hv
    rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set]
  have hwf' := hwf.preserves_expandSymRefMut hm hlook hnoBor hfreshLoan hfresh₀ hupd huniq howner
    huniqOwner hprojs hmemReg hnoOther hnotAbs hρ_old_cs ⟨hv, hρ₀_get, hwt_hv⟩
  irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWith]
  rw [wpWith_applyReorgExpandSymRefMutITree _ M Φ_panic Ω h ownerId ℓ σ σ₀ R_reg τ₀ k ρ
    hf_h hfρ howner_orig (hAid ▸ hbackA)]
  rw [← hρ₂_def]
  iintro Hwp
  icases Hcont $$ %ρ₂ %hρ₂_vars with ⟨Henv', Hsb'⟩
  let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
  have hL_old_abs : ∀ B ∈ Ω.abs, ∀ ℓ', B.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun B hB ℓ' hc => by
    have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_abs B hB] at hc; cases hc
    dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
  have huniqSlot : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ ∧ p.regions = R_reg) :=
    fun p hp hcon => hnoOther A_owner (by rw [hΩ₁]; exact hA_mem) p (by simp [hAid, hp]) ⟨hcon.1, hcon.2.1⟩
  have hnd_in' : ({ A_owner with vals := A_owner.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf }).inSlotData.Nodup :=
    hwf'.projWF.inSlotNodup _ (by
      dsimp only [Ω', State.updateAbs]
      exact List.mem_map.mpr ⟨A_owner, by rw [hΩ₁]; exact hA_mem, by simp [hAid]⟩)
  let f_abs : RegionAbs → RegionAbs := fun B =>
    if B.absId == ownerId then { B with vals := A_owner.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf } else B
  have hf_abs_id : ∀ B : RegionAbs, (f_abs B).absId = B.absId := fun B => by
    dsimp only [f_abs]; split <;> rfl
  have h_abs_mono : ∀ {idx : Nat} {B : RegionAbs}, Ω.abs[idx]? = some B →
      OwnAbsEntry (GF := GF) γt M L S S_sym ρ (fracsReq B.absId) (fracsOut B.absId) B ⊢
        OwnAbsEntry γt M L' S S_sym ρ₂ (fracsReq (f_abs B).absId) (fracsOut (f_abs B).absId) (f_abs B) := by
    intro idx B hgetB
    have hB := List.mem_of_getElem? hgetB
    rw [hf_abs_id B]
    by_cases hoid : B.absId = ownerId
    · have hBA : B = A_owner := abs_eq_of_nodup_absId habs_nodup hB hA_mem (hoid.trans hAid.symm)
      subst B
      have hfeq : f_abs A_owner = { A_owner with vals := A_owner.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf } := by
        dsimp only [f_abs]; simp [hAid]
      rw [hfeq]
      exact OwnAbsEntry.expandSymRefMut hprojs hmemReg hnoBor hS_σ hlv_eq (by simp [L'])
        (hL_old_abs A_owner hA_mem) huniqSlot hnd_in' hbackA (hAid ▸ hρ₂_back_self)
    · have hfeq : f_abs B = B := by dsimp only [f_abs]; simp [beq_false_of_ne hoid]
      rw [hfeq]
      exact (OwnAbsEntry.congr_env (hρ₂_back_ne B.absId hoid)).trans
        (OwnAbsEntry.congr_loanMap (hL_old_abs B hB))
  ihave Habs' : OwnAbsList (GF := GF) γt M L' S S_sym ρ₂ fracsReq fracsOut Ω'.abs $$ [Habs]
  · dsimp only [Ω', State.updateAbs]; rw [hΩ₁]; dsimp only [State.set]
    dsimp only [OwnAbsList]
    have h_map_eq : (Ω.abs.map fun A => if A.absId == ownerId then
        { A with vals := A_owner.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf } else A) =
        Ω.abs.map f_abs := rfl
    rw [h_map_eq, BI.BigSepL.bigSepL_map]
    iapply (BI.BigSepL.bigSepL_mono fun {idx B} hgetB => h_abs_mono hgetB) $$ Habs
  have hls_eq_states :
      (∀ ℓ', Ω'.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ') ∧
      (∀ ℓ', Ω'.containsBorrowShrRes ℓ' ↔ Ω.containsBorrowShrRes ℓ') ∧
      (∀ ℓ', Ω'.containsLoanMut ℓ' ↔ ℓ' = ℓ ∨ Ω.containsLoanMut ℓ') ∧
      (∀ ℓ', Ω'.containsLoan ℓ' ↔ ℓ' = ℓ ∨ Ω.containsLoan ℓ') ∧
      (∀ ℓ', (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) ↔
        (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true)) ∧
      (∀ ℓ', (∃ B' ∈ Ω'.abs, B'.containsLoanShr ℓ' = Bool.true) ↔
        (∃ B ∈ Ω.abs, B.containsLoanShr ℓ' = Bool.true)) := by
    have henv_eq : ∀ id', Ω'.get? id' = (Ω.set id₀ v_r').get? id' := fun id' => by
      dsimp only [Ω', State.updateAbs, State.get?]; rw [hΩ₁]
    have habs_eq : Ω'.abs = Ω.abs.map fun B =>
        if B.absId == ownerId then { B with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf } else B := by
      dsimp only [Ω', State.updateAbs]; rw [hΩ₁]; rfl
    have h_env_pred (p_v : Val → Bool) (hp_eq : ∀ ℓ' : Unit, p_v v_r' = p_v v_r) :
        (∃ id' u', Ω'.get? id' = some u' ∧ p_v u' = Bool.true) ↔
        (∃ id' u', Ω.get? id' = some u' ∧ p_v u' = Bool.true) := by
      constructor
      · rintro ⟨id', u', hg', hc'⟩; rw [henv_eq] at hg'
        by_cases he : id' = id₀
        · subst he; rw [State.set_self] at hg'; cases hg'; exact ⟨id', v_r, hget, by rwa [← hp_eq ()]⟩
        · rw [State.set_ne _ _ he] at hg'; exact ⟨id', u', hg', hc'⟩
      · rintro ⟨id', u', hg, hc⟩
        by_cases he : id' = id₀
        · subst he; rw [hget] at hg; cases hg
          exact ⟨id', v_r', by rw [henv_eq, State.set_self], by rwa [hp_eq ()]⟩
        · exact ⟨id', u', by rw [henv_eq, State.set_ne _ _ he]; exact hg, hc⟩
    have h_abs_same (p_a : RegionAbs → Bool)
        (hp_owner : p_a { A_owner with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf } = p_a A_owner) :
        (∃ B' ∈ Ω'.abs, p_a B' = Bool.true) ↔ (∃ B ∈ Ω.abs, p_a B = Bool.true) := by
      rw [habs_eq]; simp only [List.mem_map]; constructor
      · rintro ⟨B', ⟨B, hB, rfl⟩, hc'⟩
        by_cases hoid : B.absId = ownerId
        · have hBA : B = A_owner := abs_eq_of_nodup_absId habs_nodup hB hA_mem (hoid.trans hAid.symm)
          subst B
          have hbeq : (A_owner.absId == ownerId) = true := by simp [hAid]
          simp only [hbeq, ↓reduceIte] at hc'
          rw [hp_owner] at hc'
          exact ⟨A_owner, hA_mem, hc'⟩
        · simp only [beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte] at hc'
          exact ⟨B, hB, hc'⟩
      · rintro ⟨B, hB, hc⟩
        by_cases hoid : B.absId = ownerId
        · have hBA : B = A_owner := abs_eq_of_nodup_absId habs_nodup hB hA_mem (hoid.trans hAid.symm)
          subst B
          have hbeq : (A_owner.absId == ownerId) = true := by simp [hAid]
          refine ⟨{ A_owner with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf },
            ⟨A_owner, hA_mem, by simp only [hbeq, ↓reduceIte]⟩, ?_⟩
          rwa [hp_owner]
        · exact ⟨B, ⟨B, hB, by simp [beq_false_of_ne hoid]⟩, hc⟩
    have h_env_ls : ∀ ℓ', (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) ↔
        (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) := fun ℓ' =>
      h_env_pred (·.containsLoanShr ℓ') (fun _ => hv_r'_eqs.2.1 ℓ')
    have h_abs_ls : ∀ ℓ', (∃ B' ∈ Ω'.abs, B'.containsLoanShr ℓ' = Bool.true) ↔
        (∃ B ∈ Ω.abs, B.containsLoanShr ℓ' = Bool.true) := fun ℓ' =>
      h_abs_same (·.containsLoanShr ℓ') (by
        simp [RegionAbs.containsLoanShr, List.any_append, Val.containsLoanShr])
    have h_ls : ∀ ℓ', Ω'.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ' := fun ℓ' => by
      simp only [State.containsLoanShr, h_env_ls ℓ', h_abs_ls ℓ']
    have h_br : ∀ ℓ', Ω'.containsBorrowShrRes ℓ' ↔ Ω.containsBorrowShrRes ℓ' := fun ℓ' => by
      simp only [State.containsBorrowShrRes, h_env_pred (·.containsBorrowShrRes ℓ') (fun _ => hv_r'_eqs.1 ℓ'),
        h_abs_same (·.containsBorrowShrRes ℓ') (by
          simp [RegionAbs.containsBorrowShrRes, List.any_append, Val.containsBorrowShrRes])]
    have h_lm : ∀ ℓ', Ω'.containsLoanMut ℓ' ↔ ℓ' = ℓ ∨ Ω.containsLoanMut ℓ' := fun ℓ' => by
      by_cases he : ℓ' = ℓ
      · subst he
        simp only [_root_.true_or]
        refine iff_of_true (.inr ⟨{ A_owner with vals := A_owner.vals ++ [.loanMut ℓ' τ₀], projs := pre ++ suf }, ?_, ?_⟩) trivial
        · rw [habs_eq]; exact List.mem_map.mpr ⟨A_owner, hA_mem, by simp [hAid]⟩
        · simp [RegionAbs.containsLoanMut, List.any_append, Val.containsLoanMut]
      · rw [iff_false_intro he, _root_.false_or]
        have he_env : (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanMut ℓ' = Bool.true) ↔
            (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanMut ℓ' = Bool.true) :=
          h_env_pred (·.containsLoanMut ℓ') (fun _ => hv_r'_eqs.2.2.1 ℓ')
        have h_abs_lm : (∃ B' ∈ Ω'.abs, B'.containsLoanMut ℓ' = Bool.true) ↔
            (∃ B ∈ Ω.abs, B.containsLoanMut ℓ' = Bool.true) := by
          refine h_abs_same (·.containsLoanMut ℓ') ?_
          have h_lm_v : (Val.loanMut ℓ τ₀).containsLoanMut ℓ' = Bool.false := by
            simp [Val.containsLoanMut]; exact he
          simp [RegionAbs.containsLoanMut, List.any_append, h_lm_v]
        simp only [State.containsLoanMut, he_env, h_abs_lm]
    have h_ln : ∀ ℓ', Ω'.containsLoan ℓ' ↔ ℓ' = ℓ ∨ Ω.containsLoan ℓ' := fun ℓ' => by
      by_cases he : ℓ' = ℓ
      · subst he
        simp only [_root_.true_or]
        refine iff_of_true (.inr ⟨{ A_owner with vals := A_owner.vals ++ [.loanMut ℓ' τ₀], projs := pre ++ suf }, ?_, ?_⟩) trivial
        · rw [habs_eq]; exact List.mem_map.mpr ⟨A_owner, hA_mem, by simp [hAid]⟩
        · simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan, List.any_append, Val.containsLoan]
      · rw [iff_false_intro he, _root_.false_or]
        have he_env : (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoan ℓ' = Bool.true) ↔
            (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoan ℓ' = Bool.true) :=
          h_env_pred (·.containsLoan ℓ') (fun _ => hv_r'_eqs.2.2.2 ℓ' he)
        have h_abs_ln : (∃ B' ∈ Ω'.abs, B'.containsLoan ℓ' = Bool.true) ↔
            (∃ B ∈ Ω.abs, B.containsLoan ℓ' = Bool.true) := by
          refine h_abs_same (·.containsLoan ℓ') ?_
          have hp_pre : (pre ++ suf).any (·.containsLoan ℓ') = A_owner.projs.any (·.containsLoan ℓ') := by
            rw [hprojs, List.append_assoc, List.any_append, List.any_append, List.singleton_append, List.any_cons]
            simp [AbsProj.containsLoan]
          have h_ln_v : (Val.loanMut ℓ τ₀).containsLoan ℓ' = Bool.false := by
            simp [Val.containsLoan]; exact he
          simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan,
            List.any_append, h_ln_v, hp_pre]
        simp only [State.containsLoan, he_env, h_abs_ln]
    exact ⟨h_ls, h_br, h_lm, h_ln, h_env_ls, h_abs_ls⟩
  have huniq₁ : Ω₁.UniqueLoanShr := fun ℓ' => by
    have h := hwf'.uniqueLoanShr ℓ'
    have habs : absSumCnt (Val.countLoanShr ℓ') Ω'.abs = absSumCnt (Val.countLoanShr ℓ') Ω₁.abs := by
      dsimp only [Ω', State.updateAbs, absSumCnt]
      have hm_eq : (Ω₁.abs.map fun A =>
          listSumCnt (Val.countLoanShr ℓ')
            (if A.absId == ownerId then { A with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf } else A).vals) =
          Ω₁.abs.map fun A => listSumCnt (Val.countLoanShr ℓ') A.vals := by
        refine List.map_congr_left fun B hB => ?_
        by_cases hoid : B.absId = ownerId
        · have hB_orig : B ∈ Ω.abs := by rwa [hΩ₁] at hB
          have hBA : B = A_owner := abs_eq_of_nodup_absId habs_nodup hB_orig hA_mem (hoid.trans hAid.symm)
          subst B
          have hbeq : (A_owner.absId == ownerId) = true := by simp [hAid]
          simp only [hbeq, ↓reduceIte]
          simp only [listSumCnt_append]
          simp [listSumCnt, Val.countLoanShr]
        · simp [beq_false_of_ne hoid]
      simpa [List.map_map, Function.comp_def] using congrArg List.sum hm_eq
    rcases h with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, by rw [← habs]; exact h3, by rw [← habs]; exact h4⟩
  have hfind_rel : ∀ ℓ' w₀, Ω.findSharedLoanVal? ℓ' = some w₀ →
      ∃ w₁, Ω'.findSharedLoanVal? ℓ' = some w₁ ∧
        (w₁ = w₀ ∨ ∃ vh_w, w₀.lookup vh_w = some (.symB σ (.refMut r τ₀)) ∧ w₀.update vh_w w_new = some w₁) := by
    intro ℓ' w₀ hfw
    have hall₁ : Ω₁.AllUniqueAbs := by
      simpa [State.AllUniqueAbs, hΩ₁] using hwf.wf.allUniqueAbs
    dsimp only [Ω']
    rw [State.findSharedLoanVal?_updateAbs_loanMut hall₁ howner]
    exact State.findSharedLoanVal?_update_of_countZero
      hwf.wf.allUniqueAbs hwf.uniqueLoanShr huniq₁ hlook hupd (fun _ => rfl) hw_nls_cnt hfw
  have hval' : ∀ ℓ' v_shr, Ω'.findSharedLoanVal? ℓ' = some v_shr →
      ∃ u_pl hv_s, S ℓ' = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L' S ρ₂.vars v_shr u_pl hv_s S_sym := by
    intro ℓ' v_shr hf'
    have hall₁ : Ω₁.AllUniqueAbs := by
      simpa [State.AllUniqueAbs, hΩ₁] using hwf.wf.allUniqueAbs
    have hf₁ : Ω₁.findSharedLoanVal? ℓ' = some v_shr := by
      rwa [← State.findSharedLoanVal?_updateAbs_loanMut hall₁ howner ℓ']
    have hc_Ω : Ω.containsLoanShr ℓ' := (hls_eq_states.1 ℓ').mp
      (State.containsLoanShr_of_findSharedLoanVal?_self hwf'.uniqueLoanShr hf')
    obtain ⟨w, hfw⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hwf.uniqueLoanShr ℓ') hc_Ω
    obtain ⟨w', hfw', hrel⟩ := State.findSharedLoanVal?_update_of_countZero
      hwf.wf.allUniqueAbs hwf.uniqueLoanShr huniq₁ hlook hupd (fun _ => rfl) hw_nls_cnt hfw
    rw [hf₁] at hfw'; cases hfw'
    obtain ⟨u_pl, hv_s, hSℓ, hnls_w, hvm⟩ := hval ℓ' w hfw
    have hL'_w : ∀ ℓ'', w.containsLoan ℓ'' = Bool.true → L ℓ'' = L' ℓ'' := fun ℓ'' hc => by
      have hne_ℓ : ℓ'' ≠ ℓ := fun he => by
        subst he
        exact hfreshLoan (containsLoan_of_findSharedLoanVal? hfw (.inr hc))
      dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
    have hvm' : ValMatchesLLBCShr L' S ρ₂.vars w u_pl hv_s S_sym :=
      ValMatchesLLBCShr.congr_loanMap hL'_w
        (ValMatchesLLBCShr.congr_env
          (fun σ' hc => (hρ_old_sym σ' (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hfw σ' hc)).symm)
          hvm)
    rcases hrel with rfl | ⟨vh_w, hlk_w, hup_w⟩
    · exact ⟨u_pl, hv_s, hSℓ, hnls_w, hvm'⟩
    · refine ⟨u_pl, hv_s, hSℓ, hnls_w, ?_⟩
      have hρ_σ' : ρ₂.vars.lookup? (.sym σ) = some hv :=
        (hρ_old_sym σ (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs hσ_mem))).trans hρ_σ
      have hS_σ_sh : ∃ shrOrig', S_sym σ = some (.shared (.borrowMut ℓ_pl v_in) shrOrig') := by
        obtain ⟨u_llbc_w, hu_w, hvm_u⟩ := valMatchesLLBCShr_lookup hlk_w hvm
        dsimp only [ValMatchesLLBCShr] at hvm_u
        rcases hvm_u with ⟨shr', _, hS', _, _, _⟩
        rw [hS_σ] at hS'; cases hS'
        dsimp only [SymReal.lv] at hlv_eq; subst hlv_eq; exact ⟨shr', hS_σ⟩
      obtain ⟨shrOrig', hS_σ'⟩ := hS_σ_sh
      exact ValMatchesLLBCShr.update_at_hole (fun {u_llbc_u hu_u} hvm_u => by
        have h_hu : hu_u = hv := by
          obtain ⟨_, hρ_u, _, _, _, _⟩ := hvm_u
          rw [hρ_σ'] at hρ_u; cases hρ_u; rfl
        subst h_hu
        exact ValMatchesLLBCShr.expandSymRefMut hnoBor hS_σ' (by simp [L'])
          (by simpa [SemEnv.getVar] using hρ₀_get) hvm_u) hlk_w hup_w hvm'
  have hw_eval : EvalValData Ω' ρ₂.vars w_new (some hv) :=
    .borrowMut ℓ (by
      have hmk : EvalValData Ω' ρ₂.vars (.sym σ₀ τ₀) (some hv) := by
        have hlk : ρ₂.vars.lookup? (.sym σ₀) = some hv := by simpa [SemEnv.getVar] using hρ₀_get
        rw [← hlk]; exact .sym σ₀ τ₀
      exact hmk)
  have hagree' : ShrCtxLocalEvalAgree qTargets Ω' ρ₂.vars S :=
    ShrCtxLocalEvalAgree.update_sym_hole hwf.uniqueLoanShr hagree hρ_σ
      (fun σ' hnf => hρ_old_sym σ' hnf) hw_eval hfind_rel
  have hpool_eq : shrTokBag (GF := GF) γt L S f_pool ls_pool ⊢
      shrTokBag γt L' S f_pool ls_pool :=
    shrTokBag_congr_loanMap fun ℓ' _ hs => by
      have hne_ℓ : ℓ' ≠ ℓ := fun he => by
        subst he
        obtain ⟨q_p, hfp⟩ := Option.isSome_iff_exists.mp hs
        have hSℓ' := hS ℓ' (by
          cases hx : ((foldEnvFrac Ω.env fracsEnv).add (foldAbsFrac Ω.abs fracsOut) ℓ') with
          | none =>
            dsimp only [FracMap.add] at hx ⊢
            rw [hfp, hx]; rfl
          | some q_rest =>
            dsimp only [FracMap.add] at hx ⊢
            rw [hfp, hx]; rfl)
        obtain ⟨⟨u_pl, hv_s⟩, hS_eq⟩ := Option.isSome_iff_exists.mp hSℓ'
        by_cases hqt_ℓ : qTargets ℓ' = none
        · obtain ⟨w, hfw, _⟩ := hagree ℓ' u_pl hv_s hqt_ℓ hS_eq
          exact hfreshLoan (State.containsLoan_of_containsLoanShr (State.containsLoanShr_of_findSharedLoanVal?_self hwf.uniqueLoanShr hfw))
        · obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp (Option.ne_none_iff_isSome.mp hqt_ℓ)
          exact hfreshLoan ((State.containsLoan_iff_five Ω ℓ').mpr (.inr (.inl (hqt ℓ' q' hq').1)))
      dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
  ihave Hpool' : shrTokBag (GF := GF) γt L' S f_pool ls_pool $$ [Hpool]
  · iapply hpool_eq $$ Hpool
  imodintro
  iexists ρ₂
  isplitl []; · ipureintro; exact hwf'
  isplitl [Henv' Habs' Hpool' Hsb']
  · dsimp only [OwnStateFrameAt]
    iexists L', S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []
    · ipureintro
      exact ExtSymCtxPin.of_expandSymRefMut hExt hfresh₀ hupd habs_nodup hA_mem hAid hprojs
    unfold OwnStateWith
    isplitl []
    · ipureintro
      have hmap_ids : Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
        dsimp only [Ω', State.updateAbs]; rw [hΩ₁]; dsimp only [State.set]
        rw [List.map_map]
        exact List.map_congr_left fun B _ => by by_cases he : B.absId = ownerId <;> simp [he]
      have hfold_abs : foldAbsFrac Ω'.abs fracsOut = foldAbsFrac Ω.abs fracsOut :=
        foldAbsFrac_congr_absId hmap_ids fun _ _ => rfl
      have hfold_env : foldEnvFrac Ω'.env fracsEnv = foldEnvFrac Ω.env fracsEnv ∧
          foldEnvFrac Ω'.env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
        have henv_eq : Ω'.env = (Ω.set id₀ v_r').env := by dsimp only [Ω', State.updateAbs]; rw [hΩ₁]
        rw [henv_eq]
        have hfe : (fun id' => if id' == id₀ then fracsEnv id₀ else fracsEnv id') = fracsEnv :=
          funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
        have hfl : (fun id' => if id' == id₀ then loanFracsEnv id₀ else loanFracsEnv id') = loanFracsEnv :=
          funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
        constructor
        · dsimp only [State.set]
          have h1 := foldEnvFrac_set_of_some fracsEnv (fracsEnv id₀) hget (w := v_r')
          rw [hfe] at h1; exact h1.trans (foldEnvFrac_delete fracsEnv hget).symm
        · dsimp only [State.set]
          have h1 := foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id₀) hget (w := v_r')
          rw [hfl] at h1; exact h1.trans (foldEnvFrac_delete loanFracsEnv hget).symm
      have habs_nodup' : (Ω'.abs.map RegionAbs.absId).Nodup := by rw [hmap_ids]; exact habs_nodup
      have hsb_nd' : (stateValSymBs Ω').Nodup := by
        have hnd_er : ((stateValSymBs Ω).erase σ).Nodup := hsb_nd.erase σ
        have hperm_er : (stateValSymBs Ω').Perm ((stateValSymBs Ω).erase σ) := by
          have h_u := stateValSymBs_updateAbs_loanMut (ownerId := ownerId) (A_owner := A_owner)
            (ℓ := ℓ) (τ₀ := τ₀) (projs' := pre ++ suf)
            (by simpa [hΩ₁, State.AllUniqueAbs] using hwf.wf.allUniqueAbs) howner
          have h_s := stateValSymBs_set_perm_diff hget hvl hvu
          have h_w : valAllSymBs w_new = [] := by simp [w_new, valAllSymBs]
          have h_o : valAllSymBs (.symB σ (.refMut r τ₀)) = [σ] := rfl
          rw [h_w, h_o, List.append_nil] at h_s
          have h3 := List.perm_cons_erase hσ_mem
          have h_perm_er : (stateValSymBs (Ω.set id₀ v_r')).Perm ((stateValSymBs Ω).erase σ) := by
            rw [List.perm_iff_count] at h_s h3 ⊢
            intro s; have hc1 := h_s s; have hc3 := h3 s
            simp only [List.count_append, List.count_cons, List.count_nil] at hc1 hc3; omega
          rw [← hΩ₁] at h_perm_er
          exact h_u.trans h_perm_er
        exact hperm_er.nodup_iff.mpr hnd_er
      have hsb_dom' : ∀ σ' ∈ stateValSymBs Ω', (S_sym σ').isSome = Bool.true := fun σ' hm' => by
        have hm_Ω : σ' ∈ stateValSymBs Ω := by
          have h_u := stateValSymBs_updateAbs_loanMut (ownerId := ownerId) (A_owner := A_owner)
            (ℓ := ℓ) (τ₀ := τ₀) (projs' := pre ++ suf)
            (by simpa [hΩ₁, State.AllUniqueAbs] using hwf.wf.allUniqueAbs) howner
          have hm1 := h_u.mem_iff.mp hm'
          rw [hΩ₁] at hm1
          have h1 := (stateValSymBs_set_perm_diff hget hvl hvu).mem_iff.mp (List.mem_append.mpr (.inl hm1))
          rcases List.mem_append.mp h1 with hm_Ω | hm_w
          · exact hm_Ω
          · simp [valAllSymBs] at hm_w
        exact hsb_dom σ' hm_Ω
      have hproj_dom' : ∀ B' ∈ Ω'.abs, ∀ p ∈ B'.projs, (S_sym p.symId).isSome = Bool.true := by
        intro B' hB' p hp
        dsimp only [Ω', State.updateAbs] at hB'
        rw [hΩ₁, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hoid : B.absId = ownerId
        · have hBA : B = A_owner := abs_eq_of_nodup_absId habs_nodup hB hA_mem (hoid.trans hAid.symm)
          subst B
          simp only [hAid, beq_self_eq_true, ↓reduceIte] at hp
          exact hproj_dom A_owner hA_mem p (by rw [hprojs]; exact List.mem_append.mpr (by
            rcases List.mem_append.mp hp with hp_pre | hp_suf
            · exact .inl (List.mem_append_left _ hp_pre)
            · exact .inr hp_suf))
        · simp only [beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte] at hp
          exact hproj_dom B hB p hp
      refine ⟨habs_nodup', hsb_nd', hsb_dom', hproj_dom', hls_nodup, hpool_mem,
        fun ℓ' hc' => hpool_res ℓ' ((hls_eq_states.1 ℓ').mp hc'),
        fun ℓ' h_ex => by
          rw [hfold_env.1, hfold_env.2, hfold_abs]
          exact hshr_env ℓ' ((hls_eq_states.2.2.2.2.1 ℓ').mp h_ex),
        fun ℓ' B' hB' hcl' => by
          rw [hfold_env.1, hfold_abs]
          dsimp only [Ω', State.updateAbs] at hB'
          rw [hΩ₁, List.mem_map] at hB'
          obtain ⟨B, hB, rfl⟩ := hB'
          by_cases hoid : B.absId = ownerId
          · have hBA : B = A_owner := abs_eq_of_nodup_absId habs_nodup hB hA_mem (hoid.trans hAid.symm)
            subst B
            simp only [hAid, beq_self_eq_true, ↓reduceIte] at hcl' ⊢
            have hcl_A : A_owner.containsLoanShr ℓ' = Bool.true := by
              simpa [RegionAbs.containsLoanShr, List.any_append, Val.containsLoanShr] using hcl'
            rw [← hAid]
            exact hshr_abs ℓ' A_owner hA_mem hcl_A
          · simp only [beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte] at hcl' ⊢
            exact hshr_abs ℓ' B hB hcl',
        fun ℓ' q' hqf =>
          ⟨(hls_eq_states.2.1 ℓ').mpr (hqt ℓ' q' hqf).1,
           fun hc => (hqt ℓ' q' hqf).2.1 ((hls_eq_states.1 ℓ').mp hc),
           by rw [hfold_env.1, hfold_abs]; exact (hqt ℓ' q' hqf).2.2⟩,
        fun ℓ' hs => by rw [hfold_env.1, hfold_abs] at hs; exact hS ℓ' hs,
        hval', hagree',
        fun ℓ' ℓ_pl' hLe => by
          have hne_ℓ : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ (hL_ext ℓ' ℓ_pl' hLe).1)
          refine ⟨(hls_eq_states.2.2.2.1 ℓ').mpr (.inr (hL_ext ℓ' ℓ_pl' hLe).1),
            fun hc => (hL_ext ℓ' ℓ_pl' hLe).2.1 ((hls_eq_states.1 ℓ').mp hc),
            fun hc => (hls_eq_states.2.2.1 ℓ').mp hc |>.elim
              (fun he => hne_ℓ he) (hL_ext ℓ' ℓ_pl' hLe).2.2.1,
            by dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; exact (hL_ext ℓ' ℓ_pl' hLe).2.2.2⟩,
        hS_ext⟩
    · irevert Habs' Hsb'
      dsimp only [Ω', State.updateAbs]
      rw [hΩ₁]
      iintro Habs' Hsb'
      iframe Henv' Habs' Hpool' Hsb'
  · iexact Hwp

private theorem foldAbsFrac_eval_single {abs : List RegionAbs} (fracs : AbsId → FracMap)
    {A : RegionAbs} {ℓ : Loan} (hmem : A ∈ abs) (hnd : (abs.map RegionAbs.absId).Nodup)
    (hother : ∀ B ∈ abs, B.absId ≠ A.absId → fracs B.absId ℓ = none) :
    foldAbsFrac abs fracs ℓ = fracs A.absId ℓ := by
  induction abs with
  | nil => cases hmem
  | cons B Bs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    dsimp only [foldAbsFrac]
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · have htail : foldAbsFrac Bs fracs ℓ = none :=
        foldAbsFrac_eval_none fun C hC => hother C (.tail _ hC)
          fun he => hnd.1 (he ▸ List.mem_map_of_mem hC)
      dsimp only [FracMap.add]
      change optQpAdd (fracs A.absId ℓ) (foldAbsFrac Bs fracs ℓ) = fracs A.absId ℓ
      rw [htail]
      cases fracs A.absId ℓ <;> rfl
    · have hne : B.absId ≠ A.absId := fun he => hnd.1 (he ▸ List.mem_map_of_mem htl)
      have hB : fracs B.absId ℓ = none := hother B List.mem_cons_self hne
      have ih' := ih htl hnd.2 fun C hC hc => hother C (.tail _ hC) hc
      dsimp only [FracMap.add]
      change optQpAdd (fracs B.absId ℓ) (foldAbsFrac Bs fracs ℓ) = fracs A.absId ℓ
      rw [hB, ih']
      cases fracs A.absId ℓ <;> rfl

private theorem foldAbsFrac_congr_absId_at {As Bs : List RegionAbs} {f g : AbsId → FracMap} {ℓ : Loan}
    (hids : As.map RegionAbs.absId = Bs.map RegionAbs.absId)
    (hfg : ∀ A ∈ As, f A.absId ℓ = g A.absId ℓ) :
    foldAbsFrac As f ℓ = foldAbsFrac Bs g ℓ := by
  induction As generalizing Bs with
  | nil =>
    cases Bs with
    | nil => rfl
    | cons _ _ => simp at hids
  | cons A As ih =>
    cases Bs with
    | nil => simp at hids
    | cons B Bs =>
      simp only [List.map_cons, List.cons.injEq] at hids
      dsimp only [foldAbsFrac]
      rw [List.foldr_cons, List.foldr_cons]
      dsimp only [FracMap.add]
      change optQpAdd (f A.absId ℓ) (foldAbsFrac As f ℓ) = optQpAdd (g B.absId ℓ) (foldAbsFrac Bs g ℓ)
      rw [← hids.1, hfg A List.mem_cons_self, ih hids.2 fun C hC => hfg C (List.mem_cons_of_mem _ hC)]

private theorem wrapBackExpandRef_congr_vals {Eff : LeanDev.ITree.Effect}
    {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {A A' : RegionAbs}
    (hmut : A'.loansMutData = A.loansMutData) (hprojs : A'.projs = A.projs)
    (backA : BackClosure Eff) :
    wrapBackExpandRef σ σ₀ r τ₀ A' backA = wrapBackExpandRef σ σ₀ r τ₀ A backA := by
  have hin : A'.inSlotData = A.inSlotData := by
    simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, hmut, hprojs]
  have hmut_exp : (A'.expandSymRef σ σ₀ r τ₀).loansMutData = (A.expandSymRef σ σ₀ r τ₀).loansMutData := hmut
  have hprojs_exp : (A'.expandSymRef σ σ₀ r τ₀).projs = (A.expandSymRef σ σ₀ r τ₀).projs := by
    simp only [RegionAbs.expandSymRef, hprojs]
  have hin_exp : (A'.expandSymRef σ σ₀ r τ₀).inSlotData = (A.expandSymRef σ σ₀ r τ₀).inSlotData := by
    simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, hmut_exp, hprojs_exp]
  dsimp only [wrapBackExpandRef]
  rw [hin, hin_exp]

private theorem OwnAbsEntry.expandSymRef_owner_any {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx}
    {S_sym S_sym' : SymCtx} {ρ ρ' : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs}
    {pre suf : List AbsProj}
    {σ σ₀ : SymId} {r ρ_p : RegionVar} {τ₀ τ₀' : Ty} {R_own : List RegionVar}
    {ℓ : Loan} {ℓ_pl : LLBC.Loan} {q : PosFrac} {u_pl : LLBC.Val} {hv_s : DataVal}
    {r_sym : SymReal} {backA : BackClosure Eff}
    (hL_new : L' ℓ = ℓ_pl)
    (hS_new : S' ℓ = some (u_pl, hv_s))
    (hL_old : ∀ ℓ', A.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ')
    (hS_old : ∀ ℓ', A.containsLoan ℓ' = Bool.true → S' ℓ' = S ℓ')
    (hS_sym_σ : S_sym σ = some r_sym)
    (hlv : r_sym.lv = .borrowShr ℓ_pl)
    (hshr : r_sym.shrOrig = [(ℓ_pl, q, u_pl)])
    (hprojs : A.projs = pre ++ [.projLoans σ (.ref ρ_p τ₀') R_own] ++ suf)
    (hmem_ρp : R_own.contains ρ_p = Bool.true)
    (hno_other_own : ∀ p ∈ pre ++ suf, p.isProjLoans = Bool.true → p.symId = σ →
      ∃ ρ₁ τ₁ R₁, p = .projLoans σ (.ref ρ₁ τ₁) R₁ ∧ R₁.contains ρ₁ = Bool.false ∧ EqUpToRegions τ₁ τ₀)
    (heq_τ₀' : EqUpToRegions τ₀' τ₀)
    (hno_pb : ∀ τ' R, AbsProj.projBorrows σ τ' R ∈ A.projs → False)
    (hS_other : ∀ p ∈ A.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId)
    (hgb_τ₀ : ∀ τ' R, EqUpToRegions τ' τ₀ → giveBackDataTy? R τ' = none)
    (hnd_in' : ({ A.expandSymRef σ σ₀ r τ₀ with vals := A.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] }).inSlotData.Nodup)
    (hfresh_q : q_req ℓ = none)
    (hback_old : ρ.getBack A.absId = some backA)
    (hback_new : ρ'.getBack A.absId = some (wrapBackExpandRef σ σ₀ r τ₀ A backA)) :
    let A' := { A.expandSymRef σ σ₀ r τ₀ with vals := A.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] }
    let q_req' : FracMap := fun ℓ' => if ℓ' == ℓ then some q.toShrFrac else q_req ℓ'
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L' S' S_sym' ρ' q_req' f_out A' := by
  let S_sym_tmp : SymCtx := S_sym.put σ (.owned (.borrowShr ℓ_pl) [(ℓ_pl, q, u_pl)])
  have hcongr : OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L S S_sym_tmp ρ q_req f_out A :=
    OwnAbsEntry.congr_symCtx_lv_shr fun σ' _ => by
      by_cases he : σ' = σ
      · rw [he]
        simp only [S_sym_tmp, SymCtx.put_self, hS_sym_σ, Option.map_some, hlv, hshr]
        rfl
      · simp only [S_sym_tmp, SymCtx.put_ne S_sym he]
  have hS_tmp_other : ∀ p ∈ A.projs, p.symId ≠ σ → S_sym' p.symId = S_sym_tmp p.symId :=
    fun p hp hne => (hS_other p hp hne).trans (SymCtx.put_ne S_sym hne _).symm
  exact hcongr.trans (OwnAbsEntry.expandSymRef_owner hL_new hS_new hL_old hS_old
    (SymCtx.put_self S_sym σ (.owned (.borrowShr ℓ_pl) [(ℓ_pl, q, u_pl)]))
    hprojs hmem_ρp hno_other_own heq_τ₀' hno_pb hS_tmp_other
    hgb_τ₀ hnd_in' hfresh_q hback_old hback_new)

private theorem OwnValLoanFrac.symB_S_sym {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} {f_bor f_loan : FracMap}
    {σ : SymId} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx} :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan (.symB σ τ) v_llbc hv S_sym ⊢
      ⌜∃ shrOrig, ρ.lookup? (.sym σ) = some hv ∧ S_sym σ = some (.owned v_llbc shrOrig)⌝ ∗
      OwnValLoanFrac γt L S ρ f_bor f_loan (.symB σ τ) v_llbc hv S_sym := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%shrOrig, %hp⟩
  isplitl []; · ipureintro; exact ⟨shrOrig, hp.1, hp.2.1⟩
  · iexists shrOrig; ipureintro; exact hp

private theorem OwnIdEntry.congr_all {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx} {ρ ρ' : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs fracs' loanFracs : Ident → FracMap} {id : Ident} {w : Val}
    (hf : fracs' id = fracs id)
    (hid : w.isBot = Bool.false → ρ'.lookup? (identKey id) = ρ.lookup? (identKey id))
    (hρ : ∀ σ, w.containsSym σ = Bool.true → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ))
    (hSs : ∀ σ, w.containsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (hL : ∀ ℓ, w.containsLoan ℓ = Bool.true → L' ℓ = L ℓ)
    (hS : ∀ ℓ, w.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id w ⊢
      OwnIdEntry γt L' S' S_sym' ρ' uMap bMap fracs' loanFracs id w :=
  (OwnIdEntry.congr_frac (fracs := fracs) (fracs' := fracs') hf rfl).trans
    ((OwnIdEntry.congr_env hid (fun σ hc => (hρ σ hc).symm)).trans
      ((OwnIdEntry.congr_symCtx (fun σ hc => (hSs σ hc).symm)).trans
        ((OwnIdEntry.congr_loanMap hL).trans (OwnIdEntry.congr_shrCtx hS))))

private theorem ExtSymCtxPin.of_expandSymRef {S_sym_ext S_sym S_sym' : SymCtx}
    {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (hExt : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hfresh₀ : Ω.FreshSym σ₀) (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (hS : ∀ σ_e, Ω.containsSym σ_e → S_sym' σ_e = S_sym σ_e) :
    ExtSymCtxPin S_sym_ext S_sym' (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀) := by
  intro σ_e sr hs
  obtain ⟨⟨B, hB, τ_b, R_b, hpB⟩, hnl, hnv, hss⟩ := hExt σ_e sr hs
  have hcs := State.containsSym_of_projBorrows hB hpB
  have hne₀ : σ₀ ≠ σ_e := fun he => hfresh₀ (he ▸ hcs)
  have hprojs₁ := State.abs_map_projs_update hupd
  obtain ⟨B₁, hB₁, hpeq₁⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem (f := RegionAbs.projs) hB)
  have hmk_sym : ∀ {s t}, (Val.mkSym s t).containsSym σ_e = Bool.true → s = σ_e := fun {s t} hc => by
    cases hb : t.hasBorrows <;> simp [Val.mkSym, hb, Val.containsSym] at hc <;> exact hc.symm
  refine ⟨?_, ?_, ?_, (hS σ_e hcs).trans hss⟩
  · refine ⟨_, List.mem_map.mpr ⟨B₁, hB₁, rfl⟩, τ_b, R_b, ?_⟩
    have hp_exp : AbsProj.projBorrows σ_e τ_b R_b ∈ (B₁.expandSymRef σ σ₀ r τ₀).projs :=
      List.mem_flatMap.mpr ⟨.projBorrows σ_e τ_b R_b, hpeq₁ ▸ hpB, by simp [AbsProj.expandSymRef]⟩
    split <;> exact hp_exp
  · intro B' hB' p hp hpl hpid
    dsimp only [State.expandSymRefProjs] at hB'
    obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB'
    have hp_exp : p ∈ (C₁.expandSymRef σ σ₀ r τ₀).projs := by
      split at hp <;> exact hp
    obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hp_exp
    obtain ⟨C₀, hC₀, hpeq₀⟩ := List.mem_map.mp (hprojs₁.symm ▸ List.mem_map_of_mem (f := RegionAbs.projs) hC₁)
    cases q with
    | projLoans s t R_q =>
      cases t with
      | ref r' t' =>
        dsimp only [AbsProj.expandSymRef] at hpq
        split at hpq
        · split at hpq
          · simp only [List.mem_singleton] at hpq; subst hpq; exact hne₀ hpid
          · cases hpq
        · simp only [List.mem_singleton] at hpq; subst hpq
          exact hnl C₀ hC₀ (.projLoans s (.ref r' t') R_q) (hpeq₀ ▸ hq) rfl hpid
      | _ =>
        simp only [AbsProj.expandSymRef, List.mem_singleton] at hpq; subst hpq
        exact hnl C₀ hC₀ (.projLoans s _ _) (hpeq₀ ▸ hq) rfl hpid
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp only [AbsProj.expandSymRef, List.mem_singleton] at hpq; subst hpq; cases hpl
  · intro hc
    have hc₁ : Ω₁.containsValsSym σ_e := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', hv⟩
      · exact .inl ⟨id, v, hg, hv⟩
      · dsimp only [State.expandSymRefProjs] at hB'
        obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB'
        by_cases hoid : (C₁.absId == ownerId) = Bool.true
        · simp only [hoid, ↓reduceIte, RegionAbs.containsValsSym, List.any_append, List.any_cons,
            List.any_nil, Bool.or_false, Bool.or_eq_true] at hv
          rcases hv with hC | hnew
          · exact .inr ⟨C₁, hC₁, hC⟩
          · simp only [Val.containsSym] at hnew; exact absurd (hmk_sym hnew) hne₀
        · simp only [hoid, Bool.false_eq_true, ↓reduceIte] at hv
          exact .inr ⟨C₁, hC₁, hv⟩
    rcases EnvStateITree.containsValsSym_of_update hupd hc₁ with hwc | hΩc
    · simp [Val.containsSym] at hwc
    · exact hnv hΩc

private theorem expandSymRef_env_pred_iff {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (p_v : Val → Bool) (_hp_u : p_v (.borrowShr ℓ τ₀) = p_v (.symB σ (.ref r τ₀)))
    (hp_m : ∀ {v₀ v₀' : Val} {vh : ValHole}, v₀.lookup vh = some (.symB σ (.ref r τ₀)) →
      v₀.update vh (.borrowShr ℓ τ₀) = some v₀' → p_v v₀' = p_v v₀) :
    let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
    (∃ id' u', Ω'.get? id' = some u' ∧ p_v u' = Bool.true) ↔
    (∃ id' u', Ω.get? id' = some u' ∧ p_v u' = Bool.true) := by
  intro Ω'
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    have henv : Ω'.env = (Ω.set id₀ v_r').env := by dsimp only [Ω', State.expandSymRefProjs]; rw [hΩ₁]
    have henv_get : ∀ id', Ω'.get? id' = (Ω.set id₀ v_r').get? id' := fun id' => by
      dsimp only [State.get?]; rw [henv]
    have hp_eq := hp_m hvl hvu
    constructor
    · rintro ⟨id', u', hg', hc'⟩
      rw [henv_get] at hg'
      by_cases he : id' = id₀
      · subst he; rw [State.set_self] at hg'; cases hg'; exact ⟨id', v_r, hget, hp_eq ▸ hc'⟩
      · rw [State.set_ne _ _ he] at hg'; exact ⟨id', u', hg', hc'⟩
    · rintro ⟨id', u', hg, hc⟩
      simp only [henv_get]
      by_cases he : id' = id₀
      · subst he; rw [hget] at hg; cases hg
        exact ⟨id', v_r', State.set_self .., hp_eq.symm ▸ hc⟩
      · exact ⟨id', u', by rw [State.set_ne _ _ he]; exact hg, hc⟩
  | true =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
    have henv : Ω'.env = Ω.env := by dsimp only [Ω', State.expandSymRefProjs]; rw [hΩ₁]; rfl
    simp only [State.get?, henv]

private theorem expandSymRef_abs_pred_iff {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (habs_nodup : (Ω.abs.map RegionAbs.absId).Nodup)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (p_v : Val → Bool)
    (hp_m : ∀ {v₀ v₀' : Val} {vh : ValHole}, v₀.lookup vh = some (.symB σ (.ref r τ₀)) →
      v₀.update vh (.borrowShr ℓ τ₀) = some v₀' → p_v v₀' = p_v v₀)
    (hp_extra : p_v (.loanShr ℓ (.mkSym σ₀ τ₀)) = Bool.false) :
    let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
    (∃ B' ∈ Ω'.abs, B'.vals.any p_v = Bool.true) ↔ (∃ B ∈ Ω.abs, B.vals.any p_v = Bool.true) := by
  intro Ω'
  have h_step1 : (∃ B₁ ∈ Ω₁.abs, B₁.vals.any p_v = Bool.true) ↔ (∃ B ∈ Ω.abs, B.vals.any p_v = Bool.true) := by
    cases hia : h.insideAbs with
    | false =>
      obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      rw [hΩ₁]; rfl
    | true =>
      obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook hupd
      have hA_h : A_h ∈ Ω.abs := List.mem_of_find?_eq_some hfA
      have hAid_h : A_h.absId = absId := by simpa [State.findAbs?] using List.find?_some hfA
      have hp_eq := hp_m hvl hvu
      rw [hΩ₁]; dsimp only [State.updateAbsVals]; simp only [List.mem_map]
      constructor
      · rintro ⟨B₁, ⟨B, hB, rfl⟩, hc⟩
        by_cases he : B.absId = absId
        · have hBA : B = A_h := abs_eq_of_nodup_absId habs_nodup hB hA_h (he.trans hAid_h.symm)
          subst B
          simp only [hAid_h, beq_self_eq_true, ↓reduceIte, List.any_eq_true] at hc
          obtain ⟨z, hz, hpz⟩ := hc
          obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
          by_cases hj : j = idx
          · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
            exact ⟨A_h, hA_h, List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, hp_eq ▸ hpz⟩⟩
          · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
            exact ⟨A_h, hA_h, List.any_eq_true.mpr ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hpz⟩⟩
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hc
          exact ⟨B, hB, hc⟩
      · rintro ⟨B, hB, hc⟩
        by_cases he : B.absId = absId
        · have hBA : B = A_h := abs_eq_of_nodup_absId habs_nodup hB hA_h (he.trans hAid_h.symm)
          subst B
          simp only [List.any_eq_true] at hc
          obtain ⟨z, hz, hpz⟩ := hc
          obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
          refine ⟨{ A_h with vals := A_h.vals.set idx v_r' }, ⟨A_h, hA_h, by simp [hAid_h]⟩, ?_⟩
          simp only [List.any_eq_true]
          by_cases hj : j = idx
          · subst hj; have hzv : z = v_r := by
              have hg := List.getElem?_eq_some_iff.mpr ⟨hj_lt, hj_eq⟩; rw [hidx] at hg; cases hg; rfl
            subst hzv
            exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, List.getElem_set_self ..⟩, hp_eq.symm ▸ hpz⟩
          · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by
              rw [List.getElem_set_ne (Ne.symm hj)]; exact hj_eq⟩, hpz⟩
        · exact ⟨B, ⟨B, hB, by simp [beq_false_of_ne he]⟩, hc⟩
  rw [← h_step1]
  dsimp only [Ω', State.expandSymRefProjs]; simp only [List.mem_map]
  constructor
  · rintro ⟨B', ⟨B, hB, rfl⟩, hc⟩
    by_cases hoid : B.absId = ownerId
    · simp only [beq_iff_eq.mpr hoid, ↓reduceIte, RegionAbs.expandSymRef, List.any_append,
        List.any_cons, List.any_nil, hp_extra, Bool.or_false] at hc
      exact ⟨B, hB, hc⟩
    · simp only [beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte, RegionAbs.expandSymRef] at hc
      exact ⟨B, hB, hc⟩
  · rintro ⟨B, hB, hc⟩
    by_cases hoid : B.absId = ownerId
    · refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      simp only [beq_iff_eq.mpr hoid, ↓reduceIte, RegionAbs.expandSymRef, List.any_append,
        List.any_cons, List.any_nil, hp_extra, Bool.or_false]
      exact hc
    · exact ⟨_, ⟨B, hB, rfl⟩, by
        simp only [beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte, RegionAbs.expandSymRef]; exact hc⟩

private theorem absProj_expandSymRef_any_containsLoan_single
    (p : AbsProj) (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty) (ℓ' : Loan) :
    ((p.expandSymRef σ σ₀ r τ₀).any (·.containsLoan ℓ')) = p.containsLoan ℓ' := by
  cases p with
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    simp [AbsProj.expandSymRef]
  | projLoans _ t _ =>
    cases t with
    | ref _ _ =>
      dsimp only [AbsProj.expandSymRef]
      split
      · split <;> simp [AbsProj.containsLoan]
      · simp [AbsProj.containsLoan]
    | _ => simp [AbsProj.expandSymRef]

private theorem absProjList_expandSymRef_any_containsLoan
    (ps : List AbsProj) (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty) (ℓ' : Loan) :
    ((ps.flatMap (AbsProj.expandSymRef σ σ₀ r τ₀)).any (·.containsLoan ℓ')) =
    ps.any (·.containsLoan ℓ') := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, List.any_append, List.any_cons, ih,
      absProj_expandSymRef_any_containsLoan_single]

private theorem expandSymRef_hls_eq_states {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (habs_nodup : (Ω.abs.map RegionAbs.absId).Nodup)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (hprojs₁ : Ω₁.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs) :
    let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
    (∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ')) ∧
    (∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsBorrowShrRes ℓ' ↔ Ω.containsBorrowShrRes ℓ')) ∧
    (∀ ℓ', Ω'.containsLoanMut ℓ' ↔ Ω.containsLoanMut ℓ') ∧
    (∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsLoan ℓ' ↔ Ω.containsLoan ℓ')) ∧
    (∀ ℓ', (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) ↔
      (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true)) ∧
    (∀ ℓ', ℓ' ≠ ℓ → ((∃ B' ∈ Ω'.abs, B'.containsLoanShr ℓ' = Bool.true) ↔
      (∃ B ∈ Ω.abs, B.containsLoanShr ℓ' = Bool.true))) := by
  intro Ω'
  have h_env_pred (p_v : Val → Bool) (hp_u : p_v (.borrowShr ℓ τ₀) = p_v (.symB σ (.ref r τ₀)))
      (hp_m : ∀ {v₀ v₀' : Val} {vh : ValHole}, v₀.lookup vh = some (.symB σ (.ref r τ₀)) →
        v₀.update vh (.borrowShr ℓ τ₀) = some v₀' → p_v v₀' = p_v v₀) :
      (∃ id' u', Ω'.get? id' = some u' ∧ p_v u' = Bool.true) ↔
      (∃ id' u', Ω.get? id' = some u' ∧ p_v u' = Bool.true) :=
    expandSymRef_env_pred_iff hlook hupd p_v hp_u hp_m
  have h_abs_pred (p_v : Val → Bool)
      (hp_m : ∀ {v₀ v₀' : Val} {vh : ValHole}, v₀.lookup vh = some (.symB σ (.ref r τ₀)) →
        v₀.update vh (.borrowShr ℓ τ₀) = some v₀' → p_v v₀' = p_v v₀)
      (hp_extra : p_v (.loanShr ℓ (.mkSym σ₀ τ₀)) = Bool.false) :
      (∃ B' ∈ Ω'.abs, B'.vals.any p_v = Bool.true) ↔ (∃ B ∈ Ω.abs, B.vals.any p_v = Bool.true) :=
    expandSymRef_abs_pred_iff habs_nodup hlook hupd p_v hp_m hp_extra
  have h_env_ls : ∀ ℓ', (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) ↔
      (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) := fun ℓ' =>
    h_env_pred (·.containsLoanShr ℓ') rfl fun hvl hvu => by
      obtain ⟨_, h2, _, _⟩ := val_contains_or_of_lookup_update hvl hvu
      simpa [Val.containsLoanShr] using h2 ℓ' rfl
  have h_abs_ls : ∀ ℓ', ℓ' ≠ ℓ → ((∃ B' ∈ Ω'.abs, B'.containsLoanShr ℓ' = Bool.true) ↔
      (∃ B ∈ Ω.abs, B.containsLoanShr ℓ' = Bool.true)) := fun ℓ' hne =>
    h_abs_pred (·.containsLoanShr ℓ')
      (fun hvl hvu => by obtain ⟨_, h2, _, _⟩ := val_contains_or_of_lookup_update hvl hvu; simpa [Val.containsLoanShr] using h2 ℓ' rfl)
      (by
        have hmk : (Val.mkSym σ₀ τ₀).containsLoanShr ℓ' = Bool.false := by
          cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, Val.containsLoanShr]
        have hbeq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
        simp [Val.containsLoanShr, hbeq, hmk])
  have h_ls : ∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ') := fun ℓ' hne => by
    simp only [State.containsLoanShr, h_env_ls ℓ', h_abs_ls ℓ' hne]
  have h_br : ∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsBorrowShrRes ℓ' ↔ Ω.containsBorrowShrRes ℓ') := fun ℓ' hne => by
    have hbeq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
    have h_env := h_env_pred (·.containsBorrowShrRes ℓ')
      (by simp [Val.containsBorrowShrRes, hbeq])
      (fun hvl hvu => by
        obtain ⟨h1, _, _, _⟩ := val_contains_or_of_lookup_update hvl hvu
        simpa [Val.containsBorrowShrRes, hbeq] using h1 ℓ' rfl)
    have h_abs := h_abs_pred (·.containsBorrowShrRes ℓ')
      (fun hvl hvu => by
        obtain ⟨h1, _, _, _⟩ := val_contains_or_of_lookup_update hvl hvu
        simpa [Val.containsBorrowShrRes, hbeq] using h1 ℓ' rfl)
      (by
        have hmk : (Val.mkSym σ₀ τ₀).containsBorrowShrRes ℓ' = Bool.false := by
          cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, Val.containsBorrowShrRes]
        simp [Val.containsBorrowShrRes, hmk])
    simp only [State.containsBorrowShrRes, RegionAbs.containsBorrowShrRes, h_env, h_abs]
  have h_lm : ∀ ℓ', Ω'.containsLoanMut ℓ' ↔ Ω.containsLoanMut ℓ' := fun ℓ' => by
    have h_env := h_env_pred (·.containsLoanMut ℓ') rfl fun hvl hvu => by
      obtain ⟨_, _, h3, _⟩ := val_contains_or_of_lookup_update hvl hvu
      simpa [Val.containsLoanMut] using h3 ℓ' rfl
    have h_abs := h_abs_pred (·.containsLoanMut ℓ')
      (fun hvl hvu => by obtain ⟨_, _, h3, _⟩ := val_contains_or_of_lookup_update hvl hvu; simpa [Val.containsLoanMut] using h3 ℓ' rfl)
      (by
        have hmk : (Val.mkSym σ₀ τ₀).containsLoanMut ℓ' = Bool.false := by
          cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, Val.containsLoanMut]
        simp [Val.containsLoanMut, hmk])
    simp only [State.containsLoanMut, RegionAbs.containsLoanMut, h_env, h_abs]
  have h_ln : ∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsLoan ℓ' ↔ Ω.containsLoan ℓ') := fun ℓ' hne => by
    have hbeq₁ : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
    have h_env := h_env_pred (·.containsLoan ℓ')
      (by simp [Val.containsLoan, hbeq₁])
      (fun hvl hvu => by
        obtain ⟨_, _, _, h4⟩ := val_contains_or_of_lookup_update hvl hvu
        simpa [Val.containsLoan, hbeq₁] using h4 ℓ' rfl)
    have h_abs_v := h_abs_pred (·.containsLoan ℓ')
      (fun hvl hvu => by
        obtain ⟨_, _, _, h4⟩ := val_contains_or_of_lookup_update hvl hvu
        simpa [Val.containsLoan, hbeq₁] using h4 ℓ' rfl)
      (by
        have hmk : (Val.mkSym σ₀ τ₀).containsLoan ℓ' = Bool.false := by
          cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, Val.containsLoan]
        simp [Val.containsLoan, hbeq₁, hmk])
    have h_abs_k : (∃ B' ∈ Ω'.abs, B'.containsProjsLoan ℓ' = Bool.true) ↔
        (∃ B ∈ Ω.abs, B.containsProjsLoan ℓ' = Bool.true) := by
      have hprojs' : Ω'.abs.map RegionAbs.projs = Ω.abs.map fun B => (B.expandSymRef σ σ₀ r τ₀).projs := by
        dsimp only [Ω', State.expandSymRefProjs]
        rw [List.map_map]
        have h1 : ∀ {As Bs : List RegionAbs}, As.map RegionAbs.projs = Bs.map RegionAbs.projs →
            (As.map (RegionAbs.projs ∘ fun A =>
              let A' := A.expandSymRef σ σ₀ r τ₀
              if A.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else A')) =
            Bs.map fun B => (B.expandSymRef σ σ₀ r τ₀).projs := by
          intro As Bs heq
          induction As generalizing Bs with
          | nil => cases Bs with | nil => rfl | cons _ _ => simp at heq
          | cons a xs ih => cases Bs with
            | nil => simp at heq
            | cons b bs =>
              simp only [List.map_cons, List.cons.injEq] at heq
              simp only [List.map_cons, List.cons.injEq]
              refine ⟨?_, ih heq.2⟩
              dsimp only [Function.comp_def, RegionAbs.expandSymRef]
              split <;> simp [heq.1]
        exact h1 hprojs₁
      suffices hgen : ∀ (As Bs : List RegionAbs),
          As.map RegionAbs.projs = (Bs.map fun B => (B.expandSymRef σ σ₀ r τ₀).projs) →
          ((∃ A ∈ As, A.containsProjsLoan ℓ' = Bool.true) ↔ (∃ B ∈ Bs, B.containsProjsLoan ℓ' = Bool.true)) from
        hgen Ω'.abs Ω.abs hprojs'
      intro As Bs heq
      induction As generalizing Bs with
      | nil => cases Bs with | nil => simp | cons _ _ => simp at heq
      | cons a xs ih => cases Bs with
        | nil => simp at heq
        | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at heq
          have ih' := ih bs heq.2
          have ha_eq : a.containsProjsLoan ℓ' = b.containsProjsLoan ℓ' := by
            simp only [RegionAbs.containsProjsLoan, heq.1, RegionAbs.expandSymRef,
              absProjList_expandSymRef_any_containsLoan]
          constructor
          · rintro ⟨x, hx, hc⟩
            rcases List.mem_cons.mp hx with rfl | htl
            · exact ⟨b, .head _, ha_eq ▸ hc⟩
            · obtain ⟨y, hy, hcy⟩ := ih'.mp ⟨x, htl, hc⟩; exact ⟨y, .tail _ hy, hcy⟩
          · rintro ⟨x, hx, hc⟩
            rcases List.mem_cons.mp hx with rfl | htl
            · exact ⟨a, .head _, ha_eq.symm ▸ hc⟩
            · obtain ⟨y, hy, hcy⟩ := ih'.mpr ⟨x, htl, hc⟩; exact ⟨y, .tail _ hy, hcy⟩
    have h_abs_ln : (∃ B' ∈ Ω'.abs, B'.containsLoan ℓ' = Bool.true) ↔
        (∃ B ∈ Ω.abs, B.containsLoan ℓ' = Bool.true) := by
      simp only [RegionAbs.containsLoan, Bool.or_eq_true, RegionAbs.containsValsLoan]
      constructor
      · rintro ⟨B', hB', hc | hc⟩
        · obtain ⟨B, hB, hcB⟩ := (h_abs_v).mp ⟨B', hB', hc⟩; exact ⟨B, hB, .inl hcB⟩
        · obtain ⟨B, hB, hcB⟩ := h_abs_k.mp ⟨B', hB', hc⟩; exact ⟨B, hB, .inr hcB⟩
      · rintro ⟨B, hB, hc | hc⟩
        · obtain ⟨B', hB', hcB'⟩ := (h_abs_v).mpr ⟨B, hB, hc⟩; exact ⟨B', hB', .inl hcB'⟩
        · obtain ⟨B', hB', hcB'⟩ := h_abs_k.mpr ⟨B, hB, hc⟩; exact ⟨B', hB', .inr hcB'⟩
    simp only [State.containsLoan, h_env, h_abs_ln]
  exact ⟨h_ls, h_br, h_lm, h_ln, h_env_ls, h_abs_ls⟩

private theorem expandSymRef_uniqueLoanShr_mid {Ω₁ : State} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {A_owner : RegionAbs}
    (hall₁ : Ω₁.AllUniqueAbs) (hA_own_mem₁ : A_owner ∈ Ω₁.abs) (hAid : A_owner.absId = ownerId)
    (huniq' : (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).UniqueLoanShr) :
    Ω₁.UniqueLoanShr := fun ℓ' => by
  let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
  have h := huniq' ℓ'
  have h_abs_diff : absSumCnt (Val.countLoanShr ℓ') Ω'.abs =
      absSumCnt (Val.countLoanShr ℓ') Ω₁.abs + (if ℓ' = ℓ then 1 else 0) := by
    dsimp only [Ω', State.expandSymRefProjs, absSumCnt]
    have h_no_cnt : (Val.mkSym σ₀ τ₀).countLoanShr ℓ' = 0 := by
      cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, Val.countLoanShr]
    suffices hgen : ∀ (As : List RegionAbs), (As.map RegionAbs.absId).Nodup → A_owner ∈ As →
        (As.map fun A => listSumCnt (Val.countLoanShr ℓ')
          (if A.absId == ownerId then A.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] else A.vals)).sum =
        (As.map fun A => listSumCnt (Val.countLoanShr ℓ') A.vals).sum + (if ℓ' = ℓ then 1 else 0) by
      rw [List.map_map]
      have hstep : (Ω₁.abs.map ((fun A => listSumCnt (Val.countLoanShr ℓ') A.vals) ∘ fun A =>
          let A' := A.expandSymRef σ σ₀ r τ₀
          if A.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else A')) =
          Ω₁.abs.map fun A => listSumCnt (Val.countLoanShr ℓ')
            (if A.absId == ownerId then A.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] else A.vals) :=
        List.map_congr_left fun C _ => by dsimp only [Function.comp_def, RegionAbs.expandSymRef]; split <;> rfl
      rw [hstep]
      exact hgen Ω₁.abs hall₁ hA_own_mem₁
    intro As hnd hm
    induction As with
    | nil => cases hm
    | cons B Bs ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | htl
      · simp only [List.map_cons, hAid, beq_self_eq_true, ↓reduceIte, List.sum_cons]
        have htail' : (Bs.map fun A => listSumCnt (Val.countLoanShr ℓ')
            (if A.absId == ownerId then A.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] else A.vals)).sum =
            (Bs.map fun A => listSumCnt (Val.countLoanShr ℓ') A.vals).sum := by
          congr 1; refine List.map_congr_left fun C hC => ?_
          have hne : C.absId ≠ ownerId := fun he => by
            rw [← hAid] at he; exact hnd.1 (he ▸ List.mem_map_of_mem hC)
          simp [beq_false_of_ne hne]
        rw [htail']
        have h_extra : (Val.loanShr ℓ (.mkSym σ₀ τ₀)).countLoanShr ℓ' = if ℓ' = ℓ then 1 else 0 := by
          by_cases he : ℓ' = ℓ
          · subst he; simp [Val.countLoanShr, h_no_cnt]
          · simp [Val.countLoanShr, beq_false_of_ne he, h_no_cnt, he]
        have h_singleton : listSumCnt (Val.countLoanShr ℓ') [.loanShr ℓ (.mkSym σ₀ τ₀)] =
            if ℓ' = ℓ then 1 else 0 := by
          dsimp only [listSumCnt]; rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          exact h_extra
        rw [listSumCnt_append, h_singleton]
        by_cases he : ℓ' = ℓ <;> simp [he] <;> omega
      · have hne : B.absId ≠ ownerId := fun he => by
          rw [← hAid] at he; exact hnd.1 (he ▸ List.mem_map_of_mem htl)
        simp only [List.map_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
        rw [ih hnd.2 htl]; omega
  rcases h with ⟨h1', h2', h3', h4'⟩
  rw [h_abs_diff] at h3' h4'
  exact ⟨fun id v hg => h1' id v hg,
    fun id₁ id₂ v₁ v₂ hne hg₁ hg₂ hc => h2' id₁ id₂ v₁ v₂ hne hg₁ hg₂ hc,
    by omega,
    fun ⟨hex, hpos⟩ => h4' ⟨hex, by omega⟩⟩

private theorem expandSymRef_symBs_nodup_dom {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {A_owner : RegionAbs}
    {S_sym S_sym' : SymCtx}
    (hall : Ω.AllUniqueAbs) (hall₁ : Ω₁.AllUniqueAbs)
    (hsb_nd : (stateValSymBs Ω).Nodup)
    (hsb_dom : ∀ σ' ∈ stateValSymBs Ω, (S_sym σ').isSome = Bool.true)
    (hproj_dom : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, (S_sym p.symId).isSome = Bool.true)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hfresh₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (howner : Ω₁.findAbs? ownerId = some A_owner)
    (hprojs₁ : Ω₁.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs)
    (hS'_self : (S_sym' σ₀).isSome = Bool.true)
    (hS'_ne : ∀ σ', σ' ≠ σ₀ → S_sym' σ' = S_sym σ') :
    let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
    (stateValSymBs Ω').Nodup ∧
    (∀ σ' ∈ stateValSymBs Ω', (S_sym' σ').isSome = Bool.true) ∧
    (∀ B' ∈ Ω'.abs, ∀ p ∈ B'.projs, (S_sym' p.symId).isSome = Bool.true) := by
  intro Ω'
  have hσ_mem : σ ∈ stateValSymBs Ω :=
    mem_stateValSymBs_of_lookup hlook (by simp [valContainsSymB])
  have hsb_nd' : (stateValSymBs Ω').Nodup := by
    have hperm_symBs : (stateValSymBs Ω').Perm (valAllSymBs (.mkSym σ₀ τ₀) ++ (stateValSymBs Ω).erase σ) := by
      have h_e := stateValSymBs_expandSymRefProjs hall₁ howner (ℓ := ℓ) (σ := σ) (σ₀ := σ₀) (r := r) (τ₀ := τ₀)
      have h_o : valAllSymBs (.symB σ (.ref r τ₀)) = [σ] := rfl
      have h_w : valAllSymBs (.borrowShr ℓ τ₀) = [] := rfl
      have hsb_erase := List.perm_cons_erase hσ_mem
      cases hia : h.insideAbs with
      | false =>
        obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
        have h_s := stateValSymBs_set_perm_diff hget hvl hvu
        rw [h_w, h_o, List.append_nil, ← hΩ₁] at h_s
        rw [List.perm_iff_count]; intro s
        have hc_e := List.perm_iff_count.mp h_e s
        have hc_s := List.perm_iff_count.mp h_s s
        have hc_3 := List.perm_iff_count.mp hsb_erase s
        simp only [Ω', List.count_append, List.count_cons, List.count_nil] at hc_e hc_s hc_3 ⊢; omega
      | true =>
        obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
          abs_lookup_update_of_insideAbs_true hia hlook hupd
        have h_s := stateValSymBs_updateAbsVals_perm_diff hall hfA hidx hvl hvu
        rw [h_w, h_o, List.append_nil, ← hΩ₁] at h_s
        rw [List.perm_iff_count]; intro s
        have hc_e := List.perm_iff_count.mp h_e s
        have hc_s := List.perm_iff_count.mp h_s s
        have hc_3 := List.perm_iff_count.mp hsb_erase s
        simp only [Ω', List.count_append, List.count_cons, List.count_nil] at hc_e hc_s hc_3 ⊢; omega
    have hnd_er : (valAllSymBs (.mkSym σ₀ τ₀) ++ (stateValSymBs Ω).erase σ).Nodup := by
      cases hb : τ₀.hasBorrows <;> simp only [Val.mkSym, hb, ↓reduceIte, Bool.false_eq_true, valAllSymBs, List.nil_append, List.singleton_append]
      · exact hsb_nd.erase σ
      · exact List.nodup_cons.mpr ⟨fun hm => hfresh₀ (stateContainsSym_of_mem_stateValSymBs (List.mem_of_mem_erase hm)), hsb_nd.erase σ⟩
    exact hperm_symBs.nodup_iff.mpr hnd_er
  have hsb_dom' : ∀ σ' ∈ stateValSymBs Ω', (S_sym' σ').isSome = Bool.true := fun σ' hm' => by
    by_cases he : σ' = σ₀
    · subst he; exact hS'_self
    · rw [hS'_ne σ' he]
      have h_e := stateValSymBs_expandSymRefProjs hall₁ howner (ℓ := ℓ) (σ := σ) (σ₀ := σ₀) (r := r) (τ₀ := τ₀)
      have hm1 : σ' ∈ stateValSymBs Ω₁ := by
        rcases List.mem_append.mp (h_e.mem_iff.mp hm') with h1 | h2
        · exact h1
        · exfalso; cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, valAllSymBs] at h2; exact he h2
      cases hia : h.insideAbs with
      | false =>
        obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
        rw [hΩ₁] at hm1
        rcases List.mem_append.mp ((stateValSymBs_set_perm_diff hget hvl hvu).mem_iff.mp (List.mem_append.mpr (.inl hm1))) with h0 | hw
        · exact hsb_dom σ' h0
        · simp [valAllSymBs] at hw
      | true =>
        obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
          abs_lookup_update_of_insideAbs_true hia hlook hupd
        rw [hΩ₁] at hm1
        rcases List.mem_append.mp ((stateValSymBs_updateAbsVals_perm_diff hall hfA hidx hvl hvu).mem_iff.mp (List.mem_append.mpr (.inl hm1))) with h0 | hw
        · exact hsb_dom σ' h0
        · simp [valAllSymBs] at hw
  have hproj_dom' : ∀ B' ∈ Ω'.abs, ∀ p ∈ B'.projs, (S_sym' p.symId).isSome = Bool.true := by
    intro B' hB' p hp
    dsimp only [Ω', State.expandSymRefProjs] at hB'
    rw [List.mem_map] at hB'
    obtain ⟨B, hB, hBeq⟩ := hB'
    have hp_exp : p ∈ (B.expandSymRef σ σ₀ r τ₀).projs := by
      by_cases hoid : B.absId == ownerId
      · simp only [hoid, ↓reduceIte] at hBeq; rw [← hBeq] at hp; exact hp
      · simp only [hoid, Bool.false_eq_true, ↓reduceIte] at hBeq; rw [← hBeq] at hp; exact hp
    dsimp only [RegionAbs.expandSymRef] at hp_exp
    rw [List.mem_flatMap] at hp_exp
    obtain ⟨q_p, hqp, hpq⟩ := hp_exp
    obtain ⟨B₀, hB₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hB)
    have hqp₀ : q_p ∈ B₀.projs := hpeq ▸ hqp
    by_cases he : p.symId = σ₀
    · rw [he]; exact hS'_self
    · rw [hS'_ne p.symId he]
      have hid_eq : p.symId = q_p.symId := by
        cases q_p with
        | projLoans s t R_p =>
          dsimp only [AbsProj.expandSymRef] at hpq
          cases t with
          | ref ρ₁ τ₁ =>
            dsimp only at hpq; split at hpq
            · split at hpq
              · simp only [List.mem_singleton] at hpq; subst hpq; simp [AbsProj.symId] at he
              · cases hpq
            · simp only [List.mem_singleton] at hpq; subst hpq; rfl
          | _ => simp only [List.mem_singleton] at hpq; subst hpq; rfl
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp only [AbsProj.expandSymRef, List.mem_singleton] at hpq; subst hpq; rfl
      rw [hid_eq]; exact hproj_dom B₀ hB₀ q_p hqp₀
  exact ⟨hsb_nd', hsb_dom', hproj_dom'⟩

private theorem expandSymRef_foldLoan_eq {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} (loanFracsEnv : Ident → FracMap)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁) :
    foldEnvFrac (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).env loanFracsEnv =
      foldEnvFrac Ω.env loanFracsEnv := by
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id₀, v_r, v_r', _, hget, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    have henv : (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).env = (Ω.set id₀ v_r').env := by
      dsimp only [State.expandSymRefProjs]; rw [hΩ₁]
    rw [henv]
    have hfl : (fun id' => if id' == id₀ then loanFracsEnv id₀ else loanFracsEnv id') = loanFracsEnv :=
      funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
    dsimp only [State.set]
    have h1 := foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id₀) hget (w := v_r')
    rw [hfl] at h1; exact h1.trans (foldEnvFrac_delete loanFracsEnv hget).symm
  | true =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
    have henv : (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).env = Ω.env := by
      dsimp only [State.expandSymRefProjs]; rw [hΩ₁]; rfl
    rw [henv]

private theorem expandSymRef_mem_ls_orig {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (habs_nodup : (Ω.abs.map RegionAbs.absId).Nodup)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁) :
    ∀ {ℓ₀} {B : RegionAbs}, ℓ₀ ≠ ℓ → B ∈ Ω₁.abs →
      (let A' := B.expandSymRef σ σ₀ r τ₀
       (if B.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else A').containsLoanShr ℓ₀ = Bool.true) →
      ∃ B₀ ∈ Ω.abs, B₀.absId = B.absId ∧ B₀.containsLoanShr ℓ₀ = Bool.true := by
  intro ℓ₀ B hne_ℓ hB hcl₀
  have hno_extra : (Val.loanShr ℓ (.mkSym σ₀ τ₀)).containsLoanShr ℓ₀ = Bool.false := by
    have hmk : (Val.mkSym σ₀ τ₀).containsLoanShr ℓ₀ = Bool.false := by
      cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, Val.containsLoanShr]
    simp [Val.containsLoanShr, beq_false_of_ne hne_ℓ, hmk]
  have hcl_B : B.containsLoanShr ℓ₀ = Bool.true := by
    by_cases hoid : B.absId = ownerId
    · simpa [beq_iff_eq.mpr hoid, RegionAbs.expandSymRef, RegionAbs.containsLoanShr, List.any_append, hno_extra] using hcl₀
    · simpa [beq_false_of_ne hoid, RegionAbs.expandSymRef, RegionAbs.containsLoanShr] using hcl₀
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    rw [hΩ₁] at hB; exact ⟨B, hB, rfl, hcl_B⟩
  | true =>
    obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hA_h : A_h ∈ Ω.abs := List.mem_of_find?_eq_some hfA
    have hAid_h : A_h.absId = absId := by simpa [State.findAbs?] using List.find?_some hfA
    rw [hΩ₁, State.updateAbsVals, List.mem_map] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    by_cases he : B₀.absId = absId
    · have hBA : B₀ = A_h := abs_eq_of_nodup_absId habs_nodup hB₀ hA_h (he.trans hAid_h.symm)
      subst B₀
      simp only [hAid_h, beq_self_eq_true, ↓reduceIte] at hcl_B ⊢
      refine ⟨A_h, hA_h, hAid_h, ?_⟩
      simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hcl_B ⊢
      obtain ⟨z, hz, hzc⟩ := hcl_B
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
      by_cases hj : j = idx
      · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
        obtain ⟨_, h2, _, _⟩ := val_contains_or_of_lookup_update hvl hvu
        have := h2 ℓ₀ rfl; simp only [Val.containsLoanShr] at this
        exact ⟨v_r, List.mem_of_getElem? hidx, by rw [this, Bool.or_false] at hzc; exact hzc⟩
      · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
        exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hzc⟩
    · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hcl_B ⊢
      exact ⟨B₀, hB₀, rfl, hcl_B⟩

private theorem expandSymRef_abs_not_owner_no_loanShr {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (habs_nodup : (Ω.abs.map RegionAbs.absId).Nodup)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (hno_B : ∀ B₀ ∈ Ω.abs, B₀.containsLoanShr ℓ = Bool.false)
    {B' : RegionAbs}
    (hB' : B' ∈ (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).abs)
    (hcl' : B'.containsLoanShr ℓ = Bool.true) :
    B'.absId = ownerId := by
  dsimp only [State.expandSymRefProjs] at hB'
  rw [List.mem_map] at hB'
  obtain ⟨B, hB, rfl⟩ := hB'
  by_cases hoid : B.absId == ownerId
  · simpa [hoid, RegionAbs.expandSymRef] using beq_iff_eq.mp hoid
  · exfalso
    simp only [hoid, Bool.false_eq_true, ↓reduceIte, RegionAbs.expandSymRef, RegionAbs.containsLoanShr] at hcl'
    have hcl_B : B.containsLoanShr ℓ = Bool.true := hcl'
    cases hia : h.insideAbs with
    | false =>
      obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      rw [hΩ₁] at hB; rw [hno_B B hB] at hcl_B; cases hcl_B
    | true =>
      obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook hupd
      rw [hΩ₁, State.updateAbsVals, List.mem_map] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := hB
      by_cases hid : B₀.absId = absId
      · simp only [beq_iff_eq.mpr hid, ↓reduceIte, RegionAbs.containsLoanShr, List.any_eq_true] at hcl_B
        obtain ⟨z, hz, hzc⟩ := hcl_B
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
        have hA_h := List.mem_of_find?_eq_some hfA
        have hAid_h : A_h.absId = absId := by simpa [State.findAbs?] using List.find?_some hfA
        have hBA : B₀ = A_h := abs_eq_of_nodup_absId habs_nodup hB₀ hA_h (hid.trans hAid_h.symm)
        subst B₀
        by_cases hj : j = idx
        · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
          obtain ⟨_, h2, _, _⟩ := val_contains_or_of_lookup_update hvl hvu
          have := h2 ℓ rfl; simp only [Val.containsLoanShr] at this
          have hv_f : v_r.containsLoanShr ℓ = Bool.false :=
            Bool.eq_false_iff.mpr (List.any_eq_false.mp
              (by simpa [RegionAbs.containsLoanShr] using hno_B A_h hB₀) v_r (List.mem_of_getElem? hidx))
          rw [hv_f] at this; rw [this] at hzc; cases hzc
        · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
          have hz_f : z.containsLoanShr ℓ = Bool.false :=
            Bool.eq_false_iff.mpr (List.any_eq_false.mp
              (by simpa [RegionAbs.containsLoanShr] using hno_B A_h hB₀) z
              (List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩))
          rw [hz_f] at hzc; cases hzc
      · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hcl_B
        rw [hno_B B₀ hB₀] at hcl_B; cases hcl_B

private theorem expandSymRef_val_matches_shr {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {A_owner : RegionAbs}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {vars₀ vars₂ : DataEnv} {u_pl : LLBC.Val} {hv : DataVal} {ℓ_pl : LLBC.Loan}
    {r_sym : SymReal}
    (hwf_all : Ω.AllUniqueAbs) (hwf_uls : Ω.UniqueLoanShr)
    (hwf'_uls : (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).UniqueLoanShr)
    (huniq₁ : Ω₁.UniqueLoanShr) (hall₁ : Ω₁.AllUniqueAbs) (howner : Ω₁.findAbs? ownerId = some A_owner)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (hfreshLoan : Ω.FreshLoan ℓ) (hfresh₀ : Ω.FreshSym σ₀)
    (htop : tyHasTopRef τ₀ = Bool.false)
    (hσ_mem : σ ∈ stateValSymBs Ω) (hne₀_σ : σ₀ ≠ σ)
    (hls_eq : ∀ ℓ', ℓ' ≠ ℓ → ((Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ'))
    (hval : ∀ ℓ' v_shr, Ω.findSharedLoanVal? ℓ' = some v_shr →
      ∃ u_pl' hv_s, S ℓ' = some (u_pl', hv_s) ∧ u_pl'.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S vars₀ v_shr u_pl' hv_s S_sym)
    (hmatch_u : SymTyMatchesShr τ₀ u_pl hv) (hsz_u : u_pl.sizeof = τ₀.sizeof)
    (hρ₀_vars : vars₂.lookup? (.sym σ₀) = some hv)
    (hρ_σ : vars₀.lookup? (.sym σ) = some hv)
    (hρ_old_sym : ∀ σ', ¬Ω.FreshSym σ' → vars₂.lookup? (.sym σ') = vars₀.lookup? (.sym σ'))
    (hS_σ : S_sym σ = some r_sym) (hlv_eq : r_sym.lv = .borrowShr ℓ_pl)
    (hL'_self : L' ℓ = ℓ_pl) (hL'_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ')
    (hS'_self : S' ℓ = some (u_pl, hv)) (hS'_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ')
    (hS_sym'_self : S_sym' σ₀ = some (.shared u_pl []))
    (hS_sym'_ne : ∀ σ', σ' ≠ σ₀ → S_sym' σ' = S_sym σ') :
    let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
    ∀ ℓ' v_shr, Ω'.findSharedLoanVal? ℓ' = some v_shr →
      ∃ u_pl' hv_s, S' ℓ' = some (u_pl', hv_s) ∧ u_pl'.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L' S' vars₂ v_shr u_pl' hv_s S_sym' := by
  intro Ω' ℓ' v_shr hf'
  by_cases he : ℓ' = ℓ
  · subst he
    rw [State.findSharedLoanVal?_expandSymRefProjs_self hwf'_uls howner] at hf'
    cases hf'
    refine ⟨u_pl, hv, hS'_self, hmatch_u.hasNoLoanShr, ?_⟩
    cases hb : τ₀.hasBorrows <;> simp only [Val.mkSym, hb, ↓reduceIte, Bool.false_eq_true]
    · exact ⟨hρ₀_vars, hmatch_u.shrPlainValTy_of_hasBorrows_false hb, hsz_u⟩
    · refine ⟨[], hρ₀_vars, hS_sym'_self, hmatch_u, ?_, hsz_u⟩
      rw [symShrLeaves_nil_of_tyHasTopRef_false htop]; exact .nil
  · have hf₁ : Ω₁.findSharedLoanVal? ℓ' = some v_shr := by
      dsimp only [Ω'] at hf'; rwa [State.findSharedLoanVal?_expandSymRefProjs_ne hall₁ howner he] at hf'
    have hc_Ω : Ω.containsLoanShr ℓ' := (hls_eq ℓ' he).mp
      (State.containsLoanShr_of_findSharedLoanVal?_self hwf'_uls hf')
    obtain ⟨w, hfw⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hwf_uls ℓ') hc_Ω
    obtain ⟨w', hfw', hrel⟩ := State.findSharedLoanVal?_update_of_countZero
      hwf_all hwf_uls huniq₁ hlook hupd (fun _ => rfl) (fun _ => rfl) hfw
    rw [hf₁] at hfw'; cases hfw'
    obtain ⟨u_pl', hv_s, hSℓ, hnls_w, hvm⟩ := hval ℓ' w hfw
    have hL'_w : ∀ ℓ'', w.containsLoan ℓ'' = Bool.true → L ℓ'' = L' ℓ'' := fun ℓ'' hc => by
      have hne_ℓ : ℓ'' ≠ ℓ := fun heq => by
        subst heq; exact hfreshLoan (containsLoan_of_findSharedLoanVal? hfw (.inr hc))
      exact (hL'_ne ℓ'' hne_ℓ).symm
    have hS'_w : ∀ ℓ'', w.containsLoan ℓ'' = Bool.true → S ℓ'' = S' ℓ'' := fun ℓ'' hc => by
      have hne_ℓ : ℓ'' ≠ ℓ := fun heq => by
        subst heq; exact hfreshLoan (containsLoan_of_findSharedLoanVal? hfw (.inr hc))
      exact (hS'_ne ℓ'' hne_ℓ).symm
    have hS_sym_w : ∀ σ', w.containsSym σ' = Bool.true → S_sym σ' = S_sym' σ' := fun σ' hc => by
      have hne₀ : σ' ≠ σ₀ := fun heq =>
        state_not_freshSym_of_findSharedLoanVal? hwf_uls hfw σ' hc (heq ▸ hfresh₀)
      exact (hS_sym'_ne σ' hne₀).symm
    have hvm' : ValMatchesLLBCShr L' S' vars₂ w u_pl' hv_s S_sym' :=
      ValMatchesLLBCShr.congr_symCtx (fun σ' hc => hS_sym_w σ' (valContainsSym_of_valContainsSymB hc))
        (ValMatchesLLBCShr.congr_shrCtx hS'_w
          (ValMatchesLLBCShr.congr_loanMap hL'_w
            (ValMatchesLLBCShr.congr_env
              (fun σ' hc => (hρ_old_sym σ' (state_not_freshSym_of_findSharedLoanVal? hwf_uls hfw σ' hc)).symm)
              hvm)))
    refine ⟨u_pl', hv_s, by rw [hS'_ne ℓ' he]; exact hSℓ, hnls_w, ?_⟩
    rcases hrel with rfl | ⟨vh_w, hlk_w, hup_w⟩
    · exact hvm'
    · have hρ_σ' : vars₂.lookup? (.sym σ) = some hv :=
        (hρ_old_sym σ (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs hσ_mem))).trans hρ_σ
      have hS_σ_sh : ∃ shrOrig', S_sym' σ = some (.shared (.borrowShr ℓ_pl) shrOrig') := by
        obtain ⟨u_llbc_w, hu_w, hvm_u⟩ := valMatchesLLBCShr_lookup hlk_w hvm
        dsimp only [ValMatchesLLBCShr] at hvm_u
        rcases hvm_u with ⟨shr', _, hS', _, _, _⟩
        rw [hS_σ] at hS'; cases hS'
        dsimp only [SymReal.lv] at hlv_eq; subst hlv_eq
        exact ⟨shr', by rw [hS_sym'_ne σ hne₀_σ.symm, hS_σ]⟩
      obtain ⟨shrOrig', hS_σ'⟩ := hS_σ_sh
      exact ValMatchesLLBCShr.update_at_hole (fun {u_llbc_u hu_u} hvm_u => by
        have h_hu : hu_u = hv := by
          obtain ⟨_, hρ_u, _, _, _, _⟩ := hvm_u
          rw [hρ_σ'] at hρ_u; cases hρ_u; rfl
        subst h_hu
        exact ValMatchesLLBCShr.expandSymRef hρ_σ' hS_σ' hL'_self hS'_self hvm_u) hlk_w hup_w hvm'

private theorem reorg_expandSymRef_prep {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap}
    {Ω Ω₁ : State} {ρ : SemEnv Eff}
    {h : Hole} {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    {A_owner : RegionAbs}
    (hwf : ReorgWF Ω ρ)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hfresh₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (howner : Ω₁.findAbs? ownerId = some A_owner)
    (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true)
    (hσ_mem : σ ∈ stateValSymBs Ω)
    (hsy_τ : stateContainsSymWithTy Ω σ (.ref r τ₀))
    (hno_ℓ_env : ∀ id' u', Ω.get? id' = some u' → u'.containsLoan ℓ = Bool.false)
    (hno_ℓ_nbr_env : ∀ id' u', Ω.get? id' = some u' → u'.containsBorrowShrRes ℓ = Bool.false)
    (hno_ℓ_ls_env : ∀ id' u', Ω.get? id' = some u' → u'.containsLoanShr ℓ = Bool.false)
    (hall₁ : Ω₁.AllUniqueAbs)
    (hfracEnv_none : ∀ id' u', Ω.get? id' = some u' → fracsEnv id' ℓ = none)
    (hval : ∀ ℓ' v_shr, Ω.findSharedLoanVal? ℓ' = some v_shr →
      ∃ u_pl hv_s, S ℓ' = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) :
    ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ∗
      symRawShrBagOf γt S_sym (stateValSymBs Ω) ⊢
    ∃ (ℓ_pl : LLBC.Loan) (q : PosFrac) (u_pl : LLBC.Val) (hv : DataVal) (r_sym : SymReal)
        (fracsEnv' : Ident → FracMap),
      ⌜SymTyMatchesShr τ₀ u_pl hv ∧ u_pl.sizeof = τ₀.sizeof ∧
       DataValHasTy hv (eraseTyData τ₀) ∧
       ρ.vars.lookup? (.sym σ) = some hv ∧ S_sym σ = some r_sym ∧
       r_sym.lv = .borrowShr ℓ_pl ∧ r_sym.shrOrig = [(ℓ_pl, q, u_pl)] ∧
       (∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω₁.env fracsEnv' ℓ' = foldEnvFrac Ω.env fracsEnv ℓ') ∧
       (if h.insideAbs then foldEnvFrac Ω₁.env fracsEnv' ℓ = none
        else foldEnvFrac Ω₁.env fracsEnv' ℓ = some q.half.toShrFrac)⌝ ∗
      let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
      let S' : ShrCtx := S.put ℓ (some (u_pl, hv))
      let S_sym' : SymCtx := S_sym.put σ₀ (.shared u_pl [])
      let ρ₁ := ρ.setVar (.sym σ₀) hv
      let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
      iprop(optShrTok γt L' S' ℓ (some q.half.toShrFrac) ∗
        (if h.insideAbs then optShrTok γt L' S' ℓ (some q.half.toShrFrac) else iprop(emp)) ∗
        iprop(∀ (ρ₂ : SemEnv Eff), ⌜ρ₂.vars = ρ₁.vars⌝ -∗
          ([∗map] id' ↦ w' ∈ Ω₁.env, OwnIdEntry γt L' S' S_sym' ρ₂.vars uMap bMap fracsEnv' loanFracsEnv id' w') ∗
          symRawShrBagOf γt S_sym' (stateValSymBs Ω'))) := by
  let w_new := Val.borrowShr ℓ τ₀
  let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
  iintro ⟨Henv, Hsb⟩
  have hsb_erase : (stateValSymBs Ω).Perm (σ :: (stateValSymBs Ω).erase σ) :=
    List.perm_cons_erase hσ_mem
  have hsb_split_ent : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs Ω) ⊢
      (match S_sym σ with | some r => symRawShrTokBag γt r.shrOrig | none => iprop(False)) ∗
      symRawShrBagOf γt S_sym ((stateValSymBs Ω).erase σ) :=
    (symRawShrBagOf_perm hsb_erase).mp
  icases hsb_split_ent $$ Hsb with ⟨Hraw, Hsb_rem⟩
  have hperm_symBs : (stateValSymBs Ω').Perm (valAllSymBs (.mkSym σ₀ τ₀) ++ (stateValSymBs Ω).erase σ) := by
    have h_e := stateValSymBs_expandSymRefProjs hall₁ howner (ℓ := ℓ) (σ := σ) (σ₀ := σ₀) (r := r) (τ₀ := τ₀)
    have h_o : valAllSymBs (.symB σ (.ref r τ₀)) = [σ] := rfl
    have h_w : valAllSymBs (.borrowShr ℓ τ₀) = [] := rfl
    cases hia : h.insideAbs with
    | false =>
      obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      have h_s := stateValSymBs_set_perm_diff hget hvl hvu
      rw [h_w, h_o, List.append_nil, ← hΩ₁] at h_s
      rw [List.perm_iff_count]; intro s
      have hc_e := List.perm_iff_count.mp h_e s
      have hc_s := List.perm_iff_count.mp h_s s
      have hc_3 := List.perm_iff_count.mp hsb_erase s
      simp only [Ω', List.count_append, List.count_cons, List.count_nil] at hc_e hc_s hc_3 ⊢
      omega
    | true =>
      obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook hupd
      have h_s := stateValSymBs_updateAbsVals_perm_diff hwf.wf.allUniqueAbs hfA hidx hvl hvu
      rw [h_w, h_o, List.append_nil, ← hΩ₁] at h_s
      rw [List.perm_iff_count]; intro s
      have hc_e := List.perm_iff_count.mp h_e s
      have hc_s := List.perm_iff_count.mp h_s s
      have hc_3 := List.perm_iff_count.mp hsb_erase s
      simp only [Ω', List.count_append, List.count_cons, List.count_nil] at hc_e hc_s hc_3 ⊢
      omega
  have hS_old_erase : ∀ s ∈ (stateValSymBs Ω).erase σ,
      ∀ u_pl, (S_sym.put σ₀ (.shared u_pl [])) s = S_sym s := fun s hs u_pl => by
    have hne₀ : s ≠ σ₀ := fun he => hfresh₀ (he ▸ stateContainsSym_of_mem_stateValSymBs (List.mem_of_mem_erase hs))
    exact SymCtx.put_ne _ hne₀ _
  have mk_sb_new : ∀ u_pl, (emp : IProp GF) ⊢ symRawShrBagOf γt (S_sym.put σ₀ (.shared u_pl [])) (valAllSymBs (.mkSym σ₀ τ₀)) := by
    intro u_pl
    cases hb : τ₀.hasBorrows <;>
      simp only [Val.mkSym, hb, Bool.false_eq_true, ↓reduceIte, valAllSymBs, symRawShrBagOf, SymCtx.put_self]
    · exact .rfl
    · exact BI.sep_emp.mpr
  cases h_inShr : h.insideSharedValue with
  | false =>
    have hna : h.insideAbs = Bool.false := by
      cases hia : h.insideAbs
      · rfl
      · have := habsShr hia; rw [h_inShr] at this; cases this
    have hvh_ns : (holeToValHole h).insideSharedValue = Bool.false := by
      rw [holeToValHole_insideSharedValue]; exact h_inShr
    obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ :=
      id_lookup_update_of_insideAbs_false hna hlook hupd
    have hget_m : Iris.Std.get? Ω.env id₀ = some v_r := hget
    icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with
      ⟨Hid, Hrest⟩
    icases OwnIdEntry.open_raw $$ Hid with ⟨%v_llbc, %hv_r, %loc?, ⟨%hloc, %hvar, %hρ_r, %hno_r⟩, Hpt, Hvf, _⟩
    icases (OwnValLoanFrac.lookup_update_acc_sym hvl hvh_ns) $$ Hvf with
      ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_l, %hhl_l, %hfb_e, %hfl_e, _⟩, Hsub, Hclose_vf⟩
    icases OwnValLoanFrac.symB_S_sym $$ Hsub with ⟨⟨%shrOrig, %hρ_σ, %hS_σ⟩, Hsub⟩
    ihave Hraw' : symRawShrTokBag (GF := GF) γt shrOrig $$ [Hraw]
    · rw [hS_σ]; dsimp only [SymReal.shrOrig]; iexact Hraw
    ihave Hexp : iprop(∃ (ℓ_pl : LLBC.Loan) (q : PosFrac) (u_pl : LLBC.Val),
        ⌜u_llbc = .borrowShr ℓ_pl ∧ shrOrig = [(ℓ_pl, q, u_pl)] ∧
          SymTyMatchesShr τ₀ u_pl hu ∧ u_pl.sizeof = τ₀.sizeof ∧
          fb_u = FracMap.empty ∧ fl_u = FracMap.empty⌝ ∗
        let L' := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
        let S' := S.put ℓ (some (u_pl, hu))
        iprop(optShrTok γt L' S' ℓ (some q.half.toShrFrac) ∗
          OwnValLoanFrac γt L' S' ρ.vars (FracMap.single ℓ q.half.toShrFrac) FracMap.empty
            (.borrowShr ℓ τ₀) (.borrowShr ℓ_pl) hu S_sym)) $$ [Hsub Hraw']
    · iapply (OwnValLoanFrac.expandSymRef_with_raw (ℓ := ℓ) hS_σ)
      iframe Hsub Hraw'
    icases Hexp with ⟨%ℓ_pl, %q, %u_pl, ⟨%hu_eq, %hshr_eq, %hmatch_u, %hsz_u, %hfb_u, %hfl_u⟩, Htok_pool, Hbor_vf⟩
    subst hu_eq
    have hwt_hv : DataValHasTy hu (eraseTyData τ₀) := by
      obtain ⟨hv_wt, hget_wt, hty_wt⟩ := hwf.symWT σ (.ref r τ₀) hsy_τ
      have heq_hv : hv_wt = hu := by
        have : ρ.vars.lookup? (.sym σ) = some hv_wt := hget_wt
        rw [hρ_σ] at this; cases this; rfl
      subst heq_hv; simpa [eraseTyData] using hty_wt
    let fracsEnv' : Ident → FracMap := fun id' =>
      if id' == id₀ then FracMap.add (FracMap.single ℓ q.half.toShrFrac) (fracsEnv id₀) else fracsEnv id'
    have hfold_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω₁.env fracsEnv' ℓ' = foldEnvFrac Ω.env fracsEnv ℓ' := fun ℓ' hne => by
      have hfe : (fun id' => if id' == id₀ then fracsEnv' id₀ else fracsEnv' id') = fracsEnv' :=
        funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
      have hfe₀ : (fun id' => if id' == id₀ then fracsEnv id₀ else fracsEnv id') = fracsEnv :=
        funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
      have hsame_v : fracsEnv' id₀ ℓ' = fracsEnv id₀ ℓ' := by
        simp [fracsEnv', FracMap.add, FracMap.single, beq_false_of_ne hne, optQpAdd]
      have hother_id : ∀ id', id' ≠ id₀ → fracsEnv' id' = fracsEnv id' := fun id' hne_id => by
        funext ℓ''; dsimp only [fracsEnv']; rw [beq_false_of_ne hne_id]; rfl
      rw [hΩ₁]; dsimp only [State.set]
      have h1 := foldEnvFrac_set_of_some fracsEnv' (fracsEnv' id₀) hget (w := v_r')
      rw [hfe] at h1
      rw [h1, foldEnvFrac_delete fracsEnv hget]
      dsimp only [FracMap.add]
      have hdel : foldEnvFrac (Iris.Std.delete Ω.env id₀) fracsEnv' ℓ' =
          foldEnvFrac (Iris.Std.delete Ω.env id₀) fracsEnv ℓ' :=
        congrArg (fun m => m ℓ') (foldEnvFrac_congr_env fun id' w_del hg => by
          have hne_id : id' ≠ id₀ := fun he => by
            subst he
            change Iris.Std.get? (Iris.Std.delete Ω.env id') id' = some w_del at hg
            rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
            simp at hg
          exact hother_id id' hne_id)
      change optQpAdd (fracsEnv' id₀ ℓ') (foldEnvFrac (Iris.Std.delete Ω.env id₀) fracsEnv' ℓ') =
        optQpAdd (fracsEnv id₀ ℓ') (foldEnvFrac (Iris.Std.delete Ω.env id₀) fracsEnv ℓ')
      rw [hsame_v, hdel]
    have hfold_eq : foldEnvFrac Ω₁.env fracsEnv' ℓ = some q.half.toShrFrac := by
      have hget₁ : Ω₁.env.get? id₀ = some v_r' := by
        change Ω₁.get? id₀ = some v_r'; rw [hΩ₁]; exact State.set_self ..
      have hother₁ : ∀ id' w', id' ≠ id₀ → Ω₁.env.get? id' = some w' → fracsEnv' id' ℓ = none := by
        intro id' w' hne_id hg'
        change Ω₁.get? id' = some w' at hg'
        rw [hΩ₁, State.set_ne _ _ hne_id] at hg'
        simp only [fracsEnv', beq_false_of_ne hne_id, Bool.false_eq_true, ↓reduceIte]
        exact hfracEnv_none id' w' hg'
      rw [foldEnvFrac_eval_single fracsEnv' hget₁ hother₁]
      have hnone₀ := hfracEnv_none id₀ v_r hget
      simp [fracsEnv', FracMap.add, FracMap.single, hnone₀, optQpAdd]
    iexists ℓ_pl, q, u_pl, hu, (.owned (.borrowShr ℓ_pl) shrOrig), fracsEnv'
    isplitl []
    · ipureintro; refine ⟨hmatch_u, hsz_u, hwt_hv, hρ_σ, hS_σ, rfl, hshr_eq, hfold_ne, ?_⟩
      simp [hna, hfold_eq]
    isplitl [Htok_pool]; · iexact Htok_pool
    isplitl []; · simp [hna]; ipureintro; trivial
    iintro %ρ₂ %hρ₂_vars
    let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
    let S' : ShrCtx := S.put ℓ (some (u_pl, hu))
    let S_sym' : SymCtx := S_sym.put σ₀ (.shared u_pl [])
    have hL'_old_id : ∀ ℓ', v_r.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun ℓ' hc => by
      have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id₀ v_r hget] at hc; cases hc
      dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
    have hS'_old_id : ∀ ℓ', v_r.containsLoan ℓ' = Bool.true → S' ℓ' = S ℓ' := fun ℓ' hc => by
      have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id₀ v_r hget] at hc; cases hc
      exact ShrCtx.put_ne _ _ hne_ℓ
    have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
        ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
      have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
      rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀]
    have hS_id_sym : ∀ σ', v_r.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' := fun σ' hc => by
      have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
      exact SymCtx.put_ne _ hne₀ _
    ihave Hbor_vf' : OwnValLoanFrac γt L' S' ρ₂.vars (FracMap.single ℓ q.half.toShrFrac) FracMap.empty
        (.borrowShr ℓ τ₀) (.borrowShr ℓ_pl) hu S_sym' $$ [Hbor_vf]
    · refine (OwnValLoanFrac.congr_symCtx (S_sym₁ := S_sym') fun _ hc => by
        simp [Val.containsSym] at hc).trans ?_
      exact OwnValLoanFrac.congr_env fun _ hc => by simp [Val.containsSym] at hc
    icases Hclose_vf $$ %L' %S' %ρ₂.vars %S_sym' %w_new %(.borrowShr ℓ_pl) %hu
        %(FracMap.single ℓ q.half.toShrFrac) %FracMap.empty %v_r'
        %⟨hvu, hL'_old_id, hS'_old_id, hρ_id_vars, hS_id_sym⟩ Hbor_vf' with
      ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hvf'⟩
    have hv'_eq : hv' = hv_r := (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h) hhl_l).symm.trans hh_upd')).symm
    subst hv'
    rw [LLBC.Val.update_self_of_lookup hvl_l] at hv_upd'; injection hv_upd' with hveq; subst hveq
    have hfb_id : FracMap.add (FracMap.single ℓ q.half.toShrFrac) fb_ctx = fracsEnv' id₀ := by
      have : fracsEnv id₀ = fb_ctx := by rw [hfb_e, hfb_u, FracMap.empty_add]
      simp [fracsEnv', this]
    have hfl_id : FracMap.add FracMap.empty fl_ctx = loanFracsEnv id₀ := by rw [hfl_e, hfl_u, FracMap.empty_add]
    ihave Hvf'' : OwnValLoanFrac γt L' S' ρ₂.vars (fracsEnv' id₀) (loanFracsEnv id₀) v_r' v_llbc hv_r S_sym' $$ [Hvf']
    · rw [← hfb_id, ← hfl_id]; iexact Hvf'
    ihave Hid' : OwnIdEntry (GF := GF) γt L' S' S_sym' ρ₂.vars uMap bMap fracsEnv' loanFracsEnv id₀ v_r' $$ [Hpt Hvf'']
    · iapply (OwnIdEntry_equiv id₀ v_r').mpr
      iexists v_llbc, hv_r
      isplitl []
      · ipureintro
        refine ⟨hloc ▸ hvar, fun hn => False.elim (by
          have hnv := valHasNoBorrowMutAndLoans_of_lookup (hno_r (hloc ▸ hn)) hvl
          simp [valHasNoBorrowMutAndLoans] at hnv), fun _ => ?_⟩
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hρ_r (Val.isBot_false_of_lookup_ne_bot hvl rfl)]
      · isplitl [Hpt]
        · rw [hloc]; iexact Hpt
        · iexact Hvf''
    ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
        OwnIdEntry (GF := GF) γt L' S' S_sym' ρ₂.vars uMap bMap fracsEnv' loanFracsEnv id' w') $$ [Hrest]
    · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
        by_cases hne_id : id' = id₀
        · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
        · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
          have hg' : Ω id' = some w' := by
            show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
          have hfe_ne : fracsEnv id' = fracsEnv' id' := by
            dsimp only [fracsEnv']; rw [beq_false_of_ne hne_id]; rfl
          exact OwnIdEntry.congr_all hfe_ne.symm
            (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
            (fun σ' hc => by
              have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
              rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀])
            (fun σ' hc => by
              have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
              exact SymCtx.put_ne _ hne₀ _)
            (fun ℓ' hc => by
              have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id' w' hg'] at hc; cases hc
              dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl)
            (fun ℓ' hc => by
              have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id' w' hg'] at hc; cases hc
              exact ShrCtx.put_ne _ _ hne_ℓ)) $$ Hrest
    isplitl [Hid' Hrest']
    · rw [hΩ₁]; dsimp only [State.set]
      iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2
      isplitl [Hid']; · iexact Hid'
      · iexact Hrest'
    · iapply (symRawShrBagOf_perm hperm_symBs.symm)
      iapply (symRawShrBagOf_append _ _).mpr
      isplitl []
      · iapply (mk_sb_new u_pl); ipureintro; trivial
      · iapply (symRawShrBagOf_congr_symCtx (γt := γt) fun s hs => hS_old_erase s hs u_pl)
        iexact Hsb_rem
  | true =>
    obtain ⟨ℓ_shr, w₀, vh_w, hfind_w, hlk_w⟩ :=
      State.exists_findSharedLoanVal?_of_lookup hwf.wf.allUniqueAbs hwf.uniqueLoanShr hlook h_inShr
    obtain ⟨u_pl_w, hv_s, hSℓ, hnls_w, hvm⟩ := hval ℓ_shr w₀ hfind_w
    obtain ⟨u_llbc, hu, hvm_u⟩ := valMatchesLLBCShr_lookup hlk_w hvm
    dsimp only [ValMatchesLLBCShr] at hvm_u
    rcases hvm_u with ⟨shrOrig, hρ_σ, hS_σ, hm_u, htok_u, _⟩
    cases hm_u with | @ref _ _ ℓ_pl _ _ =>
    simp only [symShrLeaves] at htok_u
    have hshr_ex : ∃ q u_pl, shrOrig = [(ℓ_pl, q, u_pl)] ∧ SymTyMatchesShr τ₀ u_pl hu ∧ u_pl.sizeof = τ₀.sizeof := by
      cases shrOrig with
      | nil => cases htok_u
      | cons p rest =>
        cases rest with
        | cons _ _ => cases htok_u with | cons _ hrest => cases hrest
        | nil =>
          cases htok_u with | cons hhd _ =>
          rcases hhd with ⟨rfl, hm, hsz⟩
          exact ⟨p.2.1, p.2.2, rfl, hm, hsz⟩
    obtain ⟨q, u_pl, hshr_eq, hmatch_u, hsz_u⟩ := hshr_ex
    have hwt_hv : DataValHasTy hu (eraseTyData τ₀) := by
      obtain ⟨hv_wt, hget_wt, hty_wt⟩ := hwf.symWT σ (.ref r τ₀) hsy_τ
      have heq_hv : hv_wt = hu := by
        have : ρ.vars.lookup? (.sym σ) = some hv_wt := hget_wt
        rw [hρ_σ] at this; cases this; rfl
      subst heq_hv; simpa [eraseTyData] using hty_wt
    ihave Hraw' : symRawShrTokBag (GF := GF) γt [(ℓ_pl, q, u_pl)] $$ [Hraw]
    · rw [hS_σ]; dsimp only [SymReal.shrOrig]; rw [hshr_eq]; iexact Hraw
    dsimp only [symRawShrTokBag, symRawShrTok]
    icases Hraw' with ⟨⟨%a_pl, Htok_s, #Haddr⟩, _⟩
    icases (shrLoanTokFrac_half (GF := GF)).mp $$ Htok_s with ⟨Htok_1, Htok_2⟩
    have hhalf : q.toShrFrac.half = q.half.toShrFrac := Subtype.ext rfl
    ihave Htok_1' : shrLoanTokFrac (GF := GF) γt ℓ_pl q.half.toShrFrac u_pl $$ [Htok_1]
    · rw [← hhalf]; iexact Htok_1
    ihave Htok_2' : shrLoanTokFrac (GF := GF) γt ℓ_pl q.half.toShrFrac u_pl $$ [Htok_2]
    · rw [← hhalf]; iexact Htok_2
    let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
    let S' : ShrCtx := S.put ℓ (some (u_pl, hu))
    let S_sym' : SymCtx := S_sym.put σ₀ (.shared u_pl [])
    have hL'_self : L' ℓ = ℓ_pl := by simp [L']
    have hS'_self : S' ℓ = some (u_pl, hu) := ShrCtx.put_self _ _ _
    ihave Htok_pool : optShrTok (GF := GF) γt L' S' ℓ (some q.half.toShrFrac) $$ [Htok_1']
    · dsimp only [optShrTok]
      iexists a_pl, u_pl, hu
      rw [hL'_self]; iframe Htok_1' Haddr; ipureintro; exact hS'_self
    cases hia : h.insideAbs with
    | false =>
      obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ :=
        id_lookup_update_of_insideAbs_false hia hlook hupd
      have hget_m : Iris.Std.get? Ω.env id₀ = some v_r := hget
      let fracsEnv' : Ident → FracMap := fun id' =>
        if id' == id₀ then FracMap.add (FracMap.single ℓ q.half.toShrFrac) (fracsEnv id₀) else fracsEnv id'
      have hfold_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω₁.env fracsEnv' ℓ' = foldEnvFrac Ω.env fracsEnv ℓ' := fun ℓ' hne => by
        have hfe : (fun id' => if id' == id₀ then fracsEnv' id₀ else fracsEnv' id') = fracsEnv' :=
          funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
        have hfe₀ : (fun id' => if id' == id₀ then fracsEnv id₀ else fracsEnv id') = fracsEnv :=
          funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
        have hsame_v : fracsEnv' id₀ ℓ' = fracsEnv id₀ ℓ' := by
          simp [fracsEnv', FracMap.add, FracMap.single, beq_false_of_ne hne, optQpAdd]
        have hother_id : ∀ id', id' ≠ id₀ → fracsEnv' id' = fracsEnv id' := fun id' hne_id => by
          funext ℓ''; dsimp only [fracsEnv']; rw [beq_false_of_ne hne_id]; rfl
        rw [hΩ₁]; dsimp only [State.set]
        have h1 := foldEnvFrac_set_of_some fracsEnv' (fracsEnv' id₀) hget (w := v_r')
        rw [hfe] at h1
        rw [h1, foldEnvFrac_delete fracsEnv hget]
        dsimp only [FracMap.add]
        have hdel : foldEnvFrac (Iris.Std.delete Ω.env id₀) fracsEnv' ℓ' =
            foldEnvFrac (Iris.Std.delete Ω.env id₀) fracsEnv ℓ' :=
          congrArg (fun m => m ℓ') (foldEnvFrac_congr_env fun id' w_del hg => by
            have hne_id : id' ≠ id₀ := fun he => by
              subst he
              change Iris.Std.get? (Iris.Std.delete Ω.env id') id' = some w_del at hg
              rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
              simp at hg
            exact hother_id id' hne_id)
        change optQpAdd (fracsEnv' id₀ ℓ') (foldEnvFrac (Iris.Std.delete Ω.env id₀) fracsEnv' ℓ') =
          optQpAdd (fracsEnv id₀ ℓ') (foldEnvFrac (Iris.Std.delete Ω.env id₀) fracsEnv ℓ')
        rw [hsame_v, hdel]
      have hfold_eq : foldEnvFrac Ω₁.env fracsEnv' ℓ = some q.half.toShrFrac := by
        have hget₁ : Ω₁.env.get? id₀ = some v_r' := by
          change Ω₁.get? id₀ = some v_r'; rw [hΩ₁]; exact State.set_self ..
        have hother₁ : ∀ id' w', id' ≠ id₀ → Ω₁.env.get? id' = some w' → fracsEnv' id' ℓ = none := by
          intro id' w' hne_id hg'
          change Ω₁.get? id' = some w' at hg'
          rw [hΩ₁, State.set_ne _ _ hne_id] at hg'
          simp only [fracsEnv', beq_false_of_ne hne_id, Bool.false_eq_true, ↓reduceIte]
          exact hfracEnv_none id' w' hg'
        rw [foldEnvFrac_eval_single fracsEnv' hget₁ hother₁]
        have hnone₀ := hfracEnv_none id₀ v_r hget
        simp [fracsEnv', FracMap.add, FracMap.single, hnone₀, optQpAdd]
      iexists ℓ_pl, q, u_pl, hu, (.shared (.borrowShr ℓ_pl) shrOrig), fracsEnv'
      isplitl []
      · ipureintro; refine ⟨hmatch_u, hsz_u, hwt_hv, hρ_σ, hS_σ, rfl, hshr_eq, hfold_ne, ?_⟩
        simp [hfold_eq]
      isplitl [Htok_pool]; · iexact Htok_pool
      isplitl []; · simp; ipureintro; trivial
      iintro %ρ₂ %hρ₂_vars
      have hvh_s : (holeToValHole h).insideSharedValue = Bool.true := by
        rw [holeToValHole_insideSharedValue]; exact h_inShr
      have hL'_old_id : ∀ ℓ', v_r.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun ℓ' hc => by
        have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id₀ v_r hget] at hc; cases hc
        dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
      have hS'_old_id : ∀ ℓ', v_r.containsLoanShr ℓ' = Bool.true ∨ valContainsBorrowShrRes ℓ' v_r = Bool.true →
          S' ℓ' = S ℓ' := fun ℓ' hc => by
        have hne_ℓ : ℓ' ≠ ℓ := fun he => by
          subst he
          rcases hc with hc | hc
          · rw [hno_ℓ_ls_env id₀ v_r hget] at hc; cases hc
          · rw [valContainsBorrowShrRes_eq_containsBorrowShrRes, hno_ℓ_nbr_env id₀ v_r hget] at hc; cases hc
        exact ShrCtx.put_ne _ _ hne_ℓ
      have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
          ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
        have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀]
      have hS_id_sym : ∀ σ', v_r.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' := fun σ' hc => by
        have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
        exact SymCtx.put_ne _ hne₀ _
      have hρ_top : v_r.isBot = Bool.false → ρ₂.vars.lookup? (identKey id₀) = ρ.vars.lookup? (identKey id₀) := fun _ => by
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set]
      have hid_eq : fracsEnv' id₀ = (if id₀ == id₀ then FracMap.add (FracMap.single ℓ q.half.toShrFrac) (fracsEnv id₀) else fracsEnv id₀) := by
        simp [fracsEnv']
      icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with
        ⟨Hid, Hrest⟩
      ihave Hid' : OwnIdEntry (GF := GF) γt L' S' S_sym' ρ₂.vars uMap bMap fracsEnv' loanFracsEnv id₀ v_r' $$ [Hid Htok_2']
      · iapply (OwnIdEntry.congr_frac (fracs := fun id' =>
            if id' == id₀ then FracMap.add (FracMap.single ℓ q.half.toShrFrac) (fracsEnv id₀) else fracsEnv id')
          hid_eq rfl)
        iapply (OwnIdEntry.update_at_shared_hole
          (P_tok := iprop(shrLoanTokFrac γt ℓ_pl q.half.toShrFrac u_pl ∗ (ℓ_pl ↦addr a_pl)))
          (f_w := FracMap.single ℓ q.half.toShrFrac)
          (huw := fun {q_amb a f_b f_l u_llbc_p hu_p} => by
            iintro ⟨Hsh, Htok⟩
            have Hsh_rho : OwnShrPayload (GF := GF) γt L S ρ.vars q_amb a f_b f_l (.symB σ (.ref r τ₀)) u_llbc_p hu_p S_sym ⊢
                ⌜hu_p = hu⌝ ∗ OwnShrPayload γt L S ρ.vars q_amb a f_b f_l (.symB σ (.ref r τ₀)) u_llbc_p hu S_sym := by
              dsimp only [OwnShrPayload]
              iintro ⟨%shr', ⟨%hρ_p, %hp2⟩, Hcells⟩
              have heq_p : hu_p = hu := by rw [hρ_σ] at hρ_p; cases hρ_p; rfl
              subst heq_p
              isplitl []; · ipureintro; rfl
              · iexists shr'; isplitl []; · ipureintro; exact ⟨hρ_p, hp2⟩
                · iexact Hcells
            icases Hsh_rho $$ Hsh with ⟨%heq_p, Hsh⟩
            subst heq_p
            iapply (OwnShrPayload.expandSymRef (L' := L') (S' := S') (S_sym' := S_sym') (ρ' := ρ₂.vars)
              (ℓ_pl := ℓ_pl) (q_bor := q.half) (u_pl := u_pl) (a_pl := a_pl)
              hS_σ hL'_self hS'_self)
            iframe Hsh Htok)
          hvl hvu hvh_s ((val_isBot_false_of_update_ne_bot hvu rfl).trans (Val.isBot_false_of_lookup_ne_bot hvl rfl).symm)
          (fun hn => False.elim (by
            have hnv := valHasNoBorrowMutAndLoans_of_lookup hn hvl
            simp [valHasNoBorrowMutAndLoans] at hnv))
          hρ_top hL'_old_id hS'_old_id hρ_id_vars hS_id_sym)
        isplitl [Hid]; · iexact Hid
        · iframe Htok_2' Haddr
      ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
          OwnIdEntry (GF := GF) γt L' S' S_sym' ρ₂.vars uMap bMap fracsEnv' loanFracsEnv id' w') $$ [Hrest]
      · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
          by_cases hne_id : id' = id₀
          · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
          · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
            have hg' : Ω id' = some w' := by
              show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
            have hfe_ne : fracsEnv id' = fracsEnv' id' := by
              dsimp only [fracsEnv']; rw [beq_false_of_ne hne_id]; rfl
            exact OwnIdEntry.congr_all hfe_ne.symm
              (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
              (fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀])
              (fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                exact SymCtx.put_ne _ hne₀ _)
              (fun ℓ' hc => by
                have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id' w' hg'] at hc; cases hc
                dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl)
              (fun ℓ' hc => by
                have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id' w' hg'] at hc; cases hc
                exact ShrCtx.put_ne _ _ hne_ℓ)) $$ Hrest
      isplitl [Hid' Hrest']
      · rw [hΩ₁]; dsimp only [State.set]
        iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2
        isplitl [Hid']; · iexact Hid'
        · iexact Hrest'
      · iapply (symRawShrBagOf_perm hperm_symBs.symm)
        iapply (symRawShrBagOf_append _ _).mpr
        isplitl []
        · iapply (mk_sb_new u_pl); ipureintro; trivial
        · iapply (symRawShrBagOf_congr_symCtx (γt := γt) fun s hs => hS_old_erase s hs u_pl)
          iexact Hsb_rem
    | true =>
      obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook hupd
      have henv_eq₁ : Ω₁.env = Ω.env := by rw [hΩ₁]; rfl
      have hfold_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω₁.env fracsEnv ℓ' = foldEnvFrac Ω.env fracsEnv ℓ' := fun _ _ => by
        rw [henv_eq₁]
      have hfold_none : foldEnvFrac Ω₁.env fracsEnv ℓ = none := by
        rw [henv_eq₁]
        exact foldEnvFrac_eval_none hfracEnv_none
      ihave Htok_abs : optShrTok (GF := GF) γt L' S' ℓ (some q.half.toShrFrac) $$ [Htok_2']
      · dsimp only [optShrTok]
        iexists a_pl, u_pl, hu
        rw [hL'_self]; iframe Htok_2' Haddr; ipureintro; exact hS'_self
      iexists ℓ_pl, q, u_pl, hu, (.shared (.borrowShr ℓ_pl) shrOrig), fracsEnv
      isplitl []
      · ipureintro; refine ⟨hmatch_u, hsz_u, hwt_hv, hρ_σ, hS_σ, rfl, hshr_eq, hfold_ne, ?_⟩
        simp [hfold_none]
      isplitl [Htok_pool]; · iexact Htok_pool
      isplitl [Htok_abs]; · simp only [↓reduceIte]; iexact Htok_abs
      iintro %ρ₂ %hρ₂_vars
      isplitl [Henv]
      · rw [henv_eq₁]
        iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
          have hg' : Ω id' = some w' := hg
          exact OwnIdEntry.congr_all rfl
            (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
            (fun σ' hc => by
              have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
              rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀])
            (fun σ' hc => by
              have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
              exact SymCtx.put_ne _ hne₀ _)
            (fun ℓ' hc => by
              have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id' w' hg'] at hc; cases hc
              simp [beq_false_of_ne hne_ℓ])
            (fun ℓ' hc => by
              have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id' w' hg'] at hc; cases hc
              exact ShrCtx.put_ne _ _ hne_ℓ)) $$ Henv
      · iapply (symRawShrBagOf_perm hperm_symBs.symm)
        iapply (symRawShrBagOf_append _ _).mpr
        isplitl []
        · iapply (mk_sb_new u_pl); ipureintro; trivial
        · iapply (symRawShrBagOf_congr_symCtx (γt := γt) fun s hs => hS_old_erase s hs u_pl)
          iexact Hsb_rem

private theorem reorg_expandSymRef_abs_false {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {fracsReq fracsOut : AbsId → FracMap}
    {Ω Ω₁ : State} {ρ ρ₂ : SemEnv Eff}
    {h : Hole} {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    {A_owner : RegionAbs} {pre suf : List AbsProj} {ρ_p : RegionVar} {τ₀' : Ty} {R_own : List RegionVar}
    {ℓ_pl : LLBC.Loan} {q : PosFrac} {u_pl : LLBC.Val} {hv : DataVal} {r_sym : SymReal}
    (hia : h.insideAbs = Bool.false)
    (hwf : ReorgWF Ω ρ)
    (hwf' : ReorgWF (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀) ρ₂)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (hσ_mem : σ ∈ stateValSymBs Ω)
    (hsymB_τ : StateSymBType Ω σ (.ref r τ₀))
    (hgb_τ₀ : ∀ τ' R', EqUpToRegions τ' τ₀ → giveBackDataTy? R' τ' = none)
    (hno_ℓ_abs : ∀ B ∈ Ω.abs, B.containsLoan ℓ = Bool.false)
    (hA_own_mem₁ : A_owner ∈ Ω₁.abs) (hAid : A_owner.absId = ownerId)
    (habs_nodup : (Ω.abs.map RegionAbs.absId).Nodup)
    (hbacks : ∀ B ∈ Ω.abs, (ρ.getBack B.absId).isSome = Bool.true)
    (hfracOut_none : ∀ B ∈ Ω.abs, fracsOut B.absId ℓ = none)
    (hq_req_none : ∀ B ∈ Ω.abs, fracsReq B.absId ℓ = none)
    (hS_σ : S_sym σ = some r_sym) (hlv_eq : r_sym.lv = .borrowShr ℓ_pl)
    (hshr_eq : r_sym.shrOrig = [(ℓ_pl, q, u_pl)])
    (hρ₂_back : ∀ B ∈ Ω.abs, ρ₂.getBack B.absId =
      if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
      then match ρ.getBack B.absId with
        | some backB => some (wrapBackExpandRef σ σ₀ r τ₀ B backB)
        | none => none
      else ρ.getBack B.absId)
    (hS_other_abs : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, p.symId ≠ σ →
      (S_sym.put σ₀ (.shared u_pl [])) p.symId = S_sym p.symId)
    (hprojs_own : A_owner.projs = pre ++ [.projLoans σ (.ref ρ_p τ₀') R_own] ++ suf)
    (hmem_ρp : R_own.contains ρ_p = Bool.true) (heq_τ₀' : EqUpToRegions τ₀' τ₀)
    (hno_other_own : ∀ p ∈ pre ++ suf, p.isProjLoans = Bool.true → p.symId = σ →
      ∃ ρ₁ τ₁ R₁, p = .projLoans σ (.ref ρ₁ τ₁) R₁ ∧ R₁.contains ρ₁ = Bool.false ∧ EqUpToRegions τ₁ τ₀)
    (hhasOwn : (A_owner.projs.any fun p => p.isProjLoans && (p.symId == σ) && (r ∈ p.regions)) = Bool.true)
    (hmap_ids : (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId)
    (hpsi_rel_nonOwner : ∀ {B : RegionAbs}, B ∈ Ω₁.abs → B.absId ≠ ownerId →
      (∀ p ∈ B.projs, p.symId ≠ σ → (S_sym.put σ₀ (.shared u_pl [])) p.symId = S_sym p.symId) →
      ∀ projShrHeld : IProp GF,
        absProjShrInputs (GF := GF) γt (S_sym.put σ₀ (.shared u_pl [])) (B.expandSymRef σ σ₀ r τ₀).projs ∗ projShrHeld ⊢
          absProjShrInputs γt S_sym B.projs ∗ projShrHeld) :
    let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
    let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
    let S' : ShrCtx := S.put ℓ (some (u_pl, hv))
    let S_sym' : SymCtx := S_sym.put σ₀ (.shared u_pl [])
    let fracsReq' : AbsId → FracMap := fun aid =>
      if aid == ownerId then (fun ℓ' => if ℓ' == ℓ then some q.toShrFrac else fracsReq aid ℓ') else fracsReq aid
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut Ω.abs ⊢
      ∃ (fracsOut' : AbsId → FracMap),
        ⌜(∀ ℓ', ℓ' ≠ ℓ → foldAbsFrac Ω'.abs fracsOut' ℓ' = foldAbsFrac Ω.abs fracsOut ℓ') ∧
         foldAbsFrac Ω'.abs fracsOut' ℓ = none⌝ ∗
        OwnAbsList (GF := GF) γt M L' S' S_sym' ρ₂ fracsReq' fracsOut' Ω'.abs := by
  intro Ω' L' S' S_sym' fracsReq'
  iintro Habs
  have hfold_ne : ∀ ℓ', ℓ' ≠ ℓ → foldAbsFrac Ω'.abs fracsOut ℓ' = foldAbsFrac Ω.abs fracsOut ℓ' := fun ℓ' _ =>
    congrArg (fun m => m ℓ') (foldAbsFrac_congr_absId hmap_ids fun _ _ => rfl)
  have hfold_none : foldAbsFrac Ω'.abs fracsOut ℓ = none := by
    rw [congrArg (fun m => m ℓ) (foldAbsFrac_congr_absId hmap_ids fun _ _ => rfl)]
    exact foldAbsFrac_eval_none hfracOut_none
  obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
  iexists fracsOut
  isplitl []
  · ipureintro; exact ⟨hfold_ne, hfold_none⟩
  · dsimp only [Ω', State.expandSymRefProjs]
    rw [hΩ₁]; dsimp only [State.set]
    let f_abs : RegionAbs → RegionAbs := fun B =>
      let B' := B.expandSymRef σ σ₀ r τ₀
      if B.absId == ownerId then { B' with vals := B'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else B'
    have hf_abs_id : ∀ B : RegionAbs, (f_abs B).absId = B.absId := fun B => by
      dsimp only [f_abs, RegionAbs.expandSymRef]; split <;> rfl
    have h_abs_mono : ∀ {idx : Nat} {B : RegionAbs}, Ω.abs[idx]? = some B →
        OwnAbsEntry (GF := GF) γt M L S S_sym ρ (fracsReq B.absId) (fracsOut B.absId) B ⊢
          OwnAbsEntry γt M L' S' S_sym' ρ₂ (fracsReq' (f_abs B).absId) (fracsOut (f_abs B).absId) (f_abs B) := by
      intro idx B hgetB
      have hB := List.mem_of_getElem? hgetB
      have hB₁ : B ∈ Ω₁.abs := by rw [hΩ₁]; exact hB
      rw [hf_abs_id B]
      have hno_pb : ∀ τ' R_p, AbsProj.projBorrows σ τ' R_p ∈ B.projs → False := fun τ' R_p hp =>
        hwf.projWF.noProjBorrowsInValSymBs B hB σ τ' R_p hp hσ_mem
      have hS_other := hS_other_abs B hB
      have hL_old : ∀ ℓ', B.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun ℓ' hc => by
        have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_abs B hB] at hc; cases hc
        dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
      have hS_old : ∀ ℓ', B.containsLoan ℓ' = Bool.true → S' ℓ' = S ℓ' := fun ℓ' hc => by
        have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_abs B hB] at hc; cases hc
        exact ShrCtx.put_ne _ _ hne_ℓ
      by_cases hoid : B.absId = ownerId
      · have hBA : B = A_owner := abs_eq_of_nodup_absId habs_nodup hB (by rw [hΩ₁] at hA_own_mem₁; exact hA_own_mem₁) (hoid.trans hAid.symm)
        subst B
        have hfeq : f_abs A_owner = { A_owner.expandSymRef σ σ₀ r τ₀ with vals := A_owner.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } := by
          dsimp only [f_abs]; simp [hAid, RegionAbs.expandSymRef]
        have hreq_eq : fracsReq' A_owner.absId = fun ℓ' => if ℓ' == ℓ then some q.toShrFrac else fracsReq A_owner.absId ℓ' := by
          funext ℓ'; simp [fracsReq', hAid]
        have hA' : f_abs A_owner ∈ Ω'.abs := by
          dsimp only [Ω', State.expandSymRefProjs, f_abs]
          rw [hΩ₁]; exact List.mem_map.mpr ⟨A_owner, hB, rfl⟩
        obtain ⟨backA, hbk⟩ := Option.isSome_iff_exists.mp (hbacks A_owner hB)
        have hany : A_owner.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true := by
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hhasOwn ⊢
          obtain ⟨p, hp, h1, _⟩ := hhasOwn
          exact ⟨p, hp, h1⟩
        have hbk' : ρ₂.getBack A_owner.absId = some (wrapBackExpandRef σ σ₀ r τ₀ A_owner backA) := by
          have hb2 := hρ₂_back A_owner hB; simp only [hany, ↓reduceIte, hbk] at hb2; exact hb2
        rw [hfeq, hreq_eq]
        exact OwnAbsEntry.expandSymRef_owner_any (by simp [L']) (ShrCtx.put_self _ _ _) hL_old hS_old hS_σ hlv_eq hshr_eq
          hprojs_own hmem_ρp hno_other_own heq_τ₀' hno_pb hS_other hgb_τ₀
          (by simpa [hfeq] using hwf'.projWF.inSlotNodup _ hA') (hq_req_none A_owner hB) hbk hbk'
      · have hfeq : f_abs B = B.expandSymRef σ σ₀ r τ₀ := by
          dsimp only [f_abs]; simp [beq_false_of_ne hoid]
        have hreq_eq : fracsReq' B.absId = fracsReq B.absId := by
          simp only [fracsReq', beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte]
        rw [hfeq, hreq_eq]
        by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
        · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
          have hbk' : ρ₂.getBack B.absId = some (wrapBackExpandRef σ σ₀ r τ₀ B backB) := by
            have hb2 := hρ₂_back B hB; simp only [hany, ↓reduceIte, hbk] at hb2; exact hb2
          have hB' : B.expandSymRef σ σ₀ r τ₀ ∈ Ω'.abs := by
            dsimp only [Ω', State.expandSymRefProjs]
            rw [hΩ₁]; exact List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hoid]⟩
          exact ((OwnAbsEntry.congr_loanMap hL_old).trans (OwnAbsEntry.congr_shrCtx hS_old)).trans
            (OwnAbsEntry.expandSymRef hno_pb hS_other
              (fun τ' R_p hp => hwf.projWF.projLoansEqUpToRegions B hB σ (.ref r τ₀) hsymB_τ τ' R_p hp)
              (hwf'.projWF.inSlotNodup _ hB') hgb_τ₀ (hpsi_rel_nonOwner hB₁ hoid hS_other) hbk hbk')
        · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
            Bool.eq_false_iff.mpr hany
          rw [RegionAbs.expandSymRef_eq_self_of_no_projLoans B σ σ₀ r τ₀ hany_f]
          have hbk_eq : ρ₂.getBack B.absId = ρ.getBack B.absId := by
            have hb2 := hρ₂_back B hB; simp only [hany_f, Bool.false_eq_true, ↓reduceIte] at hb2; exact hb2
          exact ((OwnAbsEntry.congr_env hbk_eq).trans ((OwnAbsEntry.congr_loanMap hL_old).trans
            (OwnAbsEntry.congr_shrCtx hS_old))).trans (OwnAbsEntry.congr_symCtx fun σ' hc => by
            simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
            obtain ⟨p, hp, hps⟩ := hc
            have hps_id : p.symId = σ' := by cases p <;> simp_all [AbsProj.symId, AbsProj.containsSym]
            subst hps_id
            have hne_σ : p.symId ≠ σ := fun he => by
              cases p with
              | projLoans s t r' =>
                simp only [AbsProj.symId] at he
                have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
                simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
              | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.containsSym] at hps
            exact hS_other p hp hne_σ)
    dsimp only [OwnAbsList]
    have h_map_eq : (Ω.abs.map fun A =>
        let A' := A.expandSymRef σ σ₀ r τ₀
        if A.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else A') =
        Ω.abs.map f_abs := rfl
    rw [h_map_eq]
    rw [BI.BigSepL.bigSepL_map]
    iapply (BI.BigSepL.bigSepL_mono fun {idx B} hgetB => h_abs_mono hgetB) $$ Habs

private theorem reorg_expandSymRef_abs_true {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {fracsReq fracsOut : AbsId → FracMap}
    {Ω Ω₁ : State} {ρ ρ₂ : SemEnv Eff}
    {h : Hole} {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    {A_owner : RegionAbs} {pre suf : List AbsProj} {ρ_p : RegionVar} {τ₀' : Ty} {R_own : List RegionVar}
    {ℓ_pl : LLBC.Loan} {q : PosFrac} {u_pl : LLBC.Val} {hv : DataVal} {r_sym : SymReal}
    (hia : h.insideAbs = Bool.true)
    (hwf : ReorgWF Ω ρ)
    (hwf' : ReorgWF (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀) ρ₂)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (hσ_mem : σ ∈ stateValSymBs Ω)
    (hsymB_τ : StateSymBType Ω σ (.ref r τ₀))
    (hgb_τ₀ : ∀ τ' R', EqUpToRegions τ' τ₀ → giveBackDataTy? R' τ' = none)
    (hno_ℓ_abs : ∀ B ∈ Ω.abs, B.containsLoan ℓ = Bool.false)
    (hno_ℓ_nbr_abs : ∀ B ∈ Ω.abs, B.containsBorrowShrRes ℓ = Bool.false)
    (hA_own_mem₁ : A_owner ∈ Ω₁.abs) (hAid : A_owner.absId = ownerId)
    (habs_nodup : (Ω.abs.map RegionAbs.absId).Nodup)
    (habs_nodup₁ : (Ω₁.abs.map RegionAbs.absId).Nodup)
    (hbacks : ∀ B ∈ Ω.abs, (ρ.getBack B.absId).isSome = Bool.true)
    (hfracOut_none : ∀ B ∈ Ω.abs, fracsOut B.absId ℓ = none)
    (hq_req_none : ∀ B ∈ Ω.abs, fracsReq B.absId ℓ = none)
    (hS_σ : S_sym σ = some r_sym) (hlv_eq : r_sym.lv = .borrowShr ℓ_pl)
    (hshr_eq : r_sym.shrOrig = [(ℓ_pl, q, u_pl)])
    (hρ₂_back : ∀ B ∈ Ω.abs, ρ₂.getBack B.absId =
      if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
      then match ρ.getBack B.absId with
        | some backB => some (wrapBackExpandRef σ σ₀ r τ₀ B backB)
        | none => none
      else ρ.getBack B.absId)
    (hS_other_abs : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, p.symId ≠ σ →
      (S_sym.put σ₀ (.shared u_pl [])) p.symId = S_sym p.symId)
    (hrefs₁ : ∀ B ∈ Ω₁.abs, ∀ τ' R_p, AbsProj.projLoans σ τ' R_p ∈ B.projs →
      EqUpToRegions τ' (.ref r τ₀))
    (hprojs_own : A_owner.projs = pre ++ [.projLoans σ (.ref ρ_p τ₀') R_own] ++ suf)
    (hmem_ρp : R_own.contains ρ_p = Bool.true) (heq_τ₀' : EqUpToRegions τ₀' τ₀)
    (hno_other_own : ∀ p ∈ pre ++ suf, p.isProjLoans = Bool.true → p.symId = σ →
      ∃ ρ₁ τ₁ R₁, p = .projLoans σ (.ref ρ₁ τ₁) R₁ ∧ R₁.contains ρ₁ = Bool.false ∧ EqUpToRegions τ₁ τ₀)
    (hhasOwn : (A_owner.projs.any fun p => p.isProjLoans && (p.symId == σ) && (r ∈ p.regions)) = Bool.true)
    (hmap_ids : (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId)
    (hpsi_rel_nonOwner : ∀ {B : RegionAbs}, B ∈ Ω₁.abs → B.absId ≠ ownerId →
      (∀ p ∈ B.projs, p.symId ≠ σ → (S_sym.put σ₀ (.shared u_pl [])) p.symId = S_sym p.symId) →
      ∀ projShrHeld : IProp GF,
        absProjShrInputs (GF := GF) γt (S_sym.put σ₀ (.shared u_pl [])) (B.expandSymRef σ σ₀ r τ₀).projs ∗ projShrHeld ⊢
          absProjShrInputs γt S_sym B.projs ∗ projShrHeld) :
    let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
    let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
    let S' : ShrCtx := S.put ℓ (some (u_pl, hv))
    let S_sym' : SymCtx := S_sym.put σ₀ (.shared u_pl [])
    let fracsReq' : AbsId → FracMap := fun aid =>
      if aid == ownerId then (fun ℓ' => if ℓ' == ℓ then some q.toShrFrac else fracsReq aid ℓ') else fracsReq aid
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut Ω.abs ∗
      optShrTok γt L' S' ℓ (some q.half.toShrFrac) ⊢
      ∃ (fracsOut' : AbsId → FracMap),
        ⌜(∀ ℓ', ℓ' ≠ ℓ → foldAbsFrac Ω'.abs fracsOut' ℓ' = foldAbsFrac Ω.abs fracsOut ℓ') ∧
         foldAbsFrac Ω'.abs fracsOut' ℓ = some q.half.toShrFrac⌝ ∗
        OwnAbsList (GF := GF) γt M L' S' S_sym' ρ₂ fracsReq' fracsOut' Ω'.abs := by
  intro Ω' L' S' S_sym' fracsReq'
  iintro ⟨Habs, Htok_abs⟩
  obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
    abs_lookup_update_of_insideAbs_true hia hlook hupd
  have hA_h : A_h ∈ Ω.abs := List.mem_of_find?_eq_some hfA
  have hAid_h : A_h.absId = absId := by simpa [State.findAbs?] using List.find?_some hfA
  have hnb_path : valHoleHasBorrowMut (holeToValHole h) = Bool.false :=
    valHoleHasBorrowMut_false_of_absValNoNestedRef_lookup_symB
      (hwf.noNestedRef.2 A_h hA_h v_r (List.mem_of_getElem? hidx)) hvl
  have hu_ls : ∀ ℓ', (Val.symB σ (.ref r τ₀)).containsLoanShr ℓ' = Bool.false := fun _ => rfl
  have hw_nls' : ∀ ℓ', (Val.borrowShr ℓ τ₀).containsLoanShr ℓ' = Bool.false := fun _ => rfl
  have hu_br : ∀ ℓ', (Val.symB σ (.ref r τ₀)).containsBorrowShrRes ℓ' = Bool.false := fun _ => rfl
  have hu_lm : activeLoanMutTys (.symB σ (.ref r τ₀)) = [] := rfl
  have hw_lm : activeLoanMutTys (.borrowShr ℓ τ₀) = [] := rfl
  have hu_bm : activeBorrowMutTys (.symB σ (.ref r τ₀)) = [] := rfl
  have hw_bm : activeBorrowMutTys (.borrowShr ℓ τ₀) = [] := rfl
  have hu_lmd : (Val.symB σ (.ref r τ₀)).activeLoansMutData = [] := rfl
  have hw_lmd : (Val.borrowShr ℓ τ₀).activeLoansMutData = [] := rfl
  have hu_bmd : (Val.symB σ (.ref r τ₀)).activeBorrowsMutData = [] := rfl
  have hw_bmd : (Val.borrowShr ℓ τ₀).activeBorrowsMutData = [] := rfl
  obtain ⟨hlm_v, hbm_v, hlmd_v, hbmd_v, hls_v, htr_v, hbr_v⟩ :=
    Val.update_insideSharedValue_props hu_ls hw_nls' hu_br hu_lm hw_lm hu_bm hw_bm
      hu_lmd hw_lmd hu_bmd hw_bmd hvl hvu hnb_path
  have hset_any_eq : ∀ (P : Val → Bool), (∀ _ : Unit, P v_r' = P v_r) →
      (A_h.vals.set idx v_r').any P = A_h.vals.any P := fun P hP => by
    apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]; constructor
    · rintro ⟨z, hz, hpz⟩
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
      by_cases hj : j = idx
      · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
        exact ⟨v_r, List.mem_of_getElem? hidx, by simpa [hP ()] using hpz⟩
      · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
        exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hpz⟩
    · rintro ⟨z, hz, hpz⟩
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
      by_cases hj : j = idx
      · subst hj; have : z = v_r := by
          have hg : A_h.vals[j]? = some z := List.getElem?_eq_some_iff.mpr ⟨hj_lt, hj_eq⟩
          rw [hidx] at hg; cases hg; rfl
        subst this
        exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, List.getElem_set_self ..⟩,
          by simpa [hP ()] using hpz⟩
      · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by
          rw [List.getElem_set_ne (Ne.symm hj)]; exact hj_eq⟩, hpz⟩
  have hbr_A_ne : ∀ ℓ', ℓ' ≠ ℓ →
      ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).containsBorrowShrRes ℓ' =
        A_h.containsBorrowShrRes ℓ' := fun ℓ' hne =>
    hset_any_eq (·.containsBorrowShrRes ℓ') fun _ => by
      have hbeq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
      rw [hbr_v ℓ']; simp [Val.containsBorrowShrRes, hbeq]
  have hbr_A_true : ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).containsBorrowShrRes ℓ = Bool.true := by
    simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true]
    refine ⟨v_r', List.mem_iff_getElem.mpr ⟨idx, by
      have := List.getElem?_eq_some_iff.mp hidx; rw [List.length_set]; omega, List.getElem_set_self ..⟩, ?_⟩
    rw [hbr_v ℓ]; simp [Val.containsBorrowShrRes]
  have hls_A : ∀ ℓ', ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).containsLoanShr ℓ' =
      A_h.containsLoanShr ℓ' := fun ℓ' =>
    hset_any_eq (·.containsLoanShr ℓ') (fun _ => hls_v ℓ')
  have hmut_A : ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).loansMutData = A_h.loansMutData ∧
      regionAbsLoanMutTys { A_h with vals := A_h.vals.set idx v_r' } = regionAbsLoanMutTys A_h :=
    ⟨flatMap_list_set_eq hidx hlmd_v, flatMap_list_set_eq hidx hlm_v⟩
  have hbor_A : ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).borrowsMutData = A_h.borrowsMutData ∧
      regionAbsBorrowMutTys { A_h with vals := A_h.vals.set idx v_r' } = regionAbsBorrowMutTys A_h :=
    ⟨flatMap_list_set_eq hidx hbmd_v, flatMap_list_set_eq hidx hbm_v⟩
  have htrip_A : ∀ ℓ_s p ℓ', NestedShrTriple (A_h.vals.set idx v_r') ℓ_s p ℓ' → NestedShrTriple A_h.vals ℓ_s p ℓ' := by
    intro ℓ_s p ℓ' ⟨z, hz, hzt⟩
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
    by_cases hj : j = idx
    · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
      exact ⟨v_r, List.mem_of_getElem? hidx, (htr_v ℓ_s p ℓ').mp hzt⟩
    · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
      exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hzt⟩
  let fracsOut' : AbsId → FracMap := fun aid =>
    if aid == absId then (fun ℓ' => if ℓ' == ℓ then some q.half.toShrFrac else fracsOut absId ℓ') else fracsOut aid
  have hfold_ne : ∀ ℓ', ℓ' ≠ ℓ → foldAbsFrac Ω'.abs fracsOut' ℓ' = foldAbsFrac Ω.abs fracsOut ℓ' := fun ℓ' hne =>
    foldAbsFrac_congr_absId_at hmap_ids fun B _ => by
      by_cases he : B.absId = absId
      · subst he; simp only [fracsOut', beq_self_eq_true, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true]
      · simp only [fracsOut', beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
  have hfold_eq : foldAbsFrac Ω'.abs fracsOut' ℓ = some q.half.toShrFrac := by
    have hmem_exp : (let A_mid := { A_h with vals := A_h.vals.set idx v_r' }
        let A' := A_mid.expandSymRef σ σ₀ r τ₀
        if A_mid.absId == ownerId then { A' with vals := A'.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] } else A') ∈ Ω'.abs := by
      dsimp only [Ω', State.expandSymRefProjs]
      rw [List.mem_map]; refine ⟨{ A_h with vals := A_h.vals.set idx v_r' }, ?_, rfl⟩
      rw [hΩ₁]; dsimp only [State.updateAbsVals]
      exact List.mem_map.mpr ⟨A_h, hA_h, by simp [hAid_h]⟩
    have hnd_exp : (Ω'.abs.map RegionAbs.absId).Nodup := by rw [hmap_ids]; exact habs_nodup
    have hid_exp : (let A_mid := { A_h with vals := A_h.vals.set idx v_r' }
        let A' := A_mid.expandSymRef σ σ₀ r τ₀
        if A_mid.absId == ownerId then { A' with vals := A'.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] } else A').absId = absId := by
      dsimp only [RegionAbs.expandSymRef]; split <;> exact hAid_h
    have hother_exp : ∀ B ∈ Ω'.abs, B.absId ≠ absId → fracsOut' B.absId ℓ = none := by
      intro B hB hne_a
      simp only [fracsOut', beq_false_of_ne hne_a, Bool.false_eq_true, ↓reduceIte]
      have hmem₀ : ∃ C ∈ Ω.abs, C.absId = B.absId := by
        have := hmap_ids ▸ List.mem_map_of_mem (f := RegionAbs.absId) hB
        obtain ⟨C, hC, hCe⟩ := List.mem_map.mp this
        exact ⟨C, hC, hCe⟩
      obtain ⟨C, hC, hCe⟩ := hmem₀
      rw [← hCe]; exact hfracOut_none C hC
    rw [foldAbsFrac_eval_single fracsOut' hmem_exp hnd_exp (fun B hB hne => hother_exp B hB (by rwa [hid_exp] at hne))]
    rw [hid_exp]; simp [fracsOut']
  iexists fracsOut'
  isplitl []
  · ipureintro; exact ⟨hfold_ne, hfold_eq⟩
  · dsimp only [Ω', State.expandSymRefProjs]
    rw [hΩ₁]; dsimp only [State.updateAbsVals]
    let f_abs : RegionAbs → RegionAbs := fun B =>
      let B_mid := if B.absId == absId then { B with vals := A_h.vals.set idx v_r' } else B
      let B' := B_mid.expandSymRef σ σ₀ r τ₀
      if B_mid.absId == ownerId then { B' with vals := B'.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] } else B'
    have hf_abs_id : ∀ B : RegionAbs, (f_abs B).absId = B.absId := fun B => by
      dsimp only [f_abs, RegionAbs.expandSymRef]; split <;> split <;> rfl
    have h_map_eq : ((Ω.abs.map fun A => if A.absId == absId then { A with vals := A_h.vals.set idx v_r' } else A).map
        fun A => let A' := A.expandSymRef σ σ₀ r τ₀
          if A.absId == ownerId then { A' with vals := A'.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] } else A') =
        Ω.abs.map f_abs := by
      rw [List.map_map]; rfl
    rw [h_map_eq]
    dsimp only [OwnAbsList]
    rw [BI.BigSepL.bigSepL_map]
    have h_abs_mono_split : ([∗list] k ↦ x ∈ Ω.abs, OwnAbsEntry (GF := GF) γt M L S S_sym ρ (fracsReq x.absId) (fracsOut x.absId) x) ∗
        optShrTok γt L' S' ℓ (some q.half.toShrFrac) ⊢
        ([∗list] k ↦ x ∈ Ω.abs, OwnAbsEntry γt M L' S' S_sym' ρ₂ (fracsReq' (f_abs x).absId) (fracsOut' (f_abs x).absId) (f_abs x)) := by
      have hA_h_one : OwnAbsEntry (GF := GF) γt M L S S_sym ρ (fracsReq A_h.absId) (fracsOut A_h.absId) A_h ∗
          optShrTok γt L' S' ℓ (some q.half.toShrFrac) ⊢
          OwnAbsEntry γt M L' S' S_sym' ρ₂ (fracsReq' (f_abs A_h).absId) (fracsOut' (f_abs A_h).absId) (f_abs A_h) := by
        rw [hf_abs_id A_h]
        have hL_old_h : ∀ ℓ', A_h.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun ℓ' hc => by
          have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_abs A_h hA_h] at hc; cases hc
          dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
        have hS_old_h : ∀ ℓ', A_h.containsLoan ℓ' = Bool.true → S' ℓ' = S ℓ' := fun ℓ' hc => by
          have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_abs A_h hA_h] at hc; cases hc
          exact ShrCtx.put_ne _ _ hne_ℓ
        let A_mid : RegionAbs := { A_h with vals := A_h.vals.set idx v_r' }
        have hA_mid_mem₁ : A_mid ∈ Ω₁.abs := by
          rw [hΩ₁]; dsimp only [State.updateAbsVals]
          exact List.mem_map.mpr ⟨A_h, hA_h, by simp [hAid_h, A_mid]⟩
        have hstep1 : OwnAbsEntry (GF := GF) γt M L S S_sym ρ (fracsReq A_h.absId) (fracsOut A_h.absId) A_h ∗
            optShrTok γt L' S' ℓ (some q.half.toShrFrac) ⊢
            OwnAbsEntry γt M L' S' S_sym ρ (fracsReq A_mid.absId) (fracsOut' A_mid.absId) A_mid := by
          have hfout_eq : fracsOut' A_mid.absId = fun ℓ' => if ℓ' == ℓ then some q.half.toShrFrac else fracsOut A_h.absId ℓ' := by
            funext ℓ'; simp [fracsOut', A_mid, hAid_h]
          rw [hfout_eq]
          exact OwnAbsEntry.update_insideSharedValue_addBorShr hL_old_h hS_old_h (fun _ _ => rfl) rfl
            hmut_A hbor_A (hno_ℓ_nbr_abs A_h hA_h) hbr_A_true hbr_A_ne hls_A htrip_A
        iintro ⟨HA, Htk⟩
        ihave Hmid := hstep1 $$ [HA Htk]
        · iframe HA Htk
        have hno_pb : ∀ τ' R_p, AbsProj.projBorrows σ τ' R_p ∈ A_mid.projs → False := fun τ' R_p hp =>
          hwf.projWF.noProjBorrowsInValSymBs A_h hA_h σ τ' R_p hp hσ_mem
        have hS_other : ∀ p ∈ A_mid.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId :=
          fun p hp hne => hS_other_abs A_h hA_h p hp hne
        by_cases hoid : A_h.absId = ownerId
        · have hmid_own : A_mid = A_owner := abs_eq_of_nodup_absId habs_nodup₁ hA_mid_mem₁ hA_own_mem₁ (hoid.trans hAid.symm)
          have hfeq : f_abs A_h = { A_owner.expandSymRef σ σ₀ r τ₀ with vals := A_owner.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } := by
            have hoid_a : absId = ownerId := hAid_h.symm.trans hoid
            dsimp only [f_abs, RegionAbs.expandSymRef]
            simp only [hAid_h, beq_self_eq_true, ↓reduceIte, hoid_a]
            rw [← hmid_own]; simp only [A_mid, hoid]
          have hreq_eq : fracsReq' A_h.absId = fun ℓ' => if ℓ' == ℓ then some q.toShrFrac else fracsReq A_mid.absId ℓ' := by
            funext ℓ'; simp [fracsReq', hoid, A_mid]
          have hA' : f_abs A_h ∈ Ω'.abs := by
            dsimp only [Ω', State.expandSymRefProjs, f_abs]
            rw [hΩ₁]; dsimp only [State.updateAbsVals]; rw [List.map_map]
            exact List.mem_map.mpr ⟨A_h, hA_h, rfl⟩
          obtain ⟨backA, hbk⟩ := Option.isSome_iff_exists.mp (hbacks A_h hA_h)
          have hany : A_h.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true := by
            have heq_p : A_h.projs = A_owner.projs := by rw [← hmid_own]
            rw [heq_p]
            simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hhasOwn ⊢
            obtain ⟨p, hp, h1, _⟩ := hhasOwn
            exact ⟨p, hp, h1⟩
          have hbk' : ρ₂.getBack A_mid.absId = some (wrapBackExpandRef σ σ₀ r τ₀ A_mid backA) := by
            have hb2 := hρ₂_back A_h hA_h; simp only [hany, ↓reduceIte, hbk] at hb2
            change ρ₂.getBack A_h.absId = _
            rw [wrapBackExpandRef_congr_vals hmut_A.1 rfl backA]; exact hb2
          rw [hfeq, hreq_eq, ← hmid_own, show A_h.absId = A_mid.absId from rfl]
          iapply (OwnAbsEntry.expandSymRef_owner_any (GF := GF) (L' := L') (S' := S')
            (S_sym := S_sym) (S_sym' := S_sym') (ρ := ρ) (ρ' := ρ₂)
            (q_req := fracsReq A_mid.absId) (f_out := fracsOut' A_mid.absId) (A := A_mid)
            (by simp [L']) (ShrCtx.put_self _ _ _) (fun _ _ => rfl) (fun _ _ => rfl) hS_σ hlv_eq hshr_eq
            (hmid_own ▸ hprojs_own) hmem_ρp hno_other_own heq_τ₀' hno_pb hS_other hgb_τ₀
            (by simpa [hfeq, hmid_own] using hwf'.projWF.inSlotNodup _ hA')
            (by simp only [A_mid]; exact hq_req_none A_h hA_h) hbk hbk') $$ Hmid
        · have hfeq : f_abs A_h = A_mid.expandSymRef σ σ₀ r τ₀ := by
            have hoid_a : absId ≠ ownerId := hAid_h ▸ hoid
            dsimp only [f_abs]
            simp only [hAid_h, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hoid_a, Bool.false_eq_true, A_mid]
          have hreq_eq : fracsReq' A_h.absId = fracsReq A_mid.absId := by
            simp only [fracsReq', beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte, A_mid]
          rw [hfeq, hreq_eq, show A_h.absId = A_mid.absId from rfl]
          by_cases hany : A_mid.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
          · obtain ⟨backA, hbk⟩ := Option.isSome_iff_exists.mp (hbacks A_h hA_h)
            have hbk' : ρ₂.getBack A_mid.absId = some (wrapBackExpandRef σ σ₀ r τ₀ A_mid backA) := by
              have hb2 := hρ₂_back A_h hA_h
              have hany0 : A_h.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true := hany
              simp only [hany0, ↓reduceIte, hbk] at hb2
              change ρ₂.getBack A_h.absId = _
              rw [wrapBackExpandRef_congr_vals hmut_A.1 rfl backA]; exact hb2
            have hA' : A_mid.expandSymRef σ σ₀ r τ₀ ∈ Ω'.abs := by
              dsimp only [Ω', State.expandSymRefProjs]
              exact List.mem_map.mpr ⟨A_mid, hA_mid_mem₁, by simp [A_mid, beq_false_of_ne hoid]⟩
            iapply (OwnAbsEntry.expandSymRef hno_pb hS_other
              (fun τ' R_p hp => hrefs₁ A_mid hA_mid_mem₁ τ' R_p hp)
              (hwf'.projWF.inSlotNodup _ hA') hgb_τ₀ (hpsi_rel_nonOwner hA_mid_mem₁ hoid hS_other) hbk hbk') $$ Hmid
          · have hany_f : A_mid.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
              Bool.eq_false_iff.mpr hany
            rw [RegionAbs.expandSymRef_eq_self_of_no_projLoans A_mid σ σ₀ r τ₀ hany_f]
            have hbk_eq : ρ₂.getBack A_mid.absId = ρ.getBack A_mid.absId := by
              have hb2 := hρ₂_back A_h hA_h
              have hany0 : A_h.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false := hany_f
              simp only [hany0, Bool.false_eq_true, ↓reduceIte] at hb2; exact hb2
            iapply ((OwnAbsEntry.congr_env hbk_eq).trans (OwnAbsEntry.congr_symCtx fun σ' hc => by
              simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
              obtain ⟨p, hp, hps⟩ := hc
              have hps_id : p.symId = σ' := by cases p <;> simp_all [AbsProj.symId, AbsProj.containsSym]
              subst hps_id
              have hne_σ : p.symId ≠ σ := fun he => by
                cases p with
                | projLoans s t r' =>
                  simp only [AbsProj.symId] at he
                  have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
                  simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
                | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.containsSym] at hps
              exact hS_other p hp hne_σ)) $$ Hmid
      have hB_mono : ∀ {B : RegionAbs}, B ∈ Ω.abs → B.absId ≠ absId →
          OwnAbsEntry (GF := GF) γt M L S S_sym ρ (fracsReq B.absId) (fracsOut B.absId) B ⊢
            OwnAbsEntry γt M L' S' S_sym' ρ₂ (fracsReq' (f_abs B).absId) (fracsOut' (f_abs B).absId) (f_abs B) := by
        intro B hB hne_id
        iintro HB
        rw [hf_abs_id B]
        have hfeq_out : fracsOut B.absId = fracsOut' B.absId := by
          simp only [fracsOut', beq_false_of_ne hne_id, Bool.false_eq_true, ↓reduceIte]
        have hno_pb : ∀ τ' R_p, AbsProj.projBorrows σ τ' R_p ∈ B.projs → False := fun τ' R_p hp =>
          hwf.projWF.noProjBorrowsInValSymBs B hB σ τ' R_p hp hσ_mem
        have hS_other := hS_other_abs B hB
        have hL_old : ∀ ℓ', B.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun ℓ' hc => by
          have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_abs B hB] at hc; cases hc
          dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
        have hS_old : ∀ ℓ', B.containsLoan ℓ' = Bool.true → S' ℓ' = S ℓ' := fun ℓ' hc => by
          have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_abs B hB] at hc; cases hc
          exact ShrCtx.put_ne _ _ hne_ℓ
        by_cases hoid : B.absId = ownerId
        · have hB₁ : B ∈ Ω₁.abs := by
            rw [hΩ₁]; dsimp only [State.updateAbsVals]
            exact List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hne_id]⟩
          have hBA : B = A_owner := abs_eq_of_nodup_absId habs_nodup₁ hB₁ hA_own_mem₁ (hoid.trans hAid.symm)
          subst B
          have hfeq : f_abs A_owner = { A_owner.expandSymRef σ σ₀ r τ₀ with vals := A_owner.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } := by
            have hne_oa : ownerId ≠ absId := hAid ▸ hne_id
            dsimp only [f_abs, RegionAbs.expandSymRef]
            simp only [hAid, beq_false_of_ne hne_oa, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          have hreq_eq : fracsReq' A_owner.absId = fun ℓ' => if ℓ' == ℓ then some q.toShrFrac else fracsReq A_owner.absId ℓ' := by
            funext ℓ'; simp [fracsReq', hAid]
          have hA' : f_abs A_owner ∈ Ω'.abs := by
            dsimp only [Ω', State.expandSymRefProjs, f_abs]
            rw [hΩ₁]; dsimp only [State.updateAbsVals]; rw [List.map_map]
            exact List.mem_map.mpr ⟨A_owner, hB, rfl⟩
          obtain ⟨backA, hbk⟩ := Option.isSome_iff_exists.mp (hbacks A_owner hB)
          have hany : A_owner.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true := by
            simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hhasOwn ⊢
            obtain ⟨p, hp, h1, _⟩ := hhasOwn
            exact ⟨p, hp, h1⟩
          have hbk' : ρ₂.getBack A_owner.absId = some (wrapBackExpandRef σ σ₀ r τ₀ A_owner backA) := by
            have hb2 := hρ₂_back A_owner hB; simp only [hany, ↓reduceIte, hbk] at hb2; exact hb2
          rw [hfeq, hreq_eq, ← hfeq_out]
          iapply (OwnAbsEntry.expandSymRef_owner_any (by simp [L']) (ShrCtx.put_self _ _ _) hL_old hS_old hS_σ hlv_eq hshr_eq
            hprojs_own hmem_ρp hno_other_own heq_τ₀' hno_pb hS_other hgb_τ₀
            (by simpa [hfeq] using hwf'.projWF.inSlotNodup _ hA') (hq_req_none A_owner hB) hbk hbk') $$ HB
        · have hfeq : f_abs B = B.expandSymRef σ σ₀ r τ₀ := by
            dsimp only [f_abs]; simp [beq_false_of_ne hne_id, beq_false_of_ne hoid]
          have hreq_eq : fracsReq' B.absId = fracsReq B.absId := by
            simp only [fracsReq', beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte]
          rw [hfeq, hreq_eq, ← hfeq_out]
          have hB₁ : B ∈ Ω₁.abs := by
            rw [hΩ₁]; dsimp only [State.updateAbsVals]
            exact List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hne_id]⟩
          by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
          · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
            have hbk' : ρ₂.getBack B.absId = some (wrapBackExpandRef σ σ₀ r τ₀ B backB) := by
              have hb2 := hρ₂_back B hB; simp only [hany, ↓reduceIte, hbk] at hb2; exact hb2
            have hB' : B.expandSymRef σ σ₀ r τ₀ ∈ Ω'.abs := by
              dsimp only [Ω', State.expandSymRefProjs]
              exact List.mem_map.mpr ⟨B, hB₁, by simp [beq_false_of_ne hoid]⟩
            iapply (((OwnAbsEntry.congr_loanMap hL_old).trans (OwnAbsEntry.congr_shrCtx hS_old)).trans
              (OwnAbsEntry.expandSymRef hno_pb hS_other
                (fun τ' R_p hp => hwf.projWF.projLoansEqUpToRegions B hB σ (.ref r τ₀) hsymB_τ τ' R_p hp)
                (hwf'.projWF.inSlotNodup _ hB') hgb_τ₀ (hpsi_rel_nonOwner hB₁ hoid hS_other) hbk hbk')) $$ HB
          · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
              Bool.eq_false_iff.mpr hany
            rw [RegionAbs.expandSymRef_eq_self_of_no_projLoans B σ σ₀ r τ₀ hany_f]
            have hbk_eq : ρ₂.getBack B.absId = ρ.getBack B.absId := by
              have hb2 := hρ₂_back B hB; simp only [hany_f, Bool.false_eq_true, ↓reduceIte] at hb2; exact hb2
            iapply (((OwnAbsEntry.congr_env hbk_eq).trans ((OwnAbsEntry.congr_loanMap hL_old).trans
              (OwnAbsEntry.congr_shrCtx hS_old))).trans (OwnAbsEntry.congr_symCtx fun σ' hc => by
              simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
              obtain ⟨p, hp, hps⟩ := hc
              have hps_id : p.symId = σ' := by cases p <;> simp_all [AbsProj.symId, AbsProj.containsSym]
              subst hps_id
              have hne_σ : p.symId ≠ σ := fun he => by
                cases p with
                | projLoans s t r' =>
                  simp only [AbsProj.symId] at he
                  have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
                  simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
                | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.containsSym] at hps
              exact hS_other p hp hne_σ)) $$ HB
      have hsplit_abs : ∃ pre_a suf_a : List RegionAbs, Ω.abs = pre_a ++ A_h :: suf_a := by
        suffices hgen : ∀ (xs : List RegionAbs), A_h ∈ xs → ∃ pre_a suf_a : List RegionAbs, xs = pre_a ++ A_h :: suf_a from
          hgen Ω.abs hA_h
        intro xs hxs
        induction xs with
        | nil => cases hxs
        | cons x xs ih =>
          rcases List.mem_cons.mp hxs with rfl | hxs'
          · exact ⟨[], xs, rfl⟩
          · obtain ⟨pre_a, suf_a, heq⟩ := ih hxs'
            exact ⟨x :: pre_a, suf_a, by rw [heq]; rfl⟩
      obtain ⟨pre_a, suf_a, hΩ_split⟩ := hsplit_abs
      have hnd_sp := habs_nodup
      rw [hΩ_split, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd_sp
      have hpre_ne : ∀ B ∈ pre_a, B.absId ≠ absId := fun B hB he =>
        hnd_sp.2.2 B.absId (List.mem_map_of_mem hB) A_h.absId (by simp) (he.trans hAid_h.symm)
      have hsuf_ne : ∀ B ∈ suf_a, B.absId ≠ absId := fun B hB he =>
        hnd_sp.2.1.1 (by rw [hAid_h, ← he]; exact List.mem_map_of_mem hB)
      rw [hΩ_split]
      iintro ⟨Habs_l, Htok⟩
      icases BI.BigSepL.bigSepL_append.mp $$ Habs_l with ⟨Hpre, Htail⟩
      icases BI.BigSepL.bigSepL_cons.mp $$ Htail with ⟨HA_h, Hsuf⟩
      ihave HA_h' := hA_h_one $$ [HA_h Htok]
      · iframe HA_h Htok
      ihave Hpre' := (BI.BigSepL.bigSepL_mono fun {k B} hgetB =>
        hB_mono (by rw [hΩ_split]; exact List.mem_append_left _ (List.mem_of_getElem? hgetB))
          (hpre_ne B (List.mem_of_getElem? hgetB))) $$ Hpre
      ihave Hsuf' := (BI.BigSepL.bigSepL_mono fun {k B} hgetB =>
        hB_mono (by rw [hΩ_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_getElem? hgetB)))
          (hsuf_ne B (List.mem_of_getElem? hgetB))) $$ Hsuf
      iapply BI.BigSepL.bigSepL_append.mpr
      isplitl [Hpre']; · iexact Hpre'
      · iapply BI.BigSepL.bigSepL_cons.mpr; iframe HA_h' Hsuf'
    iapply h_abs_mono_split
    iframe Habs Htok_abs

/-- Soundness of `Reorg-Expand-SymRef` on `OwnStateFrameAt` and `applyReorgExpandSymRefITree`. -/
theorem reorg_expandSymRef_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {m : SymMode} {Ω Ω₁ : State} {ρ : SemEnv Eff}
    {h : Hole} {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    {A_owner : RegionAbs}
    {R : Type} {Φ_panic : IProp GF} {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hflat : τ₀.flatMut = Bool.true)
    (hnoMut : τ₀.hasMutBorrowsIn τ₀.allRegions = Bool.false)
    (hfreshLoan : Ω.FreshLoan ℓ) (hfresh₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (howner : Ω₁.findAbs? ownerId = some A_owner)
    (huniqOwner : Ω₁.UniqueAbsAt ownerId)
    (hhasOwn : (A_owner.projs.any fun p => p.isProjLoans && (p.symId == σ) && (r ∈ p.regions)) = Bool.true)
    (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true) :
    ⊢ OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic
        (applyReorgExpandSymRefITree Ω h σ σ₀ r τ₀ k ρ) Φ ={M}=∗
      ∃ ρ', ⌜ReorgWF (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀) ρ'⌝ ∗
        OwnStateFrameAt γt M bMap qTargets L_ext S_ext
          (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ := by
  let w_new := Val.borrowShr ℓ τ₀
  let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
  have hσ_mem : σ ∈ stateValSymBs Ω :=
    mem_stateValSymBs_of_lookup hlook (by simp [valContainsSymB])
  have hne₀_σ : σ₀ ≠ σ := fun he =>
    hfresh₀ (he ▸ stateContainsSym_of_mem_stateValSymBs hσ_mem)
  have hsb_wty : stateContainsSymBWithTy Ω σ (.ref r τ₀) :=
    stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])
  have hsymB_τ : StateSymBType Ω σ (.ref r τ₀) := hsb_wty
  have hsy_τ : stateContainsSymWithTy Ω σ (.ref r τ₀) :=
    stateContainsSymWithTy_of_lookup hlook (by simp [valContainsSymWithTy])
  have hnr_ref := hwf.projWF.noRefInRef σ (.ref r τ₀) hsymB_τ
  simp only [tyNoRefInRef, Bool.and_eq_true] at hnr_ref
  have htop : tyHasTopRef τ₀ = Bool.false := by cases h : tyHasTopRef τ₀ <;> simp_all
  have hgb_τ₀ : ∀ τ' R', EqUpToRegions τ' τ₀ → giveBackDataTy? R' τ' = none :=
    fun _ R' heq => giveBackDataTy?_none_of_not_hasMutBorrowsIn hnoMut heq R'
  have hw_nls : ∀ ℓ', w_new.containsLoanShr ℓ' = Bool.false := fun _ => rfl
  have hw_nls_cnt : ∀ ℓ', w_new.countLoanShr ℓ' = 0 := fun _ => rfl
  have hno_ℓ_env : ∀ id' u', Ω.get? id' = some u' → u'.containsLoan ℓ = Bool.false := fun id' u' hg =>
    Bool.eq_false_iff.mpr fun hc => hfreshLoan (.inl ⟨id', u', hg, hc⟩)
  have hno_ℓ_abs : ∀ B ∈ Ω.abs, B.containsLoan ℓ = Bool.false := fun B hB =>
    Bool.eq_false_iff.mpr fun hc => hfreshLoan (.inr ⟨B, hB, hc⟩)
  have hno_ℓ_nbr_env : ∀ id' u', Ω.get? id' = some u' → u'.containsBorrowShrRes ℓ = Bool.false :=
    fun id' u' hg => Bool.eq_false_iff.mpr fun hc =>
      hfreshLoan ((State.containsLoan_iff_five Ω ℓ).mpr (.inr (.inl (.inl ⟨id', u', hg, hc⟩))))
  have hno_ℓ_nbr_abs : ∀ B ∈ Ω.abs, B.containsBorrowShrRes ℓ = Bool.false := fun B hB =>
    Bool.eq_false_iff.mpr fun hc =>
      hfreshLoan ((State.containsLoan_iff_five Ω ℓ).mpr (.inr (.inl (.inr ⟨B, hB, hc⟩))))
  have hno_ℓ_ls_env : ∀ id' u', Ω.get? id' = some u' → u'.containsLoanShr ℓ = Bool.false :=
    fun id' u' hg => Bool.eq_false_iff.mpr fun hc =>
      hfreshLoan (State.containsLoan_of_containsLoanShr (.inl ⟨id', u', hg, hc⟩))
  have hno_ℓ_ls_abs : ∀ B ∈ Ω.abs, B.containsLoanShr ℓ = Bool.false := fun B hB =>
    Bool.eq_false_iff.mpr fun hc =>
      hfreshLoan (State.containsLoan_of_containsLoanShr (.inr ⟨B, hB, hc⟩))
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hwf.wf.allUniqueAbs
  have hA_own_mem₁ : A_owner ∈ Ω₁.abs := List.mem_of_find?_eq_some howner
  have hAid : A_owner.absId = ownerId := by
    simpa [State.findAbs?] using List.find?_some howner
  iintro Hframe Hwp
  icases OwnStateFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt,
      ⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
       %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      Henv, Habs, Hpool, Hsb⟩
  icases OwnAbsList.extract_hasBack $$ Habs with ⟨%hbacks, Habs⟩
  icases OwnAbsList.extract_qReq_dom $$ Habs with ⟨%hq_dom, Habs⟩
  icases (OwnIdEntry.bigSepM_frac_eq_none fun id' u' hg =>
    (valContainsBorrowShrRes_eq_containsBorrowShrRes ℓ u').trans (hno_ℓ_nbr_env id' u' hg)) $$ Henv with
    ⟨%hfracEnv_none, Henv⟩
  icases (OwnAbsList.bigSepL_frac_eq_none hno_ℓ_nbr_abs) $$ Habs with ⟨%hfracOut_none, Habs⟩
  have hq_req_none : ∀ B ∈ Ω.abs, fracsReq B.absId ℓ = none := fun B hB => by
    cases hf : fracsReq B.absId ℓ with
    | none => rfl
    | some _ =>
      have hls := hq_dom B hB ℓ (by simp [hf])
      rw [hno_ℓ_ls_abs B hB] at hls; cases hls
  ihave Hprep := (reorg_expandSymRef_prep (γt := γt) (L := L) (S := S) (S_sym := S_sym)
    (uMap := uMap) (bMap := bMap) (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv)
    hwf hlook hfresh₀ hupd howner habsShr hσ_mem hsy_τ hno_ℓ_env hno_ℓ_nbr_env hno_ℓ_ls_env
    hall₁ hfracEnv_none hval) $$ [Henv Hsb]
  · iframe Henv Hsb
  icases Hprep with ⟨%ℓ_pl, %q, %u_pl, %hv, %r_sym, %fracsEnv',
      ⟨%hmatch_u, %hsz_u, %hwt_hv, %hρ_σ, %hS_σ, %hlv_eq, %hshr_eq, %hfold_env_ne, %hfold_env_ℓ⟩,
      Htok_pool, Htok_abs, Hcont⟩
  have hrd : readHoleStateData? Ω ρ.vars h = some hv := by
    have hmap : (Ω.lookup h).map Val.stripLoans = some (.symB σ (.ref r τ₀)) := by
      simp [hlook, Val.stripLoans]
    simpa [readHoleStateData?, hmap] using hρ_σ
  obtain ⟨f_h, hf_h⟩ := holeToITreeState_isSome_of_readHoleStateData (E := Eff) hrd
  have hfρ := holeToITreeState_eq_ret hf_h hrd
  let ρ₁ := ρ.setVar (.sym σ₀) hv
  obtain ⟨ρ₂, hwrap⟩ := applyAbsBackWrap?_exists_of_all_backs σ
    (wrapBackExpandRef σ σ₀ r τ₀) Ω.abs ρ₁ (fun B hB => hbacks B hB)
  have hρ₂_vars : ρ₂.vars = ρ₁.vars := applyAbsBackWrap?_vars hwrap
  have hρ₂_back : ∀ B ∈ Ω.abs, ρ₂.getBack B.absId =
      if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
      then match ρ.getBack B.absId with
        | some backB => some (wrapBackExpandRef σ σ₀ r τ₀ B backB)
        | none => none
      else ρ.getBack B.absId := fun B hB => by
    by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
    · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
      have hbk1 : ρ₁.getBack B.absId = some backB := hbk
      simp only [hany, ↓reduceIte, hbk]
      exact getBack_applyAbsBackWrap?_of_nodup hwrap habs_nodup hB hany hbk1
    · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
        Bool.eq_false_iff.mpr hany
      simp only [hany_f, Bool.false_eq_true, ↓reduceIte]
      exact getBack_applyAbsBackWrap?_of_no_projLoans hwrap fun A hA he => by
        have hEq := abs_eq_of_nodup_absId habs_nodup hA hB he; subst hEq; exact hany_f
  have hρ_old_sym : ∀ σ', ¬ Ω.FreshSym σ' → ρ₂.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hnf => by
    have hne₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
    change ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ')
    rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set, hne₀]
  have hρ_old_cs : ∀ σ', Ω.containsSym σ' → ρ₂.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hc =>
    hρ_old_sym σ' (fun hfr => hfr hc)
  have hρ₀_get : ρ₂.getVar (.sym σ₀) = some hv := by
    change ρ₂.vars.lookup? (.sym σ₀) = some hv
    rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set]
  have hρ₀_vars : ρ₂.vars.lookup? (.sym σ₀) = some hv := hρ₀_get
  have hwf' := hwf.preserves_expandSymRef hm hlook hflat hnoMut hfreshLoan hfresh₀ hupd huniq
    howner huniqOwner hhasOwn habsShr hρ_old_cs ⟨hv, hρ₀_get, hwt_hv⟩
  irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWith]
  rw [wpWith_applyReorgExpandSymRefITree _ M Φ_panic Ω h σ σ₀ r τ₀ k ρ hf_h hfρ hwrap]
  iintro Hwp
  icases Hcont $$ %ρ₂ %hρ₂_vars with ⟨Henv', Hsb'⟩
  let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
  let S' : ShrCtx := S.put ℓ (some (u_pl, hv))
  let S_sym' : SymCtx := S_sym.put σ₀ (.shared u_pl [])
  have hL'_self : L' ℓ = ℓ_pl := by simp [L']
  have hS'_self : S' ℓ = some (u_pl, hv) := ShrCtx.put_self _ _ _
  -- Update `Hpool`
  let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then some q.half.toShrFrac else f_pool ℓ'
  let ls_pool' : List Loan := if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool
  have hpool_eq_no : (fun ℓ' => if ℓ' == ℓ then none else f_pool' ℓ') =
      (fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ') := funext fun ℓ' => by
    by_cases he : ℓ' = ℓ
    · subst he; simp
    · dsimp only [f_pool']; rw [beq_false_of_ne he]; simp
  ihave Hpool_no : shrTokBag (GF := GF) γt L' S' (fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ') ls_pool $$ [Hpool]
  · ihave Hpool_c := (shrTokBag_clear_single γt L S f_pool ls_pool ℓ hls_nodup hpool_mem) $$ Hpool
    have hpool_ne : ∀ ℓ', (if ℓ' == ℓ then none else f_pool ℓ').isSome = Bool.true → ℓ' ≠ ℓ := fun ℓ' hs he => by
      subst he; simp at hs
    iapply (shrTokBag_congr_shrCtx (L := L') (S₀ := S) (S₁ := S') fun ℓ' _ hs => (ShrCtx.put_ne _ _ (hpool_ne ℓ' hs)).symm)
    iapply (shrTokBag_congr_loanMap (S := S) (L₀ := L) (L₁ := L') fun ℓ' _ hs => by
      dsimp only [L']; rw [beq_false_of_ne (hpool_ne ℓ' hs)]; rfl)
    iexact Hpool_c
  ihave Hpool_res' : ⌜ls_pool'.Nodup ∧ ∀ ℓ', (f_pool' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool'⌝ ∗
      shrTokBag (GF := GF) γt L' S' f_pool' ls_pool' $$ [Htok_pool Hpool_no]
  · iapply (shrTokBag_deposit_opt (GF := GF) γt L' S' (f := f_pool') (ls := ls_pool) ℓ hls_nodup
      fun ℓ' hne hs => hpool_mem ℓ' (by dsimp only [f_pool'] at hs; rw [beq_false_of_ne hne] at hs; exact hs))
    rw [hpool_eq_no]
    have hfp'_self : f_pool' ℓ = some q.half.toShrFrac := by simp [f_pool']
    rw [hfp'_self]
    iframe Htok_pool Hpool_no
  icases Hpool_res' with ⟨⟨%hls_nodup', %hpool_mem'⟩, Hpool'⟩
  -- Update `Habs` and build `fracsOut'` & `fracsReq'`
  let fracsReq' : AbsId → FracMap := fun aid =>
    if aid == ownerId then (fun ℓ' => if ℓ' == ℓ then some q.toShrFrac else fracsReq aid ℓ') else fracsReq aid
  have hS_other_abs : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId :=
    fun B hB p hp _ => by
      have hne₀ : p.symId ≠ σ₀ := fun he => hfresh₀ (.inr ⟨B, hB, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨p, hp, (AbsProj.containsSym_iff_symId_of_not_pending (hwf.noPendingProjs B hB p hp)).mpr he.symm⟩⟩)
      exact SymCtx.put_ne _ hne₀ _
  have habs_nodup₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := by
    rw [State.abs_map_absId_update hupd]; exact habs_nodup
  have hprojs₁ : Ω₁.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
    cases hia : h.insideAbs with
    | false =>
      obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      rw [hΩ₁]; rfl
    | true =>
      obtain ⟨absId, _, A_h, _, _, _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
      rw [hΩ₁]; dsimp only [State.updateAbsVals]; rw [List.map_map]
      exact List.map_congr_left fun B _ => by by_cases he : B.absId = absId <;> simp [he]
  have hrefs₁ : ∀ B ∈ Ω₁.abs, ∀ τ' R_p, AbsProj.projLoans σ τ' R_p ∈ B.projs →
      EqUpToRegions τ' (.ref r τ₀) := fun B hB τ' R_p hp => by
    obtain ⟨B₀, hB₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hB)
    exact hwf.projWF.projLoansEqUpToRegions B₀ hB₀ σ (.ref r τ₀) hsymB_τ τ' R_p (hpeq ▸ hp)
  have hnd_pl₁ : (Ω₁.abs.flatMap fun A =>
      (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Nodup := by
    have hmap_f : (Ω₁.abs.map fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
        (Ω.abs.map fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
      clear howner hA_own_mem₁ hAid
      have hcongr : ∀ {xs ys : List RegionAbs}, xs.map RegionAbs.projs = ys.map RegionAbs.projs →
          (xs.map fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
          (ys.map fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
        intro xs ys heq
        induction xs generalizing ys with
        | nil => cases ys with | nil => rfl | cons _ _ => simp at heq
        | cons x xs ih => cases ys with
          | nil => simp at heq
          | cons y ys =>
            simp only [List.map_cons, List.cons.injEq] at heq
            simp only [List.map_cons, heq.1, ih heq.2]
      exact hcongr hprojs₁
    rw [List.flatMap_def]; rw [hmap_f, ← List.flatMap_def]
    exact hwf.projWF.projLoanRegionsNodup σ
  have howner_projs_decom : ∃ pre suf ρ_p τ₀' R_own,
      A_owner.projs = pre ++ [.projLoans σ (.ref ρ_p τ₀') R_own] ++ suf ∧
      R_own.contains ρ_p = Bool.true ∧
      EqUpToRegions τ₀' τ₀ ∧
      ∀ p ∈ pre ++ suf, p.isProjLoans = Bool.true → p.symId = σ →
        ∃ ρ₁ τ₁ R₁, p = .projLoans σ (.ref ρ₁ τ₁) R₁ ∧ R₁.contains ρ₁ = Bool.false ∧ EqUpToRegions τ₁ τ₀ := by
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhasOwn
    obtain ⟨p_own, hp_own, ⟨hpl_own, hsym_own⟩, hr_own⟩ := hhasOwn
    have hsplit : ∀ {α : Type} {x : α} {xs : List α}, x ∈ xs → ∃ pre suf, xs = pre ++ x :: suf := by
      intro α x xs hx
      induction xs with
      | nil => cases hx
      | cons y ys ih =>
        rcases List.mem_cons.mp hx with rfl | hys
        · exact ⟨[], ys, rfl⟩
        · obtain ⟨pre, suf, rfl⟩ := ih hys
          exact ⟨y :: pre, suf, rfl⟩
    obtain ⟨pre, suf, hprojs⟩ := hsplit hp_own
    have hprojs' : A_owner.projs = pre ++ [p_own] ++ suf := by simpa [List.append_assoc] using hprojs
    cases p_own with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpl_own
    | projLoans σ' τ' R_own =>
      dsimp only [AbsProj.symId] at hsym_own; subst σ'
      dsimp only [AbsProj.regions] at hr_own
      have heq_own := hrefs₁ A_owner hA_own_mem₁ τ' R_own hp_own
      cases τ' with
      | ref ρ_p τ₀' =>
        cases heq_own with | ref _ _ heq_τ₀' =>
        obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA_own_mem₁)
        have hrm := hwf.projWF.projLoansRefRegionMatch A₀ hA₀ σ (.ref r τ₀) hsymB_τ (.ref ρ_p τ₀') R_own
          (hpeq ▸ hp_own)
        dsimp only [tyRefRegionsMatch] at hrm
        have hmem_ρp : R_own.contains ρ_p = Bool.true :=
          List.contains_iff_mem.mpr (hrm.1.mp hr_own)
        refine ⟨pre, suf, ρ_p, τ₀', R_own, hprojs', hmem_ρp, heq_τ₀', fun p hp hpl hsym => ?_⟩
        have hp_mem : p ∈ A_owner.projs := by
          rw [hprojs']; exact List.mem_append.mpr (by
            rcases List.mem_append.mp hp with hp' | hp'
            · exact .inl (List.mem_append_left _ hp')
            · exact .inr hp')
        cases p with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpl
        | projLoans σ₁' τ₁' R₁ =>
          dsimp only [AbsProj.symId] at hsym; subst σ₁'
          have heq_p := hrefs₁ A_owner hA_own_mem₁ τ₁' R₁ hp_mem
          cases τ₁' with
          | ref ρ₁ τ₁ =>
            cases heq_p with | ref _ _ heq_τ₁ =>
            have hnr : r ∉ R₁ := projLoans_mem_regions_false_of_other_elem hnd_pl₁ hA_own_mem₁ hprojs'
              rfl rfl hr_own hp hpl rfl
            have hrm₁ := hwf.projWF.projLoansRefRegionMatch A₀ hA₀ σ (.ref r τ₀) hsymB_τ (.ref ρ₁ τ₁) R₁
              (hpeq ▸ hp_mem)
            dsimp only [tyRefRegionsMatch] at hrm₁
            have hnc : R₁.contains ρ₁ = Bool.false :=
              Bool.eq_false_iff.mpr fun hc => hnr (hrm₁.1.mpr (List.contains_iff_mem.mp hc))
            exact ⟨ρ₁, τ₁, R₁, rfl, hnc, heq_τ₁⟩
          | _ => cases heq_p
      | _ => cases heq_own
  obtain ⟨pre, suf, ρ_p, τ₀', R_own, hprojs_own, hmem_ρp, heq_τ₀', hno_other_own⟩ := howner_projs_decom
  have hmap_ids : Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
    dsimp only [Ω', State.expandSymRefProjs]
    rw [List.map_map]
    have hcongr : (Ω₁.abs.map (RegionAbs.absId ∘ fun A =>
        let A' := A.expandSymRef σ σ₀ r τ₀
        if A.absId == ownerId then { A' with vals := A'.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] } else A')) =
        Ω₁.abs.map RegionAbs.absId :=
      List.map_congr_left fun B _ => by
        dsimp only [Function.comp_def, RegionAbs.expandSymRef]; split <;> rfl
    rw [hcongr, State.abs_map_absId_update hupd]
  have hpsi_rel_nonOwner : ∀ {B : RegionAbs}, B ∈ Ω₁.abs → B.absId ≠ ownerId →
      (∀ p ∈ B.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId) →
      ∀ projShrHeld : IProp GF,
        absProjShrInputs (GF := GF) γt S_sym' (B.expandSymRef σ σ₀ r τ₀).projs ∗ projShrHeld ⊢
          absProjShrInputs γt S_sym B.projs ∗ projShrHeld := by
    intro B hB₁ hoid hS_other projShrHeld
    have hp_own_mem : AbsProj.projLoans σ (.ref ρ_p τ₀') R_own ∈ A_owner.projs := by
      rw [hprojs_own]; simp
    obtain ⟨A₀, hA₀, hApeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA_own_mem₁)
    have hrm_own := hwf.projWF.projLoansRefRegionMatch A₀ hA₀ σ (.ref r τ₀) hsymB_τ (.ref ρ_p τ₀') R_own
      (hApeq ▸ hp_own_mem)
    dsimp only [tyRefRegionsMatch] at hrm_own
    have hr_own_mem : r ∈ (AbsProj.projLoans σ (.ref ρ_p τ₀') R_own).regions :=
      hrm_own.1.mpr (List.contains_iff_mem.mp hmem_ρp)
    have hno_own : ∀ p ∈ B.projs, p.isProjLoans = Bool.true → p.symId = σ →
        ∃ ρ₁ τ₁ R₁, p = .projLoans σ (.ref ρ₁ τ₁) R₁ ∧ R₁.contains ρ₁ = Bool.false := by
      intro p hp hpl hsym
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpl
      | projLoans σ₁' τ₁' R₁ =>
        dsimp only [AbsProj.symId] at hsym; subst σ₁'
        have heq_p := hrefs₁ B hB₁ τ₁' R₁ hp
        cases τ₁' with
        | ref ρ₁ τ₁ =>
          have hnr : r ∉ R₁ := projLoans_mem_regions_false_of_other_abs hnd_pl₁ habs_nodup₁
            hA_own_mem₁ hB₁ (by rw [hAid]; exact hoid) hp_own_mem rfl rfl hr_own_mem hp hpl rfl
          obtain ⟨B₀, hB₀, hBpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hB₁)
          have hrm_B := hwf.projWF.projLoansRefRegionMatch B₀ hB₀ σ (.ref r τ₀) hsymB_τ (.ref ρ₁ τ₁) R₁
            (hBpeq ▸ hp)
          dsimp only [tyRefRegionsMatch] at hrm_B
          have hnc : R₁.contains ρ₁ = Bool.false :=
            Bool.eq_false_iff.mpr fun hc => hnr (hrm_B.1.mpr (List.contains_iff_mem.mp hc))
          exact ⟨ρ₁, τ₁, R₁, rfl, hnc⟩
        | _ => cases heq_p
    dsimp only [RegionAbs.expandSymRef]
    exact BI.sep_mono (absProjShrInputs_expandSymRef_nonOwner (GF := GF) (by simp [hS_σ]) hno_own hS_other) .rfl
  ihave Habs_res : iprop(∃ (fracsOut' : AbsId → FracMap),
      ⌜(∀ ℓ', ℓ' ≠ ℓ → foldAbsFrac Ω'.abs fracsOut' ℓ' = foldAbsFrac Ω.abs fracsOut ℓ') ∧
       (if h.insideAbs then foldAbsFrac Ω'.abs fracsOut' ℓ = some q.half.toShrFrac
        else foldAbsFrac Ω'.abs fracsOut' ℓ = none)⌝ ∗
      OwnAbsList (GF := GF) γt M L' S' S_sym' ρ₂ fracsReq' fracsOut' Ω'.abs) $$ [Habs Htok_abs]
  · cases hia : h.insideAbs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      iapply (reorg_expandSymRef_abs_false (M := M) (L := L) (S := S) (hv := hv) hia hwf hwf' hlook
        hupd hσ_mem hsymB_τ hgb_τ₀ hno_ℓ_abs hA_own_mem₁ hAid habs_nodup hbacks hfracOut_none
        hq_req_none hS_σ hlv_eq hshr_eq hρ₂_back hS_other_abs hprojs_own hmem_ρp heq_τ₀'
        hno_other_own hhasOwn hmap_ids hpsi_rel_nonOwner)
      iexact Habs
    | true =>
      simp only [↓reduceIte]
      iapply (reorg_expandSymRef_abs_true (M := M) (L := L) (S := S) (hv := hv) hia hwf hwf' hlook
        hupd hσ_mem hsymB_τ hgb_τ₀ hno_ℓ_abs hno_ℓ_nbr_abs hA_own_mem₁ hAid habs_nodup habs_nodup₁
        hbacks hfracOut_none hq_req_none hS_σ hlv_eq hshr_eq hρ₂_back hS_other_abs hrefs₁ hprojs_own
        hmem_ρp heq_τ₀' hno_other_own hhasOwn hmap_ids hpsi_rel_nonOwner)
      iframe Habs Htok_abs
  icases Habs_res with ⟨%fracsOut', ⟨%hfold_abs_ne, %hfold_abs_ℓ⟩, Habs'⟩
  -- Shared-loan & agreement invariants for `Ω'`
  have huniq₁ : Ω₁.UniqueLoanShr :=
    expandSymRef_uniqueLoanShr_mid hall₁ hA_own_mem₁ hAid hwf'.uniqueLoanShr
  have hls_eq_states := expandSymRef_hls_eq_states (ownerId := ownerId) (ℓ := ℓ) (σ₀ := σ₀)
    habs_nodup hlook hupd hprojs₁
  have hfind_rel : ∀ ℓ' w₀, Ω.findSharedLoanVal? ℓ' = some w₀ →
      ∃ w₁, Ω'.findSharedLoanVal? ℓ' = some w₁ ∧
        (w₁ = w₀ ∨ ∃ vh_w, w₀.lookup vh_w = some (.symB σ (.ref r τ₀)) ∧ w₀.update vh_w w_new = some w₁) := by
    intro ℓ' w₀ hfw
    have hne_ℓ : ℓ' ≠ ℓ := fun he => by
      subst he; exact hfreshLoan (State.containsLoan_of_containsLoanShr (State.containsLoanShr_of_findSharedLoanVal?_self hwf.uniqueLoanShr hfw))
    dsimp only [Ω']
    rw [State.findSharedLoanVal?_expandSymRefProjs_ne hall₁ howner hne_ℓ]
    exact State.findSharedLoanVal?_update_of_countZero
      hwf.wf.allUniqueAbs hwf.uniqueLoanShr huniq₁ hlook hupd (fun _ => rfl) hw_nls_cnt hfw
  have hval' := expandSymRef_val_matches_shr
    (L' := L') (S' := S') (S_sym' := S_sym') (vars₂ := ρ₂.vars)
    (u_pl := u_pl) (hv := hv) (ℓ_pl := ℓ_pl) (r_sym := r_sym)
    hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf'.uniqueLoanShr huniq₁ hall₁ howner hlook hupd
    hfreshLoan hfresh₀ htop hσ_mem hne₀_σ hls_eq_states.1 hval hmatch_u hsz_u hρ₀_vars hρ_σ
    hρ_old_sym hS_σ hlv_eq hL'_self
    (fun ℓ' hne => by dsimp only [L']; rw [beq_false_of_ne hne]; rfl)
    hS'_self (fun ℓ' hne => ShrCtx.put_ne _ _ hne)
    (SymCtx.put_self _ _ _) (fun σ' hne => SymCtx.put_ne _ hne _)
  have hmk_eval : EvalValData Ω' ρ₂.vars (.mkSym σ₀ τ₀) (some hv) := by
    cases hb : τ₀.hasBorrows <;> simp only [Val.mkSym, hb, ↓reduceIte, Bool.false_eq_true]
    · rw [← hρ₀_vars]; exact .sym σ₀ τ₀
    · rw [← hρ₀_vars]; exact .symB σ₀ τ₀
  have hw_eval : EvalValData Ω' ρ₂.vars w_new (some hv) :=
    .borrowShr τ₀ (State.findSharedLoanVal?_expandSymRefProjs_self hwf'.uniqueLoanShr howner) hmk_eval
  have hagree_S : ShrCtxLocalEvalAgree qTargets Ω' ρ₂.vars S :=
    ShrCtxLocalEvalAgree.update_sym_hole hwf.uniqueLoanShr hagree hρ_σ
      (fun σ' hnf => hρ_old_sym σ' hnf) hw_eval hfind_rel
  have hagree' : ShrCtxLocalEvalAgree qTargets Ω' ρ₂.vars S' :=
    shrCtxLocalEvalAgree_put hagree_S (State.findSharedLoanVal?_expandSymRefProjs_self hwf'.uniqueLoanShr howner) hmk_eval
  imodintro
  iexists ρ₂
  isplitl []; · ipureintro; exact hwf'
  isplitl [Henv' Habs' Hpool' Hsb']
  · dsimp only [OwnStateFrameAt]
    iexists L', S', S_sym', uMap, fracsEnv', loanFracsEnv, fracsReq', fracsOut', f_pool', ls_pool'
    isplitl []
    · ipureintro
      exact ExtSymCtxPin.of_expandSymRef hExt hfresh₀ hupd fun σ_e hcs => by
        have hne₀ : σ_e ≠ σ₀ := fun he => hfresh₀ (he ▸ hcs)
        exact SymCtx.put_ne _ hne₀ _
    unfold OwnStateWith
    isplitl []
    · ipureintro
      have habs_nodup' : (Ω'.abs.map RegionAbs.absId).Nodup := by rw [hmap_ids]; exact habs_nodup
      obtain ⟨hsb_nd', hsb_dom', hproj_dom'⟩ :=
        expandSymRef_symBs_nodup_dom (S_sym' := S_sym') hwf.wf.allUniqueAbs hall₁ hsb_nd hsb_dom
          hproj_dom hlook hfresh₀ hupd howner hprojs₁
          (by dsimp only [S_sym']; rw [SymCtx.put_self]; rfl)
          (fun σ' hne => SymCtx.put_ne _ hne _)
      have hfold_loan : foldEnvFrac Ω'.env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv :=
        expandSymRef_foldLoan_eq loanFracsEnv hlook hupd
      refine ⟨habs_nodup', hsb_nd', hsb_dom', hproj_dom', hls_nodup', hpool_mem',
        fun ℓ' hc' => ?_, fun ℓ' h_ex => ?_, fun ℓ' B' hB' hcl' => ?_, fun ℓ' q' hqf => ?_,
        fun ℓ' hs => ?_, hval', hagree', fun ℓ' ℓ_pl' hLe => ?_, fun ℓ' us hSe => ?_⟩
      · by_cases he : ℓ' = ℓ
        · subst he; simp only [f_pool', beq_self_eq_true, ↓reduceIte]; exact optFracIsPos_some_toShrFrac q.half
        · simp only [f_pool', beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
          exact hpool_res ℓ' ((hls_eq_states.1 ℓ' he).mp hc')
      · have hne_ℓ : ℓ' ≠ ℓ := fun he => by
          subst he
          obtain ⟨id', u', hg', hc'⟩ := h_ex
          obtain ⟨id'', u'', hg'', hc''⟩ := (hls_eq_states.2.2.2.2.1 ℓ').mp ⟨id', u', hg', hc'⟩
          rw [hno_ℓ_ls_env id'' u'' hg''] at hc''; cases hc''
        have hfp_ne : f_pool' ℓ' = f_pool ℓ' := by
          simp only [f_pool', beq_false_of_ne hne_ℓ, Bool.false_eq_true, ↓reduceIte]
        dsimp only [FracMap.add]
        rw [hfp_ne, hfold_loan, show Ω'.env = Ω₁.env from rfl, hfold_env_ne ℓ' hne_ℓ, hfold_abs_ne ℓ' hne_ℓ]
        exact hshr_env ℓ' ((hls_eq_states.2.2.2.2.1 ℓ').mp h_ex)
      · by_cases he : ℓ' = ℓ
        · subst he
          have hBid_own : B'.absId = ownerId :=
            expandSymRef_abs_not_owner_no_loanShr habs_nodup hlook hupd hno_ℓ_ls_abs hB' hcl'
          have hreq_ℓ : fracsReq' B'.absId ℓ' = some q.toShrFrac := by simp [fracsReq', hBid_own]
          have hsum_ℓ : f_pool'.add ((foldEnvFrac Ω'.env fracsEnv').add (foldAbsFrac Ω'.abs fracsOut')) ℓ' =
              some q.toShrFrac := by
            have hfp_self : f_pool' ℓ' = some q.half.toShrFrac := by simp [f_pool']
            have h_ea : (foldEnvFrac Ω'.env fracsEnv').add (foldAbsFrac Ω'.abs fracsOut') ℓ' =
                some q.half.toShrFrac := by
              dsimp only [FracMap.add]
              cases hia : h.insideAbs with
              | false =>
                simp only [hia, Bool.false_eq_true, ↓reduceIte] at hfold_env_ℓ hfold_abs_ℓ
                rw [show Ω'.env = Ω₁.env from rfl, hfold_env_ℓ, hfold_abs_ℓ]; rfl
              | true =>
                simp only [hia, ↓reduceIte] at hfold_env_ℓ hfold_abs_ℓ
                rw [show Ω'.env = Ω₁.env from rfl, hfold_env_ℓ, hfold_abs_ℓ]; rfl
            dsimp only [FracMap.add] at h_ea ⊢
            change optQpAdd (f_pool' ℓ') _ = _
            rw [hfp_self, h_ea]
            simp [optQpAdd, ShrFrac.half_add_half]
          rw [hreq_ℓ, hsum_ℓ]; exact optQpLe_refl _
        · have hne_ℓ : ℓ' ≠ ℓ := he
          have hfp_ne : f_pool' ℓ' = f_pool ℓ' := by
            simp only [f_pool', beq_false_of_ne hne_ℓ, Bool.false_eq_true, ↓reduceIte]
          have hreq_ne : fracsReq' B'.absId ℓ' = fracsReq B'.absId ℓ' := by
            by_cases hoid : B'.absId = ownerId
            · simp only [fracsReq', hoid, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hne_ℓ, Bool.false_eq_true]
            · simp only [fracsReq', beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte]
          dsimp only [FracMap.add]
          rw [hreq_ne, hfp_ne, show Ω'.env = Ω₁.env from rfl, hfold_env_ne ℓ' hne_ℓ, hfold_abs_ne ℓ' hne_ℓ]
          dsimp only [Ω', State.expandSymRefProjs] at hB'
          rw [List.mem_map] at hB'
          obtain ⟨B, hB, rfl⟩ := hB'
          have hAid_eq : (let A' := B.expandSymRef σ σ₀ r τ₀
              if B.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else A').absId = B.absId := by
            dsimp only [RegionAbs.expandSymRef]; split <;> rfl
          obtain ⟨B₀, hB₀, hBid₀, hcl₀⟩ := expandSymRef_mem_ls_orig (ownerId := ownerId) (ℓ := ℓ)
            (σ := σ) (σ₀ := σ₀) (r := r) (τ₀ := τ₀) habs_nodup hlook hupd hne_ℓ hB hcl'
          rw [hAid_eq, ← hBid₀]
          exact hshr_abs ℓ' B₀ hB₀ hcl₀
      · have hne_ℓ : ℓ' ≠ ℓ := fun he => by
          subst he; exact hfreshLoan ((State.containsLoan_iff_five Ω ℓ').mpr (.inr (.inl (hqt ℓ' q' hqf).1)))
        have hfp_ne : f_pool' ℓ' = f_pool ℓ' := by
          simp only [f_pool', beq_false_of_ne hne_ℓ, Bool.false_eq_true, ↓reduceIte]
        refine ⟨(hls_eq_states.2.1 ℓ' hne_ℓ).mpr (hqt ℓ' q' hqf).1,
          fun hc => (hqt ℓ' q' hqf).2.1 ((hls_eq_states.1 ℓ' hne_ℓ).mp hc), ?_⟩
        dsimp only [FracMap.add]
        rw [hfp_ne, show Ω'.env = Ω₁.env from rfl, hfold_env_ne ℓ' hne_ℓ, hfold_abs_ne ℓ' hne_ℓ]
        exact (hqt ℓ' q' hqf).2.2
      · by_cases he : ℓ' = ℓ
        · subst he; rw [hS'_self]; rfl
        · dsimp only [S']; rw [ShrCtx.put_ne _ _ he]
          have hfp_ne : f_pool' ℓ' = f_pool ℓ' := by
            simp only [f_pool', beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
          dsimp only [FracMap.add] at hs
          rw [hfp_ne, show Ω'.env = Ω₁.env from rfl, hfold_env_ne ℓ' he, hfold_abs_ne ℓ' he] at hs
          exact hS ℓ' hs
      · have hne_ℓ : ℓ' ≠ ℓ := fun he => by subst he; exact hfreshLoan (hL_ext ℓ' ℓ_pl' hLe).1
        refine ⟨(hls_eq_states.2.2.2.1 ℓ' hne_ℓ).mpr (hL_ext ℓ' ℓ_pl' hLe).1,
          fun hc => (hL_ext ℓ' ℓ_pl' hLe).2.1 ((hls_eq_states.1 ℓ' hne_ℓ).mp hc),
          fun hc => (hL_ext ℓ' ℓ_pl' hLe).2.2.1 ((hls_eq_states.2.2.1 ℓ').mp hc),
          by dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; exact (hL_ext ℓ' ℓ_pl' hLe).2.2.2⟩
      · have hne_ℓ : ℓ' ≠ ℓ := fun he => by
          subst he; exact hfreshLoan ((State.containsLoan_iff_five Ω ℓ').mpr
            (.inr (.inl (hqt ℓ' _ (Option.isSome_iff_exists.mp (hS_ext ℓ' us hSe).1).choose_spec).1)))
        exact ⟨(hS_ext ℓ' us hSe).1, by dsimp only [S']; rw [ShrCtx.put_ne _ _ hne_ℓ]; exact (hS_ext ℓ' us hSe).2⟩
    · irevert Habs' Hsb'
      dsimp only [Ω', State.expandSymRefProjs]
      iintro Habs' Hsb'
      iframe Henv' Habs' Hpool' Hsb'
  · iexact Hwp

end ReorgConstructors

section ReorgCombinator

theorem reorgITreeM_sound_with_endShr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (hsub : ↑LLBC.Iris.syncN ⊆ M)
    (hendShr : ∀ {Ω Ω' : State} {ρ : SemEnv Eff} {h : Hole} {ℓ : Loan} {v : Val}
      {R : Type} {Φ_panic : IProp GF}
      {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R} {Φ : R → IProp GF},
      ReorgWF Ω ρ → Ω.lookup h = some (.loanShr ℓ v) → ¬Ω.containsBorrowShrRes ℓ →
      Ω.update h v = some Ω' → (h.insideAbs = Bool.true → Ω'.FreshLoan ℓ) → h.UniqueAbsIn Ω →
      ⊢ OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (applyReorgEndShrLoanITree Ω h k ρ) Φ -∗
        LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗
          OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ρ' S_sym_ext ∗
          LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ))
    {m : SymMode} {Ω Ω' : State} {ρ : SemEnv Eff} {R : Type} {Φ_panic : IProp GF}
    {k e : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R} {Φ : R → IProp GF}
    (hwf : ReorgWF Ω ρ)
    {hreorg : ReorgITreeM m Ω Ω' k e}
    (hnonNested : hreorg.IsNonNested) :
    ⊢ OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic (e ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗
        OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ) := by
  induction hnonNested generalizing ρ with
  | none =>
    iintro Hst Hwp; iapply LLBC.Iris.LUpd_intro; iexists ρ; isplitl []; · ipureintro; exact hwf
    · iframe Hst Hwp
  | seq _ _ ih₁ ih₂ =>
    iintro Hst Hwp
    ihave Hmid := (ih₁ hwf) $$ Hst Hwp
    imod Hmid with ⟨%ρ₁, %hwf₁, Hst₁, Hwp₁⟩
    iapply (ih₂ hwf₁) $$ Hst₁; iexact Hwp₁
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    iintro Hst Hwp
    ihave Hres := reorg_endSharedReservedBorrow_sound hwf hlook hv hnotInBor hnotInAbs hloan hupd $$ Hst
    imod Hres with ⟨%hwf', Hst'⟩
    iapply LLBC.Iris.LUpd_intro; iexists ρ; isplitl []; · ipureintro; exact hwf'
    · iframe Hst' Hwp
  | endSharedLoan hlook hno hupd hfresh huniq =>
    exact hendShr hwf hlook hno hupd hfresh huniq
  | activateReserved hloan hbor hloanNotAbs hborNotAbs
      hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty =>
    iintro Hst Hwp
    ihave Hres := reorg_activateReserved_sound hsub hwf hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty $$ Hst
    imod Hres with ⟨%hwf', Hst'⟩
    iapply LLBC.Iris.LUpd_intro; iexists ρ; isplitl []; · ipureintro; exact hwf'
    · iframe Hst' Hwp
  | expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    iintro Hst Hwp
    ihave Hres := reorg_expandPair_sound hwf hm hlook hfresh₀ hfresh₁ hne hupd huniq $$ Hst Hwp
    iapply LLBC.Iris.fupd_LUpd
    iexact Hres
  | expandSymPair hm hlook hfresh₀ hfresh₁ hne hupd huniq habsShr =>
    iintro Hst Hwp
    ihave Hres := reorg_expandSymPair_sound hwf hm hlook hfresh₀ hfresh₁ hne hupd huniq habsShr $$ Hst Hwp
    iapply LLBC.Iris.fupd_LUpd
    iexact Hres
  | expandSymRefMut hm hlook hnoBor hfreshLoan hfresh₀ hupd huniq howner huniqOwner hprojs hmemReg hnoOther hnotAbs =>
    iintro Hst Hwp
    ihave Hres := reorg_expandSymRefMut_sound hwf hm hlook hnoBor hfreshLoan hfresh₀ hupd huniq
      howner huniqOwner hprojs hmemReg hnoOther hnotAbs $$ Hst Hwp
    iapply LLBC.Iris.fupd_LUpd
    iexact Hres
  | expandSymRef hm hlook hflat hnoMut hfreshLoan hfresh₀ hupd huniq howner huniqOwner hhasOwn habsShr =>
    iintro Hst Hwp
    ihave Hres := reorg_expandSymRef_sound hwf hm hlook hflat hnoMut hfreshLoan hfresh₀ hupd huniq
      howner huniqOwner hhasOwn habsShr $$ Hst Hwp
    iapply LLBC.Iris.fupd_LUpd
    iexact Hres
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain huniq hty _ hnonNestedSlot =>
    exact reorg_endMutBorrow_sound hwf hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂
      hsize hplain huniq hty hnonNestedSlot
  | endAbstraction hm hA hnoLoans _ _ hrel hrelProjs hshr huniq =>
    exact reorg_endAbstraction_sound hwf hm hA hnoLoans hrel hrelProjs hshr huniq
  | congr _ heq ih =>
    iintro Hst Hwp
    irevert Hwp
    rw [heq ρ]
    iintro Hwp
    iapply (ih hwf) $$ Hst; iexact Hwp

/-- Unconditional Option A soundness of `ReorgITreeM` (`0` hooks!) on the non-nested fragment. -/
theorem reorgITreeM_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (hsub : ↑LLBC.Iris.syncN ⊆ M)
    {m : SymMode} {Ω Ω' : State} {ρ : SemEnv Eff} {R : Type} {Φ_panic : IProp GF}
    {k e : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R} {Φ : R → IProp GF}
    (hwf : ReorgWF Ω ρ)
    {hreorg : ReorgITreeM m Ω Ω' k e}
    (hnonNested : hreorg.IsNonNested) :
    ⊢ OwnStateFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic (e ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗
        OwnStateFrameAt γt M bMap qTargets L_ext S_ext Ω' ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ) :=
  reorgITreeM_sound_with_endShr hsub
    (fun hwf₀ hlook hnoBor hupd hfresh huniq => by
      dsimp only [applyReorgEndShrLoanITree]
      iintro Hst Hwp
      ihave Hres := reorg_endSharedLoan_sound hsub hwf₀ hlook hnoBor hupd hfresh huniq $$ Hst
      imod Hres with ⟨%hwf', Hst'⟩
      iapply LLBC.Iris.LUpd_intro; iexists _; isplitl []; · ipureintro; exact hwf'
      · iframe Hst' Hwp)
    hwf hnonNested

end ReorgCombinator

end LeanDev.LLBCSharp.IrisWP
