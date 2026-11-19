import LeanDev.LLBCSharp.IrisWP.OwnState
import LeanDev.LLBCSharp.IrisWP.PureReorgRelFacts
import LeanDev.LLBCSharp.StateWF.SemanticsLoanShr

/-!
# Reorganization Soundness (`ReorgSound`)

Bridges `ReorgHLLCM` transitions to Iris view shifts (`|={E}=>`) over `OwnStateFrame` / `OwnState`
and `HLLC.Iris.wp` rewriting on the HLLC continuation, while preserving `State.WF`,
`State.UniqueLoanShr`, `State.LoanShrClean`, `StateSymWT`, and `StateNoNestedRef`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: `OwnStateFrame` and Pure State Reorganization Invariants -/

section Invariants

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]

/-- Whole-state ownership parameterized by `(bMap, qTargets, L_ext, S_ext)` so callers (such as
    `StmtSound` carrying `EnvMatchesBMap env bMap` and external borrow pins) preserve frame and
    external-loan correspondence across `ReorgHLLCM` and `StateRelHLLC`. -/
def OwnStateFrameAt (E : CoPset) (prog_hllc : HLLC.Prog)
    (bMap : LLBCSharp.Var → Option PL.BlockId) (qTargets : FracMap)
    (L_ext : LLBCSharp.Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (Ω : State) (ρ : HLLCEnv) : IProp GF :=
  iprop(∃ (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
      (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed)
      (fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap)
      (fracsAbsReq fracsAbsOut : AbsId → FracMap)
      (f_pool : FracMap) (ls_pool : List LLBCSharp.Loan),
    OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ)

/-- Closed-call abbreviation of `OwnStateFrameAt` with empty `(L_ext, S_ext)` pins. -/
abbrev OwnStateFrame (E : CoPset) (prog_hllc : HLLC.Prog)
    (bMap : LLBCSharp.Var → Option PL.BlockId) (qTargets : FracMap)
    (Ω : State) (ρ : HLLCEnv) : IProp GF :=
  OwnStateFrameAt E prog_hllc bMap qTargets (fun _ => none) ShrCtx.empty Ω ρ

theorem OwnStateFrameAt.to_ownStateAt {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ ⊢
      OwnStateAt E prog_hllc qTargets L_ext S_ext Ω ρ := by
  unfold OwnStateFrameAt OwnStateAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, H⟩
  iexists L, S, uMap, bMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  iexact H

theorem OwnStateFrame.to_ownState {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {Ω : State} {ρ : HLLCEnv} :
    OwnStateFrame (GF := GF) E prog_hllc bMap FracMap.empty Ω ρ ⊢ OwnState E prog_hllc Ω ρ :=
  OwnStateFrameAt.to_ownStateAt

theorem OwnStateAt.exists_frame {E : CoPset} {prog_hllc : HLLC.Prog}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} :
    OwnStateAt (GF := GF) E prog_hllc qTargets L_ext S_ext Ω ρ ⊢
      ∃ bMap, OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω ρ := by
  unfold OwnStateAt OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %bMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, H⟩
  iexists bMap, L, S, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  iexact H

theorem OwnState.exists_frame {E : CoPset} {prog_hllc : HLLC.Prog}
    {Ω : State} {ρ : HLLCEnv} :
    OwnState (GF := GF) E prog_hllc Ω ρ ⊢
      ∃ bMap, OwnStateFrame E prog_hllc bMap FracMap.empty Ω ρ :=
  OwnStateAt.exists_frame

theorem OwnStateFrameAt.llbcInv {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ ⊢ LLBC.Iris.LLBCInv := by
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, H⟩
  iapply OwnStateWith.llbcInv; iexact H

theorem OwnStateFrame.llbcInv {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {Ω : State} {ρ : HLLCEnv} :
    OwnStateFrame (GF := GF) E prog_hllc bMap qTargets Ω ρ ⊢ LLBC.Iris.LLBCInv :=
  OwnStateFrameAt.llbcInv

theorem OwnStateFrameAt.congr_env {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ ρ' : HLLCEnv}
    (hnoTmp : ρ'.NoTmpVars)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ))
    (hid : ∀ id v, Ω id = some v → v.isBot = Bool.false →
      ρ'.lookup? (identToHLLC id) = ρ.lookup? (identToHLLC id))
    (hback : ∀ A ∈ Ω.abs, ρ'.lookup? (backVar A.absId) = ρ.lookup? (backVar A.absId)) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ ⊢
      OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω ρ' := by
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, H⟩
  iexists L, S, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  iapply (OwnStateWith.congr_env hnoTmp hsym hid hback) $$ H

theorem OwnStateFrame.congr_env {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {Ω : State} {ρ ρ' : HLLCEnv}
    (hnoTmp : ρ'.NoTmpVars)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ))
    (hid : ∀ id v, Ω id = some v → v.isBot = Bool.false →
      ρ'.lookup? (identToHLLC id) = ρ.lookup? (identToHLLC id))
    (hback : ∀ A ∈ Ω.abs, ρ'.lookup? (backVar A.absId) = ρ.lookup? (backVar A.absId)) :
    OwnStateFrame (GF := GF) E prog_hllc bMap qTargets Ω ρ ⊢
      OwnStateFrame E prog_hllc bMap qTargets Ω ρ' :=
  OwnStateFrameAt.congr_env hnoTmp hsym hid hback

end Invariants

/-- Whether `.sym σ τ` occurs anywhere inside `v`. -/
def valContainsSymWithTy : Val → SymId → Ty → Bool
  | .sym σ' τ', σ, τ => (σ' == σ) && (τ' == τ)
  | .pair v₀ v₁, σ, τ => valContainsSymWithTy v₀ σ τ || valContainsSymWithTy v₁ σ τ
  | .left v _ , σ, τ | .right v _, σ, τ
  | .borrowMut _ v, σ, τ | .loanShr _ v, σ, τ => valContainsSymWithTy v σ τ
  | _, _, _ => Bool.false

/-- Whether `.sym σ τ` occurs anywhere in `Ω` (`Ω.env` or `Ω.abs`). -/
def stateContainsSymWithTy (Ω : State) (σ : SymId) (τ : Ty) : Prop :=
  (∃ id v, Ω id = some v ∧ valContainsSymWithTy v σ τ = Bool.true) ∨
  (∃ A ∈ Ω.abs, ∃ v ∈ A.vals, valContainsSymWithTy v σ τ = Bool.true)

/-- Symbolic environment typing invariant matching `SemWF.sym_wt`: every `.sym σ τ` occurring
    in `Ω` binds a closed well-typed HLLC value of type `eraseTySharp τ` in `ρ`. -/
def StateSymWT (Ω : State) (ρ : HLLCEnv) : Prop :=
  ∀ σ τ, stateContainsSymWithTy Ω σ τ →
    ∃ hv, ρ.lookup? (symVar σ) = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp τ)

/-- Trivial symbolic-borrow predicate (retained for downstream compatibility now that
    `OwnValFrac (.sym σ τ)` supports arbitrary `τ`, including borrow-bearing types). -/
def valSymHasNoBorrows : Val → Bool
  | _ => Bool.true

/-- Allowed payload inside `.borrowMut` in region-abstraction values: plain/symbolic/ignored
    composites and `.loanShr` wrappers, forbidding `.bot`, `.loanMut`, `.borrowMut`, `.borrowShr`,
    and `.borrowRes`. -/
def absBorrowMutPayloadOK : Val → Bool
  | .lit _ | .sym _ _ | .ignored _ => Bool.true
  | .pair v₀ v₁ => absBorrowMutPayloadOK v₀ && absBorrowMutPayloadOK v₁
  | .left v _ | .right v _ | .loanShr _ v => absBorrowMutPayloadOK v
  | .bot _ | .loanMut _ _ | .borrowMut _ _ | .borrowShr _ _ | .borrowRes _ _ => Bool.false

/-- Every region-abstraction value in `A.vals` avoids nested loans/borrows under `borrowMut`. -/
def absValNoNestedRef : Val → Bool
  | .borrowMut _ v => absBorrowMutPayloadOK v
  | .left v _ | .right v _ | .loanShr _ v => absValNoNestedRef v
  | .pair v₀ v₁ => absValNoNestedRef v₀ && absValNoNestedRef v₁
  | .lit _ | .sym _ _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .bot _ => Bool.true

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

theorem _root_.LeanDev.LLBCSharp.State.WF.to_partial {Ω : State} (hwf : Ω.WF) :
    PartialStateWF Ω :=
  ⟨hwf.allUniqueAbs, hwf.noMixedLoans, hwf.uniqueSym, hwf.uniqueLoanMut, hwf.uniqueBorrowMut,
   hwf.noStackedLoanShr, hwf.envIsEnvVal, hwf.sharedLoansTyped⟩

/-- Combined pure reorganization invariant on `(Ω, ρ)`. -/
structure ReorgWF (Ω : State) (ρ : HLLCEnv) : Prop where
  wf : PartialStateWF Ω
  uniqueLoanShr : Ω.UniqueLoanShr
  loanShrClean : Ω.LoanShrClean
  envBorrowsHaveLoan : Ω.EnvBorrowsHaveLoan
  sharedLoansBorrowsHaveLoan : Ω.SharedLoansBorrowsHaveLoan
  symWT : StateSymWT Ω ρ
  noNestedRef : StateNoNestedRef Ω

/-! ## Section 2: Pure Helper Lemmas (`valContainsSymWithTy`, `StateNoNestedRef`, `hasVar_tmpVar`) -/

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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | lit _ | sym _ _ => rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    simp [absBorrowMutPayloadOK, ih₀ hp.1, ih₁ hp.2]
  | left v₀ _ ih | right v₀ _ ih => exact ih hp
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

theorem absBorrowMutPayloadOK_of_isPlainOrIgnored {v : Val}
    (hp : v.isPlainOrIgnored = Bool.true) :
    absBorrowMutPayloadOK v = Bool.true := by
  cases v with
  | ignored _ => rfl
  | _ => exact absBorrowMutPayloadOK_of_isPlainVal (by simpa [Val.isPlainOrIgnored] using hp)

theorem absValNoNestedRef_of_absBorrowMutPayloadOK {v : Val}
    (hv : absBorrowMutPayloadOK v = Bool.true) :
    absValNoNestedRef v = Bool.true := by
  induction v with
  | lit _ | sym _ _ | ignored _ => rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [absBorrowMutPayloadOK, Bool.and_eq_true] at hv
    simp [absValNoNestedRef, ih₀ hv.1, ih₁ hv.2]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih hv
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [absBorrowMutPayloadOK] at hv

theorem absValNoNestedRef_of_isPlainVal {v : Val}
    (hp : v.isPlainVal = Bool.true) :
    absValNoNestedRef v = Bool.true :=
  absValNoNestedRef_of_absBorrowMutPayloadOK (absBorrowMutPayloadOK_of_isPlainVal hp)

theorem absBorrowMutPayloadOK_substLoan {v : Val} (ℓ_new ℓ_old : Loan) :
    absBorrowMutPayloadOK (v.substLoan ℓ_new ℓ_old) = absBorrowMutPayloadOK v := by
  induction v with
  | lit _ | bot _ | ignored _ | sym _ _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowMut _ _ _ =>
    simp [Val.substLoan, absBorrowMutPayloadOK]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, absBorrowMutPayloadOK] using ih
  | pair _ _ ih₀ ih₁ =>
    simp [Val.substLoan, absBorrowMutPayloadOK, ih₀, ih₁]

theorem absBorrowMutPayloadOK_substSym {v w : Val} {σ : SymId}
    (hw : absBorrowMutPayloadOK w = Bool.true)
    (hv : absBorrowMutPayloadOK v = Bool.true) :
    absBorrowMutPayloadOK (Val.substSym σ w v) = Bool.true := by
  induction v with
  | sym _ _ =>
    simp only [Val.substSym]
    split
    · exact hw
    · exact hv
  | lit _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    simp only [absBorrowMutPayloadOK] at hv
    simpa [Val.substSym, absBorrowMutPayloadOK] using ih hv
  | pair _ _ ih₀ ih₁ =>
    simp only [absBorrowMutPayloadOK, Bool.and_eq_true] at hv
    simp [Val.substSym, absBorrowMutPayloadOK, ih₀ hv.1, ih₁ hv.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [absBorrowMutPayloadOK] at hv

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
  | lit _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hv
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ =>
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
  | lit _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp only at hupd <;> cases hupd
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [absBorrowMutPayloadOK] at hv

theorem plain_hasBorrows_false_props {v : Val}
    (hp : v.isPlainVal = Bool.true) (_hnb : v.ty.hasBorrows = Bool.false) :
    absValNoNestedRef v = Bool.true ∧ valSymHasNoBorrows v = Bool.true :=
  ⟨absValNoNestedRef_of_isPlainVal hp, rfl⟩

theorem plain_lookup_isPlainVal {v u : Val} {vh : ValHole}
    (hp : v.isPlainVal = Bool.true) (hlook : v.lookup vh = some u) :
    u.isPlainVal = Bool.true := by
  induction v generalizing vh with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hp
    · rw [Val.lookup_prepend] at hlook
      simp only [Val.isPlainVal, Bool.and_eq_true] at hp
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;> try contradiction
      · exact ih₀ hp.1 hlook
      · exact ih₁ hp.2 hlook
  | left v₀ _ ih | right v₀ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hp
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;> try contradiction
      exact ih hp hlook
  | lit _ | sym _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hp
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hv
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

theorem plain_update_isPlainVal {v w v' : Val} {vh : ValHole}
    (hp : v.isPlainVal = Bool.true) (hw_p : w.isPlainVal = Bool.true)
    (hupd : v.update vh w = some v') :
    v'.isPlainVal = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw_p
    · rw [Val.update_prepend] at hupd
      simp only [Val.isPlainVal, Bool.and_eq_true] at hp
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      · obtain ⟨v₀', hupd₀, rfl⟩ := hupd; simp [Val.isPlainVal, ih₀ hp.1 hupd₀, hp.2]
      · obtain ⟨v₁', hupd₁, rfl⟩ := hupd; simp [Val.isPlainVal, hp.1, ih₁ hp.2 hupd₁]
  | left v₀ _ ih | right v₀ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw_p
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd; simpa [Val.isPlainVal] using ih hp hupd₀
  | lit _ | sym _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact hw_p
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp only at hupd <;> cases hupd
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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

theorem TranslateValHLLC.hasVar_tmpVar_false {Ω : State} {v : Val} {e : HLLC.Expr}
    (htr : TranslateValHLLC Ω v e) (j : Nat) :
    e.hasVar (tmpVar j) = Bool.false := by
  induction htr with
  | lit _ | bot _ | loanMut _ _ | ignored _ => rfl
  | sym σ _ => simp [HLLC.Expr.hasVar, symVar_ne_tmpVar σ j]
  | pair _ _ ih₀ ih₁ => simp [HLLC.Expr.hasVar, ih₀, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih
  | borrowShr _ _ _ ih | borrowRes _ _ _ ih => exact ih

theorem holeUpdateExprHLLC_hasVar_tmpVar_false {h : Hole} {rhs : HLLC.Expr} {x : Var}
    {e_upd : HLLC.Expr} {j : Nat} (hrhs : rhs.hasVar (tmpVar j) = Bool.false)
    (hu : holeUpdateExprHLLC h rhs = some (x, e_upd)) :
    e_upd.hasVar (tmpVar j) = Bool.false := by
  induction h generalizing rhs x e_upd with
  | id _ =>
    dsimp only [holeUpdateExprHLLC] at hu
    cases hu; exact hrhs
  | abs _ _ => simp [holeUpdateExprHLLC] at hu
  | step h₀ δ ih =>
    cases δ with
    | fst =>
      dsimp only [holeUpdateExprHLLC] at hu
      cases he : holeToExprHLLC h₀ with
      | none => rw [he] at hu; cases hu
      | some eh =>
        rw [he] at hu
        exact ih (by simp [HLLC.Expr.hasVar, hrhs, hasVar_tmpVar_holeToExprHLLC_false he j]) hu
    | snd =>
      dsimp only [holeUpdateExprHLLC] at hu
      cases he : holeToExprHLLC h₀ with
      | none => rw [he] at hu; cases hu
      | some eh =>
        rw [he] at hu
        exact ih (by simp [HLLC.Expr.hasVar, hasVar_tmpVar_holeToExprHLLC_false he j, hrhs]) hu
    | left =>
      dsimp only [holeUpdateExprHLLC] at hu
      exact ih (by simpa [HLLC.Expr.hasVar] using hrhs) hu
    | right =>
      dsimp only [holeUpdateExprHLLC] at hu
      exact ih (by simpa [HLLC.Expr.hasVar] using hrhs) hu
    | borrowMut | loanShr =>
      dsimp only [holeUpdateExprHLLC] at hu
      exact ih hrhs hu

theorem BindShrReleasesHLLC.hasVar_tmpVar_false {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {k k_shr : HLLC.Expr} {j : Nat}
    (hshr : BindShrReleasesHLLC Ω_rem shrPairs k k_shr)
    (hk : k.hasVar (tmpVar j) = Bool.false) :
    k_shr.hasVar (tmpVar j) = Bool.false := by
  induction hshr with
  | nil _ => exact hk
  | cons he _ ih =>
    simp [HLLC.Expr.hasVar, TranslateValHLLC.hasVar_tmpVar_false he j, ih hk]

private theorem BindShrReleasesHLLC.findSharedLoanVal?_of_mem {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {k k_shr : HLLC.Expr}
    (hshr : BindShrReleasesHLLC Ω_rem shrPairs k k_shr)
    {q : Unnamed × Loan × Ty} (hq : q ∈ shrPairs) :
    ∃ w, Ω_rem.findSharedLoanVal? q.2.1 = some w := by
  induction hshr with
  | nil _ => cases hq
  | @cons _ _ _ _ _ _ _ he _ ih =>
    rcases List.mem_cons.mp hq with rfl | hm
    · cases he with | borrowShr _ hfind _ => exact ⟨_, hfind⟩
    · exact ih hm

theorem ReorgHLLCM.hasVar_tmpVar_false {m : SymMode} {Ω Ω' : State} {k e : HLLC.Expr}
    (hreorg : ReorgHLLCM m Ω Ω' k e) (hk : ∀ j, k.hasVar (tmpVar j) = Bool.false) :
    ∀ j, e.hasVar (tmpVar j) = Bool.false := by
  induction hreorg with
  | none => exact hk
  | seq _ _ ih₁ ih₂ => exact fun j => ih₁ (fun j' => ih₂ hk j') j
  | endSharedReservedBorrow | activateReserved | endSharedLoan => exact hk
  | @expandPair Ω _ h _ σ₀ σ₁ _ _ k _ _ _ _ _ _ _ =>
    intro j
    dsimp only [applyReorgExpandPair]
    have heh : ((holeToExprStateHLLC Ω h).getD (.val (.lit .unit))).hasVar (tmpVar j) = Bool.false := by
      cases he : holeToExprStateHLLC Ω h with
      | none => rfl
      | some ev => exact hasVar_tmpVar_holeToExprStateHLLC_false he j
    simp [HLLC.Expr.hasVar, heh, hk j]
  | @endMutBorrow Ω Ω₁ Ω' h_loan h_borrow ℓ τ v k hloan hbor _ _ _ hupd₁ hupd₂ _ _ _ _ =>
    intro j
    dsimp only [applyReorgEndMut]
    cases he : holeToExprStateHLLC Ω h_borrow with
    | none => exact hk j
    | some e_v =>
      have hev := hasVar_tmpVar_holeToExprStateHLLC_false he j
      cases hroot : h_loan.root with
      | id id_l =>
        dsimp only
        cases hu : holeUpdateExprHLLC h_loan e_v with
        | none => exact hk j
        | some p => simp [HLLC.Expr.hasVar, holeUpdateExprHLLC_hasVar_tmpVar_false hev hu, hk j]
      | abs absId idx =>
        dsimp only
        rw [hloan, hbor]
        cases hA : Ω.findAbs? absId with
        | none => exact hk j
        | some A =>
          dsimp only
          rw [hupd₁]; dsimp only; rw [hupd₂]; dsimp only
          cases hA' : Ω'.findAbs? absId with
          | none => exact hk j
          | some A' =>
            by_cases hj0 : j = 0
            · subst hj0
              have hne_0 : (tmpVar 0 == tmpVar 0) = Bool.true := by simp
              have hlam : (HLLC.Expr.lam (tmpVar 0)
                  (letTuple ((List.range A'.numLoansMut).map (fun i => tmpVar (1 + i)))
                    (.var (tmpVar 0))
                    (.app (.var (backVar absId))
                      (mkTupleExpr (A.loansMutTyped.map (lookupLoanExpr
                        (((ℓ, eraseTySharp τ), e_v) ::
                          (A'.loansMutTyped.zip ((List.range A'.numLoansMut).map
                            (fun i => tmpVar (1 + i)))).map (fun (q, x) => (q, HLLC.Expr.var x)))))))
                    (1 + A'.numLoansMut))).hasVar (tmpVar 0) = Bool.false := by
                simp [HLLC.Expr.hasVar]
              exact Bool.or_eq_false_iff.mpr ⟨hlam, by simp [hk 0]⟩
            · simp only [HLLC.Expr.hasVar]
              have hne0 : (tmpVar 0 == tmpVar j) = Bool.false :=
                beq_false_of_ne (mt tmpVar_inj.mp (Ne.symm hj0))
              have hne_rem :
                  let m' := A'.numLoansMut
                  let remVars := (List.range m').map (fun i => tmpVar (1 + i))
                  let remTable := (A'.loansMutTyped.zip remVars).map (fun (q, x) => (q, HLLC.Expr.var x))
                  let fullTable := ((ℓ, eraseTySharp τ), e_v) :: remTable
                  let fullArgs : List HLLC.Expr := A.loansMutTyped.map (lookupLoanExpr fullTable)
                  (letTuple remVars (.var (tmpVar 0)) (.app (.var (backVar absId)) (mkTupleExpr fullArgs)) (1 + m')).hasVar (tmpVar j) =
                    Bool.false := by
                intro m' remVars remTable fullTable fullArgs
                by_cases hlt : j < 1 + m'
                · refine letTuple_hasVar_false remVars _ _ (1 + m')
                    (by simp [HLLC.Expr.hasVar, hne0]) (Or.inl ?_)
                  exact List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩
                · refine letTuple_hasVar_false remVars _ _ (1 + m')
                    (by simp [HLLC.Expr.hasVar, hne0]) (Or.inr ?_)
                  simp only [HLLC.Expr.hasVar, beq_false_of_ne (backVar_ne_tmpVar absId j), Bool.false_or]
                  refine hasVar_mkTupleExpr_false fullArgs (tmpVar j) fun a ha => ?_
                  rcases List.mem_map.mp ha with ⟨q, _, rfl⟩
                  refine hasVar_lookupLoanExpr_false fullTable q (tmpVar j) fun entry hentry => ?_
                  rcases List.mem_cons.mp hentry with rfl | hmem_rem
                  · exact hev
                  · rcases List.mem_map.mp hmem_rem with ⟨⟨q', x⟩, hzip, rfl⟩
                    rcases List.mem_map.mp (List.of_mem_zip hzip).2 with ⟨i, hi, rfl⟩
                    rw [List.mem_range] at hi
                    exact beq_false_of_ne (mt tmpVar_inj.mp (by omega))
              simp [hne_rem, hk j]
  | @endAbstraction Ω Ω' A pairs shrPairs k k_shr _ _ hrel hshr _ =>
    intro j
    dsimp only [applyReorgEndAbs]
    refine letTuple_hasVar_false _ _ _ 1
      (by simp [HLLC.Expr.hasVar, beq_false_of_ne (backVar_ne_tmpVar A.absId j)])
      (Or.inr ?_)
    have hk' := BindShrReleasesHLLC.hasVar_tmpVar_false hshr (hk j)
    clear hrel hshr
    induction pairs with
    | nil => exact hk'
    | cons p rest ih =>
      rcases p with ⟨u, σ, τ⟩
      simp [HLLC.Expr.hasVar, beq_false_of_ne (symVar_ne_tmpVar σ j), ih]

end PureHelpers

/-! ## Section 3: Hole ↔ HLLC Evaluation & LLBC Ghost-State Helpers -/

section HoleAndLLBCHelpers

theorem evalHolePrev?_eq_hllcValLookup? {ρ : HLLCEnv} {h : Hole} {id : Ident} {hv_root : HLLC.Val}
    (hr : h.root = .id id) (hρ : ρ.lookup? (identToHLLC id) = some hv_root) :
    evalHolePrev? ρ h = hllcValLookup? hv_root (holeToValHole h) := by
  induction h with
  | id x =>
    simp only [Hole.root, HoleRoot.id.injEq] at hr; subst hr
    simpa [evalHolePrev?, holeToValHole, hllcValLookup?] using hρ
  | abs _ _ => cases hr
  | step h δ ih =>
    have ih' := ih hr
    cases δ <;> simp only [evalHolePrev?, holeToValHole, hllcValLookup?, ih'] <;>
      cases hlk : hllcValLookup? hv_root (holeToValHole h) with
      | none => rfl
      | some w =>
        cases w <;> rfl

theorem holeUpdateVal?_eq_hllcValUpdate? {ρ : HLLCEnv} {h : Hole} {id : Ident}
    {hv_root hu rhs hv' : HLLC.Val}
    (hr : h.root = .id id) (hρ : ρ.lookup? (identToHLLC id) = some hv_root)
    (hlook : hllcValLookup? hv_root (holeToValHole h) = some hu)
    (hupd : hllcValUpdate? hv_root (holeToValHole h) rhs = some hv') :
    holeUpdateVal? ρ h rhs = some (id, hv') := by
  induction h generalizing rhs hv' hu with
  | id x =>
    simp only [Hole.root, HoleRoot.id.injEq] at hr; subst hr
    simp only [holeToValHole, hllcValUpdate?, Option.some.injEq] at hupd; subst hupd
    rfl
  | abs _ _ => cases hr
  | step h δ ih =>
    have hprev : evalHolePrev? ρ h = hllcValLookup? hv_root (holeToValHole h) :=
      evalHolePrev?_eq_hllcValLookup? hr hρ
    cases δ with
    | borrowMut | loanShr => exact ih hr hlook hupd
    | fst =>
      dsimp only [holeToValHole, hllcValLookup?] at hlook
      dsimp only [holeToValHole, hllcValUpdate?] at hupd
      cases hlk : hllcValLookup? hv_root (holeToValHole h) with
      | none => rw [hlk] at hlook; cases hlook
      | some w =>
        rw [hlk] at hlook hupd
        cases w with
        | pair p₀ p₁ =>
          dsimp only [holeUpdateVal?]; rw [hprev, hlk]
          exact ih hr hlk hupd
        | lit _ | inl _ | inr _ | lam _ _ => cases hlook
    | snd =>
      dsimp only [holeToValHole, hllcValLookup?] at hlook
      dsimp only [holeToValHole, hllcValUpdate?] at hupd
      cases hlk : hllcValLookup? hv_root (holeToValHole h) with
      | none => rw [hlk] at hlook; cases hlook
      | some w =>
        rw [hlk] at hlook hupd
        cases w with
        | pair p₀ p₁ =>
          dsimp only [holeUpdateVal?]; rw [hprev, hlk]
          exact ih hr hlk hupd
        | lit _ | inl _ | inr _ | lam _ _ => cases hlook
    | left =>
      dsimp only [holeToValHole, hllcValLookup?] at hlook
      dsimp only [holeToValHole, hllcValUpdate?] at hupd
      cases hlk : hllcValLookup? hv_root (holeToValHole h) with
      | none => rw [hlk] at hlook; cases hlook
      | some w =>
        rw [hlk] at hlook hupd
        cases w with
        | inl a => exact ih hr hlk hupd
        | lit _ | pair _ _ | inr _ | lam _ _ => cases hlook
    | right =>
      dsimp only [holeToValHole, hllcValLookup?] at hlook
      dsimp only [holeToValHole, hllcValUpdate?] at hupd
      cases hlk : hllcValLookup? hv_root (holeToValHole h) with
      | none => rw [hlk] at hlook; cases hlook
      | some w =>
        rw [hlk] at hlook hupd
        cases w with
        | inr b => exact ih hr hlk hupd
        | lit _ | pair _ _ | inl _ | lam _ _ => cases hlook

theorem holeUpdateExprHLLC_ne_none {h : Hole} (hna : h.insideAbs = Bool.false)
    (rhs : HLLC.Expr) : ∃ x_root e_upd, holeUpdateExprHLLC h rhs = some (x_root, e_upd) := by
  induction h generalizing rhs with
  | id x => exact ⟨identToHLLC x, rhs, rfl⟩
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h δ ih =>
    have hna' : h.insideAbs = Bool.false := hna
    have ⟨eh, heh⟩ := holeToExprHLLC_ne_none hna'
    cases δ <;> simp only [holeUpdateExprHLLC, heh] <;> exact ih hna' _

theorem holeToExprStateHLLC_ne_none_borrowMut {Ω : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hna : h.insideAbs = Bool.false) (hbor : Ω.lookup h = some (.borrowMut ℓ v)) :
    ∃ e_v, holeToExprStateHLLC Ω h = some e_v := by
  have ⟨eh, heh⟩ := holeToExprHLLC_ne_none hna
  dsimp only [holeToExprStateHLLC]
  rw [hbor]; dsimp only [Option.map_some, Val.stripLoans]
  cases v with
  | sym σ _ => exact ⟨_, rfl⟩
  | _ => exact ⟨eh, heh⟩

theorem wp_substMany_holeToExprStateHLLC_borrowMut {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ : HLLCEnv}
    {h : Hole} {id : Ident} {ℓ : Loan} {v : Val} {f_v : FracMap}
    {v_in_llbc : LLBC.Val} {hv_root hv_v : HLLC.Val} {e_v : HLLC.Expr}
    (hr : h.root = .id id) (hbor : Ω.lookup h = some (.borrowMut ℓ v))
    (htr : holeToExprStateHLLC Ω h = some e_v)
    (hρ : ρ.lookup? (identToHLLC id) = some hv_root)
    (hlk_hv : hllcValLookup? hv_root (holeToValHole h) = some hv_v) :
    OwnValFrac (GF := GF) L S ρ f_v v v_in_llbc hv_v ⊢
      ⌜∀ Φ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog (e_v.substMany ρ) Φ = iprop(|={E}=> Φ (.val hv_v))⌝ := by
  have hprev : evalHolePrev? ρ h = some hv_v :=
    (evalHolePrev?_eq_hllcValLookup? hr hρ).trans hlk_hv
  have hmap : (Ω.lookup h).map Val.stripLoans = some (.borrowMut ℓ v) := by
    simp [hbor, Val.stripLoans]
  cases v with
  | sym σ τ =>
    dsimp only [OwnValFrac, OwnValLoanFrac]
    iintro ⟨%_, %hσ, %_⟩
    ipureintro; intro Φ
    refine wp_substMany_holeToExprStateHLLC htr
      (fun _ _ hs => by rw [hmap] at hs; cases hs)
      (fun _ σ' _ hb => by rw [hmap] at hb; cases hb; exact hσ)
      (fun _ _ => hprev) Φ
  | _ =>
    iintro _
    ipureintro; intro Φ
    refine wp_substMany_holeToExprStateHLLC htr
      (fun _ _ hs => by rw [hmap] at hs; cases hs)
      (fun _ _ _ hb => by rw [hmap] at hb; cases hb)
      (fun _ _ => hprev) Φ

theorem llbcInvBody_move_borrowMut_to_anon {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    {loc : LLBC.Iris.RtLoc} {v_loc v_loc' v_in : LLBC.Val}
    {vh : LLBC.ValHole} {ℓ_pl : LLBC.Loan} {τ_bot : LLBC.Ty}
    (hlook : v_loc.lookup vh = some (.borrowMut ℓ_pl v_in))
    (hupd : v_loc.update vh (.bot τ_bot) = some v_loc')
    (hsz : τ_bot.sizeof = 1)
    (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} LLBC.Iris.LLBCInvBody -∗ (loc ↦llbc v_loc) ==∗
      LLBC.Iris.LLBCInvBody ∗ ∃ u_anon : LLBC.Unnamed,
        (loc ↦llbc v_loc') ∗ (u_anon ↦anon (.borrowMut ℓ_pl v_in)) := by
  unfold LLBC.Iris.LLBCInvBody
  iintro ⟨%Ω_llbc, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hpt
  icases LLBC.Iris.pointsToLoc_lookup $$ Hloc Hpt with %hget
  let u_anon := Ω_llbc.freshAnon
  have hfresh : Ω_llbc (.anon u_anon) = none := Ω_llbc.get?_freshAnon
  have hne : LLBC.Iris.RtLoc.anon u_anon ≠ loc := fun heq => by
    rw [← heq, hfresh] at hget; cases hget
  have hfresh' : (Ω_llbc.set loc v_loc') (.anon u_anon) = none := by
    rw [LLBC.Iris.RtStateLLBC.set_ne _ _ hne, hfresh]
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof :=
    LLBC.Val.update_sizeof_eq hlook hupd (by simp [LLBC.Val.sizeof, hsz])
  imod (LLBC.Iris.pointsToLoc_update v_loc') $$ Hloc Hpt with ⟨Hloc₁, Hpt'⟩
  imod (LLBC.Iris.pointsToAnon_alloc (.borrowMut ℓ_pl v_in) hfresh') $$ Hloc₁ with ⟨Hloc₂, Hanon⟩
  imodintro
  have hcells_acc := LLBC.Iris.ownStateCells_insert_acc (GF := GF) (addrof := addrof) hget
  unfold LLBC.Iris.locCells at hcells_acc
  icases hcells_acc $$ Hcells with ⟨⟨Hsz, Hv⟩, Hclose_s⟩
  icases LLBC.Iris.valCellsOpt_lookup_acc vh hlook hnotShr $$ Hv with ⟨Hbor, Hclose_v⟩
  icases LLBC.Iris.valCellsOpt_borrowMut_to_bot hsz $$ Hbor with ⟨Hbot, Hv_in⟩
  isplitr [Hpt' Hanon]
  · iexists ((Ω_llbc.set loc v_loc').set (.anon u_anon) (.borrowMut ℓ_pl v_in)), m_addr, addrof
    have hwf' : LLBC.Iris.LLBCInvWF ((Ω_llbc.set loc v_loc').set (.anon u_anon) (.borrowMut ℓ_pl v_in))
        m_addr addrof :=
      ⟨(hwf.move_to_anon hget hlook hupd).loc_isLLBC, hwf.addr_sound⟩
    iframe Hloc₂ Haddr
    isplit; · ipureintro; exact hwf'
    · iapply (LLBC.Iris.ownStateCells_insert hfresh').mpr
      isplitl [Hv_in]
      · unfold LLBC.Iris.locCells LLBC.Iris.locSizeTok LLBC.Iris.RtLoc.toAddr? LLBC.Iris.valCellsOpt
          LLBC.Iris.valCellsNoAddr
        isplitl []; · ipureintro; trivial
        · iexact Hv_in
      · iapply Hclose_s $$ %v_loc'
        rw [hsz_loc']; iframe Hsz
        iapply Hclose_v $$ %(.bot τ_bot) %v_loc' [] Hbot
        ipureintro; exact ⟨by simp [LLBC.Val.sizeof, hsz], hupd⟩
  · iexists u_anon; iframe Hpt' Hanon

theorem llbcInv_move_borrowMut_to_anon {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {loc : LLBC.Iris.RtLoc} {v_loc v_loc' v_in : LLBC.Val}
    {vh : LLBC.ValHole} {ℓ_pl : LLBC.Loan} {τ_bot : LLBC.Ty}
    (hlook : v_loc.lookup vh = some (.borrowMut ℓ_pl v_in))
    (hupd : v_loc.update vh (.bot τ_bot) = some v_loc')
    (hsz : τ_bot.sizeof = 1)
    (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ (loc ↦llbc v_loc) ={E}=∗
      ∃ u_anon : LLBC.Unnamed,
        (loc ↦llbc v_loc') ∗ (u_anon ↦anon (.borrowMut ℓ_pl v_in)) :=
  LLBC.Iris.llbcInv_open hsub (llbcInvBody_move_borrowMut_to_anon hlook hupd hsz hnotShr)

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
    {Ω Ω' : State} {A : RegionAbs} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hΩ : PartialStateWF Ω) (hA : Ω.findAbs? A.absId = some A)
    (hrel : ReleaseAbsValsHLLC (Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs)
    (_huniq : Ω.UniqueAbsAt A.absId) : PartialStateWF Ω' := by
  have h_all : Ω'.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [hrel.abs_eq]; exact hΩ.allUniqueAbs.removeAbs A.absId
  have h_noMixed : Ω'.NoMixedLoans := fun ℓ hshr => by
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
  have h_sym : Ω'.UniqueSym := fun σ' => by
    rw [atMostOneSym_iff]; rcases (atMostOneSym_iff).mp (hΩ.uniqueSym σ') with ⟨hc, hp, ha, hcr⟩
    have hle := absSumCnt_removeAbs_le (Val.countSym σ') Ω.abs A.absId
    exact hrel.preserves_atMostOneSym σ' ⟨hc, hp, Nat.le_trans hle ha, fun ⟨he, ha'⟩ => hcr ⟨he, Nat.le_trans ha' hle⟩⟩
  have h_lm : Ω'.UniqueLoanMut := fun ℓ' => by
    rw [atMostOneLoanMut_iff]; rcases (atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ') with ⟨hc, hp, ha, hcr⟩
    have hle := absSumCnt_removeAbs_le (Val.countLoanMut ℓ') Ω.abs A.absId
    exact hrel.preserves_atMostOneLoanMut ℓ' ⟨hc, hp, Nat.le_trans hle ha, fun ⟨he, ha'⟩ => hcr ⟨he, Nat.le_trans ha' hle⟩⟩
  have h_bm : Ω'.UniqueBorrowMut := fun ℓ' => by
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
  exact ⟨h_all, h_noMixed, h_sym, h_lm, h_bm,
    hrel.preserves_noStackedLoanShr (hΩ.noStackedLoanShr.removeAbs A.absId),
    hrel.preserves_envIsEnvVal (hΩ.envIsEnvVal.removeAbs A.absId),
    hrel.preserves_sharedLoansTyped fun ℓ' => by
      obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
      have hfind := absSumCnt_removeAbs_add_of_find (Val.badBorrowShrResTy ℓ' τ_ref) (As := Ω.abs) hA
      have := hzb.2; exact ⟨τ_ref, hzl.of_removeAbs A.absId, hzb.of_removeAbs A.absId, by omega⟩⟩

theorem ReorgHLLCM.preserves_partialWF {m : SymMode} {Ω Ω' : State} {k e : HLLC.Expr}
    (hΩ : PartialStateWF Ω) (hreorg : ReorgHLLCM m Ω Ω' k e) : PartialStateWF Ω' := by
  induction hreorg with
  | none => exact hΩ
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hΩ)
  | endMutBorrow hloan hbor _ hnotInAbs hvalid hupd₁ hupd₂ _ _ huniq hty =>
    exact hΩ.preserves_endMutBorrow hloan hbor hnotInAbs hvalid hupd₁ hupd₂ huniq hty
  | endSharedReservedBorrow hlook hv _ hnotInAbs _ hupd =>
    exact hΩ.preserves_endSharedReservedBorrow hv hnotInAbs hlook hupd
  | endSharedLoan hlook _ hupd _ huniq =>
    exact hΩ.preserves_endSharedLoan hlook hupd huniq
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ =>
    exact hΩ.preserves_activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂
  | expandPair _ hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact hΩ.preserves_expandPair hlook hfresh₀ hfresh₁ hne hupd huniq
  | endAbstraction _ hA hrel _ huniq =>
    exact hΩ.preserves_endAbstraction hA hrel huniq

theorem ReorgWF.step_stateWF_loanShr {m : SymMode} {Ω Ω' : State} {ρ : HLLCEnv} {k e : HLLC.Expr}
    (hwf : ReorgWF Ω ρ) (hreorg : ReorgHLLCM m Ω Ω' k e) :
    PartialStateWF Ω' ∧ Ω'.UniqueLoanShr ∧ Ω'.LoanShrClean ∧
      Ω'.EnvBorrowsHaveLoan ∧ Ω'.SharedLoansBorrowsHaveLoan := by
  have h1 := ReorgHLLCM.preserves_partialWF hwf.wf hreorg
  obtain ⟨_, h2, h3⟩ := hreorg.preserves_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨h4, h5⟩ := hreorg.preserves_borrowsHaveLoan hwf.uniqueLoanShr
    hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  exact ⟨h1, h2, h3, h4, h5⟩

theorem StateSymWT.congr_env_nonSym {Ω : State} {ρ ρ' : HLLCEnv}
    (hwt : StateSymWT Ω ρ) (hρ : ∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    StateSymWT Ω ρ' := fun σ τ hc => by
  rw [hρ σ]; exact hwt σ τ hc

theorem ReorgWF.preserves_endSharedReservedBorrow {Ω Ω' : State} {ρ : HLLCEnv}
    {h h_loan : Hole} {ℓ : Loan} {v v' : Val} {k : HLLC.Expr}
    (hwf : ReorgWF Ω ρ)
    (hlook : Ω.lookup h = some v) (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v')) (hupd : Ω.update h (.bot v.ty) = some Ω') :
    ReorgWF Ω' ρ := by
  have hreorg : ReorgHLLCM .llbcSharp Ω Ω' k k :=
    .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.step_stateWF_loanShr hreorg
  refine ⟨h1, h2, h3, h4, h5, fun σ τ hc => ?_, ?_⟩
  · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with h₀ | hbot
    · exact hwf.symWT σ τ h₀
    · simp [valContainsSymWithTy] at hbot
  · exact hwf.noNestedRef.update hwf.wf.allUniqueAbs
      (fun _ => rfl) (fun hia => by rw [hnotInAbs] at hia; cases hia) hupd

theorem ReorgWF.preserves_activateReserved {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {ρ : HLLCEnv}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ τ_b : Ty} {v : Val} {k : HLLC.Expr}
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
  have hreorg : ReorgHLLCM .llbcSharp Ω Ω' k k :=
    .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.step_stateWF_loanShr hreorg
  have hall₃ : Ω₃.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₁]; exact hwf.wf.allUniqueAbs
  refine ⟨h1, h2, h3, h4, h5, fun σ τ' hc => ?_, ?_⟩
  · rcases stateContainsSymWithTy_of_update hall₃ hupd₂ hc with hc₃ | hlm
    · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd₁ hc₃ with h₀ | hbm
      · exact hwf.symWT σ τ' h₀
      · exact hwf.symWT σ τ' (stateContainsSymWithTy_of_lookup hloan (by simpa [valContainsSymWithTy] using hbm))
    · simp [valContainsSymWithTy] at hlm
  · have hnn₃ : StateNoNestedRef Ω₃ :=
      hwf.noNestedRef.update hwf.wf.allUniqueAbs (fun _ => rfl)
        (fun hia => by rw [hborNotAbs] at hia; cases hia) hupd₁
    exact hnn₃.update hall₃ (fun _ => rfl) (fun hia => by rw [hloanNotAbs] at hia; cases hia) hupd₂

theorem ReorgWF.preserves_endMutBorrow {Ω Ω₁ Ω' : State} {ρ ρ' : HLLCEnv}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val} {k : HLLC.Expr}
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
    (hρ : ∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    ReorgWF Ω' ρ' := by
  have hreorg : ReorgHLLCM .llbcSharp Ω Ω' k (applyReorgEndMut Ω h_loan h_borrow k) :=
    .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.step_stateWF_loanShr hreorg
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₁]; exact hwf.wf.allUniqueAbs
  refine ⟨h1, h2, h3, h4, h5, StateSymWT.congr_env_nonSym (fun σ τ' hc => ?_) hρ, ?_⟩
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

theorem ReorgWF.preserves_expandPair {m : SymMode} {Ω Ω' : State} {ρ : HLLCEnv}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {k : HLLC.Expr}
    {hv₀ hv₁ : HLLC.Val}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hwt₀ : HLLC.ValHasType [] hv₀ (eraseTySharp τ₀))
    (hwt₁ : HLLC.ValHasType [] hv₁ (eraseTySharp τ₁)) :
    ReorgWF Ω' ((ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁) := by
  have hreorg : ReorgHLLCM m Ω Ω' k (applyReorgExpandPair Ω h σ₀ σ₁ k) :=
    .expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.step_stateWF_loanShr hreorg
  refine ⟨h1, h2, h3, h4, h5, fun σ' τ' hc => ?_, ?_⟩
  · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with hold | hnew
    · have hcs : Ω.containsSym σ' := by
        rcases hold with ⟨id, u, hg, hu⟩ | ⟨A, hA, u, hu, hu'⟩
        · exact Or.inl ⟨id, u, hg, containsSym_of_valContainsSymWithTy hu⟩
        · exact Or.inr ⟨A, hA, by
            simp only [RegionAbs.containsSym, List.any_eq_true]
            exact ⟨u, hu, containsSym_of_valContainsSymWithTy hu'⟩⟩
      have hne₁ : symVar σ' ≠ symVar σ₁ := mt symVar_inj.mp fun he => hfresh₁ (he ▸ hcs)
      have hne₀ : symVar σ' ≠ symVar σ₀ := mt symVar_inj.mp fun he => hfresh₀ (he ▸ hcs)
      rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_set]
      simp only [hne₁, ↓reduceIte, hne₀]
      exact hwf.symWT σ' τ' hold
    · simp only [valContainsSymWithTy, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hnew
      rcases hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hv₀, by simp [HLLCEnv.lookup?_set, mt symVar_inj.mp hne], hwt₀⟩
      · exact ⟨hv₁, by simp [HLLCEnv.lookup?_set], hwt₁⟩
  · exact hwf.noNestedRef.update hwf.wf.allUniqueAbs (fun _ => rfl) (fun _ => ⟨rfl, fun _ _ _ => rfl⟩) hupd

theorem StateNoNestedRef.releaseAbsValsHLLC {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hnn : StateNoNestedRef Ω) (hvs : ∀ v ∈ vs, absValNoNestedRef v = Bool.true)
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) :
    StateNoNestedRef Ω' := by
  induction hrel with
  | nil _ => exact hnn
  | plain _ _ ih => exact ih hnn (fun v hv => hvs v (.tail _ hv))
  | @sharedBorrow _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih ⟨fun _ _ _ => rfl, hnn.2⟩ (fun v hv => hvs v (.tail _ hv))
  | @mutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih ⟨fun _ _ _ => rfl, hnn.2⟩ (fun v hv => hvs v (.tail _ hv))

theorem StateNoNestedRef.removeAbs {Ω : State} (hnn : StateNoNestedRef Ω) (absId : AbsId) :
    StateNoNestedRef (Ω.removeAbs absId) :=
  ⟨hnn.1, fun A hA w hw => hnn.2 A (List.mem_filter.mp hA).1 w hw⟩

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

theorem fracTotal_swap_id {Ω : State} {fracsEnv : Ident → FracMap}
    {id : Ident} {v w : Val} {f_ctx f_w f_pool F_abs : FracMap}
    (hget : Ω id = some v) :
    FracMap.add f_pool
      (FracMap.add (foldEnvFrac (Ω.set id w).env (fun id' => if id' == id then FracMap.add f_w f_ctx else fracsEnv id')) F_abs) =
    FracMap.add f_pool
      (FracMap.add f_w (FracMap.add (foldEnvFrac (Ω.set id w).env (fun id' => if id' == id then f_ctx else fracsEnv id')) F_abs)) := by
  dsimp only [State.set]
  rw [foldEnvFrac_set_of_some fracsEnv (FracMap.add f_w f_ctx) hget,
      foldEnvFrac_set_of_some fracsEnv f_ctx hget]
  simp only [FracMap.add_assoc]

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
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowRes _ _ =>
    simp [valHasNoBorrowMutAndLoans] at hv
  | lit _ | bot _ | borrowShr _ _ | sym _ _ | ignored _ =>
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
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowRes _ _ =>
    simp [valHasNoBorrowMutAndLoans] at hv
  | lit _ | bot _ | borrowShr _ _ | sym _ _ | ignored _ =>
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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp only at hupd <;> cases hupd

theorem reorg_endSharedReservedBorrow_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) {Ω Ω' : State} {ρ : HLLCEnv}
    {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
    (hwf : ReorgWF Ω ρ) (hlook : Ω.lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v')) (hupd : Ω.update h (.bot v.ty) = some Ω') :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
      |={E}=> ⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ := by
  have hwf' := hwf.preserves_endSharedReservedBorrow (k := .val (.lit .unit))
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
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
    ⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases OwnIdEntry.lookup_acc hvl hns_vh_s $$ Hid with
    ⟨%v_llbc, %hv_root, %u_llbc, %hu, %f_u, %f_ctx, %fl_u, %fl_ctx, %loc?,
     ⟨%_, %_, %hρ_root, %hvl_llbc, %hhl_hv, %hf_id, %hfl_id, %hno_loc⟩, Hpt, Hu, Hclose_id⟩
  have htok_ex : OwnValLoanFrac (GF := GF) L S ρ f_u fl_u v u_llbc hu ⊢
      ∃ q : PosFrac,
        ⌜f_u = FracMap.single ℓ q.toShrFrac ∧ fl_u = FracMap.empty ∧
         ((∃ τ_b, v = .borrowShr ℓ τ_b ∧ u_llbc = .borrowShr (L ℓ)) ∨
          (∃ τ_b, v = .borrowRes ℓ τ_b ∧ u_llbc = .borrowRes (L ℓ)))⌝ ∗
        optShrTok (GF := GF) L S ℓ (some q.toShrFrac) := by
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
  ihave Hbot_f := OwnValLoanFrac.of_bot (GF := GF) (L := L) (S := S) (ρ := ρ) v.ty hu
  icases Hclose_id $$ %(.bot v.ty) %(.bot (toLLBCTy v.ty)) %hu %FracMap.empty %FracMap.empty %v_root' %hupd_pair Hbot_f with
    ⟨%v_llbc', %hv', ⟨%hvl_upd, %hhl_upd⟩, Hre_id⟩
  have hv'_eq : hv' = hv_root :=
    (Option.some.inj ((hllcValUpdate?_self hv_root (holeToValHole h) hhl_hv).symm.trans hhl_upd)).symm
  ihave Hpt' : |={E}=> optPointsToLoc (GF := GF) loc? v_llbc' $$ [Hpt]
  · cases loc? with
    | none => dsimp only [optPointsToLoc]; imodintro; ipureintro; trivial
    | some loc =>
      dsimp only [optPointsToLoc]
      rcases hu_shape with ⟨τ_b, rfl, hll⟩ | ⟨τ_b, rfl, hll⟩
      · subst hll
        iapply (LLBC.Iris.reorg_endSharedReservedBorrow hsub hvl_llbc (Or.inl rfl) hvl_upd hsz_bot hns_vh) $$ Hinv Hpt
      · subst hll
        iapply (LLBC.Iris.reorg_endSharedReservedBorrow hsub hvl_llbc (Or.inr rfl) hvl_upd hsz_bot hns_vh) $$ Hinv Hpt
  imod Hpt' with Hpt''
  have hρ_root' : v_root'.isBot = Bool.false → ρ.lookup? (identToHLLC id) = some hv' := fun hb => by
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
  ihave Hid'' : OwnIdEntry (GF := GF) L S ρ uMap bMap
      (fun id' => if id' == id then f_ctx else fracsEnv id') loanFracsEnv id v_root' $$ [Hid']
  · iapply (OwnIdEntry.congr_frac (by simp [FracMap.empty_add]) (by simp [hfl_ctx_eq])) $$ Hid'
  ihave hpool' := shrTokBag_deposit_single L S ℓ q.toShrFrac hls hcov $$ [Htok Hpool]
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
  imodintro
  isplitl []; · ipureintro; exact hwf'
  iexists L, S, uMap, (fun id' => if id' == id then f_ctx else fracsEnv id'), loanFracsEnv,
    fracsReq, fracsOut, f_pool', ls_pool'
  isplitl []
  · ipureintro
    refine ⟨hnoTmp, by simpa [State.set] using hnd, hnd_ls', hcov', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS_ext⟩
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
  isplitl []; · iexact Hinv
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
  · dsimp only [State.set]; iframe Habs hpool'

theorem OwnIdEntry.congr_shrCtx_shrOnly {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S S' : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {id : Ident} {v : Val}
    (hshr : ∀ ℓ, v.containsLoanShr ℓ = Bool.true → S' ℓ = S ℓ)
    (hbr : ∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.true → S' ℓ = S ℓ) :
    OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v ⊢
      OwnIdEntry L S' ρ uMap bMap fracs loanFracs id v := by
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

theorem valContainsBorrowShrRes_of_val_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hupd : v.update vh w = some v') (hc : valContainsBorrowShrRes ℓ v' = Bool.true) :
    valContainsBorrowShrRes ℓ v = Bool.true ∨ valContainsBorrowShrRes ℓ w = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      · obtain ⟨v₀', h₀, rfl⟩ := hupd
        simp only [valContainsBorrowShrRes, Bool.or_eq_true] at hc ⊢
        exact hc.elim (fun h => (ih₀ h₀ h).imp_left Or.inl) (fun h => Or.inl (Or.inr h))
      · obtain ⟨v₁', h₁, rfl⟩ := hupd
        simp only [valContainsBorrowShrRes, Bool.or_eq_true] at hc ⊢
        exact hc.elim (fun h => Or.inl (Or.inl h)) (fun h => (ih₁ h₁ h).imp_left Or.inr)
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try (cases hupd; done)
      obtain ⟨v₀', h₀, rfl⟩ := hupd; exact ih h₀ hc
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact Or.inr hc
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp only at hupd <;> cases hupd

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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hfind

theorem State.abs_of_update_insideAbs_false {Ω Ω' : State} {h : Hole} {w : Val}
    (hna : h.insideAbs = Bool.false) (hupd : Ω.update h w = some Ω') : Ω'.abs = Ω.abs := by
  rcases State.update_eq_root_cases hupd with ⟨i, _, _, rfl⟩ | ⟨v_r, v_r', _, _, hru⟩
  · rfl
  · cases hr : h.root with
    | abs absId idx =>
      have hf := insideAbs_true_of_root_abs hr; rw [hna] at hf; cases hf
    | id id =>
      simp only [Hole.ofRoot, hr, State.update, Option.some.injEq] at hru
      subst hru; rfl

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

theorem evalVal_congr_ne_loan {Ω Ω' : State} {ρ : HLLCEnv} {ℓ : Loan} {w : Val} {hv? : Option HLLC.Val}
    (he : EvalVal Ω ρ w hv?) (hw : w.containsLoan ℓ = Bool.false)
    (hstep : ∀ ℓ' w', ℓ' ≠ ℓ → Ω.findSharedLoanVal? ℓ' = some w' →
      w'.containsLoan ℓ = Bool.false ∧ Ω'.findSharedLoanVal? ℓ' = some w') :
    EvalVal Ω' ρ w hv? := by
  induction he with
  | lit l => exact .lit l
  | sym σ τ => exact .sym σ τ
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
    simp only [RegionAbs.containsLoan, List.any_eq_true]
    exact ⟨v, hv, Val.containsLoan_of_findSharedLoan? hf hc⟩

theorem Val.treeSum_fBorShrRes_zero_iff (ℓ : Loan) (v : Val) :
    v.treeSum (fBorShrRes ℓ) = 0 ↔ valContainsBorrowShrRes ℓ v = Bool.false := by
  induction v with
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    by_cases h : ℓ = ℓ' <;> simp [Val.treeSum, fBorShrRes, valContainsBorrowShrRes, h, Ne.symm]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.treeSum, valContainsBorrowShrRes, Bool.or_eq_false_iff, ih₀, ih₁]
  | borrowMut _ _ ih | loanShr _ _ ih | left _ _ ih | right _ _ ih =>
    simpa [Val.treeSum, fBorShrRes, valContainsBorrowShrRes] using ih
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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

private theorem activateReserved_facts {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {ρ : HLLCEnv}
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
          simp only [RegionAbs.containsLoan, List.any_eq_true]
          obtain ⟨u, hu, hcs⟩ := hc
          refine ⟨u, hu, ?_⟩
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
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {id : Ident} {v : Val} :
    OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v ⊢
      ∃ (v_llbc : LLBC.Val) (hv : HLLC.Val) (loc? : Option LLBC.Iris.RtLoc),
        ⌜loc? = idRtLoc? uMap bMap id ∧
         (match id with | .var _ => loc?.isSome = Bool.true | .unnamed _ => True) ∧
         (v.isBot = Bool.false → ρ.lookup? (identToHLLC id) = some hv) ∧
         (loc? = none → valHasNoBorrowMutAndLoans v = Bool.true)⌝ ∗
        optPointsToLoc loc? v_llbc ∗
        OwnValLoanFrac L S ρ (fracs id) (loanFracs id) v v_llbc hv ∗
        (∀ (v' : Val) (v_llbc' : LLBC.Val) (hv' : HLLC.Val) (fb' fl' : FracMap),
          ⌜(v'.isBot = Bool.false → ρ.lookup? (identToHLLC id) = some hv') ∧
           (loc? = none → valHasNoBorrowMutAndLoans v' = Bool.true)⌝ -∗
          optPointsToLoc loc? v_llbc' -∗ OwnValLoanFrac L S ρ fb' fl' v' v_llbc' hv' -∗
          OwnIdEntry L S ρ uMap bMap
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
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} {f_bor f_loan : FracMap}
    {v u : Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} {vh : ValHole}
    (hlook : v.lookup vh = some u) (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ∃ u_llbc hu fb_u fb_ctx fl_u fl_ctx,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          hllcValLookup? hv vh = some hu ∧
          f_bor = FracMap.add fb_u fb_ctx ∧
          f_loan = FracMap.add fl_u fl_ctx⌝ ∗
        OwnValLoanFrac L S ρ fb_u fl_u u u_llbc hu ∗
        (∀ w w_llbc hw fb_w fl_w v',
          ⌜v.update vh w = some v'⌝ -∗
          OwnValLoanFrac L S ρ fb_w fl_w w w_llbc hw -∗
          ∃ v_llbc' hv',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
              hllcValUpdate? hv vh hw = some hv'⌝ ∗
            OwnValLoanFrac L S ρ (FracMap.add fb_w fb_ctx) (FracMap.add fl_w fl_ctx) v' v_llbc' hv') := by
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
    (L : Loan → LLBC.Loan) (S : ShrCtx) {f_pool : FracMap} {ls_pool : List Loan}
    {ℓ : Loan} {q_bor : ShrFrac} {q_target : Option ShrFrac}
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ', (f_pool ℓ').isSome = Bool.true → ℓ' ∈ ls_pool)
    (hsum : optQpAdd (f_pool ℓ) (some q_bor) = q_target) :
    optShrTok (GF := GF) L S ℓ (some q_bor) ∗ shrTokBag L S f_pool ls_pool ⊢
      optShrTok L S ℓ q_target ∗ shrTokBag L S (fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ') ls_pool := by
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
    icases (shrTokBag_extract_single (GF := GF) L S hfp hmem hls).1 $$ Hpool with ⟨Htok₂, Hpool'⟩
    iframe Hpool'
    iapply (optShrTok_split L S ℓ (some q_pool) (some q_bor)).mpr
    iframe Htok₂ Hbor

theorem OwnValLoanFrac.of_loanMut {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (L : Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv) (ℓ : Loan) (τ : Ty) (hv : HLLC.Val) :
    ⊢@{IProp GF} OwnValLoanFrac L S ρ FracMap.empty FracMap.empty (.loanMut ℓ τ) (.loanMut (L ℓ) (toLLBCTy τ)) hv := by
  dsimp only [OwnValLoanFrac]; iexists toLLBCTy τ; ipureintro; exact ⟨rfl, sizeof_toLLBCTy τ, rfl, rfl⟩

theorem OwnValLoanFrac.of_borrowMut {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} {fb fl : FracMap}
    {ℓ : Loan} {v : Val} {u_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ fb fl v u_llbc hv ⊢
      OwnValLoanFrac L S ρ fb fl (.borrowMut ℓ v) (.borrowMut (L ℓ) u_llbc) hv := by
  dsimp only [OwnValLoanFrac]; iintro H; iexists u_llbc
  isplitl []; · ipureintro; rfl
  iexact H

theorem OwnValLoanFrac.inv_borrowRes {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} {fb fl : FracMap}
    {ℓ : Loan} {τ_b : Ty} {u_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ fb fl (.borrowRes ℓ τ_b) u_llbc hv ⊢
      ∃ (q : PosFrac) (u_pl : LLBC.Val) (hv_s : HLLC.Val),
        ⌜u_llbc = .borrowRes (L ℓ) ∧ S ℓ = some (u_pl, hv_s) ∧ hv = hv_s ∧
          fb = FracMap.single ℓ q.toShrFrac ∧ fl = FracMap.empty⌝ ∗
        optShrTok L S ℓ (some q.toShrFrac) := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%q, %a_pl, %u_pl, %hv_s, ⟨%hu, %hS, %hhv, %hfb, %hfl⟩, Hshr, #Haddr⟩
  iexists q, u_pl, hv_s; isplitl []; · ipureintro; exact ⟨hu, hS, hhv, hfb, hfl⟩
  dsimp only [optShrTok]; iexists a_pl, u_pl, hv_s; iframe Hshr Haddr; ipureintro; exact hS

theorem OwnIdEntry.bigSepM_frac_eq_none {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {m : Env} {ℓ : Loan}
    (hn : ∀ id w, m.get? id = some w → valContainsBorrowShrRes ℓ w = Bool.false) :
    ([∗map] id ↦ w ∈ m, OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id w) ⊢
      ⌜∀ id w, m.get? id = some w → fracs id ℓ = none⌝ ∗
        ([∗map] id ↦ w ∈ m, OwnIdEntry L S ρ uMap bMap fracs loanFracs id w) := by
  have hpure : ([∗map] id ↦ w ∈ m, OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id w) ⊢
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
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {m : Env} {ℓ : Loan}
    (hn : ∀ id w, m.get? id = some w → w.containsLoanShr ℓ = Bool.false) :
    ([∗map] id ↦ w ∈ m, OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id w) ⊢
      ⌜∀ id w, m.get? id = some w → loanFracs id ℓ = none⌝ ∗
        ([∗map] id ↦ w ∈ m, OwnIdEntry L S ρ uMap bMap fracs loanFracs id w) := by
  have hpure : ([∗map] id ↦ w ∈ m, OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id w) ⊢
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
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs} {ℓ : Loan}
    (hn : ∀ A ∈ abs, A.containsBorrowShrRes ℓ = Bool.false) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq fracsOut abs ⊢
      ⌜∀ A ∈ abs, fracsOut A.absId ℓ = none⌝ ∗
        OwnAbsList E prog_hllc L S ρ fracsReq fracsOut abs := by
  have hpure : OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq fracsOut abs ⊢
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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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

theorem ValMatchesLLBC.congr_shrCtx_shrOnly {L : Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ : HLLCEnv}
    {v : Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hshr : ∀ ℓ, v.containsLoanShr ℓ = Bool.true → S₀ ℓ = S₁ ℓ)
    (hbr : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → S₀ ℓ = S₁ ℓ)
    (h : ValMatchesLLBC L S₀ ρ v v_llbc hv) : ValMatchesLLBC L S₁ ρ v v_llbc hv := by
  induction v generalizing v_llbc hv with
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => exact h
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
      simp only [RegionAbs.containsLoan, List.any_eq_true]
      obtain ⟨u, hu, hcu⟩ := hcs; refine ⟨u, hu, ?_⟩; clear hu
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

private theorem activateReserved_finish {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv fracsEnv' loanFracsEnv loanFracsEnv' : Ident → FracMap}
    {fracsReq fracsOut : AbsId → FracMap} {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω Ω₃ Ω' : State} {ρ : HLLCEnv} {h_loan h_borrow : Hole} {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hwf' : ReorgWF Ω' ρ) (hfacts : ActivateReservedFacts Ω Ω' h_loan h_borrow ℓ v)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hborNotAbs : h_borrow.insideAbs = Bool.false) (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v))
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hnoTmp : ρ.NoTmpVars) (hnd : (Ω.abs.map RegionAbs.absId).Nodup)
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
    (hval : ∀ ℓ' v_shr, Ω.findSharedLoanVal? ℓ' = some v_shr →
      ∃ u_pl hv_s, S ℓ' = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧ ValMatchesLLBC L S ρ v_shr u_pl hv_s)
    (hagree : ShrCtxLocalEvalAgree qTargets Ω ρ S)
    (hL_ext : ∀ ℓ' ℓ_pl, L_ext ℓ' = some ℓ_pl →
      Ω.containsLoan ℓ' ∧ ¬ Ω.containsLoanShr ℓ' ∧ ¬ Ω.containsLoanMut ℓ' ∧ L ℓ' = ℓ_pl)
    (hS_ext : ∀ ℓ' us, S_ext ℓ' = some us → (qTargets ℓ').isSome = Bool.true ∧ S ℓ' = some us)
    (habs_eq : Ω'.abs = Ω.abs)
    (hfold_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω'.env fracsEnv' ℓ' = foldEnvFrac Ω.env fracsEnv ℓ')
    (hfold_l_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω'.env loanFracsEnv' ℓ' = foldEnvFrac Ω.env loanFracsEnv ℓ') :
    LLBC.Iris.LLBCInv (GF := GF) ∗
      ([∗map] id' ↦ w' ∈ Ω'.env, OwnIdEntry L S ρ uMap bMap fracsEnv' loanFracsEnv' id' w') ∗
      OwnAbsList E prog_hllc L S ρ fracsReq fracsOut Ω.abs ∗
      shrTokBag L S (fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ') ls_pool ⊢
        ⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω' ρ := by
  iintro ⟨Hinv, Henv', Habs, Hpool'⟩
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
  iexists L, S', uMap, fracsEnv', loanFracsEnv', fracsReq, fracsOut, f_pool', ls_pool
  isplitl []
  · ipureintro
    refine ⟨hnoTmp, by simpa [habs_eq] using hnd, hls, fun ℓ' hs => ?_, ?_, ?_, ?_, ?_, ?_, ?_,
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
      obtain ⟨u_pl, hv_s, hSℓ', hno_ls, hvm⟩ := hval ℓ' v_shr ((hfacts.findNe ℓ' hne).symm.trans hf')
      refine ⟨u_pl, hv_s, by simpa [S', ShrCtx.put, hne] using hSℓ', hno_ls,
        ValMatchesLLBC.congr_shrCtx_shrOnly (fun ℓ₀ hc => ?_) (fun ℓ₀ hc => ?_) hvm⟩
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
  isplitl [Hinv]; · iexact Hinv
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
  · iapply (shrTokBag_congr_shrCtx fun ℓ' _ hs => by
      have hne : ℓ' ≠ ℓ := fun h => by subst h; simp only [beq_self_eq_true, ↓reduceIte] at hs; cases hs
      simp [S', hne]) $$ Hpool'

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
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {Ω : State} {ρ : HLLCEnv} :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ ⊢
      ∃ (L : Loan → LLBC.Loan) (S : ShrCtx) (uMap : Unnamed → Option LLBC.Unnamed)
        (fracsEnv loanFracsEnv : Ident → FracMap) (fracsReq fracsOut : AbsId → FracMap)
        (f_pool : FracMap) (ls_pool : List Loan),
        ⌜ρ.NoTmpVars ∧ (Ω.abs.map RegionAbs.absId).Nodup ∧ ls_pool.Nodup ∧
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
             ValMatchesLLBC L S ρ v_shr u_pl hv_s) ∧
         ShrCtxLocalEvalAgree qTargets Ω ρ S ∧
         (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
           Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
         (∀ ℓ us, S_ext ℓ = some us →
           (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us)⌝ ∗
        LLBC.Iris.LLBCInv ∗
        ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry L S ρ uMap bMap fracsEnv loanFracsEnv id v) ∗
        OwnAbsList E prog_hllc L S ρ fracsReq fracsOut Ω.abs ∗
        shrTokBag L S f_pool ls_pool := by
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
      simp only [RegionAbs.containsLoan, List.any_eq_true]
      obtain ⟨u, hu, hb⟩ := hbr; refine ⟨u, hu, ?_⟩; clear hu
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
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fb fl : FracMap} {ℓ : Loan} {v : Val} {u_llbc : LLBC.Val} {hu : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ fb fl (.loanShr ℓ v) u_llbc hu ⊢
      ⌜∃ u_pl, S ℓ = some (u_pl, hu)⌝ ∗
      OwnValLoanFrac L S ρ fb fl (.loanShr ℓ v) u_llbc hu := by
  have hp : OwnValLoanFrac (GF := GF) L S ρ fb fl (.loanShr ℓ v) u_llbc hu ⊢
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
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {Ω Ω₃ Ω' : State} {ρ : HLLCEnv} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hu : Ω.UniqueLoanShr) (hwf' : ReorgWF Ω' ρ)
    (hfacts : ActivateReservedFacts Ω Ω' h_loan h_borrow ℓ v)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v))
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hsize : v.sizeof = τ.sizeof) (hr_eq : h_loan.root = h_borrow.root) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
      |={E}=> ⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ := by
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
    ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
      ⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      #Hinv, Henv, Habs, Hpool⟩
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
    ⟨%v_llbc, %hv_r, %loc?, ⟨%_, %_, %hρ_r, %hno_loc⟩, Hpt, Hvf, Hclose⟩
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
  ihave Hlm_vf := OwnValLoanFrac.of_loanMut (GF := GF) L S ρ ℓ τ hu_l
  icases Hclose_vf₁ $$ %L %S %ρ %(.loanMut ℓ τ) %(.loanMut (L ℓ) (toLLBCTy τ)) %hu_l
      %FracMap.empty %FracMap.empty %v_rmid
      %⟨hvu_mid, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hlm_vf with
    ⟨%v_llbc_mid, %hv_mid, ⟨%hvl_mid, %hhl_mid⟩, Hvf_mid⟩
  have hv_mid_eq : hv_mid = hv_r :=
    (Option.some.inj ((hllcValUpdate?_self hv_r (holeToValHole h_loan) hhl_l).symm.trans hhl_mid)).symm
  ihave Hvf_mid' : OwnValLoanFrac (GF := GF) L S ρ f_ctx₁ fl_ctx₁ v_rmid v_llbc_mid hv_r $$ [Hvf_mid]
  · rw [← hv_mid_eq, FracMap.add_empty_left, FracMap.add_empty_left]; iexact Hvf_mid
  icases (OwnValLoanFrac.lookup_update_acc_same hvl_mid_b hns_vb) $$ Hvf_mid' with
    ⟨%u_b_llbc, %hu_b, %f_ub, %f_ctx₂, %fl_ub, %fl_ctx₂, ⟨%hll_b_mid, %hhl_b, %hf_eq₂, %hfl_eq₂⟩, Hu_b, Hclose_vf₂⟩
  icases OwnValLoanFrac.inv_borrowRes $$ Hu_b with
    ⟨%q_bor, %u_pl_b, %hv_s_b, ⟨%hu_b_eq, %hS_b, %hhu_b, %hf_ub, %hfl_ub⟩, Htok_bor⟩
  subst hu_b_eq; rw [hS_ℓ] at hS_b; cases hS_b; subst hu_b
  ihave Hbot_vf := OwnValLoanFrac.of_bot (GF := GF) (L := L) (S := S) (ρ := ρ) τ_b hu_l
  icases Hclose_vf₂ $$ %(.bot τ_b) %(.bot (toLLBCTy τ_b)) %hu_l %FracMap.empty %FracMap.empty
      %v_rmid_bot %hvu_bot Hbot_vf with ⟨%v_llbc_bot, %hv_bot, ⟨%hvl_bot, %hhl_bot⟩, Hvf_bot⟩
  have hv_bot_eq : hv_bot = hv_r :=
    (Option.some.inj ((hllcValUpdate?_self hv_r (holeToValHole h_borrow) hhl_b).symm.trans hhl_bot)).symm
  have hfl_ctx₂_eq : fl_ctx₂ = fl_ctx₁ := by rw [hfl_eq₂, hfl_ub, FracMap.add_empty_left]
  ihave Hvf_bot' : OwnValLoanFrac (GF := GF) L S ρ f_ctx₂ fl_ctx₁ v_rmid_bot v_llbc_bot hv_r $$ [Hvf_bot]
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
  icases (OwnValLoanFrac.unwrap_loanShr hv_no_shr) $$ Htok_ul Hu_l with
    ⟨%a_l, %v_in_llbc, %hu_l_eq, _, Hshr, Hv⟩
  subst hu_l_eq
  icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr (canEndMutBor_noLoan hvalid).1) $$ Hv with %hflv_eq
  icases OwnValLoanFrac.sizeof_eq $$ Hv with %hsz_v
  have hsz_llbc : v_in_llbc.sizeof = (toLLBCTy τ).sizeof := by rw [hsz_v, hsize, sizeof_toLLBCTy]
  icases (OwnValLoanFrac.lookup_update_acc_same (Val.lookup_of_update_self hvu_bot) hns_vb) $$ Hvf_bot' with
    ⟨%u_bot_llbc, %hu_bot, %fb_bot, %fb_ctx₃, %fl_bot, %fl_ctx₃,
      ⟨%hll_bot, %hhl_bot', %hfb_eq₃, %hfl_eq₃⟩, Hbot_sub, Hclose_vf₃⟩
  icases (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows rfl) $$ Hbot_sub with %hfb_bot_eq
  icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr rfl) $$ Hbot_sub with %hfl_bot_eq
  subst hfb_bot_eq; subst hfl_bot_eq
  have hhu_bot_eq : hu_bot = hu_l := by
    rw [hhl_b] at hhl_bot'; cases hhl_bot'; rfl
  subst hu_bot
  ihave Hv_empty : OwnValLoanFrac (GF := GF) L S ρ f_ul FracMap.empty v v_in_llbc hu_l $$ [Hv]
  · rw [← hflv_eq]; iexact Hv
  ihave Hbm_vf := OwnValLoanFrac.of_borrowMut (GF := GF) (ℓ := ℓ) $$ Hv_empty
  have hvu_bot_rm' : v_rmid_bot.update (holeToValHole h_borrow) (.borrowMut ℓ v) = some v_r' := by
    rw [Val.update_idem hvu_bot]; exact hvu_rm'
  icases Hclose_vf₃ $$ %(.borrowMut ℓ v) %(.borrowMut (L ℓ) v_in_llbc) %hu_l %f_ul %FracMap.empty
      %v_r' %hvu_bot_rm' Hbm_vf with ⟨%v_llbc', %hv', ⟨%hvl', %hhl'⟩, Hvf'⟩
  have hvl'_mid : v_llbc_mid.update (toLLBCValHole (holeToValHole h_borrow)) (.borrowMut (L ℓ) v_in_llbc) = some v_llbc' := by
    rw [← llbcVal_update_idem hvl_bot]; exact hvl'
  have hv'_eq : hv' = hv_r :=
    (Option.some.inj ((hllcValUpdate?_self hv_r (holeToValHole h_borrow) hhl_b).symm.trans hhl')).symm
  have hfb_ctx₃_eq : fb_ctx₃ = f_ctx₂ := by rw [hfb_eq₃, FracMap.add_empty_left]
  have hfl_ctx₃_eq : fl_ctx₃ = fl_ctx₁ := by rw [hfl_eq₃, FracMap.add_empty_left]
  ihave Hvf'' : OwnValLoanFrac (GF := GF) L S ρ (FracMap.add f_ul f_ctx₂) fl_ctx₁ v_r' v_llbc' hv_r $$ [Hvf']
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
  ihave Hpt₀ : ((loc ↦llbc v_llbc) : IProp GF) $$ [Hpt]
  · dsimp only [optPointsToLoc]; iexact Hpt
  ihave Hpt' : |={E}=> ((loc ↦llbc v_llbc') : IProp GF) $$ [Hpt₀ Hshr]
  · iapply (LLBC.Iris.reorg_activateReserved_same hsub hdisj_llbc hll_l hll_b hvl₁ hvl₁' hsz_llbc hns_l hns_b) $$ Hinv Hpt₀ Hshr
  imod Hpt' with Hpt'
  ihave Hpt'' : optPointsToLoc (GF := GF) (some loc) v_llbc' $$ [Hpt']
  · dsimp only [optPointsToLoc]; iexact Hpt'
  have hρ' : v_r'.isBot = Bool.false → ρ.lookup? (identToHLLC id₀) = some hv_r := fun _ =>
    hρ_r (Val.isBot_false_of_lookup_ne_bot hvl_l (by rfl))
  ihave Hid' := Hclose $$ %v_r' %v_llbc' %hv_r %(FracMap.add f_ul f_ctx₂) %fl_ctx₁
    %(⟨hρ', fun h => by cases h⟩) Hpt'' Hvf''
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
      have hno := (canEndMutBor_noLoan hvalid).1
      -- wait: fl_ul is on `.loanShr ℓ v`, where `v` has `valHasNoLoanShr v = Bool.true`!
      -- Let's extract `fl_ul ℓ' = none` from `hflv_eq` (`(fun ℓ'' => if ℓ'' == ℓ then none else fl_ul ℓ'') = FracMap.empty`)!
      have h0 := congrFun hflv_eq ℓ'
      simpa [FracMap.empty, hne] using h0
    have hid_ne : fl_ctx₁ ℓ' = loanFracsEnv id₀ ℓ' := by
      rw [hfl_eq₁, FracMap.add_apply, hl_ul_ne]; rfl
    change optQpAdd (fl_ctx₁ ℓ') _ = optQpAdd (loanFracsEnv id₀ ℓ') _
    rw [hid_ne]
  imodintro
  iapply (activateReserved_finish hwf' hfacts hloan hbor hborNotAbs hloanNotAbs hvalid hupd₁ hlook₃ hupd₂
    hnoTmp hnd hls hcov hpool_res hshr_e hshr_a hqt hS hval hagree hL_ext hS_ext (by rw [hΩ'_eq]; rfl) hfold_ne hfold_l_ne)
  isplitl []; · iexact Hinv
  isplitl [Hid' Hrest]
  · rw [hΩ'_eq]; dsimp only [State.set]
    iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
    isplitl [Hid']; · iexact Hid'
    · iapply (BI.BigSepM.bigSepM_mono fun {id' u'} hdel => by
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        split at hdel
        · cases hdel
        · exact OwnIdEntry.congr_frac (by simp [Ne.symm ‹_›]) (by simp [Ne.symm ‹_›])) $$ Hrest
  · iframe Habs Hpool'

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
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {Ω Ω₃ Ω' : State} {ρ : HLLCEnv} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hu : Ω.UniqueLoanShr) (hwf' : ReorgWF Ω' ρ) (hfacts : ActivateReservedFacts Ω Ω' h_loan h_borrow ℓ v)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v))
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hsize : v.sizeof = τ.sizeof) (hr_ne : h_loan.root ≠ h_borrow.root) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
      |={E}=> ⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ := by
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
    ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
      ⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      #Hinv, Henv, Habs, Hpool⟩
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
    ⟨%v_llbc_l, %hv_rl, %loc_l?, ⟨%_, %_, %hρ_rl, %hno_l⟩, Hpt_l, Hvf_l, Hclose_l⟩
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
  ihave Hlm_vf := OwnValLoanFrac.of_loanMut (GF := GF) L S ρ ℓ τ hu_l
  icases Hclose_vf_l $$ %L %S %ρ %(.loanMut ℓ τ) %(.loanMut (L ℓ) (toLLBCTy τ)) %hu_l
      %FracMap.empty %FracMap.empty %v_rl'
      %⟨hvu_l, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hlm_vf with
    ⟨%v_llbc_l', %hv_l', ⟨%hvl_l', %hhl_l'⟩, Hvf_l'⟩
  have hv_l'_eq : hv_l' = hv_rl :=
    (Option.some.inj ((hllcValUpdate?_self hv_rl (holeToValHole h_loan) hhl_l).symm.trans hhl_l')).symm
  ihave Hvf_l'' : OwnValLoanFrac (GF := GF) L S ρ f_ctx_l fl_ctx_l v_rl' v_llbc_l' hv_rl $$ [Hvf_l']
  · rw [← hv_l'_eq, FracMap.add_empty_left, FracMap.add_empty_left]; iexact Hvf_l'
  icases (BI.and_intro (OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes
    (hfacts.envNoBr id_l v_rl' (by rw [State.set_self]))) .rfl) $$ Hvf_l'' with ⟨#%hf_ctx_l_ℓ, Hvf_l''⟩
  icases OwnIdEntry.open_raw $$ Hid_b with
    ⟨%v_llbc_b, %hv_rb, %loc_b?, ⟨%_, %_, %hρ_rb, %hno_b⟩, Hpt_b, Hvf_b, Hclose_b⟩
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
  ihave Hbot_vf := OwnValLoanFrac.of_bot (GF := GF) (L := L) (S := S) (ρ := ρ) τ_b hu_l
  icases Hclose_vf_b $$ %(.bot τ_b) %(.bot (toLLBCTy τ_b)) %hu_l %FracMap.empty %FracMap.empty
      %v_rb_bot %hvu_bot Hbot_vf with ⟨%v_llbc_b_bot, %hv_b_bot, ⟨%hvl_b_bot, %hhl_b_bot⟩, Hvf_b_bot⟩
  have hv_b_bot_eq : hv_b_bot = hv_rb :=
    (Option.some.inj ((hllcValUpdate?_self hv_rb (holeToValHole h_borrow) hhl_b).symm.trans hhl_b_bot)).symm
  ihave Hvf_b_bot' : OwnValLoanFrac (GF := GF) L S ρ f_ctx_b (loanFracsEnv id_b) v_rb_bot v_llbc_b_bot hv_rb $$ [Hvf_b_bot]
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
  icases (OwnValLoanFrac.unwrap_loanShr hv_no_shr) $$ Htok_ul Hu_l with
    ⟨%a_l, %v_in_llbc, %hu_l_eq, _, Hshr, Hv⟩
  subst hu_l_eq
  icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr (canEndMutBor_noLoan hvalid).1) $$ Hv with %hflv_eq
  icases OwnValLoanFrac.sizeof_eq $$ Hv with %hsz_v
  have hsz_llbc : v_in_llbc.sizeof = (toLLBCTy τ).sizeof := by rw [hsz_v, hsize, sizeof_toLLBCTy]
  icases (OwnValLoanFrac.lookup_update_acc_same (Val.lookup_of_update_self hvu_bot) hns_vb) $$ Hvf_b_bot' with
    ⟨%u_bot_llbc, %hu_bot, %fb_bot, %fb_ctx_b₂, %fl_bot, %fl_ctx_b₂,
      ⟨%hll_bot, %hhl_bot', %hfb_eq_b₂, %hfl_eq_b₂⟩, Hbot_sub, Hclose_vf_b₂⟩
  icases (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows rfl) $$ Hbot_sub with %hfb_bot_eq
  icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr rfl) $$ Hbot_sub with %hfl_bot_eq
  subst hfb_bot_eq; subst hfl_bot_eq
  have hhu_bot_eq : hu_bot = hu_l := by rw [hhl_b] at hhl_bot'; cases hhl_bot'; rfl
  subst hu_bot
  ihave Hv_empty : OwnValLoanFrac (GF := GF) L S ρ f_ul FracMap.empty v v_in_llbc hu_l $$ [Hv]
  · rw [← hflv_eq]; iexact Hv
  ihave Hbm_vf := OwnValLoanFrac.of_borrowMut (GF := GF) (ℓ := ℓ) $$ Hv_empty
  have hvu_bot_b : v_rb_bot.update (holeToValHole h_borrow) (.borrowMut ℓ v) = some v_rb' := by
    rw [Val.update_idem hvu_bot]; exact hvu_b
  icases Hclose_vf_b₂ $$ %(.borrowMut ℓ v) %(.borrowMut (L ℓ) v_in_llbc) %hu_l %f_ul %FracMap.empty
      %v_rb' %hvu_bot_b Hbm_vf with ⟨%v_llbc_b', %hv_b', ⟨%hvl_b'_bot, %hhl_b'⟩, Hvf_b'⟩
  have hvl_b' : v_llbc_b.update (toLLBCValHole (holeToValHole h_borrow)) (.borrowMut (L ℓ) v_in_llbc) = some v_llbc_b' := by
    rw [← llbcVal_update_idem hvl_b_bot]; exact hvl_b'_bot
  have hv_b'_eq : hv_b' = hv_rb :=
    (Option.some.inj ((hllcValUpdate?_self hv_rb (holeToValHole h_borrow) hhl_b).symm.trans hhl_b')).symm
  have hfb_ctx_b₂_eq : fb_ctx_b₂ = f_ctx_b := by rw [hfb_eq_b₂, FracMap.add_empty_left]
  have hfl_ctx_b₂_eq : fl_ctx_b₂ = loanFracsEnv id_b := by rw [hfl_eq_b₂, FracMap.add_empty_left]
  ihave Hvf_b'' : OwnValLoanFrac (GF := GF) L S ρ (FracMap.add f_ul f_ctx_b) (loanFracsEnv id_b) v_rb' v_llbc_b' hv_rb $$ [Hvf_b']
  · rw [← hv_b'_eq, ← hfb_ctx_b₂_eq, ← hfl_ctx_b₂_eq, FracMap.add_empty_left]; iexact Hvf_b'
  ihave Hpt_l₀ : ((loc_l ↦llbc v_llbc_l) : IProp GF) $$ [Hpt_l]
  · dsimp only [optPointsToLoc]; iexact Hpt_l
  ihave Hpt_b₀ : ((loc_b ↦llbc v_llbc_b) : IProp GF) $$ [Hpt_b]
  · dsimp only [optPointsToLoc]; iexact Hpt_b
  have hns_l : (toLLBCValHole (holeToValHole h_loan)).insideSharedValue = Bool.false := by
    rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hnotInShr
  have hns_b : (toLLBCValHole (holeToValHole h_borrow)).insideSharedValue = Bool.false := by
    rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hfacts.borNotInShr
  ihave Hpts' : |={E}=> (((loc_l ↦llbc v_llbc_l') ∗ (loc_b ↦llbc v_llbc_b')) : IProp GF) $$ [Hpt_l₀ Hpt_b₀ Hshr]
  · iapply (LLBC.Iris.reorg_activateReserved hsub hll_l hll_b hvl_l' hvl_b' hsz_llbc hns_l hns_b) $$
      Hinv Hpt_l₀ Hpt_b₀ Hshr
  imod Hpts' with ⟨Hpt_l', Hpt_b'⟩
  ihave Hpt_l'' : optPointsToLoc (GF := GF) (some loc_l) v_llbc_l' $$ [Hpt_l']
  · dsimp only [optPointsToLoc]; iexact Hpt_l'
  ihave Hpt_b'' : optPointsToLoc (GF := GF) (some loc_b) v_llbc_b' $$ [Hpt_b']
  · dsimp only [optPointsToLoc]; iexact Hpt_b'
  have hρ_l' : v_rl'.isBot = Bool.false → ρ.lookup? (identToHLLC id_l) = some hv_rl := fun _ =>
    hρ_rl (Val.isBot_false_of_lookup_ne_bot hvl_l rfl)
  have hρ_b' : v_rb'.isBot = Bool.false → ρ.lookup? (identToHLLC id_b) = some hv_rb := fun _ =>
    hρ_rb (Val.isBot_false_of_lookup_ne_bot hvl_b rfl)
  let fracsEnv' : Ident → FracMap := fun id' =>
    if id' == id_l then f_ctx_l else if id' == id_b then FracMap.add f_ul f_ctx_b else fracsEnv id'
  let loanFracsEnv' : Ident → FracMap := fun id' =>
    if id' == id_l then fl_ctx_l else loanFracsEnv id'
  ihave Hid_l' := Hclose_l $$ %v_rl' %v_llbc_l' %hv_rl %f_ctx_l %fl_ctx_l
    %(⟨hρ_l', fun h => by cases h⟩) Hpt_l'' Hvf_l''
  ihave Hid_b' := Hclose_b $$ %v_rb' %v_llbc_b' %hv_rb %(FracMap.add f_ul f_ctx_b) %(loanFracsEnv id_b)
    %(⟨hρ_b', fun h => by cases h⟩) Hpt_b'' Hvf_b''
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
  imodintro
  iapply (activateReserved_finish hwf' hfacts hloan hbor hborNotAbs hloanNotAbs hvalid hupd₁ hlook₃ hupd₂
    hnoTmp hnd hls hcov hpool_res hshr_e hshr_a hqt hS hval hagree hL_ext hS_ext rfl hfold_ne hfold_l_ne)
  isplitl []; · iexact Hinv
  isplitl [Hid_l' Hid_b' Hrest₂]
  · dsimp only [State.set]
    iapply (bigSepM_insert2_delete2 (OwnIdEntry L S ρ uMap bMap fracsEnv' loanFracsEnv') hne_id)
    isplitl [Hid_l']
    · iapply (OwnIdEntry.congr_frac (by simp [fracsEnv']) (by simp [loanFracsEnv'])) $$ Hid_l'
    isplitl [Hid_b']
    · iapply (OwnIdEntry.congr_frac (by simp [fracsEnv', hne_id.symm]) (by simp [loanFracsEnv', hne_id.symm])) $$ Hid_b'
    · iapply (BI.BigSepM.bigSepM_mono fun {id' u'} hdel => by
        change Iris.Std.get? (Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l) id' = some u' at hdel
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        split at hdel; · cases hdel
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        split at hdel; · cases hdel
        rename_i hnl hnb
        exact OwnIdEntry.congr_frac
          (by simp [fracsEnv', Ne.symm hnl, Ne.symm hnb])
          (by simp [loanFracsEnv', Ne.symm hnl])) $$ Hrest₂
  · iframe Habs Hpool'

theorem reorg_activateReserved_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {ρ : HLLCEnv} {h_loan h_borrow : Hole}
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
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
      |={E}=> ⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ := by
  have hwf' := hwf.preserves_activateReserved (k := .val (.lit .unit))
    hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty
  have hfacts := activateReserved_facts hwf hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
    hclear₁ hclear₂ hnoLoan hupd₁ hupd₂
  have hlook₃ := (reorg_activateReserved_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
    hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hupd₁ hupd₂).2.1
  by_cases hr_eq : h_loan.root = h_borrow.root
  · exact activateReserved_same_id_sound hsub hwf.uniqueLoanShr hwf' hfacts hloan hbor hloanNotAbs hborNotAbs hvalid
      hnotInShr hupd₁ hlook₃ hupd₂ hsize hr_eq
  · exact activateReserved_diff_id_sound hsub hwf.uniqueLoanShr hwf' hfacts hloan hbor hloanNotAbs hborNotAbs hvalid
      hnotInShr hupd₁ hlook₃ hupd₂ hsize hr_eq

private theorem backVar_ne_symVar (a : AbsId) (σ : SymId) : backVar a ≠ symVar σ := by
  intro h; have h' := congrArg String.toList h; simp [backVar, symVar] at h'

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

private theorem Val.containsLoanShr_expandPair {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {z z' : Val} {vh : ValHole} (ℓ : Loan)
    (hlook : z.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : z.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some z') :
    z'.containsLoanShr ℓ = z.containsLoanShr ℓ := by
  rw [Bool.eq_iff_iff, Val.containsLoanShr_iff_countLoanShr_pos, Val.containsLoanShr_iff_countLoanShr_pos,
      Val.countLoanShr_expandPair ℓ hlook hupd]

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
          refine ⟨w', Or.inr ⟨⟨A.absId, A.regions, A.vals.set j v_r'⟩, ?_, v_r', ?_, hfw'⟩, hrel⟩
          · dsimp only [State.updateAbsVals]
            exact List.mem_map.mpr ⟨A, hA₀, by simp [hAid]⟩
          · exact List.mem_iff_getElem.mpr ⟨j, by simpa using hlt₀, by simp⟩
        · refine ⟨w, Or.inr ⟨⟨A.absId, A.regions, A.vals.set idx v_r'⟩, ?_, z, ?_, hfz⟩, Or.inl rfl⟩
          · dsimp only [State.updateAbsVals]; exact List.mem_map.mpr ⟨A, hA₀, by simp [hAid]⟩
          · rw [← hj_eq]; exact List.mem_iff_getElem.mpr
              ⟨j, by simpa using hj_lt, by simp [List.getElem_set_ne (Ne.symm heq_j)]⟩
      · refine ⟨w, Or.inr ⟨B, ?_, z, hz, hfz⟩, Or.inl rfl⟩
        dsimp only [State.updateAbsVals]
        exact List.mem_map.mpr ⟨B, hB, by simp [heq_id]⟩

private theorem evalVal_expandPair_both {Ω Ω' : State} {ρ ρ' : HLLCEnv}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : HLLC.Val} {h : Hole}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) (hu' : Ω'.UniqueLoanShr)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hρ_σ : ρ.lookup? (symVar σ) = some (hv₀.pair hv₁))
    (hρ₀ : ρ'.lookup? (symVar σ₀) = some hv₀) (hρ₁ : ρ'.lookup? (symVar σ₁) = some hv₁)
    (hρ_old : ∀ σ', ¬ Ω.FreshSym σ' → ρ'.lookup? (symVar σ') = ρ.lookup? (symVar σ'))
    (hsym_in : ∀ ℓ' w', Ω.findSharedLoanVal? ℓ' = some w' → ∀ σ', w'.containsSym σ' = Bool.true → ¬ Ω.FreshSym σ') :
    ∀ w hv?, EvalVal Ω ρ w hv? →
      (∀ σ', w.containsSym σ' = Bool.true → ¬ Ω.FreshSym σ') →
      EvalVal Ω' ρ' w hv? ∧
        ∀ vh_w w', w.lookup vh_w = some (.sym σ (.pair τ₀ τ₁)) →
          w.update vh_w (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some w' →
          EvalVal Ω' ρ' w' hv? := by
  intro w hv? he hw_sym
  induction he with
  | lit l =>
    refine ⟨.lit l, fun vh _ hlk _ => ?_⟩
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
    have heq' : ρ'.lookup? (symVar σ') = ρ.lookup? (symVar σ') :=
      hρ_old σ' (hw_sym σ' (by simp [Val.containsSym]))
    refine ⟨by rw [← heq']; exact .sym σ' τ', fun vh w' hlk hup => ?_⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq, Val.sym.injEq] at hlk hup
      rcases hlk with ⟨rfl, hτ⟩; cases hτ; subst hup
      have hs0 := EvalVal.sym (Ω := Ω') (ρ := ρ') σ₀ τ₀; rw [hρ₀] at hs0
      have hs1 := EvalVal.sym (Ω := Ω') (ρ := ρ') σ₁ τ₁; rw [hρ₁] at hs1
      have hp := EvalVal.pair hs0 hs1
      simpa [pairHLLCOpt, hρ_σ] using hp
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
    have hev : EvalVal Ω' ρ' (.borrowShr ℓ₀ τ) hv_w := by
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
    have hev : EvalVal Ω' ρ' (.borrowRes ℓ₀ τ) hv_w := by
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
    simp only [RegionAbs.containsSym, List.any_eq_true]
    exact ⟨z, hz, Val.containsSym_of_findSharedLoan? hfz hc⟩

private theorem expandPair_agree' {Ω Ω' : State} {ρ : HLLCEnv}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : HLLC.Val} {h : Hole}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) (hu' : Ω'.UniqueLoanShr)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hρ_σ : ρ.lookup? (symVar σ) = some (hv₀.pair hv₁))
    {qTargets : FracMap} {S : ShrCtx} (hagree : ShrCtxLocalEvalAgree qTargets Ω ρ S) :
    ShrCtxLocalEvalAgree qTargets Ω' ((ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁) S := by
  let ρ' := (ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁
  have hρ₀ : ρ'.lookup? (symVar σ₀) = some hv₀ := by
    simp [ρ', HLLCEnv.lookup?_set, mt symVar_inj.mp hne]
  have hρ₁ : ρ'.lookup? (symVar σ₁) = some hv₁ := by simp [ρ', HLLCEnv.lookup?_set]
  have hρ_old : ∀ σ', ¬ Ω.FreshSym σ' → ρ'.lookup? (symVar σ') = ρ.lookup? (symVar σ') := fun σ' hnf => by
    have hne₀ : symVar σ' ≠ symVar σ₀ := mt symVar_inj.mp fun he => hnf (he.symm ▸ hfresh₀)
    have hne₁ : symVar σ' ≠ symVar σ₁ := mt symVar_inj.mp fun he => hnf (he.symm ▸ hfresh₁)
    simp [ρ', HLLCEnv.lookup?_set, hne₁, hne₀]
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

private theorem ValMatchesLLBC.expandPair {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ' : HLLCEnv}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : HLLC.Val}
    (hρσ : ρ'.lookup? (symVar σ) = some (hv₀.pair hv₁))
    (hρ₀ : ρ'.lookup? (symVar σ₀) = some hv₀)
    (hρ₁ : ρ'.lookup? (symVar σ₁) = some hv₁) :
    ∀ {w w' : Val} {vh : ValHole} {u_pl : LLBC.Val} {hv_s : HLLC.Val},
      w.lookup vh = some (.sym σ (.pair τ₀ τ₁)) →
      w.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some w' →
      ValMatchesLLBC L S ρ' w u_pl hv_s →
      ValMatchesLLBC L S ρ' w' u_pl hv_s := by
  intro w
  induction w with
  | sym σ' τ' =>
    intro w' vh u_pl hv_s hlk hup hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq, Val.sym.injEq] at hlk hup
      rcases hlk with ⟨rfl, rfl⟩; subst hup
      dsimp only [ValMatchesLLBC] at hvm
      rcases hvm with ⟨hρ_s, hp_pair, _⟩
      rw [hρσ] at hρ_s; cases hρ_s
      obtain ⟨v₀, v₁, hv₀', hv₁', rfl, heq_p, hp₀, hp₁⟩ := OwnPlainValTy.inv_pair hp_pair
      cases heq_p
      exact ⟨v₀, v₁, hv₀, hv₁, rfl, rfl, ⟨hρ₀, hp₀, hp₀.sizeof_eq⟩, ⟨hρ₁, hp₁, hp₁.sizeof_eq⟩⟩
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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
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

private theorem expandPair_abs_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : SymMode} {Ω Ω' : State} {ρ : HLLCEnv}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : HLLC.Val}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hia : h.insideAbs = Bool.true)
    (hρ_σ : ρ.lookup? (symVar σ) = some (hv₀.pair hv₁))
    (hwt₀ : HLLC.ValHasType [] hv₀ (eraseTySharp τ₀))
    (hwt₁ : HLLC.ValHasType [] hv₁ (eraseTySharp τ₁)) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
      ⌜ReorgWF Ω' ((ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ((ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁) := by
  let ρ' := (ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁
  have hwf' := hwf.preserves_expandPair (k := .val (.lit .unit)) hm hlook hfresh₀ hfresh₁ hne hupd huniq hwt₀ hwt₁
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
  let A' : RegionAbs := { absId := A.absId, regions := A.regions, vals := A.vals.set idx v_r' }
  have hA'_lm : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := hflat_eq _ A.vals idx hidx hlm_eq
  have hA'_bm : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := hflat_eq _ A.vals idx hidx hbm_eq
  have hA'_br : ∀ ℓ, A'.containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ :=
    fun ℓ => hany_eq (Val.containsBorrowShrRes ℓ) A.vals idx hidx (hbr_eq ℓ)
  have hA'_ls : ∀ ℓ, A'.containsLoanShr ℓ = A.containsLoanShr ℓ :=
    fun ℓ => hany_eq (Val.containsLoanShr ℓ) A.vals idx hidx (hls_eq ℓ)
  have hA'_cl : ∀ ℓ, A'.containsLoan ℓ = A.containsLoan ℓ :=
    fun ℓ => hany_eq (Val.containsLoan ℓ) A.vals idx hidx (hln_eq ℓ).1
  have hA'_cm : ∀ ℓ, A'.containsLoanMut ℓ = A.containsLoanMut ℓ :=
    fun ℓ => hany_eq (Val.containsLoanMut ℓ) A.vals idx hidx (hln_eq ℓ).2
  have hρ_old : ∀ σ', ¬ Ω.FreshSym σ' → ρ'.lookup? (symVar σ') = ρ.lookup? (symVar σ') := fun σ' hnf => by
    have hne₀ : symVar σ' ≠ symVar σ₀ := mt symVar_inj.mp fun he => hnf (he.symm ▸ hfresh₀)
    have hne₁ : symVar σ' ≠ symVar σ₁ := mt symVar_inj.mp fun he => hnf (he.symm ▸ hfresh₁)
    simp [ρ', HLLCEnv.lookup?_set, hne₁, hne₀]
  have hρ_id : ∀ id v, Ω.get? id = some v → v.isBot = Bool.false →
      ρ'.lookup? (identToHLLC id) = ρ.lookup? (identToHLLC id) := fun id _ _ _ => by
    simp [ρ', HLLCEnv.lookup?_set, identToHLLC_ne_symVar]
  have hρ_back : ∀ B ∈ Ω.abs, ρ'.lookup? (backVar B.absId) = ρ.lookup? (backVar B.absId) := fun B _ => by
    simp [ρ', HLLCEnv.lookup?_set, backVar_ne_symVar]
  have hagree' : ∀ {S : ShrCtx}, ShrCtxLocalEvalAgree qTargets Ω ρ S →
      ShrCtxLocalEvalAgree qTargets (Ω.updateAbsVals absId (A.vals.set idx v_r')) ρ' S := fun hagree => by
    have hρ₀ : ρ'.lookup? (symVar σ₀) = some hv₀ := by
      simp [ρ', HLLCEnv.lookup?_set, mt symVar_inj.mp hne]
    have hρ₁ : ρ'.lookup? (symVar σ₁) = some hv₁ := by simp [ρ', HLLCEnv.lookup?_set]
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
  have hnot_fresh_σ : ¬ Ω.FreshSym σ := fun hfr =>
    hfr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx,
      containsSym_of_valContainsSymWithTy
        (valContainsSymWithTy_of_lookup (τ := τ₀.pair τ₁) hvl (by simp [valContainsSymWithTy]))⟩⟩)
  have hρ₀ : ρ'.lookup? (symVar σ₀) = some hv₀ := by
    simp [ρ', HLLCEnv.lookup?_set, mt symVar_inj.mp hne]
  have hρ₁ : ρ'.lookup? (symVar σ₁) = some hv₁ := by simp [ρ', HLLCEnv.lookup?_set]
  have hρ'_σ : ρ'.lookup? (symVar σ) = some (hv₀.pair hv₁) := (hρ_old σ hnot_fresh_σ).trans hρ_σ
  iintro Hframe
  isplitl []; · ipureintro; exact hwf'
  icases OwnStateFrameAt.destr $$ Hframe with
    ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
      ⟨%hnoTmp, %habs_nodup, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
       %hq, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      Hinv, Henv, Habs, Hpool⟩
  dsimp only [OwnStateFrameAt]
  have hnoTmp' : ρ'.NoTmpVars := fun j => by
    simp [ρ', HLLCEnv.lookup?_set, (symVar_ne_tmpVar _ j).symm, hnoTmp j]
  ihave Hstate_ρ' : OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ' $$ [Hinv Henv Habs Hpool]
  · iapply (OwnStateWith.congr_env hnoTmp' hρ_old hρ_id hρ_back)
    dsimp only [OwnStateWith]
    isplitl []
    · ipureintro
      exact ⟨hnoTmp, habs_nodup, hls_nodup, hpool_mem, hpool_res, hshr_env, hshr_abs,
        hq, hS, hval, hagree, hL_ext, hS_ext⟩
    iframe Hinv Henv Habs Hpool
  icases (OwnStateWith.updateAbsVals hA) $$ Hstate_ρ' with ⟨HabsA, Hpool', Hclose⟩
  icases OwnAbsEntry.extract_dom $$ HabsA with ⟨HabsA, ⟨%hq_req, _⟩⟩
  ihave HabsA' : OwnAbsEntry E prog_hllc L S ρ' (fracsReq A.absId) (fracsOut A.absId) A' $$ [HabsA]
  · iapply (OwnAbsEntry.congr_abs (A := A) (A' := A') rfl hA'_lm hA'_bm hA'_br
      (fun ℓ hq' => by rw [hA'_ls]; exact hq_req ℓ hq')
      (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu
        (ShrSkelLe.of_noLoanShr (by simp [valHasNoLoanShr]))))) $$ HabsA
  iexists L, S, uMap, fracsEnv, loanFracsEnv,
    (fun a => if (a == A.absId) = true then fracsReq A.absId else fracsReq a),
    (fun a => if (a == A.absId) = true then fracsOut A.absId else fracsOut a),
    f_pool, ls_pool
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
  refine ⟨hls_nodup, hpool_mem, fun ℓ hc => hpool_res ℓ (hcls_back ℓ hc), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    have hvm' : ValMatchesLLBC L S ρ' w u_pl hv_s :=
      ValMatchesLLBC.congr_env (fun σ' hc => (hρ_old σ' (not_freshSym_of_findSharedLoanVal? hfw hc)).symm) hvm
    refine ⟨u_pl, hv_s, hSℓ, hno_ls, ?_⟩
    rcases hrel with rfl | ⟨vh_w, hlk, hup⟩
    · exact hvm'
    · exact ValMatchesLLBC.expandPair hρ'_σ hρ₀ hρ₁ hlk hup hvm'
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

private theorem llbcVal_update_self_of_lookup {v u : LLBC.Val} {vh : LLBC.ValHole}
    (hlook : v.lookup vh = some u) : v.update vh u = some v := by
  induction vh generalizing u with
  | here => simp [LLBC.Val.lookup] at hlook; simp [LLBC.Val.update, hlook]
  | step vh δ ih =>
    cases δ <;> simp only [LLBC.Val.lookup] at hlook <;> simp only [LLBC.Val.update] <;>
      split at hlook <;> try contradiction
    all_goals cases hlook; exact ih ‹_›

private theorem OwnShrPayload.expandPair_at_hole {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ' : HLLCEnv}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : HLLC.Val}
    (hρσ : ρ'.lookup? (symVar σ) = some (hv₀.pair hv₁))
    (hρ₀ : ρ'.lookup? (symVar σ₀) = some hv₀)
    (hρ₁ : ρ'.lookup? (symVar σ₁) = some hv₁) :
    ∀ {w w' : Val} {vh : ValHole} {q_amb : PosFrac} {a : PL.Addr} {fb fl : FracMap}
      {u_llbc : LLBC.Val} {hv : HLLC.Val},
      w.lookup vh = some (.sym σ (.pair τ₀ τ₁)) →
      w.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some w' →
      OwnShrPayload (GF := GF) L S ρ' q_amb a fb fl w u_llbc hv ⊢
        OwnShrPayload L S ρ' q_amb a fb fl w' u_llbc hv := by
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
      obtain ⟨v₀, v₁, hv₀', hv₁', rfl, heq_p, hp₀, hp₁⟩ := OwnPlainValTy.inv_pair hp_pair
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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    intro _ vh _ _ _ _ _ _ hlk _
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk

private theorem OwnValLoanFrac.expandPair_at_hole {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ' : HLLCEnv}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : HLLC.Val}
    (hρσ : ρ'.lookup? (symVar σ) = some (hv₀.pair hv₁))
    (hρ₀ : ρ'.lookup? (symVar σ₀) = some hv₀)
    (hρ₁ : ρ'.lookup? (symVar σ₁) = some hv₁) :
    ∀ {w w' : Val} {vh : ValHole} {fb fl : FracMap} {u_llbc : LLBC.Val} {hv : HLLC.Val},
      w.lookup vh = some (.sym σ (.pair τ₀ τ₁)) →
      w.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some w' →
      OwnValLoanFrac (GF := GF) L S ρ' fb fl w u_llbc hv ⊢
        OwnValLoanFrac L S ρ' fb fl w' u_llbc hv := by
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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    intro _ vh _ _ _ _ hlk _
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk

private theorem expandPair_nonAbs_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : SymMode} {Ω Ω' : State} {ρ : HLLCEnv}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : HLLC.Val}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hna : h.insideAbs = Bool.false)
    (hρ_σ : ρ.lookup? (symVar σ) = some (hv₀.pair hv₁))
    (hwt₀ : HLLC.ValHasType [] hv₀ (eraseTySharp τ₀))
    (hwt₁ : HLLC.ValHasType [] hv₁ (eraseTySharp τ₁)) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
      |={E}=> ⌜ReorgWF Ω' ((ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ((ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁) := by
  let ρ' := (ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁
  have hwf' := hwf.preserves_expandPair (k := .val (.lit .unit)) hm hlook hfresh₀ hfresh₁ hne hupd huniq hwt₀ hwt₁
  obtain ⟨id, v_r, v_r', hr, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  obtain ⟨_, _, _, hbr_eq, hls_eq⟩ := Val.expandPair_abs_props hvl hvu
  have hln_eq := Val.expandPair_loan_props hvl hvu
  have hcs_r : v_r.containsSym σ = Bool.true :=
    containsSym_of_valContainsSymWithTy (valContainsSymWithTy_of_lookup (τ := τ₀.pair τ₁) hvl (by simp [valContainsSymWithTy]))
  have hnot_fresh_σ : ¬ Ω.FreshSym σ := fun hfr => hfr (Or.inl ⟨id, v_r, hget, hcs_r⟩)
  have hρ_old : ∀ σ', ¬ Ω.FreshSym σ' → ρ'.lookup? (symVar σ') = ρ.lookup? (symVar σ') := fun σ' hnf => by
    have hne₀ : symVar σ' ≠ symVar σ₀ := mt symVar_inj.mp fun he => hnf (he.symm ▸ hfresh₀)
    have hne₁ : symVar σ' ≠ symVar σ₁ := mt symVar_inj.mp fun he => hnf (he.symm ▸ hfresh₁)
    simp [ρ', HLLCEnv.lookup?_set, hne₁, hne₀]
  have hρ_id : ∀ id' v', Ω.get? id' = some v' → v'.isBot = Bool.false →
      ρ'.lookup? (identToHLLC id') = ρ.lookup? (identToHLLC id') := fun id' _ _ _ => by
    simp [ρ', HLLCEnv.lookup?_set, identToHLLC_ne_symVar]
  have hρ_back : ∀ B ∈ Ω.abs, ρ'.lookup? (backVar B.absId) = ρ.lookup? (backVar B.absId) := fun B _ => by
    simp [ρ', HLLCEnv.lookup?_set, backVar_ne_symVar]
  have hρ'_σ : ρ'.lookup? (symVar σ) = some (hv₀.pair hv₁) := (hρ_old σ hnot_fresh_σ).trans hρ_σ
  have hρ₀ : ρ'.lookup? (symVar σ₀) = some hv₀ := by
    simp [ρ', HLLCEnv.lookup?_set, mt symVar_inj.mp hne]
  have hρ₁ : ρ'.lookup? (symVar σ₁) = some hv₁ := by simp [ρ', HLLCEnv.lookup?_set]
  iintro Hframe
  icases OwnStateFrameAt.destr $$ Hframe with
    ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
      ⟨%hnoTmp, %habs_nodup, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
       %hq, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      Hinv, Henv, Habs, Hpool⟩
  have hnoTmp' : ρ'.NoTmpVars := fun j => by
    simp [ρ', HLLCEnv.lookup?_set, (symVar_ne_tmpVar _ j).symm, hnoTmp j]
  ihave Hstate_ρ' : OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ' $$ [Hinv Henv Habs Hpool]
  · iapply (OwnStateWith.congr_env hnoTmp' hρ_old hρ_id hρ_back)
    dsimp only [OwnStateWith]
    isplitl []
    · ipureintro
      exact ⟨hnoTmp, habs_nodup, hls_nodup, hpool_mem, hpool_res, hshr_env, hshr_abs,
        hq, hS, hval, hagree, hL_ext, hS_ext⟩
    iframe Hinv Henv Habs Hpool
  icases (OwnStateWith.focus_id_update_acc hget) $$ Hstate_ρ' with ⟨Hid, Hclose_st⟩
  icases OwnIdEntry.open_raw $$ Hid with ⟨%v_llbc, %hv_r, %loc?, ⟨%_, %_, %hρ_r, %hno_r⟩, Hpt, Hvf, Hclose_id⟩
  ihave Hvf' := (OwnValLoanFrac.expandPair_at_hole hρ'_σ hρ₀ hρ₁ hvl hvu) $$ Hvf
  ihave Hid' : OwnIdEntry L S ρ' uMap bMap
      (fun id' => if id' == id then fracsEnv id else fracsEnv id')
      (fun id' => if id' == id then loanFracsEnv id else loanFracsEnv id') id v_r' $$ [Hclose_id Hpt Hvf']
  · iapply Hclose_id $$ %v_r' %v_llbc %hv_r %(fracsEnv id) %(loanFracsEnv id) [] Hpt Hvf'
    ipureintro
    exact ⟨fun _ => hρ_r (Val.isBot_false_of_lookup_ne_bot hvl rfl),
      fun hn => valHasNoBorrowMutAndLoans_of_update (hno_r hn) (by simp [valHasNoBorrowMutAndLoans]) hvu⟩
  ihave Hout : (|={E}=> OwnStateWith E prog_hllc L S uMap bMap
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
      refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, hls_nodup, hpool_mem,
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
        have hvm' : ValMatchesLLBC L S ρ' w u_pl hv_s :=
          ValMatchesLLBC.congr_env (fun σ' hc => (hρ_old σ' (not_freshSym_of_findSharedLoanVal? hfw hc)).symm) hvm
        refine ⟨u_pl, hv_s, hSℓ, hno_ls, ?_⟩
        rcases hrel with rfl | ⟨vh_w, hlk, hup⟩
        · exact hvm'
        · exact ValMatchesLLBC.expandPair hρ'_σ hρ₀ hρ₁ hlk hup hvm'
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
  dsimp only [OwnStateFrameAt]; iexists L, S, uMap, _, _, fracsReq, fracsOut, f_pool, ls_pool; iexact Hout

theorem reorg_expandPair_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : SymMode} {Ω Ω' : State} {ρ : HLLCEnv}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {k : HLLC.Expr}
    {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (huniq : h.UniqueAbsIn Ω) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
      HLLC.Iris.wpM E prog_hllc ((applyReorgExpandPair Ω h σ₀ σ₁ k).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ' ∗
        HLLC.Iris.wpM E prog_hllc (k.substMany ρ') Φ := by
  have hsym_σ := hwf.symWT σ (.pair τ₀ τ₁)
    (stateContainsSymWithTy_of_lookup hlook (by simp [valContainsSymWithTy]))
  obtain ⟨hv, hρ_σ, hwt⟩ := hsym_σ
  cases hwt with
  | pair hwt₀ hwt₁ =>
    rename_i hv₀ hv₁
    have he_tr : holeToExprStateHLLC Ω h = some (.var (symVar σ)) := by
      simp [holeToExprStateHLLC, hlook, Val.stripLoans]
    have he_getD : (holeToExprStateHLLC Ω h).getD (.val (.lit .unit)) = .var (symVar σ) := by
      simp [he_tr]
    have hcs_σ : ¬ Ω.FreshSym σ := fun hfr => by
      rcases stateContainsSymWithTy_of_lookup hlook (σ := σ) (τ := τ₀.pair τ₁) (by simp [valContainsSymWithTy]) with
        ⟨i, w, hg, hc⟩ | ⟨B, hB, w, hw, hc⟩
      · exact hfr (Or.inl ⟨i, w, hg, containsSym_of_valContainsSymWithTy hc⟩)
      · exact hfr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, containsSym_of_valContainsSymWithTy hc⟩⟩)
    have hne_σ : σ ≠ σ₀ := fun heq => hcs_σ (heq ▸ hfresh₀)
    have hhasVar : ((holeToExprStateHLLC Ω h).getD (.val (.lit .unit))).hasVar (symVar σ₀) = Bool.false := by
      simp [he_getD, HLLC.Expr.hasVar, mt symVar_inj.mp hne_σ]
    have hwp_hole : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog_hllc (((holeToExprStateHLLC Ω h).getD (.val (.lit .unit))).substMany ρ) Ψ =
          iprop(|={E}=> Ψ (.val (hv₀.pair hv₁))) := fun Ψ => by
      rw [he_getD]
      exact wp_substMany_holeToExprStateHLLC he_tr
        (fun σ' τ' hs => by simp [hlook, Val.stripLoans] at hs; rcases hs with ⟨rfl, rfl⟩; exact hρ_σ)
        (fun _ _ _ hs => by simp [hlook, Val.stripLoans] at hs)
        (fun hn _ => False.elim (hn σ (.pair τ₀ τ₁) (by simp [hlook, Val.stripLoans]))) Ψ
    have hwp_eq : HLLC.Iris.wpM E prog_hllc ((applyReorgExpandPair Ω h σ₀ σ₁ k).substMany ρ) Φ =
        HLLC.Iris.wpM E prog_hllc (k.substMany ((ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) Φ :=
      wp_substMany_applyReorgExpandPair (E := E) (prog := prog_hllc) (σ₁ := σ₁) (k := k) hwp_hole hhasVar Φ
    iintro Hframe Hwp
    rw [hwp_eq]
    cases hia : h.insideAbs with
    | true =>
      ihave Hres : (⌜ReorgWF Ω' ((ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)⌝ ∗
          OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ((ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) $$ [Hframe]
      · iapply (expandPair_abs_sound hwf hm hlook hfresh₀ hfresh₁ hne hupd huniq hia hρ_σ hwt₀ hwt₁)
        iexact Hframe
      icases Hres with ⟨%hwf', Hframe'⟩; imodintro
      iexists _; isplitl []; · ipureintro; exact hwf'
      iframe Hframe' Hwp
    | false =>
      ihave Hres : (|={E}=> ⌜ReorgWF Ω' ((ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)⌝ ∗
          OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ((ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) $$ [Hframe]
      · iapply (expandPair_nonAbs_sound hwf hm hlook hfresh₀ hfresh₁ hne hupd huniq hia hρ_σ hwt₀ hwt₁)
        iexact Hframe
      imod Hres with ⟨%hwf', Hframe'⟩; imodintro
      iexists _; isplitl []; · ipureintro; exact hwf'
      iframe Hframe' Hwp

private theorem wp_substMany_holeToExprStateHLLC_borrowMut_keep {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ : HLLCEnv}
    {h : Hole} {id : Ident} {ℓ : Loan} {v : Val} {f_v fl_v : FracMap}
    {v_in_llbc : LLBC.Val} {hv_root hv_v : HLLC.Val} {e_v : HLLC.Expr}
    (hr : h.root = .id id) (hbor : Ω.lookup h = some (.borrowMut ℓ v))
    (htr : holeToExprStateHLLC Ω h = some e_v)
    (hρ : ρ.lookup? (identToHLLC id) = some hv_root)
    (hlk_hv : hllcValLookup? hv_root (holeToValHole h) = some hv_v) :
    OwnValLoanFrac (GF := GF) L S ρ f_v fl_v v v_in_llbc hv_v ⊢
      ⌜∀ Φ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog (e_v.substMany ρ) Φ = iprop(|={E}=> Φ (.val hv_v))⌝ ∗
      OwnValLoanFrac (GF := GF) L S ρ f_v fl_v v v_in_llbc hv_v := by
  have hprev : evalHolePrev? ρ h = some hv_v := (evalHolePrev?_eq_hllcValLookup? hr hρ).trans hlk_hv
  have hmap : (Ω.lookup h).map Val.stripLoans = some (.borrowMut ℓ v) := by simp [hbor, Val.stripLoans]
  cases v with
  | sym σ τ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%hσ, %hp, %hsz, %hf, %hfl⟩
    isplitl []
    · ipureintro; intro Φ
      exact wp_substMany_holeToExprStateHLLC htr (fun _ _ hs => by rw [hmap] at hs; cases hs)
        (fun _ σ' _ hb' => by rw [hmap] at hb'; cases hb'; exact hσ) (fun _ _ => hprev) Φ
    · ipureintro; exact ⟨hσ, hp, hsz, hf, hfl⟩
  | _ =>
    iintro Hvf
    isplitl []
    · ipureintro; intro Φ
      exact wp_substMany_holeToExprStateHLLC htr (fun _ _ hs => by rw [hmap] at hs; cases hs)
        (fun _ _ _ hb' => by rw [hmap] at hb'; cases hb') (fun _ _ => hprev) Φ
    · iexact Hvf

private theorem OwnValLoanFrac.sizeof_eq_keep {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} :
    ∀ {v : Val} {f fl : FracMap} {v_llbc : LLBC.Val} {hv : HLLC.Val},
      OwnValLoanFrac (GF := GF) L S ρ f fl v v_llbc hv ⊢
        ⌜v_llbc.sizeof = v.sizeof⌝ ∗ OwnValLoanFrac (GF := GF) L S ρ f fl v v_llbc hv := by
  intro v f fl v_llbc hv
  iintro Hvf
  icases OwnValLoanFrac.sizeof_eq $$ Hvf with %hsz
  isplitl []; · ipureintro; exact hsz
  · iexact Hvf

private theorem EvalVal.congr_findSharedLoanVal?_sym {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv}
    (hfind : ∀ ℓ', Ω₂.findSharedLoanVal? ℓ' = Ω₁.findSharedLoanVal? ℓ')
    (hsym : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    ∀ {w : Val} {hv? : Option HLLC.Val}, EvalVal Ω₁ ρ₁ w hv? → EvalVal Ω₂ ρ₂ w hv? := by
  intro w hv? hew
  induction hew with
  | lit l => exact .lit l
  | sym σ τ => rw [← hsym σ]; exact .sym σ τ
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
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ => simp [valHasNoLoanShr, Val.containsLoanShr]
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
    v.activeLoansMutTyped = [] ∧ v.activeBorrowsMut = [] ∧
    (∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.false) ∧
    (∀ ℓ', v.containsLoanShr ℓ' = Bool.false) := by
  induction v generalizing τ with
  | lit l =>
    cases l <;> cases τ <;> simp_all [Val.hasPlainTy, Val.ty, activeLoanMutTys, activeBorrowMutTys,
      Val.activeLoansMutTyped, Val.activeBorrowsMut, Val.containsBorrowShrRes, Val.containsLoanShr]
  | sym σ τ' =>
    simp only [Val.hasPlainTy, beq_iff_eq] at hp; subst hp
    simp [Val.ty, activeLoanMutTys, activeBorrowMutTys, Val.activeLoansMutTyped,
      Val.activeBorrowsMut, Val.containsBorrowShrRes, Val.containsLoanShr]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true] at hp <;> try contradiction
    obtain ⟨t0, a1, a2, a3, a4, a5, a6⟩ := ih₀ hp.1; obtain ⟨t1, b1, b2, b3, b4, b5, b6⟩ := ih₁ hp.2
    refine ⟨by simp [Val.ty, t0, t1], by simp [activeLoanMutTys, a1, b1], by simp [activeBorrowMutTys, a2, b2],
      by simp [Val.activeLoansMutTyped, a3, b3], by simp [Val.activeBorrowsMut, a4, b4],
      fun ℓ' => by simp [Val.containsBorrowShrRes, a5 ℓ', b5 ℓ'], fun ℓ' => by simp [Val.containsLoanShr, a6 ℓ', b6 ℓ']⟩
  | left v₀ τ₁' ih =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp <;> try contradiction
    obtain ⟨t0, a1, a2, a3, a4, a5, a6⟩ := ih hp.2
    exact ⟨by simp [Val.ty, t0, hp.1], by simpa [activeLoanMutTys] using a1, by simpa [activeBorrowMutTys] using a2,
      by simpa [Val.activeLoansMutTyped] using a3, by simpa [Val.activeBorrowsMut] using a4, a5, a6⟩
  | right v₀ τ₀' ih =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp <;> try contradiction
    obtain ⟨t0, a1, a2, a3, a4, a5, a6⟩ := ih hp.2
    exact ⟨by simp [Val.ty, t0, hp.1], by simpa [activeLoanMutTys] using a1, by simpa [activeBorrowMutTys] using a2,
      by simpa [Val.activeLoansMutTyped] using a3, by simpa [Val.activeBorrowsMut] using a4, a5, a6⟩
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
  obtain ⟨hty, hp1, hp2, _, hp4, hp5, hp6⟩ := hasPlainTy_props hp
  induction v_rl generalizing vh v_rl' with
  | loanMut ℓ' τ' =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; cases hlook; subst hupd
      exact ⟨by simp [Val.ty, hty], by simp [activeBorrowMutTys, hp2],
        by simp [Val.activeBorrowsMut, hp4],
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
          by simp [Val.activeBorrowsMut, q2],
          fun ℓ' => by simp [Val.containsBorrowShrRes, q3 ℓ'],
          fun ℓ' => by simp [Val.containsLoanShr, q4 ℓ'],
          l₁, l₂ ++ activeLoanMutTys v₁, by simp [activeLoanMutTys, hl1, List.append_assoc],
          by simp [activeLoanMutTys, hl2, List.append_assoc]⟩
      · obtain ⟨v₁', h1, rfl⟩ := hupd; obtain ⟨qt, q1, q2, q3, q4, l₁, l₂, hl1, hl2⟩ := ih₁ hlook h1
        exact ⟨by simp [Val.ty, qt], by simp [activeBorrowMutTys, q1],
          by simp [Val.activeBorrowsMut, q2],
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
      · first | exact q2 | simp [Val.activeBorrowsMut]
  | _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

private theorem OwnIdEntry.mk_some_loc {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {id : Ident} {v : Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} {loc : LLBC.Iris.RtLoc}
    (hloc : some loc = idRtLoc? uMap bMap id)
    (hρ : v.isBot = Bool.false → ρ.lookup? (identToHLLC id) = some hv) :
    (loc ↦llbc v_llbc) -∗ OwnValLoanFrac L S ρ (fracs id) (loanFracs id) v v_llbc hv -∗
      OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v := by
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
          simp only [RegionAbs.containsLoan, List.any_eq_true] at hc ⊢
          obtain ⟨z, hz, hcz⟩ := hc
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
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {Ω Ω₁ Ω' : State} {ρ : HLLCEnv} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    {k : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hna_loan : h_loan.insideAbs = Bool.false) (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁) (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof) (huniq : h_loan.UniqueAbsIn Ω) (hty : EqUpToRegions (stateValTy Ω v) τ)
    (hr_eq : h_loan.root = h_borrow.root) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
      HLLC.Iris.wpM E prog_hllc ((applyReorgEndMut Ω h_loan h_borrow k).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ' ∗
        HLLC.Iris.wpM E prog_hllc (k.substMany ρ') Φ := by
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
  obtain ⟨e_v, he_tr⟩ := holeToExprStateHLLC_ne_none_borrowMut hnotInAbs hbor
  obtain ⟨x_root, e_upd, hu_expr⟩ := holeUpdateExprHLLC_ne_none hna_loan e_v
  have ⟨hv_no_shr, hv_no_cs⟩ := canEndMutBor_noLoanShr hvalid
  have hdisj_llbc := toLLBCValHole_disjoint_of_same_root hr_eq hdisj
  have hcs_r_eq : ∀ ℓ', v_r'.containsLoanShr ℓ' = v_rb.containsLoanShr ℓ' := fun ℓ' =>
    (Val.containsLoanShr_update_self_eq hvl_l₁ hvu_l (fun _ => by simp [Val.containsLoanShr]) hv_no_cs ℓ').trans
      (Val.containsLoanShr_update_self_eq hvl_b hvu_b (fun ℓ'' => by simp [Val.containsLoanShr, hv_no_cs ℓ''])
        (fun _ => by simp [Val.containsLoanShr]) ℓ')
  iintro Hframe Hwp
  icases OwnStateFrameAt.destr $$ Hframe with
    ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
      ⟨%hnoTmp, %habs_nodup, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
       %hq, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      #Hinv, Henv, Habs, Hpool⟩
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases OwnIdEntry.open_raw $$ Hid with ⟨%v_llbc, %hv_r, %loc?, ⟨%hloc, %hid_ok, %hρ_r, %hno_r⟩, Hpt, Hvf, _⟩
  cases loc? with
  | none => exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_r rfl) hvl_b; simp [valHasNoBorrowMutAndLoans] at this
  | some loc =>
    ihave Hpt₀ : (loc ↦llbc v_llbc) $$ [Hpt]
    · dsimp only [optPointsToLoc]; iexact Hpt
    have hρ_rb : ρ.lookup? (identToHLLC id₀) = some hv_r := hρ_r (Val.isBot_false_of_lookup_ne_bot hvl_b rfl)
    icases (OwnValLoanFrac.lookup_update_acc_same hvl_b hns_vb) $$ Hvf with
      ⟨%u_b_llbc, %hv_v, %f_bor, %f_ctx₁, %fl_bor, %fl_ctx₁, ⟨%hll_b, %hhv_b, %hf₁, %hfl₁⟩, Hvf_bor, Hclose_vf₁⟩
    ihave Hvf_bor_u : (∃ v_in_llbc, ⌜u_b_llbc = .borrowMut (L ℓ) v_in_llbc⌝ ∗ OwnValLoanFrac L S ρ f_bor fl_bor v v_in_llbc hv_v) $$ [Hvf_bor]
    · dsimp only [OwnValLoanFrac]; iexact Hvf_bor
    icases Hvf_bor_u with ⟨%v_in_llbc, %hu_b_eq, Hvf_v⟩; subst hu_b_eq
    icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hv_no_shr) $$ Hvf_v with %hfl_bor_emp
    subst hfl_bor_emp
    icases wp_substMany_holeToExprStateHLLC_borrowMut_keep (E := E) (prog := prog_hllc) hr_b hbor he_tr hρ_rb hhv_b $$ Hvf_v with
      ⟨%he_v_wp, Hvf_v⟩
    icases OwnValLoanFrac.sizeof_eq_keep $$ Hvf_v with ⟨%hsz_v, Hvf_v⟩
    ihave Hbot := OwnValLoanFrac.of_bot (GF := GF) (L := L) (S := S) (ρ := ρ) (.refMut 0 v.ty) hv_v
    icases Hclose_vf₁ $$ %(.bot (.refMut 0 v.ty)) %(.bot (toLLBCTy (.refMut 0 v.ty))) %hv_v %FracMap.empty %FracMap.empty %v_rb₁ %hvu_b Hbot with
      ⟨%v_llbc₁, %hv_r₁, ⟨%hvu_b_llbc, %hvu_b_hv⟩, Hvf₁⟩
    have hhv_r₁_eq : hv_r₁ = hv_r := by rw [hllcValUpdate?_self hv_r (holeToValHole h_borrow) hhv_b] at hvu_b_hv; cases hvu_b_hv; rfl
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
    ihave Hpt' : (|={E}=> loc ↦llbc v_llbc') $$ [Hpt₀]
    · iapply (LLBC.Iris.reorg_endMutBorrow_same hsub hdisj_llbc hll_l hll_b hvu_b_llbc hvu_l_llbc
        hsz_llbc hsz_bot hns_l hns_b) $$ Hinv Hpt₀
    let ρ' := ρ.set (identToHLLC id₀) hv_upd
    have hno_abs_loan : ∀ absId idx, h_loan.root ≠ HoleRoot.abs absId idx := fun a i h => by rw [hr_l] at h; cases h
    have hupd_val : holeUpdateVal? ρ h_loan hv_v = some (id₀, hv_upd) := holeUpdateVal?_eq_hllcValUpdate? hr_l hρ_rb hhv_l hvu_l_hv
    have hwp_eq : HLLC.Iris.wpM E prog_hllc ((applyReorgEndMut Ω h_loan h_borrow k).substMany ρ) Φ =
        HLLC.Iris.wpM E prog_hllc (k.substMany (ρ.set (identToHLLC id₀) hv_upd)) Φ :=
      wp_substMany_applyReorgEndMut_nonAbs (k := k) he_tr hno_abs_loan hu_expr hupd_val he_v_wp Φ
    have hsym_ρ : ∀ σ, ρ.lookup? (symVar σ) = ρ'.lookup? (symVar σ) := fun σ => by
      simp [ρ', HLLCEnv.lookup?_set, (identToHLLC_ne_symVar _ _).symm]
    have hwf' := hwf.preserves_endMutBorrow (k := k) hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize
      (fun h => by rw [hna_loan] at h; cases h) huniq hty (fun σ => (hsym_ρ σ).symm)
    have hnoTmp' : ρ'.NoTmpVars := fun j => by
      have hne_t : tmpVar j ≠ identToHLLC id₀ := fun h => by rw [← h, hnoTmp j] at hρ_rb; cases hρ_rb
      simp [ρ', HLLCEnv.lookup?_set, hne_t, hnoTmp j]
    have hid_ρ : ∀ (id' : Ident), id' ≠ id₀ → ρ'.lookup? (identToHLLC id') = ρ.lookup? (identToHLLC id') :=
      fun id' hne => by simp [ρ', HLLCEnv.lookup?_set, mt identToHLLC_inj.mp hne]
    have hback_ρ : ∀ B ∈ Ω.abs, ρ'.lookup? (backVar B.absId) = ρ.lookup? (backVar B.absId) := fun B _ => by
      simp [ρ', HLLCEnv.lookup?_set, (identToHLLC_ne_backVar _ _).symm]
    ihave Hvf' : OwnValLoanFrac L S ρ' (fracsEnv id₀) (loanFracsEnv id₀) v_r' v_llbc' hv_upd $$ [Hvf_out]
    · rw [← hfrac_id, ← hlfrac_id]; iapply (OwnValLoanFrac.congr_env (fun σ _ => hsym_ρ σ)); iexact Hvf_out
    ihave Hrest' : ([∗map] k ↦ w ∈ delete Ω.env id₀, OwnIdEntry L S ρ' uMap bMap fracsEnv loanFracsEnv k w) $$ [Hrest]
    · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hdel =>
        OwnIdEntry.congr_env (fun _ => hid_ρ id' (fun h => by subst h; simp [Iris.Std.get?, Iris.Std.delete] at hdel))
          (fun σ _ => hsym_ρ σ)) $$ Hrest
    ihave Habs' : OwnAbsList E prog_hllc L S ρ' fracsReq fracsOut Ω.abs $$ [Habs]
    · iapply (OwnAbsList.congr_env hback_ρ) $$ Habs
    rw [hwp_eq]
    imod Hpt' with Hpt'
    ihave Hid' : OwnIdEntry L S ρ' uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hpt' Hvf']
    · iapply (OwnIdEntry.mk_some_loc hloc (fun _ => by simp [ρ', HLLCEnv.lookup?_set])) $$ Hpt' Hvf'
    ihave Henv' : ([∗map] k ↦ w ∈ ((Ω.set id₀ v_rb₁).set id₀ v_r').env,
        OwnIdEntry L S ρ' uMap bMap fracsEnv loanFracsEnv k w) $$ [Hid' Hrest']
    · dsimp only [State.set]
      iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2
      rw [env_delete_insert_self]; iframe Hid' Hrest'
    imodintro; iexists ρ'; isplitl []; · ipureintro; exact hwf'
    isplitr [Hwp]
    · unfold OwnStateFrameAt OwnStateWith
      iexists L, S, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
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
      isplitl []
      · ipureintro
        refine ⟨hnoTmp', habs_nodup, hls_nodup, hpool_mem,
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
          exact ⟨u_pl, hv_s, hSℓ, hno_ls, ValMatchesLLBC.congr_env (fun σ _ => hsym_ρ σ) hvm⟩
        · intro ℓ' u_pl hv_s hq' hS'
          obtain ⟨w, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq' hS'
          have hfw' : ((Ω.set id₀ v_rb₁).set id₀ v_r').findSharedLoanVal? ℓ' = some w := by
            rw [hfind₂, hfind₁]; exact hfw
          exact ⟨w, hfw', EvalVal.congr_findSharedLoanVal?_sym
            (fun ℓ'' => (hfind₂ ℓ'').trans (hfind₁ ℓ'')) (fun σ => (hsym_ρ σ).symm) hew⟩
        · intro ℓ' ℓ_pl hLe
          obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
          have hne_ℓ : ℓ' ≠ ℓ := fun heq => hnmut (heq ▸ endMutBorrow_hasLoanMut hloan)
          exact ⟨endMutBorrow_containsLoan_fwd hwf.wf.allUniqueAbs hbor hnotInAbs hlook₁ hupd₁ hupd₂ hne_ℓ hcl,
            fun hc' => hnshr (hcls_back ℓ' hc'),
            fun hcm' => hnmut (endMutBorrow_containsLoanMut_back hwf.wf.allUniqueAbs hbor hnotInAbs hvalid hlook₁ hupd₁ hupd₂ hcm'),
            hLeq⟩
      dsimp only [State.set]; iframe Hinv Henv' Habs' Hpool
    · iexact Hwp

private theorem endMutBorrow_nonAbs_diff_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {Ω Ω₁ Ω' : State} {ρ : HLLCEnv} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    {k : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hna_loan : h_loan.insideAbs = Bool.false) (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁) (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof) (huniq : h_loan.UniqueAbsIn Ω) (hty : EqUpToRegions (stateValTy Ω v) τ)
    (hr_neq : h_loan.root ≠ h_borrow.root) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
      HLLC.Iris.wpM E prog_hllc ((applyReorgEndMut Ω h_loan h_borrow k).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ' ∗
        HLLC.Iris.wpM E prog_hllc (k.substMany ρ') Φ := by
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
  obtain ⟨e_v, he_tr⟩ := holeToExprStateHLLC_ne_none_borrowMut hnotInAbs hbor
  obtain ⟨x_root, e_upd, hu_expr⟩ := holeUpdateExprHLLC_ne_none hna_loan e_v
  have ⟨hv_no_shr, hv_no_cs⟩ := canEndMutBor_noLoanShr hvalid
  have hcs_b_eq : ∀ ℓ', v_rb₁.containsLoanShr ℓ' = v_rb.containsLoanShr ℓ' :=
    Val.containsLoanShr_update_self_eq hvl_b hvu_b (fun ℓ'' => by simp [Val.containsLoanShr, hv_no_cs ℓ''])
      (fun _ => by simp [Val.containsLoanShr])
  have hcs_l_eq : ∀ ℓ', v_rl'.containsLoanShr ℓ' = v_rl.containsLoanShr ℓ' :=
    Val.containsLoanShr_update_self_eq hvl_l hvu_l (fun _ => by simp [Val.containsLoanShr]) hv_no_cs
  iintro Hframe Hwp
  icases OwnStateFrameAt.destr $$ Hframe with
    ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
      ⟨%hnoTmp, %habs_nodup, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
       %hq, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      #Hinv, Henv, Habs, Hpool⟩
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget_b).1 $$ Henv with ⟨Hid_b, Hrest⟩
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget_l_del).1 $$ Hrest with ⟨Hid_l, Hrest₂⟩
  icases OwnIdEntry.open_raw $$ Hid_b with ⟨%v_b_llbc, %hv_rb, %loc_b?, ⟨%hloc_b, _, %hρ_b, %hno_b⟩, Hpt_b, Hvf_b, _⟩
  icases OwnIdEntry.open_raw $$ Hid_l with ⟨%v_l_llbc, %hv_rl, %loc_l?, ⟨%hloc_l, _, %hρ_l, %hno_l⟩, Hpt_l, Hvf_l, _⟩
  cases loc_b? with
  | none => exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_b rfl) hvl_b; simp [valHasNoBorrowMutAndLoans] at this
  | some loc_b => cases loc_l? with
    | none => exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_l rfl) hvl_l; simp [valHasNoBorrowMutAndLoans] at this
    | some loc_l =>
      ihave Hpt_b₀ : (loc_b ↦llbc v_b_llbc) $$ [Hpt_b]
      · dsimp only [optPointsToLoc]; iexact Hpt_b
      ihave Hpt_l₀ : (loc_l ↦llbc v_l_llbc) $$ [Hpt_l]
      · dsimp only [optPointsToLoc]; iexact Hpt_l
      have hρ_rb : ρ.lookup? (identToHLLC id_b) = some hv_rb := hρ_b (Val.isBot_false_of_lookup_ne_bot hvl_b rfl)
      have hρ_rl : ρ.lookup? (identToHLLC id_l) = some hv_rl := hρ_l (Val.isBot_false_of_lookup_ne_bot hvl_l rfl)
      icases (OwnValLoanFrac.lookup_update_acc_same hvl_b hns_vb) $$ Hvf_b with
        ⟨%u_b_llbc, %hv_v, %f_bor, %f_ctx_b, %fl_bor, %fl_ctx_b, ⟨%hll_b, %hhv_b, %hf_b, %hfl_b⟩, Hvf_bor, Hclose_vf_b⟩
      ihave Hvf_bor_u : (∃ v_in_llbc, ⌜u_b_llbc = .borrowMut (L ℓ) v_in_llbc⌝ ∗ OwnValLoanFrac L S ρ f_bor fl_bor v v_in_llbc hv_v) $$ [Hvf_bor]
      · dsimp only [OwnValLoanFrac]; iexact Hvf_bor
      icases Hvf_bor_u with ⟨%v_in_llbc, %hu_b_eq, Hvf_v⟩; subst hu_b_eq
      icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hv_no_shr) $$ Hvf_v with %hfl_bor_emp
      subst hfl_bor_emp
      icases wp_substMany_holeToExprStateHLLC_borrowMut_keep (E := E) (prog := prog_hllc) hr_b hbor he_tr hρ_rb hhv_b $$ Hvf_v with
        ⟨%he_v_wp, Hvf_v⟩
      icases OwnValLoanFrac.sizeof_eq_keep $$ Hvf_v with ⟨%hsz_v, Hvf_v⟩
      ihave Hbot := OwnValLoanFrac.of_bot (GF := GF) (L := L) (S := S) (ρ := ρ) (.refMut 0 v.ty) hv_v
      icases Hclose_vf_b $$ %(.bot (.refMut 0 v.ty)) %(.bot (toLLBCTy (.refMut 0 v.ty))) %hv_v %FracMap.empty %FracMap.empty %v_rb₁ %hvu_b Hbot with
        ⟨%v_b_llbc', %hv_rb', ⟨%hvu_b_llbc, %hvu_b_hv⟩, Hvf_b'⟩
      have hhv_rb'_eq : hv_rb' = hv_rb := by rw [hllcValUpdate?_self hv_rb (holeToValHole h_borrow) hhv_b] at hvu_b_hv; cases hvu_b_hv; rfl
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
      ihave Hpts' : (|={E}=> loc_l ↦llbc v_l_llbc' ∗ loc_b ↦llbc v_b_llbc') $$ [Hpt_l₀ Hpt_b₀]
      · iapply (LLBC.Iris.reorg_endMutBorrow hsub hll_l hll_b hvu_l_llbc hvu_b_llbc hsz_llbc hsz_bot hns_l hns_b) $$ Hinv Hpt_l₀ Hpt_b₀
      let ρ' := ρ.set (identToHLLC id_l) hv_upd
      let fracsEnv' : Ident → FracMap := fun id' =>
        if (id' == id_l) = Bool.true then f_bor.add f_ctx_l else if (id' == id_b) = Bool.true then FracMap.empty.add f_ctx_b else fracsEnv id'
      have hno_abs_loan : ∀ absId idx, h_loan.root ≠ HoleRoot.abs absId idx := fun a i h => by rw [hr_l] at h; cases h
      have hupd_val : holeUpdateVal? ρ h_loan hv_v = some (id_l, hv_upd) := holeUpdateVal?_eq_hllcValUpdate? hr_l hρ_rl hhv_l hvu_l_hv
      have hwp_eq : HLLC.Iris.wpM E prog_hllc ((applyReorgEndMut Ω h_loan h_borrow k).substMany ρ) Φ =
          HLLC.Iris.wpM E prog_hllc (k.substMany (ρ.set (identToHLLC id_l) hv_upd)) Φ :=
        wp_substMany_applyReorgEndMut_nonAbs (k := k) he_tr hno_abs_loan hu_expr hupd_val he_v_wp Φ
      have hsym_ρ : ∀ σ, ρ.lookup? (symVar σ) = ρ'.lookup? (symVar σ) := fun σ => by
        simp [ρ', HLLCEnv.lookup?_set, (identToHLLC_ne_symVar _ _).symm]
      have hwf' := hwf.preserves_endMutBorrow (k := k) hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize
        (fun h => by rw [hna_loan] at h; cases h) huniq hty (fun σ => (hsym_ρ σ).symm)
      have hnoTmp' : ρ'.NoTmpVars := fun j => by
        have hne_t : tmpVar j ≠ identToHLLC id_l := fun h => by rw [← h, hnoTmp j] at hρ_rl; cases hρ_rl
        simp [ρ', HLLCEnv.lookup?_set, hne_t, hnoTmp j]
      have hid_ρ : ∀ (id' : Ident), id' ≠ id_l → ρ'.lookup? (identToHLLC id') = ρ.lookup? (identToHLLC id') :=
        fun id' hne' => by simp [ρ', HLLCEnv.lookup?_set, mt identToHLLC_inj.mp hne']
      have hback_ρ : ∀ B ∈ Ω.abs, ρ'.lookup? (backVar B.absId) = ρ.lookup? (backVar B.absId) := fun B _ => by
        simp [ρ', HLLCEnv.lookup?_set, (identToHLLC_ne_backVar _ _).symm]
      ihave Hvf_b'' : OwnValLoanFrac L S ρ' (fracsEnv' id_b) (loanFracsEnv id_b) v_rb₁ v_b_llbc' hv_rb $$ [Hvf_b']
      · simp only [fracsEnv', beq_self_eq_true, beq_false_of_ne hne.symm, ↓reduceIte, Bool.false_eq_true, hfl_b]
        iapply (OwnValLoanFrac.congr_env (fun σ _ => hsym_ρ σ)); iexact Hvf_b'
      ihave Hvf_l'' : OwnValLoanFrac L S ρ' (fracsEnv' id_l) (loanFracsEnv id_l) v_rl' v_l_llbc' hv_upd $$ [Hvf_l']
      · simp only [fracsEnv', beq_self_eq_true, ↓reduceIte, hfl_l]
        iapply (OwnValLoanFrac.congr_env (fun σ _ => hsym_ρ σ)); iexact Hvf_l'
      ihave Hrest₂' : ([∗map] k ↦ w ∈ Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l,
          OwnIdEntry L S ρ' uMap bMap fracsEnv' loanFracsEnv k w) $$ [Hrest₂]
      · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hdel => by
          have hnl : id' ≠ id_l := fun h => by subst h; simp [Iris.Std.get?, Iris.Std.delete] at hdel
          have hnb : id' ≠ id_b := fun h => by subst h; rw [env_delete_comm] at hdel; simp [Iris.Std.get?, Iris.Std.delete] at hdel
          refine OwnIdEntry.congr_env (fun _ => hid_ρ id' hnl) (fun σ _ => hsym_ρ σ) |>.trans ?_
          exact OwnIdEntry.congr_frac (by simp [fracsEnv', hnl, hnb]) rfl) $$ Hrest₂
      ihave Habs' : OwnAbsList E prog_hllc L S ρ' fracsReq fracsOut Ω.abs $$ [Habs]
      · iapply (OwnAbsList.congr_env hback_ρ) $$ Habs
      rw [hwp_eq]
      imod Hpts' with ⟨Hpt_l', Hpt_b'⟩
      ihave Hid_b' : OwnIdEntry L S ρ' uMap bMap fracsEnv' loanFracsEnv id_b v_rb₁ $$ [Hpt_b' Hvf_b'']
      · iapply (OwnIdEntry.mk_some_loc hloc_b (fun _ => (hid_ρ id_b hne.symm).trans hρ_rb)) $$ Hpt_b' Hvf_b''
      ihave Hid_l' : OwnIdEntry L S ρ' uMap bMap fracsEnv' loanFracsEnv id_l v_rl' $$ [Hpt_l' Hvf_l'']
      · iapply (OwnIdEntry.mk_some_loc hloc_l (fun _ => by simp [ρ', HLLCEnv.lookup?_set])) $$ Hpt_l' Hvf_l''
      ihave Henv' : ([∗map] k ↦ w ∈ ((Ω.set id_b v_rb₁).set id_l v_rl').env,
          OwnIdEntry L S ρ' uMap bMap fracsEnv' loanFracsEnv k w) $$ [Hid_l' Hid_b' Hrest₂']
      · dsimp only [State.set]
        iapply (bigSepM_insert2_delete2 (OwnIdEntry L S ρ' uMap bMap fracsEnv' loanFracsEnv) hne)
        iframe Hid_l' Hid_b' Hrest₂'
      imodintro; iexists ρ'; isplitl []; · ipureintro; exact hwf'
      isplitr [Hwp]
      · unfold OwnStateFrameAt OwnStateWith
        iexists L, S, uMap, fracsEnv', loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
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
        isplitl []
        · ipureintro
          refine ⟨hnoTmp', habs_nodup, hls_nodup, hpool_mem,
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
            exact ⟨u_pl, hv_s, hSℓ, hno_ls, ValMatchesLLBC.congr_env (fun σ _ => hsym_ρ σ) hvm⟩
          · intro ℓ' u_pl hv_s hq' hS'
            obtain ⟨w, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq' hS'
            have hfw' : ((Ω.set id_b v_rb₁).set id_l v_rl').findSharedLoanVal? ℓ' = some w := by
              rw [hfind₂, hfind₁]; exact hfw
            exact ⟨w, hfw', EvalVal.congr_findSharedLoanVal?_sym
              (fun ℓ'' => (hfind₂ ℓ'').trans (hfind₁ ℓ'')) (fun σ => (hsym_ρ σ).symm) hew⟩
          · intro ℓ' ℓ_pl hLe
            obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
            have hne_ℓ : ℓ' ≠ ℓ := fun heq => hnmut (heq ▸ endMutBorrow_hasLoanMut hloan)
            exact ⟨endMutBorrow_containsLoan_fwd hwf.wf.allUniqueAbs hbor hnotInAbs hlook₁ hupd₁ hupd₂ hne_ℓ hcl,
              fun hc' => hnshr (hcls_back ℓ' hc'),
              fun hcm' => hnmut (endMutBorrow_containsLoanMut_back hwf.wf.allUniqueAbs hbor hnotInAbs hvalid hlook₁ hupd₁ hupd₂ hcm'),
              hLeq⟩
        dsimp only [State.set]; iframe Hinv Henv' Habs' Hpool
      · iexact Hwp

private theorem endMutBorrow_nonAbs_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {Ω Ω₁ Ω' : State} {ρ : HLLCEnv} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    {k : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hna_loan : h_loan.insideAbs = Bool.false) (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁) (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof) (huniq : h_loan.UniqueAbsIn Ω) (hty : EqUpToRegions (stateValTy Ω v) τ) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
      HLLC.Iris.wpM E prog_hllc ((applyReorgEndMut Ω h_loan h_borrow k).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ' ∗
        HLLC.Iris.wpM E prog_hllc (k.substMany ρ') Φ := by
  by_cases hr_eq : h_loan.root = h_borrow.root
  · exact endMutBorrow_nonAbs_same_sound hsub hwf hloan hbor hnotInBor hnotInAbs hna_loan hvalid hupd₁ hupd₂ hsize huniq hty hr_eq
  · exact endMutBorrow_nonAbs_diff_sound hsub hwf hloan hbor hnotInBor hnotInAbs hna_loan hvalid hupd₁ hupd₂ hsize huniq hty hr_eq

private theorem val_activeLoansMutTyped_eq (v : Val) :
    v.activeLoansMutTyped = (activeLoanMutTys v).map (fun p => (p.1, eraseTySharp p.2)) := by
  induction v <;> simp [Val.activeLoansMutTyped, activeLoanMutTys, List.map_append] <;> simp [*]

private theorem val_activeLoansMut_eq (v : Val) :
    v.activeLoansMut = (activeLoanMutTys v).map Prod.fst := by
  induction v <;> simp [Val.activeLoansMut, activeLoanMutTys, List.map_append] <;> simp [*]

private theorem val_activeBorrowsMut_length (v : Val) :
    v.activeBorrowsMut.length = (activeBorrowMutTys v).length := by
  induction v <;> simp [Val.activeBorrowsMut, activeBorrowMutTys, *]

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
    let A' : RegionAbs := { absId := A.absId, regions := A.regions, vals := A.vals.set idx v_rl' }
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

private theorem RegionAbs.loansMutTyped_eq (A : RegionAbs) :
    A.loansMutTyped = (regionAbsLoanMutTys A).map (fun p => (p.1, eraseTySharp p.2)) := by
  dsimp only [RegionAbs.loansMutTyped, regionAbsLoanMutTys]
  induction A.vals with
  | nil => simp
  | cons v vs ih => simp [val_activeLoansMutTyped_eq, List.map_append, ih]

private theorem RegionAbs.numLoansMut_eq (A : RegionAbs) :
    A.numLoansMut = (regionAbsLoanMutTys A).length := by
  dsimp only [RegionAbs.numLoansMut, RegionAbs.loansMut, regionAbsLoanMutTys]
  induction A.vals with
  | nil => simp
  | cons v vs ih => simp [val_activeLoansMut_eq, List.length_append, ih]

private theorem map_lookupLoanVal_cons
    {pre : List ((Loan × HLLC.Ty) × HLLC.Val)}
    {xs : List (Loan × HLLC.Ty)} {ys : List HLLC.Val}
    (hl : xs.length = ys.length) (hnd : (xs.map Prod.fst).Nodup)
    (hdisj : ∀ p ∈ xs, ∀ q ∈ pre, q.1.1 ≠ p.1) :
    xs.map (lookupLoanVal (pre ++ xs.zip ys)) = ys := by
  induction xs generalizing pre ys with
  | nil => cases ys with | nil => rfl | cons _ _ => cases hl
  | cons p xs' ih =>
    cases ys with
    | nil => cases hl
    | cons y ys' =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      have hhd : lookupLoanVal (pre ++ (p, y) :: xs'.zip ys') p = y := by
        have hpre : ∀ q ∈ pre, (if (q.1 == p) = Bool.true then some q.2 else none) = none := fun q hq => by
          have hne := hdisj p (List.mem_cons_self) q hq
          have hpne : q.1 ≠ p := fun he => hne (congrArg Prod.fst he)
          simp [beq_false_of_ne hpne]
        have hfs : List.findSome? (fun (x : (Loan × HLLC.Ty) × HLLC.Val) =>
            if (x.1 == p) = Bool.true then some x.2 else none) (pre ++ (p, y) :: xs'.zip ys') = some y := by
          clear ih hl hnd hdisj
          induction pre with
          | nil => simp
          | cons q qs ihp =>
            simp only [List.cons_append, List.findSome?]
            rw [hpre q List.mem_cons_self]
            exact ihp fun q' hq' => hpre q' (List.mem_cons_of_mem _ hq')
        simp only [lookupLoanVal, hfs]
      have htl := @ih (pre ++ [(p, y)]) ys' hl hnd.2 fun p' hp' q hq => by
        rcases List.mem_append.mp hq with hqp | hqp
        · exact hdisj p' (List.mem_cons_of_mem _ hp') q hqp
        · simp only [List.mem_singleton] at hqp; subst hqp
          exact fun he => hnd.1 ⟨p', hp', he.symm⟩
      simp only [List.append_assoc, List.singleton_append] at htl
      simp only [List.zip_cons_cons] at hhd htl ⊢
      simp only [List.map_cons, hhd, htl]

private theorem absMutLoanInputs_append {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} :
    ∀ {L₁ L₂ : List (Loan × Ty)} {hvs₁ hvs₂ : List HLLC.Val},
      L₁.length = hvs₁.length →
      absMutLoanInputs (GF := GF) L (L₁ ++ L₂) (hvs₁ ++ hvs₂) ⊣⊢
        absMutLoanInputs L L₁ hvs₁ ∗ absMutLoanInputs L L₂ hvs₂ := by
  intro L₁; induction L₁ with
  | nil =>
    intro L₂ hvs₁ hvs₂ hl; cases hvs₁ with
    | nil => dsimp only [absMutLoanInputs, List.nil_append]; exact BI.emp_sep.symm
    | cons _ _ => cases hl
  | cons p L₁' ih =>
    intro L₂ hvs₁ hvs₂ hl; cases hvs₁ with
    | nil => cases hl
    | cons hv hvs₁' =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      dsimp only [absMutLoanInputs, List.cons_append]
      istart; isplit
      · iintro ⟨H0, H12⟩; icases (ih hl).1 $$ H12 with ⟨H1, H2⟩; iframe H0 H1 H2
      · iintro ⟨⟨H0, H1⟩, H2⟩; iframe H0; iapply (ih hl).2; iframe H1 H2

private theorem endMutBorrow_abs_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {Ω Ω₁ Ω' : State} {ρ : HLLCEnv} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    {k : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hia_loan : h_loan.insideAbs = Bool.true) (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁) (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof) (hplain : v.hasPlainTy τ = Bool.true)
    (huniq : h_loan.UniqueAbsIn Ω) (hty : EqUpToRegions (stateValTy Ω v) τ) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
      HLLC.Iris.wpM E prog_hllc ((applyReorgEndMut Ω h_loan h_borrow k).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ' ∗
        HLLC.Iris.wpM E prog_hllc (k.substMany ρ') Φ := by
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
  let A' : RegionAbs := { absId := A.absId, regions := A.regions, vals := A.vals.set idx v_rl' }
  have hfind_A' : ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).findAbs? absId = some A' := by
    have hmap : ∀ {abs : List RegionAbs},
        abs.find? (fun B => B.absId == absId) = some A →
        (abs.map fun B => if (B.absId == absId) = Bool.true then
          { absId := B.absId, regions := B.regions, vals := A.vals.set idx v_rl' } else B).find?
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
  obtain ⟨e_v, he_tr⟩ := holeToExprStateHLLC_ne_none_borrowMut hnotInAbs hbor
  let newClosure : HLLC.Val := .lam (tmpVar 0) ((mkReorgEndMutClosureBody absId A A' ℓ τ e_v).substMany (ρ.erase (tmpVar 0)))
  let ρ' := ρ.set (backVar absId) newClosure
  have hwp_eq : HLLC.Iris.wpM E prog_hllc ((applyReorgEndMut Ω h_loan h_borrow k).substMany ρ) Φ =
      HLLC.Iris.wpM E prog_hllc (k.substMany ρ') Φ :=
    wp_substMany_applyReorgEndMut_abs (MSpecs := HLLC.Iris.HasMagicSpecs.mspecs)
      (E := E) (prog := prog_hllc) (ρ := ρ) (k := k)
      he_tr hr_l hfind_A hloan hbor hupd₁ hupd₂ hfind_A' Φ
  iintro Hframe Hwp
  icases OwnStateFrameAt.destr $$ Hframe with
    ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
      ⟨%hnoTmp, %habs_nodup, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
       %hq, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      #Hinv, Henv, Habs, Hpool⟩
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget_b).1 $$ Henv with ⟨Hid_b, Hrest⟩
  icases OwnIdEntry.open_raw $$ Hid_b with ⟨%v_b_llbc, %hv_rb, %loc_b?, ⟨%hloc_b, _, %hρ_b, %hno_b⟩, Hpt_b, Hvf_b, _⟩
  cases loc_b? with
  | none => exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_b rfl) hvl_b; simp [valHasNoBorrowMutAndLoans] at this
  | some loc_b =>
    ihave Hpt_b₀ : (loc_b ↦llbc v_b_llbc) $$ [Hpt_b]
    · dsimp only [optPointsToLoc]; iexact Hpt_b
    have hρ_rb : ρ.lookup? (identToHLLC id_b) = some hv_rb := hρ_b (Val.isBot_false_of_lookup_ne_bot hvl_b rfl)
    icases (OwnValLoanFrac.lookup_update_acc_same hvl_b hns_vb) $$ Hvf_b with
      ⟨%u_b_llbc, %hv_v, %f_bor, %f_ctx_b, %fl_bor, %fl_ctx_b, ⟨%hll_b, %hhv_b, %hf_b, %hfl_b⟩, Hvf_bor, Hclose_vf_b⟩
    ihave Hvf_bor_u : (∃ v_in_llbc, ⌜u_b_llbc = .borrowMut (L ℓ) v_in_llbc⌝ ∗ OwnValLoanFrac L S ρ f_bor fl_bor v v_in_llbc hv_v) $$ [Hvf_bor]
    · dsimp only [OwnValLoanFrac]; iexact Hvf_bor
    icases Hvf_bor_u with ⟨%v_in_llbc, %hu_b_eq, Hvf_v⟩; subst hu_b_eq
    icases wp_substMany_holeToExprStateHLLC_borrowMut_keep (E := E) (prog := prog_hllc) hr_b hbor he_tr hρ_rb hhv_b $$ Hvf_v with
      ⟨%he_v_wp, Hvf_v⟩
    icases OwnValLoanFrac.ownPlainValTy_of_hasPlainTy hplain $$ Hvf_v with ⟨%hp_v, %hf_bor_emp, %hfl_bor_emp⟩
    have hf_b_ctx : fracsEnv id_b = FracMap.empty.add f_ctx_b := by rw [hf_b, hf_bor_emp]
    have hfl_b_ctx : loanFracsEnv id_b = FracMap.empty.add fl_ctx_b := by rw [hfl_b, hfl_bor_emp]
    ihave Hbot := OwnValLoanFrac.of_bot (GF := GF) (L := L) (S := S) (ρ := ρ) (.refMut 0 v.ty) hv_v
    icases Hclose_vf_b $$ %(.bot (.refMut 0 v.ty)) %(.bot (toLLBCTy (.refMut 0 v.ty))) %hv_v %FracMap.empty %FracMap.empty %v_rb₁ %hvu_b Hbot with
      ⟨%v_b_llbc', %hv_rb', ⟨%hvu_b_llbc, %hvu_b_hv⟩, Hvf_b'⟩
    have hhv_rb'_eq : hv_rb' = hv_rb := by rw [hllcValUpdate?_self hv_rb (holeToValHole h_borrow) hhv_b] at hvu_b_hv; cases hvu_b_hv; rfl
    subst hv_rb'
    have hns_b : (toLLBCValHole (holeToValHole h_borrow)).insideSharedValue = Bool.false := by
      rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hns_bor
    have hsz_bot : (toLLBCTy (.refMut 0 v.ty)).sizeof = 1 := by rw [sizeof_toLLBCTy]; rfl
    ihave Hmove : (|={E}=> ∃ u_anon : LLBC.Unnamed, (loc_b ↦llbc v_b_llbc') ∗ (u_anon ↦anon .borrowMut (L ℓ) v_in_llbc)) $$ [Hpt_b₀]
    · iapply (llbcInv_move_borrowMut_to_anon hsub hll_b hvu_b_llbc hsz_bot hns_b) $$ Hinv Hpt_b₀
    imod Hmove with ⟨%u_anon, Hpt_b', Hanon⟩
    have hA'_props := RegionAbs.endMutBorrow_split hidx hvl_l hvu_l hplain
    obtain ⟨hA'_bm, hA'_nb, hA'_br, hA'_ls, L₁, L₂, hL_A, hL_A'⟩ := hA'_props
    have hnd_A := RegionAbs.loansMut_nodup_of_uniqueLoanMut hwf.wf.uniqueLoanMut hA
    have hsym_ρ : ∀ σ, ρ.lookup? (symVar σ) = ρ'.lookup? (symVar σ) := fun σ => by
      simp [ρ', HLLCEnv.lookup?_set, (backVar_ne_symVar _ _).symm]
    have hwf' := hwf.preserves_endMutBorrow (k := k) hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize
      (fun _ => hplain) huniq hty (fun σ => (hsym_ρ σ).symm)
    have hnoTmp' : ρ'.NoTmpVars := fun j => by
      simp [ρ', HLLCEnv.lookup?_set, (backVar_ne_tmpVar _ j).symm, hnoTmp j]
    have hid_ρ : ∀ (id' : Ident), ρ'.lookup? (identToHLLC id') = ρ.lookup? (identToHLLC id') := fun id' => by
      simp [ρ', HLLCEnv.lookup?_set, identToHLLC_ne_backVar]
    have hback_ne : ∀ B : RegionAbs, B ∈ Ω.abs.filter (fun B => B.absId != A.absId) →
        ρ'.lookup? (backVar B.absId) = ρ.lookup? (backVar B.absId) := fun B hB => by
      simp only [List.mem_filter, bne_iff_ne, ne_eq] at hB
      simp [ρ', HLLCEnv.lookup?_set, mt backVar_inj.mp (hAid ▸ hB.2)]
    ihave Hvf_b'' : OwnValLoanFrac L S ρ' (fracsEnv id_b) (loanFracsEnv id_b) v_rb₁ v_b_llbc' hv_rb $$ [Hvf_b']
    · rw [hf_b_ctx, hfl_b_ctx]; iapply (OwnValLoanFrac.congr_env (fun σ _ => hsym_ρ σ)); iexact Hvf_b'
    have hρ_rb' : ρ'.lookup? (identToHLLC id_b) = some hv_rb := (hid_ρ id_b).trans hρ_rb
    ihave Hid_b' : OwnIdEntry L S ρ' uMap bMap fracsEnv loanFracsEnv id_b v_rb₁ $$ [Hpt_b' Hvf_b'']
    · iapply (OwnIdEntry.mk_some_loc hloc_b (fun _ => hρ_rb')) $$ Hpt_b' Hvf_b''
    ihave Hrest' : ([∗map] k ↦ w ∈ Iris.Std.delete Ω.env id_b, OwnIdEntry L S ρ' uMap bMap fracsEnv loanFracsEnv k w) $$ [Hrest]
    · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} _ =>
        OwnIdEntry.congr_env (fun _ => hid_ρ id') (fun σ _ => hsym_ρ σ)) $$ Hrest
    ihave Henv' : ([∗map] k ↦ w ∈ (Ω.set id_b v_rb₁).env, OwnIdEntry L S ρ' uMap bMap fracsEnv loanFracsEnv k w) $$ [Hid_b' Hrest']
    · dsimp only [State.set]; iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2; iframe Hid_b' Hrest'
    icases (OwnAbsList.focus_abs habs_nodup hA).1 $$ Habs with ⟨HabsA, HabsRest⟩
    ihave HabsRest' : OwnAbsList E prog_hllc L S ρ' fracsReq fracsOut (Ω.abs.filter (fun B => B.absId != A.absId)) $$ [HabsRest]
    · iapply (OwnAbsList.congr_env hback_ne) $$ HabsRest
    ihave HabsA_u : (TriplesAddrAgree L S (NestedShrTriple A.vals) ∗
        ∃ (oldClosure : HLLC.Val) (rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)),
        ⌜ρ.lookup? (backVar A.absId) = some oldClosure ∧
          ∀ ℓ', (fracsReq A.absId ℓ').isSome = Bool.true → A.containsLoanShr ℓ' = Bool.true⌝ ∗
        rawShrTokBag rawHeld ∗ InterpAbs E prog_hllc L S A oldClosure (fracsReq A.absId) rawHeld (fracsOut A.absId)) $$ [HabsA]
    · dsimp only [OwnAbsEntry]; iexact HabsA
    icases HabsA_u with ⟨#HagA, %oldClosure, %rawHeld, ⟨%hv_back, %hq_req⟩, Hraw, Hinterp⟩
    ihave Hinterp_u : (⌜∀ ℓ', (fracsOut A.absId ℓ').isSome = A.containsBorrowShrRes ℓ'⌝ ∗
        ∀ loanHVs, ⌜loanHVs.length = A.numLoansMut⌝ -∗
          ∃ retHVs, ⌜retHVs.length = A.numBorrowsMut ∧
            ∀ (Ψ : HLLC.Iris.Post GF), HLLC.Iris.wpM E prog_hllc
              ((HLLC.Expr.val oldClosure).app (HLLC.Expr.val (mkTupleVal loanHVs))) Ψ =
              iprop(|={E}=> Ψ (HLLC.Iris.RtVal.val (mkTupleVal retHVs)))⌝ ∗
          ∀ ls_in, ⌜ls_in.Nodup ∧ ∀ ℓ', (fracsReq A.absId ℓ').isSome = Bool.true → ℓ' ∈ ls_in⌝ -∗
            absMutLoanInputs L (regionAbsLoanMutTys A) loanHVs -∗
            shrTokBag L S (fracsReq A.absId) ls_in -∗ rawShrTokBag rawHeld ={E}=∗
              ∃ ls_out,
                ⌜ls_out.Nodup ∧ (∀ ℓ', (fracsOut A.absId ℓ').isSome = Bool.true → ℓ' ∈ ls_out)⌝ ∗
                absMutBorrowOutputs L (regionAbsBorrowMutTys A) retHVs ∗
                shrTokBag L S (fracsOut A.absId) ls_out) $$ [Hinterp]
    · dsimp only [InterpAbs]; iexact Hinterp
    icases Hinterp_u with ⟨%hbr_old, Hinterp_fn⟩
    ihave HabsA' : OwnAbsEntry E prog_hllc L S ρ' (fracsReq A.absId) (fracsOut A.absId) A' $$ [Hraw Hanon Hinterp_fn]
    · dsimp only [OwnAbsEntry]
      isplitl []
      · iapply (TriplesAddrAgree.mono (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl_l hvu_l
          (ShrSkelLe.of_noLoanShr (valHasNoLoanShr_of_canEndMutBor hvalid))))) $$ HagA
      iexists newClosure, rawHeld
      isplitl []
      · ipureintro; exact ⟨by simp [ρ', A', hAid, HLLCEnv.lookup?_set], fun ℓ' h => by rw [hA'_ls]; exact hq_req ℓ' h⟩
      iframe Hraw; dsimp only [InterpAbs]
      isplitl []; · ipureintro; intro ℓ'; rw [hA'_br]; exact hbr_old ℓ'
      iintro %remHVs %hrem
      let M₁ := L₁.map (fun p => (p.1, eraseTySharp p.2))
      let M₂ := L₂.map (fun p => (p.1, eraseTySharp p.2))
      let hvs₁ := remHVs.take M₁.length
      let hvs₂ := remHVs.drop M₁.length
      have hlen_A' : A'.numLoansMut = M₁.length + M₂.length := by
        rw [RegionAbs.numLoansMut_eq A', hL_A']; simp [M₁, M₂]
      have hrem_sum : remHVs.length = M₁.length + M₂.length := hrem.trans hlen_A'
      have hlen_hvs₁ : hvs₁.length = M₁.length := by simp [hvs₁, hrem_sum]
      have hlen_hvs₂ : hvs₂.length = M₂.length := by simp [hvs₂, hrem_sum]
      have hrem_split : remHVs = hvs₁ ++ hvs₂ := (List.take_append_drop M₁.length remHVs).symm
      have hM_A : A.loansMutTyped = M₁ ++ [(ℓ, eraseTySharp τ)] ++ M₂ := by
        rw [RegionAbs.loansMutTyped_eq A, hL_A]; simp [M₁, M₂]
      have hM_A' : A'.loansMutTyped = M₁ ++ M₂ := by
        rw [RegionAbs.loansMutTyped_eq A', hL_A']; simp [M₁, M₂]
      let fullTable := ((ℓ, eraseTySharp τ), hv_v) :: A'.loansMutTyped.zip remHVs
      let fullHVs := List.map (lookupLoanVal fullTable) A.loansMutTyped
      have hfull_len : fullHVs.length = A.numLoansMut := by
        simp [fullHVs, RegionAbs.numLoansMut_eq A, RegionAbs.loansMutTyped_eq A]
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
        have h12_eq := map_lookupLoanVal_cons (pre := [((ℓ, eraseTySharp τ), hv_v)])
          (xs := M₁ ++ M₂) (ys := hvs₁ ++ hvs₂) (by simp [hlen_hvs₁, hlen_hvs₂])
          (List.nodup_cons.mp hnd').2 fun p hp q hq => by
            simp only [List.mem_singleton] at hq; subst hq
            exact fun he => (List.nodup_cons.mp hnd').1 (List.mem_map.mpr ⟨p, hp, he.symm⟩)
        have htable_eq : [((ℓ, eraseTySharp τ), hv_v)] ++ (M₁ ++ M₂).zip (hvs₁ ++ hvs₂) = fullTable := by
          simp [fullTable, hM_A', hrem_split]
        rw [htable_eq, List.map_append] at h12_eq
        obtain ⟨hm1, hm2⟩ := List.append_inj h12_eq (by simp [hlen_hvs₁])
        have hhead : lookupLoanVal fullTable (ℓ, eraseTySharp τ) = hv_v := by simp [lookupLoanVal, fullTable]
        simp only [fullHVs, hM_A, List.map_append, List.map_cons, List.map_nil, hm1, hm2, hhead]
      ihave Hret : (∃ retHVs, ⌜retHVs.length = A.numBorrowsMut ∧
          ∀ (Ψ : HLLC.Iris.Post GF), HLLC.Iris.wpM E prog_hllc
            ((HLLC.Expr.val oldClosure).app (HLLC.Expr.val (mkTupleVal fullHVs))) Ψ =
            iprop(|={E}=> Ψ (HLLC.Iris.RtVal.val (mkTupleVal retHVs)))⌝ ∗
          ∀ ls_in, ⌜ls_in.Nodup ∧ ∀ ℓ', (fracsReq A.absId ℓ').isSome = Bool.true → ℓ' ∈ ls_in⌝ -∗
            absMutLoanInputs L (regionAbsLoanMutTys A) fullHVs -∗
            shrTokBag L S (fracsReq A.absId) ls_in -∗ rawShrTokBag rawHeld ={E}=∗
              ∃ ls_out,
                ⌜ls_out.Nodup ∧ (∀ ℓ', (fracsOut A.absId ℓ').isSome = Bool.true → ℓ' ∈ ls_out)⌝ ∗
                absMutBorrowOutputs L (regionAbsBorrowMutTys A) retHVs ∗
                shrTokBag L S (fracsOut A.absId) ls_out) $$ [Hinterp_fn]
      · iapply Hinterp_fn; ipureintro; exact hfull_len
      icases Hret with ⟨%retHVs, ⟨%hret_len, %hret_wp⟩, Hvs_out⟩
      iexists retHVs; isplitl []
      · ipureintro; refine ⟨hret_len.trans hA'_nb.symm, fun Ψ => ?_⟩
        dsimp only [HLLC.Iris.wpM, newClosure]
        rw [wp_app_endMutClosure absId A A' ℓ τ (hAid ▸ hv_back) he_v_wp
          (hasVar_tmpVar_holeToExprStateHLLC_false he_tr) hrem Ψ]
        exact hret_wp Ψ
      iintro %ls_in %hls_in Hinputs Hbag Hraw_in
      ihave Hinp12 : (absMutLoanInputs L L₁ hvs₁ ∗ absMutLoanInputs L L₂ hvs₂) $$ [Hinputs]
      · rw [hL_A', hrem_split]; iapply (absMutLoanInputs_append (by simp [M₁, hlen_hvs₁])).1; iexact Hinputs
      icases Hinp12 with ⟨Hinp1, Hinp2⟩
      ihave Hinputs_full : absMutLoanInputs L (regionAbsLoanMutTys A) fullHVs $$ [Hinp1 Hinp2 Hanon]
      · rw [hL_A, hfull_eq, List.append_assoc, List.append_assoc]
        iapply (absMutLoanInputs_append (by simp [M₁, hlen_hvs₁])).2
        isplitl [Hinp1]; · iexact Hinp1
        dsimp only [absMutLoanInputs, List.cons_append]; isplitr [Hinp2]
        · iexists u_anon, v_in_llbc; iframe Hanon; ipureintro; exact hp_v
        · dsimp only [List.nil_append]; iexact Hinp2
      ihave Hres_vs : (|={E}=> ∃ ls_out,
          ⌜ls_out.Nodup ∧ (∀ ℓ', (fracsOut A.absId ℓ').isSome = Bool.true → ℓ' ∈ ls_out)⌝ ∗
          absMutBorrowOutputs L (regionAbsBorrowMutTys A) retHVs ∗
          shrTokBag L S (fracsOut A.absId) ls_out) $$ [Hvs_out Hinputs_full Hbag Hraw_in]
      · iapply Hvs_out $$ %ls_in %hls_in Hinputs_full Hbag Hraw_in
      imod Hres_vs with ⟨%ls_out, %hls_out, Hbor_out, Hbag_out⟩
      imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
      rw [hA'_bm]; iframe Hbor_out Hbag_out
    ihave Habs' : OwnAbsList E prog_hllc L S ρ' fracsReq fracsOut
        ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).abs $$ [HabsA' HabsRest']
    · dsimp only [State.updateAbsVals, State.set]; rw [← hAid]
      iapply (OwnAbsList.updateAbsVals habs_nodup hA).2; iframe HabsA' HabsRest'
    rw [hwp_eq]; imodintro; iexists ρ'; isplitl []; · ipureintro; exact hwf'
    isplitr [Hwp]
    · unfold OwnStateFrameAt OwnStateWith
      iexists L, S, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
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
      isplitl []
      · ipureintro
        refine ⟨hnoTmp', habs_nodup', hls_nodup, hpool_mem,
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
          exact ⟨u_pl, hv_s, hSℓ, hno_ls, ValMatchesLLBC.congr_env (fun σ _ => hsym_ρ σ) hvm⟩
        · intro ℓ' u_pl hv_s hq' hS'
          obtain ⟨w, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq' hS'
          have hfw' : ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).findSharedLoanVal? ℓ' = some w := by
            rw [hfind₂, hfind₁]; exact hfw
          exact ⟨w, hfw', EvalVal.congr_findSharedLoanVal?_sym
            (fun ℓ'' => (hfind₂ ℓ'').trans (hfind₁ ℓ'')) (fun σ => (hsym_ρ σ).symm) hew⟩
        · intro ℓ' ℓ_pl hLe
          obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
          have hne_ℓ : ℓ' ≠ ℓ := fun heq => hnmut (heq ▸ endMutBorrow_hasLoanMut hloan)
          exact ⟨endMutBorrow_containsLoan_fwd hwf.wf.allUniqueAbs hbor hnotInAbs hlook₁ hupd₁ hupd₂ hne_ℓ hcl,
            fun hc' => hnshr (hcls_back ℓ' hc'),
            fun hcm' => hnmut (endMutBorrow_containsLoanMut_back hwf.wf.allUniqueAbs hbor hnotInAbs hvalid hlook₁ hupd₁ hupd₂ hcm'),
            hLeq⟩
      dsimp only [State.set, State.updateAbsVals]; iframe Hinv Henv' Habs' Hpool
    · iexact Hwp

theorem reorg_endMutBorrow_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {Ω Ω₁ Ω' : State} {ρ : HLLCEnv} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    {k : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁) (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof) (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq : h_loan.UniqueAbsIn Ω) (hty : EqUpToRegions (stateValTy Ω v) τ) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
      HLLC.Iris.wpM E prog_hllc ((applyReorgEndMut Ω h_loan h_borrow k).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ' ∗
        HLLC.Iris.wpM E prog_hllc (k.substMany ρ') Φ := by
  cases hia : h_loan.insideAbs with
  | true =>
    exact endMutBorrow_abs_sound hsub hwf hloan hbor hnotInBor hnotInAbs hia hvalid hupd₁ hupd₂
      hsize (hplain_abs hia) huniq hty
  | false =>
    exact endMutBorrow_nonAbs_sound hsub hwf hloan hbor hnotInBor hnotInAbs hia hvalid hupd₁ hupd₂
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
    {L : Loan → LLBC.Loan} {S : ShrCtx} {f₁ f₂ : FracMap} {ls₁ ls₂ : List Loan}
    (hn₁ : ls₁.Nodup) (hn₂ : ls₂.Nodup)
    (hcov₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ ls₁)
    (hcov₂ : ∀ ℓ, (f₂ ℓ).isSome = Bool.true → ℓ ∈ ls₂) :
    shrTokBag (GF := GF) L S f₁ ls₁ ∗ shrTokBag L S f₂ ls₂ ⊢
      shrTokBag L S (FracMap.add f₁ f₂) (mergeLoanList ls₁ ls₂) := by
  have hnd : (mergeLoanList ls₁ ls₂).Nodup := mergeLoanList_nodup hn₁
  have hm₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ mergeLoanList ls₁ ls₂ :=
    fun ℓ hs => mem_mergeLoanList.mpr (.inl (hcov₁ ℓ hs))
  have hm₂ : ∀ ℓ, (f₂ ℓ).isSome = Bool.true → ℓ ∈ mergeLoanList ls₁ ls₂ :=
    fun ℓ hs => mem_mergeLoanList.mpr (.inr (hcov₂ ℓ hs))
  iintro ⟨H₁, H₂⟩
  iapply (shrTokBag_add L S f₁ f₂ (mergeLoanList ls₁ ls₂)).mpr
  isplitl [H₁]
  · iapply (shrTokBag_relist hn₁ hnd hcov₁ hm₁).1 $$ H₁
  · iapply (shrTokBag_relist hn₂ hnd hcov₂ hm₂).1 $$ H₂

private theorem activeLoanMutTys_eq_nil_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) : activeLoanMutTys v = [] := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, activeLoanMutTys]

private theorem activeBorrowMutTys_eq_nil_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) : activeBorrowMutTys v = [] := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, activeBorrowMutTys]

private theorem ReleaseAbsValsHLLC.abs_props {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) :
    (∀ z ∈ vs, ∀ ℓ, z.containsLoanShr ℓ = Bool.false) ∧
    vs.flatMap activeLoanMutTys = [] ∧
    (vs.flatMap activeBorrowMutTys).length = pairs.length ∧
    (∀ q ∈ shrPairs, Val.borrowShr q.2.1 q.2.2 ∈ vs) := by
  induction hrel with
  | nil => exact ⟨by simp, rfl, rfl, by simp⟩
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
  | mutBorrow _ _ _ _ _ hpl ih =>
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

private theorem BindShrReleasesEnv.exists_of_eval {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {ρ : HLLCEnv}
    (hnd : (shrPairs.map Prod.fst).Nodup)
    (heval : ∀ p ∈ shrPairs, ∃ hv, EvalVal Ω_rem ρ (.borrowShr p.2.1 p.2.2) (some hv)) :
    ∃ ρ_out : HLLCEnv, BindShrReleasesEnv Ω_rem shrPairs ρ ρ_out ∧
      (∀ σ, ρ_out.lookup? (symVar σ) = ρ.lookup? (symVar σ)) ∧
      (∀ x, (∀ q ∈ shrPairs, x ≠ anonVar q.1) → ρ_out.lookup? x = ρ.lookup? x) ∧
      (∀ p ∈ shrPairs, ∃ hv, EvalVal Ω_rem ρ (.borrowShr p.2.1 p.2.2) (some hv) ∧
        ρ_out.lookup? (anonVar p.1) = some hv) := by
  induction shrPairs generalizing ρ with
  | nil => exact ⟨ρ, .nil ρ, fun _ => rfl, fun _ _ => rfl, fun _ h => nomatch h⟩
  | cons p rest ih =>
    rcases p with ⟨u, ℓ, τ⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hv, hev⟩ := heval (u, ℓ, τ) (.head _)
    let ρ₁ := ρ.setOpt (anonVar u) (some hv)
    have hrest_ev : ∀ q ∈ rest, ∃ hv', EvalVal Ω_rem ρ₁ (.borrowShr q.2.1 q.2.2) (some hv') := by
      intro q hq
      obtain ⟨hv', h'⟩ := heval q (.tail _ hq)
      exact ⟨hv', EvalVal.set_anonVar h'⟩
    obtain ⟨ρ_out, hbind, hsym, hunk, hmem⟩ := ih hnd.2 hrest_ev
    refine ⟨ρ_out, .cons hev hbind, fun σ => ?_, fun x hx => ?_, fun q hq => ?_⟩
    · exact (hsym σ).trans (by simp [ρ₁, HLLCEnv.setOpt, HLLCEnv.lookup?_set, (anonVar_ne_symVar u σ).symm])
    · exact (hunk x fun q hq => hx q (.tail _ hq)).trans (by
        simp [ρ₁, HLLCEnv.setOpt, HLLCEnv.lookup?_set, hx _ (.head _)])
    · rcases List.mem_cons.mp hq with rfl | htl
      · refine ⟨hv, hev, (hunk (anonVar u) fun q hq => ?_).trans (by simp [ρ₁, HLLCEnv.setOpt])⟩
        intro heq; exact hnd.1 (List.mem_map.mpr ⟨q, hq, (anonVar_inj.mp heq).symm⟩)
      · obtain ⟨hv', hev', hlook'⟩ := hmem q htl
        obtain ⟨hv₀, hev₀⟩ := heval q (.tail _ htl)
        have hd := EvalVal.det hev' (EvalVal.set_anonVar hev₀)
        cases hd
        exact ⟨hv', hev₀, hlook'⟩

private theorem ReorgWF.preserves_endAbstraction {m : SymMode} {Ω Ω' : State}
    {A : RegionAbs} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {k k_shr : HLLC.Expr} {ρ ρ_out : HLLCEnv}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hA : Ω.findAbs? A.absId = some A)
    (hrel : ReleaseAbsValsHLLC (Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs)
    (hshr : BindShrReleasesHLLC (Ω.removeAbs A.absId) shrPairs k k_shr)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hsym_pairs : ∀ p ∈ pairs, ∃ hv, ρ_out.lookup? (symVar p.2.1) = some hv ∧
      HLLC.ValHasType [] hv (eraseTySharp p.2.2))
    (hρ_sym : ∀ σ, ¬ (Ω.removeAbs A.absId).FreshSym σ →
      ρ_out.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    ReorgWF Ω' ρ_out := by
  have hreorg : ReorgHLLCM m Ω Ω' k (applyReorgEndAbs A pairs k_shr) :=
    .endAbstraction hm hA hrel hshr huniq
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.step_stateWF_loanShr hreorg
  refine ⟨h1, h2, h3, h4, h5, fun σ' τ' hc => ?_, ?_⟩
  · rcases hc with ⟨id, w, hg, hw⟩ | ⟨B, hB, v, hv, hcs⟩
    · rcases (ReleaseAbsValsHLLC.inv hrel).2.2.2.2.2 id w hg with
          ⟨hrem, _⟩ | ⟨u, σ₀, τ₀, ℓ, rfl, hmem, rfl⟩ | ⟨u, ℓ, τ₀, rfl, _, rfl⟩
      · have hnf : ¬ (Ω.removeAbs A.absId).FreshSym σ' := fun hf =>
          hf (Or.inl ⟨id, w, hrem, containsSym_of_valContainsSymWithTy hw⟩)
        obtain ⟨hv, hρ, hty⟩ := hwf.symWT σ' τ' (Or.inl ⟨id, w, hrem, hw⟩)
        exact ⟨hv, (hρ_sym σ' hnf).trans hρ, hty⟩
      · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hw
        rcases hw with ⟨rfl, rfl⟩
        exact hsym_pairs _ hmem
      · simp [valContainsSymWithTy] at hw
    · rw [ReleaseAbsValsHLLC.abs_eq hrel] at hB
      have hnf : ¬ (Ω.removeAbs A.absId).FreshSym σ' := fun hf =>
        hf (Or.inr ⟨B, hB, by
          simp only [RegionAbs.containsSym, List.any_eq_true]
          exact ⟨v, hv, containsSym_of_valContainsSymWithTy hcs⟩⟩)
      obtain ⟨hv, hρ, hty⟩ := hwf.symWT σ' τ'
        (Or.inr ⟨B, (List.mem_filter.mp hB).1, v, hv, hcs⟩)
      exact ⟨hv, (hρ_sym σ' hnf).trans hρ, hty⟩
  · exact StateNoNestedRef.releaseAbsValsHLLC (hwf.noNestedRef.removeAbs A.absId)
      (fun v hv => hwf.noNestedRef.2 A (List.mem_of_find?_eq_some hA) v hv) hrel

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
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {ℓ : Loan} (τ : Ty) {q : PosFrac} {hv : HLLC.Val}
    (hS : ∃ u_pl, S ℓ = some (u_pl, hv)) :
    optShrTok (GF := GF) L S ℓ (some q.toShrFrac) ⊢
      OwnValLoanFrac L S ρ (FracMap.single ℓ q.toShrFrac) FracMap.empty (.borrowShr ℓ τ) (.borrowShr (L ℓ)) hv := by
  dsimp only [optShrTok, OwnValLoanFrac]
  iintro ⟨%a_pl, %u_pl, %hv_s, %hSℓ, Hshr, #Haddr⟩
  rcases hS with ⟨u_pl', hS'⟩
  have heq : hv = hv_s := by rw [hS'] at hSℓ; exact (Prod.mk.inj (Option.some.inj hSℓ)).2
  subst heq
  iexists q, a_pl, u_pl, hv; iframe Hshr Haddr; ipureintro; exact ⟨rfl, hSℓ, rfl, rfl, rfl⟩

private theorem OwnStateWith.insert_shr_borrow {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {u₀ : Unnamed} {ℓ₀ : Loan} {τ₀ : Ty} {hv : HLLC.Val}
    (hu : Ω.UniqueLoanShr) (hnone : Ω (.unnamed u₀) = none)
    (hρ : ρ.lookup? (anonVar u₀) = some hv) (hS_hv : ∃ u_pl, S ℓ₀ = some (u_pl, hv))
    (hf_pool_ℓ₀ : optFracIsPos (f_pool ℓ₀)) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ∃ uMap' fracsEnv' loanFracsEnv' f_pool' ls_pool',
        ⌜∀ ℓ', optFracIsPos (f_pool ℓ') → optFracIsPos (f_pool' ℓ')⌝ ∗
        OwnStateWith E prog_hllc L S uMap' bMap fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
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
  iintro ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  have hmem : ℓ₀ ∈ ls_pool := hcov ℓ₀ hf_pool_ℓ₀.isSome
  icases (shrTokBag_extract_single L S hfq hmem hls).mp $$ Hpool with ⟨Htok, Hmid⟩
  have hsplit_eq : some q₀.toShrFrac = optQpAdd (some q₀.half.toShrFrac) (some q₀.half.toShrFrac) := by
    simp [optQpAdd]
  rw [hsplit_eq]
  icases (optShrTok_split L S ℓ₀ (some q₀.half.toShrFrac) (some q₀.half.toShrFrac)).mp $$ Htok with ⟨H₁, H₂⟩
  ihave Hbag' : shrTokBag (GF := GF) L S f_pool' ls_pool $$ [H₁ Hmid]
  · ihave Hdep : shrTokBag (GF := GF) L S ((FracMap.single ℓ₀ q₀.half.toShrFrac).add f_mid)
        (if ℓ₀ ∈ ls_pool then ls_pool else ℓ₀ :: ls_pool) $$ [H₁ Hmid]
    · iapply (shrTokBag_deposit_single (GF := GF) L S (f := f_mid) ℓ₀ q₀.half.toShrFrac hls fun ℓ' hs => by
        by_cases h : ℓ' = ℓ₀
        · subst h; exact hmem
        · refine hcov ℓ' ?_; simpa [f_mid, h] using hs)
      isplitl [H₁]; · iexact H₁
      · iexact Hmid
    · simp only [hmem, ↓reduceIte]; iexact Hdep
  have hagree' : ShrCtxLocalEvalAgree qTargets (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)) ρ S :=
    hagree.congr_state (fun ℓ _ _ => hfind_set ℓ) (fun ℓ _ => hfind_set ℓ)
  iexists uMap', fracsEnv', loanFracsEnv', f_pool', ls_pool
  isplitl []; · ipureintro; exact hisPos
  isplitl []
  · ipureintro
    refine ⟨hnoTmp, hnd, hls, fun ℓ' hs => hcov ℓ' (hisSome ℓ' ▸ hs),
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
  isplitl []; · iexact Hinv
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
  · iframe Habs Hbag'

private theorem OwnStateWith.insert_mut_borrow_sym {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {u₀ : Unnamed} {ℓ₀ : Loan} {σ₀ : SymId} {τ₀ : Ty}
    {u_pl : LLBC.Unnamed} {v_out_llbc : LLBC.Val} {hv : HLLC.Val}
    (hu : Ω.UniqueLoanShr) (hnone : Ω (.unnamed u₀) = none)
    (hρ_anon : ρ.lookup? (anonVar u₀) = some hv)
    (hρ_sym : ρ.lookup? (symVar σ₀) = some hv)
    (hpl : OwnPlainValTy τ₀ v_out_llbc hv) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (u_pl ↦anon (.borrowMut (L ℓ₀) v_out_llbc)) ={E}=∗
      ∃ uMap' fracsEnv' loanFracsEnv',
        OwnStateWith E prog_hllc L S uMap' bMap fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))) ρ := by
  let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u₀ then some u_pl else uMap u'
  let fracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id'
  let loanFracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id'
  have hfe : foldEnvFrac (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))).env fracsEnv' =
      foldEnvFrac Ω.env fracsEnv := by
    change foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω.env (.unnamed u₀)
      (.borrowMut ℓ₀ (.sym σ₀ τ₀))) fracsEnv' = _
    rw [foldEnvFrac_set_of_none fracsEnv FracMap.empty hnone, FracMap.empty_add]
  have hfle : foldEnvFrac (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))).env loanFracsEnv' =
      foldEnvFrac Ω.env loanFracsEnv := by
    change foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω.env (.unnamed u₀)
      (.borrowMut ℓ₀ (.sym σ₀ τ₀))) loanFracsEnv' = _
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
  have hcl_mono : ∀ ℓ, Ω.containsLoan ℓ →
      (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))).containsLoan ℓ := by
    rintro ℓ (⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩)
    · have hid : id ≠ .unnamed u₀ := fun heq => by rw [heq, hnone] at hg; cases hg
      exact Or.inl ⟨id, w, by rw [State.set_ne _ _ hid]; exact hg, hcw⟩
    · exact Or.inr ⟨B, hB, hcw⟩
  have hclm_imp : ∀ ℓ, (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))).containsLoanMut ℓ →
      Ω.containsLoanMut ℓ := by
    rintro ℓ (⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩)
    · by_cases hid : id = .unnamed u₀
      · subst hid; rw [State.set_self] at hg; cases hg; simp [Val.containsLoanMut] at hcw
      · rw [State.set_ne _ _ hid] at hg; exact Or.inl ⟨id, w, hg, hcw⟩
    · exact Or.inr ⟨B, hB, hcw⟩
  iintro Hst Hpt
  icases OwnStateWith.extract_pure $$ Hst with
    ⟨⟨_, _, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Hst⟩
  have hagree' : ShrCtxLocalEvalAgree qTargets (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))) ρ S :=
    hagree.congr_state (fun ℓ _ _ => hfind_set ℓ) (fun ℓ _ => hfind_set ℓ)
  iexists uMap', fracsEnv', loanFracsEnv'
  iapply (OwnStateWith.insert_id (E := E) (prog_hllc := prog_hllc) (L := L) (S := S)
    (uMap := uMap) (uMap' := uMap') (bMap := bMap) (bMap' := bMap)
    (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv)
    (fracsAbsReq := fracsAbsReq) (fracsAbsOut := fracsAbsOut)
    (f_pool := f_pool) (f_pool' := f_pool) (qTargets := qTargets)
    (ls_pool := ls_pool) (ls_pool' := ls_pool) (L_ext := L_ext) (S_ext := S_ext)
    (id := .unnamed u₀) (w := .borrowMut ℓ₀ (.sym σ₀ τ₀))
    (f_w := FracMap.empty) (fl_w := FracMap.empty) hnone
    (fun u' hne _ => by simp [uMap', mt (fun (he : u' = u₀) => congrArg Ident.unnamed he.symm) hne])
    (fun _ _ _ => rfl) hls hcov (fun ℓ hc => hpool_res ℓ (hcls_imp ℓ hc))
    (fun ℓ h => by
      dsimp only [fracsEnv'] at hfe; dsimp only [loanFracsEnv'] at hfle; rw [hfe, hfle]; apply hshr_e
      rcases h with ⟨id, w, hg, hcw⟩
      by_cases hid : id = .unnamed u₀
      · subst hid; rw [State.set_self] at hg; cases hg; simp [Val.containsLoanShr] at hcw
      · rw [State.set_ne _ _ hid] at hg; exact ⟨id, w, hg, hcw⟩)
    (fun ℓ B hB hcB => by dsimp only [fracsEnv'] at hfe; rw [hfe]; exact hshr_a ℓ B hB hcB)
    (fun ℓ q hq => let ⟨hcbr, hnoc, hft_q⟩ := hqt ℓ q hq
      ⟨hcbr_mono ℓ hcbr, fun hc => hnoc (hcls_imp ℓ hc), by dsimp only [fracsEnv'] at hfe; rw [hfe]; exact hft_q⟩)
    (fun ℓ hs => by dsimp only [fracsEnv'] at hfe; rw [hfe] at hs; exact hS ℓ hs)
    (fun ℓ v_shr hf => by rw [hfind_set] at hf; exact hval ℓ v_shr hf)
    hagree'
    (fun _ _ _ => ⟨rfl, rfl⟩)) $$ Hst
  · iintro Hbag; imodintro; iexact Hbag
  · ihave Hpt' : (LLBC.Iris.RtLoc.anon u_pl ↦llbc (.borrowMut (L ℓ₀) v_out_llbc)) $$ [Hpt]
    · dsimp only [LLBC.Iris.pointsToAnon]; iexact Hpt
    iapply (OwnIdEntry.mk_some_loc (uMap := uMap') (bMap := bMap)
      (fracs := fracsEnv') (loanFracs := loanFracsEnv')
      (id := .unnamed u₀) (v := .borrowMut ℓ₀ (.sym σ₀ τ₀))
      (loc := .anon u_pl) (v_llbc := .borrowMut (L ℓ₀) v_out_llbc)
      (by simp [idRtLoc?, uMap']) (fun _ => hρ_anon)) $$ Hpt'
    simp only [fracsEnv', loanFracsEnv', beq_self_eq_true, ↓reduceIte]
    iapply OwnValLoanFrac.of_borrowMut
    iapply (OwnValLoanFrac.of_sym hρ_sym hpl)

private theorem releaseAbsVals_insert_loop {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {bMap : Var → Option PL.BlockId}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_cur Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {ρ_out : HLLCEnv}
    (hrel : ReleaseAbsValsHLLC Ω_cur vs Ω' pairs shrPairs) :
    ∀ {uMap : Unnamed → Option LLBC.Unnamed} {fracsEnv loanFracsEnv : Ident → FracMap}
      {f_pool qTargets : FracMap} {ls_pool : List Loan} {retHVs : List HLLC.Val},
      Ω_cur.UniqueLoanShr →
      (∀ z ∈ vs, absValNoNestedRef z = Bool.true) →
      (∀ p ∈ shrPairs, optFracIsPos (f_pool p.2.1) ∧
        ∃ u_pl hv_s, S p.2.1 = some (u_pl, hv_s) ∧ ρ_out.lookup? (anonVar p.1) = some hv_s) →
      List.Forall₂ (fun p hv => ρ_out.lookup? (symVar p.2.1) = some hv ∧
        ρ_out.lookup? (anonVar p.1) = some hv) pairs retHVs →
      retHVs.length = (vs.flatMap activeBorrowMutTys).length →
      OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω_cur ρ_out -∗
      absMutBorrowOutputs L (vs.flatMap activeBorrowMutTys) retHVs ={E}=∗
      ∃ uMap' fracsEnv' loanFracsEnv' f_pool' ls_pool',
        ⌜∀ p ∈ pairs, ∃ hv, ρ_out.lookup? (symVar p.2.1) = some hv ∧
          HLLC.ValHasType [] hv (eraseTySharp p.2.2)⌝ ∗
        OwnStateWith E prog_hllc L S uMap' bMap fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
          f_pool' qTargets ls_pool' L_ext S_ext Ω' ρ_out := by
  induction hrel with
  | nil =>
    intro uMap fracsEnv loanFracsEnv f_pool qTargets ls_pool retHVs _ _ _ _ hlen
    cases retHVs with
    | cons => simp at hlen
    | nil =>
      iintro Hst _
      imodintro; iexists uMap, fracsEnv, loanFracsEnv, f_pool, ls_pool
      isplitl []; · ipureintro; intro _ hm; nomatch hm
      · iexact Hst
  | plain hnl _ ih =>
    intro uMap fracsEnv loanFracsEnv f_pool qTargets ls_pool retHVs hu hnn hshr hfor hlen
    rw [List.flatMap_cons, activeBorrowMutTys_eq_nil_of_hasNoLoansOrBorrows hnl, List.nil_append]
    exact ih hu (fun z hz => hnn z (.tail _ hz)) hshr hfor
      (by simpa [List.flatMap_cons, activeBorrowMutTys_eq_nil_of_hasNoLoansOrBorrows hnl] using hlen)
  | @sharedBorrow Ω₀ _ ℓ₀ τ₀ vs₀ u₀ p₀ s₀ hfresh _ ih =>
    intro uMap fracsEnv loanFracsEnv f_pool qTargets ls_pool retHVs hu hnn hshr hfor hlen
    obtain ⟨hf_ℓ₀, u_pl, hv_s, hS_hv, hρ_u₀⟩ := hshr (u₀, ℓ₀, τ₀) (.head _)
    rw [List.flatMap_cons, activeBorrowMutTys, List.nil_append]
    iintro Hst Hout
    icases (OwnStateWith.insert_shr_borrow hu hfresh hρ_u₀ ⟨u_pl, hS_hv⟩ hf_ℓ₀) $$ Hst with
      ⟨%uMap₁, %fracsEnv₁, %loanFracsEnv₁, %f_pool₁, %ls_pool₁, %hisPos, Hst₁⟩
    iapply (ih (fun ℓ => (hu ℓ).of_set_zero_general _ rfl) (fun z hz => hnn z (.tail _ hz))
      (fun q hq => let ⟨hfq, rest⟩ := hshr q (.tail _ hq); ⟨hisPos q.2.1 hfq, rest⟩)
      hfor (by simpa [List.flatMap_cons, activeBorrowMutTys] using hlen)) $$ Hst₁
    iexact Hout
  | @mutBorrow Ω₀ _ ℓ₀ v' vs₀ u₀ σ₀ τ₀ p₀ s₀ hfreshAnon _ _ _ hty _ ih =>
    intro uMap fracsEnv loanFracsEnv f_pool qTargets ls_pool retHVs hu hnn hshr hfor hlen
    cases hfor with
    | cons hhd htl =>
      rename_i hv retHVs'
      rw [List.flatMap_cons, activeBorrowMutTys, List.singleton_append]
      dsimp only [absMutBorrowOutputs]
      iintro Hst ⟨⟨%u_pl, %v_out_llbc, Hpt, %hpl_ty⟩, Hout⟩
      rw [hty] at hpl_ty
      ihave Hst₁ : (|={E}=> ∃ uMap₁ fracsEnv₁ loanFracsEnv₁,
          OwnStateWith E prog_hllc L S uMap₁ bMap fracsEnv₁ loanFracsEnv₁ fracsAbsReq fracsAbsOut
            f_pool qTargets ls_pool L_ext S_ext (Ω₀.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))) ρ_out) $$ [Hst Hpt]
      · iapply (OwnStateWith.insert_mut_borrow_sym hu hfreshAnon hhd.2 hhd.1 hpl_ty) $$ Hst
        iexact Hpt
      imod Hst₁ with ⟨%uMap₁, %fracsEnv₁, %loanFracsEnv₁, Hst₁⟩
      ihave Hres : (|={E}=> ∃ uMap' fracsEnv' loanFracsEnv' f_pool' ls_pool',
          ⌜∀ p ∈ p₀, ∃ hv, ρ_out.lookup? (symVar p.2.1) = some hv ∧
            HLLC.ValHasType [] hv (eraseTySharp p.2.2)⌝ ∗
          OwnStateWith E prog_hllc L S uMap' bMap fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
            f_pool' qTargets ls_pool' L_ext S_ext _ ρ_out) $$ [Hst₁ Hout]
      · iapply (ih (fun ℓ => (hu ℓ).of_set_zero_general _ rfl) (fun z hz => hnn z (.tail _ hz))
          hshr htl (by simpa [activeBorrowMutTys] using hlen)) $$ Hst₁
        iexact Hout
      imod Hres with ⟨%uMap', %fracsEnv', %loanFracsEnv', %f_pool', %ls_pool', %hsym', Hst'⟩
      imodintro; iexists uMap', fracsEnv', loanFracsEnv', f_pool', ls_pool'
      isplitl []
      · ipureintro; intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact ⟨hv, hhd.1, hpl_ty.valHasType⟩
        · exact hsym' p hmem
      · iexact Hst'

private theorem lookup?_setList_zip_of_ne {ρ : HLLCEnv} {xs : List Var} {vs : List HLLC.Val}
    {y : Var} (hy : ∀ x ∈ xs, x ≠ y) :
    (setList ρ (xs.zip vs)).lookup? y = ρ.lookup? y :=
  lookup?_setList_of_not_mem ρ (xs.zip vs) fun hm => by
    rcases List.mem_map.mp hm with ⟨⟨x, _⟩, hzip, rfl⟩
    exact hy x (List.of_mem_zip hzip).1 rfl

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

private theorem endAbs_ρ_pairs_props (ρ : HLLCEnv) (pairs : List (Unnamed × SymId × Ty))
    (retHVs : List HLLC.Val) (hnd_u : (pairs.map Prod.fst).Nodup)
    (hnd_sym : (pairs.map fun p => p.2.1).Nodup) (hlen : retHVs.length = pairs.length) :
    let ρ_pairs := setList (setList ρ ((pairs.map fun (_, σ, _) => symVar σ).zip retHVs))
      ((pairs.map fun (u, _, _) => anonVar u).zip retHVs)
    (∀ x, (∀ p ∈ pairs, x ≠ symVar p.2.1 ∧ x ≠ anonVar p.1) → ρ_pairs.lookup? x = ρ.lookup? x) ∧
    List.Forall₂ (fun p hv => ρ_pairs.lookup? (symVar p.2.1) = some hv ∧
      ρ_pairs.lookup? (anonVar p.1) = some hv) pairs retHVs := by
  intro ρ_pairs
  refine ⟨fun x hx => ?_, ?_⟩
  · refine (lookup?_setList_zip_of_ne fun z hz heq => ?_).trans
        (lookup?_setList_zip_of_ne fun z hz heq => ?_)
    · rcases List.mem_map.mp hz with ⟨⟨u, _, _⟩, hp, rfl⟩; exact (hx _ hp).2 heq.symm
    · rcases List.mem_map.mp hz with ⟨⟨_, σ, _⟩, hp, rfl⟩; exact (hx _ hp).1 heq.symm
  · have hnd_sv : (pairs.map fun (_, σ, _) => symVar σ).Nodup := by
      have hc : (pairs.map fun (_, σ, _) => symVar σ) = (pairs.map fun p => p.2.1).map symVar := by
        simp [List.map_map, Function.comp_def]
      rw [hc]
      exact nodup_map_of_inj (fun _ _ h => symVar_inj.mp h) hnd_sym
    have hnd_av : (pairs.map fun (u, _, _) => anonVar u).Nodup := by
      have hc : (pairs.map fun (u, _, _) => anonVar u) = (pairs.map Prod.fst).map anonVar := by
        simp [List.map_map, Function.comp_def]
      rw [hc]
      exact nodup_map_of_inj (fun _ _ h => anonVar_inj.mp h) hnd_u
    have hfor_sym_mid := forall₂_map_left'
      (forall₂_lookup?_setList_of_nodup ρ (vs := retHVs) hnd_sv (by simp [hlen]))
    have hfor_anon := forall₂_map_left'
      (forall₂_lookup?_setList_of_nodup
        (setList ρ ((pairs.map fun (_, σ, _) => symVar σ).zip retHVs)) (vs := retHVs) hnd_av (by simp [hlen]))
    refine forall₂_and (List.Forall₂.imp (fun {p hv} hp => ?_) hfor_sym_mid) hfor_anon
    exact (lookup?_setList_zip_of_ne fun z hz heq => by
      rcases List.mem_map.mp hz with ⟨⟨u, _, _⟩, _, rfl⟩
      exact anonVar_ne_symVar u p.2.1 heq).trans hp

private theorem forall₂_mem_imp {α β : Type} {l₁ : List α} {l₂ : List β}
    {R S : α → β → Prop} (h : List.Forall₂ R l₁ l₂)
    (himp : ∀ a ∈ l₁, ∀ b, R a b → S a b) : List.Forall₂ S l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | @cons a b l₁' l₂' ha _ ih =>
    exact .cons (himp a (.head _) b ha) (ih fun a' ha' => himp a' (.tail _ ha'))

private theorem ReleaseAbsValsHLLC.mem_shrPairs_of_containsBorrowShrRes
    {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {z : Val} {ℓ : Loan}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs)
    (hz : z ∈ vs) (hcz : z.containsBorrowShrRes ℓ = Bool.true) :
    ∃ u₀ τ₀, (u₀, ℓ, τ₀) ∈ shrPairs := by
  have hnb : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → w.containsBorrowShrRes ℓ = Bool.false := by
    intro w hw; induction w <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsBorrowShrRes]
  induction hrel with
  | nil => nomatch hz
  | plain hnl _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · rw [hnb _ hnl] at hcz; cases hcz
    · exact ih htl
  | @sharedBorrow _ _ ℓ₀ τ₀ _ u₀ _ s₀ _ _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hcz
      subst hcz; exact ⟨u₀, τ₀, .head _⟩
    · obtain ⟨u₁, τ₁, hm⟩ := ih htl; exact ⟨u₁, τ₁, .tail _ hm⟩
  | @mutBorrow _ _ _ v' _ _ _ _ _ _ _ _ _ _ _ hpl ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · dsimp only [Val.containsBorrowShrRes] at hcz
      rw [hnb _ (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hpl)] at hcz; cases hcz
    · exact ih htl

private theorem ReleaseAbsValsHLLC.containsLoan_imp
    {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {z : Val} {ℓ : Loan}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs)
    (hz : z ∈ vs) (hcz : z.containsLoan ℓ = Bool.true) :
    z.containsBorrowShrRes ℓ = Bool.true ∨ z.containsBorrowMut ℓ = Bool.true := by
  have hnb : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → w.containsLoan ℓ = Bool.false := by
    intro w hw; induction w <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoan]
  induction hrel with
  | nil => nomatch hz
  | plain hnl _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · rw [hnb _ hnl] at hcz; cases hcz
    · exact ih htl
  | sharedBorrow _ _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · simp only [Val.containsLoan, beq_iff_eq] at hcz
      subst hcz; exact Or.inl (by simp [Val.containsBorrowShrRes])
    · exact ih htl
  | mutBorrow _ _ _ _ _ hpl ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · simp only [Val.containsLoan, hnb _ (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hpl),
        Bool.or_false, beq_iff_eq] at hcz
      subst hcz; exact Or.inr (by simp [Val.containsBorrowMut])
    · exact ih htl

private theorem ReleaseAbsValsHLLC.containsLoan_of_containsBorrowMut
    {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {z : Val} {ℓ : Loan}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs)
    (hz : z ∈ vs) (hcz : z.containsBorrowMut ℓ = Bool.true) :
    Ω'.containsLoan ℓ := by
  have hnb : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → w.containsBorrowMut ℓ = Bool.false := by
    intro w hw; induction w <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsBorrowMut]
  induction hrel with
  | nil => nomatch hz
  | plain hnl _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · rw [hnb _ hnl] at hcz; cases hcz
    · exact ih htl
  | sharedBorrow _ _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · simp [Val.containsBorrowMut] at hcz
    · exact ih htl
  | @mutBorrow Ω₀ _ ℓ₀ v' _ u₀ σ₀ τ₀ _ _ _ _ hrest _ _ hpl ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · simp only [Val.containsBorrowMut, hnb _ (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hpl),
        Bool.or_false, beq_iff_eq] at hcz
      subst hcz
      have hlook₁ : (Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.sym σ₀ τ₀))) (.unnamed u₀) =
          some (.borrowMut ℓ (.sym σ₀ τ₀)) := by simp [State.set_apply]
      exact Or.inl ⟨.unnamed u₀, .borrowMut ℓ (.sym σ₀ τ₀),
        ReleaseAbsValsHLLC.unnamed_preserved hrest hlook₁, by simp [Val.containsLoan]⟩
    · exact ih htl

private theorem ReleaseAbsValsHLLC.containsLoan_mono
    {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {ℓ : Loan}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs)
    (hcl : Ω.containsLoan ℓ) : Ω'.containsLoan ℓ := by
  rcases hcl with ⟨id, v, hid, hvs⟩ | ⟨B, hB, hBs⟩
  · cases id with
    | var x => exact Or.inl ⟨.var x, v, (ReleaseAbsValsHLLC.var_eq hrel x).symm ▸ hid, hvs⟩
    | unnamed u => exact Or.inl ⟨.unnamed u, v, ReleaseAbsValsHLLC.unnamed_preserved hrel hid, hvs⟩
  · exact Or.inr ⟨B, (ReleaseAbsValsHLLC.abs_eq hrel).symm ▸ hB, hBs⟩

private theorem OwnStateWith.weaken_L_ext {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool qTargets : FracMap}
    {ls_pool : List Loan} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool (fun _ => none) S_ext Ω ρ := by
  unfold OwnStateWith
  iintro ⟨⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7, %h8, %h9, %h10, %h11, _, %h13⟩, #Hinv, Henv, Habs, Hpool⟩
  isplitl []; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, (fun _ _ h => by cases h), h13⟩
  isplitl []; · iexact Hinv
  iframe Henv Habs Hpool

private theorem OwnStateWith.restore_L_ext {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool qTargets : FracMap}
    {ls_pool : List Loan} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv}
    (hL_ext : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool (fun _ => none) S_ext Ω ρ ⊢
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateWith
  iintro ⟨⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7, %h8, %h9, %h10, %h11, _, %h13⟩, #Hinv, Henv, Habs, Hpool⟩
  isplitl []; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hL_ext, h13⟩
  isplitl []; · iexact Hinv
  iframe Henv Habs Hpool

theorem reorg_endAbstraction_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {m : SymMode}
    {Ω Ω' : State} {ρ : HLLCEnv} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {k k_shr : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hA : Ω.findAbs? A.absId = some A)
    (hrel : ReleaseAbsValsHLLC (Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs)
    (hshr : BindShrReleasesHLLC (Ω.removeAbs A.absId) shrPairs k k_shr)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hk : ∀ j, k.hasVar (tmpVar j) = Bool.false) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
      HLLC.Iris.wpM E prog_hllc ((applyReorgEndAbs A pairs k_shr).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ' ∗
        HLLC.Iris.wpM E prog_hllc (k.substMany ρ') Φ := by
  have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  obtain ⟨hnd_u_all, hnd_sym, hp_props, hq_props⟩ := ReleaseAbsValsHLLC.props hrel
  have hnd_u : (pairs.map Prod.fst).Nodup := (List.nodup_append.mp hnd_u_all).1
  have hnd_shr_u : (shrPairs.map Prod.fst).Nodup := (List.nodup_append.mp hnd_u_all).2.1
  have hdisj_u : ∀ p ∈ pairs, ∀ q ∈ shrPairs, p.1 ≠ q.1 := fun p hp q hq heq =>
    (List.nodup_append.mp hnd_u_all).2.2 p.1 (List.mem_map_of_mem hp) q.1 (List.mem_map_of_mem hq) heq
  obtain ⟨hvals_no_shr, hvals_lm, hvals_bm_len, hshr_mem⟩ := ReleaseAbsValsHLLC.abs_props hrel
  have hA_no_shr : ∀ ℓ, A.containsLoanShr ℓ = Bool.false := fun ℓ => by
    cases hc : A.containsLoanShr ℓ
    · rfl
    · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
      rcases hc with ⟨z, hz, hc⟩; rw [hvals_no_shr z hz ℓ] at hc; cases hc
  have hA_lm : regionAbsLoanMutTys A = [] := hvals_lm
  have hA_numLm : A.numLoansMut = 0 := by rw [← regionAbsLoanMutTys_length A, hA_lm]; rfl
  have hfind_rem : ∀ ℓ', (Ω.removeAbs A.absId).findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' :=
    fun ℓ' => findSharedLoanVal?_removeAbs_no_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hA
      fun z hz => ReleaseAbsValsHLLC.vals_countLoanShr_zero hrel hz ℓ'
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩ Hwp
  icases OwnStateWith.extract_pure $$ Hst with
    ⟨⟨%hnoTmp, %hnd_abs, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Hst⟩
  ihave Hst_w := OwnStateWith.weaken_L_ext $$ Hst
  icases (OwnStateWith.removeAbs hmemA) $$ Hst_w with ⟨HA, Hpool, Hclose_rem⟩
  irevert HA; dsimp only [OwnAbsEntry, InterpAbs]
  iintro ⟨_, %v_back, %rawHeld, ⟨%hback_look, %hq_req_sub⟩, Hraw, %hf_out_sub, Hinter⟩
  have hq_req_none : ∀ ℓ, fracsReq A.absId ℓ = none := fun ℓ => by
    cases h : fracsReq A.absId ℓ
    · rfl
    · have hc := hq_req_sub ℓ (by simp [h]); rw [hA_no_shr ℓ] at hc; cases hc
  ihave Hret : (∃ retHVs : List HLLC.Val,
      ⌜retHVs.length = A.numBorrowsMut ∧
        ∀ (Ψ : HLLC.Iris.Post GF),
          HLLC.Iris.wpM E prog_hllc ((HLLC.Expr.val v_back).app (HLLC.Expr.val (mkTupleVal []))) Ψ =
            iprop(|={E}=> Ψ (HLLC.Iris.RtVal.val (mkTupleVal retHVs)))⌝ ∗
      ∀ ls_in, ⌜ls_in.Nodup ∧ ∀ ℓ, (fracsReq A.absId ℓ).isSome = Bool.true → ℓ ∈ ls_in⌝ -∗
        absMutLoanInputs L (regionAbsLoanMutTys A) [] -∗
        shrTokBag L S (fracsReq A.absId) ls_in -∗
        rawShrTokBag rawHeld ={E}=∗
          ∃ ls_out,
            ⌜ls_out.Nodup ∧ (∀ ℓ, (fracsOut A.absId ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            absMutBorrowOutputs L (regionAbsBorrowMutTys A) retHVs ∗
            shrTokBag L S (fracsOut A.absId) ls_out) $$ [Hinter]
  · iapply Hinter; ipureintro; exact hA_numLm.symm
  icases Hret with ⟨%retHVs, ⟨%hret_len, %hback_wp⟩, Hvs⟩
  have hlen_pairs : retHVs.length = pairs.length :=
    hret_len.trans ((regionAbsBorrowMutTys_length A).symm.trans hvals_bm_len)
  ihave Hvs_out : (|={E}=> ∃ ls_out,
      ⌜ls_out.Nodup ∧ (∀ ℓ, (fracsOut A.absId ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
      absMutBorrowOutputs L (regionAbsBorrowMutTys A) retHVs ∗
      shrTokBag L S (fracsOut A.absId) ls_out) $$ [Hvs Hraw]
  · iapply Hvs
    · ipureintro; exact ⟨.nil, fun ℓ hs => by simp [hq_req_none ℓ] at hs⟩
    · rw [hA_lm]; dsimp only [absMutLoanInputs]; ipureintro; trivial
    · dsimp only [shrTokBag]; ipureintro; trivial
    · iexact Hraw
  imod Hvs_out with ⟨%ls_out, ⟨%hls_out, %hcov_out⟩, Hout, Hbag_out⟩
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
  have hagree_rem : ShrCtxLocalEvalAgree qTargets (Ω.removeAbs A.absId) ρ S :=
    hagree.congr_state (fun ℓ _ _ => hfind_rem ℓ) (fun ℓ _ => hfind_rem ℓ)
  ihave Hbag' : shrTokBag (GF := GF) L S f_pool' ls_pool' $$ [Hpool Hbag_out]
  · iapply (shrTokBag_merge hls hls_out hcov hcov_out); iframe Hpool Hbag_out
  have hshr_has_loan : ∀ q ∈ shrPairs, Ω.containsLoanShr q.2.1 := fun q hq_mem => by
    obtain ⟨w₀, hw₀⟩ := BindShrReleasesHLLC.findSharedLoanVal?_of_mem hshr hq_mem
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
  ihave Hst_rem : OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsReq fracsOut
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
            obtain ⟨u₀, τ₀, hm_shr⟩ := ReleaseAbsValsHLLC.mem_shrPairs_of_containsBorrowShrRes hrel hz hcz
            rw [hqt_shr_none (u₀, ℓ, τ₀) hm_shr] at hq; cases hq
          · exact Or.inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBA⟩, hcw⟩
    · iexact Hbag'
  · let ρ_pairs := setList (setList ρ ((pairs.map fun (_, σ, _) => symVar σ).zip retHVs))
      ((pairs.map fun (u, _, _) => anonVar u).zip retHVs)
    obtain ⟨hρ_pairs_unk, hρ_pairs_for⟩ := endAbs_ρ_pairs_props ρ pairs retHVs hnd_u hnd_sym hlen_pairs
    have hsym_pairs : ∀ σ, ¬ (Ω.removeAbs A.absId).FreshSym σ →
        ρ_pairs.lookup? (symVar σ) = ρ.lookup? (symVar σ) := fun σ hnf =>
      hρ_pairs_unk (symVar σ) fun p hp =>
        ⟨mt symVar_inj.mp fun heq => hnf (heq ▸ (hp_props p hp).2.1), (anonVar_ne_symVar p.1 σ).symm⟩
    have hagree_pairs := hagree_rem.congr_env fun σ hnf => (hsym_pairs σ hnf).symm
    have hshr_ev : ∀ q ∈ shrPairs, optFracIsPos (f_pool' q.2.1) ∧
        ∃ u_pl hv_s, S q.2.1 = some (u_pl, hv_s) ∧
          EvalVal (Ω.removeAbs A.absId) ρ_pairs (.borrowShr q.2.1 q.2.2) (some hv_s) := by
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
    obtain ⟨ρ_out, hbind_env, hsym_out, hunk_out, hmem_out⟩ := BindShrReleasesEnv.exists_of_eval hnd_shr_u
      fun q hq => let ⟨_, _, hv_s, _, hev⟩ := hshr_ev q hq; ⟨hv_s, hev⟩
    irevert Hwp
    dsimp only [HLLC.Iris.wpM]
    rw [wp_substMany_applyReorgEndAbs (MSpecs := HLLC.Iris.HasMagicSpecs.mspecs) A pairs k_shr hback_look hnd_sym hlen_pairs
      (fun j _ => BindShrReleasesHLLC.hasVar_tmpVar_false hshr (hk j))
      (fun Ψ => by simpa [mkTupleVal] using hback_wp Ψ) Φ]
    rw [wp_substMany_bindShrReleasesHLLC (MSpecs := HLLC.Iris.HasMagicSpecs.mspecs) hshr hbind_env
      (fun u ℓ τ hm => let ⟨_, _, hv_s, _, hev⟩ := hshr_ev (u, ℓ, τ) hm; ⟨hv_s, hev⟩) Φ]
    iintro Hwp
    have hnoTmp_out : ρ_out.NoTmpVars := fun j =>
      (hunk_out (tmpVar j) fun q _ => (anonVar_ne_tmpVar q.1 j).symm).trans
        ((hρ_pairs_unk (tmpVar j) fun p _ =>
          ⟨(symVar_ne_tmpVar p.2.1 j).symm, (anonVar_ne_tmpVar p.1 j).symm⟩).trans (hnoTmp j))
    have hsym_out' : ∀ σ, ¬ (Ω.removeAbs A.absId).FreshSym σ →
        ρ_out.lookup? (symVar σ) = ρ.lookup? (symVar σ) :=
      fun σ hnf => (hsym_out σ).trans (hsym_pairs σ hnf)
    have hid_out' : ∀ id v, (Ω.removeAbs A.absId) id = some v → v.isBot = Bool.false →
        ρ_out.lookup? (identToHLLC id) = ρ.lookup? (identToHLLC id) := fun id v hid _ => by
      refine (hunk_out (identToHLLC id) fun q hq heq => ?_).trans
        (hρ_pairs_unk (identToHLLC id) fun p hp => ⟨identToHLLC_ne_symVar id p.2.1, fun heq => ?_⟩)
      · have hid_u : id = .unnamed q.1 := identToHLLC_inj.mp heq
        rw [hid_u, (hq_props q hq).1] at hid; cases hid
      · have hid_u : id = .unnamed p.1 := identToHLLC_inj.mp heq
        rw [hid_u, (hp_props p hp).1] at hid; cases hid
    have hback_out' : ∀ B ∈ (Ω.removeAbs A.absId).abs,
        ρ_out.lookup? (backVar B.absId) = ρ.lookup? (backVar B.absId) := fun B _ => by
      refine (hunk_out (backVar B.absId) fun q _ heq => identToHLLC_ne_backVar (.unnamed q.1) B.absId heq.symm).trans
        (hρ_pairs_unk (backVar B.absId) fun p _ =>
          ⟨(backVar_ne_symVar B.absId p.2.1), fun heq => identToHLLC_ne_backVar (.unnamed p.1) B.absId heq.symm⟩)
    ihave Hst_rem_out : OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsReq fracsOut
        f_pool' qTargets ls_pool' (fun _ => none) S_ext (Ω.removeAbs A.absId) ρ_out $$ [Hst_rem]
    · iapply (OwnStateWith.congr_env hnoTmp_out hsym_out' hid_out' hback_out') $$ Hst_rem
    have hfor_out : List.Forall₂ (fun p hv => ρ_out.lookup? (symVar p.2.1) = some hv ∧
        ρ_out.lookup? (anonVar p.1) = some hv) pairs retHVs := by
      have hm : ∀ p ∈ pairs, ρ_out.lookup? (anonVar p.1) = ρ_pairs.lookup? (anonVar p.1) :=
        fun p hp => hunk_out (anonVar p.1) fun q hq heq => hdisj_u p hp q hq (anonVar_inj.mp heq)
      exact forall₂_mem_imp hρ_pairs_for fun p hp _ h => ⟨(hsym_out p.2.1).trans h.1, (hm p hp).trans h.2⟩
    have hshr_loop : ∀ q ∈ shrPairs, optFracIsPos (f_pool' q.2.1) ∧
        ∃ u_pl hv_s, S q.2.1 = some (u_pl, hv_s) ∧ ρ_out.lookup? (anonVar q.1) = some hv_s := fun q hq => by
      obtain ⟨hfq_pool, u_pl, hv_s, hSq, hev_s⟩ := hshr_ev q hq
      obtain ⟨hv_out, hev_out, hlook_out⟩ := hmem_out q hq
      cases EvalVal.det hev_s hev_out
      exact ⟨hfq_pool, u_pl, hv_s, hSq, hlook_out⟩
    have hu_rem : (Ω.removeAbs A.absId).UniqueLoanShr := fun ℓ => (hwf.uniqueLoanShr ℓ).of_removeAbs A.absId
    have hnn_rem : ∀ z ∈ A.vals, absValNoNestedRef z = Bool.true := fun z hz => hwf.noNestedRef.2 A hmemA z hz
    ihave Hloop : (|={E}=> ∃ uMap' fracsEnv' loanFracsEnv' f_pool_fin ls_pool_fin,
        ⌜∀ p ∈ pairs, ∃ hv, ρ_out.lookup? (symVar p.2.1) = some hv ∧
          HLLC.ValHasType [] hv (eraseTySharp p.2.2)⌝ ∗
        OwnStateWith E prog_hllc L S uMap' bMap fracsEnv' loanFracsEnv' fracsReq fracsOut
          f_pool_fin qTargets ls_pool_fin (fun _ => none) S_ext Ω' ρ_out) $$ [Hst_rem_out Hout]
    · iapply (releaseAbsVals_insert_loop hrel hu_rem hnn_rem hshr_loop hfor_out
        (by rw [← regionAbsBorrowMutTys_length A] at hret_len; exact hret_len)) $$ Hst_rem_out
      irevert Hout; dsimp only [regionAbsBorrowMutTys]; iintro Hout; iexact Hout
    imod Hloop with ⟨%uMap', %fracsEnv', %loanFracsEnv', %f_pool_fin, %ls_pool_fin, %hsym_pairs_wf, Hst_fin⟩
    have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
        Ω'.containsLoan ℓ ∧ ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
      intro ℓ ℓ_pl hLe
      obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨?_, ?_, ?_, heqL⟩
      · rcases hcl with ⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩
        · exact ReleaseAbsValsHLLC.containsLoan_mono hrel (Or.inl ⟨id, w, hg, hcw⟩)
        · by_cases hBA : B.absId = A.absId
          · have heq := abs_eq_of_nodup_absId hnd_abs hB hmemA hBA
            subst heq
            obtain ⟨z, hz, hcz⟩ := List.any_eq_true.mp hcw
            rcases ReleaseAbsValsHLLC.containsLoan_imp hrel hz hcz with hcs | hcm
            · obtain ⟨u₀, τ₀, hm_shr⟩ := ReleaseAbsValsHLLC.mem_shrPairs_of_containsBorrowShrRes hrel hz hcs
              exact False.elim (hnshr (hshr_has_loan (u₀, ℓ, τ₀) hm_shr))
            · exact ReleaseAbsValsHLLC.containsLoan_of_containsBorrowMut hrel hz hcm
          · exact ReleaseAbsValsHLLC.containsLoan_mono hrel
              (Or.inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBA⟩, hcw⟩)
      · intro hc
        rcases ReleaseAbsValsHLLC.containsLoanShr_imp hrel hc with hE | ⟨B, hB, hcB⟩
        · exact hnshr (Or.inl hE)
        · exact hnshr (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcB⟩)
      · intro hc
        rcases ReleaseAbsValsHLLC.containsLoanMut_imp hrel hc with hE | ⟨B, hB, hcB⟩
        · exact hnmut (Or.inl hE)
        · exact hnmut (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcB⟩)
    ihave Hst_fin' := OwnStateWith.restore_L_ext hL_ext' $$ Hst_fin
    imodintro; iexists ρ_out
    isplitl []
    · ipureintro; exact hwf.preserves_endAbstraction hm hA hrel hshr huniq hsym_pairs_wf hsym_out'
    isplitl [Hst_fin']
    · iexists L, S, uMap', fracsEnv', loanFracsEnv', fracsReq, fracsOut, f_pool_fin, ls_pool_fin; iexact Hst_fin'
    · iexact Hwp

/-! ### `Reorg-End-SharedLoan` (`reorg_endSharedLoan_sound`) -/

theorem ReorgWF.preserves_endSharedLoan {Ω Ω' : State} {ρ : HLLCEnv}
    {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : ReorgWF Ω ρ)
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hupd : Ω.update h v = some Ω')
    (hfresh : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn Ω) :
    ReorgWF Ω' ρ := by
  have hreorg : ReorgHLLCM .llbcSharp Ω Ω' (.val (.lit .unit))
      (applyReorgEndShrLoan Ω h (.val (.lit .unit))) :=
    .endSharedLoan hlook hnoBor hupd hfresh huniq
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.step_stateWF_loanShr hreorg
  refine ⟨h1, h2, h3, h4, h5, fun σ τ hc => ?_, ?_⟩
  · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with h₀ | hv
    · exact hwf.symWT σ τ h₀
    · exact hwf.symWT σ τ (stateContainsSymWithTy_of_lookup hlook (by simpa [valContainsSymWithTy] using hv))
  · refine StateNoNestedRef.update hwf.wf.allUniqueAbs hwf.noNestedRef (fun _ => rfl) (fun hia => ?_) hupd
    refine ⟨by simpa [absValNoNestedRef] using hwf.noNestedRef.lookup_abs hia hlook, fun u hu hok => ?_⟩
    rw [hlook] at hu; cases hu; simpa [absBorrowMutPayloadOK] using hok

private structure EndShrLoanPureFacts (Ω Ω' : State) (ℓ : Loan) (v : Val) : Prop where
  findSelf : Ω.findSharedLoanVal? ℓ = some v
  vNoSelf : v.containsLoanShr ℓ = Bool.false
  noLoanShr' : ¬ Ω'.containsLoanShr ℓ
  findSelf' : Ω'.findSharedLoanVal? ℓ = none
  containsLoanShrNe : ∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ')
  containsBorrowShrResEq : ∀ ℓ', Ω'.containsBorrowShrRes ℓ' ↔ Ω.containsBorrowShrRes ℓ'
  noBorrowShrRes' : ¬ Ω'.containsBorrowShrRes ℓ
  freshLoan' : Ω'.FreshLoan ℓ

private theorem mkEndShrLoanPureFacts {Ω Ω' : State} {ρ : HLLCEnv}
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
  have hfresh' : Ω'.FreshLoan ℓ := fun hc => by
    rcases (State.containsLoan_iff_four Ω' ℓ).mp hc with h1 | h2 | h3 | h4
    · exact hno_shr' h1
    · exact hnoBor ((hc_br ℓ).mp h2)
    · exact hno_lm' h3
    · exact hno_bm' h4
  exact ⟨hfind, hv_no, hno_shr', hfind', hc_ne, hc_br, fun h => hnoBor ((hc_br ℓ).mp h), hfresh'⟩

private theorem val_containsLoanShr_of_lookup_sub {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hc : u.containsLoanShr ℓ = Bool.true) :
    v.containsLoanShr ℓ = Bool.true := by
  induction vh generalizing u with
  | here => simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hc
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals cases hlook; exact ih ‹_› (by simp [Val.containsLoanShr, hc])

private theorem endShrLoan_topLevel_findNe {Ω Ω' : State} {ρ : HLLCEnv}
    {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : ReorgWF Ω ρ) (hnotInShr : h.insideSharedValue = Bool.false)
    (hlook : Ω.lookup h = some (.loanShr ℓ v)) (hupd : Ω.update h v = some Ω')
    (ℓ' : Loan) (hne : ℓ' ≠ ℓ) :
    Ω'.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' :=
  update_preserves_findSharedLoanVal?_of_find_eq hwf.wf.allUniqueAbs hwf.uniqueLoanShr hnotInShr
    hlook hupd (by simp [Val.countLoanShr, hne]) (by simp [Val.findSharedLoan?, hne.symm])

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
  | .bot τ => .bot τ
  | .loanMut ℓ' τ => .loanMut ℓ' τ
  | .borrowShr ℓ' τ => .borrowShr ℓ' τ
  | .borrowRes ℓ' τ => .borrowRes ℓ' τ
  | .sym σ τ => .sym σ τ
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
  | .lit _, _ | .bot _, _ | .loanMut _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _
  | .sym _ _, _ | .ignored _, _ => rfl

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
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => rfl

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

private theorem valInlineShr_containsLoanShr_ne {ℓ ℓ' : Loan} (hne : ℓ' ≠ ℓ) :
    ∀ v : Val, (valInlineShr ℓ v).containsLoanShr ℓ' = v.containsLoanShr ℓ'
  | .loanShr ℓ'' x => by
    have ih := valInlineShr_containsLoanShr_ne hne x
    by_cases h : ℓ'' = ℓ
    · subst h
      have : (ℓ' == ℓ'') = Bool.false := beq_false_of_ne hne
      simp [valInlineShr, Val.containsLoanShr, ih, this]
    · simp [valInlineShr, Val.containsLoanShr, h, ih]
  | .pair a b => by
    simp [valInlineShr, Val.containsLoanShr, valInlineShr_containsLoanShr_ne hne a,
      valInlineShr_containsLoanShr_ne hne b]
  | .left a _ | .right a _ | .borrowMut _ a => by
    simpa [valInlineShr, Val.containsLoanShr] using valInlineShr_containsLoanShr_ne hne a
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => rfl

private theorem valInlineShr_containsBorrowShrRes {ℓ ℓ' : Loan} :
    ∀ v : Val, (valInlineShr ℓ v).containsBorrowShrRes ℓ' = v.containsBorrowShrRes ℓ'
  | .loanShr ℓ'' x => by
    have ih := valInlineShr_containsBorrowShrRes (ℓ := ℓ) (ℓ' := ℓ') x
    by_cases h : ℓ'' = ℓ
    · subst h; simp [valInlineShr, Val.containsBorrowShrRes, ih]
    · simp [valInlineShr, Val.containsBorrowShrRes, h, ih]
  | .pair a b => by
    simp [valInlineShr, Val.containsBorrowShrRes, valInlineShr_containsBorrowShrRes (ℓ := ℓ) (ℓ' := ℓ') a,
      valInlineShr_containsBorrowShrRes (ℓ := ℓ) (ℓ' := ℓ') b]
  | .left a _ | .right a _ | .borrowMut _ a => by
    simpa [valInlineShr, Val.containsBorrowShrRes] using valInlineShr_containsBorrowShrRes (ℓ := ℓ) (ℓ' := ℓ') a
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => rfl

private theorem valMatches_inline {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} {ℓ : Loan} :
    ∀ {v : Val} {u : LLBC.Val} {hv : HLLC.Val},
      ValMatchesLLBC L S ρ v u hv →
      v.containsBorrowShrRes ℓ = Bool.false →
      ValMatchesLLBC L (S.put ℓ none) ρ (valInlineShr ℓ v) u hv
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
  | .lit _, _, _, h, _ | .bot _, _, _, h, _ | .loanMut _ _, _, _, h, _
  | .sym _ _, _, _, h, _ | .ignored _, _, _, h, _ => h

private theorem evalVal_inline {Ω Ω' : State} {ρ : HLLCEnv} {ℓ : Loan}
    (hfind : ∀ ℓ' w, ℓ' ≠ ℓ → Ω.findSharedLoanVal? ℓ' = some w →
      Ω'.findSharedLoanVal? ℓ' = some (valInlineShr ℓ w))
    (hglob : ∀ ℓ' w, Ω.findSharedLoanVal? ℓ' = some w → w.containsBorrowShrRes ℓ = Bool.false) :
    ∀ {v : Val} {hv? : Option HLLC.Val}, EvalVal Ω ρ v hv? → v.containsBorrowShrRes ℓ = Bool.false →
      EvalVal Ω' ρ (valInlineShr ℓ v) hv? := by
  intro v hv? hev
  induction hev with
  | lit l => intro _; exact .lit l
  | sym σ τ => intro _; exact .sym σ τ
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
            simp only [beq_self_eq_true, ↓reduceIte, hBid, RegionAbs.containsLoan, List.any_eq_true] at hc ⊢
            obtain ⟨z, hz, hcz⟩ := hc
            obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
            by_cases hj : j = idx
            · subst hj
              rw [getElem?_pos A.vals j hj_lt, hj_eq] at hidx; cases hidx
              exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp⟩,
                containsLoan_of_val_lookup_update_false hvl hvu hu_cl_f hcz⟩
            · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt,
                by simp [List.getElem_set_ne (Ne.symm hj), hj_eq]⟩, hcz⟩
          · simp [beq_false_of_ne hBid, hc]
  exact ⟨hcl', fun hc => hncs ((hfacts.containsLoanShrNe ℓ' hne).mp hc), hncm', heq⟩

private theorem endSharedLoan_finish {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv loanFracsEnv loanFracsEnv' : Ident → FracMap}
    {fracsReq' fracsOut : AbsId → FracMap} {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω Ω' : State} {ρ : HLLCEnv} {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : ReorgWF Ω ρ) (hwf' : ReorgWF Ω' ρ)
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hupd : Ω.update h v = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hfacts : EndShrLoanPureFacts Ω Ω' ℓ v)
    (hfind_inline : ∀ ℓ', ℓ' ≠ ℓ →
      Ω'.findSharedLoanVal? ℓ' = (Ω.findSharedLoanVal? ℓ').map (valInlineShr ℓ))
    (hnoTmp : ρ.NoTmpVars) (hnd' : (Ω'.abs.map RegionAbs.absId).Nodup)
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
      ∃ u_pl hv_s, S ℓ' = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧ ValMatchesLLBC L S ρ v_shr u_pl hv_s)
    (hagree : ShrCtxLocalEvalAgree qTargets Ω ρ S)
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
    LLBC.Iris.LLBCInv (GF := GF) ∗
      ([∗map] id' ↦ w' ∈ Ω'.env, OwnIdEntry L S ρ uMap bMap fracsEnv loanFracsEnv' id' w') ∗
      OwnAbsList E prog_hllc L S ρ fracsReq' fracsOut Ω'.abs ∗
      shrTokBag L S (fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ') ls_pool ⊢
        ⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω' ρ := by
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
  have hS_state : ∀ ℓ', Ω'.containsLoan ℓ' → S' ℓ' = S ℓ' := fun ℓ' hcl => by
    have hne : ℓ' ≠ ℓ := fun he => hfacts.freshLoan' (he ▸ hcl)
    exact ShrCtx.put_ne S none hne
  iintro ⟨Hinv, Henv', Habs', Hpool'⟩
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateFrameAt OwnStateWith
  iexists L, S', uMap, fracsEnv, loanFracsEnv', fracsReq', fracsOut, f_pool', ls_pool
  isplitl []
  · ipureintro
    refine ⟨hnoTmp, hnd', hls, fun ℓ' hs => ?_, fun ℓ' hc' => ?_, fun ℓ' h => ?_, hshr_a',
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
        valMatches_inline hvm (hglob_no_br ℓ' w hfw)⟩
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
  isplitl [Hinv]; · iexact Hinv
  isplitl [Henv']
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω'.env) fun {id' w'} hg =>
      OwnIdEntry.congr_shrCtx fun ℓ' hc => hS_state ℓ' (.inl ⟨id', w', hg, hc⟩)) $$ Henv'
  isplitl [Habs']
  · iapply (OwnAbsList.congr_shrCtx fun B hB ℓ' hc => hS_state ℓ' (.inr ⟨B, hB, hc⟩)) $$ Habs'
  · iapply (shrTokBag_congr_shrCtx fun ℓ' _ hs => by
      have hne : ℓ' ≠ ℓ := fun he => by subst he; simp at hs
      exact (ShrCtx.put_ne S none hne).symm) $$ Hpool'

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
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω Ω' : State} {ρ : HLLCEnv} {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : ReorgWF Ω ρ) (hia : h.insideAbs = Bool.true)
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hupd : Ω.update h v = some Ω')
    (huniq : h.UniqueAbsIn Ω) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ ⊢
      |={E}=> ⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ := by
  have hfacts := mkEndShrLoanPureFacts hwf hlook hnoBor hupd huniq
  have hwf' := hwf.preserves_endSharedLoan hlook hnoBor hupd (fun _ => hfacts.freshLoan') huniq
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
  let Goal : IProp GF := iprop(|={E}=> ⌜ReorgWF (Ω.updateAbsVals A.absId (A.vals.set idx v_r')) ρ⌝ ∗
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext
      (Ω.updateAbsVals A.absId (A.vals.set idx v_r')) ρ)
  change _ ⊢ Goal
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩
  icases OwnStateWith.fracs_none_of_not_containsBorrowShrRes hnoBor $$ Hst with ⟨Hst, ⟨%he_ℓ, %ho_ℓ⟩⟩
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  let fracsReq' : AbsId → FracMap := fun aid =>
    if aid == A.absId then (fun ℓ' => if ℓ' == ℓ then none else fracsReq aid ℓ') else fracsReq aid
  icases (OwnAbsList.focus_abs hnd hA).mp $$ Habs with ⟨HA, Habs_rem⟩
  icases shrTokBag_extract_opt L S ℓ hls hcov $$ Hpool with ⟨Htok, Hpool'⟩
  have hle_req : optQpLe (fracsReq A.absId ℓ) (f_pool ℓ) := by
    have h1 := hshr_a ℓ A hA hA_ls
    dsimp only [FracMap.add] at h1; rw [he_ℓ, ho_ℓ] at h1
    simpa [optQpAdd_none_right] using h1
  ihave Htok_req := optShrTok_of_optQpLe L S ℓ hle_req $$ Htok
  ihave HA' := OwnAbsEntry.deposit_req_to_rawHeld (A := A) (A' := A') ℓ rfl hmut hbor hbshr
    (fun ℓ' hne hc => by rw [hlshr_eq ℓ' hne]; exact hc)
    (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu (ShrSkelLe.endLoanShr ℓ v))) $$ Htok_req HA
  have hreq_A' : fracsReq' A'.absId = fun ℓ' => if ℓ' == ℓ then none else fracsReq A.absId ℓ' := by
    simp [fracsReq', A']
  ihave HA'' : OwnAbsEntry (GF := GF) E prog_hllc L S ρ (fracsReq' A'.absId) (fracsOut A'.absId) A' $$ [HA']
  · rw [hreq_A']; iexact HA'
  ihave Habs_rem' : OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq' fracsOut
      (Ω.abs.filter fun B => B.absId != A.absId) $$ [Habs_rem]
  · iapply (OwnAbsList.congr_fracs (fun C hC => by
      have hne : C.absId ≠ A.absId := bne_iff_ne.mp (List.mem_filter.mp hC).2
      simp [fracsReq', hne]) (fun _ _ => rfl)) $$ Habs_rem
  ihave Habs' := (OwnAbsList.updateAbsVals (vals' := A.vals.set idx v_r') hnd hA).mpr $$ [HA'' Habs_rem']
  · iframe HA'' Habs_rem'
  imodintro
  iapply (endSharedLoan_finish (loanFracsEnv' := loanFracsEnv) (fracsReq' := fracsReq')
    hwf hwf' hlook hnoBor hupd huniq hfacts hfind_inline
    hnoTmp hwf'.wf.allUniqueAbs hls hcov hpool_res hshr_e hqt hS hval hagree hL_ext hS_ext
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
  dsimp only [State.updateAbsVals]
  iframe Hinv Henv Habs' Hpool'

private theorem endSharedLoan_env_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {Ω Ω' : State} {ρ : HLLCEnv} {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : ReorgWF Ω ρ) (hia : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hupd : Ω.update h v = some Ω')
    (huniq : h.UniqueAbsIn Ω) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ ⊢
      |={E}=> ⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ := by
  have hfacts := mkEndShrLoanPureFacts hwf hlook hnoBor hupd huniq
  have hwf' := hwf.preserves_endSharedLoan hlook hnoBor hupd (fun _ => hfacts.freshLoan') huniq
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
  let Goal : IProp GF := iprop(|={E}=> ⌜ReorgWF (Ω.set id₀ v_r') ρ⌝ ∗
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext (Ω.set id₀ v_r') ρ)
  change _ ⊢ Goal
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩
  icases OwnStateWith.fracs_none_of_not_containsBorrowShrRes hnoBor $$ Hst with ⟨Hst, ⟨%he_ℓ, %ho_ℓ⟩⟩
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    #Hinv, Henv, Habs, Hpool⟩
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
  icases shrTokBag_extract_opt L S ℓ hls hcov $$ Hpool with ⟨Htok, Hpool'⟩
  ihave Htok' : optShrTok (GF := GF) L S ℓ (loanFracsEnv id₀ ℓ) $$ [Htok]
  · rw [← hfp_eq]; iexact Htok
  icases (OwnIdEntry_equiv id₀ v_r).mp $$ Hid with ⟨%v_llbc, %hv_root, ⟨%hvar, %hno_loc, %hρ_root⟩, Hpt, Hv⟩
  have hρ₀ : ρ.lookup? (identToHLLC id₀) = some hv_root := hρ_root hvr_nb
  have hloc_some : ∃ loc, idRtLoc? uMap bMap id₀ = some loc := by
    cases hloc : idRtLoc? uMap bMap id₀ with
    | none =>
      have := valHasNoBorrowMutAndLoans_of_lookup (hno_loc hloc) hvl
      simp [valHasNoBorrowMutAndLoans] at this
    | some loc => exact ⟨loc, rfl⟩
  obtain ⟨loc, hloc⟩ := hloc_some
  ihave Hpt₀ : (loc ↦llbc v_llbc) $$ [Hpt]
  · rw [hloc]; dsimp only [optPointsToLoc]; iexact Hpt
  let fl₀' : FracMap := fun ℓ' => if ℓ' == ℓ then none else loanFracsEnv id₀ ℓ'
  let loanFracsEnv' : Ident → FracMap := fun id' => if id' == id₀ then fl₀' else loanFracsEnv id'
  ihave Hupd_val : (|={E}=> ∃ v_llbc', (loc ↦llbc v_llbc') ∗
      OwnValLoanFrac (GF := GF) L S ρ (fracsEnv id₀) fl₀' v_r' v_llbc' hv_root) $$ [Htok' Hpt₀ Hv]
  · cases hin : (holeToValHole h).insideSharedValue with
    | false =>
      icases (OwnValLoanFrac.end_top_loanShr_at_hole hvl hvu hin hv_r_cnt) $$ Htok' Hv with
        ⟨%w_llbc, %v_llbc', %_, ⟨%hvl_l, %hvu_l⟩, _, Hshr1, Hv'⟩
      ihave Hpt_upd := LLBC.Iris.reorg_endSharedLoan hsub hvl_l hvu_l
        (by rw [insideSharedValue_toLLBCValHole]; exact hin) $$ Hinv Hpt₀ Hshr1
      imod Hpt_upd with Hpt'
      imodintro; iexists v_llbc'; iframe Hpt' Hv'
    | true =>
      icases (OwnValLoanFrac.end_subloan_at_hole hin hvl hvu hv_r_cnt) $$ Htok' Hv with
        ⟨%w_llbc, %v_llbc', ⟨%hvl_l, %hvu_l, %hw_llbc, _, _⟩, Hv'⟩
      ihave Hpt_upd := LLBC.Iris.llbcInv_update_inside_sharedValue hsub hvl_l hvu_l hw_llbc rfl
        (by rw [insideSharedValue_toLLBCValHole]; exact hin) $$ Hinv Hpt₀
      imod Hpt_upd with Hpt'
      imodintro; iexists v_llbc'; iframe Hpt' Hv'
  imod Hupd_val with ⟨%v_llbc', Hpt', Hv'⟩
  ihave Hid' : OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv' id₀ v_r' $$ [Hpt' Hv']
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
      OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv' id' w') $$ [Hrest]
  · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
      split at hg
      · cases hg
      · rename_i hne
        exact OwnIdEntry.congr_frac rfl (by simp [loanFracsEnv', Ne.symm hne])) $$ Hrest
  ihave Henv' := (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)
    (m := Ω.env) (i := id₀) (x := v_r')).2 $$ [Hid' Hrest']
  · iframe Hid' Hrest'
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
  imodintro
  iapply (endSharedLoan_finish hwf hwf' hlook hnoBor hupd huniq hfacts hfind_inline
    hnoTmp (by simpa [State.set] using hnd) hls hcov hpool_res hshr_e hqt hS hval hagree hL_ext hS_ext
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
  iframe Hinv Henv' Habs Hpool'

/-- Option A soundness of `Reorg-End-SharedLoan` on `OwnStateFrameAt`, handling both top-level
    and nested shared loans uniformly in variables (`insideAbs = false`) and region abstractions
    (`insideAbs = true`). -/
theorem reorg_endSharedLoan_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {Ω Ω' : State} {ρ : HLLCEnv} {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : ReorgWF Ω ρ)
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hupd : Ω.update h v = some Ω')
    (huniq : h.UniqueAbsIn Ω) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ ⊢
      |={E}=> ⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ := by
  cases hia : h.insideAbs with
  | false => exact endSharedLoan_env_sound hsub hwf hia hlook hnoBor hupd huniq
  | true => exact endSharedLoan_abs_sound hwf hia hlook hnoBor hupd huniq

end ReorgConstructors

section ReorgCombinator

theorem reorgHLLCM_sound_with_endShr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hendShr : ∀ {Ω Ω' : State} {ρ : HLLCEnv} {h : Hole} {ℓ : Loan} {v : Val}
      {k : HLLC.Expr} {Φ : HLLC.Iris.Post GF},
      ReorgWF Ω ρ → Ω.lookup h = some (.loanShr ℓ v) → ¬Ω.containsBorrowShrRes ℓ →
      Ω.update h v = some Ω' → (h.insideAbs = Bool.true → Ω'.FreshLoan ℓ) → h.UniqueAbsIn Ω →
      ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
        HLLC.Iris.wpM E prog_hllc ((applyReorgEndShrLoan Ω h k).substMany ρ) Φ ={E}=∗
        ∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ' ∗
          HLLC.Iris.wpM E prog_hllc (k.substMany ρ') Φ)
    {m : SymMode} {Ω Ω' : State} {ρ : HLLCEnv} {k e : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω ρ) (hk : ∀ j, k.hasVar (tmpVar j) = Bool.false)
    (hreorg : ReorgHLLCM m Ω Ω' k e) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
      HLLC.Iris.wpM E prog_hllc (e.substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ' ∗
        HLLC.Iris.wpM E prog_hllc (k.substMany ρ') Φ := by
  induction hreorg generalizing ρ with
  | none =>
    iintro Hst Hwp; imodintro; iexists ρ; isplitl []; · ipureintro; exact hwf
    · iframe Hst Hwp
  | @seq Ω₀ Ω₁ Ω₂ k' e₁ e₂ h₁ h₂ ih₁ ih₂ =>
    iintro Hst Hwp
    have he₁ := ReorgHLLCM.hasVar_tmpVar_false h₂ hk
    ihave Hmid : (|={E}=> ∃ ρ₁, ⌜ReorgWF Ω₁ ρ₁⌝ ∗ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω₁ ρ₁ ∗
        HLLC.Iris.wpM E prog_hllc (e₁.substMany ρ₁) Φ) $$ [Hst Hwp]
    · iapply (ih₁ hwf he₁) $$ Hst; iexact Hwp
    imod Hmid with ⟨%ρ₁, %hwf₁, Hst₁, Hwp₁⟩
    iapply (ih₂ hwf₁ hk) $$ Hst₁; iexact Hwp₁
  | @endSharedReservedBorrow Ω Ω' h h_loan ℓ v v' k' hlook hv hnotInBor hnotInAbs hloan hupd =>
    iintro Hst Hwp
    ihave Hres : (|={E}=> ⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω' ρ) $$ [Hst]
    · iapply (reorg_endSharedReservedBorrow_sound hsub hwf hlook hv hnotInBor hnotInAbs hloan hupd)
      iexact Hst
    imod Hres with ⟨%hwf', Hst'⟩
    imodintro; iexists ρ; isplitl []; · ipureintro; exact hwf'
    · iframe Hst' Hwp
  | endSharedLoan hlook hno hupd hfresh huniq =>
    exact hendShr hwf hlook hno hupd hfresh huniq
  | @activateReserved Ω Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ τ_b v k' hloan hbor hloanNotAbs hborNotAbs
      hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty =>
    iintro Hst Hwp
    ihave Hres : (|={E}=> ⌜ReorgWF Ω' ρ⌝ ∗ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω' ρ) $$ [Hst]
    · iapply (reorg_activateReserved_sound hsub hwf hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
        hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty)
      iexact Hst
    imod Hres with ⟨%hwf', Hst'⟩
    imodintro; iexists ρ; isplitl []; · ipureintro; exact hwf'
    · iframe Hst' Hwp
  | expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact reorg_expandPair_sound hwf hm hlook hfresh₀ hfresh₁ hne hupd huniq
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain huniq hty =>
    exact reorg_endMutBorrow_sound hsub hwf hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂
      hsize hplain huniq hty
  | endAbstraction hm hA hrel hshr huniq =>
    exact reorg_endAbstraction_sound hwf hm hA hrel hshr huniq hk

/-- Unconditional Option A soundness of `ReorgHLLCM` (`0` hooks!). -/
theorem reorgHLLCM_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {m : SymMode} {Ω Ω' : State} {ρ : HLLCEnv} {k e : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω ρ) (hk : ∀ j, k.hasVar (tmpVar j) = Bool.false)
    (hreorg : ReorgHLLCM m Ω Ω' k e) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
      HLLC.Iris.wpM E prog_hllc (e.substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF Ω' ρ'⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ' ∗
        HLLC.Iris.wpM E prog_hllc (k.substMany ρ') Φ :=
  reorgHLLCM_sound_with_endShr hsub
    (fun hwf₀ hlook hnoBor hupd _ huniq => by
      dsimp only [applyReorgEndShrLoan]
      iintro Hst Hwp
      ihave Hres := reorg_endSharedLoan_sound hsub hwf₀ hlook hnoBor hupd huniq $$ Hst
      imod Hres with ⟨%hwf', Hst'⟩
      imodintro; iexists _; isplitl []; · ipureintro; exact hwf'
      · iframe Hst' Hwp)
    hwf hk hreorg

end ReorgCombinator

end LeanDev.LLBCSharp.IrisWP
