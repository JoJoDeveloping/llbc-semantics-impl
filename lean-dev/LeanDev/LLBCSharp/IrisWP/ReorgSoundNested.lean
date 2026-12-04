import LeanDev.LLBCSharp.IrisWP.OwnStateNested
import LeanDev.LLBCSharp.IrisWP.OwnStateProj
import LeanDev.LLBCSharp.IrisWP.PureReorgRelFacts
import LeanDev.LLBCSharp.IrisWP.ITreeSemRules
import LeanDev.LLBCSharp.StateWF.NestedWF

/-!
# Stage 1b Nested Reorganization Soundness (`ReorgSoundNested`)

Companion module to `ReorgSound` implementing Iris + ITree soundness for the two
Stage 1b nested-borrow reorganization rules (`ReorgITreeM.endAbstractionNested` and
`ReorgITreeM.splitPendingMutBorrow`) over `OwnStateNested` / `OwnStateNestedFrameAt`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Pure State Helpers, `NestedReorgWF`, `ExtSymCtxPinNested`, & `OwnStateNestedFrameAt` -/

/-- External symbolic-projector pin for `OwnStateNestedFrameAt`. -/
def ExtSymCtxPinNested (S_sym_ext S_sym : SymCtx) (Ω : State) : Prop :=
  ∀ σ sr, S_sym_ext σ = some sr →
    (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) ∧
    (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isProjLoans = Bool.true → p.symId ≠ σ) ∧
    ¬ Ω.containsValsSym σ ∧
    S_sym σ = some sr

theorem ExtSymCtxPinNested.empty {S_sym : SymCtx} {Ω : State} :
    ExtSymCtxPinNested SymCtx.empty S_sym Ω :=
  fun _ _ h => by cases h

/-- Whether `.sym σ τ` or `.symB σ τ` occurs inside `v`. -/
def nestedValContainsSymWithTy : Val → SymId → Ty → Bool
  | .sym σ' τ', σ, τ => (σ' == σ) && (τ' == τ)
  | .symB σ' τ', σ, τ => (σ' == σ) && (τ' == τ)
  | .pair v₀ v₁, σ, τ =>
      nestedValContainsSymWithTy v₀ σ τ || nestedValContainsSymWithTy v₁ σ τ
  | .left v _, σ, τ | .right v _, σ, τ | .borrowMut _ v, σ, τ
  | .loanShr _ v, σ, τ => nestedValContainsSymWithTy v σ τ
  | _, _, _ => Bool.false

/-- Whether `(σ, τ)` occurs inside `Ω.env` or `Ω.abs`. -/
def nestedStateContainsSymWithTy (Ω : State) (σ : SymId) (τ : Ty) : Prop :=
  (∃ id v, Ω id = some v ∧ nestedValContainsSymWithTy v σ τ = Bool.true) ∨
  (∃ A ∈ Ω.abs, ∃ v ∈ A.vals, nestedValContainsSymWithTy v σ τ = Bool.true)

/-- Allowed payload inside `.borrowMut` in region-abstraction values. -/
def nestedAbsBorrowMutPayloadOK : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .sym _ _ | .ignored _ => Bool.true
  | .pair v₀ v₁ => nestedAbsBorrowMutPayloadOK v₀ && nestedAbsBorrowMutPayloadOK v₁
  | .left v _ | .right v _ | .loanShr _ v => nestedAbsBorrowMutPayloadOK v
  | .bot _ | .symB _ _ | .loanMut _ _ | .borrowMut _ _
  | .borrowShr _ _ | .borrowRes _ _ => Bool.false

/-- Every abstraction value in `A.vals` avoids nested loans/borrows under `.borrowMut`. -/
def nestedAbsValNoNestedRef : Val → Bool
  | .borrowMut _ v => nestedAbsBorrowMutPayloadOK v
  | .left v _ | .right v _ | .loanShr _ v => nestedAbsValNoNestedRef v
  | .pair v₀ v₁ => nestedAbsValNoNestedRef v₀ && nestedAbsValNoNestedRef v₁
  | .lit _ | .rawPtr _ _ _ | .sym _ _ | .symB _ _ | .ignored _
  | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .bot _ => Bool.true

/-- Number of occurrences of symbolic value `σ` anywhere in `v`. -/
def nestedCountSym (σ : SymId) : Val → Nat
  | .sym σ' _ | .symB σ' _ => if σ == σ' then 1 else 0
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => 0
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => nestedCountSym σ v
  | .pair v₀ v₁ => nestedCountSym σ v₀ + nestedCountSym σ v₁

/-- Number of occurrences of `loan^m ℓ _` anywhere in `v`. -/
def nestedCountLoanMut (ℓ : Loan) : Val → Nat
  | .loanMut ℓ' _ => if ℓ == ℓ' then 1 else 0
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => 0
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => nestedCountLoanMut ℓ v
  | .pair v₀ v₁ => nestedCountLoanMut ℓ v₀ + nestedCountLoanMut ℓ v₁

/-- Minimal pure well-formedness bundle required by `ReorgSoundNested` (projected from
    `ReorgWF` + `WaitsOnWF` + `PendingProjWF` + `StateProjWF`). -/
structure NestedReorgWF {Eff : LeanDev.ITree.Effect} (Ω : State) (ρ : SemEnv Eff) : Prop where
  allUniqueAbs : (Ω.abs.map RegionAbs.absId).Nodup
  uniqueSym : ∀ σ, AtMostOneOf (nestedCountSym σ) Ω
  uniqueLoanMut : ∀ ℓ, AtMostOneOf (nestedCountLoanMut ℓ) Ω
  uniqueBorrowMut : ∀ ℓ, AtMostOneOf (Val.countBorrowMut ℓ) Ω
  uniqueLoanShr : Ω.UniqueLoanShr
  loanShrClean : Ω.LoanShrClean
  envBorrowsHaveLoan : ∀ id w ℓ, Ω id = some w → w.containsBorrowShrRes ℓ = Bool.true → Ω.containsLoanShr ℓ
  symWT : ∀ σ τ, nestedStateContainsSymWithTy Ω σ τ →
    ∃ hv, ρ.vars.lookup? (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)
  absNoNestedRef : ∀ A ∈ Ω.abs, ∀ w ∈ A.vals, nestedAbsValNoNestedRef w = Bool.true
  inSlotNodup : ∀ A ∈ Ω.abs, A.inSlotData.Nodup
  outSlotNodup : ∀ A ∈ Ω.abs, A.outSlotData.Nodup
  keyPresUnique : ∀ A ∈ Ω.abs, ∀ ℓ₁ σ τ₁, AbsProj.keyPres ℓ₁ σ τ₁ ∈ A.projs →
    ∀ B ∈ Ω.abs, ∀ ℓ₂ τ₂, AbsProj.keyPres ℓ₂ σ τ₂ ∈ B.projs → τ₁ = τ₂
  keyPresUniqueAbs : ∀ A ∈ Ω.abs, ∀ ℓ₁ σ τ₁, AbsProj.keyPres ℓ₁ σ τ₁ ∈ A.projs →
    ∀ B ∈ Ω.abs, ∀ ℓ₂ τ₂, AbsProj.keyPres ℓ₂ σ τ₂ ∈ B.projs → A.absId = B.absId
  keyPresUniqueLoan : ∀ A ∈ Ω.abs, ∀ ℓ₁ σ τ₁, AbsProj.keyPres ℓ₁ σ τ₁ ∈ A.projs →
    ∀ ℓ₂ τ₂, AbsProj.keyPres ℓ₂ σ τ₂ ∈ A.projs → ℓ₁ = ℓ₂
  noKeyPresInValSyms : ∀ A ∈ Ω.abs, ∀ ℓ σ τ, AbsProj.keyPres ℓ σ τ ∈ A.projs →
    ¬ Ω.containsValsSym σ
  keyPresHasMoreProjLoans : ∀ A ∈ Ω.abs, ∀ ℓ σ τ, AbsProj.keyPres ℓ σ τ ∈ A.projs →
    (Ω.abs.map fun B => B.projs.countP fun q => q.isProjBorrows && (q.symId == σ)).sum <
      (Ω.abs.map fun B => B.projs.countP fun q => q.isProjLoans && (q.symId == σ)).sum
  waitsIrrefl : ∀ C ∈ Ω.abs, C.absId ∉ C.waitsOn
  waitsNodup : ∀ C ∈ Ω.abs, C.waitsOn.Nodup
  waitsTargetsExist : ∀ C ∈ Ω.abs, ∀ w ∈ C.waitsOn, ∃ B ∈ Ω.abs, B.absId = w
  waitsAcyclic : ∃ rank : AbsId → Nat, ∀ C ∈ Ω.abs, ∀ w ∈ C.waitsOn, rank w < rank C.absId
  pendingLoanTy : ∀ A ∈ Ω.abs, ∀ ℓ τ R, AbsProj.pendingProjLoans ℓ τ R ∈ A.projs →
    τ.hasBorrows = Bool.true ∧ τ.flatMut = Bool.true
  pendingBorrowTy : ∀ A ∈ Ω.abs, ∀ ℓ τ R, AbsProj.pendingProjBorrows ℓ τ R ∈ A.projs →
    τ.hasBorrows = Bool.true ∧ τ.flatMut = Bool.true
  pendingInSlotNodup : ∀ A ∈ Ω.abs, A.pendingProjLoansData.Nodup
  pendingOutSlotNodup : ∀ A ∈ Ω.abs, A.pendingProjBorrowsData.Nodup
  pendingProjWF : Ω.PendingProjWF

section NestedSoundness

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-- Whole-state nested frame ownership matching `OwnStateFrameAt` over `OwnStateNested`. -/
def OwnStateNestedFrameAt (γt : LLBC.ThreadId) (M : CoPset)
    (bMap : LLBCSharp.Var → Option PL.BlockId) (qTargets : FracMap)
    (L_ext : LLBCSharp.Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (ctx : NestedResCtx GF) (Ω : State) (ρ : SemEnv Eff)
    (S_sym_ext : SymCtx := SymCtx.empty) : IProp GF :=
  iprop(∃ (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
      (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed)
      (fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap)
      (fracsAbsReq fracsAbsOut : AbsId → FracMap)
      (f_pool : FracMap) (ls_pool : List LLBCSharp.Loan),
    ⌜ExtSymCtxPinNested S_sym_ext S_sym Ω⌝ ∗
    OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ)

theorem abs_eq_of_nodup {As : List RegionAbs} (hnodup : (As.map RegionAbs.absId).Nodup)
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

theorem wpWith_applyReorgEndAbsNestedITree {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : LeanDev.ITree.Effect} {R : Type}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (A : RegionAbs) (absPreResolve : List RegionAbs) (Ω_rem_afterProjs : State)
    (links : List ProjReleaseLink) (pairs : List (Unnamed × SymId × Ty))
    (nestedPairs : List (Unnamed × Loan × SymId × Ty))
    (k_shr : ContITree E R) (ρ : SemEnv E)
    {back : BackClosure E} (hback : ρ.getBack A.absId = some back) (Φ : R → IProp GF) :
    let childTys : AbsId → List DataTy := fun id =>
      if id == A.absId then A.childOutTys else Ω_rem_afterProjs.childTysOf id
    LeanDev.ITree.Iris.wpWith MSpecs M Φ_panic
        (applyReorgEndAbsNestedITree A absPreResolve Ω_rem_afterProjs links pairs nestedPairs k_shr ρ) Φ =
      LeanDev.ITree.Iris.wpWith MSpecs M Φ_panic (back []) (fun allOuts =>
        let outVals := allOuts.take A.allOutSlotData.length
        let childVals := allOuts.drop A.allOutSlotData.length
        let ρ₁ := bindEndAbsPairs outVals pairs 0 ρ
        let ρ₂ := applyPendingLoanWrapsITree childTys absPreResolve nestedPairs ρ₁
        match applyProjLinksNestedITree childTys Ω_rem_afterProjs.abs (A.allOutSlotData.zip outVals) links ρ₂ with
        | some ρ₃ =>
          let ρ₄ := applyChildOutsITree A.absId childVals childTys Ω_rem_afterProjs.abs ρ₃
          LeanDev.ITree.Iris.wpWith MSpecs M Φ_panic (k_shr ρ₄) Φ
        | none => iprop(|={M}=> Φ_panic)) := by
  intro childTys
  unfold applyReorgEndAbsNestedITree
  rw [hback]; dsimp only
  rw [LeanDev.ITree.Iris.wpWith_bind_eq]
  congr 1; funext allOuts
  cases h : applyProjLinksNestedITree childTys Ω_rem_afterProjs.abs
      (A.allOutSlotData.zip (allOuts.take A.allOutSlotData.length)) links
      (applyPendingLoanWrapsITree childTys absPreResolve nestedPairs
        (bindEndAbsPairs (allOuts.take A.allOutSlotData.length) pairs 0 ρ)) with
  | none => simp only [LeanDev.ITree.Iris.wpWith_panic]
  | some ρ₃ => rfl

theorem wpWith_applyReorgSplitPendingMutITree {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : LeanDev.ITree.Effect} {R_eff : Type}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole} {pipeId absId : AbsId} {idx : Nat}
    {A_pipe A_outer A_outer' : RegionAbs}
    {ℓ ℓ_b : Loan} {τ_in : Ty} {v_gb : Val} {R_reg : List RegionVar}
    {pre_p suf_p : List AbsProj} (k : ContITree E R_eff) (ρ : SemEnv E)
    {m_v : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal} {dv_v : DataVal}
    {backOuter backPipe : BackClosure E}
    (hf : holeToITreeState Ω h_borrow = some m_v)
    (hfρ : m_v ρ = LeanDev.ITree.ITree.ret dv_v)
    (hroot : h_loan.root = .abs absId idx)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ_b v_gb))
    (hpipe : Ω.findAbs? pipeId = some A_pipe)
    (houter : Ω.findAbs? absId = some A_outer)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTy R_reg v_gb τ_in).1 = some Ω₂)
    (houter' : Ω₂.findAbs? absId = some A_outer')
    (hback_outer : ρ.getBack absId = some backOuter)
    (hback_pipe : ρ.getBack pipeId = some backPipe)
    (Φ : R_eff → IProp GF) :
    let childTys := Ω.childTysOf
    let v_outer := (splitPendingByTy R_reg v_gb τ_in).1
    let pipe_vals := (splitPendingByTy R_reg v_gb τ_in).2.1
    let pipe_projs := (splitPendingByTy R_reg v_gb τ_in).2.2
    let A_pipe' : RegionAbs :=
      { A_pipe with vals := A_pipe.vals ++ pipe_vals, projs := pre_p ++ suf_p ++ pipe_projs }
    let backOuter' : BackClosure E := fun remVals =>
      let remTable := (A_outer'.allInSlotData childTys).zip remVals
      let dv_loan := outerMergeLoansVal remTable v_outer dv_v
      let fullTable := ((SlotKey.loan ℓ, eraseTyData τ_in), dv_loan) :: remTable
      let fullArgs := (A_outer.allInSlotData childTys).map (lookupSlotDataVal fullTable)
      backOuter (fullArgs ++ remVals.drop (A_outer'.allInSlotData childTys).length)
    let backPipe' : BackClosure E := fun pipeInVals =>
      LeanDev.ITree.ITree.bind (backPipe pipeInVals) fun pipeOutVals =>
        let oldOutTable := A_pipe.allOutSlotData.zip pipeOutVals
        let dv_pending := match giveBackDataTy? R_reg τ_in with
          | some dty => lookupSlotDataVal oldOutTable (.pending ℓ R_reg, dty)
          | none => .lit .unit
        let extraOut := pipeResolvedOutTable R_reg dv_pending v_gb τ_in
        .ret (A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) ++
          pipeOutVals.drop A_pipe.allOutSlotData.length)
    LeanDev.ITree.Iris.wpWith MSpecs M Φ_panic
        (applyReorgSplitPendingMutITree Ω h_loan h_borrow pipeId ℓ τ_in R_reg pre_p suf_p k ρ) Φ =
      LeanDev.ITree.Iris.wpWith MSpecs M Φ_panic
        (k ((ρ.setBack absId backOuter').setBack pipeId backPipe')) Φ := by
  intro childTys v_outer pipe_vals pipe_projs A_pipe' backOuter' backPipe'
  unfold applyReorgSplitPendingMutITree
  rw [hf, hroot, hbor, hpipe]; dsimp only
  rw [houter, hupd₁]; dsimp only
  rw [hupd₂]; dsimp only
  rw [houter']; dsimp only
  rw [hback_outer, hback_pipe]; dsimp only
  rw [hfρ, LeanDev.ITree.bind_ret]
  rfl

/-! ### `OwnAbsListNested` & `OwnStateNested` Structural Helpers -/

theorem OwnAbsListNested.focus_abs_n {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs} {A : RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    (hnodup : (abs.map RegionAbs.absId).Nodup) (hmem : A ∈ abs) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf ⊣⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
        (extraOutsOf A.absId) (extraInOf A.absId) ∗
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut
        (abs.filter (fun B => B.absId != A.absId)) extraOutsOf extraInOf := by
  induction abs with
  | nil => cases hmem
  | cons B Bs ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    dsimp only [OwnAbsListNested, BI.bigSepL]
    rcases List.mem_cons.mp hmem with hBA | hmem'
    · subst hBA
      have hflt : (A :: Bs).filter (fun C => C.absId != A.absId) = Bs := by
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact List.filter_eq_self.mpr fun C hC =>
          bne_iff_ne.mpr fun he => hnodup.1 (he ▸ List.mem_map_of_mem hC)
      rw [hflt]; exact .rfl
    · have hne : B.absId ≠ A.absId := fun he => hnodup.1 (he ▸ List.mem_map_of_mem hmem')
      have hflt : (B :: Bs).filter (fun C => C.absId != A.absId) =
          B :: Bs.filter (fun C => C.absId != A.absId) := by
        simp only [List.filter_cons, bne_iff_ne.mpr hne, ↓reduceIte]
      rw [hflt]
      exact (BI.sep_congr_right (ih hnodup.2 hmem')).trans BI.sep_left_comm

theorem OwnAbsListNested.pushAbs_n {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs} {A : RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))} :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut (abs ++ [A])
        extraOutsOf extraInOf ⊣⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf ∗
      OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
        (extraOutsOf A.absId) (extraInOf A.absId) := by
  unfold OwnAbsListNested
  exact (BI.BigSepL.bigSepL_append).trans (BI.sep_congr_right BI.sep_emp)

def HandoffEdgesRetiredWF (retiredId? : Option AbsId) (Ω : State)
    (edges : List (HandoffEdge GF)) : Prop :=
  ∀ e ∈ edges,
    ((∃ P ∈ Ω.abs, P.absId = e.prodId) ∨ retiredId? = some e.prodId) ∧
    (∃ C ∈ Ω.abs, C.absId = e.consId ∧ e.prodId ∈ C.waitsOn)

theorem handoffEdgesRetiredWF_none_iff {Ω : State} {edges : List (HandoffEdge GF)} :
    HandoffEdgesRetiredWF (GF := GF) none Ω edges ↔ HandoffEdgesWF Ω edges := by
  constructor
  · intro h e he
    obtain ⟨hP | hc, hC⟩ := h e he
    · exact ⟨hP, hC⟩
    · cases hc
  · intro h e he
    obtain ⟨hP, hC⟩ := h e he
    exact ⟨.inl hP, hC⟩

def OwnStateNestedOpen (retiredId? : Option AbsId) (edges : List (HandoffEdge GF))
    (γt : LLBC.ThreadId) (M : CoPset)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
    (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed)
    (bMap : LLBCSharp.Var → Option PL.BlockId)
    (ctx : NestedResCtx GF)
    (fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap)
    (fracsAbsReq fracsAbsOut : AbsId → FracMap)
    (f_pool qTargets : FracMap)
    (ls_pool : List LLBCSharp.Loan)
    (L_ext : LLBCSharp.Loan → Option LLBC.Loan)
    (S_ext : ShrCtx)
    (Ω : State) (ρ : SemEnv Eff) : IProp GF :=
  let f_total := FracMap.add f_pool
    (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))
  iprop(
    ⌜((Ω.abs.map RegionAbs.absId).Nodup ∧
      (stateValSymBs Ω).Nodup ∧
      (∀ σ ∈ stateValSymBs Ω, (S_sym σ).isSome = Bool.true) ∧
      (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
      ls_pool.Nodup ∧
      (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
      (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
        f_total ℓ = foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
      (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
        optQpLe (fracsAbsReq A.absId ℓ) (f_total ℓ)) ∧
      (∀ ℓ q, qTargets ℓ = some q →
        Ω.containsBorrowShrRes ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ f_total ℓ = some q) ∧
      (∀ ℓ, (f_total ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
      (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
        ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
      ShrCtxLocalEvalAgree qTargets Ω ρ.vars S ∧
      (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
        Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
      (∀ ℓ us, S_ext ℓ = some us →
        (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us) ∧
      (∀ B ∈ Ω.abs, ctx.childTys B.absId = B.childOutTys) ∧
      (∀ A ∈ Ω.abs,
        (∀ vs, ctx.remAbs A.absId vs ⊢ ctx.remAbs A.absId vs ∗ ctx.remAbs A.absId vs) ∨
        ((Ω.removeAbs A.absId).abs.countP fun C => C.waitsOn.contains A.absId) ≤ 1)) ∧
      HandoffEdgesRetiredWF retiredId? Ω edges⌝ ∗
    ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ∗
    OwnAbsListNested γt M L S S_sym ρ ctx fracsAbsReq fracsAbsOut Ω.abs
      (edgesExtraOuts edges) (edgesExtraIns edges) ∗
    shrTokBag γt L S f_pool ls_pool ∗
    symRawShrBagOf γt S_sym (stateValSymBs Ω))

theorem OwnStateNested.iff_open {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊣⊢
      ∃ edges, OwnStateNestedOpen (GF := GF) none edges γt M L S S_sym uMap bMap ctx
        fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateNested OwnStateNestedOpen
  constructor
  · iintro ⟨%edges, ⟨%hp, %hedges⟩, Hrest⟩
    iexists edges
    isplitl []; · ipureintro; exact ⟨hp, handoffEdgesRetiredWF_none_iff.mpr hedges⟩
    · iexact Hrest
  · iintro ⟨%edges, ⟨%hp, %hedges⟩, Hrest⟩
    iexists edges
    isplitl []; · ipureintro; exact ⟨hp, handoffEdgesRetiredWF_none_iff.mp hedges⟩
    · iexact Hrest

theorem OwnStateNestedOpen.extract_backs {retiredId? : Option AbsId} {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜∀ B ∈ Ω.abs, (ρ.getBack B.absId).isSome = Bool.true⌝ ∗
        OwnStateNestedOpen retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
          fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateNestedOpen
  iintro ⟨⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  have hbacks : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsAbsReq fracsAbsOut Ω.abs
        (edgesExtraOuts edges) (edgesExtraIns edges) ⊢
      ⌜∀ B ∈ Ω.abs, (ρ.getBack B.absId).isSome = Bool.true⌝ ∗
        OwnAbsListNested γt M L S S_sym ρ ctx fracsAbsReq fracsAbsOut Ω.abs
          (edgesExtraOuts edges) (edgesExtraIns edges) := by
    suffices h : ∀ abs : List RegionAbs,
        OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsAbsReq fracsAbsOut abs
          (edgesExtraOuts edges) (edgesExtraIns edges) ⊢
          ⌜∀ B ∈ abs, (ρ.getBack B.absId).isSome = Bool.true⌝ ∗
            OwnAbsListNested γt M L S S_sym ρ ctx fracsAbsReq fracsAbsOut abs
              (edgesExtraOuts edges) (edgesExtraIns edges) from
      h Ω.abs
    intro abs; induction abs with
    | nil =>
      dsimp only [OwnAbsListNested, BI.bigSepL]
      iintro H; isplitl []; · ipureintro; intro _ hm; cases hm
      · iexact H
    | cons B Bs ih =>
      dsimp only [OwnAbsListNested, BI.bigSepL]
      iintro ⟨HB, HBs⟩
      ihave HBs₀ : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsAbsReq fracsAbsOut Bs
          (edgesExtraOuts edges) (edgesExtraIns edges) $$ [HBs]
      · dsimp only [OwnAbsListNested]; iexact HBs
      icases ih $$ HBs₀ with ⟨%hBs, HBs⟩
      irevert HB; dsimp only [OwnAbsEntryNested]
      iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
        ⟨%hlook, %hq, %hdisj, %hexIn⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
      isplitl []
      · ipureintro; intro C hC
        rcases List.mem_cons.mp hC with rfl | hC'
        · simp [hlook]
        · exact hBs C hC'
      isplitr [HBs]
      · isplitl []; · iexact Hag
        iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
        isplitl []; · ipureintro; exact ⟨hlook, hq, hdisj, hexIn⟩
        iframe Hraw Hpsh Hpmut Hres Hinter
      · irevert HBs; dsimp only [OwnAbsListNested, OwnAbsEntryNested]; iintro HBs; iexact HBs
  icases hbacks $$ Habs with ⟨%hb, Habs⟩
  isplitl []; · ipureintro; exact hb
  isplitl []; · ipureintro; exact ⟨hp, hedges⟩
  iframe Henv Habs Hpool Hsb

theorem OwnStateNested.extract_backs_n {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜∀ B ∈ Ω.abs, (ρ.getBack B.absId).isSome = Bool.true⌝ ∗
        OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  iintro Hst
  icases OwnStateNested.iff_open.mp $$ Hst with ⟨%edges, Hst⟩
  icases OwnStateNestedOpen.extract_backs $$ Hst with ⟨%hb, Hst⟩
  isplitl []; · ipureintro; exact hb
  iapply OwnStateNested.iff_open.mpr; iexists edges; iexact Hst

theorem OwnStateNestedOpen.congr_env {retiredId? : Option AbsId} {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ ρ' : SemEnv Eff}
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ'.getVar (.sym σ) = ρ.getVar (.sym σ))
    (hid : ∀ id v, Ω id = some v → v.isBot = Bool.false →
      ρ'.getVar (identKey id) = ρ.getVar (identKey id))
    (hback : ∀ B ∈ Ω.abs, ρ'.getBack B.absId = ρ.getBack B.absId) :
    OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx
        fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNestedOpen retiredId? edges γt M L S S_sym uMap bMap ctx
        fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ' := by
  unfold OwnStateNestedOpen
  iintro ⟨⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
    %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hchildTys, %hremAbs⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov, hpool_res, hshr_e, hshr_a, hqt, hS, ?_,
      hagree.congr_env (fun σ hnf => by simpa [SemEnv.getVar] using (hsym σ hnf).symm), hL_ext, hS_ext,
      hchildTys, hremAbs⟩, hedges⟩
    intro ℓ v_shr hf
    obtain ⟨u_pl, hv_s, hSℓ, hns, hm⟩ := hval ℓ v_shr hf
    exact ⟨u_pl, hv_s, hSℓ, hns, hm.congr_env fun σ hc => by
      simpa [SemEnv.getVar] using (hsym σ (not_freshSym_of_findSharedLoanVal? hf hc)).symm⟩
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id v} hget =>
      OwnIdEntry.congr_env (fun hnb => by simpa [SemEnv.getVar] using hid id v hget hnb) fun σ hcs => by
        simpa [SemEnv.getVar] using (hsym σ (fun hf => hf (Or.inl ⟨id, v, hget, hcs⟩))).symm) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsListNested.congr_env hback) $$ Habs
  · iframe Hpool Hsb

theorem OwnStateNested.congr_env_n {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ ρ' : SemEnv Eff}
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ'.getVar (.sym σ) = ρ.getVar (.sym σ))
    (hid : ∀ id v, Ω id = some v → v.isBot = Bool.false →
      ρ'.getVar (identKey id) = ρ.getVar (identKey id))
    (hback : ∀ B ∈ Ω.abs, ρ'.getBack B.absId = ρ.getBack B.absId) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ' := by
  iintro Hst
  icases OwnStateNested.iff_open.mp $$ Hst with ⟨%edges, Hst⟩
  iapply OwnStateNested.iff_open.mpr; iexists edges
  iapply (OwnStateNestedOpen.congr_env hsym hid hback) $$ Hst

theorem OwnStateNestedOpen.congr_symCtx {retiredId? : Option AbsId} {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff}
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → S_sym' σ = S_sym σ)
    (hproj_sym : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
      S_sym' p.symId = S_sym p.symId := by
      intro A hA p hp hnp
      exact hsym p.symId fun hf => hf (Or.inr ⟨A, hA,
        (Bool.or_eq_true _ _).mpr (Or.inr (List.any_eq_true.mpr ⟨p, hp,
          (AbsProj.containsSym_iff_symId_of_not_pending hnp).mpr rfl⟩))⟩)) :
    OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx
        fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNestedOpen retiredId? edges γt M L S S_sym' uMap bMap ctx
        fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateNestedOpen
  iintro ⟨⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
    %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hchildTys, %hremAbs⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_nd,
      fun σ hmem => by
        rw [hsym σ (fun hf => hf (mem_stateValSymBs_imp_containsSym hmem))]
        exact hsb_some σ hmem,
      fun A hA p hp hnp => by
        rw [hproj_sym A hA p hp hnp]; exact hproj_some A hA p hp hnp,
      hls, hcov, hpool_res, hshr_e, hshr_a, hqt, hS, ?_, hagree, hL_ext, hS_ext,
      hchildTys, hremAbs⟩, hedges⟩
    intro ℓ v_shr hf
    obtain ⟨u_pl, hv_s, hSℓ, hns, hm⟩ := hval ℓ v_shr hf
    exact ⟨u_pl, hv_s, hSℓ, hns,
      hm.congr_symCtx (fun σ hc => (hsym σ (not_freshSym_of_findSharedLoanVal? hf
        (valContainsSym_of_valContainsSymB hc))).symm)⟩
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id v} hget =>
      OwnIdEntry.congr_symCtx fun σ hcs =>
        (hsym σ (fun hf => hf (Or.inl ⟨id, v, hget, hcs⟩))).symm) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsListNested.congr_symCtx fun A hA σ hcs =>
      hsym σ (fun hf => hf (Or.inr ⟨A, hA,
        (Bool.or_eq_true _ _).mpr (Or.inr hcs)⟩))) $$ Habs
  isplitl [Hpool]; · iexact Hpool
  · have hsym_old : ∀ σ ∈ stateValSymBs Ω, S_sym' σ = S_sym σ := fun σ hm =>
      hsym σ (fun hf => hf (mem_stateValSymBs_imp_containsSym hm))
    iapply (symRawShrBagOf_congr_symCtx hsym_old) $$ Hsb

theorem OwnStateNested.congr_symCtx_n {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff}
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → S_sym' σ = S_sym σ)
    (hproj_sym : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
      S_sym' p.symId = S_sym p.symId := by
      intro A hA p hp hnp
      exact hsym p.symId fun hf => hf (Or.inr ⟨A, hA,
        (Bool.or_eq_true _ _).mpr (Or.inr (List.any_eq_true.mpr ⟨p, hp,
          (AbsProj.containsSym_iff_symId_of_not_pending hnp).mpr rfl⟩))⟩)) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym' uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  iintro Hst
  icases OwnStateNested.iff_open.mp $$ Hst with ⟨%edges, Hst⟩
  iapply OwnStateNested.iff_open.mpr; iexists edges
  iapply (OwnStateNestedOpen.congr_symCtx hsym hproj_sym) $$ Hst

theorem OwnStateNestedOpen.weaken_L_ext {retiredId? : Option AbsId} {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx
        fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNestedOpen retiredId? edges γt M L S S_sym uMap bMap ctx
        fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool qTargets ls_pool (fun _ => none) S_ext Ω ρ := by
  unfold OwnStateNestedOpen
  iintro ⟨⟨⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7, %h8, %h9, %h10, %h11, %h12, %h13, _, %h15, %h16, %h17⟩, %hedges⟩,
    Henv, Habs, Hpool, Hsb⟩
  isplitl []; · ipureintro; exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, (fun _ _ h => by cases h), h15, h16, h17⟩, hedges⟩
  iframe Henv Habs Hpool Hsb

theorem OwnStateNested.weaken_L_ext {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool (fun _ => none) S_ext Ω ρ := by
  iintro Hst
  icases OwnStateNested.iff_open.mp $$ Hst with ⟨%edges, Hst⟩
  iapply OwnStateNested.iff_open.mpr; iexists edges
  iapply OwnStateNestedOpen.weaken_L_ext $$ Hst

theorem OwnStateNestedOpen.restore_L_ext {retiredId? : Option AbsId} {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff}
    (hL_ext : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) :
    OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx
        fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool qTargets ls_pool (fun _ => none) S_ext Ω ρ ⊢
      OwnStateNestedOpen retiredId? edges γt M L S S_sym uMap bMap ctx
        fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateNestedOpen
  iintro ⟨⟨⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7, %h8, %h9, %h10, %h11, %h12, %h13, _, %h15, %h16, %h17⟩, %hedges⟩,
    Henv, Habs, Hpool, Hsb⟩
  isplitl []; · ipureintro; exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hL_ext, h15, h16, h17⟩, hedges⟩
  iframe Henv Habs Hpool Hsb

theorem OwnStateNested.restore_L_ext {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff}
    (hL_ext : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool (fun _ => none) S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  iintro Hst
  icases OwnStateNested.iff_open.mp $$ Hst with ⟨%edges, Hst⟩
  iapply OwnStateNested.iff_open.mpr; iexists edges
  iapply (OwnStateNestedOpen.restore_L_ext hL_ext) $$ Hst

private theorem countP_filter_filter_le {α : Type _} (p q r : α → Bool) :
    ∀ xs : List α, ((xs.filter q).filter r).countP p ≤ (xs.filter r).countP p
  | [] => Nat.le_refl _
  | x :: xs => by
    have ih := countP_filter_filter_le p q r xs
    rw [List.filter_cons, List.filter_cons]
    by_cases hq : q x = Bool.true <;> by_cases hr : r x = Bool.true
    · simp only [hq, hr, ↓reduceIte, List.filter_cons, List.countP_cons]; split <;> omega
    · simp only [hq, hr, Bool.false_eq_true, ↓reduceIte, List.filter_cons]; exact ih
    · simp only [hq, hr, Bool.false_eq_true, ↓reduceIte, List.countP_cons]; split <;> omega
    · simp only [hq, hr, Bool.false_eq_true, ↓reduceIte]; exact ih

theorem OwnStateNested.removeAbs_sym_n {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {A : RegionAbs}
    (hmem : A ∈ Ω.abs) (hwaits : A.waitsOn = [])
    (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(
        OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsAbsReq A.absId) (fracsAbsOut A.absId) A ∗
        symRawShrBagOf γt S_sym (A.vals.flatMap valAllSymBs) ∗
        shrTokBag γt L S f_pool ls_pool ∗
        (∀ f_pool' ls_pool',
          ⌜let Ω' := Ω.removeAbs A.absId
           let f_total' := FracMap.add f_pool'
             (FracMap.add (foldEnvFrac Ω'.env fracsEnv) (foldAbsFrac Ω'.abs fracsAbsOut))
           ls_pool'.Nodup ∧
           (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool') ∧
           (∀ ℓ, Ω'.containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
           (∀ ℓ, (∃ id v, Ω' id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
             f_total' ℓ = foldEnvFrac Ω'.env loanFracsEnv ℓ) ∧
           (∀ ℓ, ∀ B ∈ Ω'.abs, B.containsLoanShr ℓ = Bool.true →
             optQpLe (fracsAbsReq B.absId ℓ) (f_total' ℓ)) ∧
           (∀ ℓ q, qTargets ℓ = some q →
             Ω'.containsBorrowShrRes ℓ ∧ ¬ Ω'.containsLoanShr ℓ ∧ f_total' ℓ = some q) ∧
           (∀ ℓ, (f_total' ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
           (∀ ℓ v_shr, Ω'.findSharedLoanVal? ℓ = some v_shr →
             ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
               ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
           ShrCtxLocalEvalAgree qTargets Ω' ρ.vars S ∧
           (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω'.containsLoan ℓ)⌝ -∗
          shrTokBag γt L S f_pool' ls_pool' -∗
          OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool' qTargets ls_pool' L_ext S_ext (Ω.removeAbs A.absId) ρ)) := by
  unfold OwnStateNested
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext,
    %hchildTys, %hremAbs⟩, %hedges⟩,
    Henv, Habs, Hpool, Hsb⟩
  have hno_out_A : edgesExtraOuts edges A.absId = [] := by
    dsimp only [edgesExtraOuts]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he hc
    obtain ⟨_, ⟨C, _, _, hmemW⟩⟩ := hedges e he
    rw [beq_iff_eq.mp hc] at hmemW
    exact hnoWaiter C ‹_› hmemW
  have hno_in_A : edgesExtraIns edges A.absId = [] :=
    edgesExtraIns_nil_of_waitsOn_nil hedges hnd hmem hwaits
  icases (OwnAbsListNested.focus_abs_n hnd hmem).mp $$ Habs with ⟨HA, Habs_rem⟩
  rw [hno_out_A, hno_in_A]
  have hsb_perm : (stateValSymBs Ω).Perm
      ((A.vals.flatMap valAllSymBs) ++ stateValSymBs (Ω.removeAbs A.absId)) := by
    dsimp only [LLBCSharp.State.removeAbs, stateValSymBs]
    exact (List.Perm.append_left _ (absValSymBs_removeAbs hmem hnd)).trans
      (List.perm_append_comm_assoc _ _ _)
  icases (symRawShrBagOf_perm hsb_perm |>.trans (symRawShrBagOf_append _ _)).mp $$ Hsb with
    ⟨Hsb_A, Hsb_rem⟩
  isplitl [HA]; · iexact HA
  isplitl [Hsb_A]; · iexact Hsb_A
  isplitl [Hpool]; · iexact Hpool
  iintro %f_pool' %ls_pool'
    ⟨%hls', %hcov', %hpool_res', %he', %ha', %hqt', %hS', %hval', %hagree', %hL_ext_rem⟩ Hpool'
  have hnd' : ((Ω.removeAbs A.absId).abs.map RegionAbs.absId).Nodup :=
    hnd.sublist ((List.filter_sublist).map _)
  have hsb_nd' : (stateValSymBs (Ω.removeAbs A.absId)).Nodup :=
    (List.nodup_append.mp (hsb_perm.nodup_iff.mp hsb_nd)).2.1
  have hsb_some' : ∀ σ ∈ stateValSymBs (Ω.removeAbs A.absId), (S_sym σ).isSome = Bool.true :=
    fun σ hm => hsb_some σ (hsb_perm.symm.subset (List.mem_append_right _ hm))
  have hproj_some' : ∀ B ∈ (Ω.removeAbs A.absId).abs, ∀ p ∈ B.projs,
      p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) :=
    fun B hB p hp hnp => hproj_some B (List.mem_filter.mp hB).1 p hp hnp
  have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      (Ω.removeAbs A.absId).containsLoan ℓ ∧ ¬ (Ω.removeAbs A.absId).containsLoanShr ℓ ∧
      ¬ (Ω.removeAbs A.absId).containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
    intro ℓ ℓ_pl hLe
    obtain ⟨_, hnshr, hnmut, hLeq⟩ := hL_ext ℓ ℓ_pl hLe
    refine ⟨hL_ext_rem ℓ ℓ_pl hLe, fun h => hnshr ?_, fun h => hnmut ?_, hLeq⟩
    · rcases h with ⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩
      · exact Or.inl ⟨id, w, hg, hcw⟩
      · exact Or.inr ⟨B, (List.mem_filter.mp hB).1, hcw⟩
    · rcases h with ⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩
      · exact Or.inl ⟨id, w, hg, hcw⟩
      · exact Or.inr ⟨B, (List.mem_filter.mp hB).1, hcw⟩
  have hedges' : HandoffEdgesWF (Ω.removeAbs A.absId) edges := by
    intro e he
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
    refine ⟨⟨P, List.mem_filter.mpr ⟨hP, bne_iff_ne.mpr fun hPA => ?_⟩, hPid⟩,
      ⟨C, List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr fun hCA => ?_⟩, hCid, hCw⟩⟩
    · have := abs_eq_of_nodup hnd hP hmem hPA; subst this; exact hnoWaiter C hC (hPid ▸ hCw)
    · have := abs_eq_of_nodup hnd hC hmem hCA; subst this; rw [hwaits] at hCw; cases hCw
  have hchildTys' : ∀ B ∈ (Ω.removeAbs A.absId).abs, ctx.childTys B.absId = B.childOutTys :=
    fun B hB => hchildTys B (List.mem_filter.mp hB).1
  have hremAbs' : ∀ A₁ ∈ (Ω.removeAbs A.absId).abs,
      (∀ vs, ctx.remAbs A₁.absId vs ⊢ ctx.remAbs A₁.absId vs ∗ ctx.remAbs A₁.absId vs) ∨
      (((Ω.removeAbs A.absId).removeAbs A₁.absId).abs.countP fun C => C.waitsOn.contains A₁.absId) ≤ 1 := by
    intro A₁ hA₁
    rcases hremAbs A₁ (List.mem_filter.mp hA₁).1 with hdup | hle
    · exact .inl hdup
    · exact .inr (Nat.le_trans (countP_filter_filter_le _ _ _ _) hle)
  iexists edges
  isplitl []
  · ipureintro
    exact ⟨⟨hnd', hsb_nd', hsb_some', hproj_some', hls', hcov', hpool_res', he', ha', hqt', hS',
      hval', hagree', hL_ext', hS_ext, hchildTys', hremAbs'⟩, hedges'⟩
  dsimp only [LLBCSharp.State.removeAbs]
  iframe Henv Habs_rem Hpool' Hsb_rem

theorem OwnStateNested.removeAbs_nested {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {A : RegionAbs}
    (hmem : A ∈ Ω.abs) (hwaits : A.waitsOn = []) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(∃ edges : List (HandoffEdge GF),
        OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsAbsReq A.absId) (fracsAbsOut A.absId) A
          (edgesExtraOuts edges A.absId) [] ∗
        symRawShrBagOf γt S_sym (A.vals.flatMap valAllSymBs) ∗
        shrTokBag γt L S f_pool ls_pool ∗
        (∀ f_pool' ls_pool',
          ⌜let Ω' := Ω.removeAbs A.absId
           let f_total' := FracMap.add f_pool'
             (FracMap.add (foldEnvFrac Ω'.env fracsEnv) (foldAbsFrac Ω'.abs fracsAbsOut))
           ls_pool'.Nodup ∧
           (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool') ∧
           (∀ ℓ, Ω'.containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
           (∀ ℓ, (∃ id v, Ω' id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
             f_total' ℓ = foldEnvFrac Ω'.env loanFracsEnv ℓ) ∧
           (∀ ℓ, ∀ B ∈ Ω'.abs, B.containsLoanShr ℓ = Bool.true →
             optQpLe (fracsAbsReq B.absId ℓ) (f_total' ℓ)) ∧
           (∀ ℓ q, qTargets ℓ = some q →
             Ω'.containsBorrowShrRes ℓ ∧ ¬ Ω'.containsLoanShr ℓ ∧ f_total' ℓ = some q) ∧
           (∀ ℓ, (f_total' ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
           (∀ ℓ v_shr, Ω'.findSharedLoanVal? ℓ = some v_shr →
             ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
               ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
           ShrCtxLocalEvalAgree qTargets Ω' ρ.vars S ∧
           (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω'.containsLoan ℓ)⌝ -∗
          shrTokBag γt L S f_pool' ls_pool' -∗
          OwnStateNestedOpen (some A.absId) edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
            fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.removeAbs A.absId) ρ)) := by
  unfold OwnStateNested
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext,
    %hchildTys, %hremAbs⟩, %hedges⟩,
    Henv, Habs, Hpool, Hsb⟩
  have hno_in_A : edgesExtraIns edges A.absId = [] :=
    edgesExtraIns_nil_of_waitsOn_nil hedges hnd hmem hwaits
  icases (OwnAbsListNested.focus_abs_n hnd hmem).mp $$ Habs with ⟨HA, Habs_rem⟩
  rw [hno_in_A]
  have hsb_perm : (stateValSymBs Ω).Perm
      ((A.vals.flatMap valAllSymBs) ++ stateValSymBs (Ω.removeAbs A.absId)) := by
    dsimp only [LLBCSharp.State.removeAbs, stateValSymBs]
    exact (List.Perm.append_left _ (absValSymBs_removeAbs hmem hnd)).trans
      (List.perm_append_comm_assoc _ _ _)
  icases (symRawShrBagOf_perm hsb_perm |>.trans (symRawShrBagOf_append _ _)).mp $$ Hsb with
    ⟨Hsb_A, Hsb_rem⟩
  iexists edges
  isplitl [HA]; · iexact HA
  isplitl [Hsb_A]; · iexact Hsb_A
  isplitl [Hpool]; · iexact Hpool
  iintro %f_pool' %ls_pool'
    ⟨%hls', %hcov', %hpool_res', %he', %ha', %hqt', %hS', %hval', %hagree', %hL_ext_rem⟩ Hpool'
  have hnd' : ((Ω.removeAbs A.absId).abs.map RegionAbs.absId).Nodup :=
    hnd.sublist ((List.filter_sublist).map _)
  have hsb_nd' : (stateValSymBs (Ω.removeAbs A.absId)).Nodup :=
    (List.nodup_append.mp (hsb_perm.nodup_iff.mp hsb_nd)).2.1
  have hsb_some' : ∀ σ ∈ stateValSymBs (Ω.removeAbs A.absId), (S_sym σ).isSome = Bool.true :=
    fun σ hm => hsb_some σ (hsb_perm.symm.subset (List.mem_append_right _ hm))
  have hproj_some' : ∀ B ∈ (Ω.removeAbs A.absId).abs, ∀ p ∈ B.projs,
      p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) :=
    fun B hB p hp hnp => hproj_some B (List.mem_filter.mp hB).1 p hp hnp
  have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      (Ω.removeAbs A.absId).containsLoan ℓ ∧ ¬ (Ω.removeAbs A.absId).containsLoanShr ℓ ∧
      ¬ (Ω.removeAbs A.absId).containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
    intro ℓ ℓ_pl hLe
    obtain ⟨_, hnshr, hnmut, hLeq⟩ := hL_ext ℓ ℓ_pl hLe
    refine ⟨hL_ext_rem ℓ ℓ_pl hLe, fun h => hnshr ?_, fun h => hnmut ?_, hLeq⟩
    · rcases h with ⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩
      · exact Or.inl ⟨id, w, hg, hcw⟩
      · exact Or.inr ⟨B, (List.mem_filter.mp hB).1, hcw⟩
    · rcases h with ⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩
      · exact Or.inl ⟨id, w, hg, hcw⟩
      · exact Or.inr ⟨B, (List.mem_filter.mp hB).1, hcw⟩
  have hedges' : HandoffEdgesRetiredWF (GF := GF) (some A.absId) (Ω.removeAbs A.absId) edges := by
    intro e he
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
    refine ⟨?_, ⟨C, List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr fun hCA => ?_⟩, hCid, hCw⟩⟩
    · by_cases hPA : P.absId = A.absId
      · exact .inr (by rw [← hPid, hPA])
      · exact .inl ⟨P, List.mem_filter.mpr ⟨hP, bne_iff_ne.mpr hPA⟩, hPid⟩
    · have := abs_eq_of_nodup hnd hC hmem hCA; subst this; rw [hwaits] at hCw; cases hCw
  have hchildTys' : ∀ B ∈ (Ω.removeAbs A.absId).abs, ctx.childTys B.absId = B.childOutTys :=
    fun B hB => hchildTys B (List.mem_filter.mp hB).1
  have hremAbs' : ∀ A₁ ∈ (Ω.removeAbs A.absId).abs,
      (∀ vs, ctx.remAbs A₁.absId vs ⊢ ctx.remAbs A₁.absId vs ∗ ctx.remAbs A₁.absId vs) ∨
      (((Ω.removeAbs A.absId).removeAbs A₁.absId).abs.countP fun C => C.waitsOn.contains A₁.absId) ≤ 1 := by
    intro A₁ hA₁
    rcases hremAbs A₁ (List.mem_filter.mp hA₁).1 with hdup | hle
    · exact .inl hdup
    · exact .inr (Nat.le_trans (countP_filter_filter_le _ _ _ _) hle)
  dsimp only [OwnStateNestedOpen]
  isplitl []
  · ipureintro
    exact ⟨⟨hnd', hsb_nd', hsb_some', hproj_some', hls', hcov', hpool_res', he', ha', hqt', hS',
      hval', hagree', hL_ext', hS_ext, hchildTys', hremAbs'⟩, hedges'⟩
  dsimp only [LLBCSharp.State.removeAbs]
  iframe Henv Habs_rem Hpool' Hsb_rem

/-! ## Section 2: `OwnStateNested` Insertion & `endAbstractionNested` Infrastructure -/

theorem OwnStateNestedOpen.extract_pure {retiredId? : Option AbsId} {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      let f_total := FracMap.add f_pool
        (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))
      iprop(⌜(Ω.abs.map RegionAbs.absId).Nodup ∧
       (stateValSymBs Ω).Nodup ∧
       (∀ σ ∈ stateValSymBs Ω, (S_sym σ).isSome = Bool.true) ∧
       (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
       ls_pool.Nodup ∧
       (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
       (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
       (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
         f_total ℓ = foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
       (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
         optQpLe (fracsAbsReq A.absId ℓ) (f_total ℓ)) ∧
       (∀ ℓ q, qTargets ℓ = some q →
         Ω.containsBorrowShrRes ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ f_total ℓ = some q) ∧
       (∀ ℓ, (f_total ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
       (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
         ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
           ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
       ShrCtxLocalEvalAgree qTargets Ω ρ.vars S ∧
       (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
         Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
       (∀ ℓ us, S_ext ℓ = some us → (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us) ∧
       (∀ B ∈ Ω.abs, ctx.childTys B.absId = B.childOutTys) ∧
       (∀ A ∈ Ω.abs,
         (∀ vs, ctx.remAbs A.absId vs ⊢ ctx.remAbs A.absId vs ∗ ctx.remAbs A.absId vs) ∨
         ((Ω.removeAbs A.absId).abs.countP fun C => C.waitsOn.contains A.absId) ≤ 1)⌝ ∗
      OwnStateNestedOpen retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ) := by
  unfold OwnStateNestedOpen
  iintro ⟨⟨%hp, %hedges⟩, Hrest⟩
  isplitl []; · ipureintro; exact hp
  isplitl []; · ipureintro; exact ⟨hp, hedges⟩
  · iexact Hrest

theorem OwnStateNested.extract_pure_n {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      let f_total := FracMap.add f_pool
        (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))
      iprop(⌜(Ω.abs.map RegionAbs.absId).Nodup ∧
       (stateValSymBs Ω).Nodup ∧
       (∀ σ ∈ stateValSymBs Ω, (S_sym σ).isSome = Bool.true) ∧
       (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
       ls_pool.Nodup ∧
       (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
       (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
       (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
         f_total ℓ = foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
       (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
         optQpLe (fracsAbsReq A.absId ℓ) (f_total ℓ)) ∧
       (∀ ℓ q, qTargets ℓ = some q →
         Ω.containsBorrowShrRes ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ f_total ℓ = some q) ∧
       (∀ ℓ, (f_total ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
       (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
         ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
           ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
       ShrCtxLocalEvalAgree qTargets Ω ρ.vars S ∧
       (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
         Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
       (∀ ℓ us, S_ext ℓ = some us → (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us) ∧
       (∀ B ∈ Ω.abs, ctx.childTys B.absId = B.childOutTys) ∧
       (∀ A ∈ Ω.abs,
         (∀ vs, ctx.remAbs A.absId vs ⊢ ctx.remAbs A.absId vs ∗ ctx.remAbs A.absId vs) ∨
         ((Ω.removeAbs A.absId).abs.countP fun C => C.waitsOn.contains A.absId) ≤ 1)⌝ ∗
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ) := by
  iintro Hst
  icases OwnStateNested.iff_open.mp $$ Hst with ⟨%edges, Hst⟩
  icases OwnStateNestedOpen.extract_pure $$ Hst with ⟨%hp, Hst⟩
  isplitl []; · ipureintro; exact hp
  iapply OwnStateNested.iff_open.mpr; iexists edges; iexact Hst

private theorem OwnIdEntry.mk_some_loc_nested {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap} {id : LLBCSharp.Ident} {v : Val}
    {v_llbc : LLBC.Val} {hv : DataVal} {loc : LLBC.Iris.RtLoc}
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
      rw [hu]; dsimp only
      iintro Hpt Hvf; iexists v_llbc, hv
      isplitl []; · ipureintro; exact hρ
      iframe Hpt Hvf

theorem OwnStateNestedOpen.insert_id_sym {retiredId? : Option AbsId} {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {uMap uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap bMap' : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_pool' qTargets : FracMap} {ls_pool ls_pool' : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {id : LLBCSharp.Ident} {w : Val} {f_w fl_w : FracMap}
    (hnone : Ω id = none)
    (hsb_nd' : (stateValSymBs (Ω.set id w)).Nodup)
    (hsb_some' : ∀ σ ∈ stateValSymBs (Ω.set id w), (S_sym' σ).isSome = Bool.true)
    (hproj_some' : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hsym_env' : ∀ id' u', Ω id' = some u' → ∀ σ, u'.containsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (hsym_abs' : ∀ A ∈ Ω.abs, ∀ σ, A.containsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (hu_eq : ∀ u', id ≠ .unnamed u' → Ω (.unnamed u') ≠ none → uMap' u' = uMap u')
    (hb_eq : ∀ x', id ≠ .var x' → Ω (.var x') ≠ none → bMap' x' = bMap x')
    (hls' : ls_pool'.Nodup)
    (hcov' : ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool')
    (hpool_res' : ∀ ℓ, (Ω.set id w).containsLoanShr ℓ → optFracIsPos (f_pool' ℓ))
    (hshr_e' : ∀ ℓ, (∃ id' u', (Ω.set id w) id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) →
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ =
      foldEnvFrac (Ω.set id w).env (fun id' => if id' == id then fl_w else loanFracsEnv id') ℓ)
    (hshr_a' : ∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
          (fun id' => if id' == id then f_w else fracsEnv id'))
          (foldAbsFrac Ω.abs fracsAbsOut)) ℓ))
    (hqt' : ∀ ℓ q, qTargets ℓ = some q →
      (Ω.set id w).containsBorrowShrRes ℓ ∧ ¬ (Ω.set id w).containsLoanShr ℓ ∧
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = some q)
    (hS' : ∀ ℓ, (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true →
      (S ℓ).isSome = Bool.true)
    (hval' : ∀ ℓ v_shr, (Ω.set id w).findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym')
    (hagree' : ShrCtxLocalEvalAgree qTargets (Ω.set id w) ρ.vars S)
    (hL_ext_w : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false) :
    OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (shrTokBag γt L S f_pool ls_pool -∗ |={M}=> shrTokBag γt L S f_pool' ls_pool') -∗
      symRawShrBagOf γt S_sym' (valAllSymBs w) -∗
      OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap'
        (fun id' => if id' == id then f_w else fracsEnv id')
        (fun id' => if id' == id then fl_w else loanFracsEnv id') id w -∗
      |={M}=> OwnStateNestedOpen retiredId? edges γt M L S S_sym' uMap' bMap' ctx
        (fun id' => if id' == id then f_w else fracsEnv id')
        (fun id' => if id' == id then fl_w else loanFracsEnv id')
        fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set id w) ρ := by
  unfold OwnStateNestedOpen
  iintro ⟨⟨⟨%hnd, _, _, _, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext, %hchildTys, %hremAbs⟩, %hedges⟩,
    Henv, Habs, Hpool, Hsb⟩
    Hpool_fupd Hsb_w Hw
  have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      (Ω.set id w).containsLoan ℓ ∧ ¬ (Ω.set id w).containsLoanShr ℓ ∧
      ¬ (Ω.set id w).containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
    intro ℓ ℓ_pl hLe
    obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
    obtain ⟨hw_nshr, hw_nmut⟩ := hL_ext_w ℓ ℓ_pl hLe
    refine ⟨?_, ?_, ?_, heqL⟩
    · rcases hcl with ⟨id', u', hg, hc⟩ | hA
      · have hne : id' ≠ id := fun heq => by subst heq; rw [hnone] at hg; cases hg
        exact Or.inl ⟨id', u', by rw [State.set_apply]; simp [hne, hg], hc⟩
      · exact Or.inr hA
    · rintro (⟨id', u', hg, hcs⟩ | hA)
      · rw [State.set_apply] at hg; split at hg
        · cases hg; rw [hw_nshr] at hcs; cases hcs
        · exact hnshr (Or.inl ⟨id', u', hg, hcs⟩)
      · exact hnshr (Or.inr hA)
    · rintro (⟨id', u', hg, hcm⟩ | hA)
      · rw [State.set_apply] at hg; split at hg
        · cases hg; rw [hw_nmut] at hcm; cases hcm
        · exact hnmut (Or.inl ⟨id', u', hg, hcm⟩)
      · exact hnmut (Or.inr hA)
  ihave Hp' := Hpool_fupd $$ Hpool
  imod Hp' with Hpool'
  imodintro
  isplitl []
  · ipureintro
    exact ⟨⟨hnd, hsb_nd', hsb_some', hproj_some', hls', hcov', hpool_res', hshr_e', hshr_a',
      hqt', hS', hval', hagree', hL_ext', hS_ext, hchildTys, hremAbs⟩, hedges⟩
  dsimp only [State.set]
  isplitl [Henv Hw]
  · iapply (BI.BigSepM.bigSepM_insert (M := StateF) hnone).2
    isplitl [Hw]; · iexact Hw
    · have hmono : ∀ {id' u'},
          Iris.Std.PartialMap.get? (M := StateF) Ω.env id' = some u' →
          OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
          OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap'
            (fun id' => if id' == id then f_w else fracsEnv id')
            (fun id' => if id' == id then fl_w else loanFracsEnv id') id' u' := by
        intro id' u' hget'
        have hget'_s : Ω id' = some u' := hget'
        have hne : id' ≠ id := fun heq => by subst heq; rw [hnone] at hget'_s; cases hget'_s
        have hbe : (id' == id) = Bool.false := beq_false_of_ne hne
        have hsym_id : ∀ σ, u'.containsSym σ = Bool.true → S_sym' σ = S_sym σ :=
          hsym_env' id' u' hget'_s
        have h1 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry γt L S S_sym' ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' :=
          OwnIdEntry.congr_symCtx fun σ hc => (hsym_id σ hc).symm
        have h2 : OwnIdEntry (GF := GF) γt L S S_sym' ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap' fracsEnv loanFracsEnv id' u' := by
          cases id' with
          | unnamed u'' =>
            exact OwnIdEntry.congr_uMap (fun _ hu => by cases hu; exact hu_eq u'' hne.symm (by simp [hget'_s]))
          | var x'' =>
            exact OwnIdEntry.congr_bMap (fun _ hx => by cases hx; exact hb_eq x'' hne.symm (by simp [hget'_s]))
        have h3 : OwnIdEntry (GF := GF) γt L S S_sym' ρ.vars uMap' bMap' fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap'
              (fun id'' => if id'' == id then f_w else fracsEnv id'')
              (fun id'' => if id'' == id then fl_w else loanFracsEnv id'') id' u' :=
          OwnIdEntry.congr_frac (by simp [hbe]) (by simp [hbe])
        exact h1.trans (h2.trans h3)
      iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) @hmono) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsListNested.congr_symCtx fun A hA σ hc =>
      hsym_abs' A hA σ (by simp only [RegionAbs.containsSym, hc, Bool.or_true])) $$ Habs
  isplitl [Hpool']; · iexact Hpool'
  · have hperm : (stateValSymBs (State.mk (Iris.Std.PartialMap.insert Ω.env id w) Ω.abs)).Perm
        (valAllSymBs w ++ stateValSymBs Ω) := by
      dsimp only [stateValSymBs]
      rw [← List.append_assoc]
      exact List.Perm.append_right _ (stateEnvSymBs_insert (v := w) hnone)
    iapply (symRawShrBagOf_perm hperm.symm)
    iapply (symRawShrBagOf_append (valAllSymBs w) (stateValSymBs Ω)).2
    isplitl [Hsb_w]; · iexact Hsb_w
    · have hsym_old : ∀ σ ∈ stateValSymBs Ω, S_sym' σ = S_sym σ := fun σ hm => by
        rcases mem_stateValSymBs_iff.mp hm with ⟨id', u', hg', hcb⟩ | ⟨B, hB, u', hu', hcb⟩
        · exact hsym_env' id' u' hg' σ (valContainsSym_of_valContainsSymB hcb)
        · exact hsym_abs' B hB σ (by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨u', hu', valContainsSym_of_valContainsSymB hcb⟩)
      iapply (symRawShrBagOf_congr_symCtx hsym_old) $$ Hsb

theorem OwnStateNested.insert_id_sym_n {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {uMap uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap bMap' : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_pool' qTargets : FracMap} {ls_pool ls_pool' : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {id : LLBCSharp.Ident} {w : Val} {f_w fl_w : FracMap}
    (hnone : Ω id = none)
    (hsb_nd' : (stateValSymBs (Ω.set id w)).Nodup)
    (hsb_some' : ∀ σ ∈ stateValSymBs (Ω.set id w), (S_sym' σ).isSome = Bool.true)
    (hproj_some' : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hsym_env' : ∀ id' u', Ω id' = some u' → ∀ σ, u'.containsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (hsym_abs' : ∀ A ∈ Ω.abs, ∀ σ, A.containsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (hu_eq : ∀ u', id ≠ .unnamed u' → Ω (.unnamed u') ≠ none → uMap' u' = uMap u')
    (hb_eq : ∀ x', id ≠ .var x' → Ω (.var x') ≠ none → bMap' x' = bMap x')
    (hls' : ls_pool'.Nodup)
    (hcov' : ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool')
    (hpool_res' : ∀ ℓ, (Ω.set id w).containsLoanShr ℓ → optFracIsPos (f_pool' ℓ))
    (hshr_e' : ∀ ℓ, (∃ id' u', (Ω.set id w) id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) →
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ =
      foldEnvFrac (Ω.set id w).env (fun id' => if id' == id then fl_w else loanFracsEnv id') ℓ)
    (hshr_a' : ∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
          (fun id' => if id' == id then f_w else fracsEnv id'))
          (foldAbsFrac Ω.abs fracsAbsOut)) ℓ))
    (hqt' : ∀ ℓ q, qTargets ℓ = some q →
      (Ω.set id w).containsBorrowShrRes ℓ ∧ ¬ (Ω.set id w).containsLoanShr ℓ ∧
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = some q)
    (hS' : ∀ ℓ, (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true →
      (S ℓ).isSome = Bool.true)
    (hval' : ∀ ℓ v_shr, (Ω.set id w).findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym')
    (hagree' : ShrCtxLocalEvalAgree qTargets (Ω.set id w) ρ.vars S)
    (hL_ext_w : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (shrTokBag γt L S f_pool ls_pool -∗ |={M}=> shrTokBag γt L S f_pool' ls_pool') -∗
      symRawShrBagOf γt S_sym' (valAllSymBs w) -∗
      OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap'
        (fun id' => if id' == id then f_w else fracsEnv id')
        (fun id' => if id' == id then fl_w else loanFracsEnv id') id w -∗
      |={M}=> OwnStateNested γt M L S S_sym' uMap' bMap' ctx
        (fun id' => if id' == id then f_w else fracsEnv id')
        (fun id' => if id' == id then fl_w else loanFracsEnv id')
        fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set id w) ρ := by
  iintro Hst Hpool Hsb Hw
  icases OwnStateNested.iff_open.mp $$ Hst with ⟨%edges, Hst⟩
  ihave Hres := OwnStateNestedOpen.insert_id_sym (retiredId? := none) (edges := edges)
    hnone hsb_nd' hsb_some' hproj_some' hsym_env' hsym_abs' hu_eq hb_eq hls' hcov' hpool_res'
    hshr_e' hshr_a' hqt' hS' hval' hagree' hL_ext_w $$ Hst Hpool Hsb Hw
  imod Hres with Hres
  imodintro
  iapply OwnStateNested.iff_open.mpr; iexists edges; iexact Hres

private theorem foldEnvFrac_set_of_none_nested {Ω : State} (fracs : LLBCSharp.Ident → FracMap)
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val} (f_v : FracMap)
    (hnone : Ω id = none) :
    foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω.env id v)
        (fun id' => if id' == id then f_v else fracs id') =
      FracMap.add f_v (foldEnvFrac Ω.env fracs) := by
  have hnone' : Iris.Std.PartialMap.get? (M := StateF) Ω.env id = none := hnone
  rw [foldEnvFrac_insert _ hnone']
  simp only [beq_self_eq_true, ↓reduceIte]
  congr 1
  refine foldEnvFrac_congr fun id' u' hg => ?_
  have hne : id' ≠ id := fun he => by rw [he, hnone'] at hg; cases hg
  simp [hne]

private theorem OwnValLoanFrac.of_optShrTok_nested {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} {S_sym : SymCtx}
    {ℓ : Loan} (τ : Ty) {q : PosFrac} {hv : DataVal}
    (hS : ∃ u_pl, S ℓ = some (u_pl, hv)) :
    optShrTok (GF := GF) γt L S ℓ (some q.toShrFrac) ⊢
      OwnValLoanFrac γt L S ρ (FracMap.single ℓ q.toShrFrac) FracMap.empty
        (.borrowShr ℓ τ) (.borrowShr (L ℓ)) hv S_sym := by
  dsimp only [optShrTok, OwnValLoanFrac]
  iintro ⟨%a_pl, %u_pl, %hv_s, %hSℓ, Hshr, #Haddr⟩
  rcases hS with ⟨u_pl', hS'⟩
  have heq : hv = hv_s := by rw [hS'] at hSℓ; exact (Prod.mk.inj (Option.some.inj hSℓ)).2
  subst heq
  iexists q, a_pl, u_pl, hv; iframe Hshr Haddr; ipureintro; exact ⟨rfl, hSℓ, rfl, rfl, rfl⟩

theorem OwnStateNestedOpen.insert_shr_borrow {retiredId? : Option AbsId} {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {u₀ : Unnamed} {ℓ₀ : Loan} {τ₀ : Ty} {hv : DataVal}
    (hu : Ω.UniqueLoanShr) (hnone : Ω (.unnamed u₀) = none)
    (hρ : ρ.vars.lookup? (.anon u₀) = some hv) (hS_hv : ∃ u_pl, S ℓ₀ = some (u_pl, hv))
    (hf_pool_ℓ₀ : optFracIsPos (f_pool ℓ₀)) :
    OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx
        fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ∃ uMap' fracsEnv' loanFracsEnv' f_pool' ls_pool',
        ⌜∀ ℓ', optFracIsPos (f_pool ℓ') → optFracIsPos (f_pool' ℓ')⌝ ∗
        OwnStateNestedOpen retiredId? edges γt M L S S_sym uMap' bMap ctx
          fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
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
    rw [foldEnvFrac_set_of_none_nested fracsEnv (FracMap.single ℓ₀ q₀.half.toShrFrac) hnone,
      ← FracMap.add_assoc f_pool' (FracMap.single ℓ₀ q₀.half.toShrFrac), hadd_half]
  have hfle : foldEnvFrac (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).env loanFracsEnv' =
      foldEnvFrac Ω.env loanFracsEnv := by
    change foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω.env (.unnamed u₀) (.borrowShr ℓ₀ τ₀)) loanFracsEnv' = _
    rw [foldEnvFrac_set_of_none_nested loanFracsEnv FracMap.empty hnone, FracMap.empty_add]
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
  unfold OwnStateNestedOpen
  iintro ⟨⟨⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
    %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hchildTys, %hremAbs⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  have hsb_perm : (stateValSymBs (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀))).Perm (stateValSymBs Ω) := by
    dsimp only [State.set, stateValSymBs]
    have h1 := stateEnvSymBs_insert (v := Val.borrowShr ℓ₀ τ₀) hnone
    rw [show valAllSymBs (.borrowShr ℓ₀ τ₀) = [] from rfl, List.nil_append] at h1
    exact List.Perm.append_right _ h1
  have hsb_nd' : (stateValSymBs (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀))).Nodup :=
    hsb_perm.nodup_iff.mpr hsb_nd
  have hsb_dom' : ∀ σ ∈ stateValSymBs (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)),
      (S_sym σ).isSome = Bool.true :=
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
    refine ⟨⟨hnd, hsb_nd', hsb_dom', hproj_dom, hls, fun ℓ' hs => hcov ℓ' (hisSome ℓ' ▸ hs),
      fun ℓ hc => hisPos ℓ (hpool_res ℓ (hcls_imp ℓ hc)),
      fun ℓ h => ?_, fun ℓ B hB hcB => ?_,
      fun ℓ q hq => ?_, fun ℓ hs => ?_, fun ℓ v_shr hf => ?_,
      hagree', fun ℓ ℓ_pl hLe => ?_, hS_ext, hchildTys, hremAbs⟩, hedges⟩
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
      · iapply (OwnValLoanFrac.of_optShrTok_nested τ₀ hS_hv) $$ H₂
    · iapply (BI.BigSepM.bigSepM_mono fun {id' u'} hget' => ?_) $$ Henv
      have hget'_s : Ω id' = some u' := hget'
      have hne' : Ident.unnamed u₀ ≠ id' := fun heq => by rw [← heq, hnone] at hget'_s; cases hget'_s
      exact ((OwnIdEntry.congr_uMap (uMap' := uMap') fun u heq => by
          subst heq; simp [uMap', mt (fun (he : u = u₀) => congrArg Ident.unnamed he.symm) hne']).trans
        (OwnIdEntry.congr_frac (by simp [fracsEnv', hne'.symm]) (by simp [loanFracsEnv', hne'.symm])))
  · isplitl [Habs]; · iexact Habs
    isplitl [Hbag']; · iexact Hbag'
    · dsimp only [State.set] at hsb_perm ⊢; iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb

theorem OwnStateNested.insert_shr_borrow_n {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {u₀ : Unnamed} {ℓ₀ : Loan} {τ₀ : Ty} {hv : DataVal}
    (hu : Ω.UniqueLoanShr) (hnone : Ω (.unnamed u₀) = none)
    (hρ : ρ.vars.lookup? (.anon u₀) = some hv) (hS_hv : ∃ u_pl, S ℓ₀ = some (u_pl, hv))
    (hf_pool_ℓ₀ : optFracIsPos (f_pool ℓ₀)) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ∃ uMap' fracsEnv' loanFracsEnv' f_pool' ls_pool',
        ⌜∀ ℓ', optFracIsPos (f_pool ℓ') → optFracIsPos (f_pool' ℓ')⌝ ∗
        OwnStateNested γt M L S S_sym uMap' bMap ctx fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
          f_pool' qTargets ls_pool' L_ext S_ext (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)) ρ := by
  iintro Hst
  icases OwnStateNested.iff_open.mp $$ Hst with ⟨%edges, Hst⟩
  icases OwnStateNestedOpen.insert_shr_borrow hu hnone hρ hS_hv hf_pool_ℓ₀ $$ Hst with
    ⟨%uMap', %fracsEnv', %loanFracsEnv', %f_pool', %ls_pool', %hisPos, Hst⟩
  iexists uMap', fracsEnv', loanFracsEnv', f_pool', ls_pool'
  isplitl []; · ipureintro; exact hisPos
  iapply OwnStateNested.iff_open.mpr; iexists edges; iexact Hst

private theorem OwnIdEntry.open_raw_nested {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap} {id : LLBCSharp.Ident} {v : Val} :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v ⊢
      ∃ v_llbc hv loc?,
        ⌜loc? = idRtLoc? uMap bMap id ∧
         (∀ x, id = .var x → ∃ bi, loc? = some (.block bi) ∧ bMap x = some bi) ∧
         (v.isBot = Bool.false → ρ.lookup? (identKey id) = some hv) ∧
         (loc? = none → valHasNoBorrowMutAndLoans v = Bool.true)⌝ ∗
        optPointsToLoc γt loc? v_llbc ∗
        OwnValLoanFrac γt L S ρ (fracs id) (loanFracs id) v v_llbc hv S_sym ∗
        (∀ (L' : Loan → LLBC.Loan) (S' : ShrCtx) (ρ' : DataEnv) v' v_llbc' hv' f' fl',
          ⌜(loc? = none → valHasNoBorrowMutAndLoans v' = Bool.true) ∧
           (v'.isBot = Bool.false → ρ'.lookup? (identKey id) = some hv')⌝ -∗
          optPointsToLoc γt loc? v_llbc' -∗
          OwnValLoanFrac γt L' S' ρ' f' fl' v' v_llbc' hv' S_sym -∗
          OwnIdEntry γt L' S' S_sym ρ' uMap bMap
            (fun id' => if id' == id then f' else fracs id')
            (fun id' => if id' == id then fl' else loanFracs id') id v') := by
  cases id with
  | var x =>
    dsimp only [OwnIdEntry, OwnVarEntry, LLBC.Iris.pointsToVar]
    iintro ⟨%bi, %v_llbc, %hv, ⟨%hb, %hρ⟩, Hpt, Hvf⟩
    iexists v_llbc, hv, (some (.block bi))
    isplitl []
    · ipureintro
      refine ⟨by simp [idRtLoc?, hb], fun _ h => by cases h; exact ⟨bi, rfl, hb⟩,
        hρ, fun h => by cases h⟩
    dsimp only [optPointsToLoc]
    iframe Hpt Hvf
    iintro %L' %S' %ρ' %v' %v_llbc' %hv' %f' %fl' ⟨_, %hρ'⟩ Hpt' Hvf'
    simp only [beq_self_eq_true, ↓reduceIte]
    iexists bi, v_llbc', hv'
    isplitl []; · ipureintro; exact ⟨hb, hρ'⟩
    iframe Hpt' Hvf'
  | unnamed u =>
    dsimp only [OwnIdEntry, OwnAnonEntry]
    cases hu : uMap u with
    | none =>
      iintro ⟨%v_llbc, %hv, ⟨%hno, %hρ⟩, Hvf⟩
      iexists v_llbc, hv, none
      isplitl []
      · ipureintro
        exact ⟨by simp [idRtLoc?, hu], (fun _ h => by cases h), hρ, (fun _ => hno)⟩
      dsimp only [optPointsToLoc]
      isplitl []; · ipureintro; trivial
      iframe Hvf
      iintro %L' %S' %ρ' %v' %v_llbc' %hv' %f' %fl' ⟨%hno', %hρ'⟩ _ Hvf'
      simp only [beq_self_eq_true, ↓reduceIte]
      iexists v_llbc', hv'
      isplitl []; · ipureintro; exact ⟨hno' rfl, hρ'⟩
      iexact Hvf'
    | some u_pl =>
      dsimp only [LLBC.Iris.pointsToAnon]
      iintro ⟨%v_llbc, %hv, %hρ, Hpt, Hvf⟩
      iexists v_llbc, hv, (some (.anon u_pl))
      isplitl []
      · ipureintro
        exact ⟨by simp [idRtLoc?, hu], (fun _ h => by cases h), hρ, (fun h => by cases h)⟩
      dsimp only [optPointsToLoc]
      iframe Hpt Hvf
      iintro %L' %S' %ρ' %v' %v_llbc' %hv' %f' %fl' ⟨_, %hρ'⟩ Hpt' Hvf'
      simp only [beq_self_eq_true, ↓reduceIte]
      iexists v_llbc', hv'
      isplitl []; · ipureintro; exact hρ'
      iframe Hpt' Hvf'

private theorem OwnValLoanFrac.lookup_update_acc_same_nested {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {f_bor f_loan : FracMap}
    {v u : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} {S_sym : SymCtx}
    (hlook : v.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      ∃ u_llbc hu fb_u fb_ctx fl_u fl_ctx,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          dataValLookup? hv vh = some hu ∧
          f_bor = FracMap.add fb_u fb_ctx ∧
          f_loan = FracMap.add fl_u fl_ctx ∧
          (∀ ℓ, (fl_ctx ℓ).isSome = Bool.true → u.countLoanShr ℓ < v.countLoanShr ℓ)⌝ ∗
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
    ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, %hp, Hu, Hclose⟩
  iexists u_llbc, hu, fb_u, fb_ctx, fl_u, fl_ctx
  isplitl []; · ipureintro; exact hp
  iframe Hu
  iintro %w %w_llbc %hw %fb_w %fl_w %v' %hupd Hw
  iapply Hclose $$ %L %S %ρ %w %w_llbc %hw %fb_w %fl_w %v' [] Hw
  ipureintro; exact ⟨hupd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem OwnStateNestedOpen.insert_mut_borrow_sym {retiredId? : Option AbsId}
    {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {u₀ : Unnamed} {ℓ₀ : Loan} {σ₀ : SymId} {τ₀ : Ty}
    {v_llbc : LLBC.Val} {hv : DataVal}
    (hu : Ω.UniqueLoanShr) (hnone : Ω (.unnamed u₀) = none)
    (hρ_u : ρ.vars.lookup? (.anon u₀) = some hv)
    (hρ_σ : ρ.vars.lookup? (.sym σ₀) = some hv)
    (hplain : OwnPlainValTy τ₀ v_llbc hv)
    (hsz : v_llbc.sizeof = τ₀.sizeof) :
    OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx
        fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      ((L ℓ₀) ↦mut[γt] v_llbc) -∗
      LLBC.Iris.LUpd γt M iprop(∃ uMap',
        ⌜∀ u', u' ≠ u₀ → Ω (.unnamed u') ≠ none → uMap' u' = uMap u'⌝ ∗
        OwnStateNestedOpen retiredId? edges γt M L S S_sym uMap' bMap ctx
          (fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id')
          (fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id')
          fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext
          (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))) ρ) := by
  iintro Hst Hmut
  icases OwnStateNestedOpen.extract_pure $$ Hst with
    ⟨⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Hst⟩
  irevert Hmut; dsimp only [LLBC.Iris.mutLoanTok]
  iintro ⟨%a', #Haddr, Hcells⟩
  ihave Hno_anon : LLBC.Iris.ownValCellsNoAddr (GF := GF) γt (.borrowMut (L ℓ₀) v_llbc) $$ [Hcells]
  · dsimp only [LLBC.Iris.ownValCellsNoAddr]; iexists a'; iframe Haddr Hcells
  have hisLLBC_bor : (LLBC.Val.borrowMut (L ℓ₀) v_llbc).isLLBC = Bool.true :=
    (SymTyMatchesOwn.of_ownPlainValTy hplain).isLLBC
  ihave Hpack : LLBC.Iris.LUpd γt M (∃ u_pl : LLBC.Unnamed, u_pl ↦anon[γt] .borrowMut (L ℓ₀) v_llbc) $$ [Hno_anon]
  · iapply (LLBC.Iris.LUpd_bupd (LLBC.Iris.llbcThread_pack_anon hisLLBC_bor)) $$ Hno_anon
  iapply LLBC.Iris.LUpd_bind $$ Hpack
  · iintro ⟨%u_pl, Hpt⟩
    let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u₀ then some u_pl else uMap u'
    have hsb_perm : (stateValSymBs (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀)))).Perm
        (stateValSymBs Ω) := by
      dsimp only [State.set, stateValSymBs]
      have h1 := stateEnvSymBs_insert (v := Val.borrowMut ℓ₀ (.sym σ₀ τ₀)) hnone
      rw [show valAllSymBs (.borrowMut ℓ₀ (.sym σ₀ τ₀)) = [] from rfl, List.nil_append] at h1
      exact List.Perm.append_right _ h1
    have hpe : foldEnvFrac (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))).env
        (fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id') =
        foldEnvFrac Ω.env fracsEnv := by
      change foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω.env (.unnamed u₀) _) _ = _
      rw [foldEnvFrac_set_of_none_nested fracsEnv FracMap.empty hnone, FracMap.empty_add]
    have hfle : foldEnvFrac (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))).env
        (fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id') =
        foldEnvFrac Ω.env loanFracsEnv := by
      change foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω.env (.unnamed u₀) _) _ = _
      rw [foldEnvFrac_set_of_none_nested loanFracsEnv FracMap.empty hnone, FracMap.empty_add]
    have hfind_set : ∀ ℓ, (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))).findSharedLoanVal? ℓ =
        Ω.findSharedLoanVal? ℓ := fun ℓ =>
      State.findSharedLoanVal?_eq_of_set_no_loanShr (hu ℓ)
        (fun w hw => by rw [hnone] at hw; cases hw) rfl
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
    iapply LLBC.Iris.fupd_LUpd
    have huMap'_ne : ∀ u', u' ≠ u₀ → Ω (.unnamed u') ≠ none → uMap' u' = uMap u' :=
      fun u' hne _ => by simp [uMap', hne]
    ihave Hres : |={M}=> OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap' bMap ctx
        (fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id')
        (fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id')
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext
        (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))) ρ $$ [Hst Hpt]
    · iapply (OwnStateNestedOpen.insert_id_sym (uMap' := uMap') (bMap' := bMap) (S_sym' := S_sym)
        (f_w := FracMap.empty) (fl_w := FracMap.empty) (f_pool' := f_pool) (ls_pool' := ls_pool)
        hnone (hsb_perm.nodup_iff.mpr hsb_nd) (fun σ hm => hsb_dom σ (hsb_perm.subset hm))
        hproj_dom (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun u' hne _ => by simp [uMap']; intro heq; subst heq; exact False.elim (hne rfl))
        (fun _ _ _ => rfl) hls hcov (fun ℓ hc => hpool_res ℓ (hcls_imp ℓ hc))
        (fun ℓ h => by
          rw [hpe, hfle]; apply hshr_e; rcases h with ⟨id', w', hg', hcw'⟩
          by_cases hid : id' = .unnamed u₀
          · subst hid; rw [State.set_self] at hg'; cases hg'; simp [Val.containsLoanShr] at hcw'
          · rw [State.set_ne _ _ hid] at hg'; exact ⟨id', w', hg', hcw'⟩)
        (fun ℓ B hB hcB => by rw [hpe]; exact hshr_a ℓ B hB hcB)
        (fun ℓ q hq => by
          obtain ⟨hcbr, hnoc, hft_q⟩ := hqt ℓ q hq
          exact ⟨hcbr_mono ℓ hcbr, fun hc => hnoc (hcls_imp ℓ hc), by rw [hpe]; exact hft_q⟩)
        (fun ℓ hs => by rw [hpe] at hs; exact hS ℓ hs)
        (fun ℓ v_shr hf => by rw [hfind_set] at hf; exact hval ℓ v_shr hf)
        (hagree.congr_state (fun ℓ _ _ => hfind_set ℓ) (fun ℓ _ => hfind_set ℓ))
        (fun ℓ _ _ => by simp [Val.containsLoanShr, Val.containsLoanMut])) $$ Hst [] [] [Hpt]
      · iintro Hp; imodintro; iexact Hp
      · dsimp only [valAllSymBs, symRawShrBagOf]; ipureintro; trivial
      · irevert Hpt; dsimp only [LLBC.Iris.pointsToAnon]; iintro Hpt
        iapply (OwnIdEntry.mk_some_loc_nested (γt := γt) (L := L) (S := S) (S_sym := S_sym)
          (uMap := uMap') (bMap := bMap)
          (fracs := fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id')
          (loanFracs := fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id')
          (id := .unnamed u₀) (v := .borrowMut ℓ₀ (.sym σ₀ τ₀))
          (v_llbc := .borrowMut (L ℓ₀) v_llbc) (hv := hv) (loc := .anon u_pl)
          (by simp [idRtLoc?, uMap']) (fun _ => hρ_u)) $$ Hpt
        dsimp only [OwnValLoanFrac]
        simp only [beq_self_eq_true, ↓reduceIte]
        iexists v_llbc
        isplitl []; · ipureintro; exact rfl
        ipureintro; exact ⟨hρ_σ, hplain, hsz, trivial, trivial⟩
    imod Hres with Hres
    imodintro
    iexists uMap'
    isplitl []; · ipureintro; exact huMap'_ne
    iexact Hres

theorem OwnStateNested.insert_mut_borrow_sym_n {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {u₀ : Unnamed} {ℓ₀ : Loan} {σ₀ : SymId} {τ₀ : Ty}
    {v_llbc : LLBC.Val} {hv : DataVal}
    (hu : Ω.UniqueLoanShr) (hnone : Ω (.unnamed u₀) = none)
    (hρ_u : ρ.vars.lookup? (.anon u₀) = some hv)
    (hρ_σ : ρ.vars.lookup? (.sym σ₀) = some hv)
    (hplain : OwnPlainValTy τ₀ v_llbc hv)
    (hsz : v_llbc.sizeof = τ₀.sizeof) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      ((L ℓ₀) ↦mut[γt] v_llbc) -∗
      LLBC.Iris.LUpd γt M iprop(∃ uMap',
        ⌜∀ u', u' ≠ u₀ → Ω (.unnamed u') ≠ none → uMap' u' = uMap u'⌝ ∗
        OwnStateNested γt M L S S_sym uMap' bMap ctx
          (fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id')
          (fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id')
          fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext
          (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))) ρ) := by
  iintro Hst Hmut
  icases OwnStateNested.iff_open.mp $$ Hst with ⟨%edges, Hst⟩
  ihave Hres := OwnStateNestedOpen.insert_mut_borrow_sym (retiredId? := none) (edges := edges)
    hu hnone hρ_u hρ_σ hplain hsz $$ Hst Hmut
  imod Hres with ⟨%uMap', %hne, Hst⟩
  iapply LLBC.Iris.LUpd_intro
  iexists uMap'; isplitl []; · ipureintro; exact hne
  iapply OwnStateNested.iff_open.mpr; iexists edges; iexact Hst

private theorem valFindSharedLoan?_containsSym {u v : Val} {ℓ : Loan} {σ : SymId}
    (hf : u.findSharedLoan? ℓ = some v) (hc : v.containsSym σ = Bool.true) :
    u.containsSym σ = Bool.true := by
  induction u with
  | loanShr ℓ' u₀ ih =>
    dsimp only [Val.findSharedLoan?] at hf
    by_cases heq : ℓ' == ℓ
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hf
      subst hf; exact hc
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hf
      exact ih hf
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases hf₀ : u₀.findSharedLoan? ℓ with
    | some v₀ =>
      rw [hf₀] at hf; cases hf
      simp [Val.containsSym, ih₀ hf₀]
    | none =>
      rw [hf₀] at hf
      simp [Val.containsSym, ih₁ hf]
  | left u₀ _ ih | right u₀ _ ih | borrowMut _ u₀ ih =>
    exact ih hf
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => cases hf

private theorem State.findSharedLoanVal?_containsSym {Ω : State} {ℓ : Loan} {v : Val} {σ : SymId}
    (hu : Ω.UniqueLoanShr)
    (hf : Ω.findSharedLoanVal? ℓ = some v) (hc : v.containsSym σ = Bool.true) :
    Ω.containsSym σ := by
  rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ)).mp hf with
    ⟨id, u, hget, hfind⟩ | ⟨A, hA, u, hu_mem, hfind⟩
  · exact .inl ⟨id, u, hget, valFindSharedLoan?_containsSym hfind hc⟩
  · exact .inr ⟨A, hA, by
      simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inl ⟨u, hu_mem, valFindSharedLoan?_containsSym hfind hc⟩⟩

theorem OwnStateNestedOpen.insert_mut_borrow_symB {retiredId? : Option AbsId}
    {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {u₀ : Unnamed} {ℓ₀ : Loan} {σ₀ : SymId} {τ₀ : Ty}
    {v_llbc : LLBC.Val} {hv : DataVal} {shrOrig : ShrList}
    (hu : Ω.UniqueLoanShr) (hnone : Ω (.unnamed u₀) = none)
    (hfreshSym : Ω.FreshSym σ₀)
    (hρ_u : ρ.vars.lookup? (.anon u₀) = some hv)
    (hρ_σ : ρ.vars.lookup? (.sym σ₀) = some hv)
    (hmatch : SymTyMatchesOwn τ₀ v_llbc hv)
    (hsz : v_llbc.sizeof = τ₀.sizeof)
    (htok : SymShrTokMatch shrOrig (symShrLeaves τ₀ v_llbc hv)) :
    OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx
        fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      ((L ℓ₀) ↦mut[γt] v_llbc) -∗
      symRawShrTokBag γt shrOrig -∗
      LLBC.Iris.LUpd γt M iprop(∃ uMap' S_sym',
        ⌜(∀ u', u' ≠ u₀ → Ω (.unnamed u') ≠ none → uMap' u' = uMap u') ∧
         (∀ σ, σ ≠ σ₀ → S_sym' σ = S_sym σ) ∧
         S_sym' σ₀ = some (.owned v_llbc shrOrig)⌝ ∗
        OwnStateNestedOpen retiredId? edges γt M L S S_sym' uMap' bMap ctx
          (fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id')
          (fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id')
          fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext
          (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ₀ τ₀))) ρ) := by
  iintro Hst Hmut Hraw_bag
  icases OwnStateNestedOpen.extract_pure $$ Hst with
    ⟨⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Hst⟩
  irevert Hmut; dsimp only [LLBC.Iris.mutLoanTok]
  iintro ⟨%a', #Haddr, Hcells⟩
  ihave Hno_anon : LLBC.Iris.ownValCellsNoAddr (GF := GF) γt (.borrowMut (L ℓ₀) v_llbc) $$ [Hcells]
  · dsimp only [LLBC.Iris.ownValCellsNoAddr]; iexists a'; iframe Haddr Hcells
  have hisLLBC_bor : (LLBC.Val.borrowMut (L ℓ₀) v_llbc).isLLBC = Bool.true := hmatch.isLLBC
  ihave Hpack : LLBC.Iris.LUpd γt M (∃ u_pl : LLBC.Unnamed, u_pl ↦anon[γt] .borrowMut (L ℓ₀) v_llbc) $$ [Hno_anon]
  · iapply (LLBC.Iris.LUpd_bupd (LLBC.Iris.llbcThread_pack_anon hisLLBC_bor)) $$ Hno_anon
  iapply LLBC.Iris.LUpd_bind $$ Hpack
  · iintro ⟨%u_pl, Hpt⟩
    let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u₀ then some u_pl else uMap u'
    let S_sym' : SymCtx := fun σ => if σ == σ₀ then some (.owned v_llbc shrOrig) else S_sym σ
    have hnot_sb : σ₀ ∉ stateValSymBs Ω := fun hm => by
      rcases mem_stateValSymBs_iff.mp hm with ⟨id', u', hg', hcb⟩ | ⟨B, hB, u', hu', hcb⟩
      · exact hfreshSym (.inl ⟨id', u', hg', valContainsSym_of_valContainsSymB hcb⟩)
      · exact hfreshSym (.inr ⟨B, hB, by
          simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inl ⟨u', hu', valContainsSym_of_valContainsSymB hcb⟩⟩)
    have hsb_perm : (stateValSymBs (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ₀ τ₀)))).Perm
        (σ₀ :: stateValSymBs Ω) := by
      dsimp only [State.set, stateValSymBs]
      have h1 := stateEnvSymBs_insert (v := Val.borrowMut ℓ₀ (.symB σ₀ τ₀)) hnone
      rw [show valAllSymBs (.borrowMut ℓ₀ (.symB σ₀ τ₀)) = [σ₀] from rfl] at h1
      exact List.Perm.append_right _ h1
    have hsb_nd' : (stateValSymBs (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ₀ τ₀)))).Nodup :=
      hsb_perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnot_sb, hsb_nd⟩)
    have hsb_dom' : ∀ σ ∈ stateValSymBs (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ₀ τ₀))),
        (S_sym' σ).isSome = Bool.true := fun σ hm => by
      rcases List.mem_cons.mp (hsb_perm.subset hm) with rfl | hm'
      · simp [S_sym']
      · have hne : σ ≠ σ₀ := fun heq => hnot_sb (heq ▸ hm')
        simpa [S_sym', hne] using hsb_dom σ hm'
    have hproj_dom' : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
        ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) :=
      fun A hA p hp hnp => by
      have hne : p.symId ≠ σ₀ := fun heq =>
        hfreshSym (.inr ⟨A, hA, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨p, hp, (AbsProj.containsSym_iff_symId_of_not_pending hnp).mpr heq.symm⟩⟩)
      simpa [S_sym', hne] using hproj_dom A hA p hp hnp
    have hsym_env' : ∀ id' u', Ω id' = some u' → ∀ σ, u'.containsSym σ = Bool.true →
        S_sym' σ = S_sym σ := fun id' u' hg' σ hc => by
      have hne : σ ≠ σ₀ := fun heq => hfreshSym (.inl ⟨id', u', hg', heq ▸ hc⟩)
      simp [S_sym', hne]
    have hsym_abs' : ∀ A ∈ Ω.abs, ∀ σ, A.containsSym σ = Bool.true → S_sym' σ = S_sym σ :=
      fun A hA σ hc => by
        have hne : σ ≠ σ₀ := fun heq => hfreshSym (.inr ⟨A, hA, heq ▸ hc⟩)
        simp [S_sym', hne]
    have hpe : foldEnvFrac (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ₀ τ₀))).env
        (fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id') =
        foldEnvFrac Ω.env fracsEnv := by
      change foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω.env (.unnamed u₀) _) _ = _
      rw [foldEnvFrac_set_of_none_nested fracsEnv FracMap.empty hnone, FracMap.empty_add]
    have hfle : foldEnvFrac (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ₀ τ₀))).env
        (fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id') =
        foldEnvFrac Ω.env loanFracsEnv := by
      change foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω.env (.unnamed u₀) _) _ = _
      rw [foldEnvFrac_set_of_none_nested loanFracsEnv FracMap.empty hnone, FracMap.empty_add]
    have hfind_set : ∀ ℓ, (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ₀ τ₀))).findSharedLoanVal? ℓ =
        Ω.findSharedLoanVal? ℓ := fun ℓ =>
      State.findSharedLoanVal?_eq_of_set_no_loanShr (hu ℓ)
        (fun w hw => by rw [hnone] at hw; cases hw) rfl
    have hcls_imp : ∀ ℓ, (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ₀ τ₀))).containsLoanShr ℓ →
        Ω.containsLoanShr ℓ := by
      rintro ℓ (⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩)
      · by_cases hid : id = .unnamed u₀
        · subst hid; rw [State.set_self] at hg; cases hg; simp [Val.containsLoanShr] at hcw
        · rw [State.set_ne _ _ hid] at hg; exact Or.inl ⟨id, w, hg, hcw⟩
      · exact Or.inr ⟨B, hB, hcw⟩
    have hcbr_mono : ∀ ℓ, Ω.containsBorrowShrRes ℓ →
        (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ₀ τ₀))).containsBorrowShrRes ℓ := by
      rintro ℓ (⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩)
      · have hid : id ≠ .unnamed u₀ := fun heq => by rw [heq, hnone] at hg; cases hg
        exact Or.inl ⟨id, w, by rw [State.set_ne _ _ hid]; exact hg, hcw⟩
      · exact Or.inr ⟨B, hB, hcw⟩
    iapply LLBC.Iris.fupd_LUpd
    ihave Hres : |={M}=> OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym' uMap' bMap ctx
        (fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id')
        (fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id')
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext
        (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ₀ τ₀))) ρ $$ [Hst Hraw_bag Hpt]
    · iapply (OwnStateNestedOpen.insert_id_sym (uMap' := uMap') (bMap' := bMap) (S_sym' := S_sym')
        (f_w := FracMap.empty) (fl_w := FracMap.empty) (f_pool' := f_pool) (ls_pool' := ls_pool)
        hnone hsb_nd' hsb_dom' hproj_dom' hsym_env' hsym_abs'
        (fun u' hne _ => by simp [uMap']; intro heq; subst heq; exact False.elim (hne rfl))
        (fun _ _ _ => rfl) hls hcov (fun ℓ hc => hpool_res ℓ (hcls_imp ℓ hc))
        (fun ℓ h => by
          rw [hpe, hfle]; apply hshr_e; rcases h with ⟨id', w', hg', hcw'⟩
          by_cases hid : id' = .unnamed u₀
          · subst hid; rw [State.set_self] at hg'; cases hg'; simp [Val.containsLoanShr] at hcw'
          · rw [State.set_ne _ _ hid] at hg'; exact ⟨id', w', hg', hcw'⟩)
        (fun ℓ B hB hcB => by rw [hpe]; exact hshr_a ℓ B hB hcB)
        (fun ℓ q hq => by
          obtain ⟨hcbr, hnoc, hft_q⟩ := hqt ℓ q hq
          exact ⟨hcbr_mono ℓ hcbr, fun hc => hnoc (hcls_imp ℓ hc), by rw [hpe]; exact hft_q⟩)
        (fun ℓ hs => by rw [hpe] at hs; exact hS ℓ hs)
        (fun ℓ v_shr hf => by
          rw [hfind_set] at hf
          obtain ⟨u_pl_s, hv_s, hSℓ, hno_s, hvm⟩ := hval ℓ v_shr hf
          exact ⟨u_pl_s, hv_s, hSℓ, hno_s, hvm.congr_symCtx fun σ hc => by
            have hne : σ ≠ σ₀ := fun heq =>
              hfreshSym (State.findSharedLoanVal?_containsSym hu hf (heq ▸ valContainsSym_of_valContainsSymB hc))
            simp [S_sym', hne]⟩)
        (hagree.congr_state (fun ℓ _ _ => hfind_set ℓ) (fun ℓ _ => hfind_set ℓ))
        (fun ℓ _ _ => by simp [Val.containsLoanShr, Val.containsLoanMut])) $$ Hst [] [Hraw_bag] [Hpt]
      · iintro Hp; imodintro; iexact Hp
      · dsimp only [valAllSymBs, symRawShrBagOf]
        have hS_σ₀ : S_sym' σ₀ = some (.owned v_llbc shrOrig) := by simp [S_sym']
        rw [hS_σ₀]; dsimp only [SymReal.shrOrig]
        isplitl [Hraw_bag]; · iexact Hraw_bag
        · ipureintro; trivial
      · irevert Hpt; dsimp only [LLBC.Iris.pointsToAnon]; iintro Hpt
        iapply (OwnIdEntry.mk_some_loc_nested (γt := γt) (L := L) (S := S) (S_sym := S_sym')
          (uMap := uMap') (bMap := bMap)
          (fracs := fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id')
          (loanFracs := fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id')
          (id := .unnamed u₀) (v := .borrowMut ℓ₀ (.symB σ₀ τ₀))
          (v_llbc := .borrowMut (L ℓ₀) v_llbc) (hv := hv) (loc := .anon u_pl)
          (by simp [idRtLoc?, uMap']) (fun _ => hρ_u)) $$ Hpt
        dsimp only [OwnValLoanFrac]
        simp only [beq_self_eq_true, ↓reduceIte]
        iexists v_llbc
        isplitl []; · ipureintro; exact rfl
        iexists shrOrig
        ipureintro; exact ⟨hρ_σ, by simp [S_sym'], hmatch, htok, hsz, trivial, trivial⟩
    imod Hres with Hres
    imodintro
    iexists uMap', S_sym'
    isplitl []
    · ipureintro
      refine ⟨fun u' hne _ => by simp [uMap', hne],
        fun σ hne => by simp [S_sym', hne], by simp [S_sym']⟩
    iexact Hres

theorem OwnStateNested.insert_mut_borrow_symB_n {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {u₀ : Unnamed} {ℓ₀ : Loan} {σ₀ : SymId} {τ₀ : Ty}
    {v_llbc : LLBC.Val} {hv : DataVal} {shrOrig : ShrList}
    (hu : Ω.UniqueLoanShr) (hnone : Ω (.unnamed u₀) = none)
    (hfreshSym : Ω.FreshSym σ₀)
    (hρ_u : ρ.vars.lookup? (.anon u₀) = some hv)
    (hρ_σ : ρ.vars.lookup? (.sym σ₀) = some hv)
    (hmatch : SymTyMatchesOwn τ₀ v_llbc hv)
    (hsz : v_llbc.sizeof = τ₀.sizeof)
    (htok : SymShrTokMatch shrOrig (symShrLeaves τ₀ v_llbc hv)) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      ((L ℓ₀) ↦mut[γt] v_llbc) -∗
      symRawShrTokBag γt shrOrig -∗
      LLBC.Iris.LUpd γt M iprop(∃ uMap' S_sym',
        ⌜(∀ u', u' ≠ u₀ → Ω (.unnamed u') ≠ none → uMap' u' = uMap u') ∧
         (∀ σ, σ ≠ σ₀ → S_sym' σ = S_sym σ) ∧
         S_sym' σ₀ = some (.owned v_llbc shrOrig)⌝ ∗
        OwnStateNested γt M L S S_sym' uMap' bMap ctx
          (fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id')
          (fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id')
          fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext
          (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ₀ τ₀))) ρ) := by
  iintro Hst Hmut Hraw
  icases OwnStateNested.iff_open.mp $$ Hst with ⟨%edges, Hst⟩
  ihave Hres := OwnStateNestedOpen.insert_mut_borrow_symB (retiredId? := none) (edges := edges)
    hu hnone hfreshSym hρ_u hρ_σ hmatch hsz htok $$ Hst Hmut Hraw
  imod Hres with ⟨%uMap', %S_sym', %hp, Hst⟩
  iapply LLBC.Iris.LUpd_intro
  iexists uMap', S_sym'; isplitl []; · ipureintro; exact hp
  iapply OwnStateNested.iff_open.mpr; iexists edges; iexact Hst

/-! ## Section 3a: Pure `ReleaseAbsValsNestedI`, ITree Env, & `NestedReorgWF` Preservation -/

private theorem absProj_resolvePendingLoan_symId_mem {ℓ : Loan} {σ_new : SymId} {p : AbsProj}
    {σ : SymId} :
    (AbsProj.resolvePendingLoan ℓ σ_new p).containsSym σ = Bool.true →
    p.containsSym σ = Bool.true ∨ σ = σ_new := by
  cases p with
  | pendingProjLoans ℓ' τ R =>
    dsimp only [AbsProj.resolvePendingLoan]; split
    · intro h; simp only [AbsProj.containsSym, beq_iff_eq] at h; exact .inr h
    · intro h; exact .inl h
  | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
    exact .inl

private theorem absProj_resolvePendingLoan_containsSym_mono {ℓ : Loan} {σ_new : SymId} {p : AbsProj}
    {σ : SymId} :
    p.containsSym σ = Bool.true → (AbsProj.resolvePendingLoan ℓ σ_new p).containsSym σ = Bool.true := by
  cases p with
  | pendingProjLoans _ _ _ => intro h; simp [AbsProj.containsSym] at h
  | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact id

private theorem absProj_resolvePendingLoan_keyPres {ℓ : Loan} {σ_new : SymId} {p : AbsProj}
    {ℓ₀ : Loan} {σ₀ : SymId} {τ₀ : Ty} :
    AbsProj.resolvePendingLoan ℓ σ_new p = .keyPres ℓ₀ σ₀ τ₀ ↔ p = .keyPres ℓ₀ σ₀ τ₀ := by
  cases p with
  | pendingProjLoans _ _ _ => dsimp [AbsProj.resolvePendingLoan]; split <;> simp
  | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => rfl

private theorem absProj_resolvePendingLoan_pendingLoans_iff {ℓ : Loan} {σ_new : SymId}
    {p : AbsProj} {ℓ' : Loan} {τ : Ty} {R : List RegionVar} :
    AbsProj.resolvePendingLoan ℓ σ_new p = .pendingProjLoans ℓ' τ R ↔
      p = .pendingProjLoans ℓ' τ R ∧ ℓ' ≠ ℓ := by
  cases p with
  | pendingProjLoans ℓ₀ τ₀ R₀ =>
    dsimp only [AbsProj.resolvePendingLoan]; split
    · next h =>
      rw [beq_iff_eq] at h; subst h
      constructor
      · intro h'; cases h'
      · rintro ⟨h', hne⟩; cases h'; exact absurd rfl hne
    · next h =>
      constructor
      · intro h'; cases h'; exact ⟨rfl, fun heq => h (beq_iff_eq.mpr heq)⟩
      · rintro ⟨h', _⟩; exact h'
  | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
    constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; cases h

private theorem absProj_resolvePendingLoan_pendingBorrows_iff {ℓ : Loan} {σ_new : SymId}
    {p : AbsProj} {ℓ' : Loan} {τ : Ty} {R : List RegionVar} :
    AbsProj.resolvePendingLoan ℓ σ_new p = .pendingProjBorrows ℓ' τ R ↔
      p = .pendingProjLoans ℓ' τ R ∧ False ∨ p = .pendingProjBorrows ℓ' τ R := by
  constructor
  · intro h
    cases p with
    | pendingProjLoans _ _ _ => dsimp [AbsProj.resolvePendingLoan] at h; split at h <;> cases h
    | pendingProjBorrows _ _ _ => cases h; exact .inr rfl
    | projLoans _ _ _ | projBorrows _ _ _ | keyPres _ _ _ => cases h
  · rintro (⟨_, hf⟩ | rfl); · cases hf
    rfl

private theorem nodup_filterMap_tail {α β : Type _} {f : α → Option β} {p : α} {ps : List α}
    (h : (List.filterMap f (p :: ps)).Nodup) : (ps.filterMap f).Nodup := by
  cases hfp : f p with
  | none => simpa [List.filterMap_cons, hfp] using h
  | some d =>
    rw [List.filterMap_cons, hfp] at h
    exact (List.nodup_cons.mp h).2

private theorem RegionAbs.resolvePending_projLoansData_nodup {B : RegionAbs} {ℓ : Loan}
    {σ_new : SymId} (hfresh : ∀ p ∈ B.projs, p.containsSym σ_new = Bool.false)
    (hnd_pl : B.projLoansData.Nodup) (hnd_ppl : B.pendingProjLoansData.Nodup) :
    ({ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) } : RegionAbs).projLoansData.Nodup := by
  dsimp only [RegionAbs.projLoansData] at hnd_pl ⊢
  have hsub : ∀ ps : List AbsProj,
      (∀ p ∈ ps, p.containsSym σ_new = Bool.false) →
      (ps.filterMap AbsProj.projLoansSlotData?).Nodup →
      (ps.filterMap AbsProj.pendingProjLoansSlotData?).Nodup →
      ((ps.map (AbsProj.resolvePendingLoan ℓ σ_new)).filterMap AbsProj.projLoansSlotData?).Nodup := by
    intro ps hfr h1 h2
    induction ps with
    | nil => exact .nil
    | cons p ps ih =>
      have ih_res := ih (fun q hq => hfr q (.tail _ hq))
        (nodup_filterMap_tail h1) (nodup_filterMap_tail h2)
      simp only [List.map_cons, List.filterMap_cons]
      cases p with
      | projLoans σ τ R =>
        dsimp only [AbsProj.resolvePendingLoan]
        cases hg : giveBackDataTy? R τ with
        | none => simpa [AbsProj.projLoansSlotData?, hg] using ih_res
        | some dty =>
          simp only [AbsProj.projLoansSlotData?, hg]
          refine List.nodup_cons.mpr ⟨fun hm => ?_, ih_res⟩
          rw [List.mem_filterMap] at hm
          obtain ⟨q, hqm, hq⟩ := hm
          rw [List.mem_map] at hqm
          obtain ⟨q₀, hq₀, rfl⟩ := hqm
          cases q₀ with
          | pendingProjLoans ℓ' τ' R' =>
            dsimp [AbsProj.resolvePendingLoan] at hq
            split at hq <;> simp [AbsProj.projLoansSlotData?] at hq
            cases hg' : giveBackDataTy? R' τ' <;> simp [hg'] at hq
            rcases hq with ⟨_, hσ, _⟩
            exfalso
            have := hfr (.projLoans σ τ R) (.head _)
            rw [← hσ] at this
            simp [AbsProj.containsSym] at this
          | projLoans σ' τ' R' =>
            dsimp [AbsProj.resolvePendingLoan] at hq
            rw [List.filterMap_cons, AbsProj.projLoansSlotData?, hg] at h1
            exact (List.nodup_cons.mp h1).1 (List.mem_filterMap.mpr ⟨.projLoans σ' τ' R', hq₀, hq⟩)
          | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
            simp [AbsProj.resolvePendingLoan, AbsProj.projLoansSlotData?] at hq
      | pendingProjLoans ℓ' τ R =>
        by_cases he : ℓ' = ℓ
        · subst he
          simp only [AbsProj.resolvePendingLoan, beq_self_eq_true, ↓reduceIte]
          cases hg : giveBackDataTy? R τ with
          | none => simpa [AbsProj.projLoansSlotData?, hg] using ih_res
          | some dty =>
            simp only [AbsProj.projLoansSlotData?, hg]
            refine List.nodup_cons.mpr ⟨fun hm => ?_, ih_res⟩
            rw [List.mem_filterMap] at hm
            obtain ⟨q, hqm, hq⟩ := hm
            rw [List.mem_map] at hqm
            obtain ⟨q₀, hq₀, rfl⟩ := hqm
            cases q₀ with
            | projLoans σ' τ' R' =>
              dsimp [AbsProj.resolvePendingLoan] at hq
              cases hg' : giveBackDataTy? R' τ' <;> simp [AbsProj.projLoansSlotData?, hg'] at hq
              rcases hq with ⟨⟨hσ, _⟩, _⟩
              have := hfr (.projLoans σ' τ' R') (.tail _ hq₀)
              rw [hσ] at this; simp [AbsProj.containsSym] at this
            | pendingProjLoans ℓ'' τ' R' =>
              by_cases he'' : ℓ'' = ℓ'
              · subst he''
                simp only [AbsProj.resolvePendingLoan, beq_self_eq_true, ↓reduceIte] at hq
                cases hg' : giveBackDataTy? R' τ' <;> simp [AbsProj.projLoansSlotData?, hg'] at hq
                rcases hq with ⟨hsk, hd⟩; cases hsk; cases hd
                rw [List.filterMap_cons, AbsProj.pendingProjLoansSlotData?, hg] at h2
                have hppl : AbsProj.pendingProjLoansSlotData? (.pendingProjLoans ℓ'' τ' R) = some (.pending ℓ'' R, dty) := by
                  simp [AbsProj.pendingProjLoansSlotData?, hg']
                exact (List.nodup_cons.mp h2).1 (List.mem_filterMap.mpr
                  ⟨.pendingProjLoans ℓ'' τ' R, hq₀, hppl⟩)
              · simp [AbsProj.resolvePendingLoan, beq_iff_eq, he'', AbsProj.projLoansSlotData?] at hq
            | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
              simp [AbsProj.resolvePendingLoan, AbsProj.projLoansSlotData?] at hq
        · simp only [AbsProj.resolvePendingLoan, beq_iff_eq, he, ↓reduceIte, AbsProj.projLoansSlotData?]
          exact ih_res
      | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
        exact ih_res
  exact hsub B.projs hfresh hnd_pl hnd_ppl

theorem RegionAbs.resolvePending_inSlotData_nodup {B : RegionAbs} {ℓ : Loan}
    {σ_new : SymId} (hfresh : ∀ p ∈ B.projs, p.containsSym σ_new = Bool.false)
    (hnd_in : B.inSlotData.Nodup) (hnd_ppl : B.pendingProjLoansData.Nodup) :
    ({ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) } : RegionAbs).inSlotData.Nodup := by
  have hnd_pl : B.projLoansData.Nodup := (List.nodup_append.mp hnd_in).2.1
  have hnd_lm : (B.loansMutData.map fun p => (SlotKey.loan p.1, p.2)).Nodup :=
    (List.nodup_append.mp hnd_in).1
  dsimp only [RegionAbs.inSlotData, RegionAbs.loansMutData]
  rw [List.nodup_append]
  refine ⟨hnd_lm, RegionAbs.resolvePending_projLoansData_nodup hfresh hnd_pl hnd_ppl, fun a ha b hb heq => ?_⟩
  subst heq
  obtain ⟨p, _, hp⟩ := List.mem_map.mp ha
  change a ∈ ((B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new)).filterMap AbsProj.projLoansSlotData?) at hb
  rw [List.mem_filterMap] at hb
  obtain ⟨q, hqm, hq⟩ := hb
  obtain ⟨q₀, _, rfl⟩ := List.mem_map.mp hqm
  cases q₀ with
  | projLoans _ _ _ =>
    dsimp [AbsProj.resolvePendingLoan] at hq
    simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hq
    rcases hq with ⟨_, _, h1, _⟩; cases hp
  | pendingProjLoans ℓ' _ _ =>
    by_cases he : ℓ' = ℓ
    · subst he; simp only [AbsProj.resolvePendingLoan, beq_self_eq_true, ↓reduceIte] at hq
      simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hq
      rcases hq with ⟨_, _, h1, _⟩; cases hp
    · simp [AbsProj.resolvePendingLoan, beq_iff_eq, he, AbsProj.projLoansSlotData?] at hq
  | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
    simp [AbsProj.resolvePendingLoan, AbsProj.projLoansSlotData?] at hq

theorem RegionAbs.resolvePending_pendingProjLoansData_nodup {B : RegionAbs} {ℓ : Loan}
    {σ_new : SymId} (hnd_ppl : B.pendingProjLoansData.Nodup) :
    ({ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) } : RegionAbs).pendingProjLoansData.Nodup := by
  dsimp only [RegionAbs.pendingProjLoansData] at hnd_ppl ⊢
  have hsub : ∀ ps : List AbsProj,
      (ps.filterMap AbsProj.pendingProjLoansSlotData?).Nodup →
      ((ps.map (AbsProj.resolvePendingLoan ℓ σ_new)).filterMap AbsProj.pendingProjLoansSlotData?).Nodup := by
    intro ps h
    induction ps with
    | nil => exact .nil
    | cons p ps ih =>
      have ih_res := ih (nodup_filterMap_tail h)
      simp only [List.map_cons, List.filterMap_cons]
      cases p with
      | pendingProjLoans ℓ' τ R =>
        by_cases he : ℓ' = ℓ
        · subst he; simp only [AbsProj.resolvePendingLoan, beq_self_eq_true, ↓reduceIte,
            AbsProj.pendingProjLoansSlotData?]
          exact ih_res
        · simp only [AbsProj.resolvePendingLoan, beq_iff_eq, he, ↓reduceIte]
          cases hg : giveBackDataTy? R τ with
          | none => simpa [AbsProj.pendingProjLoansSlotData?, hg] using ih_res
          | some dty =>
            simp only [AbsProj.pendingProjLoansSlotData?, hg]
            refine List.nodup_cons.mpr ⟨fun hm => ?_, ih_res⟩
            rw [List.mem_filterMap] at hm
            obtain ⟨q, hqm, hq⟩ := hm
            rw [List.mem_map] at hqm
            obtain ⟨q₀, hq₀, rfl⟩ := hqm
            cases q₀ with
            | pendingProjLoans ℓ'' τ' R' =>
              by_cases he'' : ℓ'' = ℓ
              · subst he''
                simp [AbsProj.resolvePendingLoan, AbsProj.pendingProjLoansSlotData?] at hq
              · simp only [AbsProj.resolvePendingLoan, beq_iff_eq, he'', ↓reduceIte] at hq
                rw [List.filterMap_cons, AbsProj.pendingProjLoansSlotData?, hg] at h
                exact (List.nodup_cons.mp h).1
                  (List.mem_filterMap.mpr ⟨.pendingProjLoans ℓ'' τ' R', hq₀, hq⟩)
            | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
              simp [AbsProj.resolvePendingLoan, AbsProj.pendingProjLoansSlotData?] at hq
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
        exact ih_res
  exact hsub B.projs hnd_ppl

theorem State.resolvePendingLoanProjs_vars (Ω : State) (ℓ : Loan) (σ_new : SymId) (id : Ident) :
    (Ω.resolvePendingLoanProjs ℓ σ_new) id = Ω id := rfl

private theorem State.resolvePendingLoanProjs_containsLoanMut (Ω : State) (ℓ ℓ' : Loan) (σ_new : SymId) :
    (Ω.resolvePendingLoanProjs ℓ σ_new).containsLoanMut ℓ' ↔ Ω.containsLoanMut ℓ' := by
  simp only [State.containsLoanMut, State.resolvePendingLoanProjs, RegionAbs.containsLoanMut, State.get?, List.any_eq_true]
  constructor
  · rintro (⟨id, v, hg, hv⟩ | ⟨A, hA, v, hv, hcv⟩)
    · exact .inl ⟨id, v, hg, hv⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
      exact .inr ⟨B, hB, v, hv, hcv⟩
  · rintro (⟨id, v, hg, hv⟩ | ⟨A, hA, v, hv, hcv⟩)
    · exact .inl ⟨id, v, hg, hv⟩
    · exact .inr ⟨{ A with projs := A.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) },
        List.mem_map.mpr ⟨A, hA, rfl⟩, v, hv, hcv⟩

theorem State.resolvePendingLoanProjs_containsLoanShr (Ω : State) (ℓ ℓ' : Loan) (σ_new : SymId) :
    (Ω.resolvePendingLoanProjs ℓ σ_new).containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ' := by
  simp only [State.containsLoanShr, State.resolvePendingLoanProjs, RegionAbs.containsLoanShr, State.get?, List.any_eq_true]
  constructor
  · rintro (⟨id, v, hg, hv⟩ | ⟨A, hA, v, hv, hcv⟩)
    · exact .inl ⟨id, v, hg, hv⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
      exact .inr ⟨B, hB, v, hv, hcv⟩
  · rintro (⟨id, v, hg, hv⟩ | ⟨A, hA, v, hv, hcv⟩)
    · exact .inl ⟨id, v, hg, hv⟩
    · exact .inr ⟨{ A with projs := A.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) },
        List.mem_map.mpr ⟨A, hA, rfl⟩, v, hv, hcv⟩

private theorem State.resolvePendingLoanProjs_containsKeyPresLoan_imp {Ω : State} {ℓ ℓ' : Loan} {σ_new : SymId}
    (h : (Ω.resolvePendingLoanProjs ℓ σ_new).containsKeyPresLoan ℓ') :
    Ω.containsKeyPresLoan ℓ' := by
  simp only [State.containsKeyPresLoan, State.resolvePendingLoanProjs, RegionAbs.containsKeyPresLoan] at h ⊢
  obtain ⟨B, hB, hp⟩ := h
  obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
  obtain ⟨p, hp₀, hp₁⟩ := List.any_eq_true.mp hp
  obtain ⟨p₀, hp₀', rfl⟩ := List.mem_map.mp hp₀
  refine ⟨B₀, hB₀, List.any_eq_true.mpr ⟨p₀, hp₀', ?_⟩⟩
  cases p₀ with
  | pendingProjLoans ℓ₀ _ _ =>
    by_cases he : ℓ₀ = ℓ
    · subst he; simp [AbsProj.resolvePendingLoan, AbsProj.containsLoan] at hp₁
    · simpa [AbsProj.resolvePendingLoan, beq_iff_eq, he] using hp₁
  | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact hp₁

theorem State.resolvePendingLoanProjs_freshSym {Ω : State} {ℓ : Loan} {σ_new σ : SymId}
    (hfs : Ω.FreshSym σ) (hne : σ ≠ σ_new) :
    (Ω.resolvePendingLoanProjs ℓ σ_new).FreshSym σ := by
  intro hc; apply hfs
  rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hcs⟩
  · exact .inl ⟨id, v, hg, hcv⟩
  · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    refine .inr ⟨B₀, hB₀, ?_⟩
    simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym,
      Bool.or_eq_true, List.any_eq_true] at hcs ⊢
    rcases hcs with ⟨v, hv, hcv⟩ | ⟨p, hp, hcp⟩
    · exact .inl ⟨v, hv, hcv⟩
    · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      rcases absProj_resolvePendingLoan_symId_mem hcp with h0 | rfl
      · exact .inr ⟨p₀, hp₀, h0⟩
      · exact absurd rfl hne

theorem ReleaseAbsValsNestedI.var_eq {projs : List AbsProj} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω vs Ω' pairs nestedPairs shrPairs kpPairs) (x : Var) :
    Ω' (.var x) = Ω (.var x) := by
  induction hrel with
  | nil => rfl
  | plain _ _ ih => exact ih
  | sharedBorrow _ _ ih => exact ih.trans (State.set_ne _ _ (by intro h; cases h))
  | mutBorrow _ _ _ _ _ _ _ _ ih => exact ih.trans (State.set_ne _ _ (by intro h; cases h))
  | mutBorrowKeyPres _ _ _ _ _ _ ih => exact ih.trans (State.set_ne _ _ (by intro h; cases h))
  | mutBorrowPending _ _ _ _ _ _ _ ih => exact ih.trans (State.set_ne _ _ (by intro h; cases h))

theorem ReleaseAbsValsNestedI.unnamed_preserved {projs : List AbsProj} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω vs Ω' pairs nestedPairs shrPairs kpPairs)
    {u : Unnamed} {w : Val} (hlook : Ω (.unnamed u) = some w) :
    Ω' (.unnamed u) = some w := by
  induction hrel with
  | nil => exact hlook
  | plain _ _ ih => exact ih hlook
  | @sharedBorrow Ω₀ _ _ _ _ u₀ _ _ _ _ hfresh _ ih =>
    have hne : u₀ ≠ u := fun h => by subst h; rw [hfresh] at hlook; cases hlook
    exact ih (by simpa [State.set_apply, hne.symm] using hlook)
  | @mutBorrow Ω₀ _ _ _ _ u₀ _ _ _ _ _ _ hfresh _ _ _ _ _ _ _ ih =>
    have hne : u₀ ≠ u := fun h => by subst h; rw [hfresh] at hlook; cases hlook
    exact ih (by simpa [State.set_apply, hne.symm] using hlook)
  | @mutBorrowKeyPres Ω₀ _ _ u₀ _ _ _ _ _ _ _ _ _ hfresh _ _ _ _ ih =>
    have hne : u₀ ≠ u := fun h => by subst h; rw [hfresh] at hlook; cases hlook
    exact ih (by simpa [State.set_apply, hne.symm] using hlook)
  | @mutBorrowPending Ω₀ _ ℓ₀ u₀ σ₀ τ₀ _ _ _ _ _ _ _ hfresh _ _ _ _ ih =>
    have hne : u₀ ≠ u := fun h => by subst h; rw [hfresh] at hlook; cases hlook
    exact ih (by simpa [State.resolvePendingLoanProjs_vars, State.set_apply, hne.symm] using hlook)

theorem ReleaseAbsValsNestedI.abs_map_absId {projs : List AbsProj} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω vs Ω' pairs nestedPairs shrPairs kpPairs) :
    Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  induction hrel with
  | nil | plain _ _ | sharedBorrow _ _ | mutBorrow _ _ _ _ _ _ _ _
  | mutBorrowKeyPres _ _ _ _ _ _ => simp_all [State.set]
  | mutBorrowPending _ _ _ _ _ _ _ ih =>
    rw [ih]; simp [State.resolvePendingLoanProjs, State.set, List.map_map, Function.comp]

theorem ReleaseAbsValsNestedI.abs_vals_mem {projs : List AbsProj} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω vs Ω' pairs nestedPairs shrPairs kpPairs) :
    (∀ B ∈ Ω'.abs, ∃ B₀ ∈ Ω.abs, B.absId = B₀.absId ∧ B.vals = B₀.vals ∧ B.waitsOn = B₀.waitsOn) ∧
    (∀ B₀ ∈ Ω.abs, ∃ B ∈ Ω'.abs, B.absId = B₀.absId ∧ B.vals = B₀.vals ∧ B.waitsOn = B₀.waitsOn) := by
  induction hrel with
  | nil => exact ⟨fun B h => ⟨B, h, rfl, rfl, rfl⟩, fun B h => ⟨B, h, rfl, rfl, rfl⟩⟩
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih
  | mutBorrowKeyPres _ _ _ _ _ _ ih => exact ih
  | mutBorrowPending _ _ _ _ _ _ _ ih =>
    rcases ih with ⟨h1, h2⟩
    constructor
    · intro B hB
      obtain ⟨B₁, hB₁, hid, hv, hw⟩ := h1 B hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB₁
      exact ⟨B₀, hB₀, hid, hv, hw⟩
    · intro B₀ hB₀
      obtain ⟨B, hB, hid, hv, hw⟩ := h2
        { B₀ with projs := B₀.projs.map (AbsProj.resolvePendingLoan _ _) }
        (List.mem_map.mpr ⟨B₀, hB₀, rfl⟩)
      exact ⟨B, hB, hid, hv, hw⟩

theorem ReleaseAbsValsNestedI.props {projs : List AbsProj} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω vs Ω' pairs nestedPairs shrPairs kpPairs) :
    (pairs.map Prod.fst ++ shrPairs.map Prod.fst).Nodup ∧
    (pairs.map (fun p => p.2.1)).Nodup ∧
    (∀ p ∈ pairs, Ω (.unnamed p.1) = none ∧ Ω.FreshSym p.2.1 ∧
      ∃ ℓ, Ω' (.unnamed p.1) = some (.borrowMut ℓ (.sym p.2.1 p.2.2)) ∨
           Ω' (.unnamed p.1) = some (.borrowMut ℓ (.symB p.2.1 p.2.2))) ∧
    (∀ q ∈ nestedPairs, (q.1, q.2.2.1, q.2.2.2) ∈ pairs) ∧
    (∀ q ∈ shrPairs, Ω (.unnamed q.1) = none ∧
      Ω' (.unnamed q.1) = some (.borrowShr q.2.1 q.2.2)) := by
  induction hrel with
  | nil => exact ⟨.nil, .nil, fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | plain _ _ ih => exact ih
  | @sharedBorrow Ω₀ Ω₁ ℓ τ vs₀ u₀ p₀ n₀ s₀ k₀ hfresh hrest ih =>
    rcases ih with ⟨hnd_u, hnd_s, hp, hnp, hq⟩
    have hlook₁ : (Ω₀.set (.unnamed u₀) (.borrowShr ℓ τ)) (.unnamed u₀) = some (.borrowShr ℓ τ) := by
      simp [State.set_apply]
    have hlook' := ReleaseAbsValsNestedI.unnamed_preserved hrest hlook₁
    refine ⟨?_, hnd_s, fun p hpm => ?_, hnp, fun q hqm => ?_⟩
    · simp only [List.map_cons, List.nodup_append] at hnd_u ⊢
      rcases hnd_u with ⟨hnd_p, hnd_s', hdisj⟩
      refine ⟨hnd_p, List.nodup_cons.mpr ⟨fun hm => ?_, hnd_s'⟩, fun a ha b hb => ?_⟩
      · rcases List.mem_map.mp hm with ⟨q, hqm, hqeq⟩
        have h1 := (hq q hqm).1; rw [hqeq, hlook₁] at h1; cases h1
      · rcases List.mem_cons.mp hb with rfl | hb'
        · intro heq; subst heq
          rcases List.mem_map.mp ha with ⟨p, hpm, hpeq⟩
          have h1 := (hp p hpm).1; rw [hpeq, hlook₁] at h1; cases h1
        · exact hdisj a ha b hb'
    · obtain ⟨hnone, hfs, hres⟩ := hp p hpm
      refine ⟨?_, fun hc => hfs ?_, hres⟩
      · by_cases heq : p.1 = u₀
        · subst heq; rw [hlook₁] at hnone; cases hnone
        · simpa [State.set_apply, heq] using hnone
      · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
        · cases id with
          | var x => exact .inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
          | unnamed u =>
            by_cases heq : u = u₀
            · subst heq; rw [hfresh] at hid; cases hid
            · exact .inl ⟨.unnamed u, v, by simpa [State.set_apply, heq] using hid, hvs⟩
        · exact .inr ⟨A, hA, hAs⟩
    · rcases List.mem_cons.mp hqm with rfl | hqm'
      · exact ⟨hfresh, hlook'⟩
      · obtain ⟨hnone, hres⟩ := hq q hqm'
        refine ⟨?_, hres⟩
        by_cases heq : q.1 = u₀
        · subst heq; rw [hlook₁] at hnone; cases hnone
        · simpa [State.set_apply, heq] using hnone
  | @mutBorrow Ω₀ Ω₁ ℓ v' vs₀ u₀ σ₀ τ₀ p₀ n₀ s₀ k₀ hfresh hfs hrest _ _ _ _ _ ih =>
    rcases ih with ⟨hnd_u, hnd_s, hp, hnp, hq⟩
    have hlook₁ : (Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.sym σ₀ τ₀))) (.unnamed u₀) =
        some (.borrowMut ℓ (.sym σ₀ τ₀)) := by simp [State.set_apply]
    have hlook' := ReleaseAbsValsNestedI.unnamed_preserved hrest hlook₁
    have hfs_sym_ne : ∀ s, (Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.sym σ₀ τ₀))).FreshSym s → s ≠ σ₀ := by
      intro s hs rfl; apply hs; exact .inl ⟨.unnamed u₀, _, hlook₁, by simp [Val.containsSym]⟩
    refine ⟨?_, List.nodup_cons.mpr ⟨fun hm => ?_, hnd_s⟩, fun p hpm => ?_, fun r hr => ?_, fun q hqm => ?_⟩
    · simp only [List.map_cons, List.nodup_append] at hnd_u ⊢
      rcases hnd_u with ⟨hnd_p, hnd_s', hdisj⟩
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd_p⟩, hnd_s', fun a ha b hb => ?_⟩
      · rcases List.mem_map.mp hm with ⟨p, hpm, hpeq⟩
        have h1 := (hp p hpm).1; rw [hpeq, hlook₁] at h1; cases h1
      · rcases List.mem_cons.mp ha with rfl | ha'
        · intro heq; subst heq
          rcases List.mem_map.mp hb with ⟨q, hqm, hqeq⟩
          have h1 := (hq q hqm).1; rw [hqeq, hlook₁] at h1; cases h1
        · exact hdisj a ha' b hb
    · rcases List.mem_map.mp hm with ⟨p, hpm, hpeq⟩
      exact hfs_sym_ne p.2.1 (hp p hpm).2.1 hpeq
    · rcases List.mem_cons.mp hpm with rfl | hpm'
      · exact ⟨hfresh, hfs, ⟨ℓ, .inl hlook'⟩⟩
      · obtain ⟨hnone, hfs', hres⟩ := hp p hpm'
        refine ⟨?_, fun hc => hfs' ?_, hres⟩
        · by_cases heq : p.1 = u₀
          · subst heq; rw [hlook₁] at hnone; cases hnone
          · simpa [State.set_apply, heq] using hnone
        · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
          · cases id with
            | var x => exact .inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
            | unnamed u =>
              by_cases heq : u = u₀
              · subst heq; rw [hfresh] at hid; cases hid
              · exact .inl ⟨.unnamed u, v, by simpa [State.set_apply, heq] using hid, hvs⟩
          · exact .inr ⟨A, hA, hAs⟩
    · exact .tail _ (hnp r hr)
    · obtain ⟨hnone, hres⟩ := hq q hqm
      refine ⟨?_, hres⟩
      by_cases heq : q.1 = u₀
      · subst heq; rw [hlook₁] at hnone; cases hnone
      · simpa [State.set_apply, heq] using hnone
  | @mutBorrowKeyPres Ω₀ Ω₁ ℓ u₀ σ_old σ_new τ₀ vs₀ p₀ n₀ s₀ k₀ _ hfresh hfs hrest _ _ ih =>
    rcases ih with ⟨hnd_u, hnd_s, hp, hnp, hq⟩
    have hlook₁ : (Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.symB σ_new τ₀))) (.unnamed u₀) =
        some (.borrowMut ℓ (.symB σ_new τ₀)) := by simp [State.set_apply]
    have hlook' := ReleaseAbsValsNestedI.unnamed_preserved hrest hlook₁
    have hfs_sym_ne : ∀ s, (Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.symB σ_new τ₀))).FreshSym s → s ≠ σ_new := by
      intro s hs rfl; apply hs; exact .inl ⟨.unnamed u₀, _, hlook₁, by simp [Val.containsSym]⟩
    refine ⟨?_, List.nodup_cons.mpr ⟨fun hm => ?_, hnd_s⟩, fun p hpm => ?_, fun r hr => ?_, fun q hqm => ?_⟩
    · simp only [List.map_cons, List.nodup_append] at hnd_u ⊢
      rcases hnd_u with ⟨hnd_p, hnd_s', hdisj⟩
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd_p⟩, hnd_s', fun a ha b hb => ?_⟩
      · rcases List.mem_map.mp hm with ⟨p, hpm, hpeq⟩
        have h1 := (hp p hpm).1; rw [hpeq, hlook₁] at h1; cases h1
      · rcases List.mem_cons.mp ha with rfl | ha'
        · intro heq; subst heq
          rcases List.mem_map.mp hb with ⟨q, hqm, hqeq⟩
          have h1 := (hq q hqm).1; rw [hqeq, hlook₁] at h1; cases h1
        · exact hdisj a ha' b hb
    · rcases List.mem_map.mp hm with ⟨p, hpm, hpeq⟩
      exact hfs_sym_ne p.2.1 (hp p hpm).2.1 hpeq
    · rcases List.mem_cons.mp hpm with rfl | hpm'
      · exact ⟨hfresh, hfs, ⟨ℓ, .inr hlook'⟩⟩
      · obtain ⟨hnone, hfs', hres⟩ := hp p hpm'
        refine ⟨?_, fun hc => hfs' ?_, hres⟩
        · by_cases heq : p.1 = u₀
          · subst heq; rw [hlook₁] at hnone; cases hnone
          · simpa [State.set_apply, heq] using hnone
        · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
          · cases id with
            | var x => exact .inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
            | unnamed u =>
              by_cases heq : u = u₀
              · subst heq; rw [hfresh] at hid; cases hid
              · exact .inl ⟨.unnamed u, v, by simpa [State.set_apply, heq] using hid, hvs⟩
          · exact .inr ⟨A, hA, hAs⟩
    · exact .tail _ (hnp r hr)
    · obtain ⟨hnone, hres⟩ := hq q hqm
      refine ⟨?_, hres⟩
      by_cases heq : q.1 = u₀
      · subst heq; rw [hlook₁] at hnone; cases hnone
      · simpa [State.set_apply, heq] using hnone
  | @mutBorrowPending Ω₀ Ω₁ ℓ u₀ σ_new τ_in vs₀ p₀ n₀ s₀ k₀ _ _ hfresh hfs hrest _ _ ih =>
    rcases ih with ⟨hnd_u, hnd_s, hp, hnp, hq⟩
    have hlook₁ : ((Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.symB σ_new τ_in))).resolvePendingLoanProjs ℓ σ_new)
        (.unnamed u₀) = some (.borrowMut ℓ (.symB σ_new τ_in)) := by
      rw [State.resolvePendingLoanProjs_vars, State.set_self]
    have hlook' := ReleaseAbsValsNestedI.unnamed_preserved hrest hlook₁
    have hfs_sym_ne : ∀ s,
        ((Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.symB σ_new τ_in))).resolvePendingLoanProjs ℓ σ_new).FreshSym s →
        s ≠ σ_new := by
      intro s hs rfl; apply hs; exact .inl ⟨.unnamed u₀, _, hlook₁, by simp [Val.containsSym]⟩
    refine ⟨?_, List.nodup_cons.mpr ⟨fun hm => ?_, hnd_s⟩, fun p hpm => ?_, fun r hr => ?_, fun q hqm => ?_⟩
    · simp only [List.map_cons, List.nodup_append] at hnd_u ⊢
      rcases hnd_u with ⟨hnd_p, hnd_s', hdisj⟩
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd_p⟩, hnd_s', fun a ha b hb => ?_⟩
      · rcases List.mem_map.mp hm with ⟨p, hpm, hpeq⟩
        have h1 := (hp p hpm).1; rw [hpeq, hlook₁] at h1; cases h1
      · rcases List.mem_cons.mp ha with rfl | ha'
        · intro heq; subst heq
          rcases List.mem_map.mp hb with ⟨q, hqm, hqeq⟩
          have h1 := (hq q hqm).1; rw [hqeq, hlook₁] at h1; cases h1
        · exact hdisj a ha' b hb
    · rcases List.mem_map.mp hm with ⟨p, hpm, hpeq⟩
      exact hfs_sym_ne p.2.1 (hp p hpm).2.1 hpeq
    · rcases List.mem_cons.mp hpm with rfl | hpm'
      · exact ⟨hfresh, hfs, ⟨ℓ, .inr hlook'⟩⟩
      · obtain ⟨hnone, hfs', hres⟩ := hp p hpm'
        refine ⟨?_, fun hc => hfs' ?_, hres⟩
        · by_cases heq : p.1 = u₀
          · subst heq; rw [State.resolvePendingLoanProjs_vars, State.set_self] at hnone; cases hnone
          · simpa [State.resolvePendingLoanProjs_vars, State.set_apply, heq] using hnone
        · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
          · cases id with
            | var x =>
              exact .inl ⟨.var x, v, by simpa [State.resolvePendingLoanProjs_vars, State.set_apply] using hid, hvs⟩
            | unnamed u =>
              by_cases heq : u = u₀
              · subst heq; rw [hfresh] at hid; cases hid
              · exact .inl ⟨.unnamed u, v, by simpa [State.resolvePendingLoanProjs_vars, State.set_apply, heq] using hid, hvs⟩
          · refine .inr ⟨{ A with projs := A.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) },
              List.mem_map.mpr ⟨A, hA, rfl⟩, ?_⟩
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym,
              Bool.or_eq_true, List.any_eq_true] at hAs ⊢
            rcases hAs with ⟨v, hv, hcv⟩ | ⟨q, hq, hcq⟩
            · exact .inl ⟨v, hv, hcv⟩
            · exact .inr ⟨AbsProj.resolvePendingLoan ℓ σ_new q, List.mem_map.mpr ⟨q, hq, rfl⟩,
                absProj_resolvePendingLoan_containsSym_mono hcq⟩
    · rcases List.mem_cons.mp hr with rfl | hr'
      · exact .head _
      · exact .tail _ (hnp r hr')
    · obtain ⟨hnone, hres⟩ := hq q hqm
      refine ⟨?_, hres⟩
      rw [State.resolvePendingLoanProjs_vars] at hnone
      by_cases heq : q.1 = u₀
      · subst heq; rw [State.set_self] at hnone; cases hnone
      · simpa [State.set_apply, heq] using hnone

theorem ReleaseAbsValsNestedI.keyPres_props {projs : List AbsProj} {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω vs Ω' pairs nestedPairs shrPairs kpPairs) :
    (∀ kp ∈ kpPairs, ∃ ℓ u τ, AbsProj.keyPres ℓ kp.1 τ ∈ projs ∧
      (u, kp.2, τ) ∈ pairs ∧ Ω (.unnamed u) = none ∧ Ω.FreshSym kp.2 ∧
      Ω' (.unnamed u) = some (.borrowMut ℓ (.symB kp.2 τ))) ∧
    (∀ p ∈ pairs, (∀ kp ∈ kpPairs, kp.2 ≠ p.2.1) →
      Ω (.unnamed p.1) = none ∧ Ω.FreshSym p.2.1 ∧
      ∃ ℓ, Ω' (.unnamed p.1) = some (.borrowMut ℓ (.sym p.2.1 p.2.2)) ∨
           Ω' (.unnamed p.1) = some (.borrowMut ℓ (.symB p.2.1 p.2.2))) := by
  have hmem_of_find : ∀ {ℓ projs' σ τ}, AbsProj.findKeyPres? ℓ projs' = some (σ, τ) →
      AbsProj.keyPres ℓ σ τ ∈ projs' := by
    intro ℓ ps σ τ h; induction ps with
    | nil => cases h
    | cons p ps ih =>
      cases p with
      | keyPres ℓ' σ' τ' =>
        dsimp [AbsProj.findKeyPres?] at h; split at h
        · next heq => cases h; rw [beq_iff_eq] at heq; subst heq; exact .head _
        · exact .tail _ (ih h)
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        exact .tail _ (ih h)
  induction hrel with
  | nil => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | plain _ _ ih => exact ih
  | @sharedBorrow Ω₀ _ ℓ τ _ u₀ _ _ _ _ hfresh _ ih =>
    rcases ih with ⟨hkp, hp⟩
    have hlook₁ : (Ω₀.set (.unnamed u₀) (.borrowShr ℓ τ)) (.unnamed u₀) = some (.borrowShr ℓ τ) := by
      simp [State.set_apply]
    refine ⟨fun k hk => ?_, fun p hpm hnot => ?_⟩
    · obtain ⟨ℓ', u, τ', hm, hmp, hnone, hfs, hres⟩ := hkp k hk
      refine ⟨ℓ', u, τ', hm, hmp, ?_, fun hc => hfs ?_, hres⟩
      · by_cases heq : u = u₀
        · subst heq; rw [hlook₁] at hnone; cases hnone
        · simpa [State.set_apply, heq] using hnone
      · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
        · cases id with
          | var x => exact .inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
          | unnamed u₁ =>
            by_cases heq : u₁ = u₀
            · subst heq; rw [hfresh] at hid; cases hid
            · exact .inl ⟨.unnamed u₁, v, by simpa [State.set_apply, heq] using hid, hvs⟩
        · exact .inr ⟨A, hA, hAs⟩
    · obtain ⟨hnone, hfs, hres⟩ := hp p hpm hnot
      refine ⟨?_, fun hc => hfs ?_, hres⟩
      · by_cases heq : p.1 = u₀
        · subst heq; rw [hlook₁] at hnone; cases hnone
        · simpa [State.set_apply, heq] using hnone
      · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
        · cases id with
          | var x => exact .inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
          | unnamed u₁ =>
            by_cases heq : u₁ = u₀
            · subst heq; rw [hfresh] at hid; cases hid
            · exact .inl ⟨.unnamed u₁, v, by simpa [State.set_apply, heq] using hid, hvs⟩
        · exact .inr ⟨A, hA, hAs⟩
  | @mutBorrow Ω₀ _ ℓ _ _ u₀ σ₀ τ₀ _ _ _ _ hfreshA hfreshS hrest _ _ _ _ _ ih =>
    rcases ih with ⟨hkp, hp⟩
    have hlook₁ : (Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.sym σ₀ τ₀))) (.unnamed u₀) =
        some (.borrowMut ℓ (.sym σ₀ τ₀)) := by simp [State.set_apply]
    have hlook' := ReleaseAbsValsNestedI.unnamed_preserved hrest hlook₁
    refine ⟨fun k hk => ?_, fun p hpm hnot => ?_⟩
    · obtain ⟨ℓ', u, τ', hm, hmp, hnone, hfs, hres⟩ := hkp k hk
      refine ⟨ℓ', u, τ', hm, List.mem_cons_of_mem _ hmp, ?_, fun hc => hfs ?_, hres⟩
      · by_cases heq : u = u₀
        · subst heq; rw [hlook₁] at hnone; cases hnone
        · simpa [State.set_apply, heq] using hnone
      · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
        · cases id with
          | var x => exact .inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
          | unnamed u₁ =>
            by_cases heq : u₁ = u₀
            · subst heq; rw [hfreshA] at hid; cases hid
            · exact .inl ⟨.unnamed u₁, v, by simpa [State.set_apply, heq] using hid, hvs⟩
        · exact .inr ⟨A, hA, hAs⟩
    · rcases List.mem_cons.mp hpm with rfl | hpm'
      · exact ⟨hfreshA, hfreshS, ⟨ℓ, .inl hlook'⟩⟩
      · obtain ⟨hnone, hfs, hres⟩ := hp p hpm' hnot
        refine ⟨?_, fun hc => hfs ?_, hres⟩
        · by_cases heq : p.1 = u₀
          · subst heq; rw [hlook₁] at hnone; cases hnone
          · simpa [State.set_apply, heq] using hnone
        · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
          · cases id with
            | var x => exact .inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
            | unnamed u₁ =>
              by_cases heq : u₁ = u₀
              · subst heq; rw [hfreshA] at hid; cases hid
              · exact .inl ⟨.unnamed u₁, v, by simpa [State.set_apply, heq] using hid, hvs⟩
          · exact .inr ⟨A, hA, hAs⟩
  | @mutBorrowKeyPres Ω₀ _ ℓ u₀ σ_old σ_new τ _ _ _ _ _ hkp hfreshA hfreshS hrest _ _ ih =>
    rcases ih with ⟨hkp_tl, hp⟩
    have hlook₁ : (Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.symB σ_new τ))) (.unnamed u₀) =
        some (.borrowMut ℓ (.symB σ_new τ)) := by simp [State.set_apply]
    have hlook' := ReleaseAbsValsNestedI.unnamed_preserved hrest hlook₁
    refine ⟨fun k hk => ?_, fun p hpm hnot => ?_⟩
    · rcases List.mem_cons.mp hk with rfl | hk'
      · exact ⟨ℓ, u₀, τ, hmem_of_find hkp, .head _, hfreshA, hfreshS, hlook'⟩
      · obtain ⟨ℓ', u, τ', hm, hmp, hnone, hfs, hres⟩ := hkp_tl k hk'
        refine ⟨ℓ', u, τ', hm, .tail _ hmp, ?_, fun hc => hfs ?_, hres⟩
        · by_cases heq : u = u₀
          · subst heq; rw [hlook₁] at hnone; cases hnone
          · simpa [State.set_apply, heq] using hnone
        · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
          · cases id with
            | var x => exact .inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
            | unnamed u₁ =>
              by_cases heq : u₁ = u₀
              · subst heq; rw [hfreshA] at hid; cases hid
              · exact .inl ⟨.unnamed u₁, v, by simpa [State.set_apply, heq] using hid, hvs⟩
          · exact .inr ⟨A, hA, hAs⟩
    · rcases List.mem_cons.mp hpm with rfl | hpm'
      · exfalso; exact hnot _ (.head _) rfl
      · obtain ⟨hnone, hfs, hres⟩ := hp p hpm' fun kp hk' => hnot kp (.tail _ hk')
        refine ⟨?_, fun hc => hfs ?_, hres⟩
        · by_cases heq : p.1 = u₀
          · subst heq; rw [hlook₁] at hnone; cases hnone
          · simpa [State.set_apply, heq] using hnone
        · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
          · cases id with
            | var x => exact .inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
            | unnamed u₁ =>
              by_cases heq : u₁ = u₀
              · subst heq; rw [hfreshA] at hid; cases hid
              · exact .inl ⟨.unnamed u₁, v, by simpa [State.set_apply, heq] using hid, hvs⟩
          · exact .inr ⟨A, hA, hAs⟩
  | @mutBorrowPending Ω₀ _ ℓ u₀ σ_new τ_in _ _ _ _ _ _ _ hfreshA hfreshS hrest _ _ ih =>
    rcases ih with ⟨hkp, hp⟩
    have hlook₁ : ((Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.symB σ_new τ_in))).resolvePendingLoanProjs ℓ σ_new)
        (.unnamed u₀) = some (.borrowMut ℓ (.symB σ_new τ_in)) := by
      rw [State.resolvePendingLoanProjs_vars, State.set_self]
    have hlook' := ReleaseAbsValsNestedI.unnamed_preserved hrest hlook₁
    refine ⟨fun k hk => ?_, fun p hpm hnot => ?_⟩
    · obtain ⟨ℓ', u, τ', hm, hmp, hnone, hfs, hres⟩ := hkp k hk
      refine ⟨ℓ', u, τ', hm, .tail _ hmp, ?_, fun hc => hfs ?_, hres⟩
      · rw [State.resolvePendingLoanProjs_vars] at hnone
        by_cases heq : u = u₀
        · subst heq; rw [State.set_self] at hnone; cases hnone
        · simpa [State.set_apply, heq] using hnone
      · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
        · cases id with
          | var x =>
            exact .inl ⟨.var x, v, by simpa [State.resolvePendingLoanProjs_vars, State.set_apply] using hid, hvs⟩
          | unnamed u₁ =>
            by_cases heq : u₁ = u₀
            · subst heq; rw [hfreshA] at hid; cases hid
            · exact .inl ⟨.unnamed u₁, v, by simpa [State.resolvePendingLoanProjs_vars, State.set_apply, heq] using hid, hvs⟩
        · refine .inr ⟨{ A with projs := A.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) },
            List.mem_map.mpr ⟨A, hA, rfl⟩, ?_⟩
          simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym,
            Bool.or_eq_true, List.any_eq_true] at hAs ⊢
          rcases hAs with ⟨v, hv, hcv⟩ | ⟨q, hq, hcq⟩
          · exact .inl ⟨v, hv, hcv⟩
          · exact .inr ⟨AbsProj.resolvePendingLoan ℓ σ_new q, List.mem_map.mpr ⟨q, hq, rfl⟩,
              absProj_resolvePendingLoan_containsSym_mono hcq⟩
    · rcases List.mem_cons.mp hpm with rfl | hpm'
      · exact ⟨hfreshA, hfreshS, ⟨ℓ, .inr hlook'⟩⟩
      · obtain ⟨hnone, hfs, hres⟩ := hp p hpm' hnot
        refine ⟨?_, fun hc => hfs ?_, hres⟩
        · rw [State.resolvePendingLoanProjs_vars] at hnone
          by_cases heq : p.1 = u₀
          · subst heq; rw [State.set_self] at hnone; cases hnone
          · simpa [State.set_apply, heq] using hnone
        · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
          · cases id with
            | var x =>
              exact .inl ⟨.var x, v, by simpa [State.resolvePendingLoanProjs_vars, State.set_apply] using hid, hvs⟩
            | unnamed u₁ =>
              by_cases heq : u₁ = u₀
              · subst heq; rw [hfreshA] at hid; cases hid
              · exact .inl ⟨.unnamed u₁, v, by simpa [State.resolvePendingLoanProjs_vars, State.set_apply, heq] using hid, hvs⟩
          · refine .inr ⟨{ A with projs := A.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) },
              List.mem_map.mpr ⟨A, hA, rfl⟩, ?_⟩
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym,
              Bool.or_eq_true, List.any_eq_true] at hAs ⊢
            rcases hAs with ⟨v, hv, hcv⟩ | ⟨q, hq, hcq⟩
            · exact .inl ⟨v, hv, hcv⟩
            · exact .inr ⟨AbsProj.resolvePendingLoan ℓ σ_new q, List.mem_map.mpr ⟨q, hq, rfl⟩,
                absProj_resolvePendingLoan_containsSym_mono hcq⟩

theorem applyPendingLoanWrapsITree_vars {E : LeanDev.ITree.Effect}
    (childTys : AbsId → List DataTy) (absList : List RegionAbs)
    (nestedPairs : List (Unnamed × Loan × SymId × Ty)) (ρ : SemEnv E) :
    (applyPendingLoanWrapsITree childTys absList nestedPairs ρ).vars = ρ.vars := by
  induction nestedPairs generalizing absList ρ with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨u, ℓ, σ_new, τ_in⟩
    dsimp only [applyPendingLoanWrapsITree]
    rw [ih]
    clear ih rest
    induction absList generalizing ρ with
    | nil => rfl
    | cons B Bs ihB =>
      dsimp only [List.foldl_cons]
      rw [ihB]
      split
      · cases ρ.getBack B.absId <;> simp [SemEnv.setBack]
      · rfl

theorem applyProjLinksNestedITree_vars {E : LeanDev.ITree.Effect}
    (childTys : AbsId → List DataTy) (absList : List RegionAbs)
    (outTable : List ((SlotKey × DataTy) × DataVal))
    (links : List ProjReleaseLink) {ρ ρ' : SemEnv E}
    (h : applyProjLinksNestedITree childTys absList outTable links ρ = some ρ') :
    ρ'.vars = ρ.vars := by
  induction links generalizing ρ with
  | nil => simp [applyProjLinksNestedITree] at h; subst h; rfl
  | cons link rest ih =>
    dsimp only [applyProjLinksNestedITree] at h
    cases hb : ρ.getBack link.ancId with
    | none => simp [hb] at h
    | some backAnc =>
      simp only [hb] at h
      exact (ih h).trans (by simp [SemEnv.setBack])

theorem applyChildOutsITree_vars {E : LeanDev.ITree.Effect}
    (childId : AbsId) (childOuts : List DataVal)
    (childTys : AbsId → List DataTy) (absList : List RegionAbs) (ρ : SemEnv E) :
    (applyChildOutsITree childId childOuts childTys absList ρ).vars = ρ.vars := by
  induction absList generalizing ρ with
  | nil => rfl
  | cons C rest ih =>
    dsimp only [applyChildOutsITree]
    rw [ih]
    split
    · cases ρ.getBack C.absId <;> simp [SemEnv.setBack]
    · rfl

private theorem isZeroOf_nestedCountSym_of_freshSym {Ω : State} {σ : SymId} (hfs : Ω.FreshSym σ) :
    IsZeroOf (nestedCountSym σ) Ω := by
  have hval : ∀ w : Val, w.containsSym σ = Bool.false → nestedCountSym σ w = 0 := by
    intro w hw; induction w <;> simp_all [Val.containsSym, nestedCountSym]
    all_goals first | exact absurd rfl hw | simp_all
  refine ⟨fun id w hg => hval w ?_, list_sum_eq_zero_iff.mpr fun n hn => ?_⟩
  · cases hc : w.containsSym σ
    · rfl
    · exfalso; exact hfs (.inl ⟨id, w, hg, hc⟩)
  · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hn
    refine list_sum_eq_zero_iff.mpr fun m hm => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    refine hval v ?_
    cases hc : v.containsSym σ
    · rfl
    · exfalso; exact hfs (.inr ⟨B, hB, by
        simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inl ⟨v, hv, hc⟩⟩)

private theorem AtMostOneOf.of_resolvePendingLoanProjs {cnt : Val → Nat} {Ω : State}
    {ℓ : Loan} {σ_new : SymId} (hamo : AtMostOneOf cnt Ω) :
    AtMostOneOf cnt (Ω.resolvePendingLoanProjs ℓ σ_new) := by
  have habs : absSumCnt cnt (Ω.resolvePendingLoanProjs ℓ σ_new).abs = absSumCnt cnt Ω.abs := by
    simp [State.resolvePendingLoanProjs, absSumCnt, List.map_map, Function.comp_def]
  rcases hamo with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, by simpa [habs] using h3, fun ⟨a, b⟩ => h4 ⟨a, by simpa [habs] using b⟩⟩

private theorem ReleaseAbsValsNestedI.preserves_nestedUniqueSym {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    (hu : ∀ σ, AtMostOneOf (nestedCountSym σ) Ω₀) :
    ∀ σ, AtMostOneOf (nestedCountSym σ) Ω' := by
  induction hrel with
  | nil => exact hu
  | plain _ _ ih => exact ih hu
  | sharedBorrow hfresh _ ih =>
    intro σ
    exact ih (fun s => (hu s).of_set_zero_general (.unnamed _) (by simp [nestedCountSym])) σ
  | @mutBorrow _ _ _ _ _ _ σ₀ _ _ _ _ _ _ hfs _ _ _ _ _ _ ih =>
    intro σ
    refine ih (fun s => ?_) σ
    by_cases he : s = σ₀
    · subst he; exact AtMostOneOf.of_zero_set (isZeroOf_nestedCountSym_of_freshSym hfs) (.unnamed _)
        (by simp [nestedCountSym])
    · exact (hu s).of_set_zero_general (.unnamed _) (by simp [nestedCountSym, he])
  | @mutBorrowKeyPres _ _ _ _ _ σ_new _ _ _ _ _ _ _ _ hfs _ _ _ ih =>
    intro σ
    refine ih (fun s => ?_) σ
    by_cases he : s = σ_new
    · subst he; exact AtMostOneOf.of_zero_set (isZeroOf_nestedCountSym_of_freshSym hfs) (.unnamed _)
        (by simp [nestedCountSym])
    · exact (hu s).of_set_zero_general (.unnamed _) (by simp [nestedCountSym, he])
  | @mutBorrowPending _ _ _ _ σ_new _ _ _ _ _ _ _ _ _ hfs _ _ _ ih =>
    intro σ
    refine ih (fun s => AtMostOneOf.of_resolvePendingLoanProjs ?_) σ
    by_cases he : s = σ_new
    · subst he; exact AtMostOneOf.of_zero_set (isZeroOf_nestedCountSym_of_freshSym hfs) (.unnamed _)
        (by simp [nestedCountSym])
    · exact (hu s).of_set_zero_general (.unnamed _) (by simp [nestedCountSym, he])

private theorem ReleaseAbsValsNestedI.preserves_nestedUniqueLoanMut {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    (hu : ∀ ℓ, AtMostOneOf (nestedCountLoanMut ℓ) Ω₀) :
    ∀ ℓ, AtMostOneOf (nestedCountLoanMut ℓ) Ω' := by
  induction hrel with
  | nil => exact hu
  | plain _ _ ih => exact ih hu
  | sharedBorrow _ _ ih =>
    exact ih fun ℓ => (hu ℓ).of_set_zero_general (.unnamed _) (by simp [nestedCountLoanMut])
  | mutBorrow _ _ _ _ _ _ _ _ ih | mutBorrowKeyPres _ _ _ _ _ _ ih =>
    exact ih fun ℓ => (hu ℓ).of_set_zero_general (.unnamed _) (by simp [nestedCountLoanMut])
  | mutBorrowPending _ _ _ _ _ _ _ ih =>
    exact ih fun ℓ => AtMostOneOf.of_resolvePendingLoanProjs
      ((hu ℓ).of_set_zero_general (.unnamed _) (by simp [nestedCountLoanMut]))

private theorem ReleaseAbsValsNestedI.preserves_uniqueBorrowMut {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    {ℓ' : Loan} (hup : AtMostOneOf (Val.countBorrowMut ℓ') Ω₀)
    (hle : listSumCnt (Val.countBorrowMut ℓ') vs ≤ 1)
    (hsum : 1 ≤ listSumCnt (Val.countBorrowMut ℓ') vs → IsZeroOf (Val.countBorrowMut ℓ') Ω₀) :
    AtMostOneOf (Val.countBorrowMut ℓ') Ω' := by
  induction hrel with
  | nil => exact hup
  | plain hpl rest ih =>
    have h0 : ∀ v : Val, v.hasNoLoansOrBorrows = Bool.true → Val.countBorrowMut ℓ' v = 0 := fun v hv => by
      induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.countBorrowMut]
    simp only [listSumCnt, List.map_cons, List.sum_cons, h0 _ hpl, Nat.zero_add] at hle hsum
    exact ih hup hle hsum
  | sharedBorrow _ _ ih =>
    simp only [listSumCnt, List.map_cons, List.sum_cons, Val.countBorrowMut, Nat.zero_add] at hle hsum
    exact ih (hup.of_set_zero_general (.unnamed _) (by simp [Val.countBorrowMut])) hle fun hpos =>
      (hsum hpos).of_set_zero_general (.unnamed _) (by simp [Val.countBorrowMut])
  | @mutBorrow _ _ ℓ₀ v' vs₀ u₀ σ₀ τ₀ _ _ _ _ _ _ _ _ _ hv' _ _ ih =>
    have hv'z : v'.countBorrowMut ℓ' = 0 := by
      have hp : ∀ u : Val, u.isPlainVal = Bool.true → u.countBorrowMut ℓ' = 0 := fun u hu => by
        induction u <;> simp_all [Val.isPlainVal, Val.countBorrowMut]
      cases v' with
      | ignored _ => rfl
      | _ => exact hp _ hv'
    by_cases he : ℓ' = ℓ₀
    · subst he
      have hhd : Val.countBorrowMut ℓ' (.borrowMut ℓ' (.sym σ₀ τ₀)) = 1 := by simp [Val.countBorrowMut]
      have hhd' : Val.countBorrowMut ℓ' (.borrowMut ℓ' v') = 1 := by simp [Val.countBorrowMut, hv'z]
      have hhd_eq : listSumCnt (Val.countBorrowMut ℓ') (.borrowMut ℓ' v' :: vs₀) =
          1 + listSumCnt (Val.countBorrowMut ℓ') vs₀ := by
        simp only [listSumCnt, List.map_cons, List.sum_cons, hhd']
      rw [hhd_eq] at hle hsum
      exact ih (AtMostOneOf.of_zero_set (hsum (by omega)) (.unnamed _) (by simp [hhd])) (by omega)
        (fun hpos => by omega)
    · have hhd : Val.countBorrowMut ℓ' (.borrowMut ℓ₀ (.sym σ₀ τ₀)) = 0 := by simp [Val.countBorrowMut, beq_iff_eq, he]
      have hhd' : Val.countBorrowMut ℓ' (.borrowMut ℓ₀ v') = 0 := by simp [Val.countBorrowMut, hv'z, beq_iff_eq, he]
      rw [listSumCnt, List.map_cons, List.sum_cons, hhd', Nat.zero_add] at hle hsum
      exact ih (hup.of_set_zero_general (.unnamed _) (by simp [hhd])) hle fun hpos =>
        (hsum hpos).of_set_zero_general (.unnamed _) (by simp [hhd])
  | @mutBorrowKeyPres _ _ ℓ₀ u₀ _ σ_new τ₀ vs₀ _ _ _ _ _ _ _ _ _ _ ih =>
    by_cases he : ℓ' = ℓ₀
    · subst he
      have hhd : Val.countBorrowMut ℓ' (.borrowMut ℓ' (.symB σ_new τ₀)) = 1 := by simp [Val.countBorrowMut]
      have hhd' : Val.countBorrowMut ℓ' (.borrowMut ℓ' (.ignored τ₀)) = 1 := by simp [Val.countBorrowMut]
      have hhd_eq : listSumCnt (Val.countBorrowMut ℓ') (.borrowMut ℓ' (.ignored τ₀) :: vs₀) =
          1 + listSumCnt (Val.countBorrowMut ℓ') vs₀ := by
        simp only [listSumCnt, List.map_cons, List.sum_cons, hhd']
      rw [hhd_eq] at hle hsum
      exact ih (AtMostOneOf.of_zero_set (hsum (by omega)) (.unnamed _) (by simp [hhd])) (by omega)
        (fun hpos => by omega)
    · have hhd : Val.countBorrowMut ℓ' (.borrowMut ℓ₀ (.symB σ_new τ₀)) = 0 := by simp [Val.countBorrowMut, beq_iff_eq, he]
      have hhd' : Val.countBorrowMut ℓ' (.borrowMut ℓ₀ (.ignored τ₀)) = 0 := by simp [Val.countBorrowMut, beq_iff_eq, he]
      rw [listSumCnt, List.map_cons, List.sum_cons, hhd', Nat.zero_add] at hle hsum
      exact ih (hup.of_set_zero_general (.unnamed _) (by simp [hhd])) hle fun hpos =>
        (hsum hpos).of_set_zero_general (.unnamed _) (by simp [hhd])
  | @mutBorrowPending _ _ ℓ₀ u₀ σ_new τ_in vs₀ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have hrz : ∀ Ω : State, IsZeroOf (Val.countBorrowMut ℓ') Ω →
        IsZeroOf (Val.countBorrowMut ℓ') (Ω.resolvePendingLoanProjs ℓ₀ σ_new) := fun Ω hz =>
      ⟨hz.1, by simp [State.resolvePendingLoanProjs, absSumCnt, List.map_map, Function.comp_def]; exact hz.2⟩
    by_cases he : ℓ' = ℓ₀
    · subst he
      have hhd : Val.countBorrowMut ℓ' (.borrowMut ℓ' (.symB σ_new τ_in)) = 1 := by simp [Val.countBorrowMut]
      have hhd' : Val.countBorrowMut ℓ' (.borrowMut ℓ' (.ignored τ_in)) = 1 := by simp [Val.countBorrowMut]
      have hhd_eq : listSumCnt (Val.countBorrowMut ℓ') (.borrowMut ℓ' (.ignored τ_in) :: vs₀) =
          1 + listSumCnt (Val.countBorrowMut ℓ') vs₀ := by
        simp only [listSumCnt, List.map_cons, List.sum_cons, hhd']
      rw [hhd_eq] at hle hsum
      exact ih (AtMostOneOf.of_resolvePendingLoanProjs
        (AtMostOneOf.of_zero_set (hsum (by omega)) (.unnamed _) (by simp [hhd]))) (by omega)
        (fun hpos => by omega)
    · have hhd : Val.countBorrowMut ℓ' (.borrowMut ℓ₀ (.symB σ_new τ_in)) = 0 := by simp [Val.countBorrowMut, beq_iff_eq, he]
      have hhd' : Val.countBorrowMut ℓ' (.borrowMut ℓ₀ (.ignored τ_in)) = 0 := by simp [Val.countBorrowMut, beq_iff_eq, he]
      rw [listSumCnt, List.map_cons, List.sum_cons, hhd', Nat.zero_add] at hle hsum
      exact ih (AtMostOneOf.of_resolvePendingLoanProjs
        (hup.of_set_zero_general (.unnamed _) (by simp [hhd]))) hle fun hpos =>
        hrz _ ((hsum hpos).of_set_zero_general (.unnamed _) (by simp [hhd]))

private theorem ReleaseAbsValsNestedI.nestedSymWithTy_imp {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    {σ : SymId} {τ : Ty} (hc : nestedStateContainsSymWithTy Ω' σ τ) :
    nestedStateContainsSymWithTy Ω₀ σ τ ∨ (∃ u, (u, σ, τ) ∈ pairs) := by
  induction hrel with
  | nil => exact .inl hc
  | plain _ _ ih => exact ih hc
  | @sharedBorrow _ _ ℓ₀ τ₀ _ u₀ _ _ _ _ _ _ ih =>
    rcases ih hc with (⟨id, v, hg, hv⟩ | ⟨B, hB, v, hv, hcv⟩) | ⟨u, hm⟩
    · by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg; cases hg; simp [nestedValContainsSymWithTy] at hv
      · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, v, hg, hv⟩)
    · exact .inl (.inr ⟨B, hB, v, hv, hcv⟩)
    · exact .inr ⟨u, hm⟩
  | @mutBorrow _ _ ℓ₀ _ _ u₀ σ₀ τ₀ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih hc with (⟨id, v, hg, hv⟩ | ⟨B, hB, v, hv, hcv⟩) | ⟨u, hm⟩
    · by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg; cases hg
        simp only [nestedValContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hv
        exact .inr ⟨u₀, by simp [hv.1, hv.2]⟩
      · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, v, hg, hv⟩)
    · exact .inl (.inr ⟨B, hB, v, hv, hcv⟩)
    · exact .inr ⟨u, .tail _ hm⟩
  | @mutBorrowKeyPres _ _ ℓ₀ u₀ _ σ_new τ₀ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih hc with (⟨id, v, hg, hv⟩ | ⟨B, hB, v, hv, hcv⟩) | ⟨u, hm⟩
    · by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg; cases hg
        simp only [nestedValContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hv
        exact .inr ⟨u₀, by simp [hv.1, hv.2]⟩
      · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, v, hg, hv⟩)
    · exact .inl (.inr ⟨B, hB, v, hv, hcv⟩)
    · exact .inr ⟨u, .tail _ hm⟩
  | @mutBorrowPending _ _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih hc with (⟨id, v, hg, hv⟩ | ⟨B, hB, v, hv, hcv⟩) | ⟨u, hm⟩
    · rw [State.resolvePendingLoanProjs_vars] at hg
      by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg; cases hg
        simp only [nestedValContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hv
        exact .inr ⟨u₀, by simp [hv.1, hv.2]⟩
      · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, v, hg, hv⟩)
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      exact .inl (.inr ⟨B₀, hB₀, v, hv, hcv⟩)
    · exact .inr ⟨u, .tail _ hm⟩

theorem ReleaseAbsValsNestedI.keyPres_fresh_nodup {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs) :
    (kpPairs.map Prod.snd).Nodup ∧ (∀ p ∈ kpPairs, Ω₀.FreshSym p.2) := by
  induction hrel with
  | nil => exact ⟨.nil, fun _ h => by cases h⟩
  | plain _ _ ih => exact ih
  | @sharedBorrow Ω _ ℓ₀ τ₀ _ u₀ _ _ _ _ hfresh _ ih =>
    rcases ih with ⟨hnd, hfs⟩
    refine ⟨hnd, fun p hp hc => hfs p hp ?_⟩
    rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hcs⟩
    · by_cases he : id = .unnamed u₀
      · subst he; rw [hfresh] at hg; cases hg
      · exact .inl ⟨id, v, by simpa [State.set_ne _ _ he] using hg, hcv⟩
    · exact .inr ⟨B, hB, hcs⟩
  | @mutBorrow Ω _ _ _ _ u₀ σ₀ τ₀ _ _ _ _ hfresh _ _ _ _ _ _ _ ih =>
    rcases ih with ⟨hnd, hfs⟩
    refine ⟨hnd, fun p hp hc => hfs p hp ?_⟩
    rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hcs⟩
    · by_cases he : id = .unnamed u₀
      · subst he; rw [hfresh] at hg; cases hg
      · exact .inl ⟨id, v, by simpa [State.set_ne _ _ he] using hg, hcv⟩
    · exact .inr ⟨B, hB, hcs⟩
  | @mutBorrowKeyPres Ω _ ℓ₀ u₀ σ_old σ_new τ₀ _ _ _ _ _ _ hfresh hfs _ _ _ ih =>
    rcases ih with ⟨hnd, hfs'⟩
    have hlook : (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ_new τ₀))) (.unnamed u₀) =
        some (.borrowMut ℓ₀ (.symB σ_new τ₀)) := by simp [State.set_apply]
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, fun p hp => ?_⟩
    · obtain ⟨q, hqm, hq⟩ := List.mem_map.mp hm
      apply hfs' q hqm
      exact .inl ⟨.unnamed u₀, _, hlook, by simp [Val.containsSym, hq]⟩
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact hfs
      · intro hc; apply hfs' p hp'
        rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hcs⟩
        · by_cases he : id = .unnamed u₀
          · subst he; rw [hfresh] at hg; cases hg
          · exact .inl ⟨id, v, by simpa [State.set_ne _ _ he] using hg, hcv⟩
        · exact .inr ⟨B, hB, hcs⟩
  | @mutBorrowPending Ω _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ hfresh _ _ _ _ ih =>
    rcases ih with ⟨hnd, hfs⟩
    refine ⟨hnd, fun p hp hc => hfs p hp ?_⟩
    rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hcs⟩
    · by_cases he : id = .unnamed u₀
      · subst he; rw [hfresh] at hg; cases hg
      · exact .inl ⟨id, v, by simpa [State.resolvePendingLoanProjs_vars, State.set_ne _ _ he] using hg, hcv⟩
    · exact .inr ⟨{ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ₀ σ_new) },
        List.mem_map.mpr ⟨B, hB, rfl⟩, by
        simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym,
          Bool.or_eq_true, List.any_eq_true] at hcs ⊢
        rcases hcs with ⟨v, hv, hcv⟩ | ⟨q, hq, hcq⟩
        · exact .inl ⟨v, hv, hcv⟩
        · exact .inr ⟨AbsProj.resolvePendingLoan ℓ₀ σ_new q, List.mem_map.mpr ⟨q, hq, rfl⟩,
            absProj_resolvePendingLoan_containsSym_mono hcq⟩⟩

private theorem State.containsValsSym_resolvePendingLoanProjs (Ω : State) (ℓ : Loan)
    (σ_new σ : SymId) :
    (Ω.resolvePendingLoanProjs ℓ σ_new).containsValsSym σ ↔ Ω.containsValsSym σ := by
  simp only [State.containsValsSym, State.resolvePendingLoanProjs, State.get?]
  constructor
  · rintro (⟨id, v, hg, hcv⟩ | ⟨B, hB, hvs⟩)
    · exact .inl ⟨id, v, hg, hcv⟩
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      exact .inr ⟨B₀, hB₀, hvs⟩
  · rintro (⟨id, v, hg, hcv⟩ | ⟨B, hB, hvs⟩)
    · exact .inl ⟨id, v, hg, hcv⟩
    · exact .inr ⟨{ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) },
        List.mem_map.mpr ⟨B, hB, rfl⟩, hvs⟩

private theorem resolvePendingLoan_filterMap_projBorrowsSlotData? (ℓ₀ : Loan) (σ_new : SymId)
    (ps : List AbsProj) :
    (ps.map (AbsProj.resolvePendingLoan ℓ₀ σ_new)).filterMap AbsProj.projBorrowsSlotData? =
      ps.filterMap AbsProj.projBorrowsSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons]
    cases p with
    | pendingProjLoans ℓp _ _ =>
      by_cases he : ℓp = ℓ₀ <;>
        simp only [AbsProj.resolvePendingLoan, beq_iff_eq, he, ↓reduceIte,
          AbsProj.projBorrowsSlotData?, ih]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [AbsProj.resolvePendingLoan]; rw [ih]

private theorem resolvePendingLoan_filterMap_pendingProjBorrowsSlotData? (ℓ₀ : Loan) (σ_new : SymId)
    (ps : List AbsProj) :
    (ps.map (AbsProj.resolvePendingLoan ℓ₀ σ_new)).filterMap AbsProj.pendingProjBorrowsSlotData? =
      ps.filterMap AbsProj.pendingProjBorrowsSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons]
    cases p with
    | pendingProjLoans ℓp _ _ =>
      by_cases he : ℓp = ℓ₀ <;>
        simp only [AbsProj.resolvePendingLoan, beq_iff_eq, he, ↓reduceIte,
          AbsProj.pendingProjBorrowsSlotData?, ih]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [AbsProj.resolvePendingLoan]; rw [ih]

private theorem resolvePendingLoan_countP_projBorrows (ℓ₀ : Loan) (σ_new s : SymId) (ps : List AbsProj) :
    (ps.map (AbsProj.resolvePendingLoan ℓ₀ σ_new)).countP (fun q => q.isProjBorrows && (q.symId == s)) =
      ps.countP (fun q => q.isProjBorrows && (q.symId == s)) := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, List.countP_cons, List.countP_cons]
    cases q with
    | pendingProjLoans ℓq τq Rq =>
      by_cases he : (ℓq == ℓ₀) = true
      · simp only [AbsProj.resolvePendingLoan, he, ↓reduceIte]
        have h1 : (AbsProj.projLoans σ_new τq Rq).isProjBorrows = Bool.false := rfl
        have h2 : (AbsProj.pendingProjLoans ℓq τq Rq).isProjBorrows = Bool.false := rfl
        rw [ih, h1, h2]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · simp only [AbsProj.resolvePendingLoan, Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]; rw [ih]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [AbsProj.resolvePendingLoan]; rw [ih]; rfl

private theorem resolvePendingLoan_countP_projLoans_le (ℓ₀ : Loan) (σ_new s : SymId) (ps : List AbsProj) :
    ps.countP (fun q => q.isProjLoans && (q.symId == s)) ≤
      (ps.map (AbsProj.resolvePendingLoan ℓ₀ σ_new)).countP (fun q => q.isProjLoans && (q.symId == s)) := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons q qs ih =>
    rw [List.map_cons, List.countP_cons, List.countP_cons]
    cases q with
    | pendingProjLoans ℓq τq Rq =>
      by_cases he : (ℓq == ℓ₀) = true
      · simp only [AbsProj.resolvePendingLoan, he, ↓reduceIte]
        have h2 : (AbsProj.pendingProjLoans ℓq τq Rq).isProjLoans = Bool.false := rfl
        rw [h2]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact Nat.le_trans ih (Nat.le_add_right _ _)
      · simp only [AbsProj.resolvePendingLoan, he]
        exact Nat.add_le_add_right ih _
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [AbsProj.resolvePendingLoan]; exact Nat.add_le_add_right ih _

def renameProjLoans (σ_old σ_new : SymId) : AbsProj → AbsProj
  | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
  | p => p

private theorem renameProjLoans_filterMap_projBorrows (σ_old σ_new : SymId) (ps : List AbsProj) :
    (ps.map (renameProjLoans σ_old σ_new)).filterMap AbsProj.projBorrowsSlotData? =
      ps.filterMap AbsProj.projBorrowsSlotData? := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons]
    cases q with
    | projLoans σ' _ _ =>
      by_cases hσ : σ' = σ_old <;>
        simp only [renameProjLoans, beq_iff_eq, hσ, ↓reduceIte, AbsProj.projBorrowsSlotData?, ih]
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [renameProjLoans]; rw [ih]

private theorem renameProjLoans_filterMap_pendingProjLoans (σ_old σ_new : SymId) (ps : List AbsProj) :
    (ps.map (renameProjLoans σ_old σ_new)).filterMap AbsProj.pendingProjLoansSlotData? =
      ps.filterMap AbsProj.pendingProjLoansSlotData? := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons]
    cases q with
    | projLoans σ' _ _ =>
      by_cases hσ : σ' = σ_old <;>
        simp only [renameProjLoans, beq_iff_eq, hσ, ↓reduceIte, AbsProj.pendingProjLoansSlotData?, ih]
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [renameProjLoans]; rw [ih]

private theorem renameProjLoans_filterMap_pendingProjBorrows (σ_old σ_new : SymId) (ps : List AbsProj) :
    (ps.map (renameProjLoans σ_old σ_new)).filterMap AbsProj.pendingProjBorrowsSlotData? =
      ps.filterMap AbsProj.pendingProjBorrowsSlotData? := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons]
    cases q with
    | projLoans σ' _ _ =>
      by_cases hσ : σ' = σ_old <;>
        simp only [renameProjLoans, beq_iff_eq, hσ, ↓reduceIte, AbsProj.pendingProjBorrowsSlotData?, ih]
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [renameProjLoans]; rw [ih]

private theorem renameProjLoans_countP_projBorrows (σ_old σ_new s : SymId) (ps : List AbsProj) :
    (ps.map (renameProjLoans σ_old σ_new)).countP (fun q => q.isProjBorrows && (q.symId == s)) =
      ps.countP (fun q => q.isProjBorrows && (q.symId == s)) := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, List.countP_cons, List.countP_cons]
    cases q with
    | projLoans σ' τ' R' =>
      by_cases hσ : σ' = σ_old
      · subst hσ
        simp only [renameProjLoans, beq_self_eq_true, ↓reduceIte]
        have h1 : (AbsProj.projLoans σ_new τ' R').isProjBorrows = Bool.false := rfl
        have h2 : (AbsProj.projLoans σ' τ' R').isProjBorrows = Bool.false := rfl
        rw [ih, h1, h2]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · simp only [renameProjLoans, beq_iff_eq, hσ, ↓reduceIte]; rw [ih]
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [renameProjLoans]; rw [ih]; rfl

private theorem renameProjLoans_countP_projLoans_ne (σ_old σ_new s : SymId)
    (hne1 : s ≠ σ_old) (hne2 : s ≠ σ_new) (ps : List AbsProj) :
    (ps.map (renameProjLoans σ_old σ_new)).countP (fun q => q.isProjLoans && (q.symId == s)) =
      ps.countP (fun q => q.isProjLoans && (q.symId == s)) := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, List.countP_cons, List.countP_cons]
    cases q with
    | projLoans σ' τ' R' =>
      by_cases hσ : σ' = σ_old
      · subst hσ
        simp only [renameProjLoans, beq_self_eq_true, ↓reduceIte]
        have h1 : ((AbsProj.projLoans σ_new τ' R').symId == s) = Bool.false :=
          beq_false_of_ne hne2.symm
        have h2 : ((AbsProj.projLoans σ' τ' R').symId == s) = Bool.false :=
          beq_false_of_ne hne1.symm
        rw [ih, h1, h2]
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · simp only [renameProjLoans, beq_iff_eq, hσ, ↓reduceIte]; rw [ih]
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [renameProjLoans]; rw [ih]; rfl

private theorem renameProjLoans_filterMap_projLoans_nodup (σ_old σ_new : SymId) {ps : List AbsProj}
    (hnd : (ps.filterMap AbsProj.projLoansSlotData?).Nodup)
    (hfr : ∀ τ' R', AbsProj.projLoans σ_new τ' R' ∉ ps) :
    ((ps.map (renameProjLoans σ_old σ_new)).filterMap AbsProj.projLoansSlotData?).Nodup := by
  induction ps with
  | nil => exact .nil
  | cons q qs ih =>
    have ih_res := ih (nodup_filterMap_tail hnd) (fun τ' R' h => hfr τ' R' (.tail _ h))
    rw [List.map_cons, List.filterMap_cons]
    cases q with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      simpa [renameProjLoans, AbsProj.projLoansSlotData?] using ih_res
    | projLoans σ' τ' R' =>
      rw [List.filterMap_cons] at hnd
      by_cases hσ : σ' = σ_old
      · subst hσ; simp only [renameProjLoans, beq_self_eq_true, ↓reduceIte]
        cases hg : giveBackDataTy? R' τ' with
        | none => simpa [AbsProj.projLoansSlotData?, hg] using ih_res
        | some dty =>
          simp only [AbsProj.projLoansSlotData?, hg, Option.map_some, List.nodup_cons] at hnd ⊢
          refine ⟨fun hm => ?_, ih_res⟩
          rw [List.mem_filterMap] at hm; obtain ⟨x, hx, hxq⟩ := hm
          obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
          cases x₀ with
          | projLoans σ'' τ'' R'' =>
            by_cases hσ'' : σ'' = σ'
            · subst hσ''
              simp only [renameProjLoans, beq_self_eq_true, ↓reduceIte,
                AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hxq
              rcases hxq with ⟨dty'', hg'', hEq⟩
              rcases Prod.mk.inj hEq with ⟨hSk, rfl⟩
              have hR : R'' = R' := by injection hSk
              subst hR
              exact hnd.1 (List.mem_filterMap.mpr
                ⟨.projLoans σ'' τ'' R'', hx₀, by simp [AbsProj.projLoansSlotData?, hg'']⟩)
            · simp only [renameProjLoans, beq_iff_eq, hσ'', ↓reduceIte,
                AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hxq
              rcases hxq with ⟨_, _, hEq⟩
              have hσ_eq : σ'' = σ_new := by injection (Prod.mk.inj hEq).1
              subst hσ_eq
              exact hfr τ'' R'' (.tail _ hx₀)
          | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
            simp [renameProjLoans, AbsProj.projLoansSlotData?] at hxq
      · simp only [renameProjLoans, beq_iff_eq, hσ, ↓reduceIte]
        cases hg : giveBackDataTy? R' τ' with
        | none => simpa [AbsProj.projLoansSlotData?, hg] using ih_res
        | some dty =>
          simp only [AbsProj.projLoansSlotData?, hg, Option.map_some, List.nodup_cons] at hnd ⊢
          refine ⟨fun hm => ?_, ih_res⟩
          rw [List.mem_filterMap] at hm; obtain ⟨x, hx, hxq⟩ := hm
          obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
          cases x₀ with
          | projLoans σ'' τ'' R'' =>
            by_cases hσ'' : σ'' = σ_old
            · subst hσ''
              simp only [renameProjLoans, beq_self_eq_true, ↓reduceIte,
                AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hxq
              rcases hxq with ⟨_, _, hEq⟩
              cases (Prod.mk.inj hEq).1
              exact hfr τ' R' (.head _)
            · simp only [renameProjLoans, beq_iff_eq, hσ'', ↓reduceIte] at hxq
              exact hnd.1 (List.mem_filterMap.mpr ⟨.projLoans σ'' τ'' R'', hx₀, hxq⟩)
          | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
            simp [renameProjLoans, AbsProj.projLoansSlotData?] at hxq

structure NestedProjStepWF (Ω : State) : Prop where
  allUnique : Ω.AllUniqueAbs
  inSlotNodup : ∀ A ∈ Ω.abs, A.inSlotData.Nodup
  outSlotNodup : ∀ A ∈ Ω.abs, A.outSlotData.Nodup
  pendingInSlotNodup : ∀ A ∈ Ω.abs, A.pendingProjLoansData.Nodup
  pendingOutSlotNodup : ∀ A ∈ Ω.abs, A.pendingProjBorrowsData.Nodup
  keyPresUnique : ∀ A ∈ Ω.abs, ∀ ℓ₁ σ τ₁, AbsProj.keyPres ℓ₁ σ τ₁ ∈ A.projs →
    ∀ B ∈ Ω.abs, ∀ ℓ₂ τ₂, AbsProj.keyPres ℓ₂ σ τ₂ ∈ B.projs → τ₁ = τ₂
  keyPresUniqueAbs : ∀ A ∈ Ω.abs, ∀ ℓ₁ σ τ₁, AbsProj.keyPres ℓ₁ σ τ₁ ∈ A.projs →
    ∀ B ∈ Ω.abs, ∀ ℓ₂ τ₂, AbsProj.keyPres ℓ₂ σ τ₂ ∈ B.projs → A.absId = B.absId
  keyPresUniqueLoan : ∀ A ∈ Ω.abs, ∀ ℓ₁ σ τ₁, AbsProj.keyPres ℓ₁ σ τ₁ ∈ A.projs →
    ∀ ℓ₂ τ₂, AbsProj.keyPres ℓ₂ σ τ₂ ∈ A.projs → ℓ₁ = ℓ₂
  noKeyPresInValSyms : ∀ A ∈ Ω.abs, ∀ ℓ σ τ, AbsProj.keyPres ℓ σ τ ∈ A.projs →
    ¬ Ω.containsValsSym σ
  keyPresHasMoreProjLoans : ∀ A ∈ Ω.abs, ∀ ℓ σ τ, AbsProj.keyPres ℓ σ τ ∈ A.projs →
    (Ω.abs.map fun B => B.projs.countP fun q => q.isProjBorrows && (q.symId == σ)).sum <
      (Ω.abs.map fun B => B.projs.countP fun q => q.isProjLoans && (q.symId == σ)).sum

theorem ReleaseAbsValsNestedI.preserves_nestedProjStepWF {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    (hwf : NestedProjStepWF Ω₀) : NestedProjStepWF Ω' := by
  have noVals_set : ∀ (Ω : State) (u : Unnamed) (w : Val) (s : SymId),
      Ω (.unnamed u) = none → ¬ Ω.containsValsSym s → w.containsSym s = Bool.false →
      ¬ (Ω.set (.unnamed u) w).containsValsSym s := by
    intro Ω u w s hnone hnv hws hc
    apply hnv
    rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hvs⟩
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg; rw [hws] at hcv; cases hcv
      · rw [State.set_ne _ _ he] at hg; exact .inl ⟨id, v, hg, hcv⟩
    · exact .inr ⟨B, hB, hvs⟩
  have hfs_noSym : ∀ (Ω : State) (B : RegionAbs) (s : SymId),
      Ω.FreshSym s → B ∈ Ω.abs → ∀ p ∈ B.projs, p.containsSym s = Bool.false := by
    intro Ω B s hfs hB p hp
    cases hc : p.containsSym s
    · rfl
    · exfalso; apply hfs; refine .inr ⟨B, hB, ?_⟩
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨p, hp, hc⟩
  induction hrel with
  | nil => exact hwf
  | plain _ _ ih => exact ih hwf
  | @sharedBorrow Ω _ ℓ₀ τ₀ _ u₀ _ _ _ _ hfresh _ ih =>
    refine ih ⟨hwf.allUnique, hwf.inSlotNodup, hwf.outSlotNodup,
      hwf.pendingInSlotNodup, hwf.pendingOutSlotNodup,
      hwf.keyPresUnique, hwf.keyPresUniqueAbs, hwf.keyPresUniqueLoan,
      fun A hA ℓ s τ hkp => noVals_set Ω u₀ (.borrowShr ℓ₀ τ₀) s hfresh (hwf.noKeyPresInValSyms A hA ℓ s τ hkp) rfl,
      hwf.keyPresHasMoreProjLoans⟩
  | @mutBorrow Ω _ ℓ₀ _ _ u₀ σ₀ τ₀ _ _ _ _ hfresh hfs _ _ _ _ _ _ ih =>
    refine ih ⟨hwf.allUnique, hwf.inSlotNodup, hwf.outSlotNodup,
      hwf.pendingInSlotNodup, hwf.pendingOutSlotNodup,
      hwf.keyPresUnique, hwf.keyPresUniqueAbs, hwf.keyPresUniqueLoan,
      fun A hA ℓ s τ hkp => ?_, hwf.keyPresHasMoreProjLoans⟩
    have hne : s ≠ σ₀ := fun he => by
      subst he
      have h0 := hfs_noSym Ω A s hfs hA (.keyPres ℓ s τ) hkp
      simp [AbsProj.containsSym] at h0
    exact noVals_set Ω u₀ (.borrowMut ℓ₀ (.sym σ₀ τ₀)) s hfresh
      (hwf.noKeyPresInValSyms A hA ℓ s τ hkp) (by simp [Val.containsSym, hne])
  | @mutBorrowKeyPres Ω _ ℓ₀ u₀ _ σ_new τ₀ _ _ _ _ _ _ hfresh hfs _ _ _ ih =>
    refine ih ⟨hwf.allUnique, hwf.inSlotNodup, hwf.outSlotNodup,
      hwf.pendingInSlotNodup, hwf.pendingOutSlotNodup,
      hwf.keyPresUnique, hwf.keyPresUniqueAbs, hwf.keyPresUniqueLoan,
      fun A hA ℓ s τ hkp => ?_, hwf.keyPresHasMoreProjLoans⟩
    have hne : s ≠ σ_new := fun he => by
      subst he
      have h0 := hfs_noSym Ω A s hfs hA (.keyPres ℓ s τ) hkp
      simp [AbsProj.containsSym] at h0
    exact noVals_set Ω u₀ (.borrowMut ℓ₀ (.symB σ_new τ₀)) s hfresh
      (hwf.noKeyPresInValSyms A hA ℓ s τ hkp) (by simp [Val.containsSym, hne])
  | @mutBorrowPending Ω _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ hfresh hfs _ _ _ ih =>
    refine ih ?_
    have hkey : ∀ A ∈ Ω.abs, ∀ ℓ s τ, AbsProj.keyPres ℓ s τ ∈ A.projs → s ≠ σ_new := fun A hA ℓ s τ hkp he => by
      subst he
      have h0 := hfs_noSym Ω A s hfs hA (.keyPres ℓ s τ) hkp
      simp [AbsProj.containsSym] at h0
    have hout_eq : ∀ B : RegionAbs,
        ({ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ₀ σ_new) } : RegionAbs).outSlotData =
        B.outSlotData := fun B => by
      dsimp only [RegionAbs.outSlotData, RegionAbs.projBorrowsData]
      congr 1; exact resolvePendingLoan_filterMap_projBorrowsSlotData? ℓ₀ σ_new B.projs
    have hpout_eq : ∀ B : RegionAbs,
        ({ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ₀ σ_new) } : RegionAbs).pendingProjBorrowsData =
        B.pendingProjBorrowsData := fun B =>
      resolvePendingLoan_filterMap_pendingProjBorrowsSlotData? ℓ₀ σ_new B.projs
    refine ⟨?_, fun B' hB' => ?_, fun B' hB' => ?_, fun B' hB' => ?_, fun B' hB' => ?_,
      fun A' hA' ℓ₁ s τ₁ hkp₁ B' hB' ℓ₂ τ₂ hkp₂ => ?_,
      fun A' hA' ℓ₁ s τ₁ hkp₁ B' hB' ℓ₂ τ₂ hkp₂ => ?_,
      fun A' hA' ℓ₁ s τ₁ hkp₁ ℓ₂ τ₂ hkp₂ => ?_,
      fun A' hA' ℓ s τ hkp => ?_,
      fun A' hA' ℓ s τ hkp => ?_⟩
    · unfold State.AllUniqueAbs
      have := hwf.allUnique; unfold State.AllUniqueAbs at this
      simpa [State.resolvePendingLoanProjs, List.map_map, Function.comp_def] using this
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      exact RegionAbs.resolvePending_inSlotData_nodup (hfs_noSym Ω B σ_new hfs hB)
        (hwf.inSlotNodup B hB) (hwf.pendingInSlotNodup B hB)
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      rw [hout_eq B]; exact hwf.outSlotNodup B hB
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      exact RegionAbs.resolvePending_pendingProjLoansData_nodup (hwf.pendingInSlotNodup B hB)
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      rw [hpout_eq B]; exact hwf.pendingOutSlotNodup B hB
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      obtain ⟨p₁, hp₁, hp₁e⟩ := List.mem_map.mp hkp₁
      obtain ⟨p₂, hp₂, hp₂e⟩ := List.mem_map.mp hkp₂
      rw [absProj_resolvePendingLoan_keyPres] at hp₁e hp₂e; subst hp₁e; subst hp₂e
      exact hwf.keyPresUnique A hA ℓ₁ s τ₁ hp₁ B hB ℓ₂ τ₂ hp₂
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      obtain ⟨p₁, hp₁, hp₁e⟩ := List.mem_map.mp hkp₁
      obtain ⟨p₂, hp₂, hp₂e⟩ := List.mem_map.mp hkp₂
      rw [absProj_resolvePendingLoan_keyPres] at hp₁e hp₂e; subst hp₁e; subst hp₂e
      exact hwf.keyPresUniqueAbs A hA ℓ₁ s τ₁ hp₁ B hB ℓ₂ τ₂ hp₂
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨p₁, hp₁, hp₁e⟩ := List.mem_map.mp hkp₁
      obtain ⟨p₂, hp₂, hp₂e⟩ := List.mem_map.mp hkp₂
      rw [absProj_resolvePendingLoan_keyPres] at hp₁e hp₂e; subst hp₁e; subst hp₂e
      exact hwf.keyPresUniqueLoan A hA ℓ₁ s τ₁ hp₁ ℓ₂ τ₂ hp₂
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hkp
      rw [absProj_resolvePendingLoan_keyPres] at hpe; subst hpe
      rw [State.containsValsSym_resolvePendingLoanProjs]
      exact noVals_set Ω u₀ (.borrowMut ℓ₀ (.symB σ_new τ_in)) s hfresh
        (hwf.noKeyPresInValSyms A hA ℓ s τ hp) (by simp [Val.containsSym, hkey A hA ℓ s τ hp])
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hkp
      rw [absProj_resolvePendingLoan_keyPres] at hpe; subst hpe
      have hmore := hwf.keyPresHasMoreProjLoans A hA ℓ s τ hp
      have hsum_pb : ((Ω.resolvePendingLoanProjs ℓ₀ σ_new).abs.map fun B =>
          B.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum =
          (Ω.abs.map fun B => B.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum := by
        simp only [State.resolvePendingLoanProjs, List.map_map]
        congr 1; exact List.map_congr_left fun C _ => resolvePendingLoan_countP_projBorrows ℓ₀ σ_new s C.projs
      have hsum_pl : (Ω.abs.map fun B => B.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum ≤
          ((Ω.resolvePendingLoanProjs ℓ₀ σ_new).abs.map fun B =>
            B.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum := by
        simp only [State.resolvePendingLoanProjs, List.map_map, Function.comp_def]
        clear hmore hp hA
        induction Ω.abs with
        | nil => exact Nat.le_refl 0
        | cons C Cs ihc =>
          simp only [List.map_cons, List.sum_cons]
          have := resolvePendingLoan_countP_projLoans_le ℓ₀ σ_new s C.projs
          omega
      have hset_abs : (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ_new τ_in))).abs = Ω.abs := rfl
      simp only [State.resolvePendingLoanProjs, hset_abs] at hsum_pb hsum_pl ⊢
      omega

theorem findAbs?_absId {Ω : State} {aid : AbsId} {A : RegionAbs}
    (h : Ω.findAbs? aid = some A) : A.absId = aid := by
  dsimp only [State.findAbs?] at h
  exact beq_iff_eq.mp (List.find?_some (p := fun (B : RegionAbs) => B.absId == aid) h)

private theorem list_sum_countP_updateAbsProjs {Ω : State} {ancId : AbsId} {A_anc : RegionAbs}
    {newProjs : List AbsProj} (f : AbsProj → Bool)
    (hall : Ω.AllUniqueAbs) (hanc : Ω.findAbs? ancId = some A_anc) :
    ((Ω.updateAbsProjs ancId newProjs).abs.map fun B => B.projs.countP f).sum + A_anc.projs.countP f =
      (Ω.abs.map fun B => B.projs.countP f).sum + newProjs.countP f := by
  have hmem := List.mem_of_find?_eq_some hanc
  have hid : A_anc.absId = ancId := findAbs?_absId hanc
  unfold State.AllUniqueAbs at hall
  simp only [State.updateAbsProjs, List.map_map, Function.comp_def]
  generalize hAs : Ω.abs = As at hall hmem ⊢
  clear hAs hanc
  induction As with
  | nil => cases hmem
  | cons C Cs ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hC : C.absId = ancId
    · have hCA : C = A_anc := abs_eq_of_nodup hall (.head _) hmem (hC.trans hid.symm)
      subst C
      have hCbeq : (A_anc.absId == ancId) = Bool.true := beq_iff_eq.mpr hid
      simp only [hCbeq, ↓reduceIte]
      have hrest : Cs.map (fun B => (if (B.absId == ancId) = true then { B with projs := newProjs } else B).projs.countP f) =
          Cs.map (fun B => B.projs.countP f) := by
        refine List.map_congr_left fun D hD => ?_
        have hDne : D.absId ≠ ancId := fun he => by
          rw [List.map_cons, List.nodup_cons] at hall
          exact hall.1 (by rw [hid, ← he]; exact List.mem_map_of_mem hD)
        simp [beq_iff_eq, hDne]
      rw [hrest]; omega
    · have hCbeq : (C.absId == ancId) = Bool.false := by
        cases h1 : C.absId == ancId <;> simp_all
      simp only [hCbeq, Bool.false_eq_true, ↓reduceIte]
      have hmem' : A_anc ∈ Cs := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd hid hC
        · exact h
      have ih' := ih (List.nodup_cons.mp hall).2 hmem'
      omega

private theorem snd_nodup_eq_fst {ks : List (SymId × SymId)} (hnd : (ks.map Prod.snd).Nodup)
    {a b c : SymId} (ha : (a, c) ∈ ks) (hb : (b, c) ∈ ks) : a = b := by
  induction ks with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with hbe | hb'
    · exact (Prod.mk.inj hbe).1.symm
    · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(b, c), hb', rfl⟩)
    · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(a, c), ha', hbe ▸ rfl⟩)
    · exact ih hnd.2 ha' hb'

private theorem nestedProjStepWF_of_drop_projLoan
    {Ω : State} {ancId : AbsId} {A_anc : RegionAbs} {pre suf ps_tail : List AbsProj}
    {σ : SymId} {τ_c τ' : Ty} {R_c R' : List RegionVar} {kpPairs : List (SymId × SymId)}
    (hwf : NestedProjStepWF Ω) (hanc : Ω.findAbs? ancId = some A_anc)
    (hprojs : A_anc.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (hno_kp_orig : ∀ B₀ ∈ Ω.abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B₀.projs →
      ∀ p ∈ kpPairs, s ≠ p.1 ∧ s ≠ p.2)
    (hkp_state : ∀ p ∈ kpPairs,
      (∀ B ∈ Ω.abs, ∀ τ'' R'', AbsProj.projLoans p.2 τ'' R'' ∉ B.projs) ∨
      (∀ B ∈ Ω.abs, ∀ τ'' R'', AbsProj.projLoans p.1 τ'' R'' ∉ B.projs))
    (hkp_more : ∀ B ∈ Ω.abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B.projs →
      (Ω.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum +
        ((AbsProj.projBorrows σ τ_c R_c :: ps_tail).countP (fun q => q.isProjBorrows && (q.symId == s))) <
      (Ω.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum) :
    let Ω₁ := Ω.updateAbsProjs ancId (pre ++ suf)
    NestedProjStepWF Ω₁ ∧
    (∀ B₀ ∈ Ω₁.abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B₀.projs →
      ∀ p ∈ kpPairs, s ≠ p.1 ∧ s ≠ p.2) ∧
    (∀ p ∈ kpPairs,
      (∀ B ∈ Ω₁.abs, ∀ τ'' R'', AbsProj.projLoans p.2 τ'' R'' ∉ B.projs) ∨
      (∀ B ∈ Ω₁.abs, ∀ τ'' R'', AbsProj.projLoans p.1 τ'' R'' ∉ B.projs)) ∧
    (∀ B ∈ Ω₁.abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B.projs →
      (Ω₁.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum +
        ps_tail.countP (fun q => q.isProjBorrows && (q.symId == s)) <
      (Ω₁.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum) := by
  intro Ω₁
  have hmem_anc : A_anc ∈ Ω.abs := List.mem_of_find?_eq_some hanc
  have hsub_anc : (pre ++ suf).Sublist A_anc.projs := by
    rw [hprojs]; exact List.Sublist.append (List.sublist_append_left _ _) (List.Sublist.refl _)
  have filterMap_sublist : ∀ {α β : Type _} (f : α → Option β) {xs ys : List α},
      xs.Sublist ys → (xs.filterMap f).Sublist (ys.filterMap f) := fun f xs ys hs => by
    induction hs with
    | slnil => exact .slnil
    | cons _ _ ih =>
      dsimp [List.filterMap]
      cases f _
      · exact ih
      · exact .cons _ ih
    | cons_cons _ _ ih =>
      dsimp [List.filterMap]
      cases f _
      · exact ih
      · exact .cons_cons _ ih
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs
    have : Ω₁.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
      simp only [Ω₁, State.updateAbsProjs, List.map_map, Function.comp_def]
      exact List.map_congr_left fun B _ => by split <;> rfl
    rw [this]; exact hwf.allUnique
  have hmem_orig : ∀ {B : RegionAbs}, B ∈ Ω₁.abs → ∃ B₀ ∈ Ω.abs,
      B₀.absId = B.absId ∧ B₀.vals = B.vals ∧ (∀ q, q ∈ B.projs → q ∈ B₀.projs) := by
    intro B hB
    have hid : A_anc.absId = ancId := findAbs?_absId hanc
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    by_cases hBeq : B₀.absId = ancId
    · have hBA : B₀ = A_anc := abs_eq_of_nodup hwf.allUnique hB₀ hmem_anc (hBeq.trans hid.symm)
      rw [hBA]
      simp only [beq_iff_eq, hid, ↓reduceIte]
      exact ⟨A_anc, hmem_anc, by first | rfl | exact hid, rfl, fun q hq => hsub_anc.mem hq⟩
    · simp only [beq_iff_eq, hBeq, ↓reduceIte]; exact ⟨B₀, hB₀, rfl, rfl, fun _ h => h⟩
  have hwf₁ : NestedProjStepWF Ω₁ := by
    have hid : A_anc.absId = ancId := findAbs?_absId hanc
    refine ⟨hall₁, fun B hB => ?_, fun B hB => ?_, fun B hB => ?_, fun B hB => ?_,
      fun A₁ hA₁ ℓ₁ s τ₁ hkp₁ B₁ hB₁ ℓ₂ τ₂ hkp₂ => ?_,
      fun A₁ hA₁ ℓ₁ s τ₁ hkp₁ B₁ hB₁ ℓ₂ τ₂ hkp₂ => ?_,
      fun A₁ hA₁ ℓ₁ s τ₁ hkp₁ ℓ₂ τ₂ hkp₂ => ?_,
      fun B hB ℓ s τ hkpB hc => ?_, fun B hB ℓ s τ hkpB => ?_⟩
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = ancId
      · have hBA : B₀ = A_anc := abs_eq_of_nodup hwf.allUnique hB₀ hmem_anc (hBeq.trans hid.symm)
        rw [hBA]; simp only [beq_iff_eq, hid, ↓reduceIte]
        have hs : ({ A_anc with projs := pre ++ suf } : RegionAbs).inSlotData.Sublist A_anc.inSlotData := by
          dsimp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData]
          exact List.Sublist.append (.refl _) (filterMap_sublist _ hsub_anc)
        exact hs.nodup (hwf.inSlotNodup A_anc hmem_anc)
      · simp [beq_iff_eq, hBeq, hwf.inSlotNodup B₀ hB₀]
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = ancId
      · have hBA : B₀ = A_anc := abs_eq_of_nodup hwf.allUnique hB₀ hmem_anc (hBeq.trans hid.symm)
        rw [hBA]; simp only [beq_iff_eq, hid, ↓reduceIte]
        dsimp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData]
        exact (List.Sublist.append (.refl _) (filterMap_sublist _ hsub_anc)).nodup (hwf.outSlotNodup A_anc hmem_anc)
      · simp [beq_iff_eq, hBeq, hwf.outSlotNodup B₀ hB₀]
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = ancId
      · have hBA : B₀ = A_anc := abs_eq_of_nodup hwf.allUnique hB₀ hmem_anc (hBeq.trans hid.symm)
        rw [hBA]; simp only [beq_iff_eq, hid, ↓reduceIte]
        exact (filterMap_sublist _ hsub_anc).nodup (hwf.pendingInSlotNodup A_anc hmem_anc)
      · simp [beq_iff_eq, hBeq, hwf.pendingInSlotNodup B₀ hB₀]
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = ancId
      · have hBA : B₀ = A_anc := abs_eq_of_nodup hwf.allUnique hB₀ hmem_anc (hBeq.trans hid.symm)
        rw [hBA]; simp only [beq_iff_eq, hid, ↓reduceIte]
        exact (filterMap_sublist _ hsub_anc).nodup (hwf.pendingOutSlotNodup A_anc hmem_anc)
      · simp [beq_iff_eq, hBeq, hwf.pendingOutSlotNodup B₀ hB₀]
    · obtain ⟨A₀, hA₀, _, _, hsubA⟩ := hmem_orig hA₁
      obtain ⟨B₀, hB₀, _, _, hsubB⟩ := hmem_orig hB₁
      exact hwf.keyPresUnique A₀ hA₀ ℓ₁ s τ₁ (hsubA _ hkp₁) B₀ hB₀ ℓ₂ τ₂ (hsubB _ hkp₂)
    · obtain ⟨A₀, hA₀, hidA, _, hsubA⟩ := hmem_orig hA₁
      obtain ⟨B₀, hB₀, hidB, _, hsubB⟩ := hmem_orig hB₁
      rw [← hidA, ← hidB]
      exact hwf.keyPresUniqueAbs A₀ hA₀ ℓ₁ s τ₁ (hsubA _ hkp₁) B₀ hB₀ ℓ₂ τ₂ (hsubB _ hkp₂)
    · obtain ⟨A₀, hA₀, _, _, hsubA⟩ := hmem_orig hA₁
      exact hwf.keyPresUniqueLoan A₀ hA₀ ℓ₁ s τ₁ (hsubA _ hkp₁) ℓ₂ τ₂ (hsubA _ hkp₂)
    · obtain ⟨B₀, hB₀, _, _, hsubB⟩ := hmem_orig hB
      apply hwf.noKeyPresInValSyms B₀ hB₀ ℓ s τ (hsubB _ hkpB)
      rcases hc with ⟨id, v, hg, hcv⟩ | ⟨C, hC, hvs⟩
      · exact .inl ⟨id, v, hg, hcv⟩
      · obtain ⟨C₀, hC₀, _, hvC, _⟩ := hmem_orig hC
        exact .inr ⟨C₀, hC₀, by simpa only [RegionAbs.containsValsSym, ← hvC] using hvs⟩
    · obtain ⟨B₀, hB₀, _, _, hsubB⟩ := hmem_orig hB
      have hmore := hkp_more B₀ hB₀ ℓ s τ (hsubB _ hkpB)
      have hpb_eq : (Ω₁.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum =
          (Ω.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum := by
        have h1 := list_sum_countP_updateAbsProjs (fun q => q.isProjBorrows && (q.symId == s))
          hwf.allUnique hanc (newProjs := pre ++ suf)
        have h2 : A_anc.projs.countP (fun q => q.isProjBorrows && (q.symId == s)) =
            (pre ++ suf).countP (fun q => q.isProjBorrows && (q.symId == s)) := by
          rw [hprojs]; simp [List.countP_append, AbsProj.isProjBorrows]
        dsimp only [Ω₁] at h1 ⊢; omega
      have hpl_step : (Ω.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum ≤
          (Ω₁.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum +
            (if (σ == s) = true then 1 else 0) := by
        have h1 := list_sum_countP_updateAbsProjs (fun q => q.isProjLoans && (q.symId == s))
          hwf.allUnique hanc (newProjs := pre ++ suf)
        have h2 : A_anc.projs.countP (fun q => q.isProjLoans && (q.symId == s)) =
            (pre ++ suf).countP (fun q => q.isProjLoans && (q.symId == s)) +
              (if (σ == s) = true then 1 else 0) := by
          rw [hprojs, List.countP_append, List.countP_append, List.countP_cons, List.countP_nil]
          simp [AbsProj.isProjLoans, AbsProj.symId]; omega
        dsimp only [Ω₁] at h1 ⊢; omega
      have hpb_hd : ((AbsProj.projBorrows σ τ_c R_c :: ps_tail).countP
          (fun q => q.isProjBorrows && (q.symId == s))) =
          (if (σ == s) = true then 1 else 0) +
            ps_tail.countP (fun q => q.isProjBorrows && (q.symId == s)) := by
        rw [List.countP_cons]; simp [AbsProj.isProjBorrows, AbsProj.symId]; omega
      omega
  refine ⟨hwf₁, fun B₀ hB₀ ℓ s t hkpB₀ => ?_, fun p hp => ?_, fun B hB ℓ s t hkpB => ?_⟩
  · obtain ⟨B₀', hB₀', _, _, hsubB⟩ := hmem_orig hB₀
    exact hno_kp_orig B₀' hB₀' ℓ s t (hsubB _ hkpB₀)
  · have mono : ∀ s, (∀ B ∈ Ω.abs, ∀ τ'' R'', AbsProj.projLoans s τ'' R'' ∉ B.projs) →
        (∀ B ∈ Ω₁.abs, ∀ τ'' R'', AbsProj.projLoans s τ'' R'' ∉ B.projs) := fun s hs B hB τ'' R'' hpl => by
      obtain ⟨B₀, hB₀, _, _, hsubB⟩ := hmem_orig hB
      exact hs B₀ hB₀ τ'' R'' (hsubB _ hpl)
    exact (hkp_state p hp).imp (mono p.2) (mono p.1)
  · obtain ⟨B₀, hB₀, _, _, hsubB⟩ := hmem_orig hB
    have hmore := hkp_more B₀ hB₀ ℓ s t (hsubB _ hkpB)
    have hpb_eq : (Ω₁.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum =
        (Ω.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum := by
      have h1 := list_sum_countP_updateAbsProjs (fun q => q.isProjBorrows && (q.symId == s))
        hwf.allUnique hanc (newProjs := pre ++ suf)
      have h2 : A_anc.projs.countP (fun q => q.isProjBorrows && (q.symId == s)) =
          (pre ++ suf).countP (fun q => q.isProjBorrows && (q.symId == s)) := by
        rw [hprojs]; simp [List.countP_append, AbsProj.isProjBorrows]
      dsimp only [Ω₁] at h1 ⊢; omega
    have hpl_step : (Ω.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum ≤
        (Ω₁.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum +
          (if (σ == s) = true then 1 else 0) := by
      have h1 := list_sum_countP_updateAbsProjs (fun q => q.isProjLoans && (q.symId == s))
        hwf.allUnique hanc (newProjs := pre ++ suf)
      have h2 : A_anc.projs.countP (fun q => q.isProjLoans && (q.symId == s)) =
          (pre ++ suf).countP (fun q => q.isProjLoans && (q.symId == s)) +
            (if (σ == s) = true then 1 else 0) := by
        rw [hprojs, List.countP_append, List.countP_append, List.countP_cons, List.countP_nil]
        simp [AbsProj.isProjLoans, AbsProj.symId]; omega
      dsimp only [Ω₁] at h1 ⊢; omega
    have hpb_hd : ((AbsProj.projBorrows σ τ_c R_c :: ps_tail).countP
        (fun q => q.isProjBorrows && (q.symId == s))) =
        (if (σ == s) = true then 1 else 0) +
          ps_tail.countP (fun q => q.isProjBorrows && (q.symId == s)) := by
      rw [List.countP_cons]; simp [AbsProj.isProjBorrows, AbsProj.symId]; omega
    omega

theorem ReleaseAbsProjsI.preserves_nestedProjStepWF
    {Ω₀ Ω' : State} {ps : List AbsProj} {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (hwf : NestedProjStepWF Ω₀)
    (hkp_nodup : (kpPairs.map Prod.snd).Nodup)
    (hkp_no_chain : ∀ p₁ ∈ kpPairs, ∀ p₂ ∈ kpPairs, p₁.2 ≠ p₂.1)
    (hno_kp_orig : ∀ B₀ ∈ Ω₀.abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B₀.projs →
      ∀ p ∈ kpPairs, s ≠ p.1 ∧ s ≠ p.2)
    (hkp_state : ∀ p ∈ kpPairs,
      (∀ B ∈ Ω₀.abs, ∀ τ' R', AbsProj.projLoans p.2 τ' R' ∉ B.projs) ∨
      (∀ B ∈ Ω₀.abs, ∀ τ' R', AbsProj.projLoans p.1 τ' R' ∉ B.projs))
    (hkp_more : ∀ B ∈ Ω₀.abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B.projs →
      (Ω₀.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum +
        ps.countP (fun q => q.isProjBorrows && (q.symId == s)) <
      (Ω₀.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum)
    (hrel : ReleaseAbsProjsI Ω₀ ps kpPairs Ω' links) :
    NestedProjStepWF Ω' := by
  induction hrel with
  | nil _ _ =>
    refine ⟨hwf.allUnique, hwf.inSlotNodup, hwf.outSlotNodup,
      hwf.pendingInSlotNodup, hwf.pendingOutSlotNodup,
      hwf.keyPresUnique, hwf.keyPresUniqueAbs, hwf.keyPresUniqueLoan,
      hwf.noKeyPresInValSyms, fun A hA ℓ s τ hkp => ?_⟩
    simpa using hkp_more A hA ℓ s τ hkp
  | @keyPres Ω Ω_out ℓ_kp σ_old σ_new τ_kp ps_tail kpPairs ancId A_anc _ hkp hanc huniq hhas huniqLender _ _ hrest ih =>
    let Ω₁ := Ω.updateAbsProjs ancId (A_anc.projs.map (renameProjLoans σ_old σ_new))
    have hmem_anc : A_anc ∈ Ω.abs := List.mem_of_find?_eq_some hanc
    have hid : A_anc.absId = ancId := findAbs?_absId hanc
    have hσ_new_noLoans : ∀ B ∈ Ω.abs, ∀ τ' R', AbsProj.projLoans σ_new τ' R' ∉ B.projs := by
      rcases hkp_state (σ_old, σ_new) hkp with hleft | hright
      · exact hleft
      · exfalso
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hhas
        obtain ⟨p, hp, hpl, hsym⟩ := hhas
        cases p with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hpl
        | projLoans s τ' R' => dsimp [AbsProj.symId] at hsym; subst hsym; exact hright A_anc hmem_anc τ' R' hp
    have hmem_orig : ∀ {B : RegionAbs}, B ∈ Ω₁.abs → ∃ B₀ ∈ Ω.abs,
        B₀.absId = B.absId ∧ B₀.vals = B.vals ∧
        (∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B.projs ↔ AbsProj.keyPres ℓ s t ∈ B₀.projs) := by
      intro B hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = ancId
      · have hBA : B₀ = A_anc := abs_eq_of_nodup hwf.allUnique hB₀ hmem_anc (hBeq.trans hid.symm)
        rw [hBA]; simp only [beq_iff_eq, hid, ↓reduceIte]
        refine ⟨A_anc, hmem_anc, by first | rfl | exact hid, rfl, fun ℓ s t => ?_⟩
        constructor
        · intro hp; obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
          cases q with
          | projLoans _ _ _ => dsimp [renameProjLoans] at hqe; split at hqe <;> cases hqe
          | keyPres _ _ _ => cases hqe; exact hq
          | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hqe
        · intro hp; exact List.mem_map.mpr ⟨.keyPres ℓ s t, hp, rfl⟩
      · simp only [beq_iff_eq, hBeq, ↓reduceIte]
        exact ⟨B₀, hB₀, rfl, rfl, fun _ _ _ => Iff.rfl⟩
    have hcounts_eq : ∀ s, s ≠ σ_old → s ≠ σ_new →
        (Ω₁.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum =
          (Ω.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum ∧
        (Ω₁.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum =
          (Ω.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum := fun s hne1 hne2 => by
      have h1 := list_sum_countP_updateAbsProjs (fun q => q.isProjBorrows && (q.symId == s))
        hwf.allUnique hanc (newProjs := A_anc.projs.map (renameProjLoans σ_old σ_new))
      have h2 := renameProjLoans_countP_projBorrows σ_old σ_new s A_anc.projs
      have h3 := list_sum_countP_updateAbsProjs (fun q => q.isProjLoans && (q.symId == s))
        hwf.allUnique hanc (newProjs := A_anc.projs.map (renameProjLoans σ_old σ_new))
      have h4 := renameProjLoans_countP_projLoans_ne σ_old σ_new s hne1 hne2 A_anc.projs
      dsimp only [Ω₁] at h1 h3 ⊢; exact ⟨by omega, by omega⟩
    have hwf₁ : NestedProjStepWF Ω₁ := {
      allUnique := by
        unfold State.AllUniqueAbs
        have : Ω₁.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
          simp only [Ω₁, State.updateAbsProjs, List.map_map, Function.comp_def]
          exact List.map_congr_left fun B _ => by split <;> rfl
        rw [this]; exact hwf.allUnique
      inSlotNodup := fun B hB => by
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases hBeq : B₀.absId = ancId
        · have hBA : B₀ = A_anc := abs_eq_of_nodup hwf.allUnique hB₀ hmem_anc (hBeq.trans hid.symm)
          rw [hBA]; simp only [beq_iff_eq, hid, ↓reduceIte]
          have hnd := hwf.inSlotNodup A_anc hmem_anc
          dsimp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData] at hnd ⊢
          rw [List.nodup_append] at hnd ⊢
          refine ⟨hnd.1, renameProjLoans_filterMap_projLoans_nodup σ_old σ_new hnd.2.1 (hσ_new_noLoans A_anc hmem_anc),
            fun a ha b hb heq => ?_⟩
          subst heq
          obtain ⟨p, _, hp⟩ := List.mem_map.mp ha
          change a ∈ ((A_anc.projs.map (renameProjLoans σ_old σ_new)).filterMap AbsProj.projLoansSlotData?) at hb
          rw [List.mem_filterMap] at hb; obtain ⟨x, hx, hxq⟩ := hb
          obtain ⟨x₀, _, rfl⟩ := List.mem_map.mp hx
          cases x₀ with
          | projLoans σ'' τ'' R'' =>
            dsimp [renameProjLoans] at hxq; split at hxq <;>
              simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hxq <;>
              rcases hxq with ⟨_, _, hEq⟩ <;> rw [← hEq] at hp <;> cases (Prod.mk.inj hp).1
          | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
            simp [renameProjLoans, AbsProj.projLoansSlotData?] at hxq
        · simp only [beq_iff_eq, hBeq, ↓reduceIte]; exact hwf.inSlotNodup B₀ hB₀
      outSlotNodup := fun B hB => by
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases hBeq : B₀.absId = ancId
        · have hBA : B₀ = A_anc := abs_eq_of_nodup hwf.allUnique hB₀ hmem_anc (hBeq.trans hid.symm)
          rw [hBA]; simp only [beq_iff_eq, hid, ↓reduceIte]
          dsimp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData]
          rw [renameProjLoans_filterMap_projBorrows]; exact hwf.outSlotNodup A_anc hmem_anc
        · simp [beq_iff_eq, hBeq, hwf.outSlotNodup B₀ hB₀]
      pendingInSlotNodup := fun B hB => by
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases hBeq : B₀.absId = ancId
        · have hBA : B₀ = A_anc := abs_eq_of_nodup hwf.allUnique hB₀ hmem_anc (hBeq.trans hid.symm)
          rw [hBA]; simp only [beq_iff_eq, hid, ↓reduceIte]
          dsimp only [RegionAbs.pendingProjLoansData]
          rw [renameProjLoans_filterMap_pendingProjLoans]; exact hwf.pendingInSlotNodup A_anc hmem_anc
        · simp [beq_iff_eq, hBeq, hwf.pendingInSlotNodup B₀ hB₀]
      pendingOutSlotNodup := fun B hB => by
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases hBeq : B₀.absId = ancId
        · have hBA : B₀ = A_anc := abs_eq_of_nodup hwf.allUnique hB₀ hmem_anc (hBeq.trans hid.symm)
          rw [hBA]; simp only [beq_iff_eq, hid, ↓reduceIte]
          dsimp only [RegionAbs.pendingProjBorrowsData]
          rw [renameProjLoans_filterMap_pendingProjBorrows]; exact hwf.pendingOutSlotNodup A_anc hmem_anc
        · simp [beq_iff_eq, hBeq, hwf.pendingOutSlotNodup B₀ hB₀]
      keyPresUnique := fun A₁ hA₁ ℓ₁ s τ₁ hkp₁ B₁ hB₁ ℓ₂ τ₂ hkp₂ => by
        obtain ⟨A₀, hA₀, _, _, hkpA⟩ := hmem_orig hA₁
        obtain ⟨B₀, hB₀, _, _, hkpB⟩ := hmem_orig hB₁
        exact hwf.keyPresUnique A₀ hA₀ ℓ₁ s τ₁ ((hkpA ℓ₁ s τ₁).mp hkp₁) B₀ hB₀ ℓ₂ τ₂ ((hkpB ℓ₂ s τ₂).mp hkp₂)
      keyPresUniqueAbs := fun A₁ hA₁ ℓ₁ s τ₁ hkp₁ B₁ hB₁ ℓ₂ τ₂ hkp₂ => by
        obtain ⟨A₀, hA₀, hidA, _, hkpA⟩ := hmem_orig hA₁
        obtain ⟨B₀, hB₀, hidB, _, hkpB⟩ := hmem_orig hB₁
        rw [← hidA, ← hidB]
        exact hwf.keyPresUniqueAbs A₀ hA₀ ℓ₁ s τ₁ ((hkpA ℓ₁ s τ₁).mp hkp₁) B₀ hB₀ ℓ₂ τ₂ ((hkpB ℓ₂ s τ₂).mp hkp₂)
      keyPresUniqueLoan := fun A₁ hA₁ ℓ₁ s τ₁ hkp₁ ℓ₂ τ₂ hkp₂ => by
        obtain ⟨A₀, hA₀, _, _, hkpA⟩ := hmem_orig hA₁
        exact hwf.keyPresUniqueLoan A₀ hA₀ ℓ₁ s τ₁ ((hkpA ℓ₁ s τ₁).mp hkp₁) ℓ₂ τ₂ ((hkpA ℓ₂ s τ₂).mp hkp₂)
      noKeyPresInValSyms := fun B hB ℓ s τ hkpB hc => by
        obtain ⟨B₀, hB₀, _, _, hkpB_eq⟩ := hmem_orig hB
        apply hwf.noKeyPresInValSyms B₀ hB₀ ℓ s τ ((hkpB_eq ℓ s τ).mp hkpB)
        rcases hc with ⟨id, v, hg, hcv⟩ | ⟨C, hC, hvs⟩
        · exact .inl ⟨id, v, hg, hcv⟩
        · obtain ⟨C₀, hC₀, _, hvC, _⟩ := hmem_orig hC
          exact .inr ⟨C₀, hC₀, by simpa only [RegionAbs.containsValsSym, ← hvC] using hvs⟩
      keyPresHasMoreProjLoans := fun B₁ hB₁ ℓ s t hkpB₁ => by
        obtain ⟨B₀, hB₀, _, _, hkpB⟩ := hmem_orig hB₁
        have hkpB₀ := (hkpB ℓ s t).mp hkpB₁
        have hmore := hwf.keyPresHasMoreProjLoans B₀ hB₀ ℓ s t hkpB₀
        have hne1 : s ≠ σ_old := (hno_kp_orig B₀ hB₀ ℓ s t hkpB₀ (σ_old, σ_new) hkp).1
        have hne2 : s ≠ σ_new := (hno_kp_orig B₀ hB₀ ℓ s t hkpB₀ (σ_old, σ_new) hkp).2
        have ⟨hpb, hpl⟩ := hcounts_eq s hne1 hne2
        omega
    }
    refine ih hwf₁ hkp_nodup hkp_no_chain ?_ ?_ ?_
    · intro B₁ hB₁ ℓ s t hkpB₁
      obtain ⟨B₀, hB₀, _, _, hkpB⟩ := hmem_orig hB₁
      exact hno_kp_orig B₀ hB₀ ℓ s t ((hkpB ℓ s t).mp hkpB₁)
    · intro p hp
      by_cases he : p = (σ_old, σ_new)
      · rcases he with rfl
        refine .inr fun B hB τ' R' hpl => ?_
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases hBeq : B₀.absId = ancId
        · have hBA : B₀ = A_anc := abs_eq_of_nodup hwf.allUnique hB₀ hmem_anc (hBeq.trans hid.symm)
          rw [hBA] at hpl; simp only [beq_iff_eq, hid, ↓reduceIte] at hpl
          obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hpl
          cases q with
          | projLoans σ' τ'' R'' =>
            dsimp [renameProjLoans] at hqe
            by_cases hσ : σ' = σ_old
            · subst hσ; simp only [↓reduceIte] at hqe; cases hqe
              exact hkp_no_chain _ hkp _ hkp rfl
            · simp only [hσ, ↓reduceIte] at hqe; cases hqe
              exact absurd rfl hσ
          | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hqe
        · simp only [beq_iff_eq, hBeq, ↓reduceIte] at hpl
          exact huniqLender B₀ hB₀ (fun h => hBeq h) (.projLoans σ_old τ' R') hpl ⟨rfl, rfl⟩
      · rcases hkp_state p hp with h2 | h1
        · refine .inl fun B hB τ' R' hpl => ?_
          obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
          by_cases hBeq : B₀.absId = ancId
          · have hBA : B₀ = A_anc := abs_eq_of_nodup hwf.allUnique hB₀ hmem_anc (hBeq.trans hid.symm)
            rw [hBA] at hpl; simp only [beq_iff_eq, hid, ↓reduceIte] at hpl
            obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hpl
            cases q with
            | projLoans σ' τ'' R'' =>
              dsimp [renameProjLoans] at hqe
              by_cases hσ : σ' = σ_old
              · subst hσ; simp only [↓reduceIte] at hqe; cases hqe
                exact False.elim (he (Prod.ext (snd_nodup_eq_fst hkp_nodup hp hkp) rfl))
              · simp only [hσ, ↓reduceIte] at hqe; cases hqe
                exact h2 A_anc hmem_anc τ' R' hq
            | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hqe
          · simp only [beq_iff_eq, hBeq, ↓reduceIte] at hpl
            exact h2 B₀ hB₀ τ' R' hpl
        · refine .inr fun B hB τ' R' hpl => ?_
          obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
          by_cases hBeq : B₀.absId = ancId
          · have hBA : B₀ = A_anc := abs_eq_of_nodup hwf.allUnique hB₀ hmem_anc (hBeq.trans hid.symm)
            rw [hBA] at hpl; simp only [beq_iff_eq, hid, ↓reduceIte] at hpl
            obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hpl
            cases q with
            | projLoans σ' τ'' R'' =>
              dsimp [renameProjLoans] at hqe
              by_cases hσ : σ' = σ_old
              · subst hσ; simp only [↓reduceIte] at hqe; cases hqe
                exact hkp_no_chain _ hkp _ hp rfl
              · simp only [hσ, ↓reduceIte] at hqe; cases hqe
                exact h1 A_anc hmem_anc τ' R' hq
            | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hqe
          · simp only [beq_iff_eq, hBeq, ↓reduceIte] at hpl
            exact h1 B₀ hB₀ τ' R' hpl
    · intro B₁ hB₁ ℓ s t hkpB₁
      obtain ⟨B₀, hB₀, _, _, hkpB⟩ := hmem_orig hB₁
      have hkpB₀ := (hkpB ℓ s t).mp hkpB₁
      have hmore := hkp_more B₀ hB₀ ℓ s t hkpB₀
      have hne1 : s ≠ σ_old := (hno_kp_orig B₀ hB₀ ℓ s t hkpB₀ (σ_old, σ_new) hkp).1
      have hne2 : s ≠ σ_new := (hno_kp_orig B₀ hB₀ ℓ s t hkpB₀ (σ_old, σ_new) hkp).2
      rcases hcounts_eq s hne1 hne2 with ⟨hpb, hpl⟩
      have hps_le : ps_tail.countP (fun q => q.isProjBorrows && (q.symId == s)) =
          ((AbsProj.keyPres ℓ_kp σ_old τ_kp :: ps_tail).countP (fun q => q.isProjBorrows && (q.symId == s))) := by
        rw [List.countP_cons]; simp [AbsProj.isProjBorrows]
      dsimp only [Ω₁] at hpb hpl
      have hmap_eq : A_anc.projs.map (fun
            | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
            | p => p) = A_anc.projs.map (renameProjLoans σ_old σ_new) :=
        List.map_congr_left fun x _ => by cases x <;> rfl
      refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hmore ?_)
      · rw [hps_le]
        exact congrArg (· + _) (Eq.trans (congrArg (fun ps => ((Ω.updateAbsProjs ancId ps).abs.map
          fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum) hmap_eq) hpb)
      · exact Eq.trans hpl.symm (congrArg (fun ps => ((Ω.updateAbsProjs ancId ps).abs.map
          fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum) hmap_eq.symm)
  | projBorrows hanc _ hprojs _ _ _ _ _ _ _ ih =>
    have hd := nestedProjStepWF_of_drop_projLoan hwf hanc hprojs hno_kp_orig hkp_state hkp_more
    exact ih hd.1 hkp_nodup hkp_no_chain hd.2.1 hd.2.2.1 hd.2.2.2
  | projBorrowsEmpty hanc _ hprojs _ _ _ _ _ _ _ ih =>
    have hd := nestedProjStepWF_of_drop_projLoan hwf hanc hprojs hno_kp_orig hkp_state hkp_more
    exact ih hd.1 hkp_nodup hkp_no_chain hd.2.1 hd.2.2.1 hd.2.2.2

theorem ReleaseAbsValsNestedI.not_freshSym_no_projLoans {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    {s : SymId} (hnf : ¬ Ω₀.FreshSym s)
    (hno : ∀ B ∈ Ω₀.abs, ∀ τ' R', AbsProj.projLoans s τ' R' ∉ B.projs) :
    ∀ B ∈ Ω'.abs, ∀ τ' R', AbsProj.projLoans s τ' R' ∉ B.projs := by
  have hnf_set : ∀ (Ω : State) (u : Unnamed) (w : Val),
      Ω (.unnamed u) = none → ¬ Ω.FreshSym s → ¬ (Ω.set (.unnamed u) w).FreshSym s := by
    intro Ω u w hnone hnf' hfs
    apply hnf'; intro hc; apply hfs
    rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hcs⟩
    · by_cases he : id = .unnamed u
      · subst he; rw [hnone] at hg; cases hg
      · exact .inl ⟨id, v, by simpa [State.set_ne _ _ he] using hg, hcv⟩
    · exact .inr ⟨B, hB, hcs⟩
  induction hrel with
  | nil => exact hno
  | plain _ _ ih => exact ih hnf hno
  | @sharedBorrow Ω _ _ _ _ u₀ _ _ _ _ hfresh _ ih =>
    exact ih (hnf_set Ω u₀ _ hfresh hnf) hno
  | @mutBorrow Ω _ _ _ _ u₀ _ _ _ _ _ _ hfresh _ _ _ _ _ _ _ ih =>
    exact ih (hnf_set Ω u₀ _ hfresh hnf) hno
  | @mutBorrowKeyPres Ω _ _ u₀ _ _ _ _ _ _ _ _ _ hfresh _ _ _ _ ih =>
    exact ih (hnf_set Ω u₀ _ hfresh hnf) hno
  | @mutBorrowPending Ω _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ hfresh hfs _ _ _ ih =>
    have hne : s ≠ σ_new := fun he => by subst he; exact hnf hfs
    refine ih (fun hfs' => (hnf_set Ω u₀ (.borrowMut ℓ₀ (.symB σ_new τ_in)) hfresh hnf) ?_) ?_
    · intro hc; apply hfs'
      rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hcs⟩
      · exact .inl ⟨id, v, hg, hcv⟩
      · exact .inr ⟨{ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ₀ σ_new) },
          List.mem_map.mpr ⟨B, hB, rfl⟩, by
          simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym,
            Bool.or_eq_true, List.any_eq_true] at hcs ⊢
          rcases hcs with ⟨v, hv, hcv⟩ | ⟨q, hq, hcq⟩
          · exact .inl ⟨v, hv, hcv⟩
          · exact .inr ⟨AbsProj.resolvePendingLoan ℓ₀ σ_new q, List.mem_map.mpr ⟨q, hq, rfl⟩,
              absProj_resolvePendingLoan_containsSym_mono hcq⟩⟩
    · intro B hB τ' R' hpl
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hpl
      cases q with
      | pendingProjLoans ℓ' τ'' R'' =>
        dsimp [AbsProj.resolvePendingLoan] at hqe; split at hqe <;> cases hqe
        exact absurd rfl hne
      | projLoans _ _ _ => cases hqe; exact hno B₀ hB₀ τ' R' hq
      | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hqe

theorem ReleaseAbsValsNestedI.keyPres_no_projLoans {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs) :
    ∀ p ∈ kpPairs, ∀ B ∈ Ω'.abs, ∀ τ' R', AbsProj.projLoans p.2 τ' R' ∉ B.projs := by
  induction hrel with
  | nil => intro _ h; cases h
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih
  | mutBorrowPending _ _ _ _ _ _ _ ih => exact ih
  | @mutBorrowKeyPres Ω _ ℓ₀ u₀ σ_old σ_new τ₀ _ _ _ _ _ _ hfresh hfs hrest _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · refine ReleaseAbsValsNestedI.not_freshSym_no_projLoans hrest (fun hfs' => hfs' ?_) (fun B hB τ' R' hpl => ?_)
      · exact .inl ⟨.unnamed u₀, .borrowMut ℓ₀ (.symB σ_new τ₀), by rw [State.set_self], by simp [Val.containsSym]⟩
      · apply hfs; refine .inr ⟨B, hB, ?_⟩
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hpl, by simp [AbsProj.containsSym]⟩
    · exact ih p hp'

theorem ReleaseAbsValsNestedI.nested_get?_cases {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    {id : Ident} {w : Val} (hg : Ω' id = some w) :
    Ω₀ id = some w ∨
    (∃ u σ τ ℓ, id = .unnamed u ∧ (w = .borrowMut ℓ (.sym σ τ) ∨ w = .borrowMut ℓ (.symB σ τ))) ∨
    (∃ u ℓ τ, id = .unnamed u ∧ (u, ℓ, τ) ∈ shrPairs ∧ w = .borrowShr ℓ τ) := by
  induction hrel with
  | nil => exact .inl hg
  | plain _ _ ih => exact ih hg
  | @sharedBorrow _ _ ℓ₀ τ₀ _ u₀ _ _ _ _ _ _ ih =>
    rcases ih hg with hg' | hmut | ⟨u, ℓ, τ, hid, hm, hw⟩
    · by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg'; cases hg'; exact .inr (.inr ⟨u₀, ℓ₀, τ₀, rfl, .head _, rfl⟩)
      · rw [State.set_ne _ _ he] at hg'; exact .inl hg'
    · exact .inr (.inl hmut)
    · exact .inr (.inr ⟨u, ℓ, τ, hid, .tail _ hm, hw⟩)
  | @mutBorrow _ _ ℓ₀ _ _ u₀ σ₀ τ₀ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih hg with hg' | hmut | hshr
    · by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg'; cases hg'; exact .inr (.inl ⟨u₀, σ₀, τ₀, ℓ₀, rfl, .inl rfl⟩)
      · rw [State.set_ne _ _ he] at hg'; exact .inl hg'
    · exact .inr (.inl hmut)
    · exact .inr (.inr hshr)
  | @mutBorrowKeyPres _ _ ℓ₀ u₀ _ σ_new τ₀ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih hg with hg' | hmut | hshr
    · by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg'; cases hg'; exact .inr (.inl ⟨u₀, σ_new, τ₀, ℓ₀, rfl, .inr rfl⟩)
      · rw [State.set_ne _ _ he] at hg'; exact .inl hg'
    · exact .inr (.inl hmut)
    · exact .inr (.inr hshr)
  | @mutBorrowPending _ _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih hg with hg' | hmut | hshr
    · rw [State.resolvePendingLoanProjs_vars] at hg'
      by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg'; cases hg'; exact .inr (.inl ⟨u₀, σ_new, τ_in, ℓ₀, rfl, .inr rfl⟩)
      · rw [State.set_ne _ _ he] at hg'; exact .inl hg'
    · exact .inr (.inl hmut)
    · exact .inr (.inr hshr)

theorem ReleaseAbsValsNestedI.nested_to_containsLoanShr {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    {ℓ : Loan} (hc : Ω₀.containsLoanShr ℓ) : Ω'.containsLoanShr ℓ := by
  induction hrel with
  | nil => exact hc
  | plain _ _ ih => exact ih hc
  | @sharedBorrow _ _ _ _ _ u₀ _ _ _ _ hfresh _ ih =>
    apply ih
    rcases hc with ⟨id, v, hg, hv⟩ | ⟨B, hB, hbv⟩
    · have hne : id ≠ .unnamed u₀ := fun he => by rw [he, hfresh] at hg; cases hg
      exact .inl ⟨id, v, by rw [State.set_ne _ _ hne]; exact hg, hv⟩
    · exact .inr ⟨B, hB, hbv⟩
  | @mutBorrow _ _ _ _ _ u₀ _ _ _ _ _ _ hfresh _ _ _ _ _ _ _ ih =>
    apply ih
    rcases hc with ⟨id, v, hg, hv⟩ | ⟨B, hB, hbv⟩
    · have hne : id ≠ .unnamed u₀ := fun he => by rw [he, hfresh] at hg; cases hg
      exact .inl ⟨id, v, by rw [State.set_ne _ _ hne]; exact hg, hv⟩
    · exact .inr ⟨B, hB, hbv⟩
  | @mutBorrowKeyPres _ _ _ u₀ _ _ _ _ _ _ _ _ _ hfresh _ _ _ _ ih =>
    apply ih
    rcases hc with ⟨id, v, hg, hv⟩ | ⟨B, hB, hbv⟩
    · have hne : id ≠ .unnamed u₀ := fun he => by rw [he, hfresh] at hg; cases hg
      exact .inl ⟨id, v, by rw [State.set_ne _ _ hne]; exact hg, hv⟩
    · exact .inr ⟨B, hB, hbv⟩
  | @mutBorrowPending _ _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ hfresh _ _ _ _ ih =>
    apply ih
    rw [State.resolvePendingLoanProjs_containsLoanShr]
    rcases hc with ⟨id, v, hg, hv⟩ | ⟨B, hB, hbv⟩
    · have hne : id ≠ .unnamed u₀ := fun he => by rw [he, hfresh] at hg; cases hg
      exact .inl ⟨id, v, by rw [State.set_ne _ _ hne]; exact hg, hv⟩
    · exact .inr ⟨B, hB, hbv⟩

theorem containsLoanShr_removeWaitsOnAll_iff {Ω : State} {aid : AbsId} {ℓ : Loan} :
    (Ω.removeWaitsOnAll aid).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := by
  constructor
  · rintro (⟨id, v, hid, hc⟩ | ⟨B', hB', hc⟩)
    · exact .inl ⟨id, v, hid, hc⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      exact .inr ⟨B, hB, hc⟩
  · rintro (⟨id, v, hid, hc⟩ | ⟨B, hB, hc⟩)
    · exact .inl ⟨id, v, hid, hc⟩
    · exact .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, hc⟩

private theorem nestedValContainsSymWithTy_imp_containsSym (w : Val) (σ : SymId) (τ : Ty)
    (h : nestedValContainsSymWithTy w σ τ = Bool.true) : w.containsSym σ = Bool.true := by
  induction w with
  | sym σ' τ' | symB σ' τ' =>
    simp only [nestedValContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at h
    simp [Val.containsSym, h.1]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [nestedValContainsSymWithTy, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · simp [Val.containsSym, ih₀ h₀]
    · simp [Val.containsSym, ih₁ h₁]
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp only [nestedValContainsSymWithTy] at h
    simpa [Val.containsSym] using ih h
  | lit _ | rawPtr _ _ _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [nestedValContainsSymWithTy] at h

theorem BindShrReleasesITree.findSharedLoanVal?_of_mem {E : LeanDev.ITree.Effect} {R : Type}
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

private theorem containsLoanShr_of_findSharedLoanVal?_self {Ω : State} {ℓ : Loan} {w : Val}
    (hu : Ω.UniqueLoanShr) (hf : Ω.findSharedLoanVal? ℓ = some w) : Ω.containsLoanShr ℓ := by
  rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ)).mp hf with ⟨id, z, hg, hfz⟩ | ⟨A, hA, z, hz, hfz⟩
  · exact .inl ⟨id, z, hg, Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hfz)⟩
  · exact .inr ⟨A, hA, List.any_eq_true.mpr ⟨z, hz,
      Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hfz)⟩⟩

theorem NestedReorgWF.preserves_endAbstractionNested {Eff : LeanDev.ITree.Effect} {_m : SymMode}
    {Ω Ω_mid Ω_p : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    {links : List ProjReleaseLink} {R : Type} {k k_shr : ContITree Eff R}
    {ρ ρ_out : SemEnv Eff}
    (hwf : NestedReorgWF Ω ρ)
    (hA : Ω.findAbs? A.absId = some A)
    (hnoLoans : A.hasNoActiveLoans = Bool.true)
    (hrel : ReleaseAbsValsNestedI A.projs (Ω.removeAbs A.absId) A.vals Ω_mid
      pairs nestedPairs shrPairs kpPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs kpPairs Ω_p links)
    (hshr : BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hresolved : ∀ ℓ τ R, (∃ C ∈ (Ω.removeAbs A.absId).abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      Val.borrowMut ℓ (.ignored τ) ∈ A.vals → ∃ u σ_new τ', (u, ℓ, σ_new, τ') ∈ nestedPairs)
    (hsym_pairs : ∀ p ∈ pairs, ∃ hv, ρ_out.vars.lookup? (.sym p.2.1) = some hv ∧
      DataValHasTy hv (eraseTyData p.2.2))
    (hρ_sym : ∀ σ, ¬ (Ω.removeAbs A.absId).FreshSym σ →
      ρ_out.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    NestedReorgWF (Ω_p.removeWaitsOnAll A.absId) ρ_out := by
  have hmem_A : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hrem_mem_iff : ∀ {B : RegionAbs}, B ∈ (Ω.removeAbs A.absId).abs ↔ B ∈ Ω.abs ∧ B.absId ≠ A.absId := fun {B} => by
    simp [State.removeAbs, List.mem_filter]
  have hA_noLoans : ∀ p ∈ A.projs, p.isProjLoans = Bool.false := fun p hp => by
    have h := hnoLoans
    simp only [RegionAbs.hasNoActiveLoans, RegionAbs.hasNoLoans, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at h
    have := h.2 p hp
    cases p <;> simp_all [AbsProj.isActiveProj, AbsProj.isProjLoans]
  obtain ⟨hkp_nodup, hkp_fresh⟩ := ReleaseAbsValsNestedI.keyPres_fresh_nodup hrel
  have hkp_props := ReleaseAbsValsNestedI.keyPres_props hrel
  have hkp_in_rem : ∀ p ∈ kpPairs, ∃ B ∈ (Ω.removeAbs A.absId).abs,
      (B.projs.any fun q => q.isProjLoans && (q.symId == p.1)) = Bool.true := fun ⟨σ_old, σ_new⟩ hkp => by
    obtain ⟨ℓ, u, τ, hmem_kp, _⟩ := hkp_props.1 (σ_old, σ_new) hkp
    have hmore := hwf.keyPresHasMoreProjLoans A hmem_A ℓ σ_old τ hmem_kp
    have hpos : 0 < (Ω.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == σ_old)).sum := by omega
    have hex : ∃ B ∈ Ω.abs, 0 < B.projs.countP fun p => p.isProjLoans && (p.symId == σ_old) := by
      by_cases hf : ∃ B ∈ Ω.abs, 0 < B.projs.countP fun p => p.isProjLoans && (p.symId == σ_old)
      · exact hf
      · exfalso
        have hz : ∀ xs : List RegionAbs, (∀ B ∈ xs, ¬ 0 < B.projs.countP fun p => p.isProjLoans && (p.symId == σ_old)) →
            (xs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == σ_old)).sum = 0 := fun xs hx => by
          induction xs with
          | nil => rfl
          | cons x xs ihx =>
            simp only [List.map_cons, List.sum_cons]
            have hx0 : x.projs.countP (fun p => p.isProjLoans && (p.symId == σ_old)) = 0 :=
              Nat.eq_zero_of_not_pos (hx x (.head _))
            rw [hx0, ihx (fun y hy => hx y (.tail _ hy))]
        have := hz Ω.abs (fun B hB hc => hf ⟨B, hB, hc⟩)
        omega
    obtain ⟨B, hB, hc⟩ := hex
    have hBne : B.absId ≠ A.absId := fun he => by
      have hBA : B = A := abs_eq_of_nodup hwf.allUniqueAbs hB hmem_A he
      subst B
      have hz : A.projs.countP (fun p => p.isProjLoans && (p.symId == σ_old)) = 0 := by
        rw [List.countP_eq_zero]; intro p hp; simp [hA_noLoans p hp]
      omega
    refine ⟨B, hrem_mem_iff.mpr ⟨hB, hBne⟩, List.any_eq_true.mpr ?_⟩
    by_cases hf : ∃ p ∈ B.projs, (p.isProjLoans && (p.symId == σ_old)) = Bool.true
    · exact hf
    · exfalso
      have hz : B.projs.countP (fun p => p.isProjLoans && (p.symId == σ_old)) = 0 := by
        rw [List.countP_eq_zero]; intro p hp hpt; exact hf ⟨p, hp, hpt⟩
      omega
  have hkp_no_chain : ∀ p₁ ∈ kpPairs, ∀ p₂ ∈ kpPairs, p₁.2 ≠ p₂.1 := fun p₁ hp₁ p₂ hp₂ heq => by
    obtain ⟨B, hB, hany⟩ := hkp_in_rem p₂ hp₂
    apply hkp_fresh p₁ hp₁
    refine .inr ⟨B, hB, ?_⟩
    simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
    obtain ⟨q, hq, hqm⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hqm
    refine .inr ⟨q, hq, ?_⟩
    cases q <;> simp_all [AbsProj.isProjLoans, AbsProj.symId, AbsProj.containsSym]
  have hrem_part : ∀ (f : AbsProj → Bool),
      (Ω.abs.map fun C => C.projs.countP f).sum =
      ((Ω.removeAbs A.absId).abs.map fun C => C.projs.countP f).sum + A.projs.countP f := fun f => by
    dsimp only [State.removeAbs]
    have hall := hwf.allUniqueAbs
    generalize hAs : Ω.abs = As at hall hmem_A ⊢
    clear hAs
    induction As with
    | nil => cases hmem_A
    | cons C Cs ihc =>
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hC : C.absId = A.absId
      · have hCA : C = A := abs_eq_of_nodup hall (.head _) hmem_A hC
        subst C
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hf : Cs.filter (fun B => B.absId != A.absId) = Cs := List.filter_eq_self.mpr fun D hD => by
          rw [List.map_cons, List.nodup_cons] at hall
          exact bne_iff_ne.mpr fun he => hall.1 (by rw [← he]; exact List.mem_map_of_mem hD)
        rw [hf]; omega
      · simp only [bne_iff_ne.mpr hC, ↓reduceIte, List.map_cons, List.sum_cons]
        have hmem_tl : A ∈ Cs := (List.mem_cons.mp hmem_A).resolve_left fun he => hC (he ▸ rfl)
        have := ihc (List.nodup_cons.mp hall).2 hmem_tl
        omega
  have hstep₀ : NestedProjStepWF (Ω.removeAbs A.absId) := by
    refine ⟨State.AllUniqueAbs.removeAbs hwf.allUniqueAbs A.absId,
      fun B hB => hwf.inSlotNodup B (hrem_mem_iff.mp hB).1,
      fun B hB => hwf.outSlotNodup B (hrem_mem_iff.mp hB).1,
      fun B hB => hwf.pendingInSlotNodup B (hrem_mem_iff.mp hB).1,
      fun B hB => hwf.pendingOutSlotNodup B (hrem_mem_iff.mp hB).1,
      fun A₁ hA₁ ℓ₁ s τ₁ hkp₁ B₁ hB₁ ℓ₂ τ₂ hkp₂ =>
        hwf.keyPresUnique A₁ (hrem_mem_iff.mp hA₁).1 ℓ₁ s τ₁ hkp₁ B₁ (hrem_mem_iff.mp hB₁).1 ℓ₂ τ₂ hkp₂,
      fun A₁ hA₁ ℓ₁ s τ₁ hkp₁ B₁ hB₁ ℓ₂ τ₂ hkp₂ =>
        hwf.keyPresUniqueAbs A₁ (hrem_mem_iff.mp hA₁).1 ℓ₁ s τ₁ hkp₁ B₁ (hrem_mem_iff.mp hB₁).1 ℓ₂ τ₂ hkp₂,
      fun A₁ hA₁ ℓ₁ s τ₁ hkp₁ ℓ₂ τ₂ hkp₂ =>
        hwf.keyPresUniqueLoan A₁ (hrem_mem_iff.mp hA₁).1 ℓ₁ s τ₁ hkp₁ ℓ₂ τ₂ hkp₂,
      fun B hB ℓ s τ hkpB hc => by
        apply hwf.noKeyPresInValSyms B (hrem_mem_iff.mp hB).1 ℓ s τ hkpB
        rcases hc with ⟨id, v, hg, hcv⟩ | ⟨C, hC, hvs⟩
        · exact .inl ⟨id, v, hg, hcv⟩
        · exact .inr ⟨C, (hrem_mem_iff.mp hC).1, hvs⟩,
      fun B hB ℓ s τ hkpB => by
        have hmore := hwf.keyPresHasMoreProjLoans B (hrem_mem_iff.mp hB).1 ℓ s τ hkpB
        have h1 := hrem_part (fun q => q.isProjBorrows && (q.symId == s))
        have h2 := hrem_part (fun q => q.isProjLoans && (q.symId == s))
        have hz : A.projs.countP (fun q => q.isProjLoans && (q.symId == s)) = 0 := by
          rw [List.countP_eq_zero]; intro p hp; simp [hA_noLoans p hp]
        omega⟩
  have hstep_mid := ReleaseAbsValsNestedI.preserves_nestedProjStepWF hrel hstep₀
  have hrel_abs_orig : ∀ {Ω₁ Ω₂ : State} {vs : List Val}
      {ps : List (Unnamed × SymId × Ty)} {np : List (Unnamed × Loan × SymId × Ty)}
      {sp : List (Unnamed × Loan × Ty)} {kp : List (SymId × SymId)},
      ReleaseAbsValsNestedI A.projs Ω₁ vs Ω₂ ps np sp kp →
      ∀ (B : RegionAbs), B ∈ Ω₂.abs →
      ∃ B₀ ∈ Ω₁.abs, B₀.absId = B.absId ∧ B₀.vals = B.vals ∧
        (∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B.projs → AbsProj.keyPres ℓ s t ∈ B₀.projs) ∧
        (∀ s, B.projs.countP (fun q => q.isProjBorrows && (q.symId == s)) =
          B₀.projs.countP (fun q => q.isProjBorrows && (q.symId == s))) ∧
        (∀ s, B₀.projs.countP (fun q => q.isProjLoans && (q.symId == s)) ≤
          B.projs.countP (fun q => q.isProjLoans && (q.symId == s))) := fun h => by
    induction h with
    | nil => intro B hB; exact ⟨B, hB, rfl, rfl, fun _ _ _ h => h, fun _ => rfl, fun _ => Nat.le_refl _⟩
    | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih | mutBorrowKeyPres _ _ _ _ _ _ ih => exact ih
    | mutBorrowPending _ _ _ _ _ _ _ ih =>
      intro B hB
      obtain ⟨B₁, hB₁, hid₁, hv₁, hkp₁, hpb₁, hpl₁⟩ := ih B hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB₁
      refine ⟨B₀, hB₀, hid₁, hv₁, fun ℓ s t hkp => ?_, fun s => ?_, fun s => ?_⟩
      · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp (hkp₁ ℓ s t hkp)
        rw [absProj_resolvePendingLoan_keyPres] at hqe; subst hqe; exact hq
      · rw [hpb₁ s, resolvePendingLoan_countP_projBorrows]
      · exact Nat.le_trans (resolvePendingLoan_countP_projLoans_le _ _ s B₀.projs) (hpl₁ s)
  have hrel_abs_mid := hrel_abs_orig hrel
  have hno_kp_mid : ∀ B₀ ∈ Ω_mid.abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B₀.projs →
      ∀ p ∈ kpPairs, s ≠ p.1 ∧ s ≠ p.2 := fun B₀ hB₀ ℓ s t hkpB p hp => by
    obtain ⟨B_rem, hB_rem, _, _, hkp_r, _, _⟩ := hrel_abs_mid B₀ hB₀
    have hkpB_rem := hkp_r ℓ s t hkpB
    obtain ⟨hB_mem, hB_ne⟩ := hrem_mem_iff.mp hB_rem
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · subst hs; obtain ⟨ℓ', u, τ', hm', _⟩ := hkp_props.1 p hp
      exact hB_ne (hwf.keyPresUniqueAbs B_rem hB_mem ℓ p.1 t hkpB_rem A hmem_A ℓ' τ' hm')
    · subst hs; exact hkp_fresh p hp (.inr ⟨B_rem, hB_rem, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hkpB_rem, by simp [AbsProj.containsSym]⟩⟩)
  have hkp_state_mid : ∀ p ∈ kpPairs,
      (∀ B ∈ Ω_mid.abs, ∀ τ' R', AbsProj.projLoans p.2 τ' R' ∉ B.projs) ∨
      (∀ B ∈ Ω_mid.abs, ∀ τ' R', AbsProj.projLoans p.1 τ' R' ∉ B.projs) := fun p hp =>
    .inl (ReleaseAbsValsNestedI.keyPres_no_projLoans hrel p hp)
  have hkp_more_mid : ∀ B ∈ Ω_mid.abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B.projs →
      (Ω_mid.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum +
        A.projs.countP (fun q => q.isProjBorrows && (q.symId == s)) <
      (Ω_mid.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum := fun B hB ℓ s t hkpB => by
    obtain ⟨B_rem, hB_rem, _, _, hkp_r, _, _⟩ := hrel_abs_mid B hB
    have hmore := hwf.keyPresHasMoreProjLoans B_rem (hrem_mem_iff.mp hB_rem).1 ℓ s t (hkp_r ℓ s t hkpB)
    have hpb_rel : (Ω_mid.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum =
        ((Ω.removeAbs A.absId).abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum := by
      clear hmore hkpB hB hkp_state_mid hno_kp_mid hstep_mid hstep₀
      have aux : ∀ {Ω₁ Ω₂ : State} {vs : List Val}
          {ps : List (Unnamed × SymId × Ty)} {np : List (Unnamed × Loan × SymId × Ty)}
          {sp : List (Unnamed × Loan × Ty)} {kp : List (SymId × SymId)},
          ReleaseAbsValsNestedI A.projs Ω₁ vs Ω₂ ps np sp kp →
          (Ω₂.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum =
          (Ω₁.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum := fun h => by
        induction h with
        | nil | plain _ _ | sharedBorrow _ _ | mutBorrow _ _ _ _ _ _ _ _ | mutBorrowKeyPres _ _ _ _ _ _ => simp_all
        | @mutBorrowPending _ _ ℓ₀ _ σ_new _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
          rw [ih]; simp only [State.resolvePendingLoanProjs, List.map_map]
          congr 1; exact List.map_congr_left fun C _ => resolvePendingLoan_countP_projBorrows ℓ₀ σ_new s C.projs
      exact aux hrel
    have hpl_rel : ((Ω.removeAbs A.absId).abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum ≤
        (Ω_mid.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum := by
      clear hpb_rel hmore hkpB hB hkp_state_mid hno_kp_mid hstep_mid hstep₀
      have aux : ∀ {Ω₁ Ω₂ : State} {vs : List Val}
          {ps : List (Unnamed × SymId × Ty)} {np : List (Unnamed × Loan × SymId × Ty)}
          {sp : List (Unnamed × Loan × Ty)} {kp : List (SymId × SymId)},
          ReleaseAbsValsNestedI A.projs Ω₁ vs Ω₂ ps np sp kp →
          (Ω₁.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum ≤
          (Ω₂.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum := fun h => by
        induction h with
        | nil => exact Nat.le_refl _
        | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih | mutBorrowKeyPres _ _ _ _ _ _ ih => exact ih
        | @mutBorrowPending Ω_st _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ _ _ _ _ _ ih =>
          refine Nat.le_trans ?_ ih
          have hset_abs : (Ω_st.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ_new τ_in))).abs = Ω_st.abs := rfl
          simp only [State.resolvePendingLoanProjs, hset_abs, List.map_map, Function.comp_def]
          generalize hAs : Ω_st.abs = As
          clear hAs
          induction As with
          | nil => exact Nat.le_refl 0
          | cons C Cs ihc =>
            simp only [List.map_cons, List.sum_cons]
            have := resolvePendingLoan_countP_projLoans_le ℓ₀ σ_new s C.projs
            omega
      exact aux hrel
    have h1 := hrem_part (fun q => q.isProjBorrows && (q.symId == s))
    have h2 := hrem_part (fun q => q.isProjLoans && (q.symId == s))
    have hz : A.projs.countP (fun q => q.isProjLoans && (q.symId == s)) = 0 := by
      rw [List.countP_eq_zero]; intro p hp; simp [hA_noLoans p hp]
    omega
  have hproj_fin := ReleaseAbsProjsI.preserves_nestedProjStepWF hstep_mid hkp_nodup hkp_no_chain
    hno_kp_mid hkp_state_mid hkp_more_mid hrelProjs
  have hwaits_fin := ReorgITreeM.endAbstractionNested_preserves_waitsOnWF hrel hrelProjs hshr
    ⟨hwf.waitsTargetsExist, hwf.waitsIrrefl, hwf.waitsNodup, hwf.waitsAcyclic⟩
  have hpend_fin := ReorgITreeM.endAbstractionNested_preserves_pendingProjWF hA hnoLoans hrel hrelProjs hshr
    huniq hresolved hwf.pendingProjWF
  obtain ⟨hu_mid, hz_mid, _⟩ := hrel.preserves_loanShr (fun ℓ => (hwf.uniqueLoanShr ℓ).of_removeAbs _)
    (hwf.loanShrClean.of_removeAbs _)
  have hu_p := hrelProjs.preserves_uniqueLoanShr hu_mid
  have hz_p := hrelProjs.preserves_loanShrClean hz_mid
  have hm_abs_p : ∀ {B : RegionAbs}, B ∈ (Ω_p.removeWaitsOnAll A.absId).abs →
      ∃ Bp ∈ Ω_p.abs, B = Bp.removeWaitsOn A.absId := fun {B} hB => by
    simp only [State.removeWaitsOnAll, List.mem_map] at hB
    obtain ⟨Bp, hBp, rfl⟩ := hB; exact ⟨Bp, hBp, rfl⟩
  have hm_abs_orig : ∀ {B : RegionAbs}, B ∈ (Ω_p.removeWaitsOnAll A.absId).abs →
      ∃ B₀ ∈ (Ω.removeAbs A.absId).abs, B₀.absId = B.absId ∧ B₀.vals = B.vals := fun {B} hB => by
    obtain ⟨Bp, hBp, rfl⟩ := hm_abs_p hB
    obtain ⟨Bm, hBm, hidm, _, hvm⟩ := (ReleaseAbsProjsI.abs_vals_mem hrelProjs).1 Bp hBp
    obtain ⟨B₀, hB₀, hid₀, hv₀, _, _, _⟩ := hrel_abs_mid Bm hBm
    exact ⟨B₀, hB₀, hid₀.trans hidm, hv₀.trans hvm.symm⟩
  refine {
    allUniqueAbs := by
      have := hproj_fin.allUnique; unfold State.AllUniqueAbs at this
      simpa [State.removeWaitsOnAll, List.map_map, Function.comp_def] using this
    uniqueSym := fun σ => (hrelProjs.preserves_atMostOneOf (ReleaseAbsValsNestedI.preserves_nestedUniqueSym hrel
      (fun s => (hwf.uniqueSym s).of_removeAbs A.absId) σ)).of_removeWaitsOnAll A.absId
    uniqueLoanMut := fun ℓ => (hrelProjs.preserves_atMostOneOf (ReleaseAbsValsNestedI.preserves_nestedUniqueLoanMut hrel
      (fun ℓ' => (hwf.uniqueLoanMut ℓ').of_removeAbs A.absId) ℓ)).of_removeWaitsOnAll A.absId
    uniqueBorrowMut := fun ℓ => by
      have hfind := absSumCnt_removeAbs_add_of_find (Val.countBorrowMut ℓ) (As := Ω.abs) hA
      have hrem_abs : (Ω.removeAbs A.absId).abs = Ω.abs.filter (fun B => B.absId != A.absId) := rfl
      rw [← hrem_abs] at hfind
      rcases hwf.uniqueBorrowMut ℓ with ⟨hup, hrem, ha, hcr⟩
      have hamo_rem := (hwf.uniqueBorrowMut ℓ).of_removeAbs A.absId
      have hle_vals : listSumCnt (Val.countBorrowMut ℓ) A.vals ≤ 1 := by omega
      have hzero_rem : 1 ≤ listSumCnt (Val.countBorrowMut ℓ) A.vals → IsZeroOf (Val.countBorrowMut ℓ) (Ω.removeAbs A.absId) := fun hp =>
        ⟨fun id w hg => by
          cases hc : Val.countBorrowMut ℓ w with
          | zero => rfl
          | succ _ => exfalso; exact hcr ⟨⟨id, w, hg, by omega⟩, by omega⟩,
         by change absSumCnt (Val.countBorrowMut ℓ) ((Ω.removeAbs A.absId).abs) = 0; omega⟩
      exact (hrelProjs.preserves_atMostOneOf (ReleaseAbsValsNestedI.preserves_uniqueBorrowMut hrel hamo_rem hle_vals hzero_rem)).of_removeWaitsOnAll A.absId
    uniqueLoanShr := fun ℓ => by
      have ha : absSumCnt (Val.countLoanShr ℓ) (Ω_p.removeWaitsOnAll A.absId).abs =
          absSumCnt (Val.countLoanShr ℓ) Ω_p.abs := by
        simp [State.removeWaitsOnAll, absSumCnt, List.map_map, Function.comp_def]
      rcases hu_p ℓ with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, by simpa [ha] using h3, fun ⟨a, b⟩ => h4 ⟨a, by simpa [ha] using b⟩⟩
    loanShrClean := by
      have ha : absSumCnt Val.badLoanShrClean (Ω_p.removeWaitsOnAll A.absId).abs =
          absSumCnt Val.badLoanShrClean Ω_p.abs := by
        simp [State.removeWaitsOnAll, absSumCnt, List.map_map, Function.comp_def]
      exact ⟨hz_p.1, by simpa [ha] using hz_p.2⟩
    envBorrowsHaveLoan := fun id w ℓ' hid hb => by
      change Ω_p id = some w at hid
      rw [ReleaseAbsProjsI.env_eq hrelProjs id] at hid
      refine containsLoanShr_removeWaitsOnAll_iff.mpr (ReleaseAbsProjsI.containsLoanShr_iff hrelProjs ℓ' |>.mpr ?_)
      have hno := hwf.envBorrowsHaveLoan
      rcases ReleaseAbsValsNestedI.nested_get?_cases hrel hid with hrem | ⟨u, σ, τ, ℓ₀, rfl, rfl | rfl⟩ | ⟨u, ℓ₀, τ₀, rfl, hm, rfl⟩
      · have hls₀ := hno id w ℓ' hrem hb
        refine ReleaseAbsValsNestedI.nested_to_containsLoanShr hrel ?_
        rcases hls₀ with ⟨id', v', hg, hc⟩ | ⟨B, hB, hc⟩
        · exact .inl ⟨id', v', hg, hc⟩
        · by_cases he : (B.absId == A.absId) = Bool.true
          · have hBA := abs_eq_of_nodup hwf.allUniqueAbs hB hmem_A (beq_iff_eq.mp he); rw [hBA] at hc
            simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
            rcases hc with ⟨z, hz, hzc⟩
            have h0 := hrel.vals_countLoanShr_zero hz ℓ'
            have hp := Val.containsLoanShr_iff_countLoanShr_pos.mp hzc
            omega
          · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, hc⟩
      · simp [Val.containsBorrowShrRes] at hb
      · simp [Val.containsBorrowShrRes] at hb
      · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb
        obtain ⟨w₀, hw₀⟩ := BindShrReleasesITree.findSharedLoanVal?_of_mem hshr hm
        exact ReleaseAbsValsNestedI.nested_to_containsLoanShr hrel
          (containsLoanShr_of_findSharedLoanVal?_self (fun ℓ'' => (hwf.uniqueLoanShr ℓ'').of_removeAbs A.absId) hw₀)
    symWT := fun σ' τ' hc => by
      have hc_mid : nestedStateContainsSymWithTy Ω_mid σ' τ' := by
        rcases hc with ⟨id, w, hg, hw⟩ | ⟨B, hB, v, hv, hcv⟩
        · exact .inl ⟨id, w, (ReleaseAbsProjsI.env_eq hrelProjs id) ▸ hg, hw⟩
        · obtain ⟨Bp, hBp, rfl⟩ := hm_abs_p hB
          obtain ⟨Bm, hBm, _, _, hvals⟩ := (ReleaseAbsProjsI.abs_vals_mem hrelProjs).1 Bp hBp
          exact .inr ⟨Bm, hBm, v, hvals ▸ hv, hcv⟩
      rcases ReleaseAbsValsNestedI.nestedSymWithTy_imp hrel hc_mid with hold | ⟨u, hmem⟩
      · rcases hold with ⟨id, w, hrem, hw⟩ | ⟨B, hB, v, hv, hcs⟩
        · have hnf : ¬ (Ω.removeAbs A.absId).FreshSym σ' := fun hf =>
            hf (.inl ⟨id, w, hrem, nestedValContainsSymWithTy_imp_containsSym w σ' τ' hw⟩)
          obtain ⟨hv, hρ, hty⟩ := hwf.symWT σ' τ' (.inl ⟨id, w, hrem, hw⟩)
          exact ⟨hv, (hρ_sym σ' hnf).trans hρ, hty⟩
        · have hnf : ¬ (Ω.removeAbs A.absId).FreshSym σ' := fun hf => by
            apply hf; refine .inr ⟨B, hB, ?_⟩
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨v, hv, nestedValContainsSymWithTy_imp_containsSym v σ' τ' hcs⟩
          obtain ⟨hv, hρ, hty⟩ := hwf.symWT σ' τ' (.inr ⟨B, (hrem_mem_iff.mp hB).1, v, hv, hcs⟩)
          exact ⟨hv, (hρ_sym σ' hnf).trans hρ, hty⟩
      · exact hsym_pairs (u, σ', τ') hmem
    absNoNestedRef := fun B hB w hw => by
      obtain ⟨B₀, hB₀, _, hv⟩ := hm_abs_orig hB
      exact hwf.absNoNestedRef B₀ (hrem_mem_iff.mp hB₀).1 w (hv.symm ▸ hw)
    inSlotNodup := fun B hB => by obtain ⟨Bp, hBp, rfl⟩ := hm_abs_p hB; exact hproj_fin.inSlotNodup Bp hBp
    outSlotNodup := fun B hB => by obtain ⟨Bp, hBp, rfl⟩ := hm_abs_p hB; exact hproj_fin.outSlotNodup Bp hBp
    keyPresUnique := fun A₁ hA₁ ℓ₁ σ τ₁ hkp₁ B₁ hB₁ ℓ₂ τ₂ hkp₂ => by
      obtain ⟨Ap, hAp, rfl⟩ := hm_abs_p hA₁; obtain ⟨Bp, hBp, rfl⟩ := hm_abs_p hB₁
      exact hproj_fin.keyPresUnique Ap hAp ℓ₁ σ τ₁ hkp₁ Bp hBp ℓ₂ τ₂ hkp₂
    keyPresUniqueAbs := fun A₁ hA₁ ℓ₁ σ τ₁ hkp₁ B₁ hB₁ ℓ₂ τ₂ hkp₂ => by
      obtain ⟨Ap, hAp, rfl⟩ := hm_abs_p hA₁; obtain ⟨Bp, hBp, rfl⟩ := hm_abs_p hB₁
      exact hproj_fin.keyPresUniqueAbs Ap hAp ℓ₁ σ τ₁ hkp₁ Bp hBp ℓ₂ τ₂ hkp₂
    keyPresUniqueLoan := fun A₁ hA₁ ℓ₁ σ τ₁ hkp₁ ℓ₂ τ₂ hkp₂ => by
      obtain ⟨Ap, hAp, rfl⟩ := hm_abs_p hA₁
      exact hproj_fin.keyPresUniqueLoan Ap hAp ℓ₁ σ τ₁ hkp₁ ℓ₂ τ₂ hkp₂
    noKeyPresInValSyms := fun B hB ℓ s τ hkpB hc => by
      obtain ⟨Bp, hBp, rfl⟩ := hm_abs_p hB
      apply hproj_fin.noKeyPresInValSyms Bp hBp ℓ s τ hkpB
      rcases hc with ⟨id, v, hg, hcv⟩ | ⟨C, hC, hvs⟩
      · exact .inl ⟨id, v, hg, hcv⟩
      · obtain ⟨Cp, hCp, rfl⟩ := hm_abs_p hC; exact .inr ⟨Cp, hCp, hvs⟩
    keyPresHasMoreProjLoans := fun B hB ℓ s τ hkpB => by
      obtain ⟨Bp, hBp, rfl⟩ := hm_abs_p hB
      simpa [State.removeWaitsOnAll, List.map_map, Function.comp_def] using
        hproj_fin.keyPresHasMoreProjLoans Bp hBp ℓ s τ hkpB
    waitsIrrefl := hwaits_fin.irrefl
    waitsNodup := hwaits_fin.nodup
    waitsTargetsExist := hwaits_fin.targets_exist
    waitsAcyclic := hwaits_fin.acyclic
    pendingLoanTy := hpend_fin.loan_ty
    pendingBorrowTy := hpend_fin.borrow_ty
    pendingInSlotNodup := fun B hB => by
      obtain ⟨Bp, hBp, rfl⟩ := hm_abs_p hB; exact hproj_fin.pendingInSlotNodup Bp hBp
    pendingOutSlotNodup := fun B hB => by
      obtain ⟨Bp, hBp, rfl⟩ := hm_abs_p hB; exact hproj_fin.pendingOutSlotNodup Bp hBp
    pendingProjWF := hpend_fin
  }

/-! ## Section 3b: `reorg_endAbstractionNested_sound` -/

theorem BindShrReleasesEnvI.exists_of_eval {Ω_rem : State}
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
      exact ⟨hv', evalValData_congr_vars h'
        (fun σ _ => by simp [ρ₁, SemEnv.setVarOpt, DataEnv.lookup?_set])
        (fun σ _ => by simp [ρ₁, SemEnv.setVarOpt, DataEnv.lookup?_set])⟩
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
        have hd := EvalValData.det hev' (evalValData_congr_vars hev₀
          (fun σ _ => by simp [ρ₁, SemEnv.setVarOpt, DataEnv.lookup?_set])
          (fun σ _ => by simp [ρ₁, SemEnv.setVarOpt, DataEnv.lookup?_set]))
        cases hd
        exact ⟨hv', hev₀, hlook'⟩

theorem bindEndAbsPairs_getBack (outVals : List DataVal)
    (pairs : List (Unnamed × SymId × Ty)) (j : Nat) (ρ : SemEnv Eff) (a : AbsId) :
    (bindEndAbsPairs outVals pairs j ρ).getBack a = ρ.getBack a := by
  induction pairs generalizing j ρ with
  | nil => rfl
  | cons p rest ih => exact ih (j + 1) _

theorem bindEndAbsPairs_lookup_ne (outVals : List DataVal)
    (pairs : List (Unnamed × SymId × Ty)) (j : Nat) (ρ : SemEnv Eff) {x : VarKey}
    (hx : ∀ p ∈ pairs, x ≠ .sym p.2.1 ∧ x ≠ .anon p.1) :
    (bindEndAbsPairs outVals pairs j ρ).vars.lookup? x = ρ.vars.lookup? x := by
  induction pairs generalizing j ρ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, σ, τ⟩
    refine (ih (j + 1) _ fun q hq => hx q (.tail _ hq)).trans ?_
    simp [SemEnv.setVar, DataEnv.lookup?_set, (hx _ (.head _)).1, (hx _ (.head _)).2]

theorem bindEndAbsPairs_forall₂ (outVals : List DataVal)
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

theorem ReleaseAbsProjsI.projs_no_pending {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) :
    ∀ p ∈ ps, p.isPending = Bool.false := by
  induction h with
  | nil _ _ => intro _ hp; cases hp
  | keyPres _ _ _ _ _ _ _ _ ih =>
    intro p hp; rcases List.mem_cons.mp hp with rfl | htl
    · rfl
    · exact ih p htl
  | projBorrows _ _ _ _ _ _ _ _ _ _ ih =>
    intro p hp; rcases List.mem_cons.mp hp with rfl | htl
    · rfl
    · exact ih p htl
  | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih =>
    intro p hp; rcases List.mem_cons.mp hp with rfl | htl
    · rfl
    · exact ih p htl

private theorem abs_extra_inv_updateAbsProjs (Ω : State) (ancId : AbsId) (A_anc : RegionAbs)
    (newProjs : List AbsProj) (hall : Ω.AllUniqueAbs) (hanc : Ω.findAbs? ancId = some A_anc)
    (hpend : newProjs.filterMap AbsProj.pendingProjLoansSlotData? = A_anc.pendingProjLoansData) :
    (∀ B' ∈ (Ω.updateAbsProjs ancId newProjs).abs,
      ∃ B ∈ Ω.abs, B.absId = B'.absId ∧ B.waitsOn = B'.waitsOn ∧
        B.pendingProjLoansData = B'.pendingProjLoansData) ∧
    (∀ B ∈ Ω.abs,
      ∃ B' ∈ (Ω.updateAbsProjs ancId newProjs).abs,
        B.absId = B'.absId ∧ B.waitsOn = B'.waitsOn ∧
        B.pendingProjLoansData = B'.pendingProjLoansData) := by
  have hmem := List.mem_of_find?_eq_some hanc
  have hid := findAbs?_absId hanc
  constructor
  · intro B' hB'
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases he : B.absId = ancId
    · have hBA := abs_eq_of_nodup hall hB hmem (he.trans hid.symm)
      subst hBA
      refine ⟨B, hmem, by simp [hid], by simp [hid], ?_⟩
      simpa [hid, RegionAbs.pendingProjLoansData] using hpend.symm
    · simp only [beq_iff_eq, he, ↓reduceIte]; exact ⟨B, hB, rfl, rfl, rfl⟩
  · intro B hB
    refine ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
    by_cases he : B.absId = ancId
    · have hBA := abs_eq_of_nodup hall hB hmem (he.trans hid.symm)
      subst hBA
      refine ⟨by simp [hid], by simp [hid], ?_⟩
      simpa [hid, RegionAbs.pendingProjLoansData] using hpend.symm
    · simp [he]

theorem updateAbsProjs_allUniqueAbs (Ω : State) (ancId : AbsId) (newProjs : List AbsProj)
    (hall : Ω.AllUniqueAbs) : (Ω.updateAbsProjs ancId newProjs).AllUniqueAbs := by
  unfold State.AllUniqueAbs at hall ⊢
  have : (Ω.updateAbsProjs ancId newProjs).abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
    simp only [State.updateAbsProjs, List.map_map, Function.comp_def]
    exact List.map_congr_left fun B _ => by split <;> rfl
  rw [this]; exact hall

theorem ReleaseAbsProjsI.abs_extra_inv {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (hall : Ω.AllUniqueAbs) (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) :
    (∀ B' ∈ Ω'.abs, ∃ B ∈ Ω.abs, B.absId = B'.absId ∧ B.waitsOn = B'.waitsOn ∧
      B.pendingProjLoansData = B'.pendingProjLoansData) ∧
    (∀ B ∈ Ω.abs, ∃ B' ∈ Ω'.abs, B.absId = B'.absId ∧ B.waitsOn = B'.waitsOn ∧
      B.pendingProjLoansData = B'.pendingProjLoansData) := by
  induction h with
  | nil _ _ =>
    exact ⟨fun B hB => ⟨B, hB, rfl, rfl, rfl⟩, fun B hB => ⟨B, hB, rfl, rfl, rfl⟩⟩
  | @keyPres Ω₀ _ _ σ_old σ_new _ _ _ ancId A_anc _ _ hanc _ _ _ _ _ _ ih =>
    have hstep := abs_extra_inv_updateAbsProjs Ω₀ ancId A_anc (A_anc.projs.map (renameProjLoans σ_old σ_new))
      hall hanc (renameProjLoans_filterMap_pendingProjLoans σ_old σ_new A_anc.projs)
    have hall₁ := updateAbsProjs_allUniqueAbs Ω₀ ancId (A_anc.projs.map fun
        | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
        | p => p) hall
    have hih := ih hall₁
    have hmap_eq : A_anc.projs.map (renameProjLoans σ_old σ_new) = A_anc.projs.map (fun
        | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
        | p => p) := List.map_congr_left fun x _ => by cases x <;> rfl
    rw [hmap_eq] at hstep
    refine ⟨fun B' hB' => ?_, fun B hB => ?_⟩
    · obtain ⟨B₁, hB₁, h1, h2, h3⟩ := hih.1 B' hB'
      obtain ⟨B₀, hB₀, h4, h5, h6⟩ := hstep.1 B₁ hB₁
      exact ⟨B₀, hB₀, h4.trans h1, h5.trans h2, h6.trans h3⟩
    · obtain ⟨B₁, hB₁, h1, h2, h3⟩ := hstep.2 B hB
      obtain ⟨B', hB', h4, h5, h6⟩ := hih.2 B₁ hB₁
      exact ⟨B', hB', h1.trans h4, h2.trans h5, h3.trans h6⟩
  | @projBorrows Ω₀ _ _ _ _ _ _ _ _ ancId A_anc pre suf _ _ hanc _ hprojs _ _ _ _ _ _ _ ih =>
    have hp_eq : (pre ++ suf).filterMap AbsProj.pendingProjLoansSlotData? = A_anc.pendingProjLoansData := by
      dsimp only [RegionAbs.pendingProjLoansData]
      rw [hprojs]; simp [List.filterMap_append, List.filterMap_cons, AbsProj.pendingProjLoansSlotData?]
    have hstep := abs_extra_inv_updateAbsProjs Ω₀ ancId A_anc (pre ++ suf) hall hanc hp_eq
    have hih := ih (updateAbsProjs_allUniqueAbs Ω₀ ancId _ hall)
    refine ⟨fun B' hB' => ?_, fun B hB => ?_⟩
    · obtain ⟨B₁, hB₁, h1, h2, h3⟩ := hih.1 B' hB'
      obtain ⟨B₀, hB₀, h4, h5, h6⟩ := hstep.1 B₁ hB₁
      exact ⟨B₀, hB₀, h4.trans h1, h5.trans h2, h6.trans h3⟩
    · obtain ⟨B₁, hB₁, h1, h2, h3⟩ := hstep.2 B hB
      obtain ⟨B', hB', h4, h5, h6⟩ := hih.2 B₁ hB₁
      exact ⟨B', hB', h1.trans h4, h2.trans h5, h3.trans h6⟩
  | @projBorrowsEmpty Ω₀ _ _ _ _ _ _ _ _ ancId A_anc pre suf _ hanc _ hprojs _ _ _ _ _ _ _ ih =>
    have hp_eq : (pre ++ suf).filterMap AbsProj.pendingProjLoansSlotData? = A_anc.pendingProjLoansData := by
      dsimp only [RegionAbs.pendingProjLoansData]
      rw [hprojs]; simp [List.filterMap_append, List.filterMap_cons, AbsProj.pendingProjLoansSlotData?]
    have hstep := abs_extra_inv_updateAbsProjs Ω₀ ancId A_anc (pre ++ suf) hall hanc hp_eq
    have hih := ih (updateAbsProjs_allUniqueAbs Ω₀ ancId _ hall)
    refine ⟨fun B' hB' => ?_, fun B hB => ?_⟩
    · obtain ⟨B₁, hB₁, h1, h2, h3⟩ := hih.1 B' hB'
      obtain ⟨B₀, hB₀, h4, h5, h6⟩ := hstep.1 B₁ hB₁
      exact ⟨B₀, hB₀, h4.trans h1, h5.trans h2, h6.trans h3⟩
    · obtain ⟨B₁, hB₁, h1, h2, h3⟩ := hstep.2 B hB
      obtain ⟨B', hB', h4, h5, h6⟩ := hih.2 B₁ hB₁
      exact ⟨B', hB', h1.trans h4, h2.trans h5, h3.trans h6⟩

theorem RegionAbs.allOutSlotData_eq_of_no_pending {A : RegionAbs}
    (hnp : ∀ p ∈ A.projs, p.isPending = Bool.false) :
    A.allOutSlotData = A.outSlotData := by
  refine RegionAbs.allOutSlotData_of_no_pending ?_
  dsimp only [RegionAbs.pendingProjBorrowsData]
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  have h := hnp p hp
  cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows,
    AbsProj.pendingProjBorrowsSlotData?] at h ⊢

private theorem Val.activeLoansMutData_nil_of_hasNoLoans {v : Val} (h : v.hasNoLoans = Bool.true) :
    v.activeLoansMutData = [] := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => rfl
  | left v _ ih | right v _ ih | borrowMut _ v ih =>
    simp only [Val.hasNoLoans] at h; exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasNoLoans, Bool.and_eq_true] at h
    simp [Val.activeLoansMutData, ih₀ h.1, ih₁ h.2]
  | loanMut _ _ | loanShr _ _ => simp [Val.hasNoLoans] at h

theorem RegionAbs.allInSlotData_nil_of_no_loans_no_waits {A : RegionAbs}
    (childTys : AbsId → List DataTy)
    (hnl : A.hasNoActiveLoans = Bool.true) (hwaits : A.waitsOn = [])
    (hnp : ∀ p ∈ A.projs, p.isPending = Bool.false) :
    A.allInSlotData childTys = [] := by
  have hnl' : A.hasNoLoans = Bool.true := hnl
  simp only [RegionAbs.hasNoLoans, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hnl'
  have hp_pl : A.projs.filterMap AbsProj.projLoansSlotData? = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro p hp
    have hp' := hnl'.2 p hp
    cases p <;> simp [AbsProj.isActiveProj, AbsProj.projLoansSlotData?] at hp' ⊢
  have hp_pend : A.pendingProjLoansData = [] := by
    dsimp only [RegionAbs.pendingProjLoansData]
    rw [List.filterMap_eq_nil_iff]
    intro p hp
    have h := hnp p hp
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows,
      AbsProj.pendingProjLoansSlotData?] at h ⊢
  have hlm : A.loansMutData = [] := by
    dsimp only [RegionAbs.loansMutData]
    rw [List.flatMap_eq_nil_iff]
    intro v hv; exact Val.activeLoansMutData_nil_of_hasNoLoans (hnl'.1 v hv)
  have hin : A.inSlotData = [] := by
    dsimp only [RegionAbs.inSlotData, RegionAbs.projLoansData]
    rw [hlm, hp_pl]; rfl
  rw [RegionAbs.allInSlotData_of_no_pending_no_waits childTys hp_pend hwaits, hin]

theorem lookupSlotDataVal_zip_get {slots : List (SlotKey × DataTy)} {vals : List DataVal}
    (hnd : slots.Nodup) (hlen : slots.length = vals.length) (i : Nat) (hi : i < slots.length) :
    lookupSlotDataVal (slots.zip vals) slots[i] = vals[i]'(hlen ▸ hi) := by
  induction slots generalizing vals i with
  | nil => cases hi
  | cons s ss ih =>
    cases vals with
    | nil => cases hlen
    | cons v vs =>
      rw [List.nodup_cons] at hnd
      cases i with
      | zero => simp [lookupSlotDataVal]
      | succ j =>
        have hi' : j < ss.length := Nat.succ_lt_succ_iff.mp hi
        simp only [List.zip_cons_cons, List.getElem_cons_succ]
        have hne : s ≠ ss[j] := fun he => hnd.1 (he ▸ List.getElem_mem _)
        have hstep : lookupSlotDataVal ((s, v) :: ss.zip vs) ss[j] =
            lookupSlotDataVal (ss.zip vs) ss[j] := by
          dsimp only [lookupSlotDataVal, List.findSome?_cons]
          simp [beq_iff_eq, hne]
        rw [hstep]
        exact ih hnd.2 (Nat.succ.inj hlen) j hi'

theorem mem_inSlotData_slotKey {A : RegionAbs} {sk : SlotKey} {dty : DataTy}
    (h : (sk, dty) ∈ A.inSlotData) : (∃ ℓ, sk = .loan ℓ) ∨ (∃ σ R, sk = .symProj σ R) := by
  dsimp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData] at h
  rcases List.mem_append.mp h with hm | hm
  · obtain ⟨p, _, hp⟩ := List.mem_map.mp hm; cases hp; exact .inl ⟨p.1, rfl⟩
  · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hm
    cases p with
    | projLoans σ τ R =>
      simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hp
      rcases hp with ⟨_, _, hEq⟩; cases (Prod.mk.inj hEq).1; exact .inr ⟨σ, R, rfl⟩
    | _ => simp [AbsProj.projLoansSlotData?] at hp

theorem mem_pendingProjLoansData_slotKey {A : RegionAbs} {sk : SlotKey} {dty : DataTy}
    (h : (sk, dty) ∈ A.pendingProjLoansData) : ∃ ℓ R, sk = .pending ℓ R := by
  dsimp only [RegionAbs.pendingProjLoansData] at h
  obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp h
  cases p with
  | pendingProjLoans ℓ τ R =>
    simp only [AbsProj.pendingProjLoansSlotData?, Option.map_eq_some_iff] at hp
    rcases hp with ⟨_, _, hEq⟩; cases (Prod.mk.inj hEq).1; exact ⟨ℓ, R, rfl⟩
  | _ => simp [AbsProj.pendingProjLoansSlotData?] at hp

private theorem mem_mapIdx_childOut {cid : AbsId} {tys : List DataTy} {p : SlotKey × DataTy}
    (h : p ∈ tys.mapIdx (fun idx dty => (SlotKey.childOut cid idx, dty))) :
    ∃ i d, p = (.childOut cid i, d) := by
  obtain ⟨i, hi, hp⟩ := List.mem_mapIdx.mp h
  exact ⟨i, tys[i], hp.symm⟩

theorem mem_childOutSlotData_slotKey {A : RegionAbs} {childTys : AbsId → List DataTy}
    {sk : SlotKey} {dty : DataTy} (h : (sk, dty) ∈ A.childOutSlotData childTys) :
    ∃ cid i, sk = .childOut cid i := by
  dsimp only [RegionAbs.childOutSlotData] at h
  rw [List.mem_flatMap] at h
  obtain ⟨cid, _, hmem⟩ := h
  obtain ⟨i, d, hEq⟩ := mem_mapIdx_childOut hmem
  cases (Prod.mk.inj hEq).1; exact ⟨cid, i, rfl⟩

private theorem mapIdx_childOut_nodup (cid : AbsId) (tys : List DataTy) :
    (tys.mapIdx (fun idx dty => (SlotKey.childOut cid idx, dty))).Nodup := by
  rw [List.nodup_iff_eq_of_getElem_eq]
  intro i j hi hj hEq
  rw [List.getElem_mapIdx, List.getElem_mapIdx] at hEq
  exact (SlotKey.childOut.inj (Prod.mk.inj hEq).1).2

theorem childOutSlotData_nodup {A : RegionAbs} (childTys : AbsId → List DataTy)
    (hnd : A.waitsOn.Nodup) : (A.childOutSlotData childTys).Nodup := by
  dsimp only [RegionAbs.childOutSlotData]
  generalize hws : A.waitsOn = ws at hnd ⊢
  clear hws
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    rw [List.flatMap_cons, List.nodup_append]
    rw [List.nodup_cons] at hnd
    refine ⟨mapIdx_childOut_nodup w (childTys w), ih hnd.2, fun a ha b hb he => ?_⟩
    subst he
    obtain ⟨i₁, d₁, hEq₁⟩ := mem_mapIdx_childOut ha
    rw [List.mem_flatMap] at hb; obtain ⟨w', hw', hmem'⟩ := hb
    obtain ⟨i₂, d₂, hEq₂⟩ := mem_mapIdx_childOut hmem'
    rw [hEq₁] at hEq₂
    have hw_eq := (SlotKey.childOut.inj (Prod.mk.inj hEq₂).1).1
    exact hnd.1 (hw_eq ▸ hw')

theorem allInSlotData_nodup {A : RegionAbs} (childTys : AbsId → List DataTy)
    (h1 : A.inSlotData.Nodup) (h2 : A.pendingProjLoansData.Nodup) (h3 : A.waitsOn.Nodup) :
    (A.allInSlotData childTys).Nodup := by
  dsimp only [RegionAbs.allInSlotData]
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨h1, h2, fun ⟨sk, dty⟩ ha b hb he => ?_⟩, childOutSlotData_nodup childTys h3, fun ⟨sk, dty⟩ ha b hb he => ?_⟩
  · subst he
    obtain ⟨ℓ', R', hEq⟩ := mem_pendingProjLoansData_slotKey hb
    rcases mem_inSlotData_slotKey ha with ⟨ℓ, rfl⟩ | ⟨σ, R, rfl⟩ <;> cases hEq
  · subst he
    obtain ⟨cid, i, rfl⟩ := mem_childOutSlotData_slotKey hb
    rcases List.mem_append.mp ha with ha' | ha'
    · rcases mem_inSlotData_slotKey ha' with ⟨ℓ, hEq⟩ | ⟨σ, R, hEq⟩ <;> cases hEq
    · obtain ⟨ℓ, R, hEq⟩ := mem_pendingProjLoansData_slotKey ha'; cases hEq

theorem absProjKeyPresFor?_eq_findKeyPres?_n (ℓ : Loan) (ps : List AbsProj) :
    absProjKeyPresFor? ℓ ps = AbsProj.findKeyPres? ℓ ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | keyPres _ _ _ =>
      dsimp [absProjKeyPresFor?, AbsProj.findKeyPres?]
      split
      · rfl
      · exact ih
    | _ => exact ih

theorem ReleaseAbsProjsI.keyPres_mem {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) :
    ∀ ℓ σ_old τ, AbsProj.keyPres ℓ σ_old τ ∈ ps → ∃ σ_new, (σ_old, σ_new) ∈ kpPairs := by
  induction h with
  | nil _ _ => intro _ _ _ hm; cases hm
  | @keyPres _ _ ℓ' σ_old' σ_new' τ' _ _ _ _ _ hkp _ _ _ _ _ _ _ ih =>
    intro ℓ σ_old τ hm
    rcases List.mem_cons.mp hm with hEq | htl
    · cases hEq; exact ⟨σ_new', hkp⟩
    · exact ih ℓ σ_old τ htl
  | projBorrows _ _ _ _ _ _ _ _ _ _ ih =>
    intro ℓ σ_old τ hm
    rcases List.mem_cons.mp hm with hEq | htl
    · cases hEq
    · exact ih ℓ σ_old τ htl
  | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih =>
    intro ℓ σ_old τ hm
    rcases List.mem_cons.mp hm with hEq | htl
    · cases hEq
    · exact ih ℓ σ_old τ htl

private theorem countBorrowMut_sum_le_one_tail {v : Val} {vs : List Val}
    (h : ∀ ℓ', ((v :: vs).map fun x => x.countBorrowMut ℓ').sum ≤ 1) :
    ∀ ℓ', (vs.map fun x => x.countBorrowMut ℓ').sum ≤ 1 := fun ℓ' => by
  have h0 := h ℓ'; simp only [List.map_cons, List.sum_cons] at h0; omega

private theorem countBorrowMut_tail_zero_of_head_borrowMut {ℓ : Loan} {w : Val} {vs : List Val}
    (h : ((Val.borrowMut ℓ w :: vs).map fun x => x.countBorrowMut ℓ).sum ≤ 1) :
    (vs.map fun x => x.countBorrowMut ℓ).sum = 0 := by
  simp only [List.map_cons, List.sum_cons, Val.countBorrowMut, beq_self_eq_true, ↓reduceIte] at h
  omega

private theorem le_sum_of_mem_nat {α : Type _} (f : α → Nat) :
    ∀ {xs : List α} {x : α}, x ∈ xs → f x ≤ (xs.map f).sum
  | _ :: xs, _, .head _ => by simp only [List.map_cons, List.sum_cons]; omega
  | _ :: xs, x, .tail _ h => by
    have := le_sum_of_mem_nat f h
    simp only [List.map_cons, List.sum_cons]; omega

private theorem ReleaseAbsValsNestedI.nested_mem_borrowMut {projs : List AbsProj} {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω vs Ω' pairs nestedPairs shrPairs kpPairs) :
    ∀ u ℓ σ τ, (u, ℓ, σ, τ) ∈ nestedPairs → ∃ v ∈ vs, 1 ≤ v.countBorrowMut ℓ := by
  induction hrel with
  | nil => intro _ _ _ _ h; cases h
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih | mutBorrowKeyPres _ _ _ _ _ _ ih =>
    intro u ℓ σ τ h; obtain ⟨v, hv, hc⟩ := ih u ℓ σ τ h; exact ⟨v, .tail _ hv, hc⟩
  | mutBorrowPending _ _ _ _ _ _ _ ih =>
    intro u ℓ σ τ h
    rcases List.mem_cons.mp h with hEq | htl
    · rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨_, .head _, by simp [Val.countBorrowMut]⟩
    · obtain ⟨v, hv, hc⟩ := ih u ℓ σ τ htl; exact ⟨v, .tail _ hv, hc⟩

private theorem ReleaseAbsValsNestedI.kp_mem_borrowMut {projs : List AbsProj} {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω vs Ω' pairs nestedPairs shrPairs kpPairs) :
    ∀ σ_old σ_new, (σ_old, σ_new) ∈ kpPairs →
      ∃ ℓ τ, AbsProj.keyPres ℓ σ_old τ ∈ projs ∧ ∃ v ∈ vs, 1 ≤ v.countBorrowMut ℓ := by
  induction hrel with
  | nil => intro _ _ h; cases h
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih | mutBorrowPending _ _ _ _ _ _ _ ih =>
    intro σ_old σ_new h; obtain ⟨ℓ, τ, hkp, v, hv, hc⟩ := ih σ_old σ_new h
    exact ⟨ℓ, τ, hkp, v, .tail _ hv, hc⟩
  | mutBorrowKeyPres hkp _ _ _ _ _ ih =>
    intro σ_old σ_new h
    rcases List.mem_cons.mp h with hEq | htl
    · cases hEq
      exact ⟨_, _, AbsProj.findKeyPres?_mem hkp, _, .head _, by simp [Val.countBorrowMut]⟩
    · obtain ⟨ℓ, τ, hk, v, hv, hc⟩ := ih σ_old σ_new htl
      exact ⟨ℓ, τ, hk, v, .tail _ hv, hc⟩

private theorem ReleaseAbsValsNestedI.nested_disjoint_keyPres {projs : List AbsProj}
    {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω vs Ω' pairs nestedPairs shrPairs kpPairs)
    (hkp_uniq : ∀ ℓ₁ σ τ₁ ℓ₂ τ₂, AbsProj.keyPres ℓ₁ σ τ₁ ∈ projs →
      AbsProj.keyPres ℓ₂ σ τ₂ ∈ projs → ℓ₁ = ℓ₂)
    (hno_dup : ∀ ℓ', (vs.map fun v => v.countBorrowMut ℓ').sum ≤ 1)
    {u : Unnamed} {ℓ : Loan} {σ_new : SymId} {τ_in : Ty}
    {σ_old : SymId} {τ_kp : Ty}
    (hmem_n : (u, ℓ, σ_new, τ_in) ∈ nestedPairs)
    (hkp : AbsProj.findKeyPres? ℓ projs = some (σ_old, τ_kp)) :
    ¬ ∃ σ', (σ_old, σ') ∈ kpPairs := by
  induction hrel with
  | nil => cases hmem_n
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih =>
    exact ih (countBorrowMut_sum_le_one_tail hno_dup) hmem_n
  | @mutBorrowKeyPres _ _ ℓ₀ _ σ_old₀ σ_new₀ τ₀ vs₀ _ _ _ _ hkp₀ _ _ hrest _ _ ih =>
    rintro ⟨σ', hmem_k⟩
    rcases List.mem_cons.mp hmem_k with hEq | htl
    · cases hEq
      have hℓeq : ℓ₀ = ℓ := hkp_uniq ℓ₀ σ_old τ₀ ℓ τ_kp
        (AbsProj.findKeyPres?_mem hkp₀) (AbsProj.findKeyPres?_mem hkp)
      subst hℓeq
      have hz := countBorrowMut_tail_zero_of_head_borrowMut (hno_dup ℓ₀)
      obtain ⟨v, hv, hc⟩ := ReleaseAbsValsNestedI.nested_mem_borrowMut hrest u ℓ₀ σ_new τ_in hmem_n
      have hle := le_sum_of_mem_nat (fun x => x.countBorrowMut ℓ₀) hv
      omega
    · exact ih (countBorrowMut_sum_le_one_tail hno_dup) hmem_n ⟨σ', htl⟩
  | @mutBorrowPending _ _ ℓ₀ u₀ σ_new₀ τ_in₀ vs₀ _ _ _ _ _ _ _ _ hrest _ _ ih =>
    rintro ⟨σ', hmem_k⟩
    rcases List.mem_cons.mp hmem_n with hEq | htl
    · cases hEq
      have hz := countBorrowMut_tail_zero_of_head_borrowMut (hno_dup ℓ)
      obtain ⟨ℓ', τ', hkp', v, hv, hc⟩ :=
        ReleaseAbsValsNestedI.kp_mem_borrowMut hrest σ_old σ' hmem_k
      have hℓeq : ℓ' = ℓ := hkp_uniq ℓ' σ_old τ' ℓ τ_kp hkp' (AbsProj.findKeyPres?_mem hkp)
      subst hℓeq
      have hle := le_sum_of_mem_nat (fun x => x.countBorrowMut ℓ') hv
      omega
    · exact ih (countBorrowMut_sum_le_one_tail hno_dup) htl ⟨σ', hmem_k⟩

theorem ReleaseAbsValsNestedI.nested_no_keyPres {projs : List AbsProj}
    {Ω Ω_mid Ω_p : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsValsNestedI projs Ω vs Ω_mid pairs nestedPairs shrPairs kpPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid projs kpPairs Ω_p links)
    (hkp_uniq : ∀ ℓ₁ σ τ₁ ℓ₂ τ₂, AbsProj.keyPres ℓ₁ σ τ₁ ∈ projs →
      AbsProj.keyPres ℓ₂ σ τ₂ ∈ projs → ℓ₁ = ℓ₂)
    (hno_dup : ∀ ℓ', (vs.map fun v => v.countBorrowMut ℓ').sum ≤ 1)
    {u : Unnamed} {ℓ : Loan} {σ_new : SymId} {τ_in : Ty}
    (hmem_n : (u, ℓ, σ_new, τ_in) ∈ nestedPairs) :
    AbsProj.findKeyPres? ℓ projs = none := by
  cases hf : AbsProj.findKeyPres? ℓ projs with
  | none => rfl
  | some pair =>
    rcases pair with ⟨σ_old, τ_kp⟩
    exfalso
    exact ReleaseAbsValsNestedI.nested_disjoint_keyPres hrel hkp_uniq hno_dup hmem_n hf
      (ReleaseAbsProjsI.keyPres_mem hrelProjs ℓ σ_old τ_kp (AbsProj.findKeyPres?_mem hf))

private def replicateStar (n : Nat) (P : IProp GF) : IProp GF :=
  Nat.rec iprop(emp) (fun _ acc => iprop(P ∗ acc)) n

private theorem replicateStar_dup {P : IProp GF} (hdup : P ⊢ P ∗ P) :
    ∀ n, P ⊢ replicateStar n P
  | 0 => by change P ⊢ iprop(emp); iintro _; ipureintro; trivial
  | n + 1 => by
    dsimp only [replicateStar]
    exact hdup.trans (BI.sep_mono .rfl (replicateStar_dup hdup n))

private theorem replicateStar_le_one {n : Nat} {P : IProp GF} (hle : n ≤ 1) :
    (if 0 < n then P else iprop(emp)) ⊢ replicateStar n P := by
  cases n with
  | zero => dsimp [replicateStar]; exact .rfl
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; dsimp only [replicateStar]
    simp only [Nat.zero_lt_succ, ↓reduceIte]
    exact (BI.sep_emp (PROP := IProp GF)).mpr

theorem foldl_resolvePending_vars {E : LeanDev.ITree.Effect}
    (childTys : AbsId → List DataTy) (ℓ : Loan) (σ_new : SymId)
    (absList : List RegionAbs) (ρ : SemEnv E) :
    (absList.foldl (fun acc B =>
      if B.projs.any (fun p => p.isPendingProjLoans && p.containsLoan ℓ) then
        match acc.getBack B.absId with
        | some backB => acc.setBack B.absId (wrapBackResolvePendingLoan ℓ σ_new B childTys backB)
        | none => acc
      else acc) ρ).vars = ρ.vars := by
  induction absList generalizing ρ with
  | nil => rfl
  | cons B Bs ih =>
    dsimp only [List.foldl_cons]
    refine (ih _).trans ?_
    split
    · cases ρ.getBack B.absId <;> simp [SemEnv.setBack]
    · rfl

theorem foldl_resolvePending_getBack_not_mem {E : LeanDev.ITree.Effect}
    (childTys : AbsId → List DataTy) (ℓ : Loan) (σ_new : SymId)
    (absList : List RegionAbs) (ρ : SemEnv E) {cid : AbsId}
    (hnot : ∀ B ∈ absList, B.absId ≠ cid) :
    (absList.foldl (fun acc B =>
      if B.projs.any (fun p => p.isPendingProjLoans && p.containsLoan ℓ) then
        match acc.getBack B.absId with
        | some backB => acc.setBack B.absId (wrapBackResolvePendingLoan ℓ σ_new B childTys backB)
        | none => acc
      else acc) ρ).getBack cid = ρ.getBack cid := by
  induction absList generalizing ρ with
  | nil => rfl
  | cons B Bs ih =>
    dsimp only [List.foldl_cons]
    refine (ih _ fun C hC => hnot C (.tail _ hC)).trans ?_
    have hne : B.absId ≠ cid := hnot B (.head _)
    split
    · cases ρ.getBack B.absId with
      | none => rfl
      | some backB => simp [SemEnv.getBack, SemEnv.setBack, hne.symm]
    · rfl

theorem foldl_resolvePending_getBack_mem {E : LeanDev.ITree.Effect}
    (childTys : AbsId → List DataTy) (ℓ : Loan) (σ_new : SymId)
    (absList : List RegionAbs) (ρ : SemEnv E) {B : RegionAbs} {backB : BackClosure E}
    (hnd : (absList.map RegionAbs.absId).Nodup) (hmem : B ∈ absList)
    (hback : ρ.getBack B.absId = some backB) :
    (absList.foldl (fun acc C =>
      if C.projs.any (fun p => p.isPendingProjLoans && p.containsLoan ℓ) then
        match acc.getBack C.absId with
        | some backC => acc.setBack C.absId (wrapBackResolvePendingLoan ℓ σ_new C childTys backC)
        | none => acc
      else acc) ρ).getBack B.absId =
      some (if B.projs.any (fun p => p.isPendingProjLoans && p.containsLoan ℓ) then
        wrapBackResolvePendingLoan ℓ σ_new B childTys backB else backB) := by
  induction absList generalizing ρ with
  | nil => cases hmem
  | cons C Cs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    dsimp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hnot : ∀ D ∈ Cs, D.absId ≠ B.absId := fun D hD he => hnd.1 ⟨D, hD, he⟩
      rw [foldl_resolvePending_getBack_not_mem childTys ℓ σ_new Cs _ hnot]
      by_cases hcond : (B.projs.any fun p => p.isPendingProjLoans && p.containsLoan ℓ) = Bool.true
      · simp only [hcond, ↓reduceIte, hback, SemEnv.getBack_setBack]
      · simp only [Bool.not_eq_true] at hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, hback]
    · have hne : C.absId ≠ B.absId := fun he => hnd.1 ⟨B, htl, he.symm⟩
      refine ih _ hnd.2 htl ?_
      split
      · cases ρ.getBack C.absId with
        | none => exact hback
        | some backC => simpa [SemEnv.getBack, SemEnv.setBack, hne.symm] using hback
      · exact hback

theorem map_lookupSlotDataVal_zip {slots : List (SlotKey × DataTy)} {vals : List DataVal}
    (hnd : slots.Nodup) (hlen : vals.length = slots.length) :
    slots.map (lookupSlotDataVal (slots.zip vals)) = vals := by
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  rw [List.getElem_map]
  exact lookupSlotDataVal_zip_get hnd hlen.symm i (by simp at hi; exact hi)

private theorem mem_remapTable_slotKey {ℓ : Loan} {σ_new : SymId}
    {newTable : List ((SlotKey × DataTy) × DataVal)} {ps : List AbsProj}
    {e : (SlotKey × DataTy) × DataVal}
    (he : e ∈ ps.filterMap (fun
      | .pendingProjLoans ℓ' τ R =>
        if ℓ' == ℓ then
          (giveBackDataTy? R τ).map fun dty =>
            ((SlotKey.pending ℓ R, dty), lookupSlotDataVal newTable (.symProj σ_new R, dty))
        else none
      | _ => none)) :
    ∃ R, e.1.1 = .pending ℓ R := by
  obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp he
  cases p with
  | pendingProjLoans ℓ' τ R =>
    dsimp only at hp
    split at hp
    · simp only [Option.map_eq_some_iff] at hp
      rcases hp with ⟨dty, _, hEq⟩; cases hEq; exact ⟨R, rfl⟩
    · cases hp
  | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp

private theorem lookupSlotDataVal_remapTable_append_ne_pending {ℓ : Loan} {σ_new : SymId}
    {newTable : List ((SlotKey × DataTy) × DataVal)} {ps : List AbsProj}
    {sk : SlotKey} {dty : DataTy} (hne : ∀ R, sk ≠ .pending ℓ R) :
    lookupSlotDataVal
      ((ps.filterMap fun
        | .pendingProjLoans ℓ' τ R =>
          if ℓ' == ℓ then
            (giveBackDataTy? R τ).map fun dty =>
              ((SlotKey.pending ℓ R, dty), lookupSlotDataVal newTable (.symProj σ_new R, dty))
          else none
        | _ => none) ++ newTable) (sk, dty) =
      lookupSlotDataVal newTable (sk, dty) := by
  let rem := ps.filterMap fun
    | .pendingProjLoans ℓ' τ R =>
      if ℓ' == ℓ then
        (giveBackDataTy? R τ).map fun dty =>
          ((SlotKey.pending ℓ R, dty), lookupSlotDataVal newTable (.symProj σ_new R, dty))
      else none
    | _ => none
  change lookupSlotDataVal (rem ++ newTable) (sk, dty) = lookupSlotDataVal newTable (sk, dty)
  have hnone : rem.findSome? (fun (q, dv) => if q == (sk, dty) then some dv else none) = none := by
    rw [List.findSome?_eq_none_iff]
    rintro ⟨⟨sk', dty'⟩, dv⟩ hm
    obtain ⟨R, rfl⟩ := mem_remapTable_slotKey hm
    simp [beq_iff_eq, (hne R).symm]
  dsimp only [lookupSlotDataVal]
  rw [List.findSome?_append, hnone]; rfl

private theorem lookupSlotDataVal_remapTable_pending_self {ℓ : Loan} {σ_new : SymId}
    {newTable : List ((SlotKey × DataTy) × DataVal)} {ps : List AbsProj}
    (hnd : (ps.filterMap AbsProj.pendingProjLoansSlotData?).Nodup)
    {τ : Ty} {R : List RegionVar} {dty : DataTy}
    (hmem : AbsProj.pendingProjLoans ℓ τ R ∈ ps) (hdty : giveBackDataTy? R τ = some dty) :
    lookupSlotDataVal
      ((ps.filterMap fun
        | .pendingProjLoans ℓ' τ R =>
          if ℓ' == ℓ then
            (giveBackDataTy? R τ).map fun dty =>
              ((SlotKey.pending ℓ R, dty), lookupSlotDataVal newTable (.symProj σ_new R, dty))
          else none
        | _ => none) ++ newTable) (.pending ℓ R, dty) =
      lookupSlotDataVal newTable (.symProj σ_new R, dty) := by
  let f : AbsProj → Option ((SlotKey × DataTy) × DataVal) := fun
    | .pendingProjLoans ℓ' τ R =>
      if ℓ' == ℓ then
        (giveBackDataTy? R τ).map fun dty =>
          ((SlotKey.pending ℓ R, dty), lookupSlotDataVal newTable (.symProj σ_new R, dty))
      else none
    | _ => none
  suffices h : ((ps.filterMap f).findSome?
      (fun (q, dv) => if q == (SlotKey.pending ℓ R, dty) then some dv else none)) =
      some (lookupSlotDataVal newTable (.symProj σ_new R, dty)) by
    dsimp only [lookupSlotDataVal]
    change (match ((ps.filterMap f ++ newTable).findSome?
        (fun (q, dv) => if q == (SlotKey.pending ℓ R, dty) then some dv else none)) with
      | some dv => dv | none => defaultValOfDataTy dty) = _
    rw [List.findSome?_append, h]; rfl
  induction ps with
  | nil => cases hmem
  | cons p ps ih =>
    have ih' := ih (nodup_filterMap_tail hnd)
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [List.filterMap_cons]
      have hf : f (AbsProj.pendingProjLoans ℓ τ R) =
          some ((SlotKey.pending ℓ R, dty), lookupSlotDataVal newTable (.symProj σ_new R, dty)) := by
        simp [f, hdty]
      rw [hf, List.findSome?_cons]; simp
    · rw [List.filterMap_cons]
      cases p with
      | pendingProjLoans ℓ' τ' R' =>
        by_cases he : (ℓ' == ℓ) = Bool.true
        · have he' : ℓ' = ℓ := beq_iff_eq.mp he
          cases hg : giveBackDataTy? R' τ' with
          | none =>
            have hf : f (AbsProj.pendingProjLoans ℓ' τ' R') = none := by simp [f, he', hg]
            rw [hf]; exact ih' htl
          | some dty' =>
            have hf : f (AbsProj.pendingProjLoans ℓ' τ' R') =
                some ((SlotKey.pending ℓ R', dty'), lookupSlotDataVal newTable (.symProj σ_new R', dty')) := by
              simp [f, he', hg]
            have hne : (SlotKey.pending ℓ R', dty') ≠ (SlotKey.pending ℓ R, dty) := by
              rw [List.filterMap_cons] at hnd
              simp only [AbsProj.pendingProjLoansSlotData?, hg, Option.map_some, List.nodup_cons] at hnd
              intro hEq
              have hmem_slot : (SlotKey.pending ℓ R, dty) ∈ ps.filterMap AbsProj.pendingProjLoansSlotData? :=
                List.mem_filterMap.mpr ⟨.pendingProjLoans ℓ τ R, htl, by
                  simp [AbsProj.pendingProjLoansSlotData?, hdty]⟩
              rw [he'] at hnd
              exact hnd.1 (hEq ▸ hmem_slot)
            have hq_ne : ((SlotKey.pending ℓ R', dty') == (SlotKey.pending ℓ R, dty)) = Bool.false :=
              beq_false_of_ne hne
            rw [hf, List.findSome?_cons]; dsimp only; rw [hq_ne]
            exact ih' htl
        · have hbf : (ℓ' == ℓ) = Bool.false := Bool.eq_false_iff.mpr he
          have hf : f (AbsProj.pendingProjLoans ℓ' τ' R') = none := by
            dsimp only [f]; rw [hbf]; simp
          rw [hf]; exact ih' htl
      | projLoans σ' τ' R' =>
        rw [show f (AbsProj.projLoans σ' τ' R') = none from rfl]; exact ih' htl
      | projBorrows σ' τ' R' =>
        rw [show f (AbsProj.projBorrows σ' τ' R') = none from rfl]; exact ih' htl
      | pendingProjBorrows ℓ' τ' R' =>
        rw [show f (AbsProj.pendingProjBorrows ℓ' τ' R') = none from rfl]; exact ih' htl
      | keyPres ℓ' σ' τ' =>
        rw [show f (AbsProj.keyPres ℓ' σ' τ') = none from rfl]; exact ih' htl

private theorem replicateStar_succ (n : Nat) (P : IProp GF) :
    replicateStar (n + 1) P = iprop(P ∗ replicateStar n P) := rfl

private theorem countP_pending_cons_false {p : AbsProj} {ps : List AbsProj} {ℓ : Loan}
    (h : (p.isPendingProjLoans && p.containsLoan ℓ) = false) :
    (p :: ps).countP (fun q => q.isPendingProjLoans && q.containsLoan ℓ) =
      ps.countP (fun q => q.isPendingProjLoans && q.containsLoan ℓ) := by
  simp only [List.countP_cons, h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem countP_pending_cons_true {τ : Ty} {R : List RegionVar}
    {ps : List AbsProj} {ℓ : Loan} :
    (AbsProj.pendingProjLoans ℓ τ R :: ps).countP (fun q => q.isPendingProjLoans && q.containsLoan ℓ) =
      ps.countP (fun q => q.isPendingProjLoans && q.containsLoan ℓ) + 1 := by
  simp only [List.countP_cons, AbsProj.isPendingProjLoans, AbsProj.containsLoan,
    beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem absProjShrInputs_resolvePending {γt : LLBC.ThreadId}
    {S_sym S_sym' : SymCtx} {ctx : NestedResCtx GF} {ℓ : Loan} {σ_new : SymId}
    {r_new : SymReal} (hS_new : S_sym' σ_new = some r_new) :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, ∀ σ, p.containsSym σ = Bool.true → S_sym' σ = S_sym σ) →
      replicateStar (ps.countP fun p => p.isPendingProjLoans && p.containsLoan ℓ)
          (ctx.resBor ℓ r_new.lv r_new.shrOrig) ∗
        absProjShrInputs (GF := GF) γt S_sym' (ps.map (AbsProj.resolvePendingLoan ℓ σ_new)) ∗
        absPendingProjShrInputs γt ctx (ps.map (AbsProj.resolvePendingLoan ℓ σ_new)) ⊢
          absProjShrInputs γt S_sym ps ∗ absPendingProjShrInputs γt ctx ps
  | [], _ => by
    dsimp [replicateStar, List.map, absProjShrInputs, absPendingProjShrInputs]
    iintro ⟨_, H1, H2⟩; iframe H1 H2
  | p :: ps, hS_keep => by
    have ih := absProjShrInputs_resolvePending (γt := γt) (ctx := ctx) (ℓ := ℓ) (ps := ps)
      hS_new fun q hq => hS_keep q (.tail _ hq)
    cases p with
    | projLoans σ τ R =>
      rw [countP_pending_cons_false rfl]
      rw [List.map_cons]; dsimp only [AbsProj.resolvePendingLoan, absProjShrInputs, absPendingProjShrInputs]
      have hS_eq := hS_keep (.projLoans σ τ R) (.head _) σ (by simp [AbsProj.containsSym])
      iintro ⟨Hrep, ⟨Hp, Hps⟩, Hpp⟩
      ihave ⟨Hps', Hpp'⟩ := ih $$ [Hrep Hps Hpp]; · iframe Hrep Hps Hpp
      isplitr [Hpp']
      · irevert Hp; dsimp only [projShrAtom]; rw [← hS_eq]; iintro Hp; iframe Hp Hps'
      · iexact Hpp'
    | projBorrows σ τ R =>
      rw [countP_pending_cons_false rfl]
      rw [List.map_cons]; dsimp only [AbsProj.resolvePendingLoan, absProjShrInputs, absPendingProjShrInputs]
      exact ih
    | pendingProjBorrows σ τ R =>
      rw [countP_pending_cons_false rfl]
      rw [List.map_cons]; dsimp only [AbsProj.resolvePendingLoan, absProjShrInputs, absPendingProjShrInputs]
      exact ih
    | keyPres σ τ R =>
      rw [countP_pending_cons_false rfl]
      rw [List.map_cons]; dsimp only [AbsProj.resolvePendingLoan, absProjShrInputs, absPendingProjShrInputs]
      exact ih
    | pendingProjLoans ℓ' τ R =>
      by_cases he : ℓ' = ℓ
      · subst he
        rw [countP_pending_cons_true, replicateStar_succ, List.map_cons]
        dsimp only [AbsProj.resolvePendingLoan]
        simp only [beq_self_eq_true, ↓reduceIte]
        dsimp only [absProjShrInputs, absPendingProjShrInputs]
        iintro ⟨⟨Hrb, Hrep⟩, ⟨Hp, Hps⟩, Hpp⟩
        ihave ⟨Hps', Hpp'⟩ := ih $$ [Hrep Hps Hpp]; · iframe Hrep Hps Hpp
        isplitl [Hps']; · iexact Hps'
        · isplitr [Hpp']
          · dsimp only [pendingProjLoanShrAtom]
            iexists r_new.lv, r_new.shrOrig
            irevert Hp; dsimp only [projShrAtom]; rw [hS_new]; iintro Hp
            iframe Hrb Hp
          · iexact Hpp'
      · have hc : (AbsProj.isPendingProjLoans (AbsProj.pendingProjLoans ℓ' τ R) &&
            AbsProj.containsLoan ℓ (AbsProj.pendingProjLoans ℓ' τ R)) = false := by
          simp [AbsProj.isPendingProjLoans, AbsProj.containsLoan, beq_false_of_ne (Ne.symm he)]
        rw [countP_pending_cons_false hc, List.map_cons]
        dsimp only [AbsProj.resolvePendingLoan]
        simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
        dsimp only [absProjShrInputs, absPendingProjShrInputs]
        iintro ⟨Hrep, Hps, ⟨Hp, Hpp⟩⟩
        ihave ⟨Hps', Hpp'⟩ := ih $$ [Hrep Hps Hpp]; · iframe Hrep Hps Hpp
        isplitl [Hps']; · iexact Hps'
        · iframe Hp Hpp'

private theorem absPendingProjInputs_resolvePending {γt : LLBC.ThreadId}
    {S_sym S_sym' : SymCtx} {ctx : NestedResCtx GF} {ℓ : Loan} {σ_new : SymId}
    {r_new : SymReal} (hS_new : S_sym' σ_new = some r_new)
    {newTable origTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, ∀ σ, p.containsSym σ = Bool.true → S_sym' σ = S_sym σ) →
      (∀ σ τ R dty, AbsProj.projLoans σ τ R ∈ ps → giveBackDataTy? R τ = some dty →
        lookupSlotDataVal origTable (.symProj σ R, dty) = lookupSlotDataVal newTable (.symProj σ R, dty)) →
      (∀ τ R dty, AbsProj.pendingProjLoans ℓ τ R ∈ ps → giveBackDataTy? R τ = some dty →
        lookupSlotDataVal origTable (.pending ℓ R, dty) = lookupSlotDataVal newTable (.symProj σ_new R, dty)) →
      (∀ ℓ' τ R dty, ℓ' ≠ ℓ → AbsProj.pendingProjLoans ℓ' τ R ∈ ps → giveBackDataTy? R τ = some dty →
        lookupSlotDataVal origTable (.pending ℓ' R, dty) = lookupSlotDataVal newTable (.pending ℓ' R, dty)) →
      replicateStar (ps.countP fun p => p.isPendingProjLoans && p.containsLoan ℓ)
          (ctx.resBor ℓ r_new.lv r_new.shrOrig) ∗
        absProjMutInputs (GF := GF) γt S_sym' (ps.map (AbsProj.resolvePendingLoan ℓ σ_new))
          (((ps.map (AbsProj.resolvePendingLoan ℓ σ_new)).filterMap AbsProj.projLoansSlotData?).map
            (lookupSlotDataVal newTable)) ∗
        absPendingProjInputs γt ctx (ps.map (AbsProj.resolvePendingLoan ℓ σ_new))
          (((ps.map (AbsProj.resolvePendingLoan ℓ σ_new)).filterMap AbsProj.pendingProjLoansSlotData?).map
            (lookupSlotDataVal newTable)) ∗
        absProjShrInputs γt S_sym' (ps.map (AbsProj.resolvePendingLoan ℓ σ_new)) ⊢
          absProjMutInputs γt S_sym ps
            ((ps.filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal origTable)) ∗
          absPendingProjInputs γt ctx ps
            ((ps.filterMap AbsProj.pendingProjLoansSlotData?).map (lookupSlotDataVal origTable)) ∗
          absProjShrInputs γt S_sym ps
  | [], _, _, _, _ => by
    dsimp [replicateStar, List.map, List.filterMap, absProjMutInputs, absPendingProjInputs, absProjShrInputs]
    iintro ⟨_, H1, H2, H3⟩; iframe H1 H2 H3
  | p :: ps, hS_keep, hpl, hp_self, hp_other => by
    have ih := absPendingProjInputs_resolvePending (γt := γt) (ctx := ctx) (ℓ := ℓ) (ps := ps)
      hS_new (newTable := newTable) (origTable := origTable)
      (fun q hq => hS_keep q (.tail _ hq))
      (fun σ τ R dty hq => hpl σ τ R dty (.tail _ hq))
      (fun τ R dty hq => hp_self τ R dty (.tail _ hq))
      (fun ℓ' τ R dty hne hq => hp_other ℓ' τ R dty hne (.tail _ hq))
    cases p with
    | projLoans σ τ R =>
      rw [countP_pending_cons_false rfl, List.map_cons]
      dsimp only [AbsProj.resolvePendingLoan, absProjShrInputs]
      have hS_eq := hS_keep (.projLoans σ τ R) (.head _) σ (by simp [AbsProj.containsSym])
      cases hg : giveBackDataTy? R τ with
      | none =>
        simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, AbsProj.pendingProjLoansSlotData?,
          hg, Option.map_none]
        dsimp only [absProjMutInputs, absPendingProjInputs]; rw [hg]
        iintro ⟨Hrep, Hpm, Hpp, ⟨Hp, Hps⟩⟩
        ihave ⟨Hpm', Hpp', Hps'⟩ := ih $$ [Hrep Hpm Hpp Hps]; · iframe Hrep Hpm Hpp Hps
        iframe Hpm' Hpp'
        irevert Hp; dsimp only [projShrAtom]; rw [← hS_eq]; iintro Hp; iframe Hp Hps'
      | some dty =>
        have hlk := hpl σ τ R dty (.head _) hg
        simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, AbsProj.pendingProjLoansSlotData?,
          hg, Option.map_some, List.map_cons]
        dsimp only [absProjMutInputs, absPendingProjInputs]; rw [hg]
        iintro ⟨Hrep, ⟨Hma, Hpm⟩, Hpp, ⟨Hsa, Hps⟩⟩
        ihave ⟨Hpm', Hpp', Hps'⟩ := ih $$ [Hrep Hpm Hpp Hps]; · iframe Hrep Hpm Hpp Hps
        isplitl [Hma Hpm']
        · isplitl [Hma]
          · irevert Hma; dsimp only [projMutAtom]; rw [← hS_eq, hlk]; iintro Hma; iexact Hma
          · iexact Hpm'
        isplitl [Hpp']; · iexact Hpp'
        · irevert Hsa; dsimp only [projShrAtom]; rw [← hS_eq]; iintro Hsa; iframe Hsa Hps'
    | projBorrows σ τ R =>
      rw [countP_pending_cons_false rfl, List.map_cons]
      dsimp only [AbsProj.resolvePendingLoan]
      rw [List.filterMap_cons, List.filterMap_cons, List.filterMap_cons, List.filterMap_cons]
      dsimp only [AbsProj.projLoansSlotData?, AbsProj.pendingProjLoansSlotData?,
        absProjMutInputs, absPendingProjInputs, absProjShrInputs]
      exact ih
    | pendingProjBorrows σ τ R =>
      rw [countP_pending_cons_false rfl, List.map_cons]
      dsimp only [AbsProj.resolvePendingLoan]
      rw [List.filterMap_cons, List.filterMap_cons, List.filterMap_cons, List.filterMap_cons]
      dsimp only [AbsProj.projLoansSlotData?, AbsProj.pendingProjLoansSlotData?,
        absProjMutInputs, absPendingProjInputs, absProjShrInputs]
      exact ih
    | keyPres σ τ R =>
      rw [countP_pending_cons_false rfl, List.map_cons]
      dsimp only [AbsProj.resolvePendingLoan]
      rw [List.filterMap_cons, List.filterMap_cons, List.filterMap_cons, List.filterMap_cons]
      dsimp only [AbsProj.projLoansSlotData?, AbsProj.pendingProjLoansSlotData?,
        absProjMutInputs, absPendingProjInputs, absProjShrInputs]
      exact ih
    | pendingProjLoans ℓ' τ R =>
      by_cases he : ℓ' = ℓ
      · subst he
        rw [countP_pending_cons_true, replicateStar_succ, List.map_cons]
        dsimp only [AbsProj.resolvePendingLoan]
        simp only [beq_self_eq_true, ↓reduceIte]
        dsimp only [absProjShrInputs]
        cases hg : giveBackDataTy? R τ with
        | none =>
          simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, AbsProj.pendingProjLoansSlotData?,
            hg, Option.map_none]
          dsimp only [absProjMutInputs, absPendingProjInputs]; rw [hg]
          iintro ⟨⟨Hrb, Hrep⟩, Hpm, Hpp, ⟨Hsa, Hps⟩⟩
          ihave ⟨Hpm', Hpp', Hps'⟩ := ih $$ [Hrep Hpm Hpp Hps]; · iframe Hrep Hpm Hpp Hps
          iframe Hpm'
          isplitr [Hps']
          · isplitr [Hpp']
            · dsimp only [pendingProjLoanShrAtom]
              iexists r_new.lv, r_new.shrOrig
              irevert Hsa; dsimp only [projShrAtom]; rw [hS_new]; iintro Hsa
              iframe Hrb Hsa
            · iexact Hpp'
          · iexact Hps'
        | some dty =>
          have hlk := hp_self τ R dty (.head _) hg
          simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, AbsProj.pendingProjLoansSlotData?,
            hg, Option.map_some, List.map_cons]
          dsimp only [absProjMutInputs, absPendingProjInputs]; rw [hg]
          iintro ⟨⟨Hrb, Hrep⟩, ⟨Hma, Hpm⟩, Hpp, ⟨Hsa, Hps⟩⟩
          ihave ⟨Hpm', Hpp', Hps'⟩ := ih $$ [Hrep Hpm Hpp Hps]; · iframe Hrep Hpm Hpp Hps
          iframe Hpm'
          isplitr [Hps']
          · isplitr [Hpp']
            · dsimp only [pendingProjLoanAtom]
              iexists r_new.lv, r_new.shrOrig
              irevert Hsa Hma; dsimp only [projShrAtom, projMutAtom]
              rw [hS_new]; rw [hlk]; iintro Hsa Hma
              iframe Hrb Hsa Hma
            · iexact Hpp'
          · iexact Hps'
      · have hc : (AbsProj.isPendingProjLoans (AbsProj.pendingProjLoans ℓ' τ R) &&
            AbsProj.containsLoan ℓ (AbsProj.pendingProjLoans ℓ' τ R)) = false := by
          simp [AbsProj.isPendingProjLoans, AbsProj.containsLoan, beq_false_of_ne (Ne.symm he)]
        rw [countP_pending_cons_false hc, List.map_cons]
        dsimp only [AbsProj.resolvePendingLoan]
        simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
        dsimp only [absProjShrInputs]
        cases hg : giveBackDataTy? R τ with
        | none =>
          simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, AbsProj.pendingProjLoansSlotData?,
            hg, Option.map_none]
          dsimp only [absProjMutInputs, absPendingProjInputs]; rw [hg]; dsimp only
          iintro ⟨Hrep, Hpm, ⟨Hpa, Hpp⟩, Hps⟩
          ihave ⟨Hpm', Hpp', Hps'⟩ := ih $$ [Hrep Hpm Hpp Hps]; · iframe Hrep Hpm Hpp Hps
          iframe Hpm'; isplitr [Hps']; · iframe Hpa Hpp'
          · iexact Hps'
        | some dty =>
          have hlk := hp_other ℓ' τ R dty he (.head _) hg
          simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, AbsProj.pendingProjLoansSlotData?,
            hg, Option.map_some, List.map_cons]
          dsimp only [absProjMutInputs, absPendingProjInputs]; rw [hg]; dsimp only
          iintro ⟨Hrep, Hpm, ⟨Hpa, Hpp⟩, Hps⟩
          ihave ⟨Hpm', Hpp', Hps'⟩ := ih $$ [Hrep Hpm Hpp Hps]; · iframe Hrep Hpm Hpp Hps
          iframe Hpm'
          isplitr [Hps']
          · isplitl [Hpa]
            · irevert Hpa; rw [hlk]; iintro Hpa; iexact Hpa
            · iexact Hpp'
          · iexact Hps'

private theorem RegionAbs.resolvePending_allOutSlotData {B : RegionAbs} {ℓ : Loan} {σ_new : SymId} :
    ({ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) } : RegionAbs).allOutSlotData =
      B.allOutSlotData := by
  have h1 : ({ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) } : RegionAbs).projBorrowsData =
      B.projBorrowsData := by
    dsimp [RegionAbs.projBorrowsData]; rw [List.filterMap_map]
    congr 1; funext p; cases p with
    | pendingProjLoans _ _ _ => dsimp [AbsProj.resolvePendingLoan]; split <;> rfl
    | _ => rfl
  have h2 : ({ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) } : RegionAbs).pendingProjBorrowsData =
      B.pendingProjBorrowsData := by
    dsimp [RegionAbs.pendingProjBorrowsData]; rw [List.filterMap_map]
    congr 1; funext p; cases p with
    | pendingProjLoans _ _ _ => dsimp [AbsProj.resolvePendingLoan]; split <;> rfl
    | _ => rfl
  simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.borrowsMutData, h1, h2]

theorem OwnAbsEntryNested.resolvePendingLoan {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {ρ ρ' : SemEnv Eff} {ctx : NestedResCtx GF} {q_req f_out : FracMap}
    {B : RegionAbs} {absList : List RegionAbs} {ℓ : Loan} {σ_new : SymId} {r_new : SymReal}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hnd_abs : (absList.map RegionAbs.absId).Nodup) (hmem : B ∈ absList)
    (hρ' : ρ' = absList.foldl (fun acc C =>
      if C.projs.any (fun p => p.isPendingProjLoans && p.containsLoan ℓ) then
        match acc.getBack C.absId with
        | some backC => acc.setBack C.absId (wrapBackResolvePendingLoan ℓ σ_new C ctx.childTys backC)
        | none => acc
      else acc) ρ)
    (hnd_in : (({ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) } : RegionAbs).allInSlotData ctx.childTys).Nodup)
    (hnd_ppl : B.pendingProjLoansData.Nodup)
    (hS_new : S_sym' σ_new = some r_new)
    (hS_keep : ∀ p ∈ B.projs, ∀ σ, p.containsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (hresLoan_indep : ∀ ℓ₁ v shr hv₁ hv₂, ctx.resLoan ℓ₁ v shr hv₁ ⊢ ctx.resLoan ℓ₁ v shr hv₂) :
    let B_new : RegionAbs := { B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) }
    let n := B.projs.countP (fun p => p.isPendingProjLoans && p.containsLoan ℓ)
    replicateStar n (ctx.resBor ℓ r_new.lv r_new.shrOrig) -∗
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out B extraOuts extraIn -∗
    OwnAbsEntryNested γt M L S S_sym' ρ' ctx q_req f_out B_new extraOuts extraIn := by
  intro B_new n
  have haos : B_new.allOutSlotData = B.allOutSlotData := RegionAbs.resolvePending_allOutSlotData
  have hnbm : B_new.numBorrowsMut = B.numBorrowsMut := rfl
  have hnlm : B_new.numLoansMut = B.numLoansMut := rfl
  have hrbm : regionAbsBorrowMutTys B_new = regionAbsBorrowMutTys B := rfl
  have hrlm : regionAbsLoanMutTys B_new = regionAbsLoanMutTys B := rfl
  have hcl : ∀ ℓ₁, B_new.containsLoanShr ℓ₁ = B.containsLoanShr ℓ₁ := fun _ => rfl
  have hcb : ∀ ℓ₁, B_new.containsBorrowShrRes ℓ₁ = B.containsBorrowShrRes ℓ₁ := fun _ => rfl
  have hpb_eq : B_new.projBorrowsData = B.projBorrowsData := by
    dsimp [RegionAbs.projBorrowsData, B_new]; rw [List.filterMap_map]
    congr 1; funext p; cases p with
    | pendingProjLoans _ _ _ => dsimp [AbsProj.resolvePendingLoan]; split <;> rfl
    | _ => rfl
  have hnout : B_new.numOutSlots = B.numOutSlots := by
    have hbmI : B_new.numBorrowsMutI = B.numBorrowsMutI := rfl
    simp [RegionAbs.numOutSlots, RegionAbs.outSlotData, hbmI, hpb_eq]
  have hkp_eq : ∀ ℓ₁, absProjKeyPresFor? ℓ₁ B_new.projs = absProjKeyPresFor? ℓ₁ B.projs := fun ℓ₁ => by
    rw [absProjKeyPresFor?_eq_findKeyPres?_n, absProjKeyPresFor?_eq_findKeyPres?_n]
    dsimp only [B_new]
    generalize B.projs = ps
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      cases p with
      | pendingProjLoans _ _ _ =>
        dsimp [List.map, AbsProj.resolvePendingLoan]
        split <;> simpa [AbsProj.findKeyPres?] using ih
      | keyPres _ _ _ =>
        dsimp [List.map, AbsProj.resolvePendingLoan, AbsProj.findKeyPres?]
        split <;> first | rfl | exact ih
      | _ => exact ih
  dsimp only [OwnAbsEntryNested]
  iintro Hrep ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hback, %hqreq, %hdisj, %hexIn⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
  have hback_new := foldl_resolvePending_getBack_mem ctx.childTys ℓ σ_new absList ρ hnd_abs hmem hback
  rw [← hρ'] at hback_new
  isplitl []; · rw [show B_new.vals = B.vals from rfl]; iexact Hag
  iexists (if B.projs.any (fun p => p.isPendingProjLoans && p.containsLoan ℓ) then
      wrapBackResolvePendingLoan ℓ σ_new B ctx.childTys v_back else v_back),
    rawHeld, appliedTable, iprop(replicateStar n (ctx.resBor ℓ r_new.lv r_new.shrOrig) ∗ projShrHeld),
    projMutHeld, resHeld
  isplitl []
  · ipureintro; exact ⟨hback_new, hqreq, hdisj, hexIn⟩
  iframe Hraw
  isplitl [Hrep Hpsh]; · iframe Hrep Hpsh
  iframe Hpmut Hres
  irevert Hinter; dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; intro ℓ₁; rw [hcb]; exact hfout ℓ₁
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd_ls Hshr Hraw ⟨Hrep, Hpsh⟩ Hpsi Hpend_s Hch_s
    ihave ⟨Hpsi₀, Hpend_s₀⟩ := absProjShrInputs_resolvePending hS_new hS_keep $$ [Hrep Hpsi Hpend_s]
    · iframe Hrep Hpsi Hpend_s
    imod Hrel $$ %hp %ls_in %hnd_ls Hshr Hraw Hpsh Hpsi₀ Hpend_s₀ Hch_s with
      ⟨%ls_out, %hls_out, Hbag, Hpso, Hpend_so⟩
    imodintro; iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    iframe Hbag
    have hpso_eq : absProjShrOutputs (GF := GF) γt S_sym' B_new.projs =
        absProjShrOutputs γt S_sym B.projs := by
      have hgo : ∀ ps : List AbsProj,
          (∀ p ∈ ps, ∀ σ, p.containsSym σ = Bool.true → S_sym' σ = S_sym σ) →
          absProjShrOutputs (GF := GF) γt S_sym' (ps.map (AbsProj.resolvePendingLoan ℓ σ_new)) =
            absProjShrOutputs γt S_sym ps := by
        intro ps hkeep
        induction ps with
        | nil => rfl
        | cons p ps ih =>
          rw [List.map_cons]
          cases p with
          | projBorrows σ' τ' R' =>
            dsimp only [AbsProj.resolvePendingLoan, absProjShrOutputs, projShrAtom]
            have hS_eq := hkeep (.projBorrows σ' τ' R') (.head _) σ' (by simp [AbsProj.containsSym])
            rw [hS_eq, ih (fun q hq => hkeep q (.tail _ hq))]
          | pendingProjLoans _ _ _ =>
            dsimp only [AbsProj.resolvePendingLoan]
            split <;> exact ih (fun q hq => hkeep q (.tail _ hq))
          | projLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
            exact ih (fun q hq => hkeep q (.tail _ hq))
      exact hgo B.projs hS_keep
    have hpend_so_eq : absPendingProjShrOutputs (GF := GF) γt M ctx B_new.projs =
        absPendingProjShrOutputs γt M ctx B.projs := by
      have hgo : ∀ ps : List AbsProj,
          absPendingProjShrOutputs (GF := GF) γt M ctx (ps.map (AbsProj.resolvePendingLoan ℓ σ_new)) =
            absPendingProjShrOutputs γt M ctx ps := by
        intro ps
        induction ps with
        | nil => rfl
        | cons p ps ih =>
          rw [List.map_cons]
          cases p with
          | pendingProjLoans _ _ _ =>
            dsimp only [AbsProj.resolvePendingLoan]; split <;> exact ih
          | projLoans _ _ _ => dsimp only [AbsProj.resolvePendingLoan, absPendingProjShrOutputs]; exact ih
          | projBorrows _ _ _ => dsimp only [AbsProj.resolvePendingLoan, absPendingProjShrOutputs]; exact ih
          | pendingProjBorrows _ _ _ => dsimp only [AbsProj.resolvePendingLoan, absPendingProjShrOutputs]; rw [ih]
          | keyPres _ _ _ => dsimp only [AbsProj.resolvePendingLoan, absPendingProjShrOutputs]; exact ih
      exact hgo B.projs
    rw [hpso_eq, hpend_so_eq]; iframe Hpso Hpend_so
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen, %hnd_ls, %hreq_in⟩
      Hwp Hmut Hpmut Hpend Hch Hpm Hres HexIn Hshr Hraw ⟨Hrep, Hpsh⟩ Hpsi
    let newTable := (B_new.allInSlotData ctx.childTys).zip allIns
    let remapTable := B.projs.filterMap fun
      | .pendingProjLoans ℓ' τ R =>
        if ℓ' == ℓ then
          (giveBackDataTy? R τ).map fun dty =>
            ((SlotKey.pending ℓ R, dty), lookupSlotDataVal newTable (.symProj σ_new R, dty))
        else none
      | _ => none
    let origIns : List DataVal :=
      (B.allInSlotData ctx.childTys).map (lookupSlotDataVal (remapTable ++ newTable))
    have horig_len : origIns.length = (B.allInSlotData ctx.childTys).length := by simp [origIns]
    have hwp_orig :
        LeanDev.ITree.Iris.wpMWith (E := Eff) M Φ_panic
          ((if B.projs.any (fun p => p.isPendingProjLoans && p.containsLoan ℓ) then
              wrapBackResolvePendingLoan ℓ σ_new B ctx.childTys v_back else v_back) allIns) Ψ ⊢
        LeanDev.ITree.Iris.wpMWith (E := Eff) M Φ_panic (v_back origIns) Ψ := by
      by_cases hcond : (B.projs.any fun p => p.isPendingProjLoans && p.containsLoan ℓ) = Bool.true
      · simp only [hcond, ↓reduceIte]; exact .rfl
      · simp only [Bool.not_eq_true] at hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hprojs_eq : B_new.projs = B.projs := by
          dsimp only [B_new]
          have hmap_id : ∀ ps : List AbsProj,
              (∀ p ∈ ps, AbsProj.resolvePendingLoan ℓ σ_new p = p) →
              ps.map (AbsProj.resolvePendingLoan ℓ σ_new) = ps := fun ps h => by
            induction ps with
            | nil => rfl
            | cons q qs ih => rw [List.map_cons, h q (.head _), ih (fun r hr => h r (.tail _ hr))]
          refine hmap_id B.projs fun p hp => ?_
          cases p with
          | pendingProjLoans ℓ' τ R =>
            have hne : ℓ' ≠ ℓ := fun he => by
              subst he
              have : (B.projs.any fun q => q.isPendingProjLoans && q.containsLoan ℓ') = Bool.true :=
                List.any_eq_true.mpr ⟨.pendingProjLoans ℓ' τ R, hp, by simp [AbsProj.isPendingProjLoans, AbsProj.containsLoan]⟩
              rw [hcond] at this; cases this
            simp [AbsProj.resolvePendingLoan, beq_false_of_ne hne]
          | _ => rfl
        have hB_eq : B_new = B := by cases B; simp only [B_new] at hprojs_eq ⊢; rw [hprojs_eq]
        have hmap_new : B.allInSlotData ctx.childTys = B_new.allInSlotData ctx.childTys := by rw [hB_eq]
        have hremap_nil : remapTable = [] := by
          dsimp only [remapTable]; rw [List.filterMap_eq_nil_iff]
          intro p hp; cases p with
          | pendingProjLoans ℓ' τ R =>
            have hne : ℓ' ≠ ℓ := fun he => by
              subst he
              have : (B.projs.any fun q => q.isPendingProjLoans && q.containsLoan ℓ') = Bool.true :=
                List.any_eq_true.mpr ⟨.pendingProjLoans ℓ' τ R, hp, by simp [AbsProj.isPendingProjLoans, AbsProj.containsLoan]⟩
              rw [hcond] at this; cases this
            simp [beq_false_of_ne hne]
          | _ => rfl
        have horig_eq : origIns = allIns := by
          dsimp only [origIns, newTable]
          rw [hremap_nil, List.nil_append, hmap_new]
          exact map_lookupSlotDataVal_zip hnd_in hlen
        rw [horig_eq]
    have hmap_newTable : (B_new.allInSlotData ctx.childTys).map (lookupSlotDataVal newTable) = allIns :=
      map_lookupSlotDataVal_zip hnd_in hlen
    have htake_lm_eq : origIns.take B.numLoansMut = allIns.take B_new.numLoansMut := by
      have hlen_lm₁ : (B.loansMutData.map (fun (ℓ₁, τ₁) => (SlotKey.loan ℓ₁, τ₁))).length = B.numLoansMut := by
        rw [List.length_map]; exact B.loansMutData_length
      have hlen_lm₂ : (B_new.loansMutData.map (fun (ℓ₁, τ₁) => (SlotKey.loan ℓ₁, τ₁))).length = B_new.numLoansMut := by
        rw [List.length_map]; exact B_new.loansMutData_length
      have hslice₁ : origIns.take B.numLoansMut =
          (B.loansMutData.map fun (ℓ₁, τ₁) => (SlotKey.loan ℓ₁, τ₁)).map
            (lookupSlotDataVal (remapTable ++ newTable)) := by
        dsimp only [origIns, RegionAbs.allInSlotData, RegionAbs.inSlotData]
        rw [List.append_assoc, List.append_assoc, List.map_append,
          List.take_left' (by rw [List.length_map]; exact hlen_lm₁)]
      have hslice₂ : allIns.take B_new.numLoansMut =
          (B_new.loansMutData.map fun (ℓ₁, τ₁) => (SlotKey.loan ℓ₁, τ₁)).map
            (lookupSlotDataVal newTable) := by
        have htmp := congrArg (List.take B_new.numLoansMut) hmap_newTable
        rw [← htmp]
        dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData]
        rw [List.append_assoc, List.append_assoc, List.map_append,
          List.take_left' (by rw [List.length_map]; exact hlen_lm₂)]
      rw [hslice₁, hslice₂]; change List.map _ _ = List.map _ _
      refine List.map_congr_left fun p hp => ?_
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      exact lookupSlotDataVal_remapTable_append_ne_pending fun _ h => by cases h
    have hch_eq : origIns.drop (B.numInSlots + B.pendingProjLoansData.length) =
        allIns.drop (B_new.numInSlots + B_new.pendingProjLoansData.length) := by
      have hlen_pre₁ : ((B.inSlotData ++ B.pendingProjLoansData)).length =
          B.numInSlots + B.pendingProjLoansData.length := by
        simp [RegionAbs.numInSlots_eq, RegionAbs.inSlotData, RegionAbs.loansMutData_length,
          RegionAbs.numLoansMut, RegionAbs.projLoansData]; omega
      have hlen_pre₂ : ((B_new.inSlotData ++ B_new.pendingProjLoansData)).length =
          B_new.numInSlots + B_new.pendingProjLoansData.length := by
        simp [RegionAbs.numInSlots_eq, RegionAbs.inSlotData, RegionAbs.loansMutData_length,
          RegionAbs.numLoansMut, RegionAbs.projLoansData]; omega
      have h1 : origIns.drop (B.numInSlots + B.pendingProjLoansData.length) =
          (B.childOutSlotData ctx.childTys).map (lookupSlotDataVal (remapTable ++ newTable)) := by
        dsimp only [origIns, RegionAbs.allInSlotData]
        rw [List.map_append, List.drop_left' (by rw [List.length_map]; exact hlen_pre₁)]
      have h2 : allIns.drop (B_new.numInSlots + B_new.pendingProjLoansData.length) =
          (B_new.childOutSlotData ctx.childTys).map (lookupSlotDataVal newTable) := by
        have htmp := congrArg (List.drop (B_new.numInSlots + B_new.pendingProjLoansData.length)) hmap_newTable
        rw [← htmp]
        dsimp only [RegionAbs.allInSlotData]
        rw [List.map_append, List.drop_left' (by rw [List.length_map]; exact hlen_pre₂)]
      rw [h1, h2]; change List.map _ _ = List.map _ _
      refine List.map_congr_left fun p hp => ?_
      obtain ⟨cid, i, hEq⟩ := mem_childOutSlotData_slotKey hp
      exact lookupSlotDataVal_remapTable_append_ne_pending fun _ h => by rw [hEq] at h; cases h
    have hlen_in₁ : B.inSlotData.length = B.numInSlots := by
      simp [RegionAbs.numInSlots_eq, RegionAbs.projLoansData]
    have hlen_in₂ : B_new.inSlotData.length = B_new.numInSlots := by
      simp [RegionAbs.numInSlots_eq, RegionAbs.projLoansData]
    have hlen_lm₁ : (B.loansMutData.map (fun (ℓ₁, τ₁) => (SlotKey.loan ℓ₁, τ₁))).length = B.numLoansMut := by
      rw [List.length_map]; exact B.loansMutData_length
    have hlen_lm₂ : (B_new.loansMutData.map (fun (ℓ₁, τ₁) => (SlotKey.loan ℓ₁, τ₁))).length = B_new.numLoansMut := by
      rw [List.length_map]; exact B_new.loansMutData_length
    have hslice_pl_orig : (origIns.drop B.numLoansMut).take B.projLoansData.length =
        B.projLoansData.map (lookupSlotDataVal (remapTable ++ newTable)) := by
      dsimp only [origIns, RegionAbs.allInSlotData, RegionAbs.inSlotData]
      rw [List.append_assoc, List.append_assoc, List.map_append,
        List.drop_left' (by rw [List.length_map]; exact hlen_lm₁),
        List.map_append, List.take_left' (by rw [List.length_map])]
    have hslice_pl_new : (allIns.drop B_new.numLoansMut).take B_new.projLoansData.length =
        B_new.projLoansData.map (lookupSlotDataVal newTable) := by
      have htmp := congrArg (fun xs => (xs.drop B_new.numLoansMut).take B_new.projLoansData.length) hmap_newTable
      rw [← htmp]
      dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData]
      rw [List.append_assoc, List.append_assoc, List.map_append,
        List.drop_left' (by rw [List.length_map]; exact hlen_lm₂),
        List.map_append, List.take_left' (by rw [List.length_map])]
    have hslice_ppl_orig : (origIns.drop B.numInSlots).take B.pendingProjLoansData.length =
        B.pendingProjLoansData.map (lookupSlotDataVal (remapTable ++ newTable)) := by
      dsimp only [origIns, RegionAbs.allInSlotData]
      rw [List.append_assoc, List.map_append,
        List.drop_left' (by rw [List.length_map]; exact hlen_in₁),
        List.map_append, List.take_left' (by rw [List.length_map])]
    have hslice_ppl_new : (allIns.drop B_new.numInSlots).take B_new.pendingProjLoansData.length =
        B_new.pendingProjLoansData.map (lookupSlotDataVal newTable) := by
      have htmp := congrArg (fun xs => (xs.drop B_new.numInSlots).take B_new.pendingProjLoansData.length) hmap_newTable
      rw [← htmp]
      dsimp only [RegionAbs.allInSlotData]
      rw [List.append_assoc, List.map_append,
        List.drop_left' (by rw [List.length_map]; exact hlen_in₂),
        List.map_append, List.take_left' (by rw [List.length_map])]
    have hinputs := absPendingProjInputs_resolvePending (GF := GF) (γt := γt) (ctx := ctx) (ps := B.projs) hS_new
      (newTable := newTable) (origTable := remapTable ++ newTable) hS_keep
      (fun σ τ R dty _ _ => lookupSlotDataVal_remapTable_append_ne_pending fun _ h => by cases h)
      (fun τ R dty hm hg => lookupSlotDataVal_remapTable_pending_self hnd_ppl hm hg)
      (fun ℓ' τ R dty hne _ _ => lookupSlotDataVal_remapTable_append_ne_pending fun R' hEq =>
        hne (SlotKey.pending.inj hEq).1)
    have hchild_lk : ∀ cid i dty,
        lookupSlotDataVal (appliedTable ++ (B.allInSlotData ctx.childTys).zip origIns) (.childOut cid i, dty) =
        lookupSlotDataVal (appliedTable ++ newTable) (.childOut cid i, dty) := by
      intro cid i dty
      dsimp only [lookupSlotDataVal]
      rw [List.findSome?_append, List.findSome?_append]
      cases hf : appliedTable.findSome? (fun (q, dv) => if q == (SlotKey.childOut cid i, dty) then some dv else none) with
      | some dv => rfl
      | none =>
        have hc₁ : lookupSlotDataVal ((B.allInSlotData ctx.childTys).zip origIns) (.childOut cid i, dty) =
            lookupSlotDataVal (B.childOutSlotData ctx.childTys |>.zip (origIns.drop (B.numInSlots + B.pendingProjLoansData.length))) (.childOut cid i, dty) := by
          have hpre_ne : ∀ e ∈ (B.inSlotData ++ B.pendingProjLoansData).zip (origIns.take (B.numInSlots + B.pendingProjLoansData.length)),
              e.1 ≠ (.childOut cid i, dty) := fun e he hEq => by
            have hm := (List.of_mem_zip he).1
            rw [hEq] at hm
            rcases List.mem_append.mp hm with hm' | hm'
            · rcases mem_inSlotData_slotKey hm' with ⟨_, h0⟩ | ⟨_, _, h0⟩ <;> cases h0
            · obtain ⟨_, _, h0⟩ := mem_pendingProjLoansData_slotKey hm'; cases h0
          have hzip : (B.allInSlotData ctx.childTys).zip origIns =
              (B.inSlotData ++ B.pendingProjLoansData).zip (origIns.take (B.numInSlots + B.pendingProjLoansData.length)) ++
              (B.childOutSlotData ctx.childTys).zip (origIns.drop (B.numInSlots + B.pendingProjLoansData.length)) := by
            have hlen_p : (B.inSlotData ++ B.pendingProjLoansData).length = B.numInSlots + B.pendingProjLoansData.length := by
              simp [RegionAbs.numInSlots_eq, RegionAbs.projLoansData, RegionAbs.numLoansMut]; omega
            have hlen_p_eq : (B.inSlotData ++ B.pendingProjLoansData).length =
                (origIns.take (B.numInSlots + B.pendingProjLoansData.length)).length := by
              rw [hlen_p, List.length_take, horig_len]
              dsimp only [RegionAbs.allInSlotData]
              rw [List.length_append, hlen_p]
              omega
            have hzip_rev :
                (B.inSlotData ++ B.pendingProjLoansData).zip (origIns.take (B.numInSlots + B.pendingProjLoansData.length)) ++
                (B.childOutSlotData ctx.childTys).zip (origIns.drop (B.numInSlots + B.pendingProjLoansData.length)) =
                (B.allInSlotData ctx.childTys).zip origIns := by
              rw [← List.zip_append hlen_p_eq]
              dsimp only [RegionAbs.allInSlotData]
              rw [List.take_append_drop]
            exact hzip_rev.symm
          dsimp only [lookupSlotDataVal]; rw [hzip, List.findSome?_append]
          have hn : ((B.inSlotData ++ B.pendingProjLoansData).zip (origIns.take (B.numInSlots + B.pendingProjLoansData.length))).findSome?
              (fun (q, dv) => if q == (SlotKey.childOut cid i, dty) then some dv else none) = none := by
            rw [List.findSome?_eq_none_iff]; rintro ⟨q, dv⟩ hq; simp [beq_iff_eq, hpre_ne _ hq]
          rw [hn]; rfl
        have hc₂ : lookupSlotDataVal newTable (.childOut cid i, dty) =
            lookupSlotDataVal (B_new.childOutSlotData ctx.childTys |>.zip (allIns.drop (B_new.numInSlots + B_new.pendingProjLoansData.length))) (.childOut cid i, dty) := by
          have hpre_ne : ∀ e ∈ (B_new.inSlotData ++ B_new.pendingProjLoansData).zip (allIns.take (B_new.numInSlots + B_new.pendingProjLoansData.length)),
              e.1 ≠ (.childOut cid i, dty) := fun e he hEq => by
            have hm := (List.of_mem_zip he).1
            rw [hEq] at hm
            rcases List.mem_append.mp hm with hm' | hm'
            · rcases mem_inSlotData_slotKey hm' with ⟨_, h0⟩ | ⟨_, _, h0⟩ <;> cases h0
            · obtain ⟨_, _, h0⟩ := mem_pendingProjLoansData_slotKey hm'; cases h0
          have hzip : newTable =
              (B_new.inSlotData ++ B_new.pendingProjLoansData).zip (allIns.take (B_new.numInSlots + B_new.pendingProjLoansData.length)) ++
              (B_new.childOutSlotData ctx.childTys).zip (allIns.drop (B_new.numInSlots + B_new.pendingProjLoansData.length)) := by
            have hlen_p : (B_new.inSlotData ++ B_new.pendingProjLoansData).length = B_new.numInSlots + B_new.pendingProjLoansData.length := by
              simp [RegionAbs.numInSlots_eq, RegionAbs.projLoansData, RegionAbs.numLoansMut]; omega
            have hlen_p_eq : (B_new.inSlotData ++ B_new.pendingProjLoansData).length =
                (allIns.take (B_new.numInSlots + B_new.pendingProjLoansData.length)).length := by
              rw [hlen_p, List.length_take, hlen]
              dsimp only [RegionAbs.allInSlotData]
              rw [List.length_append, hlen_p]
              omega
            have hzip' : (B_new.inSlotData ++ B_new.pendingProjLoansData).zip
                (allIns.take (B_new.numInSlots + B_new.pendingProjLoansData.length)) ++
                (B_new.childOutSlotData ctx.childTys).zip
                (allIns.drop (B_new.numInSlots + B_new.pendingProjLoansData.length)) = newTable := by
              rw [← List.zip_append hlen_p_eq]
              dsimp only [newTable, RegionAbs.allInSlotData]
              rw [List.take_append_drop]
            exact hzip'.symm
          dsimp only [lookupSlotDataVal]; rw [hzip, List.findSome?_append]
          have hn : ((B_new.inSlotData ++ B_new.pendingProjLoansData).zip (allIns.take (B_new.numInSlots + B_new.pendingProjLoansData.length))).findSome?
              (fun (q, dv) => if q == (SlotKey.childOut cid i, dty) then some dv else none) = none := by
            rw [List.findSome?_eq_none_iff]; rintro ⟨q, dv⟩ hq; simp [beq_iff_eq, hpre_ne _ hq]
          rw [hn]; rfl
        have hc_eq : lookupSlotDataVal ((B.allInSlotData ctx.childTys).zip origIns) (.childOut cid i, dty) =
            lookupSlotDataVal newTable (.childOut cid i, dty) := by
          rw [hc₁, hc₂, hch_eq]; rfl
        exact hc_eq
    have hexIn_eq : extraInsEval (GF := GF) ctx extraIn (appliedTable ++ (B.allInSlotData ctx.childTys).zip origIns) =
        extraInsEval ctx extraIn (appliedTable ++ newTable) := by
      refine extraInsEval_congr_table ctx fun p _ => ?_
      dsimp only [extractChildVals]
      refine List.map_congr_left fun q hq => ?_
      obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hq
      exact hchild_lk p.1 i _
    ihave Hwp₀ := hwp_orig $$ Hwp
    ihave Hpm_pp_ps := hinputs $$ [Hrep Hpmut Hpend Hpsi]
    · rw [hslice_pl_new, hslice_ppl_new]
      dsimp only [B_new, RegionAbs.projLoansData, RegionAbs.pendingProjLoansData]
      iframe Hrep Hpmut Hpend Hpsi
    icases Hpm_pp_ps with ⟨Hpmut₀, Hpend₀, Hpsi₀⟩
    irevert Hpmut₀; dsimp only [RegionAbs.projLoansData] at hslice_pl_orig ⊢; rw [← hslice_pl_orig]; iintro Hpmut₀
    irevert Hpend₀; dsimp only [RegionAbs.pendingProjLoansData] at hslice_ppl_orig ⊢; rw [← hslice_ppl_orig]; iintro Hpend₀
    have hmut_cvt : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys B_new) (allIns.take B_new.numLoansMut) nestedIns ⊢
        absMutLoanInputsNested γt L (regionAbsLoanMutTys B) (origIns.take B.numLoansMut) nestedIns := by
      rw [hrlm, htake_lm_eq]
    ihave Hmut₀ := hmut_cvt $$ Hmut
    have hch_cvt : absChildOutInputs (GF := GF) ctx B_new.waitsOn
          (allIns.drop (B_new.numInSlots + (B_new.projs.filterMap AbsProj.pendingProjLoansSlotData?).length)) ⊢
        absChildOutInputs ctx B.waitsOn
          (origIns.drop (B.numInSlots + (B.projs.filterMap AbsProj.pendingProjLoansSlotData?).length)) := by
      dsimp only [RegionAbs.pendingProjLoansData] at hch_eq
      rw [← hch_eq]
    ihave Hch₀ := hch_cvt $$ Hch
    have hex_cvt : extraInsEval (GF := GF) ctx extraIn (appliedTable ++ newTable) ⊢
        extraInsEval ctx extraIn (appliedTable ++ (B.allInSlotData ctx.childTys).zip origIns) := by
      rw [hexIn_eq]
    ihave HexIn₀ := hex_cvt $$ HexIn
    imod Hfun $$ %origIns %nestedIns %Φ_panic %Ψ %ls_in
      %⟨horig_len, hnd_ls, hreq_in⟩ Hwp₀ Hmut₀ Hpmut₀ Hpend₀ Hch₀ Hpm Hres HexIn₀ Hshr Hraw Hpsh Hpsi₀ with
      ⟨%allOuts, %ls_out, ⟨%hout_len, %hnd_out, %hfout_sub⟩, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, Hshr_out, Hpso, Hextra⟩
    imodintro; iexists allOuts, ls_out
    isplitl []
    · ipureintro; exact ⟨by rw [haos]; exact hout_len, hnd_out, hfout_sub⟩
    have hbm_eq : absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym' ctx B_new.projs (regionAbsBorrowMutTys B_new)
        ((allOuts.take B_new.allOutSlotData.length).take B_new.numBorrowsMut) =
        absMutBorrowOutputsWithKPNested γt L S_sym ctx B.projs (regionAbsBorrowMutTys B)
          ((allOuts.take B.allOutSlotData.length).take B.numBorrowsMut) := by
      rw [haos, hnbm, hrbm]
      generalize hslots : regionAbsBorrowMutTys B = slots
      generalize hvals : (allOuts.take B.allOutSlotData.length).take B.numBorrowsMut = vals
      clear hslots hvals
      induction slots generalizing vals with
      | nil => cases vals <;> rfl
      | cons s ss ihs =>
        cases vals with
        | nil => rfl
        | cons v vs =>
          dsimp only [absMutBorrowOutputsWithKPNested]
          rw [hkp_eq s.1]
          cases hkp : absProjKeyPresFor? s.1 B.projs with
          | none => simp only [ihs]
          | some pair =>
            rcases pair with ⟨σ_old, τ_kp⟩
            have hm_kp := absProjKeyPresFor?_mem hkp
            have hS_eq := hS_keep (.keyPres s.1 σ_old τ_kp) hm_kp σ_old (by simp [AbsProj.containsSym])
            dsimp only; rw [hS_eq, ihs]
    have hpout_eq : absProjMutOutputs (GF := GF) γt S_sym' B_new.projs
        (((allOuts.take B_new.allOutSlotData.length).take B_new.numOutSlots).drop B_new.numBorrowsMut) =
        absProjMutOutputs γt S_sym B.projs
          (((allOuts.take B.allOutSlotData.length).take B.numOutSlots).drop B.numBorrowsMut) := by
      rw [haos, hnout, hnbm]
      have hgo : ∀ (ps : List AbsProj) (vals : List DataVal),
          (∀ p ∈ ps, ∀ σ, p.containsSym σ = Bool.true → S_sym' σ = S_sym σ) →
          absProjMutOutputs (GF := GF) γt S_sym' (ps.map (AbsProj.resolvePendingLoan ℓ σ_new)) vals =
            absProjMutOutputs γt S_sym ps vals := by
        intro ps vals hkeep
        induction ps generalizing vals with
        | nil => cases vals <;> rfl
        | cons p ps ih =>
          rw [List.map_cons]
          cases p with
          | projBorrows σ' τ' R' =>
            dsimp only [AbsProj.resolvePendingLoan, absProjMutOutputs]
            have hS_eq := hkeep (.projBorrows σ' τ' R') (.head _) σ' (by simp [AbsProj.containsSym])
            cases giveBackDataTy? R' τ' with
            | none => exact ih vals (fun q hq => hkeep q (.tail _ hq))
            | some _ =>
              cases vals with
              | nil => rfl
              | cons v vs =>
                dsimp only [projMutAtom]
                rw [hS_eq, ih vs (fun q hq => hkeep q (.tail _ hq))]
          | pendingProjLoans _ _ _ =>
            dsimp only [AbsProj.resolvePendingLoan]
            split <;> exact ih vals (fun q hq => hkeep q (.tail _ hq))
          | projLoans _ _ _ => dsimp only [AbsProj.resolvePendingLoan, absProjMutOutputs]; exact ih vals (fun q hq => hkeep q (.tail _ hq))
          | pendingProjBorrows _ _ _ => dsimp only [AbsProj.resolvePendingLoan, absProjMutOutputs]; exact ih vals (fun q hq => hkeep q (.tail _ hq))
          | keyPres _ _ _ => dsimp only [AbsProj.resolvePendingLoan, absProjMutOutputs]; exact ih vals (fun q hq => hkeep q (.tail _ hq))
      exact hgo B.projs _ hS_keep
    have hpend_out_ent : absPendingProjOutputs (GF := GF) γt M ctx
        (appliedTable ++ (B.allInSlotData ctx.childTys).zip origIns) B.projs
        ((allOuts.take B.allOutSlotData.length).drop B.numOutSlots) ⊢
        absPendingProjOutputs γt M ctx (appliedTable ++ newTable) B_new.projs
        ((allOuts.take B_new.allOutSlotData.length).drop B_new.numOutSlots) := by
      rw [haos, hnout]
      have hgo : ∀ (ps : List AbsProj) (vals : List DataVal),
          absPendingProjOutputs (GF := GF) γt M ctx
              (appliedTable ++ (B.allInSlotData ctx.childTys).zip origIns) ps vals ⊢
            absPendingProjOutputs γt M ctx (appliedTable ++ newTable)
              (ps.map (AbsProj.resolvePendingLoan ℓ σ_new)) vals := by
        intro ps vals
        induction ps generalizing vals with
        | nil => cases vals <;> exact .rfl
        | cons p ps ih =>
          rw [List.map_cons]
          cases p with
          | pendingProjBorrows ℓ_pb τ_pb R_pb =>
            dsimp only [AbsProj.resolvePendingLoan, absPendingProjOutputs]
            cases giveBackDataTy? R_pb τ_pb with
            | none => exact BI.sep_mono .rfl (ih vals)
            | some _ =>
              cases vals with
              | nil => exact .rfl
              | cons v vs => exact BI.sep_mono (pendingProjBorrowAtom_congr_hv_in hresLoan_indep) (ih vs)
          | pendingProjLoans _ _ _ =>
            dsimp only [AbsProj.resolvePendingLoan]; split <;> exact ih vals
          | projLoans _ _ _ | projBorrows _ _ _ | keyPres _ _ _ =>
            dsimp only [AbsProj.resolvePendingLoan, absPendingProjOutputs]; exact ih vals
      exact hgo B.projs _
    have hpso_eq' : absProjShrOutputs (GF := GF) γt S_sym' B_new.projs =
        absProjShrOutputs γt S_sym B.projs := by
      have hgo : ∀ ps : List AbsProj,
          (∀ p ∈ ps, ∀ σ, p.containsSym σ = Bool.true → S_sym' σ = S_sym σ) →
          absProjShrOutputs (GF := GF) γt S_sym' (ps.map (AbsProj.resolvePendingLoan ℓ σ_new)) =
            absProjShrOutputs γt S_sym ps := by
        intro ps hkeep
        induction ps with
        | nil => rfl
        | cons p ps ih =>
          rw [List.map_cons]
          cases p with
          | projBorrows σ' τ' R' =>
            dsimp only [AbsProj.resolvePendingLoan, absProjShrOutputs, projShrAtom]
            have hS_eq := hkeep (.projBorrows σ' τ' R') (.head _) σ' (by simp [AbsProj.containsSym])
            rw [hS_eq, ih (fun q hq => hkeep q (.tail _ hq))]
          | pendingProjLoans _ _ _ =>
            dsimp only [AbsProj.resolvePendingLoan]
            split <;> exact ih (fun q hq => hkeep q (.tail _ hq))
          | projLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
            exact ih (fun q hq => hkeep q (.tail _ hq))
      exact hgo B.projs hS_keep
    dsimp only [newTable] at hpend_out_ent
    rw [haos] at hpend_out_ent
    rw [hbm_eq, hpout_eq, ← hrlm, ← htake_lm_eq, hpso_eq', haos]
    iframe HΨ Hbm Hpout HresLoan Hrem Hshr_out Hpso Hextra
    iapply hpend_out_ent; iexact Hpend_out

theorem OwnAbsListNested.resolvePendingLoan {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {ρ ρ' : SemEnv Eff} {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {absList : List RegionAbs} {ℓ : Loan} {σ_new : SymId} {r_new : SymReal}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    (hnd_abs : (absList.map RegionAbs.absId).Nodup)
    (hρ' : ρ' = absList.foldl (fun acc C =>
      if C.projs.any (fun p => p.isPendingProjLoans && p.containsLoan ℓ) then
        match acc.getBack C.absId with
        | some backC => acc.setBack C.absId (wrapBackResolvePendingLoan ℓ σ_new C ctx.childTys backC)
        | none => acc
      else acc) ρ)
    (hresBor : (∀ v shr, ctx.resBor ℓ v shr ⊢ ctx.resBor ℓ v shr ∗ ctx.resBor ℓ v shr) ∨
      (absList.map fun C => C.projs.countP fun p => p.isPendingProjLoans && p.containsLoan ℓ).sum ≤ 1)
    (hnd_in : ∀ B ∈ absList,
      (({ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) } : RegionAbs).allInSlotData ctx.childTys).Nodup)
    (hnd_ppl : ∀ B ∈ absList, B.pendingProjLoansData.Nodup)
    (hS_new : S_sym' σ_new = some r_new)
    (hS_keep : ∀ B ∈ absList, ∀ p ∈ B.projs, ∀ σ, p.containsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (hresLoan_indep : ∀ ℓ₁ v shr hv₁ hv₂, ctx.resLoan ℓ₁ v shr hv₁ ⊢ ctx.resLoan ℓ₁ v shr hv₂) :
    ctx.resBor ℓ r_new.lv r_new.shrOrig -∗
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut absList extraOutsOf extraInOf -∗
    OwnAbsListNested γt M L S S_sym' ρ' ctx fracsReq fracsOut
      (absList.map fun B => { B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) })
      extraOutsOf extraInOf := by
  have hgo : ∀ bs : List RegionAbs,
      (∀ B ∈ bs, B ∈ absList) →
      ((bs.map fun C => C.projs.countP fun p => p.isPendingProjLoans && p.containsLoan ℓ).sum ≤ 1 →
        (if 0 < (bs.map fun C => C.projs.countP fun p => p.isPendingProjLoans && p.containsLoan ℓ).sum
          then ctx.resBor ℓ r_new.lv r_new.shrOrig else iprop(emp)) -∗
        OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut bs extraOutsOf extraInOf -∗
        OwnAbsListNested γt M L S S_sym' ρ' ctx fracsReq fracsOut
          (bs.map fun B => { B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) })
          extraOutsOf extraInOf) := by
    intro bs hbs hsum
    induction bs with
    | nil =>
      dsimp only [OwnAbsListNested, List.map]
      iintro _ _; iapply (BI.BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
      ipureintro; trivial
    | cons B Bs ih =>
      simp only [List.map_cons, List.sum_cons] at hsum
      let nB := B.projs.countP (fun p => p.isPendingProjLoans && p.containsLoan ℓ)
      let nBs := (Bs.map fun C => C.projs.countP fun p => p.isPendingProjLoans && p.containsLoan ℓ).sum
      have hB_mem : B ∈ absList := hbs B (.head _)
      dsimp only [OwnAbsListNested]
      iintro Hbor Hlist
      have hsum_eq : nB + nBs =
          ((B :: Bs).map fun C => C.projs.countP fun p => p.isPendingProjLoans && p.containsLoan ℓ).sum := by
        simp only [List.map_cons, List.sum_cons, nB, nBs]
      have hstep : (if 0 < nB + nBs then ctx.resBor ℓ r_new.lv r_new.shrOrig else iprop(emp)) ⊢
          replicateStar nB (ctx.resBor ℓ r_new.lv r_new.shrOrig) ∗
          (if 0 < nBs then ctx.resBor ℓ r_new.lv r_new.shrOrig else iprop(emp)) := by
        by_cases hB0 : nB = 0
        · rw [show nB = 0 from hB0, Nat.zero_add]
          dsimp only [replicateStar]
          exact (BI.emp_sep (PROP := IProp GF)).mpr
        · have hnB_pos : 0 < nB := Nat.pos_of_ne_zero hB0
          have hnBs0 : nBs = 0 := by omega
          have hle1 : nB ≤ 1 := by omega
          rw [hnBs0, Nat.add_zero]
          simp only [Nat.lt_irrefl, ↓reduceIte]
          exact (BI.sep_emp (PROP := IProp GF)).mpr.trans (BI.sep_mono (replicateStar_le_one hle1) .rfl)
      rw [hsum_eq] at hstep
      ihave ⟨HrepB, HborBs⟩ := hstep $$ Hbor
      dsimp only [List.map]
      ihave ⟨HB, HBs⟩ := (BI.BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist
      ihave HBs₀ : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut Bs
          extraOutsOf extraInOf $$ [HBs]
      · dsimp only [OwnAbsListNested]; iexact HBs
      ihave HBs' := ih (fun C hC => hbs C (.tail _ hC)) (by omega) $$ HborBs HBs₀
      iapply (BI.BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [HrepB HB]
      · iapply (OwnAbsEntryNested.resolvePendingLoan hnd_abs hB_mem hρ' (hnd_in B hB_mem)
          (hnd_ppl B hB_mem) hS_new (hS_keep B hB_mem) hresLoan_indep) $$ HrepB HB
      · irevert HBs'; dsimp only [OwnAbsListNested]; iintro H; iexact H
  have hdup_go : ∀ bs : List RegionAbs,
      (∀ B ∈ bs, B ∈ absList) →
      (∀ v shr, ctx.resBor ℓ v shr ⊢ ctx.resBor ℓ v shr ∗ ctx.resBor ℓ v shr) →
      ctx.resBor ℓ r_new.lv r_new.shrOrig -∗
      OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut bs extraOutsOf extraInOf -∗
      OwnAbsListNested γt M L S S_sym' ρ' ctx fracsReq fracsOut
        (bs.map fun B => { B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) })
        extraOutsOf extraInOf := by
    intro bs hbs hdup
    induction bs with
    | nil =>
      dsimp only [OwnAbsListNested, List.map]
      iintro _ _; iapply (BI.BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
      ipureintro; trivial
    | cons B Bs ih =>
      have hB_mem : B ∈ absList := hbs B (.head _)
      dsimp only [OwnAbsListNested, List.map]
      iintro Hbor Hlist
      ihave ⟨HB, HBs⟩ := (BI.BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist
      ihave ⟨H1, H2⟩ := hdup r_new.lv r_new.shrOrig $$ Hbor
      ihave HrepB := replicateStar_dup (hdup r_new.lv r_new.shrOrig)
        (B.projs.countP fun p => p.isPendingProjLoans && p.containsLoan ℓ) $$ H1
      ihave HBs₀ : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut Bs
          extraOutsOf extraInOf $$ [HBs]
      · dsimp only [OwnAbsListNested]; iexact HBs
      ihave HBs' := ih (fun C hC => hbs C (.tail _ hC)) $$ H2 HBs₀
      iapply (BI.BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [HrepB HB]
      · iapply (OwnAbsEntryNested.resolvePendingLoan hnd_abs hB_mem hρ' (hnd_in B hB_mem)
          (hnd_ppl B hB_mem) hS_new (hS_keep B hB_mem) hresLoan_indep) $$ HrepB HB
      · irevert HBs'; dsimp only [OwnAbsListNested]; iintro H; iexact H
  rcases hresBor with hdup | hsum
  · exact hdup_go absList (fun _ h => h) hdup
  · iintro Hbor Habs
    iapply (hgo absList (fun _ h => h) hsum) $$ [Hbor] Habs
    split; · iexact Hbor
    · ipureintro; trivial

end NestedSoundness

end LeanDev.LLBCSharp.IrisWP
