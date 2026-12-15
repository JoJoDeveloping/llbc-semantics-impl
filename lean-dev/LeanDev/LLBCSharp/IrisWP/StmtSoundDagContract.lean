import LeanDev.LLBCSharp.IrisWP.OwnStateNested
import LeanDev.LLBCSharp.IrisWP.StmtSoundProj
import LeanDev.LLBCSharp.Basic.SemanticsDag

/-!
# Stage 2b General-DAG Call-Boundary Contract (`StmtSoundDagContract`)

Companion module imported by `StmtSoundNested.lean` defining the Stage 2b general-DAG
call-site extractors, per-edge child-out slicing helpers, unified `pipe` / `main` concrete
contracts (`ConcreteAbsInterpDagPipeG`, `ConcreteAbsInterpDagMainG`), and 3-way signature
dispatch classifiers (`FunDecl.isStage1aFlatSig`, `FunDecl.isStage1bNested2Sig`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Depth-Unbounded Stage 2b Call-Boundary Extractors -/

section DagExtractors

/-- Stage 2b shared-reference leaves `(ρ, ℓ_pl, τ, hv)` matching `TyMatchesLLBC` and
    `symShrLeaves`, recursing across `.refMut _ τ_in` whenever `τ_in.hasRef = true`. -/
def llbcShrLeavesDag : LLBCSharp.Ty → LLBC.Val → DataVal →
    List (RegionVar × LLBC.Loan × LLBCSharp.Ty × DataVal)
  | .pair τ₀ τ₁, .pair v₀ v₁, .pair hv₀ hv₁ =>
      llbcShrLeavesDag τ₀ v₀ hv₀ ++ llbcShrLeavesDag τ₁ v₁ hv₁
  | .sum τ₀ _, .left v₀ _, .inl hv₀ => llbcShrLeavesDag τ₀ v₀ hv₀
  | .sum _ τ₁, .right v₁ _, .inr hv₁ => llbcShrLeavesDag τ₁ v₁ hv₁
  | .ref ρ τ, .borrowShr ℓ_pl, hv => [(ρ, ℓ_pl, τ, hv)]
  | .refMut _ τ_in, .borrowMut _ v_in, hv =>
      if τ_in.hasRef then llbcShrLeavesDag τ_in v_in hv else []
  | _, _, _ => []

theorem llbcShrLeavesDag_eq_llbcShrLeaves :
    ∀ (τ : LLBCSharp.Ty) (v : LLBC.Val) (hv : DataVal),
      llbcShrLeavesDag τ v hv = llbcShrLeaves τ v hv := by
  intro τ v hv
  induction τ generalizing v hv with
  | pair _ _ ih₀ ih₁ =>
      cases v <;> cases hv <;> simp [llbcShrLeavesDag, llbcShrLeaves, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ =>
      cases v <;> cases hv <;> simp [llbcShrLeavesDag, llbcShrLeaves, ih₀, ih₁]
  | ref _ _ =>
      cases v <;> simp [llbcShrLeavesDag, llbcShrLeaves]
  | refMut _ _ ih =>
      cases v with
      | borrowMut _ v_in =>
          dsimp only [llbcShrLeavesDag, llbcShrLeaves]
          split <;> simp [ih]
      | _ => simp [llbcShrLeavesDag, llbcShrLeaves]
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
      rfl

/-- Extract nested inner mutable-borrow projector slots `(τ_in, v_in_llbc)` inside
    `&^ρ' mut τ_in` (`τ_in.hasBorrows && τ_in.nestedMutShapeOk`) at region `r`
    when `giveBackDataTyDag? [r] τ_in` is `some _`. -/
def llbcDagParamMutSlotsAt (r : RegionVar) :
    LLBCSharp.Ty → LLBC.Val → List (LLBCSharp.Ty × LLBC.Val)
  | .pair τ₀ τ₁, .pair v₀ v₁ =>
      llbcDagParamMutSlotsAt r τ₀ v₀ ++ llbcDagParamMutSlotsAt r τ₁ v₁
  | .refMut ρ' τ_in, .borrowMut _ v_in_llbc =>
      if ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r then
        if (giveBackDataTyDag? [r] τ_in).isSome then [(τ_in, v_in_llbc)] else []
      else []
  | _, _ => []

/-- Extract nested inner `.adt` shared projector slots inside `&^ρ' mut τ_in`
    (`τ_in.hasBorrows && τ_in.nestedMutShapeOk`) at region `r`. -/
def llbcDagAdtShrSlotsAt (r : RegionVar) :
    LLBCSharp.Ty → LLBC.Val → List (LLBCSharp.Ty × LLBC.Val)
  | .pair τ₀ τ₁, .pair v₀ v₁ =>
      llbcDagAdtShrSlotsAt r τ₀ v₀ ++ llbcDagAdtShrSlotsAt r τ₁ v₁
  | .refMut ρ' τ_in, .borrowMut _ v_in_llbc =>
      if ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r then
        adtShrSlotsAt r τ_in v_in_llbc
      else []
  | _, _ => []

/-- Extract nested mutable projector input slots `(τ_in, v_in_llbc)` for inner `main_r`
    from `(retTy, v_ret_llbc)`. -/
abbrev llbcDagRetMutProjSlotsAt := llbcDagParamMutSlotsAt

/-- Extract pending projector loan slots `(ℓ_pl, τ_in)` for `pipe_r` from `(τ, v_llbc)`:
    on `.refMut ρ' τ_in, .borrowMut ℓ_pl _`, emits ONLY `[(ℓ_pl, τ_in)]` without recursing into
    `v_in` (matching `ProjInputDag.mutNested` and `InitExternDag.refMutNested`). -/
def llbcDagPendingLoansAt (r : RegionVar) :
    LLBCSharp.Ty → LLBC.Val → List (LLBC.Loan × LLBCSharp.Ty)
  | .pair τ₀ τ₁, .pair v₀ v₁ =>
      llbcDagPendingLoansAt r τ₀ v₀ ++ llbcDagPendingLoansAt r τ₁ v₁
  | .refMut ρ' τ_in, .borrowMut ℓ_pl _ =>
      if ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r then
        [(ℓ_pl, τ_in)]
      else []
  | _, _ => []

/-- List variant of `llbcDagPendingLoansAt`. -/
def llbcDagPendingLoansListAt (r : RegionVar) :
    List (Var × LLBCSharp.Ty) → List LLBC.Val → List (LLBC.Loan × LLBCSharp.Ty)
  | (_, τ) :: ps, v :: vs =>
      llbcDagPendingLoansAt r τ v ++ llbcDagPendingLoansListAt r ps vs
  | _, _ => []

/-- Extract pending projector borrow slots `(ℓ_pl, τ_in)` for `pipe_r` from `(retTy, v_ret_llbc)`,
    matching `llbcDagPendingLoansAt` (emits ONLY `[(ℓ_pl, τ_in)]` without recursing into `v_in`). -/
abbrev llbcDagPendingBorrowsAt := llbcDagPendingLoansAt

/-- Extract mutable-borrow output slots `(ℓ_pl, τ)` at region `r`, including nested borrows inside
    `.refMut ρ' τ_in` with `τ_in.nestedMutShapeOk = true`. -/
def llbcBorrowsOutAtDag (r : RegionVar) :
    LLBCSharp.Ty → LLBC.Val → List (LLBC.Loan × LLBCSharp.Ty)
  | .pair τ₀ τ₁, .pair v₀ v₁ =>
      llbcBorrowsOutAtDag r τ₀ v₀ ++ llbcBorrowsOutAtDag r τ₁ v₁
  | .refMut ρ' τ_in, .borrowMut ℓ_pl v_in =>
      (if ρ' == r then [(ℓ_pl, τ_in)] else []) ++
      (if τ_in.hasBorrows && τ_in.nestedMutShapeOk then llbcBorrowsOutAtDag r τ_in v_in else [])
  | _, _ => []

/-- List variant of `llbcBorrowsOutAtDag`. -/
def llbcBorrowsOutListAtDag (r : RegionVar) :
    List (Var × LLBCSharp.Ty) → List LLBC.Val → List (LLBC.Loan × LLBCSharp.Ty)
  | (_, τ) :: ps, v :: vs =>
      llbcBorrowsOutAtDag r τ v ++ llbcBorrowsOutListAtDag r ps vs
  | _, _ => []

/-- Ordered list of `(pipe_r, main_r)` / `[main_r]` backward closures paired with `regions`
    for Stage 2b general DAGs (`nestedInnerDag`). -/
def pairRegionsWithDagBacks {Eff : LeanDev.ITree.Effect}
    (regions nestedInnerDag : List RegionVar) (backs : List (BackClosure Eff)) :
    List (RegionVar × Bool × List (BackClosure Eff)) :=
  match regions with
  | [] => []
  | r :: rs =>
      if nestedInnerDag.contains r then
        match backs with
        | b_pipe :: b_main :: rest =>
            (r, Bool.true, [b_pipe, b_main]) :: pairRegionsWithDagBacks rs nestedInnerDag rest
        | _ => []
      else
        match backs with
        | b_main :: rest =>
            (r, Bool.false, [b_main]) :: pairRegionsWithDagBacks rs nestedInnerDag rest
        | _ => []

end DagExtractors

/-! ## Section 2: Per-Edge Slicing, Concrete Outputs, & DAG Pipe/Main Contracts -/

section DagContract

/-- Default `NestedResCtx` carrying only concrete `resBor` and `resLoan` predicates. -/
def mkConcreteDagResCtx {GF : BundledGFunctors}
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF) : NestedResCtx GF where
  resBor := resBor
  resLoan := resLoan

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-- Separating conjunction of `edge prod cons` inputs sliced according to `parents`. -/
def concreteChildEdgesIn
    (edge : RegionVar → RegionVar → List DataVal → IProp GF) (cons : RegionVar) :
    List (RegionVar × Nat) → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | [], _ :: _ => iprop(False)
  | (prod, n) :: rest, hvs =>
      if n ≤ hvs.length then
        iprop(edge prod cons (hvs.take n) ∗
          concreteChildEdgesIn edge cons rest (hvs.drop n))
      else iprop(False)

/-- Separating conjunction of `edge prod cons` outputs sliced according to `targets`. -/
def concreteChildEdgesOut
    (edge : RegionVar → RegionVar → List DataVal → IProp GF) (prod : RegionVar) :
    List (RegionVar × Nat) → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | [], _ :: _ => iprop(False)
  | (cons, n) :: rest, hvs =>
      if n ≤ hvs.length then
        iprop(edge prod cons (hvs.take n) ∗
          concreteChildEdgesOut edge prod rest (hvs.drop n))
      else iprop(False)

/-- Concrete mutable-borrow outputs for general DAGs (`isNestedMutSlot` emits `resBor`). -/
def concreteAbsMutOutputsDag (γt : LLBC.ThreadId)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF) :
    List (LLBC.Loan × LLBCSharp.Ty) → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | (ℓ_pl, τ) :: rest, hv :: hvs =>
      if isNestedMutSlot τ then
        iprop((∃ (v_new : LLBC.Val) (shr_new : ShrList),
          (ℓ_pl ↦mut[γt] v_new) ∗
          symRawShrTokBag γt shr_new ∗
          resBor ℓ_pl v_new shr_new ∗
          ⌜SymTyMatchesOwn τ v_new hv ∧
            SymShrTokMatch shr_new (symShrLeaves τ v_new hv)⌝) ∗
          concreteAbsMutOutputsDag γt resBor rest hvs)
      else
        iprop((∃ (v_out_llbc : LLBC.Val),
          (ℓ_pl ↦mut[γt] v_out_llbc) ∗ ⌜OwnPlainValTy τ v_out_llbc hv⌝) ∗
          concreteAbsMutOutputsDag γt resBor rest hvs)
  | _, _ => iprop(False)

/-- Concrete shared-only pending projector inputs for DAG `pipe_r`. -/
def concreteDagPendingProjShrInputs (γt : LLBC.ThreadId)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF) (r : RegionVar) :
    List (LLBC.Loan × LLBCSharp.Ty) → IProp GF
  | [] => iprop(emp)
  | (ℓ_pl, τ) :: rest =>
      iprop(pendingProjLoanShrAtom γt (mkConcreteDagResCtx resBor (fun _ _ _ _ => iprop(emp))) ℓ_pl τ [r] ∗
        concreteDagPendingProjShrInputs γt resBor r rest)

/-- Concrete shared-only pending projector output shifts for DAG `pipe_r`. -/
def concreteDagPendingProjShrOutputs (γt : LLBC.ThreadId) (E : CoPset)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF) (r : RegionVar) :
    List (LLBC.Loan × LLBCSharp.Ty) → IProp GF
  | [] => iprop(emp)
  | (ℓ_pl, τ) :: rest =>
      iprop(pendingProjBorrowShrAtom γt E (mkConcreteDagResCtx (fun _ _ _ => iprop(emp)) resLoan) ℓ_pl τ [r] ∗
        concreteDagPendingProjShrOutputs γt E resLoan r rest)

/-- Concrete pending projector inputs for DAG `pipe_r` aligned with `pendingLoansIn` and `hvs`. -/
def concreteDagPendingProjInputs (γt : LLBC.ThreadId)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF) (r : RegionVar) :
    List (LLBC.Loan × LLBCSharp.Ty) → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | (ℓ_pl, τ) :: rest, hvs =>
      match giveBackDataTyDag? [r] τ with
      | some _ =>
          match hvs with
          | hv :: hvs' =>
              iprop(pendingProjLoanAtom γt (mkConcreteDagResCtx resBor (fun _ _ _ _ => iprop(emp))) ℓ_pl τ [r] hv ∗
                concreteDagPendingProjInputs γt resBor r rest hvs')
          | [] => iprop(False)
      | none =>
          iprop(pendingProjLoanShrAtom γt (mkConcreteDagResCtx resBor (fun _ _ _ _ => iprop(emp))) ℓ_pl τ [r] ∗
            concreteDagPendingProjInputs γt resBor r rest hvs)
  | [], _ :: _ => iprop(False)

/-- Concrete pending projector output shifts for DAG `pipe_r` aligned with `childHVs`,
    `pendingBorrowsOut`, and `retHVs`. -/
def concreteDagPendingProjOutputs (γt : LLBC.ThreadId) (E : CoPset)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF) (r : RegionVar) :
    List DataVal → List (LLBC.Loan × LLBCSharp.Ty) → List DataVal → IProp GF
  | [], [], [] => iprop(emp)
  | childHVs, (ℓ_pl, τ) :: rest, retHVs =>
      match giveBackDataTyDag? [r] τ with
      | some _ =>
          match childHVs, retHVs with
          | hv_in :: childHVs', hv_ret :: retHVs' =>
              iprop(pendingProjBorrowAtom γt E (mkConcreteDagResCtx (fun _ _ _ => iprop(emp)) resLoan) ℓ_pl τ [r] hv_in hv_ret ∗
                concreteDagPendingProjOutputs γt E resLoan r childHVs' rest retHVs')
          | _, _ => iprop(False)
      | none =>
          iprop(pendingProjBorrowShrAtom γt E (mkConcreteDagResCtx (fun _ _ _ => iprop(emp)) resLoan) ℓ_pl τ [r] ∗
            concreteDagPendingProjOutputs γt E resLoan r childHVs rest retHVs)
  | _, _, _ => iprop(False)

/-- Stage 2b general-DAG concrete call-boundary interpretation for an **inner pipe** region `pipe_r`:
    consumes `pendingLoansIn` and `outerChildEdge ρ' r` across arbitrary `outerParents`,
    and produces `pendingBorrowsOut` plus `remAbs r` / `remAbsShr r`. -/
def ConcreteAbsInterpDagPipeG (γt : LLBC.ThreadId) (E : CoPset)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
    (r : RegionVar)
    (pendingLoansIn : List (LLBC.Loan × LLBCSharp.Ty))
    (outerParents : List (RegionVar × Nat))
    (pendingBorrowsOut : List (LLBC.Loan × LLBCSharp.Ty))
    (remTysLen : Nat)
    (v_back : BackClosure Eff) (pureShr : Bool) : IProp GF :=
  let nPendIn := (pendingLoansIn.filterMap fun p => giveBackDataTyDag? [r] p.2).length
  let nChild := (outerParents.map Prod.snd).sum
  let nPendOut := (pendingBorrowsOut.filterMap fun p => giveBackDataTyDag? [r] p.2).length
  iprop(
    ((⌜pureShr = Bool.true⌝ -∗
      concreteDagPendingProjShrInputs γt resBor r pendingLoansIn -∗
      ([∗list] p ∈ outerParents, outerChildEdgeShr p.1 r) ={E}=∗
        concreteDagPendingProjShrOutputs γt E resLoan r pendingBorrowsOut ∗
        remAbsShr r) ∧
     (∀ (pipeIns : List DataVal) (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : List DataVal → IProp GF),
      ⌜pipeIns.length = nPendIn + nChild⌝ -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (v_back pipeIns) Ψ -∗
      concreteDagPendingProjInputs γt resBor r pendingLoansIn (pipeIns.take nPendIn) -∗
      concreteChildEdgesIn outerChildEdge r outerParents (pipeIns.drop nPendIn) -∗
      ([∗list] p ∈ outerParents, outerChildEdgeShr p.1 r) ={E}=∗
        ∃ pipeOuts : List DataVal,
          ⌜pipeOuts.length = nPendOut + remTysLen⌝ ∗
          Ψ pipeOuts ∗
          concreteDagPendingProjOutputs γt E resLoan r
            (pipeIns.drop nPendIn) pendingBorrowsOut (pipeOuts.take nPendOut) ∗
          remAbs r (pipeOuts.drop nPendOut) ∗
          remAbsShr r)))

/-- Stage 2b unified concrete call-boundary interpretation for a **main** region `main_r`
    (covering both `isInner = true` and `isInner = false`, intermediate regions at depth ≥ 3,
    multi-outer / multi-inner targets, and sibling `outlives` edges `outlInEdges` / `outlOutTargets`). -/
def ConcreteAbsInterpDagMainG (γt : LLBC.ThreadId) (E : CoPset)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (outlEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
    (outlEdgeShr : RegionVar → RegionVar → IProp GF)
    (r : RegionVar) (isInner : Bool)
    (loansIn : List (LLBC.Loan × LLBCSharp.Ty))
    (projMutIn projShrIn : List (LLBCSharp.Ty × LLBC.Val))
    (remPipeLen : Nat)
    (outlInEdges : List (RegionVar × Nat))
    (borrowsOut : List (LLBC.Loan × LLBCSharp.Ty))
    (projMutOut projShrOut : List (LLBCSharp.Ty × LLBC.Val))
    (nestOutTargets outlOutTargets : List (RegionVar × Nat))
    (shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val))
    (v_back : BackClosure Eff) (pureShr : Bool) : IProp GF :=
  let nLoans := loansIn.length
  let nProjMutIn := projMutIn.length
  let nRem := if isInner then remPipeLen else 0
  let nOutlIn := (outlInEdges.map Prod.snd).sum
  let nBor := borrowsOut.length
  let nProjMutOut := projMutOut.length
  let nNestOut := (nestOutTargets.map Prod.snd).sum
  let nOutlOut := (outlOutTargets.map Prod.snd).sum
  iprop(
    ((⌜pureShr = Bool.true⌝ -∗
      rawShrTokBag γt shrIn -∗
      concreteProjShr γt r projShrIn -∗
      (if isInner then remAbsShr r else iprop(emp)) -∗
      ([∗list] p ∈ outlInEdges, outlEdgeShr p.1 r) ={E}=∗
        rawShrTokBag γt shrOut ∗
        concreteProjShr γt r projShrOut ∗
        ([∗list] p ∈ nestOutTargets, outerChildEdgeShr r p.1) ∗
        ([∗list] p ∈ outlOutTargets, outlEdgeShr r p.1)) ∧
     (∀ (mainIns : List DataVal) (nestedIns : List (LLBC.Val × ShrList))
        (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : List DataVal → IProp GF),
      ⌜mainIns.length = nLoans + nProjMutIn + nRem + nOutlIn⌝ -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (v_back mainIns) Ψ -∗
      absMutLoanInputsNested γt id loansIn (mainIns.take nLoans) nestedIns -∗
      concreteProjMut γt r projMutIn ((mainIns.drop nLoans).take nProjMutIn) -∗
      (if isInner then remAbs r ((mainIns.drop (nLoans + nProjMutIn)).take nRem) else iprop(emp)) -∗
      (if isInner then remAbsShr r else iprop(emp)) -∗
      concreteChildEdgesIn outlEdge r outlInEdges (mainIns.drop (nLoans + nProjMutIn + nRem)) -∗
      ([∗list] p ∈ outlInEdges, outlEdgeShr p.1 r) -∗
      rawShrTokBag γt shrIn -∗
      concreteProjShr γt r projShrIn ={E}=∗
        ∃ mainOuts : List DataVal,
          ⌜mainOuts.length = nBor + nProjMutOut + nNestOut + nOutlOut⌝ ∗
          Ψ mainOuts ∗
          concreteAbsMutOutputsDag γt resBor borrowsOut (mainOuts.take nBor) ∗
          concreteProjMut γt r projMutOut ((mainOuts.drop nBor).take nProjMutOut) ∗
          absNestedLoanResiduals (mkConcreteDagResCtx resBor resLoan)
            loansIn (mainIns.take nLoans) nestedIns ∗
          concreteChildEdgesOut outerChildEdge r nestOutTargets
            ((mainOuts.drop (nBor + nProjMutOut)).take nNestOut) ∗
          ([∗list] p ∈ nestOutTargets, outerChildEdgeShr r p.1) ∗
          concreteChildEdgesOut outlEdge r outlOutTargets
            (mainOuts.drop (nBor + nProjMutOut + nNestOut)) ∗
          ([∗list] p ∈ outlOutTargets, outlEdgeShr r p.1) ∗
          rawShrTokBag γt shrOut ∗
          concreteProjShr γt r projShrOut)))

end DagContract

/-! ## Section 3: 3-Way Signature Dispatch Helpers -/

section DispatchClassifiers

/-- Branch 1 classifier for `funSpecPreNested` / `funSpecPostNested`: flat Stage 1a signature
    with neither DAG-nested inner regions nor `outlives` constraints. -/
def _root_.LeanDev.LLBCSharp.FunDecl.isStage1aFlatSig (fd : FunDecl) : Bool :=
  (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty &&
  fd.outlives.isEmpty

/-- Branch 2 classifier for `funSpecPreNested` / `funSpecPostNested`: strict Stage 1b depth-2
    nested signature (`nestedInnerRegions ≠ []`, `outlives = []`, `wellShapedNested2Sig = true`,
    and `nestedInnerRegionsDag = nestedInnerRegions`). -/
def _root_.LeanDev.LLBCSharp.FunDecl.isStage1bNested2Sig (fd : FunDecl) : Bool :=
  !(nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty &&
  fd.outlives.isEmpty &&
  wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy &&
  (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy ==
    nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)

theorem _root_.LeanDev.LLBCSharp.FunDecl.isStage1aFlatSig_false_of_isStage1bNested2Sig
    {fd : FunDecl} (h : fd.isStage1bNested2Sig = Bool.true) :
    fd.isStage1aFlatSig = Bool.false := by
  simp only [FunDecl.isStage1bNested2Sig, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  dsimp only [FunDecl.isStage1aFlatSig]
  rw [h.2]
  simp [h.1.1.1]

end DispatchClassifiers

/-! ## Section 4: Depth-Unbounded `TyMatchesLLBCDag` & Stage 2b Projector Bridges -/

section DagTypeMatching

/-- Stage 2b depth-unbounded matching of an LLBC call value against a signature type:
    identical to `TyMatchesLLBC` except `.mutProj` requires `τ.nestedMutShapeOk = Bool.true`
    instead of `τ.flatMut = Bool.true`, permitting depth ≥ 3 `&mut ... &mut ...` parameters and returns. -/
inductive TyMatchesLLBCDag : LLBCSharp.Ty → LLBC.Val → DataVal → Prop where
  | plain {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal} :
      τ.hasBorrows = Bool.false → OwnPlainValTy τ v_llbc hv → TyMatchesLLBCDag τ v_llbc hv
  | pair {τ₀ τ₁ : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val} {hv₀ hv₁ : DataVal} :
      TyMatchesLLBCDag τ₀ v₀ hv₀ → TyMatchesLLBCDag τ₁ v₁ hv₁ →
      TyMatchesLLBCDag (.pair τ₀ τ₁) (.pair v₀ v₁) (.pair hv₀ hv₁)
  | «mut» {ρ : RegionVar} {τ : LLBCSharp.Ty} {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {hv : DataVal} :
      τ.hasBorrows = Bool.false → OwnPlainValTy τ v_in_llbc hv →
      TyMatchesLLBCDag (.refMut ρ τ) (.borrowMut ℓ_pl v_in_llbc) hv
  | shr {ρ : RegionVar} {τ : LLBCSharp.Ty} {ℓ_pl : LLBC.Loan} {hv : DataVal} :
      τ.hasBorrows = Bool.false → TyMatchesLLBCDag (.ref ρ τ) (.borrowShr ℓ_pl) hv
  | left {τ₀ τ₁ : LLBCSharp.Ty} {v₀ : LLBC.Val} {τ₁_llbc : LLBC.Ty} {hv : DataVal} :
      TyMatchesLLBCDag τ₀ v₀ hv → τ₁_llbc.sizeof = τ₁.sizeof →
      TyMatchesLLBCDag (.sum τ₀ τ₁) (.left v₀ τ₁_llbc) (.inl hv)
  | right {τ₀ τ₁ : LLBCSharp.Ty} {v₁ : LLBC.Val} {τ₀_llbc : LLBC.Ty} {hv : DataVal} :
      TyMatchesLLBCDag τ₁ v₁ hv → τ₀_llbc.sizeof = τ₀.sizeof →
      TyMatchesLLBCDag (.sum τ₀ τ₁) (.right v₁ τ₀_llbc) (.inr hv)
  | adt {s s_llbc : LLBC.AdtSpec} {mv ownAux : LLBC.ModelVal} {vs : PL.PLVal} :
      s.hasBorrows = Bool.true → LLBC.AdtSpec.EqUpToRegions s_llbc s →
      LLBC.ModelValHasTy mv s_llbc.model → vs.length = s_llbc.sizeof →
      TyMatchesLLBCDag (.adt s) (.adt s_llbc mv ownAux vs) (.adt s.name mv)
  | mutProj {ρ : RegionVar} {τ : LLBCSharp.Ty} {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {hv : DataVal} :
      τ.hasBorrows = Bool.true → τ.nestedMutShapeOk = Bool.true → SymTyMatchesOwn τ v_in_llbc hv →
      TyMatchesLLBCDag (.refMut ρ τ) (.borrowMut ℓ_pl v_in_llbc) hv
  | shrProj {ρ : RegionVar} {τ : LLBCSharp.Ty} {ℓ_pl : LLBC.Loan} {hv : DataVal} :
      τ.hasBorrows = Bool.true → τ.flatMut = Bool.true → DataValHasTy hv (eraseTyData τ) →
      TyMatchesLLBCDag (.ref ρ τ) (.borrowShr ℓ_pl) hv

theorem _root_.LeanDev.LLBCSharp.IrisWP.TyMatchesLLBC.to_tyMatchesLLBCDag
    {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (h : TyMatchesLLBC τ v_llbc hv) : TyMatchesLLBCDag τ v_llbc hv := by
  induction h with
  | plain hnb hp => exact .plain hnb hp
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | «mut» hnb hp => exact .mut hnb hp
  | shr hnb => exact .shr hnb
  | left _ hsz ih => exact .left ih hsz
  | right _ hsz ih => exact .right ih hsz
  | adt hbor heq hmv hlen => exact .adt hbor heq hmv hlen
  | mutProj hbor hflat hown =>
      exact .mutProj hbor (Ty.flatMut_imp_nestedMutShapeOk hflat) hown
  | shrProj hbor hflat ht => exact .shrProj hbor hflat ht

theorem TyMatchesLLBCDag.of_symTyMatchesOwn {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesOwn τ v_llbc hv) (hshape : τ.nestedMutShapeOk = Bool.true) :
    TyMatchesLLBCDag τ v_llbc hv := by
  cases hnb : τ.hasBorrows with
  | false => exact .plain hnb (h.to_ownPlainValTy hnb)
  | true =>
    induction h with
    | bool _ | int _ | unit | rawPtr _ _ _ => simp [Ty.hasBorrows] at hnb
    | unsafeCell _ _ _ =>
      simp only [Ty.nestedMutShapeOk, Bool.not_eq_true'] at hshape
      simp [Ty.hasBorrows, hshape] at hnb
    | adt heq hmv hlen _ => exact .adt hnb heq hmv hlen
    | @ref ρ' τ' ℓ hv_in ht =>
      dsimp only [Ty.nestedMutShapeOk] at hshape
      cases hτ : τ'.hasBorrows with
      | false => exact .shr hτ
      | true => exact .shrProj hτ hshape ht
    | @refMut ρ' τ' ℓ v_in hv' his houter hnoshr hsz ht fplain fbor =>
      dsimp only [Ty.nestedMutShapeOk] at hshape
      cases hτ : τ'.hasBorrows with
      | false => exact .mut hτ (fplain hτ)
      | true => exact .mutProj hτ hshape (fbor hτ)
    | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ h₀ h₁ ih₀ ih₁ =>
      simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hshape
      have m₀ : TyMatchesLLBCDag τ₀ v₀ hv₀ := by
        cases h0 : τ₀.hasBorrows with
        | false => exact .plain h0 (h₀.to_ownPlainValTy h0)
        | true => exact ih₀ hshape.1 h0
      have m₁ : TyMatchesLLBCDag τ₁ v₁ hv₁ := by
        cases h1 : τ₁.hasBorrows with
        | false => exact .plain h1 (h₁.to_ownPlainValTy h1)
        | true => exact ih₁ hshape.2 h1
      exact .pair m₀ m₁
    | @left τ₀ τ₁ v₀ τ₁_llbc hv₀ h₀ hsz₁ ih =>
      simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hshape
      have m₀ : TyMatchesLLBCDag τ₀ v₀ hv₀ := by
        cases h0 : τ₀.hasBorrows with
        | false => exact .plain h0 (h₀.to_ownPlainValTy h0)
        | true => exact ih hshape.1 h0
      exact .left m₀ hsz₁
    | @right τ₀ τ₁ v₁ τ₀_llbc hv₁ h₁ hsz₀ ih =>
      simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hshape
      have m₁ : TyMatchesLLBCDag τ₁ v₁ hv₁ := by
        cases h1 : τ₁.hasBorrows with
        | false => exact .plain h1 (h₁.to_ownPlainValTy h1)
        | true => exact ih hshape.2 h1
      exact .right m₁ hsz₀

theorem TyMatchesLLBCDag.isLLBC {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (h : TyMatchesLLBCDag τ v_llbc hv) : v_llbc.isLLBC = Bool.true := by
  induction h with
  | plain _ hp => exact hp.to_ownPlainVal.isLLBC
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.isLLBC, ih₀, ih₁]
  | «mut» _ hp => simp [LLBC.Val.isLLBC, hp.to_ownPlainVal.isLLBC]
  | shr _ | adt _ _ _ _ | shrProj _ _ _ => rfl
  | left _ _ ih | right _ _ ih => simp [LLBC.Val.isLLBC, ih]
  | mutProj _ _ hown => simp [LLBC.Val.isLLBC, hown.isLLBC]

theorem TyMatchesLLBCDag.hasOuterLoan_false {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (h : TyMatchesLLBCDag τ v_llbc hv) : v_llbc.hasOuterLoan = Bool.false := by
  induction h with
  | plain _ hp => exact hp.to_ownPlainVal.hasOuterLoan_false
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.hasOuterLoan, ih₀, ih₁]
  | «mut» _ _ | shr _ | adt _ _ _ _ | mutProj _ _ _ | shrProj _ _ _ => rfl
  | left _ _ ih | right _ _ ih => simp [LLBC.Val.hasOuterLoan, ih]

theorem TyMatchesLLBCDag.hasNoLoanShr {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (h : TyMatchesLLBCDag τ v_llbc hv) : v_llbc.hasNoLoanShr = Bool.true := by
  induction h with
  | plain _ hp => exact hp.to_ownPlainVal.hasNoLoanShr
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.hasNoLoanShr, ih₀, ih₁]
  | «mut» _ hp => simp [LLBC.Val.hasNoLoanShr, hp.to_ownPlainVal.hasNoLoanShr]
  | shr _ | adt _ _ _ _ | shrProj _ _ _ => rfl
  | left _ _ ih | right _ _ ih => simp [LLBC.Val.hasNoLoanShr, ih]
  | mutProj _ _ hown => simp [LLBC.Val.hasNoLoanShr, hown.hasNoLoanShr]

theorem TyMatchesLLBCDag.sizeof_eq {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (h : TyMatchesLLBCDag τ v_llbc hv) : v_llbc.sizeof = τ.sizeof := by
  induction h with
  | plain _ hp => exact hp.sizeof_eq
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, ih₀, ih₁]
  | «mut» _ _ | shr _ | mutProj _ _ _ | shrProj _ _ _ => rfl
  | left _ hsz ih => simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, ih, hsz]
  | right _ hsz ih => simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, ih, hsz]
  | @adt s s_llbc _ _ _ _ heq _ _ =>
    cases heq with
    | mk hlen _ => rfl

theorem TyMatchesLLBCDag.inv_pair {τ₀ τ₁ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (h : TyMatchesLLBCDag (.pair τ₀ τ₁) v_llbc hv) :
    ∃ v₀ v₁ hv₀ hv₁, v_llbc = .pair v₀ v₁ ∧ hv = .pair hv₀ hv₁ ∧
      TyMatchesLLBCDag τ₀ v₀ hv₀ ∧ TyMatchesLLBCDag τ₁ v₁ hv₁ := by
  cases h with
  | plain hnb hp =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    rcases hp with ⟨⟩
    rename_i hp₀ hp₁
    exact ⟨_, _, _, _, rfl, rfl, .plain hnb.1 hp₀, .plain hnb.2 hp₁⟩
  | pair h₀ h₁ => exact ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩

theorem TyMatchesLLBCDag.inv_plain {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (hnb : τ.hasBorrows = Bool.false) (h : TyMatchesLLBCDag τ v_llbc hv) :
    OwnPlainValTy τ v_llbc hv := by
  induction h with
  | plain _ hp => exact hp
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .pair (ih₀ hnb.1) (ih₁ hnb.2)
  | left _ hsz ih =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .left (ih hnb.1) hsz
  | right _ hsz ih =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .right (ih hnb.2) hsz
  | «mut» _ _ | shr _ | mutProj _ _ _ | shrProj _ _ _ => simp [Ty.hasBorrows] at hnb
  | adt hbor _ _ _ => dsimp only [Ty.hasBorrows] at hnb; rw [hbor] at hnb; cases hnb

theorem TyMatchesLLBCDag.inv_mut_plain {ρ : RegionVar} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (hnb : τ.hasBorrows = Bool.false) (h : TyMatchesLLBCDag (.refMut ρ τ) v_llbc hv) :
    ∃ ℓ_pl v_in, v_llbc = .borrowMut ℓ_pl v_in ∧ OwnPlainValTy τ v_in hv := by
  cases h with
  | plain hnb' _ => simp [Ty.hasBorrows] at hnb'
  | «mut» _ hp => exact ⟨_, _, rfl, hp⟩
  | mutProj hbor _ _ => rw [hbor] at hnb; cases hnb

theorem TyMatchesLLBCDag.inv_shr_plain {ρ : RegionVar} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (hnb : τ.hasBorrows = Bool.false) (h : TyMatchesLLBCDag (.ref ρ τ) v_llbc hv) :
    ∃ ℓ_pl, v_llbc = .borrowShr ℓ_pl := by
  cases h with
  | plain hnb' _ => simp [Ty.hasBorrows] at hnb'
  | shr _ => exact ⟨_, rfl⟩
  | shrProj hbor _ _ => rw [hbor] at hnb; cases hnb

theorem TyMatchesLLBCDag.inv_shr_ref {ρ : RegionVar} {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (h : TyMatchesLLBCDag (.ref ρ τ) v_llbc hv) :
    ∃ ℓ_pl, v_llbc = .borrowShr ℓ_pl ∧ τ.flatMut = Bool.true := by
  cases h with
  | plain hnb _ => simp [Ty.hasBorrows] at hnb
  | shr hnb => exact ⟨_, rfl, Ty.flatMut_of_hasBorrows_false hnb⟩
  | shrProj _ hflat _ => exact ⟨_, rfl, hflat⟩

theorem TyMatchesLLBCDag.dataValHasTy {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (htm : TyMatchesLLBCDag τ v_llbc hv) (hsm : ShrTokMatch xs (llbcShrLeavesDag τ v_llbc hv)) :
    DataValHasTy hv (eraseTyData τ) := by
  rw [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm
  induction htm generalizing xs with
  | plain _ hp => exact hp.valHasType
  | pair _ _ ih₀ ih₁ =>
    dsimp only [llbcShrLeaves] at hsm
    obtain ⟨xs₀, xs₁, _, hsm₀, hsm₁⟩ := hsm.split_append
    exact .pair (ih₀ hsm₀) (ih₁ hsm₁)
  | «mut» _ hp => exact hp.valHasType
  | @shr ρ τ₀ ℓ hv₀ hnb =>
    dsimp only [llbcShrLeaves] at hsm
    cases xs with
    | nil => simp at hsm
    | cons x xs' =>
      rw [ShrTokMatch_cons_cons] at hsm
      obtain ⟨_, _, hval, _⟩ := hsm
      simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hval
      exact hval.valHasType
  | left _ _ ih => exact .inl (ih hsm)
  | right _ _ ih => exact .inr (ih hsm)
  | @adt s s_llbc mv ownAux vs hbor heq hmv hlen =>
    exact (SymTyMatchesOwn.adt (ownAux := ownAux) heq hmv hlen (fun h => by rw [h] at hbor; cases hbor)).valHasType
  | mutProj _ _ hm => exact hm.valHasType
  | shrProj _ _ hd => exact hd

theorem forall₂_dataValHasTy_of_tyMatchesLLBCDag {ps : List (Var × Ty)}
    {vls : List LLBC.Val} {hvs : List DataVal}
    {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hlen_l : vls.length = ps.length) (hlen_h : hvs.length = ps.length)
    (htm : List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) ps (vls.zip hvs))
    (hsm : ShrTokMatch xs (List.flatMap (fun q => llbcShrLeavesDag q.1.2 q.2.1 q.2.2)
      (ps.zip (vls.zip hvs)))) :
    List.Forall₂ (fun τ dv => DataValHasTy dv (eraseTyData τ)) (ps.map Prod.snd) hvs := by
  induction ps generalizing vls hvs xs with
  | nil =>
    cases vls <;> cases hvs <;> simp at hlen_l hlen_h; exact .nil
  | cons p ps ih =>
    cases vls with
    | nil => simp at hlen_l
    | cons vl vls =>
      cases hvs with
      | nil => simp at hlen_h
      | cons hv hvs =>
        simp only [List.zip_cons_cons, List.flatMap_cons] at htm hsm
        cases htm with
        | cons htm₀ htm_tl =>
          obtain ⟨xs₀, xs₁, _, hsm₀, hsm₁⟩ := hsm.split_append
          exact .cons (htm₀.dataValHasTy hsm₀)
            (ih (Nat.succ.inj hlen_l) (Nat.succ.inj hlen_h) htm_tl hsm₁)

theorem TyMatchesLLBCDag.to_symTyMatchesOwn_of_shrTokMatch {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (htm : TyMatchesLLBCDag τ v_llbc hv) (hshape : τ.nestedMutShapeOk = Bool.true)
    (hsm : ShrTokMatch xs (llbcShrLeavesDag τ v_llbc hv)) :
    SymTyMatchesOwn τ v_llbc hv := by
  rw [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm
  induction htm generalizing xs with
  | plain _ hp => exact SymTyMatchesOwn.of_ownPlainValTy hp
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hshape
    dsimp only [llbcShrLeaves] at hsm
    obtain ⟨xs₀, xs₁, _, hsm₀, hsm₁⟩ := hsm.split_append
    exact .pair (ih₀ hshape.1 hsm₀) (ih₁ hshape.2 hsm₁)
  | @«mut» ρ τ_in ℓ_pl v_in_llbc hv_in hnb hp =>
    exact .refMut hp.to_ownPlainVal.isLLBC hp.to_ownPlainVal.hasOuterLoan_false
      hp.to_ownPlainVal.hasNoLoanShr hp.sizeof_eq hp.valHasType (fun _ => hp)
      (fun hs => by exfalso; rw [hnb] at hs; cases hs)
  | @shr ρ₀ τ₀ ℓ_pl hv₀ hnb =>
    dsimp only [llbcShrLeaves] at hsm
    cases xs with
    | nil => simp at hsm
    | cons x rest =>
      rcases x with ⟨r_x, ℓ_x, q_x, u_x⟩
      simp only [ShrTokMatch_cons_cons, hnb, Ty.hasRef_eq_false_of_hasBorrows_false hnb,
        Bool.false_eq_true, ↓reduceIte, ShrTokMatch.nil_iff] at hsm
      exact .ref hsm.2.2.1.valHasType
  | left _ hsz ih =>
    simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hshape
    exact .left (ih hshape.1 hsm) hsz
  | right _ hsz ih =>
    simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hshape
    exact .right (ih hshape.2 hsm) hsz
  | @adt s s_llbc mv ownAux vs hbor heq hmv hlen =>
    exact .adt heq hmv hlen (fun hnb => by rw [hnb] at hbor; cases hbor)
  | mutProj _ _ hown =>
    exact .refMut hown.isLLBC hown.hasOuterLoan_false hown.hasNoLoanShr hown.sizeof_eq
      hown.valHasType (fun hnb => hown.to_ownPlainValTy hnb) (fun _ => hown)
  | shrProj _ _ ht => exact .ref ht

theorem ShrTokMatch.to_symShrTokMatch_of_nestedMutShapeOk {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hshape : τ.nestedMutShapeOk = Bool.true)
    (hsm : ShrTokMatch xs (llbcShrLeavesDag τ v_llbc hv)) :
    SymShrTokMatch (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) (symShrLeaves τ v_llbc hv) := by
  rw [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm
  suffices hgen : ∀ (n : Nat) (τ : Ty) (v_llbc : LLBC.Val) (hv : DataVal)
      (xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
      xs.length ≤ n → τ.nestedMutShapeOk = Bool.true →
      ShrTokMatch xs (llbcShrLeaves τ v_llbc hv) →
      SymShrTokMatch (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) (symShrLeaves τ v_llbc hv) from
    hgen xs.length τ v_llbc hv xs (Nat.le_refl _) hshape hsm
  intro n
  refine Nat.strongRecOn n (fun n ih_n => ?_)
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v_llbc hv xs hlen hshape hsm
    simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hshape
    cases v_llbc with
    | pair v₀ v₁ =>
      cases hv with
      | pair hv₀ hv₁ =>
        dsimp only [llbcShrLeaves, symShrLeaves] at hsm ⊢
        obtain ⟨xs₀, xs₁, rfl, hs₀, hs₁⟩ := hsm.split_append
        rw [List.map_append]
        exact .append (ih₀ v₀ hv₀ xs₀ (by simp at hlen; omega) hshape.1 hs₀)
          (ih₁ v₁ hv₁ xs₁ (by simp at hlen; omega) hshape.2 hs₁)
      | _ =>
        dsimp only [llbcShrLeaves] at hsm
        rw [ShrTokMatch.nil_iff] at hsm; subst hsm; simp [symShrLeaves]
    | _ =>
      dsimp only [llbcShrLeaves] at hsm
      rw [ShrTokMatch.nil_iff] at hsm; subst hsm; simp [symShrLeaves]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro v_llbc hv xs hlen hshape hsm
    simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hshape
    cases v_llbc with
    | left v₀ _ =>
      cases hv with
      | inl hv₀ => exact ih₀ v₀ hv₀ xs hlen hshape.1 hsm
      | _ =>
        dsimp only [llbcShrLeaves] at hsm
        rw [ShrTokMatch.nil_iff] at hsm; subst hsm; simp [symShrLeaves]
    | right v₁ _ =>
      cases hv with
      | inr hv₁ => exact ih₁ v₁ hv₁ xs hlen hshape.2 hsm
      | _ =>
        dsimp only [llbcShrLeaves] at hsm
        rw [ShrTokMatch.nil_iff] at hsm; subst hsm; simp [symShrLeaves]
    | _ =>
      dsimp only [llbcShrLeaves] at hsm
      rw [ShrTokMatch.nil_iff] at hsm; subst hsm; simp [symShrLeaves]
  | ref ρ₀ τ₀ _ =>
    intro v_llbc hv xs hlen hshape hsm
    dsimp only [Ty.nestedMutShapeOk] at hshape
    cases v_llbc with
    | borrowShr ℓ_pl =>
      dsimp only [llbcShrLeaves, symShrLeaves] at hsm ⊢
      cases xs with
      | nil => simp at hsm
      | cons x rest =>
        rcases x with ⟨r_x, ℓ_x, q_x, u_pl⟩
        rw [ShrTokMatch_cons_cons] at hsm
        rcases hsm with ⟨_, hℓ, hmatch, hsz, htail⟩
        have hsym_shr : SymTyMatchesShr τ₀ u_pl hv := by
          cases hnb : τ₀.hasBorrows
          · simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hmatch
            exact SymTyMatchesShr.of_shrPlainValTy hmatch
          · simp only [hnb, ↓reduceIte] at hmatch
            exact hmatch.1
        dsimp only [List.map]
        rw [SymShrTokMatch_cons_cons]
        refine ⟨hℓ, hsym_shr, hsz, ?_⟩
        cases hhr : τ₀.hasRef
        · simp only [hhr, Bool.false_eq_true, ↓reduceIte, ShrTokMatch.nil_iff] at htail ⊢
          subst htail; simp
        · simp only [hhr, ↓reduceIte] at htail ⊢
          cases hsp : splitCallShrFor τ₀ u_pl rest with
          | none => rw [hsp] at htail; cases htail
          | some p =>
            rcases p with ⟨xs_sub, xs_after⟩
            rw [hsp] at htail; dsimp only at htail
            rcases htail with ⟨hsub, hafter⟩
            rw [ShrTokMatch.nil_iff] at hafter; subst hafter
            have happ := (splitShrListFor_eq_some_append _ hsp).1
            rw [List.append_nil] at happ; subst happ
            have hsub_sym := ih_n xs_sub.length (by simp at hlen; omega) τ₀ u_pl hv xs_sub
              (Nat.le_refl _) (Ty.flatMut_imp_nestedMutShapeOk hshape) hsub
            have hsp_map : splitShrFor τ₀ u_pl (xs_sub.map fun y => (y.2.1, y.2.2.1, y.2.2.2)) =
                some (xs_sub.map fun y => (y.2.1, y.2.2.1, y.2.2.2), []) := by
              rw [splitShrFor_map_eq, hsp]; rfl
            rw [hsp_map]
            exact ⟨hsub_sym, by simp⟩
    | _ =>
      dsimp only [llbcShrLeaves] at hsm
      rw [ShrTokMatch.nil_iff] at hsm; subst hsm; simp [symShrLeaves]
  | refMut ρ τ_in ih =>
    intro v_llbc hv xs hlen hshape hsm
    dsimp only [Ty.nestedMutShapeOk] at hshape
    cases v_llbc with
    | borrowMut _ v_in =>
      dsimp only [llbcShrLeaves, symShrLeaves] at hsm ⊢
      cases hhr : τ_in.hasRef
      · simp only [hhr, Bool.false_eq_true, ↓reduceIte, ShrTokMatch.nil_iff] at hsm ⊢
        subst hsm; simp
      · simp only [hhr, ↓reduceIte] at hsm ⊢
        exact ih v_in hv xs hlen hshape hsm
    | _ =>
      dsimp only [llbcShrLeaves, symShrLeaves] at hsm ⊢
      rw [ShrTokMatch.nil_iff] at hsm; subst hsm; simp
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
    intro v_llbc hv _ _ _ hsm
    dsimp only [llbcShrLeaves] at hsm
    rw [ShrTokMatch.nil_iff] at hsm; subst hsm
    cases v_llbc <;> cases hv <;> simp [symShrLeaves]

private theorem sep_true_iff_dag {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (P : IProp GF) :
    iprop(P ∗ ⌜True⌝) ⊣⊢ P := by
  constructor
  · iintro ⟨H, _⟩; iexact H
  · iintro H; isplitl [H]; · iexact H
    · ipureintro; trivial

private theorem projResShrCore_iff_rawShrTokBag_concreteProjShr_dag_aux
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {r : RegionVar} :
    ∀ {allowAdt : Bool} {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
      {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)},
      TyMatchesLLBCDag τ v_llbc hv → τ.nestedMutShapeOk = Bool.true →
      ShrTokMatch xs (llbcShrLeaves τ v_llbc hv) →
      ProjResShrCore (GF := GF) allowAdt γt [r] (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) τ v_llbc ⊣⊢
        rawShrTokBag γt (shrTokAt r xs) ∗
          (if allowAdt then concreteProjShr γt r (adtShrSlotsAt r τ v_llbc) else iprop(emp))
  | allowAdt, τ, v_llbc, hv, xs, htm, hshape, hsm => by
    cases htm with
    | plain hnb hp =>
      exact projResShrCore_iff_rawShrTokBag_concreteProjShr (allowAdt := allowAdt) (γt := γt) (r := r)
        (.plain hnb hp) (Ty.flatMut_of_hasBorrows_false hnb) hsm
    | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ hm₀ hm₁ =>
      simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hshape
      dsimp only [llbcShrLeaves, adtShrSlotsAt] at hsm ⊢
      obtain ⟨xs₀, xs₁, rfl, hsm₀, hsm₁⟩ := hsm.split_append
      have hsm₀' : ShrTokMatch xs₀ (llbcShrLeavesDag τ₀ v₀ hv₀) := by
        rw [llbcShrLeavesDag_eq_llbcShrLeaves]; exact hsm₀
      have hown₀ := hm₀.to_symTyMatchesOwn_of_shrTokMatch hshape.1 hsm₀'
      have hs₀ := hsm₀'.to_symShrTokMatch_of_nestedMutShapeOk hshape.1
      have hsp₀ : splitShrFor τ₀ v₀ (xs₀.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) =
          some (xs₀.map fun x => (x.2.1, x.2.2.1, x.2.2.2), []) :=
        SymShrTokMatch_splitShrFor_eq_some hown₀ hs₀
      rw [List.map_append, ProjResShrCore_pair]
      dsimp only [splitShrFor]
      rw [splitShrListFor_append_right _ hsp₀]
      dsimp only
      have i₀ := projResShrCore_iff_rawShrTokBag_concreteProjShr_dag_aux
        (GF := GF) (γt := γt) (r := r) (allowAdt := allowAdt) hm₀ hshape.1 hsm₀
      have i₁ := projResShrCore_iff_rawShrTokBag_concreteProjShr_dag_aux
        (GF := GF) (γt := γt) (r := r) (allowAdt := allowAdt) hm₁ hshape.2 hsm₁
      have ih_sep := BI.sep_congr i₀ i₁
      have hshr_app : shrTokAt r (xs₀ ++ xs₁) = shrTokAt r xs₀ ++ shrTokAt r xs₁ := by simp [shrTokAt]
      rw [hshr_app]
      have hraw := @rawShrTokBag_append hlc GF (by infer_instance) γt (shrTokAt r xs₀) (shrTokAt r xs₁)
      cases allowAdt
      · simp only [Bool.false_eq_true, ↓reduceIte] at ih_sep ⊢
        refine ih_sep.trans ⟨?_, ?_⟩
        · iintro ⟨⟨Hr₀, _⟩, ⟨Hr₁, _⟩⟩
          isplitl [Hr₀ Hr₁]
          · iapply hraw.mpr; iframe Hr₀ Hr₁
          · ipureintro; trivial
        · iintro ⟨Hr, _⟩
          icases hraw.mp $$ Hr with ⟨Hr₀, Hr₁⟩
          isplitl [Hr₀]
          · iframe Hr₀
          · iframe Hr₁
      · simp only [↓reduceIte] at ih_sep ⊢
        have hproj := concreteProjShr_append (GF := GF) (γt := γt) (r := r)
          (adtShrSlotsAt r τ₀ v₀) (adtShrSlotsAt r τ₁ v₁)
        refine ih_sep.trans ⟨?_, ?_⟩
        · iintro ⟨⟨Hr₀, Hp₀⟩, ⟨Hr₁, Hp₁⟩⟩
          isplitl [Hr₀ Hr₁]
          · iapply hraw.mpr; iframe Hr₀ Hr₁
          · iapply hproj.mpr; iframe Hp₀ Hp₁
        · iintro ⟨Hr, Hp⟩
          icases hraw.mp $$ Hr with ⟨Hr₀, Hr₁⟩
          icases hproj.mp $$ Hp with ⟨Hp₀, Hp₁⟩
          iframe Hr₀ Hp₀ Hr₁ Hp₁
    | @left τ₀ _ v₀ _ _ hm₀ _ =>
      simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hshape
      rw [ProjResShrCore_sum_left]
      exact projResShrCore_iff_rawShrTokBag_concreteProjShr_dag_aux hm₀ hshape.1 hsm
    | @right _ τ₁ v₁ _ _ hm₁ _ =>
      simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hshape
      rw [ProjResShrCore_sum_right]
      exact projResShrCore_iff_rawShrTokBag_concreteProjShr_dag_aux hm₁ hshape.2 hsm
    | @«mut» ρ τ_in ℓ_pl v_in_llbc hv_in hnb hp =>
      exact projResShrCore_iff_rawShrTokBag_concreteProjShr (allowAdt := allowAdt) (γt := γt) (r := r)
        (.mut hnb hp) (by simpa [Ty.flatMut] using hnb) hsm
    | @mutProj ρ τ_in ℓ_pl v_in_llbc hv_in hbor hshape_in hsym_in =>
      dsimp only [llbcShrLeaves] at hsm
      rw [ProjResShrCore_refMut]
      dsimp only [adtShrSlotsAt]
      have htm_in := TyMatchesLLBCDag.of_symTyMatchesOwn hsym_in hshape_in
      cases hhr : τ_in.hasRef
      · simp only [hhr, Bool.false_eq_true, ↓reduceIte, ShrTokMatch.nil_iff] at hsm ⊢
        subst hsm
        dsimp only [List.map, shrTokAt, List.filter, rawShrTokBag, concreteProjShr]
        cases allowAdt
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact BI.sep_emp.symm
        · simp only [↓reduceIte]; exact sep_true_iff_dag _ |>.symm
      · simp only [hhr, ↓reduceIte] at hsm ⊢
        have ih_in := projResShrCore_iff_rawShrTokBag_concreteProjShr_dag_aux
          (GF := GF) (γt := γt) (r := r) (allowAdt := Bool.false) htm_in hshape_in hsm
        simp only [Bool.false_eq_true, ↓reduceIte] at ih_in
        cases allowAdt
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih_in
        · simp only [↓reduceIte, concreteProjShr]
          exact ih_in.trans (BI.sep_emp.trans (sep_true_iff_dag _).symm)
    | @adt s s_llbc mv ownAux vs hbor heq hmv hlen =>
      exact projResShrCore_iff_rawShrTokBag_concreteProjShr (allowAdt := allowAdt) (γt := γt) (r := r)
        (.adt hbor heq hmv hlen) hshape hsm
    | @shr ρ₀ τ₀ ℓ_pl hv₀ hnb =>
      exact projResShrCore_iff_rawShrTokBag_concreteProjShr (allowAdt := allowAdt) (γt := γt) (r := r)
        (.shr hnb) hshape hsm
    | @shrProj ρ₀ τ₀ ℓ_pl hv₀ hbor hflat_in ht =>
      exact projResShrCore_iff_rawShrTokBag_concreteProjShr (allowAdt := allowAdt) (γt := γt) (r := r)
        (.shrProj hbor hflat_in ht) hshape hsm
termination_by _ τ => sizeOf τ

theorem projResShr_iff_rawShrTokBag_concreteProjShr_of_nestedMutShapeOk
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {r : RegionVar}
    {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (htm : TyMatchesLLBCDag τ v_llbc hv) (hshape : τ.nestedMutShapeOk = Bool.true)
    (hsm : ShrTokMatch xs (llbcShrLeavesDag τ v_llbc hv)) :
    ProjResShr (GF := GF) γt [r] (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) τ v_llbc ⊣⊢
      rawShrTokBag γt (shrTokAt r xs) ∗ concreteProjShr γt r (adtShrSlotsAt r τ v_llbc) := by
  rw [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm
  simpa using projResShrCore_iff_rawShrTokBag_concreteProjShr_dag_aux
    (allowAdt := Bool.true) (γt := γt) (r := r) htm hshape hsm

theorem SymTyMatchesShr.to_tyMatchesLLBCDag_of_canUnfoldShared {τ : Ty} {u : LLBC.Val} {hv : DataVal}
    (hunf : τ.canUnfoldShared = Bool.true) (h : SymTyMatchesShr τ u hv) :
    TyMatchesLLBCDag τ u hv := by
  induction h with
  | bool b => exact .plain rfl (.bool b)
  | int n => exact .plain rfl (.int n)
  | unit => exact .plain rfl .unit
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    exact .pair (ih₀ hunf.1) (ih₁ hunf.2)
  | @ref _ τ' _ _ ht =>
    by_cases htb : τ'.hasBorrows = Bool.true
    · exact .shrProj htb (Ty.canUnfoldShared_flatMut hunf) ht
    · exact .shr (Bool.eq_false_iff.mpr htb)
  | _ => simp [Ty.canUnfoldShared] at hunf

private theorem directMutDataTysAt_eq_nil_of_hasBorrows_false {r : RegionVar} :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.directMutDataTysAt r = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .adt _, _ | .sum _ _, _ => rfl
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h
  | .pair _ _, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.directMutDataTysAt,
      directMutDataTysAt_eq_nil_of_hasBorrows_false h.1,
      directMutDataTysAt_eq_nil_of_hasBorrows_false h.2]

private theorem nestedMutInnerDataTysAtDag_eq_nil_of_hasBorrows_false {r : RegionVar} :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.nestedMutInnerDataTysAtDag r = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .adt _, _ | .sum _ _, _ => rfl
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h
  | .pair _ _, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.nestedMutInnerDataTysAtDag,
      nestedMutInnerDataTysAtDag_eq_nil_of_hasBorrows_false h.1,
      nestedMutInnerDataTysAtDag_eq_nil_of_hasBorrows_false h.2]

theorem TyMatchesLLBCDag.llbcLoansAt_map_eraseTyData {r : RegionVar}
    {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBCDag τ v_llbc hv) :
    (llbcLoansAt r τ v_llbc).map (fun p => eraseTyData p.2) = τ.directMutDataTysAt r := by
  induction htm with
  | @plain τ₀ v₀ _ hnb _ =>
    have h1 : llbcLoansAt r τ₀ v₀ = [] := by
      clear ‹OwnPlainValTy _ _ _›
      induction τ₀ generalizing v₀ with
      | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | sum _ _ => cases v₀ <;> rfl
      | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at hnb
      | pair _ _ ih₀ ih₁ =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        cases v₀ with
        | pair a b => simp [llbcLoansAt, ih₀ hnb.1, ih₁ hnb.2]
        | _ => rfl
    rw [h1, directMutDataTysAt_eq_nil_of_hasBorrows_false hnb, List.map_nil]
  | pair _ _ ih₀ ih₁ =>
    simp [llbcLoansAt, Ty.directMutDataTysAt, List.map_append, ih₀, ih₁]
  | @«mut» ρ₀ τ₀ _ _ _ _ _ | @mutProj ρ₀ τ₀ _ _ _ _ _ _ =>
    by_cases hr : ρ₀ == r <;> simp [llbcLoansAt, Ty.directMutDataTysAt, hr]
  | shr _ | shrProj _ _ _ | left _ _ _ | right _ _ _ | adt _ _ _ _ => rfl

theorem TyMatchesLLBCDag.llbcDagParamMutSlotsAt_map_giveBackDataTy {r : RegionVar}
    {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBCDag τ v_llbc hv) :
    (llbcDagParamMutSlotsAt r τ v_llbc).map (fun p => giveBackDataTyDag [r] p.1) =
      τ.nestedMutInnerDataTysAtDag r := by
  induction htm with
  | @plain τ₀ v₀ _ hnb _ =>
    have h1 : llbcDagParamMutSlotsAt r τ₀ v₀ = [] := by
      clear ‹OwnPlainValTy _ _ _›
      induction τ₀ generalizing v₀ with
      | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | sum _ _ | ref _ _ => cases v₀ <;> rfl
      | refMut _ _ => simp [Ty.hasBorrows] at hnb
      | pair _ _ ih₀ ih₁ =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        cases v₀ with
        | pair a b => simp [llbcDagParamMutSlotsAt, ih₀ hnb.1, ih₁ hnb.2]
        | _ => rfl
    rw [h1, nestedMutInnerDataTysAtDag_eq_nil_of_hasBorrows_false hnb, List.map_nil]
  | pair _ _ ih₀ ih₁ =>
    simp [llbcDagParamMutSlotsAt, Ty.nestedMutInnerDataTysAtDag, List.map_append, ih₀, ih₁]
  | «mut» hnb _ =>
    simp [llbcDagParamMutSlotsAt, Ty.nestedMutInnerDataTysAtDag, hnb]
  | @mutProj ρ' τ_in _ _ _ hbor hshape _ =>
    dsimp only [llbcDagParamMutSlotsAt, Ty.nestedMutInnerDataTysAtDag]
    by_cases hc : (ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r) = Bool.true
    · simp only [hc, ↓reduceIte]
      cases hgb : giveBackDataTyDag? [r] τ_in <;> simp [hgb, giveBackDataTyDag]
    · have hcf : (ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r) = Bool.false :=
        Bool.eq_false_iff.mpr hc
      simp [hcf]
  | shr _ | shrProj _ _ _ | left _ _ _ | right _ _ _ | adt _ _ _ _ => rfl

end DagTypeMatching

end LeanDev.LLBCSharp.IrisWP
