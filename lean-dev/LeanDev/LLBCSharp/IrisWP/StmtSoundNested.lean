import LeanDev.LLBCSharp.IrisWP.OwnStateNested
import LeanDev.LLBCSharp.IrisWP.StmtSoundProj
import LeanDev.LLBCSharp.IrisWP.StmtSoundDagContract
import LeanDev.LLBCSharp.IrisWP.EvalAssignSound
import LeanDev.LLBCSharp.IrisWP.PureCallSpecFacts
import LeanDev.LLBCSharp.IrisWP.ITreeSemRules
import LeanDev.LLBCSharp.StateWF.NestedWF

/-!
# Stage 1b Nested Call-Boundary Contract & `callSymbolic` Soundness (`StmtSoundNested`)

Companion module to `StmtSound` / `StmtSoundProj` implementing the Stage 1b Amendment E
nested call-boundary contract (`ConcreteAbsInterpOuterNestedG`, `ConcreteAbsInterpPipeG`,
`ConcreteAbsInterpMainNestedG`, `funSpecPreNested`, `funSpecPostNested`, `ProgFnSpecsNested`)
and `callSymbolic` soundness for `InstSig.mkNested` (plus `InstSig.mk` lifting) over
`OwnStateNested`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Nested Signature Well-Shapedness, Extractors, & Call-Boundary Contract -/

section NestedContract

/-- Default backward closure bound for calls without mutable borrows in their signature. -/
def unitBackITreeNested {Eff : LeanDev.ITree.Effect} : BackClosure Eff := fun _ => .ret []

/-- Stage 1b shared-reference leaves `(ρ, ℓ_pl, τ, hv)` matching `TyMatchesLLBC`, descending into
    nested `&^ρ' mut τ_in` (`τ_in.hasBorrows ∧ τ_in.flatMut`) via `symShrLeaves`. -/
def llbcShrLeavesNested : LLBCSharp.Ty → LLBC.Val → DataVal →
    List (RegionVar × LLBC.Loan × LLBCSharp.Ty × DataVal)
  | .pair τ₀ τ₁, .pair v₀ v₁, .pair hv₀ hv₁ =>
      llbcShrLeavesNested τ₀ v₀ hv₀ ++ llbcShrLeavesNested τ₁ v₁ hv₁
  | .sum τ₀ _, .left v₀ _, .inl hv₀ => llbcShrLeavesNested τ₀ v₀ hv₀
  | .sum _ τ₁, .right v₁ _, .inr hv₁ => llbcShrLeavesNested τ₁ v₁ hv₁
  | .ref ρ τ, .borrowShr ℓ_pl, hv => [(ρ, ℓ_pl, τ, hv)]
  | .refMut _ τ_in, .borrowMut _ v_in, hv =>
      if τ_in.hasBorrows && τ_in.flatMut then llbcShrLeaves τ_in v_in hv else []
  | _, _, _ => []

/-- Direct mutable-borrow output slots at `r`. -/
def llbcBorrowsOutAtNested (r : RegionVar) :
    LLBCSharp.Ty → LLBC.Val → List (LLBC.Loan × LLBCSharp.Ty)
  | .pair τ₀ τ₁, .pair v₀ v₁ =>
      llbcBorrowsOutAtNested r τ₀ v₀ ++ llbcBorrowsOutAtNested r τ₁ v₁
  | .refMut ρ' τ, .borrowMut ℓ_pl _ =>
      if ρ' == r then [(ℓ_pl, τ)] else []
  | _, _ => []

/-- List variant of `llbcBorrowsOutAtNested`. -/
def llbcBorrowsOutListAtNested (r : RegionVar) :
    List (Var × LLBCSharp.Ty) → List LLBC.Val → List (LLBC.Loan × LLBCSharp.Ty)
  | (_, τ) :: ps, v :: vs =>
      llbcBorrowsOutAtNested r τ v ++ llbcBorrowsOutListAtNested r ps vs
  | _, _ => []

/-- Extract nested inner concrete mutable-borrow slots `(τ_in, v_in_llbc)` inside `&^ρ' mut τ_in`
    at inner region `r` (`ρ' ≠ r`, `τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r`)
    when `giveBackDataTy? [r] τ_in` is `some _`. -/
def llbcNestedParamMutSlotsAt (r : RegionVar) :
    LLBCSharp.Ty → LLBC.Val → List (LLBCSharp.Ty × LLBC.Val)
  | .pair τ₀ τ₁, .pair v₀ v₁ =>
      llbcNestedParamMutSlotsAt r τ₀ v₀ ++ llbcNestedParamMutSlotsAt r τ₁ v₁
  | .refMut ρ' τ_in, .borrowMut _ v_in_llbc =>
      if ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r then
        if (giveBackDataTy? [r] τ_in).isSome then [(τ_in, v_in_llbc)] else []
      else []
  | _, _ => []

/-- Extract nested inner `.adt` shared projector slots inside `&^ρ' mut τ_in` at inner region `r`. -/
def llbcNestedAdtShrSlotsAt (r : RegionVar) :
    LLBCSharp.Ty → LLBC.Val → List (LLBCSharp.Ty × LLBC.Val)
  | .pair τ₀ τ₁, .pair v₀ v₁ =>
      llbcNestedAdtShrSlotsAt r τ₀ v₀ ++ llbcNestedAdtShrSlotsAt r τ₁ v₁
  | .refMut ρ' τ_in, .borrowMut _ v_in_llbc =>
      if ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r then
        adtShrSlotsAt r τ_in v_in_llbc
      else []
  | _, _ => []

/-- Extract pending projector loan slots `(ℓ_pl, τ_in)` for `pipe_r` from a parameter `(τ, v_llbc)`. -/
def llbcNestedPendingLoansAt (r : RegionVar) :
    LLBCSharp.Ty → LLBC.Val → List (LLBC.Loan × LLBCSharp.Ty)
  | .pair τ₀ τ₁, .pair v₀ v₁ =>
      llbcNestedPendingLoansAt r τ₀ v₀ ++ llbcNestedPendingLoansAt r τ₁ v₁
  | .refMut ρ' τ_in, .borrowMut ℓ_pl _ =>
      if ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r then
        [(ℓ_pl, τ_in)]
      else []
  | _, _ => []

/-- List variant of `llbcNestedPendingLoansAt`. -/
def llbcNestedPendingLoansListAt (r : RegionVar) :
    List (Var × LLBCSharp.Ty) → List LLBC.Val → List (LLBC.Loan × LLBCSharp.Ty)
  | (_, τ) :: ps, v :: vs =>
      llbcNestedPendingLoansAt r τ v ++ llbcNestedPendingLoansListAt r ps vs
  | _, _ => []

/-- Extract pending projector borrow slots `(ℓ_pl, τ_in)` for `pipe_r` from `(retTy, v_ret_llbc)`. -/
abbrev llbcNestedPendingBorrowsAt := llbcNestedPendingLoansAt

/-- Extract nested mutable projector input slots `(τ_in, v_in_llbc)` for inner `main_r` from `(retTy, v_ret_llbc)`. -/
abbrev llbcNestedRetMutProjSlotsAt := llbcNestedParamMutSlotsAt

/-- Ordered list of `(pipe_r, main_r)` / `[main_r]` backward closures paired with `regions`. -/
def pairRegionsWithNestedBacks {Eff : LeanDev.ITree.Effect}
    (regions nestedInner : List RegionVar) (backs : List (BackClosure Eff)) :
    List (RegionVar × Bool × List (BackClosure Eff)) :=
  match regions with
  | [] => []
  | r :: rs =>
      if nestedInner.contains r then
        match backs with
        | b_pipe :: b_main :: rest => (r, Bool.true, [b_pipe, b_main]) :: pairRegionsWithNestedBacks rs nestedInner rest
        | _ => []
      else
        match backs with
        | b_main :: rest => (r, Bool.false, [b_main]) :: pairRegionsWithNestedBacks rs nestedInner rest
        | _ => []

/-- Default `NestedResCtx` carrying only concrete `resBor` and `resLoan` predicates. -/
def mkConcreteResCtx {GF : BundledGFunctors}
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF) : NestedResCtx GF where
  resBor := resBor
  resLoan := resLoan

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-- Concrete nested mutable-borrow outputs for outer `main_{ρ'}`, matching
    `absMutBorrowOutputsNested` 1-to-1 (`isNestedMutSlot` emits `resBor`). -/
def concreteAbsMutOutputsNested (γt : LLBC.ThreadId)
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
          concreteAbsMutOutputsNested γt resBor rest hvs)
      else
        iprop((∃ (v_out_llbc : LLBC.Val),
          (ℓ_pl ↦mut[γt] v_out_llbc) ∗ ⌜OwnPlainValTy τ v_out_llbc hv⌝) ∗
          concreteAbsMutOutputsNested γt resBor rest hvs)
  | _, _ => iprop(False)

/-- Concrete shared-only pending projector inputs for `pipe_r`. -/
def concretePendingProjShrInputs (γt : LLBC.ThreadId)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF) (r : RegionVar) :
    List (LLBC.Loan × LLBCSharp.Ty) → IProp GF
  | [] => iprop(emp)
  | (ℓ_pl, τ) :: rest =>
      iprop(pendingProjLoanShrAtom γt (mkConcreteResCtx resBor (fun _ _ _ _ => iprop(emp))) ℓ_pl τ [r] ∗
        concretePendingProjShrInputs γt resBor r rest)

/-- Concrete shared-only pending projector output shifts for `pipe_r`. -/
def concretePendingProjShrOutputs (γt : LLBC.ThreadId) (E : CoPset)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF) (r : RegionVar) :
    List (LLBC.Loan × LLBCSharp.Ty) → IProp GF
  | [] => iprop(emp)
  | (ℓ_pl, τ) :: rest =>
      iprop(pendingProjBorrowShrAtom γt E (mkConcreteResCtx (fun _ _ _ => iprop(emp)) resLoan) ℓ_pl τ [r] ∗
        concretePendingProjShrOutputs γt E resLoan r rest)

/-- Concrete pending projector inputs for `pipe_r` aligned with `pendingLoansIn` and `hvs`. -/
def concretePendingProjInputs (γt : LLBC.ThreadId)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF) (r : RegionVar) :
    List (LLBC.Loan × LLBCSharp.Ty) → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | (ℓ_pl, τ) :: rest, hvs =>
      match giveBackDataTy? [r] τ with
      | some _ =>
          match hvs with
          | hv :: hvs' =>
              iprop(pendingProjLoanAtom γt (mkConcreteResCtx resBor (fun _ _ _ _ => iprop(emp))) ℓ_pl τ [r] hv ∗
                concretePendingProjInputs γt resBor r rest hvs')
          | [] => iprop(False)
      | none =>
          iprop(pendingProjLoanShrAtom γt (mkConcreteResCtx resBor (fun _ _ _ _ => iprop(emp))) ℓ_pl τ [r] ∗
            concretePendingProjInputs γt resBor r rest hvs)
  | [], _ :: _ => iprop(False)

/-- Concrete pending projector output shifts for `pipe_r` aligned with `childHVs`, `pendingBorrowsOut`, and `retHVs`. -/
def concretePendingProjOutputs (γt : LLBC.ThreadId) (E : CoPset)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF) (r : RegionVar) :
    List DataVal → List (LLBC.Loan × LLBCSharp.Ty) → List DataVal → IProp GF
  | [], [], [] => iprop(emp)
  | childHVs, (ℓ_pl, τ) :: rest, retHVs =>
      match giveBackDataTy? [r] τ with
      | some _ =>
          match childHVs, retHVs with
          | hv_in :: childHVs', hv_ret :: retHVs' =>
              iprop(pendingProjBorrowAtom γt E (mkConcreteResCtx (fun _ _ _ => iprop(emp)) resLoan) ℓ_pl τ [r] hv_in hv_ret ∗
                concretePendingProjOutputs γt E resLoan r childHVs' rest retHVs')
          | _, _ => iprop(False)
      | none =>
          iprop(pendingProjBorrowShrAtom γt E (mkConcreteResCtx (fun _ _ _ => iprop(emp)) resLoan) ℓ_pl τ [r] ∗
            concretePendingProjOutputs γt E resLoan r childHVs rest retHVs)
  | _, _, _ => iprop(False)

/-- Stage 1b concrete call-boundary interpretation for an **outer (non-inner)** region `r`:
    matches `main_{ρ'}` (`vals = (A_in r).1 ++ (A_out r).1`, `waitsOn = []`), producing
    `resBor` on nested borrows out, `resLoan` on nested loans in, and `outerChildEdge r ρ_in childVals`
    for each waiting inner region `ρ_in ∈ waitingInners`. -/
def ConcreteAbsInterpOuterNestedG (γt : LLBC.ThreadId) (E : CoPset)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
    (r : RegionVar) (waitingInners : List RegionVar)
    (loansIn : List (LLBC.Loan × LLBCSharp.Ty))
    (projMutIn projShrIn : List (LLBCSharp.Ty × LLBC.Val))
    (borrowsOut : List (LLBC.Loan × LLBCSharp.Ty))
    (projMutOut projShrOut : List (LLBCSharp.Ty × LLBC.Val))
    (shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val))
    (childTysLen : Nat)
    (v_back : BackClosure Eff) (pureShr : Bool) : IProp GF :=
  iprop(
    ((⌜pureShr = Bool.true⌝ -∗
      rawShrTokBag γt shrIn -∗
      concreteProjShr γt r projShrIn ={E}=∗
        rawShrTokBag γt shrOut ∗
        concreteProjShr γt r projShrOut ∗
        ([∗list] ρ_in ∈ waitingInners, outerChildEdgeShr r ρ_in)) ∧
     (∀ (loanHVs : List DataVal) (nestedIns : List (LLBC.Val × ShrList))
        (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : List DataVal → IProp GF),
      ⌜loanHVs.length = loansIn.length + projMutIn.length⌝ -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (v_back loanHVs) Ψ -∗
      absMutLoanInputsNested γt id loansIn (loanHVs.take loansIn.length) nestedIns -∗
      concreteProjMut γt r projMutIn (loanHVs.drop loansIn.length) -∗
      rawShrTokBag γt shrIn -∗
      concreteProjShr γt r projShrIn ={E}=∗
        ∃ retAllHVs : List DataVal,
          ⌜retAllHVs.length = (borrowsOut.length + projMutOut.length) + childTysLen⌝ ∗
          Ψ retAllHVs ∗
          concreteAbsMutOutputsNested γt resBor borrowsOut
            ((retAllHVs.take (borrowsOut.length + projMutOut.length)).take borrowsOut.length) ∗
          concreteProjMut γt r projMutOut
            ((retAllHVs.take (borrowsOut.length + projMutOut.length)).drop borrowsOut.length) ∗
          absNestedLoanResiduals (mkConcreteResCtx resBor resLoan)
            loansIn (loanHVs.take loansIn.length) nestedIns ∗
          ([∗list] ρ_in ∈ waitingInners,
            outerChildEdge r ρ_in (retAllHVs.drop (borrowsOut.length + projMutOut.length))) ∗
          ([∗list] ρ_in ∈ waitingInners, outerChildEdgeShr r ρ_in) ∗
          rawShrTokBag γt shrOut ∗
          concreteProjShr γt r projShrOut)))

/-- Stage 1b concrete call-boundary interpretation for an **inner pipe** region `pipe_r`:
    consumes `pendingLoansIn` (`resBor` + `ProjResShr` + `ProjResMut`) and `outerChildEdge ρ' r`,
    and produces `pendingBorrowsOut` (`pendingProjBorrowAtom`) plus `remAbs r`. -/
def ConcreteAbsInterpPipeG (γt : LLBC.ThreadId) (E : CoPset)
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
  let nPendIn := (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length
  let nChild := (outerParents.map Prod.snd).sum
  let nPendOut := (pendingBorrowsOut.filterMap fun p => giveBackDataTy? [r] p.2).length
  iprop(
    ((⌜pureShr = Bool.true⌝ -∗
      concretePendingProjShrInputs γt resBor r pendingLoansIn -∗
      ([∗list] p ∈ outerParents, outerChildEdgeShr p.1 r) ={E}=∗
        concretePendingProjShrOutputs γt E resLoan r pendingBorrowsOut ∗
        remAbsShr r) ∧
     (∀ (pipeIns : List DataVal) (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : List DataVal → IProp GF),
      ⌜pipeIns.length = nPendIn + nChild⌝ -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (v_back pipeIns) Ψ -∗
      concretePendingProjInputs γt resBor r pendingLoansIn (pipeIns.take nPendIn) -∗
      concreteChildEdgesIn outerChildEdge r outerParents (pipeIns.drop nPendIn) -∗
      ([∗list] p ∈ outerParents, outerChildEdgeShr p.1 r) ={E}=∗
        ∃ pipeOuts : List DataVal,
          ⌜pipeOuts.length = nPendOut + remTysLen⌝ ∗
          Ψ pipeOuts ∗
          concretePendingProjOutputs γt E resLoan r
            (pipeIns.drop nPendIn) pendingBorrowsOut (pipeOuts.take nPendOut) ∗
          remAbs r (pipeOuts.drop nPendOut) ∗
          remAbsShr r)))

/-- Stage 1b concrete call-boundary interpretation for an **inner main** region `main_r`:
    receives direct loans + direct/nested `projLoans` + `remAbs r` from `pipe_r`, and produces
    direct + nested borrow outputs + direct/nested `projBorrows` outputs. -/
def ConcreteAbsInterpMainNestedG (γt : LLBC.ThreadId) (E : CoPset)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (r : RegionVar)
    (loansIn : List (LLBC.Loan × LLBCSharp.Ty))
    (projMutIn projShrIn : List (LLBCSharp.Ty × LLBC.Val))
    (remTysLen : Nat)
    (borrowsOut : List (LLBC.Loan × LLBCSharp.Ty))
    (projMutOut projShrOut : List (LLBCSharp.Ty × LLBC.Val))
    (shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val))
    (v_back : BackClosure Eff) (pureShr : Bool) : IProp GF :=
  let nInSlots := loansIn.length + projMutIn.length
  iprop(
    ((⌜pureShr = Bool.true⌝ -∗
      rawShrTokBag γt shrIn -∗
      concreteProjShr γt r projShrIn -∗
      remAbsShr r ={E}=∗
        rawShrTokBag γt shrOut ∗
        concreteProjShr γt r projShrOut) ∧
     (∀ (mainIns : List DataVal) (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : List DataVal → IProp GF),
      ⌜mainIns.length = nInSlots + remTysLen⌝ -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (v_back mainIns) Ψ -∗
      absMutLoanInputs γt id loansIn (mainIns.take loansIn.length) -∗
      concreteProjMut γt r projMutIn ((mainIns.take nInSlots).drop loansIn.length) -∗
      remAbs r (mainIns.drop nInSlots) -∗
      remAbsShr r -∗
      rawShrTokBag γt shrIn -∗
      concreteProjShr γt r projShrIn ={E}=∗
        ∃ mainOuts : List DataVal,
          ⌜mainOuts.length = borrowsOut.length + projMutOut.length⌝ ∗
          Ψ mainOuts ∗
          concreteAbsMutOutputs γt borrowsOut (mainOuts.take borrowsOut.length) ∗
          concreteProjMut γt r projMutOut (mainOuts.drop borrowsOut.length) ∗
          rawShrTokBag γt shrOut ∗
          concreteProjShr γt r projShrOut)))

/-- Unified Stage 1a/1b function specification index in `prog`. -/
structure FunSpecIdxNested {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} (prog : Prog) : Type where
  fnName : FunName
  fd : FunDecl
  hfd : prog.findFun? fnName = some fd
  arg_pls : List PL.PLVal
  arg_llbcs : List LLBC.Val
  arg_hvs : List DataVal
  shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
  hlen_pls : arg_pls.length = fd.params.length
  Φ_fail : LeanDev.ITree.Iris.FailPost GF
  Ψ_itree : FnOutcome Eff → IProp GF

def funSpecFnNested {prog : Prog} (i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog) :
    FunName :=
  i.fnName

def funSpecArgsNested {prog : Prog} (i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog) :
    List PL.PLVal :=
  i.arg_pls

/-- Unified Stage 1a/1b/2b precondition for `FunSpecIdxNested`:
    dispatches 3-way on `i.fd.isStage1aFlatSig` (Stage 1a `llbcShrLeaves`),
    `i.fd.isStage1bNested2Sig` (Stage 1b `llbcShrLeavesNested` + `wellShapedNested2Sig`),
    and general DAG (`llbcShrLeavesDag` + `wellShapedDagSig`). -/
def funSpecPreNested (γt : LLBC.ThreadId) (E : CoPset) {prog : Prog} (fnEnv : FnEnv Eff)
    (i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog) : IProp GF :=
  let paramTys := i.fd.params.map Prod.snd
  let leavesFn :=
    if i.fd.isStage1aFlatSig then llbcShrLeaves
    else if i.fd.isStage1bNested2Sig then llbcShrLeavesNested
    else llbcShrLeavesDag
  let wfCond : Prop :=
    if i.fd.isStage1aFlatSig then True
    else if i.fd.isStage1bNested2Sig then
      wellShapedNested2Sig i.fd.regions paramTys i.fd.retTy = Bool.true
    else
      wellShapedDagSig i.fd.regions paramTys i.fd.retTy i.fd.outlives = Bool.true
  let tmFn : LLBCSharp.Ty → LLBC.Val → DataVal → Prop :=
    if i.fd.isStage1aFlatSig then TyMatchesLLBC
    else if i.fd.isStage1bNested2Sig then TyMatchesLLBC
    else TyMatchesLLBCDag
  iprop(∃ (f_sem : FnSem Eff),
    ⌜fnEnv i.fnName = some f_sem ∧
      i.arg_llbcs.length = i.fd.params.length ∧ i.arg_hvs.length = i.fd.params.length ∧
      wfCond ∧
      List.Forall₂ (fun p v_hv => tmFn p.2 v_hv.1 v_hv.2)
        i.fd.params (i.arg_llbcs.zip i.arg_hvs) ∧
      ShrTokMatch i.shrArgs ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
        fun q => leavesFn q.1.2 q.2.1 q.2.2)⌝ ∗
    ([∗list] p ∈ i.arg_pls.zip i.arg_llbcs,
      ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt p.2 p.1) ∗
    rawShrTokBag γt (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
    ▷ LeanDev.ITree.Iris.wpMWithFail E i.Φ_fail (f_sem i.arg_hvs) i.Ψ_itree)

/-- Unified Stage 1a/1b/2b postcondition for `FunSpecIdxNested`:
    - Branch 1 (`isStage1aFlatSig`): Stage 1a `ConcreteAbsInterpProjG`/`ConcreteAbsInterpG`;
    - Branch 2 (`isStage1bNested2Sig`): Stage 1b depth-2 nested (`ConcreteAbsInterpPipeG`,
      `ConcreteAbsInterpMainNestedG`, `ConcreteAbsInterpOuterNestedG`) with `hresLoan_dup`;
    - Branch 3 (`else` — general DAG): `ConcreteAbsInterpDagPipeG` + `ConcreteAbsInterpDagMainG`
      over `pairRegionsWithDagBacks` with `outlEdge`/`outlEdgeShr` and `hresLoan_dup`. -/
def funSpecPostNested (γt : LLBC.ThreadId) (E : CoPset) {prog : Prog}
    (i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog) :
    PL.Iris.RtVal → IProp GF
  | .val vs_ret =>
    let paramTys := i.fd.params.map Prod.snd
    let hasMut := i.fd.hasNonStaticMutSignature
    if i.fd.isStage1aFlatSig then
      iprop(∃ (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
          (backHVs : List (BackClosure Eff))
          (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
        ⌜vs_ret.length = i.fd.retTy.sizeof ∧ v_ret_llbc.isLLBC = Bool.true ∧
          v_ret_llbc.hasOuterLoan = Bool.false ∧
          v_ret_llbc.sizeof = i.fd.retTy.sizeof ∧ TyMatchesLLBC i.fd.retTy v_ret_llbc hv_ret ∧
          backHVs.length = (if hasMut then i.fd.regions.length else 0) ∧
          ShrTokMatch shrRets (llbcShrLeaves i.fd.retTy v_ret_llbc hv_ret)⌝ ∗
        LLBC.Iris.ownVal γt v_ret_llbc vs_ret ∗
        rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
        (|={E}=> i.Ψ_itree (.inl (hv_ret, if hasMut then backHVs else []))) ∗
        ([∗list] p ∈ i.fd.regions.zip (if hasMut then backHVs else i.fd.regions.map fun _ => unitBackITreeNested),
          if i.fd.hasProjSig then
            ConcreteAbsInterpProjG γt E p.1
              (llbcLoansAt p.1 i.fd.retTy v_ret_llbc)
              (llbcMutProjSlotsAt p.1 i.fd.retTy v_ret_llbc)
              (adtShrSlotsAt p.1 i.fd.retTy v_ret_llbc)
              (llbcBorrowsOutListAt p.1 i.fd.params i.arg_llbcs)
              ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
              ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
              (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)
          else
            ConcreteAbsInterpG γt E
              (llbcLoansAt p.1 i.fd.retTy v_ret_llbc)
              ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
              (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)))
    else if i.fd.isStage1bNested2Sig then
      let nestedInner := nestedInnerRegionsOf i.fd.regions paramTys i.fd.retTy
      let outerOf := outerRegionsOfInnerTys paramTys i.fd.retTy
      iprop(∃ (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
          (backHVs : List (BackClosure Eff))
          (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
          (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
          (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
          (remAbs : RegionVar → List DataVal → IProp GF)
          (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
          (remAbsShr : RegionVar → IProp GF)
          (outerChildEdgeShr : RegionVar → RegionVar → IProp GF),
        ⌜vs_ret.length = i.fd.retTy.sizeof ∧ v_ret_llbc.isLLBC = Bool.true ∧
          v_ret_llbc.hasOuterLoan = Bool.false ∧
          v_ret_llbc.sizeof = i.fd.retTy.sizeof ∧ TyMatchesLLBC i.fd.retTy v_ret_llbc hv_ret ∧
          backHVs.length = (if hasMut then i.fd.regions.length + nestedInner.length else 0) ∧
          ShrTokMatch shrRets (llbcShrLeavesNested i.fd.retTy v_ret_llbc hv_ret) ∧
          (∀ ℓ v shr hv₁ hv₂, resLoan ℓ v shr hv₁ ⊢ resLoan ℓ v shr hv₂) ∧
          (∀ ℓ v shr, resBor ℓ v shr ⊢ resBor ℓ v shr ∗ resBor ℓ v shr) ∧
          (∀ ℓ v shr hv, resLoan ℓ v shr hv ⊢ resLoan ℓ v shr hv ∗ resLoan ℓ v shr hv)⌝ ∗
        LLBC.Iris.ownVal γt v_ret_llbc vs_ret ∗
        rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
        (|={E}=> i.Ψ_itree (.inl (hv_ret, if hasMut then backHVs else []))) ∗
        ([∗list] entry ∈ pairRegionsWithNestedBacks i.fd.regions nestedInner
            (if hasMut then backHVs else
              i.fd.regions.flatMap fun r =>
                if nestedInner.contains r then [unitBackITreeNested, unitBackITreeNested]
                else [unitBackITreeNested]),
          let r := entry.1
          if entry.2.1 then
            match entry.2.2 with
            | [b_pipe, b_main] =>
                let outerParents := ((outerOf r).filter (fun ρ' => i.fd.regions.contains ρ')).map
                  (fun ρ' => (ρ', (i.fd.outerChildDataTysAt ρ').length))
                iprop(ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge
                  remAbsShr outerChildEdgeShr r
                  (llbcNestedPendingLoansListAt r i.fd.params i.arg_llbcs)
                  outerParents
                  (llbcNestedPendingBorrowsAt r i.fd.retTy v_ret_llbc)
                  (i.fd.remSlotTysFor r).length
                  b_pipe (!i.fd.emitBack && !hasMut) ∗
                ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r
                  (llbcLoansAt r i.fd.retTy v_ret_llbc)
                  (llbcMutProjSlotsAt r i.fd.retTy v_ret_llbc ++
                    llbcNestedRetMutProjSlotsAt r i.fd.retTy v_ret_llbc)
                  (adtShrSlotsAt r i.fd.retTy v_ret_llbc ++
                    llbcNestedAdtShrSlotsAt r i.fd.retTy v_ret_llbc)
                  (i.fd.remSlotTysFor r).length
                  (llbcBorrowsOutListAtNested r i.fd.params i.arg_llbcs)
                  (((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                    ((i.fd.params.zip i.arg_llbcs).flatMap fun q =>
                      llbcNestedParamMutSlotsAt r q.1.2 q.2))
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++
                    llbcNestedAdtShrSlotsAt r q.1.2 q.2)
                  (shrTokAt r shrRets) (shrTokAt r i.shrArgs)
                  b_main (!i.fd.emitBack && !hasMut))
            | _ => iprop(False)
          else
            match entry.2.2 with
            | [b_main] =>
                let waitingInners := nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)
                ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
                  (llbcLoansAt r i.fd.retTy v_ret_llbc)
                  (llbcMutProjSlotsAt r i.fd.retTy v_ret_llbc)
                  (adtShrSlotsAt r i.fd.retTy v_ret_llbc)
                  (llbcBorrowsOutListAtNested r i.fd.params i.arg_llbcs)
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
                  (shrTokAt r shrRets) (shrTokAt r i.shrArgs)
                  (i.fd.outerChildDataTysAt r).length
                  b_main (!i.fd.emitBack && !hasMut)
            | _ => iprop(False)))
    else
      let nestedInnerDag := nestedInnerRegionsDagOf i.fd.regions paramTys i.fd.retTy
      let outerOfDag := outerRegionsOfInnerDagTys paramTys i.fd.retTy
      let outlChildren := outlivesChildrenFor i.fd.regions nestedInnerDag outerOfDag i.fd.outlives
      iprop(∃ (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
          (backHVs : List (BackClosure Eff))
          (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
          (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
          (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
          (remAbs : RegionVar → List DataVal → IProp GF)
          (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
          (outlEdge : RegionVar → RegionVar → List DataVal → IProp GF)
          (remAbsShr : RegionVar → IProp GF)
          (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
          (outlEdgeShr : RegionVar → RegionVar → IProp GF),
        ⌜vs_ret.length = i.fd.retTy.sizeof ∧ v_ret_llbc.isLLBC = Bool.true ∧
          v_ret_llbc.hasOuterLoan = Bool.false ∧
          v_ret_llbc.sizeof = i.fd.retTy.sizeof ∧ TyMatchesLLBCDag i.fd.retTy v_ret_llbc hv_ret ∧
          backHVs.length = (if hasMut then i.fd.regions.length + nestedInnerDag.length else 0) ∧
          ShrTokMatch shrRets (llbcShrLeavesDag i.fd.retTy v_ret_llbc hv_ret) ∧
          (∀ ℓ v shr hv₁ hv₂, resLoan ℓ v shr hv₁ ⊢ resLoan ℓ v shr hv₂) ∧
          (∀ ℓ v shr, resBor ℓ v shr ⊢ resBor ℓ v shr ∗ resBor ℓ v shr) ∧
          (∀ ℓ v shr hv, resLoan ℓ v shr hv ⊢ resLoan ℓ v shr hv ∗ resLoan ℓ v shr hv)⌝ ∗
        LLBC.Iris.ownVal γt v_ret_llbc vs_ret ∗
        rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
        (|={E}=> i.Ψ_itree (.inl (hv_ret, if hasMut then backHVs else []))) ∗
        ([∗list] entry ∈ pairRegionsWithDagBacks i.fd.regions nestedInnerDag
            (if hasMut then backHVs else
              i.fd.regions.flatMap fun r =>
                if nestedInnerDag.contains r then [unitBackITreeNested, unitBackITreeNested]
                else [unitBackITreeNested]),
          let r := entry.1
          let outlInEdges := (outlChildren r).map
            (fun rs => (rs, (i.fd.remEdgeSlotTysFor rs r).length))
          let nestOutTargets := (nestedInnerDag.filter (fun ρ_in => (outerOfDag ρ_in).contains r)).map
            (fun ρ_in => (ρ_in, (i.fd.dagOuterEdgeDataTysAt r ρ_in).length))
          let outlOutTargets := (i.fd.regions.filter (fun rl => (outlChildren rl).contains r)).map
            (fun rl => (rl, (i.fd.remEdgeSlotTysFor r rl).length))
          if entry.2.1 then
            match entry.2.2 with
            | [b_pipe, b_main] =>
                let outerParents := ((outerOfDag r).filter (fun ρ' => i.fd.regions.contains ρ')).map
                  (fun ρ' => (ρ', (i.fd.dagOuterEdgeDataTysAt ρ' r).length))
                iprop(ConcreteAbsInterpDagPipeG γt E resBor resLoan remAbs outerChildEdge
                  remAbsShr outerChildEdgeShr r
                  (llbcDagPendingLoansListAt r i.fd.params i.arg_llbcs)
                  outerParents
                  (llbcDagPendingBorrowsAt r i.fd.retTy v_ret_llbc)
                  (i.fd.remSlotTysFor r).length
                  b_pipe (!i.fd.emitBack && !hasMut) ∗
                ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
                  remAbsShr outerChildEdgeShr outlEdgeShr r Bool.true
                  (llbcLoansAt r i.fd.retTy v_ret_llbc)
                  (llbcMutProjSlotsAt r i.fd.retTy v_ret_llbc ++
                    llbcDagRetMutProjSlotsAt r i.fd.retTy v_ret_llbc)
                  (adtShrSlotsAt r i.fd.retTy v_ret_llbc ++
                    llbcDagAdtShrSlotsAt r i.fd.retTy v_ret_llbc)
                  (i.fd.remSlotTysFor r).length
                  outlInEdges
                  (llbcBorrowsOutListAtNested r i.fd.params i.arg_llbcs)
                  (((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                    ((i.fd.params.zip i.arg_llbcs).flatMap fun q =>
                      llbcDagParamMutSlotsAt r q.1.2 q.2))
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++
                    llbcDagAdtShrSlotsAt r q.1.2 q.2)
                  nestOutTargets outlOutTargets
                  (shrTokAt r shrRets) (shrTokAt r i.shrArgs)
                  b_main (!i.fd.emitBack && !hasMut))
            | _ => iprop(False)
          else
            match entry.2.2 with
            | [b_main] =>
                ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
                  remAbsShr outerChildEdgeShr outlEdgeShr r Bool.false
                  (llbcLoansAt r i.fd.retTy v_ret_llbc)
                  (llbcMutProjSlotsAt r i.fd.retTy v_ret_llbc)
                  (adtShrSlotsAt r i.fd.retTy v_ret_llbc)
                  0
                  outlInEdges
                  (llbcBorrowsOutListAtNested r i.fd.params i.arg_llbcs)
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
                  nestOutTargets outlOutTargets
                  (shrTokAt r shrRets) (shrTokAt r i.shrArgs)
                  b_main (!i.fd.emitBack && !hasMut)
            | _ => iprop(False)))
  | .eff .panic =>
    let paramTys := i.fd.params.map Prod.snd
    let hasMut := i.fd.hasNonStaticMutSignature
    if i.fd.isStage1aFlatSig then
      iprop(∃ (panicBacks : List (BackClosure Eff)),
        ⌜panicBacks.length = (if hasMut then i.fd.regions.length else 0)⌝ ∗
        (|={E}=> i.Ψ_itree (.inr (if hasMut then panicBacks else []))) ∗
        ([∗list] p ∈ i.fd.regions.zip (if hasMut then panicBacks else i.fd.regions.map fun _ => unitBackITreeNested),
          if i.fd.hasProjSig then
            ConcreteAbsInterpProjG γt E p.1
              [] [] []
              (llbcBorrowsOutListAt p.1 i.fd.params i.arg_llbcs)
              ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
              ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
              [] (shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)
          else
            ConcreteAbsInterpG γt E
              []
              ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
              [] (shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)))
    else if i.fd.isStage1bNested2Sig then
      let nestedInner := nestedInnerRegionsOf i.fd.regions paramTys i.fd.retTy
      let outerOf := outerRegionsOfInnerTys paramTys i.fd.retTy
      iprop(∃ (panicBacks : List (BackClosure Eff))
          (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
          (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
          (remAbs : RegionVar → List DataVal → IProp GF)
          (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
          (remAbsShr : RegionVar → IProp GF)
          (outerChildEdgeShr : RegionVar → RegionVar → IProp GF),
        ⌜panicBacks.length = (if hasMut then i.fd.regions.length + nestedInner.length else 0) ∧
          (∀ ℓ v shr hv₁ hv₂, resLoan ℓ v shr hv₁ ⊢ resLoan ℓ v shr hv₂) ∧
          (∀ ℓ v shr, resBor ℓ v shr ⊢ resBor ℓ v shr ∗ resBor ℓ v shr) ∧
          (∀ ℓ v shr hv, resLoan ℓ v shr hv ⊢ resLoan ℓ v shr hv ∗ resLoan ℓ v shr hv)⌝ ∗
        (|={E}=> i.Ψ_itree (.inr (if hasMut then panicBacks else []))) ∗
        ([∗list] entry ∈ pairRegionsWithNestedBacks i.fd.regions nestedInner
            (if hasMut then panicBacks else
              i.fd.regions.flatMap fun r =>
                if nestedInner.contains r then [unitBackITreeNested, unitBackITreeNested]
                else [unitBackITreeNested]),
          let r := entry.1
          if entry.2.1 then
            match entry.2.2 with
            | [b_pipe, b_main] =>
                let outerParents := ((outerOf r).filter (fun ρ' => i.fd.regions.contains ρ')).map
                  (fun ρ' => (ρ', 0))
                iprop(ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge
                  remAbsShr outerChildEdgeShr r
                  (llbcNestedPendingLoansListAt r i.fd.params i.arg_llbcs)
                  outerParents
                  []
                  (i.fd.remSlotTysPanicFor r).length
                  b_pipe (!i.fd.emitBack && !hasMut) ∗
                ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r
                  [] [] []
                  (i.fd.remSlotTysPanicFor r).length
                  (llbcBorrowsOutListAtNested r i.fd.params i.arg_llbcs)
                  (((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                    ((i.fd.params.zip i.arg_llbcs).flatMap fun q =>
                      llbcNestedParamMutSlotsAt r q.1.2 q.2))
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++
                    llbcNestedAdtShrSlotsAt r q.1.2 q.2)
                  [] (shrTokAt r i.shrArgs)
                  b_main (!i.fd.emitBack && !hasMut))
            | _ => iprop(False)
          else
            match entry.2.2 with
            | [b_main] =>
                let waitingInners := nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)
                ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
                  [] [] []
                  (llbcBorrowsOutListAtNested r i.fd.params i.arg_llbcs)
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
                  [] (shrTokAt r i.shrArgs)
                  0
                  b_main (!i.fd.emitBack && !hasMut)
            | _ => iprop(False)))
    else
      let nestedInnerDag := nestedInnerRegionsDagOf i.fd.regions paramTys i.fd.retTy
      let outerOfDag := outerRegionsOfInnerDagTys paramTys i.fd.retTy
      let outlChildren := outlivesChildrenFor i.fd.regions nestedInnerDag outerOfDag i.fd.outlives
      iprop(∃ (panicBacks : List (BackClosure Eff))
          (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
          (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
          (remAbs : RegionVar → List DataVal → IProp GF)
          (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
          (outlEdge : RegionVar → RegionVar → List DataVal → IProp GF)
          (remAbsShr : RegionVar → IProp GF)
          (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
          (outlEdgeShr : RegionVar → RegionVar → IProp GF),
        ⌜panicBacks.length = (if hasMut then i.fd.regions.length + nestedInnerDag.length else 0) ∧
          (∀ ℓ v shr hv₁ hv₂, resLoan ℓ v shr hv₁ ⊢ resLoan ℓ v shr hv₂) ∧
          (∀ ℓ v shr, resBor ℓ v shr ⊢ resBor ℓ v shr ∗ resBor ℓ v shr) ∧
          (∀ ℓ v shr hv, resLoan ℓ v shr hv ⊢ resLoan ℓ v shr hv ∗ resLoan ℓ v shr hv)⌝ ∗
        (|={E}=> i.Ψ_itree (.inr (if hasMut then panicBacks else []))) ∗
        ([∗list] entry ∈ pairRegionsWithDagBacks i.fd.regions nestedInnerDag
            (if hasMut then panicBacks else
              i.fd.regions.flatMap fun r =>
                if nestedInnerDag.contains r then [unitBackITreeNested, unitBackITreeNested]
                else [unitBackITreeNested]),
          let r := entry.1
          let outlInEdges := (outlChildren r).map
            (fun rs => (rs, (i.fd.remEdgeSlotTysPanicFor rs r).length))
          let nestOutTargets := (nestedInnerDag.filter (fun ρ_in => (outerOfDag ρ_in).contains r)).map
            (fun ρ_in => (ρ_in, 0))
          let outlOutTargets := (i.fd.regions.filter (fun rl => (outlChildren rl).contains r)).map
            (fun rl => (rl, (i.fd.remEdgeSlotTysPanicFor r rl).length))
          if entry.2.1 then
            match entry.2.2 with
            | [b_pipe, b_main] =>
                let outerParents := ((outerOfDag r).filter (fun ρ' => i.fd.regions.contains ρ')).map
                  (fun ρ' => (ρ', 0))
                iprop(ConcreteAbsInterpDagPipeG γt E resBor resLoan remAbs outerChildEdge
                  remAbsShr outerChildEdgeShr r
                  (llbcDagPendingLoansListAt r i.fd.params i.arg_llbcs)
                  outerParents
                  []
                  (i.fd.remSlotTysPanicFor r).length
                  b_pipe (!i.fd.emitBack && !hasMut) ∗
                ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
                  remAbsShr outerChildEdgeShr outlEdgeShr r Bool.true
                  [] [] []
                  (i.fd.remSlotTysPanicFor r).length
                  outlInEdges
                  (llbcBorrowsOutListAtNested r i.fd.params i.arg_llbcs)
                  (((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                    ((i.fd.params.zip i.arg_llbcs).flatMap fun q =>
                      llbcDagParamMutSlotsAt r q.1.2 q.2))
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++
                    llbcDagAdtShrSlotsAt r q.1.2 q.2)
                  nestOutTargets outlOutTargets
                  [] (shrTokAt r i.shrArgs)
                  b_main (!i.fd.emitBack && !hasMut))
            | _ => iprop(False)
          else
            match entry.2.2 with
            | [b_main] =>
                ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
                  remAbsShr outerChildEdgeShr outlEdgeShr r Bool.false
                  [] [] []
                  0
                  outlInEdges
                  (llbcBorrowsOutListAtNested r i.fd.params i.arg_llbcs)
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
                  nestOutTargets outlOutTargets
                  [] (shrTokAt r i.shrArgs)
                  b_main (!i.fd.emitBack && !hasMut)
            | _ => iprop(False)))
  | .eff .abort => iprop(|={E}=> i.Φ_fail.onAbort)
  | _ => iprop(False)

/-- Program-wide Stage 1b nested function specification table. -/
abbrev ProgFnSpecsNested (γt : LLBC.ThreadId) (st : Iris.Stuckness) (E : CoPset)
    (prog : Prog) (fnEnv : FnEnv Eff) : IProp GF :=
  LLBC.Iris.LAllFnSpecs γt st E
    (funSpecFnNested (hlc := hlc) (GF := GF) (Eff := Eff) (prog := prog))
    (funSpecArgsNested (hlc := hlc) (GF := GF) (Eff := Eff) (prog := prog))
    (funSpecPreNested (hlc := hlc) (GF := GF) γt E fnEnv)
    (funSpecPostNested (hlc := hlc) (GF := GF) γt E)

end NestedContract

private theorem hasBorrows_false_imp_flatMut :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.flatMut = Bool.true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.flatMut, hasBorrows_false_imp_flatMut h.1, hasBorrows_false_imp_flatMut h.2]
  | .ref _ _, h => by simp [Ty.hasBorrows] at h
  | .refMut _ _, h => by simp [Ty.hasBorrows] at h
  | .unsafeCell τ, h => by
    simp only [Ty.hasBorrows] at h
    simp [Ty.flatMut, h]
  | .adt s, h => by
    simp only [Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    simp [Ty.flatMut, LLBC.AdtSpec.flatMut_eq, h.2]

private theorem nestedMutShapeOk_eq_flatMut_of_hasNestedMut_false :
    ∀ {τ : Ty}, τ.hasNestedMut = Bool.false → τ.nestedMutShapeOk = τ.flatMut
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ | .ref _ _, _ | .unsafeCell _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at h
    simp [Ty.nestedMutShapeOk, Ty.flatMut,
      nestedMutShapeOk_eq_flatMut_of_hasNestedMut_false h.1,
      nestedMutShapeOk_eq_flatMut_of_hasNestedMut_false h.2]
  | .refMut _ τ_in, h => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
    simp only [Ty.nestedMutShapeOk, Ty.flatMut,
      nestedMutShapeOk_eq_flatMut_of_hasNestedMut_false h.2]
    rcases h.1 with hb | hf
    · simp [hb, hasBorrows_false_imp_flatMut hb]
    · cases hb' : τ_in.hasBorrows
      · exact absurd (hasBorrows_false_imp_flatMut hb') (by rw [hf]; decide)
      · simp [hf]

private theorem collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false (ρ : RegionVar) :
    ∀ {τ : Ty}, τ.hasNestedMut = Bool.false → τ.collectNestedOuterRegionsDag ρ = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at h
    simp [Ty.collectNestedOuterRegionsDag,
      collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false ρ h.1,
      collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false ρ h.2]
  | .ref _ τ, h | .unsafeCell τ, h => by
    simp only [Ty.hasNestedMut] at h
    simp only [Ty.collectNestedOuterRegionsDag]
    exact collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false ρ h
  | .refMut ρ' τ_in, h => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
    have hshape : τ_in.nestedMutShapeOk = τ_in.flatMut :=
      nestedMutShapeOk_eq_flatMut_of_hasNestedMut_false h.2
    have hcond : (ρ' != ρ && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion ρ) =
        Bool.false := by
      rw [hshape]
      rcases h.1 with hb | hf
      · simp [hb]
      · simp [hf]
    simp [Ty.collectNestedOuterRegionsDag, hcond,
      collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false ρ h.2]

private theorem collectNestedOuterRegions_eq_nil_of_hasNestedMut_false (ρ : RegionVar) :
    ∀ {τ : Ty}, τ.hasNestedMut = Bool.false → τ.collectNestedOuterRegions ρ = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at h
    simp [Ty.collectNestedOuterRegions,
      collectNestedOuterRegions_eq_nil_of_hasNestedMut_false ρ h.1,
      collectNestedOuterRegions_eq_nil_of_hasNestedMut_false ρ h.2]
  | .ref _ τ, h | .unsafeCell τ, h => by
    simp only [Ty.hasNestedMut] at h
    simp only [Ty.collectNestedOuterRegions]
    exact collectNestedOuterRegions_eq_nil_of_hasNestedMut_false ρ h
  | .refMut ρ' τ_in, h => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
    have hcond : (ρ' != ρ && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion ρ) =
        Bool.false := by
      rcases h.1 with hb | hf
      · simp [hb]
      · simp [hf]
    simp [Ty.collectNestedOuterRegions, hcond,
      collectNestedOuterRegions_eq_nil_of_hasNestedMut_false ρ h.2]

theorem collectNestedOuterRegionsDag_eq_of_noNestedMutInSum (ρ : RegionVar) :
    ∀ {τ : Ty}, τ.noNestedMutInSum = Bool.true →
      τ.collectNestedOuterRegionsDag ρ = τ.collectNestedOuterRegions ρ
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair _ _, h => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at h
    simp [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions,
      collectNestedOuterRegionsDag_eq_of_noNestedMutInSum ρ h.1,
      collectNestedOuterRegionsDag_eq_of_noNestedMutInSum ρ h.2]
  | .sum _ _, h => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions,
      collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false ρ h.1.1.1,
      collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false ρ h.1.1.2,
      collectNestedOuterRegions_eq_nil_of_hasNestedMut_false ρ h.1.1.1,
      collectNestedOuterRegions_eq_nil_of_hasNestedMut_false ρ h.1.1.2]
  | .ref _ _, h => by
    simp only [Ty.noNestedMutInSum, Bool.not_eq_true'] at h
    simp [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions,
      collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false ρ h,
      collectNestedOuterRegions_eq_nil_of_hasNestedMut_false ρ h]
  | .unsafeCell _, h => by
    simp only [Ty.noNestedMutInSum, Bool.not_eq_true'] at h
    simp [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions,
      collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false ρ h,
      collectNestedOuterRegions_eq_nil_of_hasNestedMut_false ρ h]
  | .refMut _ τ_in, h => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions,
      nestedMutShapeOk_eq_flatMut_of_hasNestedMut_false h.1,
      collectNestedOuterRegionsDag_eq_of_noNestedMutInSum ρ h.2]

theorem nestedInnerRegionsDagOf_eq_nestedInnerRegionsOf_of_noNestedMutInSum
    (regions : List RegionVar) (paramTys : List Ty) (retTy : Ty)
    (hp : ∀ τ ∈ paramTys, τ.noNestedMutInSum = Bool.true)
    (hr : retTy.noNestedMutInSum = Bool.true) :
    nestedInnerRegionsDagOf regions paramTys retTy = nestedInnerRegionsOf regions paramTys retTy := by
  dsimp only [nestedInnerRegionsDagOf, nestedInnerRegionsOf]
  refine List.filter_congr fun ρ _ => ?_
  dsimp only [isNestedInnerRegionDag, isNestedInnerRegion,
    outerRegionsOfInnerDag, outerRegionsOfInner]
  have hfm : (paramTys.map (fun τ => ("", τ))).flatMap
        (fun (_, τ) => τ.collectNestedOuterRegionsDag ρ) =
      (paramTys.map (fun τ => ("", τ))).flatMap
        (fun (_, τ) => τ.collectNestedOuterRegions ρ) := by
    rw [List.flatMap_map, List.flatMap_map]
    clear hr
    induction paramTys with
    | nil => rfl
    | cons τ τs ih =>
      simp only [List.flatMap_cons]
      rw [collectNestedOuterRegionsDag_eq_of_noNestedMutInSum ρ (hp τ List.mem_cons_self),
        ih (fun σ hσ => hp σ (List.mem_cons_of_mem _ hσ))]
  rw [hfm, collectNestedOuterRegionsDag_eq_of_noNestedMutInSum ρ hr]

theorem isStage1aFlatSig_of_hasNestedMut_false_outlives_empty (fd : FunDecl)
    (hp : ∀ τ ∈ fd.params.map Prod.snd, τ.hasNestedMut = Bool.false)
    (hr : fd.retTy.hasNestedMut = Bool.false)
    (hout : fd.outlives = []) :
    fd.isStage1aFlatSig = Bool.true := by
  dsimp only [FunDecl.isStage1aFlatSig]
  have hdag : nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] := by
    rw [nestedInnerRegionsDagOf, List.filter_eq_nil_iff]
    intro ρ _
    dsimp only [isNestedInnerRegionDag, outerRegionsOfInnerDag]
    have hfm : ((fd.params.map Prod.snd).map (fun τ => ("", τ))).flatMap
        (fun (_, τ) => τ.collectNestedOuterRegionsDag ρ) = [] := by
      rw [List.flatMap_map, List.flatMap_eq_nil_iff]
      intro τ hτ
      exact collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false ρ (hp τ hτ)
    rw [hfm, collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false ρ hr]
    decide
  rw [hdag, hout]
  rfl

theorem isStage1aFlatSig_of_nestedInner_empty_outlives_empty (fd : FunDecl)
    (hp : ∀ τ ∈ fd.params.map Prod.snd, τ.noNestedMutInSum = Bool.true)
    (hr : fd.retTy.noNestedMutInSum = Bool.true)
    (hempty : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty = Bool.true)
    (hout : fd.outlives = []) :
    fd.isStage1aFlatSig = Bool.true := by
  dsimp only [FunDecl.isStage1aFlatSig]
  rw [nestedInnerRegionsDagOf_eq_nestedInnerRegionsOf_of_noNestedMutInSum
    fd.regions (fd.params.map Prod.snd) fd.retTy hp hr, hempty, hout]
  rfl

theorem isStage1bNested2Sig_of_ws2_outlives_empty (fd : FunDecl)
    (hne : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty = Bool.false)
    (hws : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hout : fd.outlives = []) :
    fd.isStage1bNested2Sig = Bool.true := by
  have hne_nil : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] := by
    intro hnil
    rw [hnil] at hne
    exact Bool.noConfusion hne
  have hp := wellShapedNested2Sig_params_noNestedMutInSum hne_nil hws
  have hr := wellShapedNested2Sig_ret_noNestedMutInSum hne_nil hws
  have hdag_eq := nestedInnerRegionsDagOf_eq_nestedInnerRegionsOf_of_noNestedMutInSum
    fd.regions (fd.params.map Prod.snd) fd.retTy hp hr
  dsimp only [FunDecl.isStage1bNested2Sig]
  rw [hne, hout, hws, hdag_eq]
  simp

/-! ## Section 2: `WellTypedArgsNested` / `ProjInputsNested` Extraction & `ProjOutputNested` Installation -/

section NestedArgsAndRet

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Fold shared-borrow leaf fractions into a `FracMap`. -/
def shrFoldNested (xs : List (RegionVar × Loan × PosFrac × LLBC.Val)) : FracMap :=
  xs.foldr (fun x acc => FracMap.add (FracMap.single x.2.1 x.2.2.1.toShrFrac) acc) FracMap.empty

theorem shrFoldNested_append (xs ys : List (RegionVar × Loan × PosFrac × LLBC.Val)) :
    shrFoldNested (xs ++ ys) = FracMap.add (shrFoldNested xs) (shrFoldNested ys) := by
  induction xs with
  | nil => simp [shrFoldNested, FracMap.empty_add]
  | cons x xs ih =>
    change FracMap.add _ (shrFoldNested (xs ++ ys)) = FracMap.add (FracMap.add _ (shrFoldNested xs)) _
    rw [ih, FracMap.add_assoc]

theorem shrFoldNested_isSome_iff (xs : List (RegionVar × Loan × PosFrac × LLBC.Val)) (ℓ : Loan) :
    (shrFoldNested xs ℓ).isSome = Bool.true ↔ ∃ x ∈ xs, x.2.1 = ℓ := by
  induction xs with
  | nil => simp [shrFoldNested, FracMap.empty]
  | cons x xs ih =>
    change (FracMap.add (FracMap.single x.2.1 x.2.2.1.toShrFrac) (shrFoldNested xs) ℓ).isSome =
      Bool.true ↔ _
    rw [FracMap.add_apply]
    by_cases h : x.2.1 = ℓ
    · subst h
      have hs : FracMap.single x.2.1 x.2.2.1.toShrFrac x.2.1 = some x.2.2.1.toShrFrac := by
        simp [FracMap.single]
      rw [hs]
      constructor
      · intro _; exact ⟨x, List.mem_cons_self, rfl⟩
      · intro _; cases shrFoldNested xs x.2.1 <;> simp [optQpAdd]
    · have hs : FracMap.single x.2.1 x.2.2.1.toShrFrac ℓ = none := by
        simp [FracMap.single, Ne.symm h]
      rw [hs]
      have ho : optQpAdd none (shrFoldNested xs ℓ) = shrFoldNested xs ℓ := by
        cases shrFoldNested xs ℓ <;> rfl
      rw [ho, ih]
      exact ⟨fun ⟨y, hy, hyℓ⟩ => ⟨y, .tail _ hy, hyℓ⟩,
        fun ⟨y, hy, hyℓ⟩ => (List.mem_cons.mp hy).elim (fun hxy => absurd (hxy ▸ hyℓ) h)
          (fun hy' => ⟨y, hy', hyℓ⟩)⟩

/-- Deduplicate a list of loans while preserving membership. -/
def dedupLoansNested : List Loan → List Loan
  | [] => []
  | ℓ :: ℓs => if ℓ ∈ ℓs then dedupLoansNested ℓs else ℓ :: dedupLoansNested ℓs

theorem dedupLoansNested_nodup : ∀ xs : List Loan, (dedupLoansNested xs).Nodup
  | [] => .nil
  | ℓ :: ℓs => by
    dsimp only [dedupLoansNested]; split
    · exact dedupLoansNested_nodup ℓs
    · rename_i hnot
      refine List.nodup_cons.mpr ⟨fun hm => hnot ?_, dedupLoansNested_nodup ℓs⟩
      clear hnot; induction ℓs with
      | nil => cases hm
      | cons y ys ih =>
        dsimp only [dedupLoansNested] at hm; split at hm
        · exact .tail _ (ih hm)
        · rcases List.mem_cons.mp hm with rfl | hm'
          · exact .head _
          · exact .tail _ (ih hm')

theorem mem_dedupLoansNested {xs : List Loan} {ℓ : Loan} :
    ℓ ∈ dedupLoansNested xs ↔ ℓ ∈ xs := by
  induction xs with
  | nil => simp [dedupLoansNested]
  | cons x xs ih =>
    dsimp only [dedupLoansNested]; split
    · rename_i hx; rw [ih]; exact ⟨.tail _, fun h => (List.mem_cons.mp h).elim (· ▸ hx) id⟩
    · simp [ih]

theorem eqUpToRegions_sizeof_eq_ns {τ₁ τ₂ : Ty} (h : EqUpToRegions τ₁ τ₂) : τ₁.sizeof = τ₂.sizeof := by
  induction h with
  | bool | int | unit | rawPtr _ | ref _ _ _ | refMut _ _ _ => rfl
  | pair _ _ ih₀ ih₁ => simp [Ty.sizeof, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => simp [Ty.sizeof, ih₀, ih₁]
  | unsafeCell _ ih => simp [Ty.sizeof, ih]
  | adt h => cases h with | mk _ _ => rfl

theorem eqUpToRegions_eraseTyData_ns {τ₁ τ₂ : Ty} (h : EqUpToRegions τ₁ τ₂) :
    eraseTyData τ₁ = eraseTyData τ₂ := by
  induction h with
  | bool | int | unit | rawPtr _ => rfl
  | pair _ _ ih₀ ih₁ => simp [eraseTyData, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => simp [eraseTyData, ih₀, ih₁]
  | ref _ _ _ ih | refMut _ _ _ ih | unsafeCell _ ih => simp [eraseTyData, ih]
  | adt h => cases h with | mk _ _ => rfl

private theorem llbc_hasBorrows_eq_of_eqUpToRegions_ns :
    ∀ {τ₁ τ₂ : LLBC.Ty}, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁.hasBorrows = τ₂.hasBorrows :=
  @LLBC.Ty.rec
    (motive_1 := fun τs₁ => ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ →
      τs₁.hasBorrows = τs₂.hasBorrows)
    (motive_2 := fun s₁ => ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ →
      s₁.hasBorrows = s₂.hasBorrows)
    (motive_3 := fun τ₁ => ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      τ₁.hasBorrows = τ₂.hasBorrows)
    (fun _ h => by cases h; rfl)
    (fun _ _ ihhd ihtl _ h => by
      cases h with | cons h0 h1 => simp only [LLBC.TyList.hasBorrows]; rw [ihhd _ h0, ihtl _ h1])
    (fun _ _ _ _ _ _ _ iha _ h => by
      cases h with | mk hl' ha' =>
      simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs]
      have hl : ∀ rs₁ rs₂ : List RegionVar, rs₁.length = rs₂.length → rs₁.isEmpty = rs₂.isEmpty :=
        fun rs₁ rs₂ hlen => by cases rs₁ <;> cases rs₂ <;> simp at hlen ⊢
      rw [hl _ _ hl', iha _ ha'])
    (fun _ h => by cases h; rfl) (fun _ h => by cases h; rfl) (fun _ h => by cases h; rfl)
    (fun _ _ ih0 ih1 _ h => by cases h with | pair h0 h1 => simp only [LLBC.Ty.hasBorrows]; rw [ih0 _ h0, ih1 _ h1])
    (fun _ _ ih0 ih1 _ h => by cases h with | sum h0 h1 => simp only [LLBC.Ty.hasBorrows]; rw [ih0 _ h0, ih1 _ h1])
    (fun _ _ _ _ h => by cases h; rfl) (fun _ _ _ _ h => by cases h; rfl)
    (fun _ _ _ h => by cases h; rfl)
    (fun _ ih _ h => by cases h with | unsafeCell h0 => simp only [LLBC.Ty.hasBorrows]; exact ih _ h0)
    (fun _ ih _ h => by cases h with | adt ha0 => simp only [LLBC.Ty.hasBorrows]; exact ih _ ha0)

theorem eqUpToRegions_hasBorrows_ns : ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.hasBorrows = τ₂.hasBorrows
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ | .rawPtr _, .rawPtr _, _
  | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by
    simp only [Ty.hasBorrows]; rw [eqUpToRegions_hasBorrows_ns h₀, eqUpToRegions_hasBorrows_ns h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp only [Ty.hasBorrows]; rw [eqUpToRegions_hasBorrows_ns h₀, eqUpToRegions_hasBorrows_ns h₁]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h₀ => by
    simp only [Ty.hasBorrows]; rw [eqUpToRegions_hasBorrows_ns h₀]
  | .adt s₁, .adt s₂, .adt ha => by
    change s₁.hasBorrows = s₂.hasBorrows
    have := llbc_hasBorrows_eq_of_eqUpToRegions_ns (.adt ha)
    simpa [LLBC.Ty.hasBorrows] using this

theorem valMatchesLLBCShr_shrPlainValTy_of_hasPlainTy_ns {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} {v : Val} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (hp : v.hasPlainTy τ = Bool.true) (hm : ValMatchesLLBCShr L S ρ v v_llbc hv S_sym) :
    ShrPlainValTy τ v_llbc hv := by
  induction v generalizing τ v_llbc hv with
  | lit l =>
    obtain ⟨rfl, rfl⟩ := hm
    cases l <;> cases τ <;> simp [Val.hasPlainTy] at hp
    · exact .bool _
    · exact .int _
    · exact .unit
  | rawPtr bi off _ =>
    obtain ⟨rfl, rfl⟩ := hm
    cases τ <;> simp [Val.hasPlainTy] at hp
    exact .rawPtr bi off _
  | sym _ _ => simp only [Val.hasPlainTy, beq_iff_eq] at hp; subst hp; exact hm.2.1
  | symB _ _ => simp [Val.hasPlainTy] at hp
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [Val.hasPlainTy, Bool.and_eq_true] at hp
      obtain ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩ := hm
      exact .pair (ih₀ hp.1 h₀) (ih₁ hp.2 h₁)
    | _ => simp [Val.hasPlainTy] at hp
  | left v τ₁' ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨rfl, hp₀⟩ := hp
      obtain ⟨_, _, _, rfl, hsz, rfl, h⟩ := hm
      exact .left (ih hp₀ h) hsz
    | _ => simp [Val.hasPlainTy] at hp
  | right v τ₀' ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨rfl, hp₁⟩ := hp
      obtain ⟨_, _, _, rfl, hsz, rfl, h⟩ := hm
      exact .right (ih hp₁ h) hsz
    | _ => simp [Val.hasPlainTy] at hp
  | bot _ | loanMut _ _ | borrowMut _ _ _ | loanShr _ _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.hasPlainTy] at hp

theorem llbcShrLeavesNested_eq_nil_of_hasBorrows_false {τ : Ty} (h : τ.hasBorrows = Bool.false)
    (v_llbc : LLBC.Val) (hv : DataVal) : llbcShrLeavesNested τ v_llbc hv = [] := by
  induction τ generalizing v_llbc hv with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    cases v_llbc <;> cases hv <;> simp [llbcShrLeavesNested, ih₀ h.1, ih₁ h.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    cases v_llbc <;> cases hv <;> simp [llbcShrLeavesNested, ih₀ h.1, ih₁ h.2]
  | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at h
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => cases v_llbc <;> cases hv <;> rfl

theorem llbcShrLeavesNested_eq_llbcShrLeaves_of_flatMut {τ : Ty}
    (hf : τ.flatMut = Bool.true) (v_llbc : LLBC.Val) (hv : DataVal) :
    llbcShrLeavesNested τ v_llbc hv = llbcShrLeaves τ v_llbc hv := by
  induction τ generalizing v_llbc hv with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hf
    cases v_llbc <;> cases hv <;> simp [llbcShrLeavesNested, llbcShrLeaves, ih₀ hf.1, ih₁ hf.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hf
    cases v_llbc <;> cases hv <;> simp [llbcShrLeavesNested, llbcShrLeaves, ih₀ hf.1, ih₁ hf.2]
  | ref _ _ | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
    cases v_llbc <;> cases hv <;> rfl
  | refMut _ τ_in =>
    simp only [Ty.flatMut, Bool.not_eq_true'] at hf
    cases v_llbc <;> simp [llbcShrLeavesNested, llbcShrLeaves, hf, Ty.hasRef_eq_false_of_hasBorrows_false hf]

theorem llbcShrLeavesNested_eq_llbcShrLeaves_of_noNestedMut {τ : Ty}
    (hn : τ.hasNestedMut = Bool.false) {v_llbc : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBC τ v_llbc hv) :
    llbcShrLeavesNested τ v_llbc hv = llbcShrLeaves τ v_llbc hv := by
  induction htm with
  | plain hnb _ =>
    rw [llbcShrLeavesNested_eq_nil_of_hasBorrows_false hnb, llbcShrLeaves_eq_nil_of_hasBorrows_false hnb]
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hn
    simp [llbcShrLeavesNested, llbcShrLeaves, ih₀ hn.1, ih₁ hn.2]
  | left _ _ ih =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hn; exact ih hn.1
  | right _ _ ih =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hn; exact ih hn.2
  | «mut» hnb _ =>
    simp [llbcShrLeavesNested, llbcShrLeaves, hnb, Ty.hasRef_eq_false_of_hasBorrows_false hnb]
  | mutProj hbor hflat _ =>
    simp [Ty.hasNestedMut, hbor, hflat] at hn
  | shr _ | shrProj _ _ _ | adt _ _ _ _ => rfl

theorem rawShrTokBag_append_ns {γt : LLBC.ThreadId}
    (xs ys : List (LLBC.Loan × ShrFrac × LLBC.Val)) :
    rawShrTokBag (GF := GF) γt (xs ++ ys) ⊣⊢ rawShrTokBag γt xs ∗ rawShrTokBag γt ys := by
  induction xs with
  | nil => exact BI.emp_sep.symm
  | cons x xs ih =>
    dsimp only [List.cons_append, rawShrTokBag]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

theorem shrTokBag_shrFoldNested_iff_rawShrTokBag {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} :
    ∀ {xs : List (RegionVar × Loan × PosFrac × LLBC.Val)} {ls : List Loan},
      ls.Nodup →
      (∀ ℓ, (shrFoldNested xs ℓ).isSome = Bool.true → ℓ ∈ ls) →
      (∀ x ∈ xs, x.2.1 ∈ ls ∧ ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) →
      (shrTokBag (GF := GF) γt L S (shrFoldNested xs) ls ⊣⊢
        rawShrTokBag γt (xs.map fun x => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2)))
  | [], ls, hnd, _, _ => by
    have hfl : shrFoldNested [] = FracMap.empty := rfl
    rw [hfl]
    dsimp only [List.map, rawShrTokBag]
    induction ls with
    | nil => exact .rfl
    | cons _ tail ih =>
      have hnd_t := (List.nodup_cons.mp hnd).2
      have hih := ih hnd_t
        (fun ℓ hs => by simp [shrFoldNested, FracMap.empty] at hs)
        (fun _ hx => by cases hx)
      dsimp only [shrTokBag, optShrTok, FracMap.empty]
      exact (BI.sep_congr_right hih).trans BI.sep_emp
  | x :: xs, ls, hnd, _, hx_in => by
    have hfl_cons : shrFoldNested (x :: xs) =
        FracMap.add (FracMap.single x.2.1 x.2.2.1.toShrFrac) (shrFoldNested xs) := rfl
    rw [hfl_cons]
    have hcov_xs : ∀ ℓ, (shrFoldNested xs ℓ).isSome = Bool.true → ℓ ∈ ls := fun ℓ hs => by
      obtain ⟨y, hy, rfl⟩ := (shrFoldNested_isSome_iff xs ℓ).mp hs
      exact (hx_in y (.tail _ hy)).1
    have ih := shrTokBag_shrFoldNested_iff_rawShrTokBag (γt := γt) (L := L) (S := S)
      hnd hcov_xs (fun y hy => hx_in y (.tail _ hy))
    have ⟨hx_mem, hv_s, hS⟩ := hx_in x (.head _)
    have hadd := shrTokBag_add (GF := GF) γt L S (FracMap.single x.2.1 x.2.2.1.toShrFrac) (shrFoldNested xs) ls
    have hsing := shrTokBag_single (GF := GF) (γt := γt) (L := L) (S := S)
      (q := x.2.2.1.toShrFrac) hx_mem hnd
    have hopt : optShrTok (GF := GF) γt L S x.2.1 (some x.2.2.1.toShrFrac) ⊣⊢
        rawShrTok γt (L x.2.1) x.2.2.1.toShrFrac x.2.2.2 := by
      dsimp only [optShrTok, rawShrTok]; rw [hS]
      refine ⟨?_, ?_⟩
      · iintro ⟨%a_pl, %u_pl, %hv_s1, %heq, Hsh, Had⟩
        cases heq; iexists a_pl; iframe Hsh Had
      · iintro ⟨%a_pl, Hsh, Had⟩
        iexists a_pl, x.2.2.2, hv_s
        isplit; · ipureintro; rfl
        · iframe Hsh Had
    dsimp only [List.map, rawShrTokBag]
    exact hadd.trans (BI.sep_congr (hsing.trans hopt) ih)

theorem valAllSymBs_eq_nil_of_hasPlainTy_ns :
    ∀ {v : Val} {τ : Ty}, v.hasPlainTy τ = Bool.true → valAllSymBs v = []
  | .lit _, _, _ | .rawPtr _ _ _, _, _ | .sym _ _, _, _ => rfl
  | .pair v₀ v₁, .pair τ₀ τ₁, h => by
    simp only [Val.hasPlainTy, Bool.and_eq_true] at h
    simp [valAllSymBs, valAllSymBs_eq_nil_of_hasPlainTy_ns h.1, valAllSymBs_eq_nil_of_hasPlainTy_ns h.2]
  | .left v₀ _, .sum τ₀ _, h => by
    simp only [Val.hasPlainTy, Bool.and_eq_true] at h
    dsimp only [valAllSymBs]; exact valAllSymBs_eq_nil_of_hasPlainTy_ns h.2
  | .right v₁ _, .sum _ τ₁, h => by
    simp only [Val.hasPlainTy, Bool.and_eq_true] at h
    dsimp only [valAllSymBs]; exact valAllSymBs_eq_nil_of_hasPlainTy_ns h.2
  | .pair _ _, .bool, h | .pair _ _, .int, h | .pair _ _, .unit, h | .pair _ _, .rawPtr _, h
  | .pair _ _, .unsafeCell _, h | .pair _ _, .adt _, h | .pair _ _, .ref _ _, h
  | .pair _ _, .refMut _ _, h | .pair _ _, .sum _ _, h
  | .left _ _, .bool, h | .left _ _, .int, h | .left _ _, .unit, h | .left _ _, .rawPtr _, h
  | .left _ _, .unsafeCell _, h | .left _ _, .adt _, h | .left _ _, .ref _ _, h
  | .left _ _, .refMut _ _, h | .left _ _, .pair _ _, h
  | .right _ _, .bool, h | .right _ _, .int, h | .right _ _, .unit, h | .right _ _, .rawPtr _, h
  | .right _ _, .unsafeCell _, h | .right _ _, .adt _, h | .right _ _, .ref _ _, h
  | .right _ _, .refMut _ _, h | .right _ _, .pair _ _, h
  | .symB _ _, _, h | .bot _, _, h | .loanMut _ _, _, h | .borrowMut _ _, _, h
  | .loanShr _ _, _, h | .borrowShr _ _, _, h | .borrowRes _ _, _, h | .ignored _, _, h => by
    simp [Val.hasPlainTy] at h

/-- Pure predicate matching `(r, ℓ)` shared borrows contributed by `(v, τ)` via `ProjInputNested` in `Ω`. -/
def valHasShrAt (Ω : State) (r : RegionVar) (ℓ : Loan) : Val → Ty → Bool
  | v, .pair τ₀ τ₁ =>
    match v with
    | .pair v₀ v₁ => valHasShrAt Ω r ℓ v₀ τ₀ || valHasShrAt Ω r ℓ v₁ τ₁
    | _ => Bool.false
  | v, .sum τ₀ τ₁ =>
    match v with
    | .left v₀ _ => valHasShrAt Ω r ℓ v₀ τ₀
    | .right v₁ _ => valHasShrAt Ω r ℓ v₁ τ₁
    | _ => Bool.false
  | v, .ref ρ' τ_in =>
    match v with
    | .borrowShr ℓ' _ =>
      ((r == ρ') && (ℓ == ℓ')) ||
      (if τ_in.hasBorrows && τ_in.canUnfoldShared then
        match Ω.findSharedLoanVal? ℓ' with
        | some v_shr => valHasShrAt Ω r ℓ v_shr τ_in
        | none => Bool.false
      else Bool.false)
    | _ => Bool.false
  | v, .refMut ρ' τ_in =>
    match v with
    | .borrowMut _ v_in =>
      if ρ' != r && τ_in.hasBorrows && τ_in.flatMut then
        valHasShrAt Ω r ℓ v_in τ_in
      else Bool.false
    | _ => Bool.false
  | _, _ => Bool.false

theorem valHasShrAt_eq_false_of_containsRegion_false {Ω : State} {r : RegionVar} {ℓ : Loan} :
    ∀ {v : Val} {τ : Ty}, τ.containsRegion r = Bool.false → valHasShrAt Ω r ℓ v τ = Bool.false := by
  intro v τ h
  induction τ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    cases v with
    | pair v₀ v₁ =>
      simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
      simp [valHasShrAt, ih₀ h.1, ih₁ h.2]
    | _ => rfl
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases v with
    | left v₀ _ =>
      simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
      exact ih₀ h.1
    | right v₁ _ =>
      simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
      exact ih₁ h.2
    | _ => rfl
  | ref ρ' τ_in ih =>
    cases v with
    | borrowShr ℓ' _ =>
      simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
      have hf : (r == ρ') = Bool.false := Bool.eq_false_iff.mpr fun hrb => by
        have heq := beq_iff_eq.mp hrb; subst heq; simp at h
      dsimp only [valHasShrAt]
      simp only [hf, Bool.false_and, Bool.false_or]
      split
      · cases Ω.findSharedLoanVal? ℓ' with
        | none => rfl
        | some v_shr => exact ih h.2
      · rfl
    | _ => rfl
  | refMut ρ' τ_in ih =>
    cases v with
    | borrowMut _ v_in =>
      simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
      dsimp only [valHasShrAt]
      split <;> simp [ih h.2]
    | _ => rfl
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl

theorem valHasShrAt_eq_false_of_hasBorrows_false {Ω : State} {r : RegionVar} {ℓ : Loan} :
    ∀ {v : Val} {τ : Ty}, τ.hasBorrows = Bool.false → valHasShrAt Ω r ℓ v τ = Bool.false := by
  intro v τ h
  induction τ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    cases v with
    | pair v₀ v₁ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
      simp [valHasShrAt, ih₀ h.1, ih₁ h.2]
    | _ => rfl
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases v with
    | left v₀ _ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
      exact ih₀ h.1
    | right v₁ _ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
      exact ih₁ h.2
    | _ => rfl
  | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at h
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl

theorem projInput_any_containsBorrowShrRes_eq_valHasShrAt {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {dir : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ dir projs → ∀ ℓ,
      (dir.flatMap Val.flattenProjInput).any (Val.containsBorrowShrRes ℓ) = valHasShrAt Ω r ℓ v τ
  | _, _, _, _, .ignore hnoReg, ℓ => by
    simp [valHasShrAt_eq_false_of_containsRegion_false hnoReg]
  | _, _, _, _, .pair h₀ h₁, ℓ => by
    simp [List.flatMap_append, List.any_append,
      projInput_any_containsBorrowShrRes_eq_valHasShrAt h₀ ℓ,
      projInput_any_containsBorrowShrRes_eq_valHasShrAt h₁ ℓ, valHasShrAt]
  | _, _, _, _, .sumLeft h₀ _ _, ℓ => projInput_any_containsBorrowShrRes_eq_valHasShrAt h₀ ℓ
  | _, _, _, _, .sumRight h₁ _ _, ℓ => projInput_any_containsBorrowShrRes_eq_valHasShrAt h₁ ℓ
  | _, _, _, _, .shared hnoBor, ℓ => by
    simp [Val.flattenProjInput, Val.containsBorrowShrRes, valHasShrAt, hnoBor]
  | _, _, _, _, .sharedOpaque (ρ_b := ρ_b) _ _ hbor _ hnoTopRef, ℓ => by
    have hunf_f := Ty.canUnfoldShared_false_of_hasBorrows_of_hasTopRef_false hbor hnoTopRef
    by_cases hrb : r == ρ_b
    · simp [hrb, Val.flattenProjInput, Val.containsBorrowShrRes, valHasShrAt, hunf_f]
    · simp [hrb, valHasShrAt, hunf_f]
  | _, _, _, _, .sharedNested (ℓ := ℓ') (ρ_b := ρ_b) hbor hunf _ hfind hinner, ℓ => by
    have hinner_eq := projInput_any_containsBorrowShrRes_eq_valHasShrAt hinner ℓ
    dsimp only [valHasShrAt]
    simp only [hbor, hunf, Bool.and_self, ↓reduceIte, hfind]
    rw [List.flatMap_append, List.any_append, hinner_eq]
    by_cases hrb : r == ρ_b <;> simp [hrb, Val.flattenProjInput, Val.containsBorrowShrRes]
  | _, _, _, _, .mut _, _ => by simp [Val.flattenProjInput, Val.containsBorrowShrRes, valHasShrAt]
  | _, _, _, _, .symProj (τ := τ) _ _ _ _ _, _ => by cases τ <;> rfl

theorem projInputNested_any_containsBorrowShrRes_eq_valHasShrAt {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r allowAny v τ dir nest projs pipe → ∀ ℓ,
      ((dir ++ nest).flatMap Val.flattenProjInput).any (Val.containsBorrowShrRes ℓ) = valHasShrAt Ω r ℓ v τ
  | _, _, _, _, _, _, _, .base h, ℓ => by
    simpa using projInput_any_containsBorrowShrRes_eq_valHasShrAt h ℓ
  | _, _, _, _, _, _, _, @ProjInputNested.pair _ _ _ _ _ _ _ dir₀ dir₁ nest₀ nest₁ _ _ _ _ h₀ h₁, ℓ => by
    have ha : (((dir₀ ++ dir₁) ++ (nest₀ ++ nest₁)).flatMap Val.flattenProjInput).any
          (Val.containsBorrowShrRes ℓ) =
        (((dir₀ ++ nest₀).flatMap Val.flattenProjInput).any (Val.containsBorrowShrRes ℓ) ||
         ((dir₁ ++ nest₁).flatMap Val.flattenProjInput).any (Val.containsBorrowShrRes ℓ)) := by
      simp only [List.flatMap_append, List.any_append, Bool.or_assoc]
      exact congrArg (_ || ·) (Bool.or_left_comm _ _ _)
    rw [ha, projInputNested_any_containsBorrowShrRes_eq_valHasShrAt h₀ ℓ,
      projInputNested_any_containsBorrowShrRes_eq_valHasShrAt h₁ ℓ]; rfl
  | _, _, _, _, _, _, _, .sumLeft h₀ _ _, ℓ =>
    projInputNested_any_containsBorrowShrRes_eq_valHasShrAt h₀ ℓ
  | _, _, _, _, _, _, _, .sumRight h₁ _ _, ℓ =>
    projInputNested_any_containsBorrowShrRes_eq_valHasShrAt h₁ ℓ
  | _, _, _, _, _, _, _, .mutNested (ρ' := ρ') (τ_in := τ_in) hbor hflat _ hinner, ℓ => by
    by_cases hrp : r == ρ'
    · have hrp_eq := beq_iff_eq.mp hrp; subst hrp_eq
      simp [Val.flattenProjInput, Val.containsBorrowShrRes, valHasShrAt]
    · have hrp_ne : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => hrp (beq_iff_eq.mpr h.symm)
      dsimp only [valHasShrAt]
      simp only [hrp, Bool.false_eq_true, ↓reduceIte, hrp_ne, Bool.true_and, hbor, hflat, List.nil_append]
      exact projInputNested_any_containsBorrowShrRes_eq_valHasShrAt hinner ℓ
  | _, _, _, _, _, _, _, .symProjInner (τ := τ) _ _ _ _, _ => by cases τ <;> rfl

theorem shrTokAt_append_ns (r : RegionVar)
    (xs ys : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) :
    shrTokAt r (xs ++ ys) = shrTokAt r xs ++ shrTokAt r ys := by
  simp [shrTokAt]

theorem projInput_isPlainVal_eq_nil {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {dir : List Val} {projs : List AbsProj},
      τ.hasBorrows = Bool.false → v.isPlainVal = Bool.true →
      ProjInput Ω r v τ dir projs → dir = [] ∧ projs = [] := by
  intro v τ dir projs hnb hp hpi
  induction hpi with
  | ignore _ => exact ⟨rfl, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    obtain ⟨rfl, rfl⟩ := ih₀ hnb.1 hp.1
    obtain ⟨rfl, rfl⟩ := ih₁ hnb.2 hp.2
    exact ⟨rfl, rfl⟩
  | sumLeft _ _ _ ih =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact ih hnb.1 hp
  | sumRight _ _ _ ih =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact ih hnb.2 hp
  | shared _ | sharedOpaque _ _ _ _ _ | sharedNested _ _ _ _ _ | «mut» _ =>
    simp [Ty.hasBorrows] at hnb
  | symProj _ _ _ _ _ => simp [Val.isPlainVal] at hp

theorem absProjShrOutputs_noProjBorrows_of_emp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar}
    {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} {ps : List AbsProj}
    {slots : List (Ty × LLBC.Val)}
    (hno : ∀ p ∈ ps, p.isProjBorrows = Bool.false) :
    rawShrTokBag (GF := GF) γt (shrTokAt r xs) ∗ concreteProjShr γt r slots ⊢
      absProjShrOutputs γt S_sym ps := by
  have hem : absProjShrOutputs (GF := GF) γt S_sym ps = iprop(emp) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have hp := hno p List.mem_cons_self
      cases p with
      | projBorrows _ _ _ => simp [AbsProj.isProjBorrows] at hp
      | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        exact ih fun q hq => hno q (List.mem_cons_of_mem _ hq)
  rw [hem]; exact BI.Affine.affine

private theorem hasRef_eq_false_of_hasTopRef_false_of_flatMut :
    ∀ {τ : Ty}, τ.hasTopRef = Bool.false → τ.flatMut = Bool.true → τ.hasRef = Bool.false
  | .pair _ _, htop, hf => by
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
    simp only [Ty.flatMut, Bool.and_eq_true] at hf
    simp [Ty.hasRef, hasRef_eq_false_of_hasTopRef_false_of_flatMut htop.1 hf.1,
      hasRef_eq_false_of_hasTopRef_false_of_flatMut htop.2 hf.2]
  | .sum _ _, htop, hf => by
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
    simp only [Ty.flatMut, Bool.and_eq_true] at hf
    simp [Ty.hasRef, hasRef_eq_false_of_hasTopRef_false_of_flatMut htop.1 hf.1,
      hasRef_eq_false_of_hasTopRef_false_of_flatMut htop.2 hf.2]
  | .ref _ _, htop, _ => by simp [Ty.hasTopRef] at htop
  | .refMut _ τ_in, _, hf => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at hf
    simp [Ty.hasRef, Ty.hasRef_eq_false_of_hasBorrows_false hf]
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _
  | .unsafeCell _, _, _ | .adt _, _, _ => rfl

private theorem hasRef_of_hasBorrows_of_canUnfoldShared :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.hasBorrows = Bool.true → τ.hasRef = Bool.true
  | .pair τ₀ τ₁, hu, hb => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hu
    simp only [Ty.hasBorrows, Bool.or_eq_true] at hb
    simp only [Ty.hasRef, Bool.or_eq_true]
    rcases hb with hb₀ | hb₁
    · exact .inl (hasRef_of_hasBorrows_of_canUnfoldShared hu.1 hb₀)
    · exact .inr (hasRef_of_hasBorrows_of_canUnfoldShared hu.2 hb₁)
  | .ref _ _, _, _ => rfl
  | .bool, _, hb | .int, _, hb | .unit, _, hb => by simp [Ty.hasBorrows] at hb
  | .rawPtr _, hu, _ | .refMut _ _, hu, _ | .sum _ _, hu, _
  | .unsafeCell _, hu, _ | .adt _, hu, _ => by simp [Ty.canUnfoldShared] at hu

private theorem projInput_projs_eq_nil_of_canUnfoldShared {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {dir : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ dir projs → τ.canUnfoldShared = Bool.true → projs = [] := by
  intro v τ dir projs hpi hunf
  induction hpi with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ => rfl
  | sharedNested _ hunf_in _ _ _ ih => exact ih hunf_in
  | «mut» _ | sumLeft _ _ _ _ | sumRight _ _ _ _ => simp [Ty.canUnfoldShared] at hunf
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    simp [ih₀ hunf.1, ih₁ hunf.2]
  | @symProj _ _ τ _ _ _ hhead _ =>
    cases τ <;> simp [Ty.isSymProjHead] at hhead <;> simp [Ty.canUnfoldShared] at hunf

private theorem shrPlainValTy_to_ownPlainValTy_of_canUnfoldShared :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal},
      τ.canUnfoldShared = Bool.true → τ.hasBorrows = Bool.false →
      ShrPlainValTy τ v_llbc hv → OwnPlainValTy τ v_llbc hv := by
  intro τ v_llbc hv hunf hnb hsp
  induction hsp with
  | bool b => exact .bool b
  | int n => exact .int n
  | unit => exact .unit
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .pair (ih₀ hunf.1 hnb.1) (ih₁ hunf.2 hnb.2)
  | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ | left _ _ | right _ _ =>
    simp [Ty.canUnfoldShared] at hunf

private theorem symTyMatchesShr_of_canUnfoldShared :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
      {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)},
      τ.canUnfoldShared = Bool.true →
      TyMatchesLLBC τ v_llbc hv →
      ShrTokMatch xs (llbcShrLeaves τ v_llbc hv) →
      SymTyMatchesShr τ v_llbc hv := by
  intro τ v_llbc hv xs hunf hm htok
  induction hm generalizing xs with
  | @plain τ' v_llbc' hv' hnb hown =>
    have hshr : ShrPlainValTy τ' v_llbc' hv' := by
      clear htok
      induction hown with
      | bool b => exact .bool b
      | int n => exact .int n
      | unit => exact .unit
      | pair _ _ ih₀ ih₁ =>
        simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        exact .pair (ih₀ hnb.1 hunf.1) (ih₁ hnb.2 hunf.2)
      | rawPtr _ _ _ | unsafeCell _ | adt _ _ | left _ _ | right _ _ =>
        simp [Ty.canUnfoldShared] at hunf
    exact SymTyMatchesShr.of_shrPlainValTy hshr
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    simp only [llbcShrLeaves] at htok
    obtain ⟨xs₀, xs₁, _, htok₀, htok₁⟩ := htok.split_append
    exact .pair (ih₀ hunf.1 htok₀) (ih₁ hunf.2 htok₁)
  | @shr _ _ _ _ hnoBor =>
    cases xs with
    | nil => simp [llbcShrLeaves] at htok
    | cons _ _ =>
      rw [llbcShrLeaves, ShrTokMatch_cons_cons] at htok
      simp only [hnoBor, Bool.false_eq_true, ↓reduceIte] at htok
      exact .ref htok.2.2.1.valHasType
  | shrProj _ _ hdt => exact .ref hdt
  | «mut» _ _ | mutProj _ _ _ | left _ _ | right _ _ | adt _ _ _ _ =>
    simp [Ty.canUnfoldShared] at hunf

private theorem perm_assoc_comm_2 {α : Type _} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simp only [List.append_assoc]
  apply List.Perm.append_left
  rw [← List.append_assoc b c d, ← List.append_assoc c b d]
  exact List.Perm.append_right d List.perm_append_comm

private theorem perm_pair_nested_extract {α : Type _} (e₀ e₁ p₀ p₁ s₀ s₁ : List α) :
    (((e₀ ++ p₀) ++ s₀) ++ ((e₁ ++ p₁) ++ s₁)).Perm (((e₀ ++ e₁) ++ (p₀ ++ p₁)) ++ (s₀ ++ s₁)) := by
  refine (perm_assoc_comm_2 (e₀ ++ p₀) s₀ (e₁ ++ p₁) s₁).trans ?_
  exact List.Perm.append_right (s₀ ++ s₁) (perm_assoc_comm_2 e₀ p₀ e₁ p₁)

private theorem containsLoanShr_of_insideStaticAbs_of_lookup {Ω : LLBCSharp.State}
    {ℓ : Loan} :
    ∀ {h : Hole} {u : Val},
      h.insideStaticAbs Ω = Bool.true →
      Ω.lookup h = some u →
      u.containsLoanShr ℓ = Bool.true →
      ∃ A ∈ Ω.abs, A.isStatic = Bool.true ∧ A.containsLoanShr ℓ = Bool.true
  | .id _, _, hin, _, _ => by simp [Hole.insideStaticAbs, Hole.absId?] at hin
  | .abs absId idx, u, hin, hlook, hu => by
    simp only [Hole.insideStaticAbs, Hole.absId?, Option.bind_some, LLBCSharp.State.lookup] at hin hlook
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hin
    | some A =>
      simp only [hfind] at hin hlook
      exact ⟨A, List.mem_of_find?_eq_some hfind, hin,
        List.any_eq_true.mpr ⟨u, List.mem_of_getElem? hlook, hu⟩⟩
  | .step h₀ δ, u, hin, hlook, hu => by
    have hin₀ : h₀.insideStaticAbs Ω = Bool.true := hin
    cases δ <;> simp only [LLBCSharp.State.lookup] at hlook <;>
      split at hlook <;> try contradiction
    all_goals
      injection hlook with heq; subst heq
      exact containsLoanShr_of_insideStaticAbs_of_lookup hin₀ ‹_›
        (by simp [Val.containsLoanShr, hu])

private theorem wellTypedArg_canUnfoldShared_pool_extract {γt : LLBC.ThreadId}
    {Ω : LLBCSharp.State} {regions : List RegionVar}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ_s : DataEnv}
    (hval : ∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ_s v_shr u_pl hv_s S_sym)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    {ls_pool : List Loan} (hls_nd : ls_pool.Nodup)
    {v : Val} {τ : Ty} (hwt : WellTypedArg Ω regions v τ) :
    τ.canUnfoldShared = Bool.true →
    ∀ {f_work : FracMap} {v_llbc : LLBC.Val} {hv : DataVal},
      (∀ ℓ, (f_work ℓ).isSome = Bool.true → ℓ ∈ ls_pool) →
      (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_work ℓ)) →
      ValMatchesLLBCShr L S ρ_s v v_llbc hv S_sym →
      shrTokBag (GF := GF) γt L S f_work ls_pool ⊢
        ∃ (poolInShrs : List (RegionVar × Loan × PosFrac × LLBC.Val))
          (allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
          (f_work' : FracMap),
          ⌜TyMatchesLLBC τ v_llbc hv ∧
            ShrTokMatch allShrs (llbcShrLeaves τ v_llbc hv) ∧
            allShrs.Perm (poolInShrs.map fun x => (x.1, L x.2.1, x.2.2)) ∧
            f_work = FracMap.add (shrFoldNested poolInShrs) f_work' ∧
            (∀ ℓ, (f_work' ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
            (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_work' ℓ)) ∧
            (∀ x ∈ poolInShrs,
              (x.1 ∈ regions ∨
                (x.1 = staticRegion ∧ ∃ A ∈ Ω.abs, A.isStatic = Bool.true ∧ A.containsLoanShr x.2.1 = Bool.true)) ∧
              τ.containsRegion x.1 = Bool.true ∧
              Ω.containsLoanShr x.2.1 ∧ ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) ∧
            (∀ r ℓ, valHasShrAt Ω r ℓ v τ = Bool.true ↔
              ∃ x ∈ poolInShrs, x.1 = r ∧ x.2.1 = ℓ)⌝ ∗
          rawShrTokBag γt (allShrs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          shrTokBag γt L S f_work' ls_pool := by
  induction hwt with
  | @symbolic v τ hnoBor hplain _ hty =>
    intro hunf f_work v_llbc hv hf_cov hf_pos hvm
    have hp := Val.hasPlainTy_iff.mpr ⟨hplain, hty⟩
    have hsp := valMatchesLLBCShr_shrPlainValTy_of_hasPlainTy_ns hp hvm
    have hown := shrPlainValTy_to_ownPlainValTy_of_canUnfoldShared hunf hnoBor hsp
    iintro Hbag
    iexists [], [], f_work
    isplitl []
    · ipureintro
      refine ⟨.plain hnoBor hown, ?_, .nil, by simp [shrFoldNested, FracMap.empty_add],
        hf_cov, hf_pos, (fun _ hx => by cases hx), fun r ℓ => ?_⟩
      · rw [llbcShrLeaves_eq_nil_of_hasBorrows_false hnoBor]; exact .nil
      · simp only [List.not_mem_nil, _root_.false_and, exists_false, iff_false]
        rw [valHasShrAt_eq_false_of_hasBorrows_false hnoBor]; simp
    · isplitl []
      · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
      · iexact Hbag
  | @pair v₀ v₁ τ₀ τ₁ h₀ h₁ ih₀ ih₁ =>
    intro hunf f_work v_llbc hv hf_cov hf_pos hvm
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    rcases hvm with ⟨v₀_llbc, v₁_llbc, hv₀, hv₁, rfl, rfl, hvm₀, hvm₁⟩
    iintro Hbag
    icases (ih₀ hunf.1 hf_cov hf_pos hvm₀) $$ Hbag with
      ⟨%in₀, %all₀, %f_work₁, ⟨%hm₀, %hsm₀, %hp₀, %hf₀, %hcov₁, %hpos₁, %hin₀, %hsr₀⟩, Hraw₀, Hbag₁⟩
    icases (ih₁ hunf.2 hcov₁ hpos₁ hvm₁) $$ Hbag₁ with
      ⟨%in₁, %all₁, %f_work₂, ⟨%hm₁, %hsm₁, %hp₁, %hf₁, %hcov₂, %hpos₂, %hin₁, %hsr₁⟩, Hraw₁, Hbag₂⟩
    iexists (in₀ ++ in₁), (all₀ ++ all₁), f_work₂
    isplitl []
    · ipureintro
      refine ⟨.pair hm₀ hm₁, ShrTokMatch.append hsm₀ hsm₁, ?_, ?_, hcov₂, hpos₂, ?_, fun r ℓ => ?_⟩
      · rw [List.map_append]; exact List.Perm.append hp₀ hp₁
      · rw [shrFoldNested_append, FracMap.add_assoc, ← hf₁, ← hf₀]
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · obtain ⟨h1, h2, h3⟩ := hin₀ x h; exact ⟨h1, by simp [Ty.containsRegion, h2], h3⟩
        · obtain ⟨h1, h2, h3⟩ := hin₁ x h; exact ⟨h1, by simp [Ty.containsRegion, h2], h3⟩
      · simp only [valHasShrAt, Bool.or_eq_true, hsr₀ r ℓ, hsr₁ r ℓ]
        constructor
        · rintro (⟨x, hx, h1, h2⟩ | ⟨x, hx, h1, h2⟩)
          · exact ⟨x, List.mem_append_left _ hx, h1, h2⟩
          · exact ⟨x, List.mem_append_right _ hx, h1, h2⟩
        · rintro ⟨x, hx, h1, h2⟩
          rcases List.mem_append.mp hx with h | h
          · exact .inl ⟨x, h, h1, h2⟩
          · exact .inr ⟨x, h, h1, h2⟩
    · isplitl [Hraw₀ Hraw₁]
      · rw [List.map_append]
        iapply (rawShrTokBag_append_ns
          (all₀.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2))
          (all₁.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2))).mpr
        iframe Hraw₀ Hraw₁
      · iexact Hbag₂
  | sumLeft _ _ _ | sumRight _ _ _ | «mut» _ _ _ _ _ | staticMut _ _ _ _ _ _ _ _ =>
    intro hunf; simp [Ty.canUnfoldShared] at hunf
  | @symProj _ _ τ _ _ _ _ hhead _ _ =>
    intro hunf
    cases τ <;> first | (simp [Ty.isSymProjHead] at hhead; done) | simp [Ty.canUnfoldShared] at hunf
  | @sharedOpaque _ _ _ τ_in _ _ _ _ hbor _ _ _ _ _ hnoTopRef =>
    intro hunf
    rw [Ty.canUnfoldShared] at hunf
    rw [Ty.canUnfoldShared_hasBorrows_eq_hasTopRef hunf, hnoTopRef] at hbor
    cases hbor
  | @shared ℓ ρ' τ h_loan v_shr hmem_reg hnoBor hloan hplain _ hty =>
    intro _ f_work v_llbc hv hf_cov hf_pos hvm
    rcases hvm with ⟨u_s, rfl, hS_s⟩
    have hfind := State.findSharedLoanVal?_of_lookup_loanShr (huniq ℓ) hloan (hall.uniqueAbsIn h_loan)
    obtain ⟨u_pl, hv_s, hS', hm'⟩ := hval ℓ v_shr hfind
    rw [hS_s] at hS'; cases hS'
    have hpt := valMatchesLLBCShr_shrPlainValTy_of_hasPlainTy_ns (Val.hasPlainTy_iff.mpr ⟨hplain, hty⟩) hm'
    have hcon : Ω.containsLoanShr ℓ :=
      (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr]))
    iintro Hbag
    icases (shrTokBag_split_half_pos γt L S (hf_pos ℓ hcon) hls_nd hf_cov) $$ Hbag with
      ⟨%q, %hfq, Htok, Hbag'⟩
    irevert Htok; dsimp only [optShrTok]; iintro ⟨%a_pl, %u', %hv', %hS', Hshr, Haddr⟩
    rw [hS_s] at hS'; cases hS'
    let f_work' : FracMap := fun ℓ' => if ℓ' == ℓ then some q.half.toShrFrac else f_work ℓ'
    have hadd_eq : f_work = FracMap.add (shrFoldNested [(ρ', ℓ, q.half, u_s)]) f_work' := by
      have hsf : shrFoldNested [(ρ', ℓ, q.half, u_s)] = FracMap.single ℓ q.half.toShrFrac := by
        simp [shrFoldNested, FracMap.add_empty]
      rw [hsf]
      funext ℓ'
      dsimp only [FracMap.add, FracMap.single, f_work']
      by_cases he : ℓ' = ℓ
      · subst he; simp only [beq_self_eq_true, ↓reduceIte, hfq, PosFrac.half_toShrFrac]
        exact (optQpAdd_half_self (some q.toShrFrac)).symm
      · have hne : (ℓ' == ℓ) = Bool.false := beq_false_of_ne he
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        cases f_work ℓ' <;> rfl
    have hcov' : ∀ ℓ', (f_work' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' hs => by
      dsimp only [f_work'] at hs
      by_cases he : ℓ' = ℓ
      · subst he; exact hf_cov ℓ' (by rw [hfq]; rfl)
      · have hne : (ℓ' == ℓ) = Bool.false := beq_false_of_ne he
        rw [hne] at hs; exact hf_cov ℓ' hs
    have hpos' : ∀ ℓ', Ω.containsLoanShr ℓ' → optFracIsPos (f_work' ℓ') := fun ℓ' hc => by
      dsimp only [f_work']
      by_cases he : ℓ' = ℓ
      · subst he; simp only [beq_self_eq_true, ↓reduceIte]; exact optFracIsPos_some_toShrFrac q.half
      · have hne : (ℓ' == ℓ) = Bool.false := beq_false_of_ne he
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hf_pos ℓ' hc
    iexists [(ρ', ℓ, q.half, u_s)], [(ρ', L ℓ, q.half, u_s)], f_work'
    isplitl []
    · ipureintro
      refine ⟨.shr hnoBor, ?_, by simp, hadd_eq, hcov', hpos', ?_, fun r ℓ' => ?_⟩
      · dsimp only [llbcShrLeaves]
        rw [ShrTokMatch_cons_cons]
        exact ⟨rfl, rfl, by simp [hnoBor, hpt], hpt.sizeof_eq,
          by simp [Ty.hasRef_eq_false_of_hasBorrows_false hnoBor]⟩
      · intro x hx; rw [List.mem_singleton] at hx; subst hx
        exact ⟨Or.inl hmem_reg, by simp [Ty.containsRegion], hcon, _, hS_s⟩
      · dsimp only [valHasShrAt]
        simp only [hnoBor, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false,
          Bool.and_eq_true, beq_iff_eq, List.mem_singleton, exists_eq_left]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    · isplitl [Hshr Haddr]
      · dsimp only [List.map, rawShrTokBag, rawShrTok]
        isplitl [Hshr Haddr]; · iexists a_pl; iframe Hshr Haddr
        · ipureintro; trivial
      · iexact Hbag'
  | @staticShared ℓ τ h_loan v_shr hnoBor hinStatic hloan hplain _ hty _ =>
    intro _ f_work v_llbc hv hf_cov hf_pos hvm
    rcases hvm with ⟨u_s, rfl, hS_s⟩
    have hfind := State.findSharedLoanVal?_of_lookup_loanShr (huniq ℓ) hloan (hall.uniqueAbsIn h_loan)
    obtain ⟨u_pl, hv_s, hS', hm'⟩ := hval ℓ v_shr hfind
    rw [hS_s] at hS'; cases hS'
    have hpt := valMatchesLLBCShr_shrPlainValTy_of_hasPlainTy_ns (Val.hasPlainTy_iff.mpr ⟨hplain, hty⟩) hm'
    have hcon : Ω.containsLoanShr ℓ :=
      (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr]))
    obtain ⟨A, hA, hstatic, hA_con⟩ :=
      containsLoanShr_of_insideStaticAbs_of_lookup (ℓ := ℓ) hinStatic hloan (by simp [Val.containsLoanShr])
    iintro Hbag
    icases (shrTokBag_split_half_pos γt L S (hf_pos ℓ hcon) hls_nd hf_cov) $$ Hbag with
      ⟨%q, %hfq, Htok, Hbag'⟩
    irevert Htok; dsimp only [optShrTok]; iintro ⟨%a_pl, %u', %hv', %hS', Hshr, Haddr⟩
    rw [hS_s] at hS'; cases hS'
    let f_work' : FracMap := fun ℓ' => if ℓ' == ℓ then some q.half.toShrFrac else f_work ℓ'
    have hadd_eq : f_work = FracMap.add (shrFoldNested [(staticRegion, ℓ, q.half, u_s)]) f_work' := by
      have hsf : shrFoldNested [(staticRegion, ℓ, q.half, u_s)] = FracMap.single ℓ q.half.toShrFrac := by
        simp [shrFoldNested, FracMap.add_empty]
      rw [hsf]
      funext ℓ'
      dsimp only [FracMap.add, FracMap.single, f_work']
      by_cases he : ℓ' = ℓ
      · subst he; simp only [beq_self_eq_true, ↓reduceIte, hfq, PosFrac.half_toShrFrac]
        exact (optQpAdd_half_self (some q.toShrFrac)).symm
      · have hne : (ℓ' == ℓ) = Bool.false := beq_false_of_ne he
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        cases f_work ℓ' <;> rfl
    have hcov' : ∀ ℓ', (f_work' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' hs => by
      dsimp only [f_work'] at hs
      by_cases he : ℓ' = ℓ
      · subst he; exact hf_cov ℓ' (by rw [hfq]; rfl)
      · have hne : (ℓ' == ℓ) = Bool.false := beq_false_of_ne he
        rw [hne] at hs; exact hf_cov ℓ' hs
    have hpos' : ∀ ℓ', Ω.containsLoanShr ℓ' → optFracIsPos (f_work' ℓ') := fun ℓ' hc => by
      dsimp only [f_work']
      by_cases he : ℓ' = ℓ
      · subst he; simp only [beq_self_eq_true, ↓reduceIte]; exact optFracIsPos_some_toShrFrac q.half
      · have hne : (ℓ' == ℓ) = Bool.false := beq_false_of_ne he
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hf_pos ℓ' hc
    iexists [(staticRegion, ℓ, q.half, u_s)], [(staticRegion, L ℓ, q.half, u_s)], f_work'
    isplitl []
    · ipureintro
      refine ⟨.shr hnoBor, ?_, by simp, hadd_eq, hcov', hpos', ?_, fun r ℓ' => ?_⟩
      · dsimp only [llbcShrLeaves]
        rw [ShrTokMatch_cons_cons]
        exact ⟨rfl, rfl, by simp [hnoBor, hpt], hpt.sizeof_eq,
          by simp [Ty.hasRef_eq_false_of_hasBorrows_false hnoBor]⟩
      · intro x hx; rw [List.mem_singleton] at hx; subst hx
        exact ⟨Or.inr ⟨rfl, A, hA, hstatic, hA_con⟩,
          by simp [Ty.containsRegion], hcon, _, hS_s⟩
      · dsimp only [valHasShrAt]
        simp only [hnoBor, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false,
          Bool.and_eq_true, beq_iff_eq, List.mem_singleton, exists_eq_left]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    · isplitl [Hshr Haddr]
      · dsimp only [List.map, rawShrTokBag, rawShrTok]
        isplitl [Hshr Haddr]; · iexists a_pl; iframe Hshr Haddr
        · ipureintro; trivial
      · iexact Hbag'
  | @sharedNested ℓ ρ_b τ_b τ_in h_loan v_shr hmem_reg hbor hunf_in hloan hinner _ ih =>
    intro _ f_work v_llbc hv hf_cov hf_pos hvm
    rcases hvm with ⟨u_s, rfl, hS_s⟩
    have hfind := State.findSharedLoanVal?_of_lookup_loanShr (huniq ℓ) hloan (hall.uniqueAbsIn h_loan)
    obtain ⟨u_pl, hv_s, hS', hm'⟩ := hval ℓ v_shr hfind
    rw [hS_s] at hS'; cases hS'
    have hcon : Ω.containsLoanShr ℓ :=
      (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr]))
    have hcov_h : ∀ ℓ', (f_work.half ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' hs =>
      hf_cov ℓ' (by cases hw : f_work ℓ' <;> simp_all [FracMap.half])
    have hpos_h : ∀ ℓ', Ω.containsLoanShr ℓ' → optFracIsPos (f_work.half ℓ') := fun ℓ' hc =>
      optFracIsPos_map_half (hf_pos ℓ' hc)
    iintro Hbag
    rw [show f_work = FracMap.add f_work.half f_work.half from (FracMap.half_add_half f_work).symm]
    icases (shrTokBag_add (GF := GF) γt L S f_work.half f_work.half ls_pool).mp $$ Hbag with
      ⟨Hbag_l, Hbag_r⟩
    icases (shrTokBag_split_half_pos γt L S (hpos_h ℓ hcon) hls_nd hcov_h) $$ Hbag_l with
      ⟨%q, %hfq, Htok, Hbag_l'⟩
    irevert Htok; dsimp only [optShrTok]; iintro ⟨%a_pl, %u', %hv', %hS', Hshr, Haddr⟩
    rw [hS_s] at hS'; cases hS'
    icases (ih hunf_in hcov_h hpos_h hm') $$ Hbag_r with
      ⟨%in_sub, %all_sub, %f_right', ⟨%hm_in, %hsm_sub, %hp_sub, %hf_sub, %hcov_r, %hpos_r, %hin_sub, %hsr_sub⟩,
        Hraw_sub, Hbag_r'⟩
    let f_left' : FracMap := fun ℓ' => if ℓ' == ℓ then some q.half.toShrFrac else f_work.half ℓ'
    let f_work' : FracMap := FracMap.add f_left' f_right'
    have hsym_in := symTyMatchesShr_of_canUnfoldShared hunf_in hm_in hsm_sub
    have hflat_in := Ty.canUnfoldShared_flatMut hunf_in
    have href_in := hasRef_of_hasBorrows_of_canUnfoldShared hunf_in hbor
    have hadd_left : f_work.half = FracMap.add (FracMap.single ℓ q.half.toShrFrac) f_left' := by
      funext ℓ'
      dsimp only [FracMap.add, FracMap.single, f_left']
      by_cases he : ℓ' = ℓ
      · subst he; simp only [beq_self_eq_true, ↓reduceIte, hfq, PosFrac.half_toShrFrac]
        exact (optQpAdd_half_self (some q.toShrFrac)).symm
      · have hne : (ℓ' == ℓ) = Bool.false := beq_false_of_ne he
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        cases f_work.half ℓ' <;> rfl
    have hadd_eq : FracMap.add f_work.half f_work.half =
        FracMap.add (shrFoldNested ((ρ_b, ℓ, q.half, u_s) :: in_sub)) f_work' := by
      have hfold : shrFoldNested ((ρ_b, ℓ, q.half, u_s) :: in_sub) =
          FracMap.add (FracMap.single ℓ q.half.toShrFrac) (shrFoldNested in_sub) := rfl
      have hl : FracMap.add f_work.half f_work.half =
          FracMap.add (FracMap.add (FracMap.single ℓ q.half.toShrFrac) f_left')
            (FracMap.add (shrFoldNested in_sub) f_right') := by
        rw [← hadd_left, ← hf_sub]
      rw [hl, hfold]
      dsimp only [f_work']
      rw [FracMap.add_assoc, FracMap.add_assoc]
      congr 1
      rw [← FracMap.add_assoc f_left' (shrFoldNested in_sub) f_right',
        FracMap.add_comm f_left' (shrFoldNested in_sub),
        FracMap.add_assoc (shrFoldNested in_sub) f_left' f_right']
    have hcov' : ∀ ℓ', (f_work' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' hs => by
      dsimp only [f_work'] at hs
      rw [FracMap.isSome_add, Bool.or_eq_true] at hs
      rcases hs with hsl | hsr
      · dsimp only [f_left'] at hsl
        by_cases he : ℓ' = ℓ
        · subst he; exact hcov_h ℓ' (by rw [hfq]; rfl)
        · have hne : (ℓ' == ℓ) = Bool.false := beq_false_of_ne he
          rw [hne] at hsl; exact hcov_h ℓ' hsl
      · exact hcov_r ℓ' hsr
    have hpos' : ∀ ℓ', Ω.containsLoanShr ℓ' → optFracIsPos (f_work' ℓ') := fun ℓ' hc => by
      dsimp only [f_work']
      apply optFracIsPos_add_left
      dsimp only [f_left']
      by_cases he : ℓ' = ℓ
      · subst he; simp only [beq_self_eq_true, ↓reduceIte]; exact optFracIsPos_some_toShrFrac q.half
      · have hne : (ℓ' == ℓ) = Bool.false := beq_false_of_ne he
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hpos_h ℓ' hc
    iexists ((ρ_b, ℓ, q.half, u_s) :: in_sub), ((ρ_b, L ℓ, q.half, u_s) :: all_sub), f_work'
    isplitl []
    · ipureintro
      refine ⟨.shrProj hbor hflat_in hsym_in.valHasType, ?_, List.Perm.cons _ hp_sub,
        hadd_eq, hcov', hpos', ?_, fun r ℓ' => ?_⟩
      · dsimp only [llbcShrLeaves]
        rw [ShrTokMatch_cons_cons]
        refine ⟨rfl, rfl, by simp [hbor, hsym_in, hflat_in], hm_in.sizeof_eq, ?_⟩
        simp only [href_in, ↓reduceIte]
        rw [ShrTokMatch_splitCallShrFor_eq_some_of_shr hsym_in hsm_sub]
        exact ⟨hsm_sub, ShrTokMatch.nil⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx_sub
        · exact ⟨Or.inl hmem_reg, by simp [Ty.containsRegion], hcon, _, hS_s⟩
        · obtain ⟨h1, h2, h3⟩ := hin_sub x hx_sub
          exact ⟨h1, by simp [Ty.containsRegion, h2], h3⟩
      · dsimp only [valHasShrAt]
        simp only [hbor, hunf_in, Bool.and_self, ↓reduceIte, hfind, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq, List.mem_cons, hsr_sub r ℓ']
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨x, hx, h1, h2⟩)
          · exact ⟨_, .inl rfl, rfl, rfl⟩
          · exact ⟨x, .inr hx, h1, h2⟩
        · rintro ⟨x, (rfl | hx), h1, h2⟩
          · exact .inl ⟨h1.symm, h2.symm⟩
          · exact .inr ⟨x, hx, h1, h2⟩
    · isplitl [Hshr Haddr Hraw_sub]
      · dsimp only [List.map, rawShrTokBag, rawShrTok]
        isplitl [Hshr Haddr]; · iexists a_pl; iframe Hshr Haddr
        · iexact Hraw_sub
      · iapply (shrTokBag_add (GF := GF) γt L S f_left' f_right' ls_pool).mpr
        iframe Hbag_l' Hbag_r'

theorem ownValFrac_wellTypedArg_extract_ns {γt : LLBC.ThreadId} {Ω : LLBCSharp.State}
    {regions : List RegionVar}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ_s : DataEnv}
    (hval : ∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ_s v_shr u_pl hv_s S_sym)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    {ls_pool : List Loan} (hls_nd : ls_pool.Nodup)
    {v : Val} {τ : Ty} (hwt : WellTypedArg Ω regions v τ) :
    ∀ {f f_pool : FracMap} {v_llbc : LLBC.Val} {hv : DataVal},
      (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) →
      (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) →
      OwnValFrac (GF := GF) γt L S ρ f v v_llbc hv S_sym ∗
      symRawShrBagOf γt S_sym (valAllSymBs v) ∗
      shrTokBag (GF := GF) γt L S f_pool ls_pool ⊢
        ∃ (envInShrs poolInShrs : List (RegionVar × Loan × PosFrac × LLBC.Val))
          (symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
          (f_pool' : FracMap),
          ⌜TyMatchesLLBC τ v_llbc hv ∧
            ShrTokMatch allShrs (llbcShrLeaves τ v_llbc hv) ∧
            allShrs.Perm ((envInShrs ++ poolInShrs).map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs) ∧
            f = shrFoldNested envInShrs ∧
            f_pool = FracMap.add (shrFoldNested poolInShrs) f_pool' ∧
            (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
            (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
            (∀ x ∈ envInShrs ++ poolInShrs,
              (x.1 ∈ regions ∨
                (x.1 = staticRegion ∧ ∃ A ∈ Ω.abs, A.isStatic = Bool.true ∧ A.containsLoanShr x.2.1 = Bool.true)) ∧
              τ.containsRegion x.1 = Bool.true ∧
              Ω.containsLoanShr x.2.1 ∧ ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) ∧
            (∀ x ∈ symShrs, x.1 ∈ regions) ∧
            (∀ r ℓ, valHasShrAt Ω r ℓ v τ = Bool.true ↔
              ∃ x ∈ envInShrs ++ poolInShrs, x.1 = r ∧ x.2.1 = ℓ) ∧
            (∀ r dir projs, ProjInput Ω r v τ dir projs →
              rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
                concreteProjShr γt r (adtShrSlotsAt r τ v_llbc) ⊢
                absProjShrOutputs γt S_sym projs)⌝ ∗
          rawShrTokBag γt (allShrs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          shrTokBag (GF := GF) γt L S f_pool' ls_pool := by
  induction hwt with
  | @symbolic v τ hnoBor hplain _ hty =>
    intro f f_pool v_llbc hv hf_cov hf_pos
    have hp := Val.hasPlainTy_iff.mpr ⟨hplain, hty⟩
    have hsb_nil : valAllSymBs v = [] := valAllSymBs_eq_nil_of_hasPlainTy_ns hp
    rw [hsb_nil]
    dsimp only [OwnValFrac, symRawShrBagOf]
    iintro ⟨⟨%fl, Hvf⟩, _, Hpool⟩
    ihave %hown := OwnValLoanFrac.ownPlainValTy_of_hasPlainTy hp $$ Hvf
    rcases hown with ⟨hown, rfl, _⟩
    iexists [], [], [], [], f_pool
    isplitl []
    · ipureintro
      refine ⟨.plain hnoBor hown, ?_, .nil, rfl, by simp [shrFoldNested, FracMap.empty_add],
        hf_cov, hf_pos, (fun _ hx => by cases hx), (fun _ hx => by cases hx),
        fun r ℓ => ?_, fun r dir projs hpi => ?_⟩
      · rw [llbcShrLeaves_eq_nil_of_hasBorrows_false hnoBor]; exact .nil
      · simp only [List.append_nil, List.not_mem_nil, _root_.false_and, exists_false, iff_false]
        rw [valHasShrAt_eq_false_of_hasBorrows_false hnoBor]; simp
      · rw [(projInput_isPlainVal_eq_nil hnoBor hplain hpi).2]
        exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
    · isplitl []
      · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
      · iexact Hpool
  | @pair v₀ v₁ τ₀ τ₁ h₀ h₁ ih₀ ih₁ =>
    intro f f_pool v_llbc hv hf_cov hf_pos
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %v_llbc₀, %v_llbc₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁,
      ⟨%hveq, %hheq, %hfeq, %_⟩, H₀, H₁⟩, Hsb, Hpool⟩
    subst hveq hheq hfeq
    icases (symRawShrBagOf_append (GF := GF) (γt := γt) (valAllSymBs v₀) (valAllSymBs v₁)).mp $$ Hsb with
      ⟨Hsb₀, Hsb₁⟩
    ihave H₀_ex := (ih₀ hf_cov hf_pos) $$ [H₀ Hsb₀ Hpool]
    · isplitl [H₀]
      · unfold OwnValFrac; iexists fl₀; iexact H₀
      · isplitl [Hsb₀]; · iexact Hsb₀
        · iexact Hpool
    icases H₀_ex with ⟨%env₀, %pool₀, %sym₀, %all₀, %f_pool₁,
      ⟨%hm₀, %hsm₀, %hp₀, %hf₀, %hfp₀, %hcov₁, %hpos₁, %hin₀, %hsym₀, %hsr₀, %hsh₀⟩, Hraw₀, Hpool₁⟩
    ihave H₁_ex := (ih₁ hcov₁ hpos₁) $$ [H₁ Hsb₁ Hpool₁]
    · isplitl [H₁]
      · unfold OwnValFrac; iexists fl₁; iexact H₁
      · isplitl [Hsb₁]; · iexact Hsb₁
        · iexact Hpool₁
    icases H₁_ex with ⟨%env₁, %pool₁, %sym₁, %all₁, %f_pool₂,
      ⟨%hm₁, %hsm₁, %hp₁, %hf₁, %hfp₁, %hcov₂, %hpos₂, %hin₁, %hsym₁, %hsr₁, %hsh₁⟩, Hraw₁, Hpool₂⟩
    iexists (env₀ ++ env₁), (pool₀ ++ pool₁), (sym₀ ++ sym₁), (all₀ ++ all₁), f_pool₂
    isplitl []
    · ipureintro
      refine ⟨.pair hm₀ hm₁, ShrTokMatch.append hsm₀ hsm₁, ?_, ?_, ?_, hcov₂, hpos₂, ?_, ?_,
        fun r ℓ => ?_, fun r dir projs hpi => ?_⟩
      · have hp₀' : all₀.Perm ((env₀.map (fun x => (x.1, L x.2.1, x.2.2)) ++
            pool₀.map (fun x => (x.1, L x.2.1, x.2.2))) ++ sym₀) := by
          simpa only [List.map_append] using hp₀
        have hp₁' : all₁.Perm ((env₁.map (fun x => (x.1, L x.2.1, x.2.2)) ++
            pool₁.map (fun x => (x.1, L x.2.1, x.2.2))) ++ sym₁) := by
          simpa only [List.map_append] using hp₁
        simp only [List.map_append]
        exact (List.Perm.append hp₀' hp₁').trans (perm_pair_nested_extract _ _ _ _ _ _)
      · rw [shrFoldNested_append, hf₀, hf₁]
      · rw [shrFoldNested_append, FracMap.add_assoc, ← hfp₁, ← hfp₀]
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · rcases List.mem_append.mp h with h' | h'
          · obtain ⟨h1, h2, h3⟩ := hin₀ x (List.mem_append_left _ h')
            exact ⟨h1, by simp [Ty.containsRegion, h2], h3⟩
          · obtain ⟨h1, h2, h3⟩ := hin₁ x (List.mem_append_left _ h')
            exact ⟨h1, by simp [Ty.containsRegion, h2], h3⟩
        · rcases List.mem_append.mp h with h' | h'
          · obtain ⟨h1, h2, h3⟩ := hin₀ x (List.mem_append_right _ h')
            exact ⟨h1, by simp [Ty.containsRegion, h2], h3⟩
          · obtain ⟨h1, h2, h3⟩ := hin₁ x (List.mem_append_right _ h')
            exact ⟨h1, by simp [Ty.containsRegion, h2], h3⟩
      · intro x hx; rcases List.mem_append.mp hx with h | h; exact hsym₀ x h; exact hsym₁ x h
      · simp only [valHasShrAt, Bool.or_eq_true, hsr₀ r ℓ, hsr₁ r ℓ, List.mem_append]
        constructor
        · rintro (⟨x, h | h, h1, h2⟩ | ⟨x, h | h, h1, h2⟩)
          · exact ⟨x, .inl (.inl h), h1, h2⟩
          · exact ⟨x, .inr (.inl h), h1, h2⟩
          · exact ⟨x, .inl (.inr h), h1, h2⟩
          · exact ⟨x, .inr (.inr h), h1, h2⟩
        · rintro ⟨x, hx, h1, h2⟩
          rcases hx with (h | h) | (h | h)
          · exact .inl ⟨x, .inl h, h1, h2⟩
          · exact .inr ⟨x, .inl h, h1, h2⟩
          · exact .inl ⟨x, .inr h, h1, h2⟩
          · exact .inr ⟨x, .inr h, h1, h2⟩
      · cases hpi with
        | ignore _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
        | pair hp0 hp1 =>
          dsimp only [adtShrSlotsAt]
          rw [shrTokAt_append_ns]
          iintro ⟨Hshr, Hcp⟩
          icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) (shrTokAt r sym₀) (shrTokAt r sym₁)).mp $$ Hshr with
            ⟨Hshr₀, Hshr₁⟩
          icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
            (adtShrSlotsAt r τ₀ v_llbc₀) (adtShrSlotsAt r τ₁ v_llbc₁)).mp $$ Hcp with ⟨Hcp₀, Hcp₁⟩
          iapply (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mpr
          isplitl [Hshr₀ Hcp₀]
          · iapply (hsh₀ r _ _ hp0); iframe Hshr₀ Hcp₀
          · iapply (hsh₁ r _ _ hp1); iframe Hshr₁ Hcp₁
    · isplitl [Hraw₀ Hraw₁]
      · rw [List.map_append]
        iapply (rawShrTokBag_append_ns
          (all₀.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2))
          (all₁.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2))).mpr
        iframe Hraw₀ Hraw₁
      · iexact Hpool₂
  | @sumLeft v τ₁' τ₀ τ₁ hinner heq₁ ih =>
    intro f f_pool v_llbc hv hf_cov hf_pos
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %v_llbc₀, %τ₁_llbc, %hv₀, ⟨%hveq, %hsz, %hheq⟩, H⟩, Hsb, Hpool⟩
    subst hveq hheq
    ihave Hex := (ih hf_cov hf_pos) $$ [H Hsb Hpool]
    · isplitl [H]
      · unfold OwnValFrac; iexists fl; iexact H
      · isplitl [Hsb]; · iexact Hsb
        · iexact Hpool
    icases Hex with ⟨%env₀, %pool₀, %sym₀, %all₀, %f_pool',
      ⟨%hm₀, %hsm₀, %hp₀, %hf₀, %hfp₀, %hcov', %hpos', %hin₀, %hsym₀, %hsr₀, %hsh₀⟩, Hraw, Hpool'⟩
    iexists env₀, pool₀, sym₀, all₀, f_pool'
    isplitl []
    · ipureintro
      refine ⟨.left hm₀ (hsz.trans (eqUpToRegions_sizeof_eq_ns heq₁)), hsm₀, hp₀, hf₀, hfp₀,
        hcov', hpos',
        (fun x hx => let ⟨h1, h2, h3⟩ := hin₀ x hx; ⟨h1, by simp [Ty.containsRegion, h2], h3⟩),
        hsym₀, hsr₀, fun r dir projs hpi => ?_⟩
      cases hpi with
      | ignore _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
      | sumLeft hp0 _ _ => exact hsh₀ r dir projs hp0
    · iframe Hraw Hpool'
  | @sumRight v τ₀' τ₀ τ₁ hinner heq₀ ih =>
    intro f f_pool v_llbc hv hf_cov hf_pos
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %v_llbc₁, %τ₀_llbc, %hv₁, ⟨%hveq, %hsz, %hheq⟩, H⟩, Hsb, Hpool⟩
    subst hveq hheq
    ihave Hex := (ih hf_cov hf_pos) $$ [H Hsb Hpool]
    · isplitl [H]
      · unfold OwnValFrac; iexists fl; iexact H
      · isplitl [Hsb]; · iexact Hsb
        · iexact Hpool
    icases Hex with ⟨%env₁, %pool₁, %sym₁, %all₁, %f_pool',
      ⟨%hm₁, %hsm₁, %hp₁, %hf₁, %hfp₁, %hcov', %hpos', %hin₁, %hsym₁, %hsr₁, %hsh₁⟩, Hraw, Hpool'⟩
    iexists env₁, pool₁, sym₁, all₁, f_pool'
    isplitl []
    · ipureintro
      refine ⟨.right hm₁ (hsz.trans (eqUpToRegions_sizeof_eq_ns heq₀)), hsm₁, hp₁, hf₁, hfp₁,
        hcov', hpos',
        (fun x hx => let ⟨h1, h2, h3⟩ := hin₁ x hx; ⟨h1, by simp [Ty.containsRegion, h2], h3⟩),
        hsym₁, hsr₁, fun r dir projs hpi => ?_⟩
      cases hpi with
      | ignore _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
      | sumRight hp1 _ _ => exact hsh₁ r dir projs hp1
    · iframe Hraw Hpool'
  | @shared ℓ ρ' τ h_loan v_shr hmem_reg hnoBor hloan hplain _ hty =>
    intro f f_pool v_llbc hv hf_cov hf_pos
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %q, %a_pl, %u_pl, %hv_s, ⟨%hveq, %hS, %hheq, %hfeq, _⟩, Hshr, Haddr⟩, _, Hpool⟩
    subst hveq hheq hfeq
    have hfind := State.findSharedLoanVal?_of_lookup_loanShr (huniq ℓ) hloan (hall.uniqueAbsIn h_loan)
    obtain ⟨u', hv', hS', hm'⟩ := hval ℓ v_shr hfind
    rw [hS] at hS'; cases hS'
    have hpt := valMatchesLLBCShr_shrPlainValTy_of_hasPlainTy_ns (Val.hasPlainTy_iff.mpr ⟨hplain, hty⟩) hm'
    have hcon : Ω.containsLoanShr ℓ :=
      (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr]))
    iexists [(ρ', ℓ, q, u_pl)], [], [], [(ρ', L ℓ, q, u_pl)], f_pool
    isplitl []
    · ipureintro
      refine ⟨.shr hnoBor, ?_,
        by simp, by simp [shrFoldNested, FracMap.add_empty],
        by simp [shrFoldNested, FracMap.empty_add], hf_cov, hf_pos, ?_, (fun _ hx => by cases hx),
        fun r ℓ' => ?_, fun r dir projs hpi => ?_⟩
      · dsimp only [llbcShrLeaves]
        rw [ShrTokMatch_cons_cons]
        exact ⟨rfl, rfl, by simp [hnoBor, hpt], hpt.sizeof_eq,
          by simp [Ty.hasRef_eq_false_of_hasBorrows_false hnoBor]⟩
      · intro x hx; simp only [List.append_nil, List.mem_singleton] at hx; subst hx
        exact ⟨Or.inl hmem_reg, by simp [Ty.containsRegion], hcon, _, hS⟩
      · simp only [valHasShrAt, hnoBor, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false,
          Bool.and_eq_true, beq_iff_eq, List.append_nil, List.mem_singleton, exists_eq_left]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      · cases hpi with
        | ignore _ | shared _ | sharedOpaque _ _ _ _ _ =>
          exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
        | sharedNested hbor _ _ _ _ =>
          rw [hnoBor] at hbor; cases hbor
    · isplitl [Hshr Haddr]
      · dsimp only [List.map, rawShrTokBag, rawShrTok]
        isplitl [Hshr Haddr]; · iexists a_pl; iframe Hshr Haddr
        · ipureintro; trivial
      · iexact Hpool
  | @staticShared ℓ τ h_loan v_shr hnoBor hinStatic hloan hplain _ hty _ =>
    intro f f_pool v_llbc hv hf_cov hf_pos
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %q, %a_pl, %u_pl, %hv_s, ⟨%hveq, %hS, %hheq, %hfeq, _⟩, Hshr, Haddr⟩, _, Hpool⟩
    subst hveq hheq hfeq
    have hfind := State.findSharedLoanVal?_of_lookup_loanShr (huniq ℓ) hloan (hall.uniqueAbsIn h_loan)
    obtain ⟨u', hv', hS', hm'⟩ := hval ℓ v_shr hfind
    rw [hS] at hS'; cases hS'
    have hpt := valMatchesLLBCShr_shrPlainValTy_of_hasPlainTy_ns (Val.hasPlainTy_iff.mpr ⟨hplain, hty⟩) hm'
    have hcon : Ω.containsLoanShr ℓ :=
      (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr]))
    obtain ⟨A, hA, hstatic, hA_con⟩ :=
      containsLoanShr_of_insideStaticAbs_of_lookup (ℓ := ℓ) hinStatic hloan (by simp [Val.containsLoanShr])
    iexists [(staticRegion, ℓ, q, u_pl)], [], [], [(staticRegion, L ℓ, q, u_pl)], f_pool
    isplitl []
    · ipureintro
      refine ⟨.shr hnoBor, ?_,
        by simp, by simp [shrFoldNested, FracMap.add_empty],
        by simp [shrFoldNested, FracMap.empty_add], hf_cov, hf_pos, ?_, (fun _ hx => by cases hx),
        fun r ℓ' => ?_, fun r dir projs hpi => ?_⟩
      · dsimp only [llbcShrLeaves]
        rw [ShrTokMatch_cons_cons]
        exact ⟨rfl, rfl, by simp [hnoBor, hpt], hpt.sizeof_eq,
          by simp [Ty.hasRef_eq_false_of_hasBorrows_false hnoBor]⟩
      · intro x hx; simp only [List.append_nil, List.mem_singleton] at hx; subst hx
        exact ⟨Or.inr ⟨rfl, A, hA, hstatic, hA_con⟩,
          by simp [Ty.containsRegion], hcon, _, hS⟩
      · simp only [valHasShrAt, hnoBor, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false,
          Bool.and_eq_true, beq_iff_eq, List.append_nil, List.mem_singleton, exists_eq_left]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      · cases hpi with
        | ignore _ | shared _ | sharedOpaque _ _ _ _ _ =>
          exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
        | sharedNested hbor _ _ _ _ =>
          rw [hnoBor] at hbor; cases hbor
    · isplitl [Hshr Haddr]
      · dsimp only [List.map, rawShrTokBag, rawShrTok]
        isplitl [Hshr Haddr]; · iexists a_pl; iframe Hshr Haddr
        · ipureintro; trivial
      · iexact Hpool
  | @sharedOpaque ℓ ρ_b τ_b τ_in τ_sv h_loan σ hmem_reg hbor hflat hloan heq_b heq_sv hnoRawPtr hnoTopRef =>
    intro f f_pool v_llbc hv hf_cov hf_pos
    have hnoRef_in : τ_in.hasRef = Bool.false :=
      hasRef_eq_false_of_hasTopRef_false_of_flatMut hnoTopRef hflat
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %q, %a_pl, %u_pl, %hv_s, ⟨%hveq, %hS, %hheq, %hfeq, _⟩, Hshr, Haddr⟩, _, Hpool⟩
    subst hveq hheq hfeq
    have hfind := State.findSharedLoanVal?_of_lookup_loanShr (huniq ℓ) hloan (hall.uniqueAbsIn h_loan)
    obtain ⟨u', hv', hS', hm'⟩ := hval ℓ (.symB σ τ_sv) hfind
    rw [hS] at hS'; cases hS'
    dsimp only [ValMatchesLLBCShr] at hm'
    obtain ⟨shrOrig, _, _, hsym_sv, _, hsz_sv⟩ := hm'
    have hsym_in := hsym_sv.of_eqUpToRegions_noRawPtr heq_sv hnoRawPtr
    have hsz_in : u_pl.sizeof = τ_in.sizeof := hsz_sv.trans (eqUpToRegions_sizeof_eq_ns heq_sv)
    have hdt_in : DataValHasTy hv (eraseTyData τ_in) :=
      eqUpToRegions_eraseTyData_ns heq_sv ▸ hsym_sv.valHasType
    have hcon : Ω.containsLoanShr ℓ :=
      (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr]))
    iexists [(ρ_b, ℓ, q, u_pl)], [], [], [(ρ_b, L ℓ, q, u_pl)], f_pool
    isplitl []
    · ipureintro
      refine ⟨.shrProj hbor hflat hdt_in, ?_,
        by simp, by simp [shrFoldNested, FracMap.add_empty],
        by simp [shrFoldNested, FracMap.empty_add], hf_cov, hf_pos, ?_, (fun _ hx => by cases hx),
        fun r ℓ' => ?_, fun r dir projs hpi => ?_⟩
      · dsimp only [llbcShrLeaves]
        rw [ShrTokMatch_cons_cons]
        exact ⟨rfl, rfl, by simp [hbor, hsym_in, hflat], hsz_in, by simp [hnoRef_in]⟩
      · intro x hx; simp only [List.append_nil, List.mem_singleton] at hx; subst hx
        exact ⟨Or.inl hmem_reg, by simp [Ty.containsRegion], hcon, _, hS⟩
      · have hunf_f := Ty.canUnfoldShared_false_of_hasBorrows_of_hasTopRef_false hbor hnoTopRef
        dsimp only [valHasShrAt]
        simp only [hunf_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.or_false,
          Bool.and_eq_true, beq_iff_eq, List.append_nil, List.mem_singleton, exists_eq_left]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      · cases hpi with
        | ignore _ | shared _ | sharedOpaque _ _ _ _ _ =>
          exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
        | sharedNested _ hunf _ _ _ =>
          rw [Ty.canUnfoldShared_false_of_hasBorrows_of_hasTopRef_false hbor hnoTopRef] at hunf
          cases hunf
    · isplitl [Hshr Haddr]
      · dsimp only [List.map, rawShrTokBag, rawShrTok]
        isplitl [Hshr Haddr]; · iexists a_pl; iframe Hshr Haddr
        · ipureintro; trivial
      · iexact Hpool
  | @sharedNested ℓ ρ_b τ_b τ_in h_loan v_shr hmem_reg hbor hunf hloan hinner _ _ =>
    intro f f_pool v_llbc hv hf_cov hf_pos
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %q, %a_pl, %u_pl, %hv_s, ⟨%hveq, %hS, %hheq, %hfeq, _⟩, Hshr, Haddr⟩, _, Hpool⟩
    subst hveq hheq hfeq
    have hfind := State.findSharedLoanVal?_of_lookup_loanShr (huniq ℓ) hloan (hall.uniqueAbsIn h_loan)
    obtain ⟨u', hv', hS', hm'⟩ := hval ℓ v_shr hfind
    rw [hS] at hS'; cases hS'
    have hcon : Ω.containsLoanShr ℓ :=
      (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr]))
    icases (wellTypedArg_canUnfoldShared_pool_extract hval hall huniq hls_nd hinner hunf hf_cov hf_pos hm') $$ Hpool with
      ⟨%pool_sub, %all_sub, %f_pool',
        ⟨%hm_in, %hsm_sub, %hp_sub, %hfp_sub, %hcov', %hpos', %hin_sub, %hsr_sub⟩,
        Hraw_sub, Hpool'⟩
    have hsym_in := symTyMatchesShr_of_canUnfoldShared hunf hm_in hsm_sub
    have hflat_in := Ty.canUnfoldShared_flatMut hunf
    have href_in := hasRef_of_hasBorrows_of_canUnfoldShared hunf hbor
    iexists [(ρ_b, ℓ, q, u_pl)], pool_sub, [], ((ρ_b, L ℓ, q, u_pl) :: all_sub), f_pool'
    isplitl []
    · ipureintro
      refine ⟨.shrProj hbor hflat_in hsym_in.valHasType, ?_,
        (by simp only [List.singleton_append, List.map_cons, List.append_nil]; exact List.Perm.cons _ hp_sub),
        by simp [shrFoldNested, FracMap.add_empty], hfp_sub, hcov', hpos',
        ?_, (fun _ hx => by cases hx), fun r ℓ' => ?_, fun r dir projs hpi => ?_⟩
      · dsimp only [llbcShrLeaves]
        rw [ShrTokMatch_cons_cons]
        refine ⟨rfl, rfl, by simp [hbor, hsym_in, hflat_in], hm_in.sizeof_eq, ?_⟩
        simp only [href_in, ↓reduceIte]
        rw [ShrTokMatch_splitCallShrFor_eq_some_of_shr hsym_in hsm_sub]
        exact ⟨hsm_sub, ShrTokMatch.nil⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx_sub
        · exact ⟨Or.inl hmem_reg, by simp [Ty.containsRegion], hcon, _, hS⟩
        · obtain ⟨h1, h2, h3⟩ := hin_sub x hx_sub
          exact ⟨h1, by simp [Ty.containsRegion, h2], h3⟩
      · dsimp only [valHasShrAt]
        simp only [hbor, hunf, Bool.and_self, ↓reduceIte, hfind, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq, List.singleton_append, List.mem_cons, hsr_sub r ℓ']
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨x, hx, h1, h2⟩)
          · exact ⟨_, .inl rfl, rfl, rfl⟩
          · exact ⟨x, .inr hx, h1, h2⟩
        · rintro ⟨x, (rfl | hx), h1, h2⟩
          · exact .inl ⟨h1.symm, h2.symm⟩
          · exact .inr ⟨x, hx, h1, h2⟩
      · rw [projInput_projs_eq_nil_of_canUnfoldShared hpi hunf]
        exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
    · isplitl [Hshr Haddr Hraw_sub]
      · dsimp only [List.map, rawShrTokBag, rawShrTok]
        isplitl [Hshr Haddr]; · iexists a_pl; iframe Hshr Haddr
        · iexact Hraw_sub
      · iexact Hpool'
  | @«mut» ℓ v₀ ρ' τ _ hnoBor hplain _ hty =>
    intro f f_pool v_llbc hv hf_cov hf_pos
    have hp := Val.hasPlainTy_iff.mpr ⟨hplain, hty⟩
    have hsb_nil : valAllSymBs v₀ = [] := valAllSymBs_eq_nil_of_hasPlainTy_ns hp
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    rw [hsb_nil]
    iintro ⟨⟨%fl, %v_in_llbc, %hveq, Hvf⟩, _, Hpool⟩
    subst hveq
    ihave %hown := OwnValLoanFrac.ownPlainValTy_of_hasPlainTy hp $$ Hvf
    rcases hown with ⟨hown, rfl, _⟩
    iexists [], [], [], [], f_pool
    isplitl []
    · ipureintro; refine ⟨.mut hnoBor hown,
        (by simp [llbcShrLeaves, Ty.hasRef_eq_false_of_hasBorrows_false hnoBor]), .nil, rfl,
        by simp [shrFoldNested, FracMap.empty_add], hf_cov, hf_pos,
        (fun _ hx => by cases hx), (fun _ hx => by cases hx),
        (fun r ℓ' => by simp [valHasShrAt, hnoBor]), fun r dir projs hpi => ?_⟩
      cases hpi with
      | ignore _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
      | «mut» _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
    · isplitl []
      · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
      · iexact Hpool
  | @staticMut ℓ v₀ τ _ hnoBor _ _ _ hplain _ hty _ =>
    intro f f_pool v_llbc hv hf_cov hf_pos
    have hp := Val.hasPlainTy_iff.mpr ⟨hplain, hty⟩
    have hsb_nil : valAllSymBs v₀ = [] := valAllSymBs_eq_nil_of_hasPlainTy_ns hp
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    rw [hsb_nil]
    iintro ⟨⟨%fl, %v_in_llbc, %hveq, Hvf⟩, _, Hpool⟩
    subst hveq
    ihave %hown := OwnValLoanFrac.ownPlainValTy_of_hasPlainTy hp $$ Hvf
    rcases hown with ⟨hown, rfl, _⟩
    iexists [], [], [], [], f_pool
    isplitl []
    · ipureintro; refine ⟨.mut hnoBor hown,
        (by simp [llbcShrLeaves, Ty.hasRef_eq_false_of_hasBorrows_false hnoBor]), .nil, rfl,
        by simp [shrFoldNested, FracMap.empty_add], hf_cov, hf_pos,
        (fun _ hx => by cases hx), (fun _ hx => by cases hx),
        (fun r ℓ' => by simp [valHasShrAt, hnoBor]), fun r dir projs hpi => ?_⟩
      cases hpi with
      | ignore _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
      | «mut» _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
    · isplitl []
      · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
      · iexact Hpool
  | @symProj σ τ_sv τ hbor hflat hregs heq _ _ hnoRawPtr =>
    intro f f_pool v_llbc hv hf_cov hf_pos
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %shrOrig, _, %hS_sym, %hm_sv, %htok_sv, _, %hfeq, _⟩, Hsb, Hpool⟩
    subst hfeq
    obtain ⟨symShrs, hsm_s, hmap_eq, hcov⟩ :=
      symShrLeaves_to_shrTokMatch_of_eqUpToRegions heq hnoRawPtr hflat hm_sv htok_sv
    have hm_t := (hm_sv.of_eqUpToRegions_noRawPtr heq hnoRawPtr).to_tyMatchesLLBC_of_flatMut hflat
    iexists [], [], symShrs, symShrs, f_pool
    isplitl []
    · ipureintro; refine ⟨hm_t, hsm_s, by simp, rfl, by simp [shrFoldNested, FracMap.empty_add],
        hf_cov, hf_pos, (fun _ hx => by cases hx),
        (fun x hx => hregs x.1 (hcov x hx)),
        (fun r ℓ' => by simp [show valHasShrAt Ω r ℓ' (.symB σ τ_sv) τ = Bool.false by cases τ <;> rfl]),
        fun r dir projs hpi => ?_⟩
      cases hpi with
      | ignore _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
      | symProj _ _ _ _ _ =>
        dsimp only [absProjShrOutputs, projShrAtom]; rw [hS_sym]
        dsimp only [SymReal.shrOrig, SymReal.lv]
        have heq_map : shrOrig = symShrs.map (fun x => (x.2.1, x.2.2.1, x.2.2.2)) := hmap_eq.symm
        rw [heq_map]
        iintro ⟨Hshr, Hcp⟩
        isplitl [Hshr Hcp]
        · iapply (projResShr_iff_rawShrTokBag_concreteProjShr (GF := GF) (γt := γt)
            (r := r) hm_t hflat hsm_s).mpr
          iframe Hshr Hcp
        · ipureintro; trivial
    · isplitl [Hsb]
      · irevert Hsb; dsimp only [symRawShrBagOf]; rw [hS_sym]; dsimp only [SymReal.shrOrig]; iintro ⟨Htok, _⟩
        have hiff : symRawShrTokBag (GF := GF) γt shrOrig ⊢
            rawShrTokBag γt (shrOrig.map fun x => (x.1, x.2.1.toShrFrac, x.2.2)) := by
          clear hsm_s hmap_eq hcov hm_t hS_sym hm_sv htok_sv
          induction shrOrig with
          | nil => dsimp only [symRawShrTokBag, List.map, rawShrTokBag]; exact .rfl
          | cons x xs ih =>
            dsimp only [symRawShrTokBag, List.map, rawShrTokBag]
            refine BI.sep_mono ?_ ih
            dsimp only [symRawShrTok, rawShrTok]
            iintro ⟨%a_pl, Hsh, Had⟩; iexists a_pl; iframe Had Hsh
        ihave Hraw := hiff $$ Htok
        rw [← hmap_eq, List.map_map]
        irevert Hraw; dsimp only [Function.comp_def]; iintro Hraw; iexact Hraw
      · iexact Hpool

theorem llbcShrLeaves_eq_nil_of_hasTopRef_false {τ : Ty} (ht : τ.hasTopRef = Bool.false)
    (hnoShr : noShrInRefMut τ = Bool.true)
    (v_llbc : LLBC.Val) (hv : DataVal) : llbcShrLeaves τ v_llbc hv = [] := by
  induction τ generalizing v_llbc hv with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at ht
    simp only [noShrInRefMut, Bool.and_eq_true] at hnoShr
    cases v_llbc <;> cases hv <;> simp [llbcShrLeaves, ih₀ ht.1 hnoShr.1, ih₁ ht.2 hnoShr.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at ht
    simp only [noShrInRefMut, Bool.and_eq_true] at hnoShr
    cases v_llbc <;> cases hv <;> simp [llbcShrLeaves, ih₀ ht.1 hnoShr.1, ih₁ ht.2 hnoShr.2]
  | ref _ _ => simp [Ty.hasTopRef] at ht
  | refMut _ τ_in =>
    simp only [noShrInRefMut, Bool.not_eq_true'] at hnoShr
    cases v_llbc <;> simp [llbcShrLeaves, Ty.hasRef_eq_false_of_hasShrBorrows_false hnoShr]
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
    cases v_llbc <;> cases hv <;> rfl

theorem hasNestedMut_eq_false_of_hasBorrows_false :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.hasNestedMut = Bool.false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.hasNestedMut, hasNestedMut_eq_false_of_hasBorrows_false h.1,
      hasNestedMut_eq_false_of_hasBorrows_false h.2]
  | .sum τ₀ τ₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.hasNestedMut, hasNestedMut_eq_false_of_hasBorrows_false h.1,
      hasNestedMut_eq_false_of_hasBorrows_false h.2]
  | .unsafeCell τ₀, h => by
    simp only [Ty.hasBorrows] at h
    simp [Ty.hasNestedMut, hasNestedMut_eq_false_of_hasBorrows_false h]
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h

theorem hasNestedMut_eq_false_of_flatMut_noSum :
    ∀ {τ : Ty}, τ.flatMut = Bool.true → τ.noNestedMutInSum = Bool.true → τ.hasNestedMut = Bool.false
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .adt _, _, _ => rfl
  | .pair τ₀ τ₁, hf, hn => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hf
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hn
    simp [Ty.hasNestedMut, hasNestedMut_eq_false_of_flatMut_noSum hf.1 hn.1,
      hasNestedMut_eq_false_of_flatMut_noSum hf.2 hn.2]
  | .sum τ₀ τ₁, _, hn => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hn
    simp [Ty.hasNestedMut, hn.1.1.1, hn.1.1.2]
  | .ref _ τ₀, _, hn => by
    simp only [Ty.noNestedMutInSum, Bool.not_eq_true'] at hn
    exact hn
  | .unsafeCell τ₀, hf, _ => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at hf
    simp [Ty.hasNestedMut, hasNestedMut_eq_false_of_hasBorrows_false hf]
  | .refMut _ τ₀, hf, _ => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at hf
    simp [Ty.hasNestedMut, hf, hasNestedMut_eq_false_of_hasBorrows_false hf]

theorem noNestedMutInSum_of_hasNestedMut_false_noMut :
    ∀ {τ : Ty}, τ.hasNestedMut = Bool.false → τ.hasMutBorrows = Bool.false →
      τ.noNestedMutInSum = Bool.true
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .adt _, _, _ => rfl
  | .pair τ₀ τ₁, hnn, hnm => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm
    simp [Ty.noNestedMutInSum, noNestedMutInSum_of_hasNestedMut_false_noMut hnn.1 hnm.1,
      noNestedMutInSum_of_hasNestedMut_false_noMut hnn.2 hnm.2]
  | .sum τ₀ τ₁, hnn, hnm => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm
    simp [Ty.noNestedMutInSum, hnn.1, hnn.2, hnm.1, hnm.2]
  | .ref _ τ₀, hnn, _ | .unsafeCell τ₀, hnn, _ => by
    simp only [Ty.hasNestedMut] at hnn
    simp [Ty.noNestedMutInSum, hnn]
  | .refMut _ _, _, hnm => by simp [Ty.hasMutBorrows] at hnm

theorem wellTypedArg_hasNestedMut_false {Ω : LLBCSharp.State} {regions : List RegionVar}
    {v : Val} {τ : Ty} (hwt : WellTypedArg Ω regions v τ) (hns : τ.noNestedMutInSum = Bool.true) :
    τ.hasNestedMut = Bool.false := by
  induction hwt with
  | symbolic hnoBor _ _ _ => exact hasNestedMut_eq_false_of_hasBorrows_false hnoBor
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hns
    simp [Ty.hasNestedMut, ih₀ hns.1, ih₁ hns.2]
  | sumLeft _ _ _ | sumRight _ _ _ =>
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hns
    simp [Ty.hasNestedMut, hns.1.1.1, hns.1.1.2]
  | shared _ hnoBor _ _ _ _ | staticShared hnoBor _ _ _ _ _ _ =>
    simp [Ty.hasNestedMut, hasNestedMut_eq_false_of_hasBorrows_false hnoBor]
  | sharedOpaque _ _ hflat _ _ _ _ _ | symProj _ hflat _ _ _ _ _ =>
    exact hasNestedMut_eq_false_of_flatMut_noSum hflat hns
  | sharedNested _ _ _ _ _ _ _ =>
    simp only [Ty.noNestedMutInSum, Bool.not_eq_true'] at hns
    simp [Ty.hasNestedMut, hns]
  | «mut» _ hnoBor _ _ _ | staticMut hnoBor _ _ _ _ _ _ _ =>
    simp [Ty.hasNestedMut, hnoBor, hasNestedMut_eq_false_of_hasBorrows_false hnoBor]

theorem wellTypedArg_llbcShrLeavesNested_eq {Ω : LLBCSharp.State}
    {regions : List RegionVar} {v : Val} {τ : Ty} (hwt : WellTypedArg Ω regions v τ)
    (hns : τ.noNestedMutInSum = Bool.true)
    {v_llbc : LLBC.Val} {hv : DataVal} (htm : TyMatchesLLBC τ v_llbc hv) :
    llbcShrLeavesNested τ v_llbc hv = llbcShrLeaves τ v_llbc hv :=
  llbcShrLeavesNested_eq_llbcShrLeaves_of_noNestedMut (wellTypedArg_hasNestedMut_false hwt hns) htm

theorem projInput_projs_eq_nil_of_containsRegion_false {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {dir : List Val} {projs : List AbsProj},
      τ.containsRegion r = Bool.false → ProjInput Ω r v τ dir projs → projs = [] := by
  intro v τ dir projs h hpi
  induction hpi with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ => rfl
  | sharedNested _ _ _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    exact ih h.2
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    simp [ih₀ h.1, ih₁ h.2]
  | sumLeft _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h; exact ih h.1
  | sumRight _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h; exact ih h.2
  | symProj hreg _ _ _ _ => rw [h] at hreg; cases hreg

theorem projInputNested_projs_eq_nil_of_containsRegion_false {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      τ.containsRegion r = Bool.false → ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      projs = [] ∧ pipe = [] := by
  intro allowAny v τ dir nest projs pipe h hpi
  induction hpi with
  | base hb => exact ⟨projInput_projs_eq_nil_of_containsRegion_false h hb, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    obtain ⟨p0, q0⟩ := ih₀ h.1
    obtain ⟨p1, q1⟩ := ih₁ h.2
    simp [p0, p1, q0, q1]
  | sumLeft _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h; exact ih h.1
  | sumRight _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h; exact ih h.2
  | @mutNested _ _ _ ρ' τ_in _ _ _ _ _ _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    have hr : (r == ρ') = Bool.false := Bool.eq_false_iff.mpr fun hrb => by
      have heq := beq_iff_eq.mp hrb; subst heq; simp at h
    obtain ⟨p0, _⟩ := ih h.2
    simp [hr, h.2, p0]
  | symProjInner hreg _ _ _ => rw [h] at hreg; cases hreg

theorem llbcNestedAdtShrSlotsAt_eq_nil_of_hasNestedMut_false {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.hasNestedMut = Bool.false → llbcNestedAdtShrSlotsAt r τ v = []
  | .pair τ₀ τ₁, v, h => by
    cases v with
    | pair v₀ v₁ =>
      simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at h
      simp [llbcNestedAdtShrSlotsAt, llbcNestedAdtShrSlotsAt_eq_nil_of_hasNestedMut_false h.1,
        llbcNestedAdtShrSlotsAt_eq_nil_of_hasNestedMut_false h.2]
    | _ => rfl
  | .refMut _ τ_in, v, h => by
    cases v with
    | borrowMut _ _ =>
      simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
      rcases h.1 with h1 | h1 <;> simp [llbcNestedAdtShrSlotsAt, h1]
    | _ => rfl
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .unsafeCell _, _, _
  | .sum _ _, _, _ | .adt _, _, _ | .ref _ _, _, _ => rfl

theorem projInputNested_isPlainVal_eq_nil {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      τ.hasBorrows = Bool.false → v.isPlainVal = Bool.true →
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      dir = [] ∧ nest = [] ∧ projs = [] ∧ pipe = [] ∧ ProjInput Ω r v τ dir projs := by
  intro allowAny v τ dir nest projs pipe hnb hp hpi
  induction hpi with
  | base h =>
    obtain ⟨rfl, rfl⟩ := projInput_isPlainVal_eq_nil hnb hp h
    exact ⟨rfl, rfl, rfl, rfl, h⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    obtain ⟨rfl, rfl, rfl, rfl, hp0⟩ := ih₀ hnb.1 hp.1
    obtain ⟨rfl, rfl, rfl, rfl, hp1⟩ := ih₁ hnb.2 hp.2
    exact ⟨rfl, rfl, rfl, rfl, .pair hp0 hp1⟩
  | sumLeft _ heq₁ hnm ih =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    obtain ⟨rfl, rfl, rfl, rfl, hp0⟩ := ih hnb.1 hp
    exact ⟨rfl, rfl, rfl, rfl, .sumLeft hp0 heq₁ hnm⟩
  | sumRight _ heq₀ hnm ih =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    obtain ⟨rfl, rfl, rfl, rfl, hp1⟩ := ih hnb.2 hp
    exact ⟨rfl, rfl, rfl, rfl, .sumRight hp1 heq₀ hnm⟩
  | mutNested _ _ _ _ _ => simp [Val.isPlainVal] at hp
  | symProjInner _ _ _ _ => simp [Val.isPlainVal] at hp

theorem projInputNested_to_projInput_of_wellTypedArg {Ω : LLBCSharp.State}
    {regions : List RegionVar} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      WellTypedArg Ω regions v τ →
      τ.noNestedMutInSum = Bool.true →
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      nest = [] ∧ pipe = [] ∧ ProjInput Ω r v τ dir projs := by
  intro allowAny v τ dir nest projs pipe hwt hns hpi
  induction hpi with
  | base h => exact ⟨rfl, rfl, h⟩
  | @pair _ _ _ τ₀ τ₁ _ _ _ _ _ _ _ _ h₀ h₁ ih₀ ih₁ =>
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hns
    cases hwt with
    | symbolic hnb hp _ _ =>
      obtain ⟨_, h_n, _, h_p, hp⟩ := projInputNested_isPlainVal_eq_nil hnb hp (.pair h₀ h₁)
      exact ⟨h_n, h_p, hp⟩
    | pair hw₀ hw₁ =>
      obtain ⟨rfl, rfl, hp₀⟩ := ih₀ hw₀ hns.1
      obtain ⟨rfl, rfl, hp₁⟩ := ih₁ hw₁ hns.2
      exact ⟨rfl, rfl, .pair hp₀ hp₁⟩
  | sumLeft h₀ heq₁ hnm ih₀ =>
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hns
    cases hwt with
    | symbolic hnb hp _ _ =>
      obtain ⟨_, h_n, _, h_p, hp⟩ := projInputNested_isPlainVal_eq_nil hnb hp (.sumLeft h₀ heq₁ hnm)
      exact ⟨h_n, h_p, hp⟩
    | sumLeft hw₀ _ =>
      have hns0 := noNestedMutInSum_of_hasNestedMut_false_noMut hns.1.1.1 hns.1.2
      obtain ⟨rfl, rfl, hp₀⟩ := ih₀ hw₀ hns0
      exact ⟨rfl, rfl, .sumLeft hp₀ heq₁ hnm⟩
  | sumRight h₁ heq₀ hnm ih₁ =>
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hns
    cases hwt with
    | symbolic hnb hp _ _ =>
      obtain ⟨_, h_n, _, h_p, hp⟩ := projInputNested_isPlainVal_eq_nil hnb hp (.sumRight h₁ heq₀ hnm)
      exact ⟨h_n, h_p, hp⟩
    | sumRight hw₁ _ =>
      have hns1 := noNestedMutInSum_of_hasNestedMut_false_noMut hns.1.1.2 hns.2
      obtain ⟨rfl, rfl, hp₁⟩ := ih₁ hw₁ hns1
      exact ⟨rfl, rfl, .sumRight hp₁ heq₀ hnm⟩
  | mutNested hbor _ _ _ _ =>
    cases hwt with
    | symbolic _ hplain _ _ => simp [Val.isPlainVal] at hplain
    | «mut» _ hnb _ _ _ | staticMut hnb => simp [hnb] at hbor
  | symProjInner hreg hflat heq hnr =>
    cases hwt with
    | symbolic _ hplain _ _ => simp [Val.isPlainVal] at hplain
    | symProj _ _ _ _ hhead _ _ => exact ⟨rfl, rfl, .symProj hreg hflat heq hhead hnr⟩

theorem ownValFrac_wellTypedArgNested_extract {γt : LLBC.ThreadId} {Ω : LLBCSharp.State}
    {regions : List RegionVar}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ_s : DataEnv}
    (hval : ∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ_s v_shr u_pl hv_s S_sym)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    {ls_pool : List Loan} (hls_nd : ls_pool.Nodup)
    {allowAny : Bool} {v : Val} {τ : Ty}
    (hwt : WellTypedArgNested Ω regions allowAny v τ)
    (hnsum : τ.noNestedMutInSum = Bool.true) :
    ∀ {f f_pool : FracMap} {v_llbc : LLBC.Val} {hv : DataVal},
      (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) →
      (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) →
      OwnValFrac (GF := GF) γt L S ρ f v v_llbc hv S_sym ∗
      symRawShrBagOf γt S_sym (valAllSymBs v) ∗
      shrTokBag (GF := GF) γt L S f_pool ls_pool ⊢
        ∃ (envInShrs poolInShrs : List (RegionVar × Loan × PosFrac × LLBC.Val))
          (symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
          (f_pool' : FracMap),
          ⌜TyMatchesLLBC τ v_llbc hv ∧
            ShrTokMatch allShrs (llbcShrLeavesNested τ v_llbc hv) ∧
            (τ.hasNestedMut = Bool.false → ShrTokMatch allShrs (llbcShrLeaves τ v_llbc hv)) ∧
            allShrs.Perm ((envInShrs ++ poolInShrs).map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs) ∧
            f = shrFoldNested envInShrs ∧
            f_pool = FracMap.add (shrFoldNested poolInShrs) f_pool' ∧
            (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
            (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
            (∀ x ∈ envInShrs ++ poolInShrs,
              (x.1 ∈ regions ∨
                (x.1 = staticRegion ∧ ∃ A ∈ Ω.abs, A.isStatic = Bool.true ∧ A.containsLoanShr x.2.1 = Bool.true)) ∧
              τ.containsRegion x.1 = Bool.true ∧
              Ω.containsLoanShr x.2.1 ∧ ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) ∧
            (∀ x ∈ symShrs, x.1 ∈ regions) ∧
            (∀ r ℓ, valHasShrAt Ω r ℓ v τ = Bool.true ↔
              ∃ x ∈ envInShrs ++ poolInShrs, x.1 = r ∧ x.2.1 = ℓ) ∧
            (∀ r dir nest projs pipe, ProjInputNested Ω r allowAny v τ dir nest projs pipe →
              rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
                concreteProjShr γt r (adtShrSlotsAt r τ v_llbc ++ llbcNestedAdtShrSlotsAt r τ v_llbc) ⊢
                absProjShrOutputs γt S_sym projs)⌝ ∗
          rawShrTokBag γt (allShrs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          shrTokBag (GF := GF) γt L S f_pool' ls_pool := by
  induction hwt with
  | @base allowAny v τ h =>
    intro f f_pool v_llbc hv hf_cov hf_pos
    iintro H
    icases (ownValFrac_wellTypedArg_extract_ns hval hall huniq hls_nd h hf_cov hf_pos) $$ H with
      ⟨%envInShrs, %poolInShrs, %symShrs, %allShrs, %f_pool',
        ⟨%hm, %hsm, %hp, %hf, %hfp, %hcov', %hpos', %hin, %hsym, %hsr, %hsh⟩, Hraw, Hpool'⟩
    iexists envInShrs, poolInShrs, symShrs, allShrs, f_pool'
    isplitl []
    · ipureintro
      refine ⟨hm, ?_, (fun _ => hsm), hp, hf, hfp, hcov', hpos', hin, hsym, hsr,
        fun r dir nest projs pipe hpi => ?_⟩
      · rw [wellTypedArg_llbcShrLeavesNested_eq h hnsum hm]; exact hsm
      · obtain ⟨_, _, hpb⟩ := projInputNested_to_projInput_of_wellTypedArg h hnsum hpi
        iintro ⟨Hshr, Hcp⟩
        icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
          (adtShrSlotsAt r τ v_llbc) (llbcNestedAdtShrSlotsAt r τ v_llbc)).mp $$ Hcp with ⟨Hc1, _⟩
        iapply (hsh r dir projs hpb); iframe Hshr Hc1
    · iframe Hraw Hpool'
  | @pair allowAny v₀ v₁ τ₀ τ₁ h₀ h₁ ih₀ ih₁ =>
    intro f f_pool v_llbc hv hf_cov hf_pos
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hnsum
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %v_llbc₀, %v_llbc₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁,
      ⟨%hveq, %hheq, %hfeq, %_⟩, H₀, H₁⟩, Hsb, Hpool⟩
    subst hveq hheq hfeq
    icases (symRawShrBagOf_append (GF := GF) (γt := γt) (valAllSymBs v₀) (valAllSymBs v₁)).mp $$ Hsb with
      ⟨Hsb₀, Hsb₁⟩
    ihave H₀_ex := (ih₀ hnsum.1 hf_cov hf_pos) $$ [H₀ Hsb₀ Hpool]
    · isplitl [H₀]
      · unfold OwnValFrac; iexists fl₀; iexact H₀
      · isplitl [Hsb₀]; · iexact Hsb₀
        · iexact Hpool
    icases H₀_ex with ⟨%env₀, %pool₀, %sym₀, %all₀, %f_pool₁,
      ⟨%hm₀, %hsm₀, %hsm₀_s, %hp₀, %hf₀, %hfp₀, %hcov₁, %hpos₁, %hin₀, %hsym₀, %hsr₀, %hsh₀⟩, Hraw₀, Hpool₁⟩
    ihave H₁_ex := (ih₁ hnsum.2 hcov₁ hpos₁) $$ [H₁ Hsb₁ Hpool₁]
    · isplitl [H₁]
      · unfold OwnValFrac; iexists fl₁; iexact H₁
      · isplitl [Hsb₁]; · iexact Hsb₁
        · iexact Hpool₁
    icases H₁_ex with ⟨%env₁, %pool₁, %sym₁, %all₁, %f_pool₂,
      ⟨%hm₁, %hsm₁, %hsm₁_s, %hp₁, %hf₁, %hfp₁, %hcov₂, %hpos₂, %hin₁, %hsym₁, %hsr₁, %hsh₁⟩, Hraw₁, Hpool₂⟩
    iexists (env₀ ++ env₁), (pool₀ ++ pool₁), (sym₀ ++ sym₁), (all₀ ++ all₁), f_pool₂
    isplitl []
    · ipureintro
      refine ⟨.pair hm₀ hm₁, ShrTokMatch.append hsm₀ hsm₁, fun hnn => ?_, ?_, ?_, ?_, hcov₂, hpos₂, ?_, ?_,
        fun r ℓ => ?_, fun r dir nest projs pipe hpi => ?_⟩
      · simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
        exact ShrTokMatch.append (hsm₀_s hnn.1) (hsm₁_s hnn.2)
      · have hp₀' : all₀.Perm ((env₀.map (fun x => (x.1, L x.2.1, x.2.2)) ++
            pool₀.map (fun x => (x.1, L x.2.1, x.2.2))) ++ sym₀) := by
          simpa only [List.map_append] using hp₀
        have hp₁' : all₁.Perm ((env₁.map (fun x => (x.1, L x.2.1, x.2.2)) ++
            pool₁.map (fun x => (x.1, L x.2.1, x.2.2))) ++ sym₁) := by
          simpa only [List.map_append] using hp₁
        simp only [List.map_append]
        exact (List.Perm.append hp₀' hp₁').trans (perm_pair_nested_extract _ _ _ _ _ _)
      · rw [shrFoldNested_append, hf₀, hf₁]
      · rw [shrFoldNested_append, FracMap.add_assoc, ← hfp₁, ← hfp₀]
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · rcases List.mem_append.mp h with h' | h'
          · obtain ⟨h1, h2, h3⟩ := hin₀ x (List.mem_append_left _ h')
            exact ⟨h1, by simp [Ty.containsRegion, h2], h3⟩
          · obtain ⟨h1, h2, h3⟩ := hin₁ x (List.mem_append_left _ h')
            exact ⟨h1, by simp [Ty.containsRegion, h2], h3⟩
        · rcases List.mem_append.mp h with h' | h'
          · obtain ⟨h1, h2, h3⟩ := hin₀ x (List.mem_append_right _ h')
            exact ⟨h1, by simp [Ty.containsRegion, h2], h3⟩
          · obtain ⟨h1, h2, h3⟩ := hin₁ x (List.mem_append_right _ h')
            exact ⟨h1, by simp [Ty.containsRegion, h2], h3⟩
      · intro x hx; rcases List.mem_append.mp hx with h | h; exact hsym₀ x h; exact hsym₁ x h
      · simp only [valHasShrAt, Bool.or_eq_true, hsr₀ r ℓ, hsr₁ r ℓ, List.mem_append]
        constructor
        · rintro (⟨x, h | h, h1, h2⟩ | ⟨x, h | h, h1, h2⟩)
          · exact ⟨x, .inl (.inl h), h1, h2⟩
          · exact ⟨x, .inr (.inl h), h1, h2⟩
          · exact ⟨x, .inl (.inr h), h1, h2⟩
          · exact ⟨x, .inr (.inr h), h1, h2⟩
        · rintro ⟨x, hx, h1, h2⟩
          rcases hx with (h | h) | (h | h)
          · exact .inl ⟨x, .inl h, h1, h2⟩
          · exact .inr ⟨x, .inl h, h1, h2⟩
          · exact .inl ⟨x, .inr h, h1, h2⟩
          · exact .inr ⟨x, .inr h, h1, h2⟩
      · cases hpi with
        | base hpb =>
          cases hpb with
          | ignore _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
          | pair hp0 hp1 =>
            dsimp only [adtShrSlotsAt, llbcNestedAdtShrSlotsAt]
            rw [shrTokAt_append_ns]
            iintro ⟨Hshr, Hcp⟩
            icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) (shrTokAt r sym₀) (shrTokAt r sym₁)).mp $$ Hshr with
              ⟨Hshr₀, Hshr₁⟩
            icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mp $$ Hcp with ⟨Hdir, Hnest⟩
            icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
              (adtShrSlotsAt r τ₀ v_llbc₀) (adtShrSlotsAt r τ₁ v_llbc₁)).mp $$ Hdir with ⟨Hd₀, Hd₁⟩
            icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
              (llbcNestedAdtShrSlotsAt r τ₀ v_llbc₀) (llbcNestedAdtShrSlotsAt r τ₁ v_llbc₁)).mp $$ Hnest with ⟨Hn₀, Hn₁⟩
            iapply (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mpr
            isplitl [Hshr₀ Hd₀ Hn₀]
            · iapply (hsh₀ r _ _ _ _ (.base hp0))
              isplitl [Hshr₀]; · iexact Hshr₀
              · iapply (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr; iframe Hd₀ Hn₀
            · iapply (hsh₁ r _ _ _ _ (.base hp1))
              isplitl [Hshr₁]; · iexact Hshr₁
              · iapply (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr; iframe Hd₁ Hn₁
        | pair hp0 hp1 =>
          dsimp only [adtShrSlotsAt, llbcNestedAdtShrSlotsAt]
          rw [shrTokAt_append_ns]
          iintro ⟨Hshr, Hcp⟩
          icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) (shrTokAt r sym₀) (shrTokAt r sym₁)).mp $$ Hshr with
            ⟨Hshr₀, Hshr₁⟩
          icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mp $$ Hcp with ⟨Hdir, Hnest⟩
          icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
            (adtShrSlotsAt r τ₀ v_llbc₀) (adtShrSlotsAt r τ₁ v_llbc₁)).mp $$ Hdir with ⟨Hd₀, Hd₁⟩
          icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
            (llbcNestedAdtShrSlotsAt r τ₀ v_llbc₀) (llbcNestedAdtShrSlotsAt r τ₁ v_llbc₁)).mp $$ Hnest with ⟨Hn₀, Hn₁⟩
          iapply (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mpr
          isplitl [Hshr₀ Hd₀ Hn₀]
          · iapply (hsh₀ r _ _ _ _ hp0)
            isplitl [Hshr₀]; · iexact Hshr₀
            · iapply (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr; iframe Hd₀ Hn₀
          · iapply (hsh₁ r _ _ _ _ hp1)
            isplitl [Hshr₁]; · iexact Hshr₁
            · iapply (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr; iframe Hd₁ Hn₁
    · isplitl [Hraw₀ Hraw₁]
      · rw [List.map_append]
        iapply (rawShrTokBag_append_ns
          (all₀.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2))
          (all₁.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2))).mpr
        iframe Hraw₀ Hraw₁
      · iexact Hpool₂
  | @sumLeft allowAny v τ₁' τ₀ τ₁ hinner heq₁ ih =>
    intro f f_pool v_llbc hv hf_cov hf_pos
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %v_llbc₀, %τ₁_llbc, %hv₀, ⟨%hveq, %hsz, %hheq⟩, H⟩, Hsb, Hpool⟩
    subst hveq hheq
    have hns0 : τ₀.noNestedMutInSum = Bool.true :=
      noNestedMutInSum_of_hasNestedMut_false_noMut hnsum.1.1.1 hnsum.1.2
    ihave Hex := (ih hns0 hf_cov hf_pos) $$ [H Hsb Hpool]
    · isplitl [H]
      · unfold OwnValFrac; iexists fl; iexact H
      · isplitl [Hsb]; · iexact Hsb
        · iexact Hpool
    icases Hex with ⟨%env₀, %pool₀, %sym₀, %all₀, %f_pool',
      ⟨%hm₀, %hsm₀, %hsm₀_s, %hp₀, %hf₀, %hfp₀, %hcov', %hpos', %hin₀, %hsym₀, %hsr₀, %hsh₀⟩, Hraw, Hpool'⟩
    iexists env₀, pool₀, sym₀, all₀, f_pool'
    isplitl []
    · ipureintro
      refine ⟨.left hm₀ (hsz.trans (eqUpToRegions_sizeof_eq_ns heq₁)), hsm₀, fun hnn => ?_, hp₀, hf₀, hfp₀,
        hcov', hpos',
        (fun x hx => let ⟨h1, h2, h3⟩ := hin₀ x hx; ⟨h1, by simp [Ty.containsRegion, h2], h3⟩),
        hsym₀, hsr₀, fun r dir nest projs pipe hpi => ?_⟩
      · simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
        exact hsm₀_s hnn.1
      · have hnn0 : τ₀.hasNestedMut = Bool.false := hnsum.1.1.1
        have hnn_eq := llbcNestedAdtShrSlotsAt_eq_nil_of_hasNestedMut_false (r := r) (v := v_llbc₀) hnn0
        cases hpi with
        | base hpb =>
          cases hpb with
          | ignore _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
          | sumLeft hp0 _ _ =>
            dsimp only [adtShrSlotsAt, llbcNestedAdtShrSlotsAt]
            rw [List.append_nil, ← List.append_nil (adtShrSlotsAt r τ₀ v_llbc₀), ← hnn_eq]
            exact hsh₀ r dir [] projs [] (.base hp0)
        | sumLeft hp0 _ _ =>
          dsimp only [adtShrSlotsAt, llbcNestedAdtShrSlotsAt]
          rw [List.append_nil, ← List.append_nil (adtShrSlotsAt r τ₀ v_llbc₀), ← hnn_eq]
          exact hsh₀ r dir nest projs pipe hp0
    · iframe Hraw Hpool'
  | @sumRight allowAny v τ₀' τ₀ τ₁ hinner heq₀ ih =>
    intro f f_pool v_llbc hv hf_cov hf_pos
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %v_llbc₁, %τ₀_llbc, %hv₁, ⟨%hveq, %hsz, %hheq⟩, H⟩, Hsb, Hpool⟩
    subst hveq hheq
    have hns1 : τ₁.noNestedMutInSum = Bool.true :=
      noNestedMutInSum_of_hasNestedMut_false_noMut hnsum.1.1.2 hnsum.2
    ihave Hex := (ih hns1 hf_cov hf_pos) $$ [H Hsb Hpool]
    · isplitl [H]
      · unfold OwnValFrac; iexists fl; iexact H
      · isplitl [Hsb]; · iexact Hsb
        · iexact Hpool
    icases Hex with ⟨%env₁, %pool₁, %sym₁, %all₁, %f_pool',
      ⟨%hm₁, %hsm₁, %hsm₁_s, %hp₁, %hf₁, %hfp₁, %hcov', %hpos', %hin₁, %hsym₁, %hsr₁, %hsh₁⟩, Hraw, Hpool'⟩
    iexists env₁, pool₁, sym₁, all₁, f_pool'
    isplitl []
    · ipureintro
      refine ⟨.right hm₁ (hsz.trans (eqUpToRegions_sizeof_eq_ns heq₀)), hsm₁, fun hnn => ?_, hp₁, hf₁, hfp₁,
        hcov', hpos',
        (fun x hx => let ⟨h1, h2, h3⟩ := hin₁ x hx; ⟨h1, by simp [Ty.containsRegion, h2], h3⟩),
        hsym₁, hsr₁, fun r dir nest projs pipe hpi => ?_⟩
      · simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
        exact hsm₁_s hnn.2
      · have hnn1 : τ₁.hasNestedMut = Bool.false := hnsum.1.1.2
        have hnn_eq := llbcNestedAdtShrSlotsAt_eq_nil_of_hasNestedMut_false (r := r) (v := v_llbc₁) hnn1
        cases hpi with
        | base hpb =>
          cases hpb with
          | ignore _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
          | sumRight hp1 _ _ =>
            dsimp only [adtShrSlotsAt, llbcNestedAdtShrSlotsAt]
            rw [List.append_nil, ← List.append_nil (adtShrSlotsAt r τ₁ v_llbc₁), ← hnn_eq]
            exact hsh₁ r dir [] projs [] (.base hp1)
        | sumRight hp1 _ _ =>
          dsimp only [adtShrSlotsAt, llbcNestedAdtShrSlotsAt]
          rw [List.append_nil, ← List.append_nil (adtShrSlotsAt r τ₁ v_llbc₁), ← hnn_eq]
          exact hsh₁ r dir nest projs pipe hp1
    · iframe Hraw Hpool'
  | @mutNested allowAny ℓ v_in ρ' τ_in hmem hbor hflat hnoSelf hinner ih =>
    intro f f_pool v_llbc hv hf_cov hf_pos
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hnsum
    have hnn_in : τ_in.hasNestedMut = Bool.false :=
      hasNestedMut_eq_false_of_flatMut_noSum hflat hnsum.2
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %v_in_llbc, %hveq, H⟩, Hsb, Hpool⟩
    subst hveq
    ihave Hex := (ih hnsum.2 hf_cov hf_pos) $$ [H Hsb Hpool]
    · isplitl [H]
      · unfold OwnValFrac; iexists fl; iexact H
      · isplitl [Hsb]; · iexact Hsb
        · iexact Hpool
    icases Hex with ⟨%env₀, %pool₀, %sym₀, %all₀, %f_pool',
      ⟨%hm₀, %hsm₀, %hsm₀_s, %hp₀, %hf₀, %hfp₀, %hcov', %hpos', %hin₀, %hsym₀, %hsr₀, %hsh₀⟩, Hraw, Hpool'⟩
    have hsm_flat := hsm₀_s hnn_in
    have hsym_in : SymTyMatchesOwn τ_in v_in_llbc hv :=
      hm₀.to_symTyMatchesOwn_of_shrTokMatch hflat hsm_flat
    iexists env₀, pool₀, sym₀, all₀, f_pool'
    isplitl []
    · ipureintro
      refine ⟨.mutProj hbor hflat hsym_in, ?_, fun hnn => ?_, hp₀, hf₀, hfp₀, hcov', hpos', ?_, hsym₀,
        fun r ℓ' => ?_, fun r dir nest projs pipe hpi => ?_⟩
      · simpa [llbcShrLeavesNested, hbor, hflat] using hsm_flat
      · simp [Ty.hasNestedMut, hbor, hflat] at hnn
      · intro x hx
        obtain ⟨h1, h2, h3⟩ := hin₀ x hx
        exact ⟨h1, by simp [Ty.containsRegion, h2], h3⟩
      · dsimp only [valHasShrAt]
        by_cases hrp : (ρ' != r) = Bool.true
        · simp [hrp, hbor, hflat, hsr₀ r ℓ']
        · have hreq : r = ρ' := by
            cases h_eq : (r == ρ')
            · have : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => by
                have : (r == ρ') = Bool.true := beq_iff_eq.mpr h.symm
                rw [this] at h_eq; cases h_eq
              rw [this] at hrp; exact absurd rfl hrp
            · exact beq_iff_eq.mp h_eq
          subst hreq
          simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, false_iff]
          rintro ⟨x, hx, hx1, _⟩
          have := (hin₀ x hx).2.1
          rw [hx1, hnoSelf] at this; cases this
      · cases hpi with
        | base hpb =>
          cases hpb with
          | ignore _ | «mut» _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
        | mutNested _ _ _ hinner_pi =>
          by_cases hrr : r == ρ'
          · simp only [hrr, ↓reduceIte]
            exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
          · have hrne : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => hrr (beq_iff_eq.mpr h.symm)
            simp only [hrr, Bool.false_eq_true, ↓reduceIte]
            dsimp only [adtShrSlotsAt, llbcNestedAdtShrSlotsAt]
            simp only [hrne, Bool.true_and, hbor, hflat, List.nil_append]
            by_cases hcr : τ_in.containsRegion r = Bool.true
            · simp only [hcr, ↓reduceIte]
              have heq_nn := llbcNestedAdtShrSlotsAt_eq_nil_of_hasNestedMut_false
                (r := r) (v := v_in_llbc) hnn_in
              iintro ⟨Hshr, Hcp⟩
              iapply (hsh₀ r _ _ _ _ hinner_pi)
              rw [heq_nn, List.append_nil]; iframe Hshr Hcp
            · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
              obtain ⟨hp_nil, _⟩ := projInputNested_projs_eq_nil_of_containsRegion_false hcf hinner_pi
              simp only [hcr, Bool.false_eq_true, ↓reduceIte, hp_nil]
              exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
    · iframe Hraw Hpool'
  | @symProjInner σ τ_sv τ hbor hflat hregs heq _ hnoRawPtr =>
    intro f f_pool v_llbc hv hf_cov hf_pos
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %shrOrig, _, %hS_sym, %hm_sv, %htok_sv, _, %hfeq, _⟩, Hsb, Hpool⟩
    subst hfeq
    obtain ⟨symShrs, hsm_s, hmap_eq, hcov⟩ :=
      symShrLeaves_to_shrTokMatch_of_eqUpToRegions heq hnoRawPtr hflat hm_sv htok_sv
    have hm_t := (hm_sv.of_eqUpToRegions_noRawPtr heq hnoRawPtr).to_tyMatchesLLBC_of_flatMut hflat
    have hnn : τ.hasNestedMut = Bool.false := hasNestedMut_eq_false_of_flatMut_noSum hflat hnsum
    iexists [], [], symShrs, symShrs, f_pool
    isplitl []
    · ipureintro
      refine ⟨hm_t, ?_, (fun _ => hsm_s), by simp, rfl,
        by simp [shrFoldNested, FracMap.empty_add], hf_cov, hf_pos,
        (fun _ hx => by cases hx), (fun x hx => hregs x.1 (hcov x hx)),
        (fun r ℓ' => by simp [show valHasShrAt Ω r ℓ' (.symB σ τ_sv) τ = Bool.false by cases τ <;> rfl]),
        fun r dir nest projs pipe hpi => ?_⟩
      · rw [llbcShrLeavesNested_eq_llbcShrLeaves_of_noNestedMut hnn hm_t]; exact hsm_s
      · cases hpi with
        | base hpb =>
          cases hpb with
          | ignore _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
          | symProj _ _ _ _ _ =>
            dsimp only [absProjShrOutputs, projShrAtom]; rw [hS_sym]
            dsimp only [SymReal.shrOrig, SymReal.lv]
            have heq_map : shrOrig = symShrs.map (fun x => (x.2.1, x.2.2.1, x.2.2.2)) := hmap_eq.symm
            rw [heq_map]
            iintro ⟨Hshr, Hcp⟩
            icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
              (adtShrSlotsAt r τ v_llbc) (llbcNestedAdtShrSlotsAt r τ v_llbc)).mp $$ Hcp with ⟨Hc1, _⟩
            isplitl [Hshr Hc1]
            · iapply (projResShr_iff_rawShrTokBag_concreteProjShr (GF := GF) (γt := γt)
                (r := r) hm_t hflat hsm_s).mpr; iframe Hshr Hc1
            · ipureintro; trivial
        | symProjInner _ _ _ _ =>
          dsimp only [absProjShrOutputs, projShrAtom]; rw [hS_sym]
          dsimp only [SymReal.shrOrig, SymReal.lv]
          have heq_map : shrOrig = symShrs.map (fun x => (x.2.1, x.2.2.1, x.2.2.2)) := hmap_eq.symm
          rw [heq_map]
          iintro ⟨Hshr, Hcp⟩
          icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
            (adtShrSlotsAt r τ v_llbc) (llbcNestedAdtShrSlotsAt r τ v_llbc)).mp $$ Hcp with ⟨Hc1, _⟩
          isplitl [Hshr Hc1]
          · iapply (projResShr_iff_rawShrTokBag_concreteProjShr (GF := GF) (γt := γt)
              (r := r) hm_t hflat hsm_s).mpr; iframe Hshr Hc1
          · ipureintro; trivial
    · isplitl [Hsb]
      · irevert Hsb; dsimp only [symRawShrBagOf]; rw [hS_sym]; dsimp only [SymReal.shrOrig]; iintro ⟨Htok, _⟩
        have hiff : symRawShrTokBag (GF := GF) γt shrOrig ⊢
            rawShrTokBag γt (shrOrig.map fun x => (x.1, x.2.1.toShrFrac, x.2.2)) := by
          clear hsm_s hmap_eq hcov hm_t hS_sym hm_sv htok_sv hnn
          induction shrOrig with
          | nil => dsimp only [symRawShrTokBag, List.map, rawShrTokBag]; exact .rfl
          | cons x xs ih =>
            dsimp only [symRawShrTokBag, List.map, rawShrTokBag]
            refine BI.sep_mono ?_ ih
            dsimp only [symRawShrTok, rawShrTok]
            iintro ⟨%a_pl, Hsh, Had⟩; iexists a_pl; iframe Had Hsh
        ihave Hraw := hiff $$ Htok
        rw [← hmap_eq, List.map_map]
        irevert Hraw; dsimp only [Function.comp_def]; iintro Hraw; iexact Hraw
      · iexact Hpool

/-! ### `ProjInputNested` Extraction & `callArgsNested_extract` -/

theorem llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.mayEmitDirectMutProj r = Bool.false → llbcMutProjSlotsAt r τ v = []
  | .pair τ₀ τ₁, v, h => by
    cases v with
    | pair v₀ v₁ =>
      simp only [Ty.mayEmitDirectMutProj, Bool.or_eq_false_iff] at h
      simp [llbcMutProjSlotsAt, llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false h.1,
        llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false h.2]
    | _ => rfl
  | .sum τ₀ τ₁, _, h => by
    simp only [Ty.mayEmitDirectMutProj] at h
    cases hg : giveBackDataTy? [r] (.sum τ₀ τ₁) with
    | none => simp [llbcMutProjSlotsAt, hg]
    | some _ => simp [hg] at h
  | .adt s, _, h => by
    simp only [Ty.mayEmitDirectMutProj, Bool.and_eq_false_iff] at h
    rcases h with hb | hg
    · have hg' : giveBackDataTy? [r] (.adt s) = none :=
        giveBackDataTy?_eq_none_of_hasBorrows_false [r] (by simpa [Ty.hasBorrows] using hb)
      simp [llbcMutProjSlotsAt, hg']
    · cases hg' : giveBackDataTy? [r] (.adt s) with
      | none => simp [llbcMutProjSlotsAt, hg']
      | some _ => simp [hg'] at hg
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .unsafeCell _, _, _
  | .ref _ _, _, _ | .refMut _ _, _, _ => rfl

theorem mayEmitDirectMutProj_false_of_hasBorrows_false {r : RegionVar} :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.mayEmitDirectMutProj r = Bool.false
  | .pair τ₀ τ₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.mayEmitDirectMutProj, mayEmitDirectMutProj_false_of_hasBorrows_false h.1,
      mayEmitDirectMutProj_false_of_hasBorrows_false h.2]
  | .sum τ₀ τ₁, h => by
    have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] h
    simp [Ty.mayEmitDirectMutProj, hg]
  | .adt s, h => by simp [Ty.hasBorrows] at h; simp [Ty.mayEmitDirectMutProj, h]
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .ref _ _, _ | .refMut _ _, _ => rfl

theorem llbcNestedPendingLoansAt_eq_nil_of_hasNestedMut_false {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.hasNestedMut = Bool.false → llbcNestedPendingLoansAt r τ v = []
  | .pair τ₀ τ₁, v, h => by
    cases v with
    | pair v₀ v₁ =>
      simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at h
      simp [llbcNestedPendingLoansAt, llbcNestedPendingLoansAt_eq_nil_of_hasNestedMut_false h.1,
        llbcNestedPendingLoansAt_eq_nil_of_hasNestedMut_false h.2]
    | _ => rfl
  | .refMut _ τ_in, v, h => by
    cases v with
    | borrowMut _ _ =>
      simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
      rcases h.1 with h1 | h1 <;> simp [llbcNestedPendingLoansAt, h1]
    | _ => rfl
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .unsafeCell _, _, _
  | .sum _ _, _, _ | .adt _, _, _ | .ref _ _, _, _ => rfl

theorem llbcNestedParamMutSlotsAt_eq_nil_of_hasNestedMut_false {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.hasNestedMut = Bool.false → llbcNestedParamMutSlotsAt r τ v = []
  | .pair τ₀ τ₁, v, h => by
    cases v with
    | pair v₀ v₁ =>
      simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at h
      simp [llbcNestedParamMutSlotsAt, llbcNestedParamMutSlotsAt_eq_nil_of_hasNestedMut_false h.1,
        llbcNestedParamMutSlotsAt_eq_nil_of_hasNestedMut_false h.2]
    | _ => rfl
  | .refMut _ τ_in, v, h => by
    cases v with
    | borrowMut _ _ =>
      simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
      rcases h.1 with h1 | h1 <;> simp [llbcNestedParamMutSlotsAt, h1]
    | _ => rfl
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .unsafeCell _, _, _
  | .sum _ _, _, _ | .adt _, _, _ | .ref _ _, _, _ => rfl

private theorem eraseDups_eq_nil_iff_ns {α : Type _} [BEq α] (xs : List α)
    (h : xs.eraseDups = []) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have hmem : x ∈ (x :: xs).eraseDups := by
      have hloop : ∀ (l acc : List α), x ∈ acc → x ∈ List.eraseDupsBy.loop (· == ·) l acc := by
        intro l; induction l with
        | nil => intro acc ha; simpa [List.eraseDupsBy.loop, List.mem_reverse] using ha
        | cons y l ih =>
          intro acc ha
          dsimp only [List.eraseDupsBy.loop]
          split
          · exact ih acc ha
          · exact ih (y :: acc) (List.mem_cons_of_mem _ ha)
      exact hloop xs [x] List.mem_cons_self
    rw [h] at hmem; cases hmem

theorem llbcNestedSlots_eq_nil_of_outer {r : RegionVar} :
    ∀ {τ : Ty} (v : LLBC.Val), τ.collectNestedOuterRegions r = [] →
      llbcNestedPendingLoansAt r τ v = [] ∧
      llbcNestedParamMutSlotsAt r τ v = [] ∧
      llbcNestedAdtShrSlotsAt r τ v = []
  | .pair τ₀ τ₁, v, h => by
    cases v with
    | pair v₀ v₁ =>
      dsimp only [Ty.collectNestedOuterRegions] at h
      have happ := List.append_eq_nil_iff.mp (eraseDups_eq_nil_iff_ns _ h)
      obtain ⟨h0a, h0b, h0c⟩ := llbcNestedSlots_eq_nil_of_outer v₀ happ.1
      obtain ⟨h1a, h1b, h1c⟩ := llbcNestedSlots_eq_nil_of_outer v₁ happ.2
      exact ⟨by simp [llbcNestedPendingLoansAt, h0a, h1a],
             by simp [llbcNestedParamMutSlotsAt, h0b, h1b],
             by simp [llbcNestedAdtShrSlotsAt, h0c, h1c]⟩
    | _ => exact ⟨rfl, rfl, rfl⟩
  | .refMut ρ' τ_in, v, h => by
    cases v with
    | borrowMut _ _ =>
      dsimp only [Ty.collectNestedOuterRegions] at h
      by_cases hc : ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r
      · simp only [hc, ↓reduceIte] at h
        have := eraseDups_eq_nil_iff_ns _ h; cases this
      · have hcf : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.false :=
          Bool.eq_false_iff.mpr hc
        simp [llbcNestedPendingLoansAt, llbcNestedParamMutSlotsAt, llbcNestedAdtShrSlotsAt, hcf]
    | _ => exact ⟨rfl, rfl, rfl⟩
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .unsafeCell _, _, _
  | .sum _ _, _, _ | .adt _, _, _ | .ref _ _, _, _ => ⟨rfl, rfl, rfl⟩

/-- Pure LLBC representation facts peekable from `OwnValFrac` for a `WellTypedArgNested`. -/
def WellTypedArgLLBCFacts (L : Loan → LLBC.Loan) (S_sym : SymCtx) :
    Ty → LLBCSharp.Val → LLBC.Val → Prop
  | .pair τ₀ τ₁, .pair v₀ v₁, v_llbc =>
      ∃ v_llbc₀ v_llbc₁, v_llbc = .pair v_llbc₀ v_llbc₁ ∧
        WellTypedArgLLBCFacts L S_sym τ₀ v₀ v_llbc₀ ∧
        WellTypedArgLLBCFacts L S_sym τ₁ v₁ v_llbc₁
  | .sum τ₀ _, .left v₀ _, v_llbc =>
      ∃ v_llbc₀ τ₁', v_llbc = .left v_llbc₀ τ₁' ∧ WellTypedArgLLBCFacts L S_sym τ₀ v₀ v_llbc₀
  | .sum _ τ₁, .right v₁ _, v_llbc =>
      ∃ v_llbc₁ τ₀', v_llbc = .right v_llbc₁ τ₀' ∧ WellTypedArgLLBCFacts L S_sym τ₁ v₁ v_llbc₁
  | .refMut _ τ_in, .borrowMut ℓ v_in, v_llbc =>
      ∃ v_in_llbc, v_llbc = .borrowMut (L ℓ) v_in_llbc ∧
        WellTypedArgLLBCFacts L S_sym τ_in v_in v_in_llbc
  | _, .symB σ τ_sv, v_llbc =>
      ∃ shrOrig hv_sb, S_sym σ = some (.owned v_llbc shrOrig) ∧
        SymShrTokMatch shrOrig (symShrLeaves τ_sv v_llbc hv_sb)
  | _, _, _ => True

private theorem ownValLoanFrac_peek_argFacts {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {τ : Ty} {fb fl : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal},
      OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢
        ⌜WellTypedArgLLBCFacts L S_sym τ v v_llbc⌝ ∗
          OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym
  | τ, fb, fl, .pair v₀ v₁, v_llbc, hv => by
    cases τ with
    | pair τ₀ τ₁ =>
      dsimp only [OwnValLoanFrac]
      iintro ⟨%v0, %v1, %hv0, %hv1, %fb0, %fb1, %fl0, %fl1, %hp, H0, H1⟩
      icases ownValLoanFrac_peek_argFacts (τ := τ₀) $$ H0 with ⟨%hf0, H0'⟩
      icases ownValLoanFrac_peek_argFacts (τ := τ₁) $$ H1 with ⟨%hf1, H1'⟩
      isplitl []
      · ipureintro; exact ⟨v0, v1, hp.1, hf0, hf1⟩
      · iexists v0, v1, hv0, hv1, fb0, fb1, fl0, fl1
        isplitl []; · ipureintro; exact hp
        · iframe H0' H1'
    | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | sum _ _ | ref _ _ | refMut _ _ =>
      iintro H; isplitl []; · ipureintro; trivial
      · iexact H
  | τ, fb, fl, .left v₀ τ₁', v_llbc, hv => by
    cases τ with
    | sum τ₀ _ =>
      dsimp only [OwnValLoanFrac]
      iintro ⟨%v0, %t1, %hv0, %hp, H0⟩
      icases ownValLoanFrac_peek_argFacts (τ := τ₀) $$ H0 with ⟨%hf0, H0'⟩
      isplitl []
      · ipureintro; exact ⟨v0, t1, hp.1, hf0⟩
      · iexists v0, t1, hv0; isplitl []; · ipureintro; exact hp
        · iexact H0'
    | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | pair _ _ | ref _ _ | refMut _ _ =>
      iintro H; isplitl []; · ipureintro; trivial
      · iexact H
  | τ, fb, fl, .right v₁ τ₀', v_llbc, hv => by
    cases τ with
    | sum _ τ₁ =>
      dsimp only [OwnValLoanFrac]
      iintro ⟨%v1, %t0, %hv1, %hp, H1⟩
      icases ownValLoanFrac_peek_argFacts (τ := τ₁) $$ H1 with ⟨%hf1, H1'⟩
      isplitl []
      · ipureintro; exact ⟨v1, t0, hp.1, hf1⟩
      · iexists v1, t0, hv1; isplitl []; · ipureintro; exact hp
        · iexact H1'
    | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | pair _ _ | ref _ _ | refMut _ _ =>
      iintro H; isplitl []; · ipureintro; trivial
      · iexact H
  | τ, fb, fl, .borrowMut ℓ v_in, v_llbc, hv => by
    cases τ with
    | refMut _ τ_in =>
      dsimp only [OwnValLoanFrac]
      iintro ⟨%vin, %heq, H_in⟩
      icases ownValLoanFrac_peek_argFacts (τ := τ_in) $$ H_in with ⟨%hf_in, H_in'⟩
      isplitl []
      · ipureintro; exact ⟨vin, heq, hf_in⟩
      · iexists vin; isplitl []; · ipureintro; exact heq
        · iexact H_in'
    | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | pair _ _ | sum _ _ | ref _ _ =>
      iintro H; isplitl []; · ipureintro; trivial
      · iexact H
  | τ, fb, fl, .symB σ τ_sv, v_llbc, hv => by
    dsimp only [OwnValLoanFrac]
    iintro ⟨%shrOrig, %hp⟩
    isplitl []
    · ipureintro
      cases τ <;> exact ⟨shrOrig, hv, hp.2.1, hp.2.2.2.1⟩
    · iexists shrOrig; ipureintro; exact hp
  | τ, fb, fl, .lit _, _, _ | τ, fb, fl, .rawPtr _ _ _, _, _ | τ, fb, fl, .bot _, _, _
  | τ, fb, fl, .loanMut _ _, _, _ | τ, fb, fl, .loanShr _ _, _, _ | τ, fb, fl, .borrowShr _ _, _, _
  | τ, fb, fl, .borrowRes _ _, _, _ | τ, fb, fl, .sym _ _, _, _ | τ, fb, fl, .ignored _, _, _ => by
    iintro H; isplitl []; · ipureintro; cases τ <;> trivial
    · iexact H

theorem ownValFrac_peek_argFacts {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} {τ : Ty} {f : FracMap} {v : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : DataVal} :
    OwnValFrac (GF := GF) γt L S ρ f v v_llbc hv S_sym ⊢
      ⌜WellTypedArgLLBCFacts L S_sym τ v v_llbc⌝ ∗
        OwnValFrac (GF := GF) γt L S ρ f v v_llbc hv S_sym := by
  dsimp only [OwnValFrac]
  iintro ⟨%fl, H⟩
  icases ownValLoanFrac_peek_argFacts (τ := τ) $$ H with ⟨%hf, H'⟩
  isplitl []; · ipureintro; exact hf
  · iexists fl; iexact H'

theorem symShrTokMatch_eq_nil_of_right_nil :
    ∀ {xs : ShrList}, SymShrTokMatch xs [] → xs = []
  | [], _ => rfl
  | _ :: _, h => by simp [SymShrTokMatch.nil_iff] at h

theorem symRawShrTokBag_eq_emp_of_nil {γt : LLBC.ThreadId} :
    symRawShrTokBag (GF := GF) γt [] = (emp : IProp GF) := rfl

theorem llbcBorrowsOutAtNested_eq_nil_of_hasMutBorrows_false {r : RegionVar} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val}, τ.hasMutBorrows = Bool.false →
      llbcBorrowsOutAtNested r τ v_llbc = []
  | .pair τ₀ τ₁, v_llbc, h => by
    cases v_llbc with
    | pair v₀ v₁ =>
      simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
      simp [llbcBorrowsOutAtNested,
        llbcBorrowsOutAtNested_eq_nil_of_hasMutBorrows_false h.1,
        llbcBorrowsOutAtNested_eq_nil_of_hasMutBorrows_false h.2]
    | _ => rfl
  | .refMut _ _, _, h => by simp [Ty.hasMutBorrows] at h
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .unsafeCell _, _, _
  | .sum _ _, _, _ | .adt _, _, _ | .ref _ _, _, _ => rfl

theorem llbcBorrowsOutAtNested_eq_nil_of_containsRegion_false {r : RegionVar} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val}, τ.containsRegion r = Bool.false →
      llbcBorrowsOutAtNested r τ v_llbc = []
  | .pair τ₀ τ₁, v_llbc, h => by
    cases v_llbc with
    | pair v₀ v₁ =>
      simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
      simp [llbcBorrowsOutAtNested,
        llbcBorrowsOutAtNested_eq_nil_of_containsRegion_false h.1,
        llbcBorrowsOutAtNested_eq_nil_of_containsRegion_false h.2]
    | _ => rfl
  | .refMut ρ' τ_in, v_llbc, h => by
    cases v_llbc with
    | borrowMut _ _ =>
      simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
      have hne : (ρ' == r) = Bool.false := by
        cases h_eq : (ρ' == r)
        · rfl
        · exact absurd (beq_iff_eq.mp h_eq) (by intro heq; subst heq; simp at h)
      simp [llbcBorrowsOutAtNested, hne]
    | _ => rfl
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .unsafeCell _, _, _
  | .sum _ _, _, _ | .adt _, _, _ | .ref _ _, _, _ => rfl

theorem llbcBorrowsOutAtNested_eq_nil_of_isSymProjHead {r : RegionVar} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val}, τ.isSymProjHead = Bool.true →
      llbcBorrowsOutAtNested r τ v_llbc = []
  | .pair _ _, _, h => by simp [Ty.isSymProjHead] at h
  | .refMut _ _, _, h => by simp [Ty.isSymProjHead] at h
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .unsafeCell _, _, _
  | .sum _ _, _, _ | .adt _, _, _ | .ref _ _, _, _ => rfl

theorem list_forall₂_append_ns {α β : Type _} {R : α → β → Prop}
    {xs₀ xs₁ : List α} {ys₀ ys₁ : List β}
    (h₀ : List.Forall₂ R xs₀ ys₀) (h₁ : List.Forall₂ R xs₁ ys₁) :
    List.Forall₂ R (xs₀ ++ xs₁) (ys₀ ++ ys₁) := by
  induction h₀ with
  | nil => exact h₁
  | cons hx _ ih => exact .cons hx ih

theorem llbcBorrowsOutAtNested_eq_nil_of_hasBorrows_false {r : RegionVar} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val}, τ.hasBorrows = Bool.false →
      llbcBorrowsOutAtNested r τ v_llbc = []
  | .pair _ _, v_llbc, h => by
    cases v_llbc with
    | pair v₀ v₁ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
      simp [llbcBorrowsOutAtNested,
        llbcBorrowsOutAtNested_eq_nil_of_hasBorrows_false h.1,
        llbcBorrowsOutAtNested_eq_nil_of_hasBorrows_false h.2]
    | _ => rfl
  | .refMut _ _, _, h => by simp [Ty.hasBorrows] at h
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .unsafeCell _, _, _
  | .sum _ _, _, _ | .adt _, _, _ | .ref _ _, _, _ => rfl

private theorem hasMutBorrows_false_of_canUnfoldShared :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.hasMutBorrows = Bool.false := by
  intro τ h
  induction τ with
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at h
    simp [Ty.hasMutBorrows, ih₀ h.1, ih₁ h.2]
  | ref _ _ ih =>
    simp only [Ty.canUnfoldShared] at h
    exact ih h
  | bool | int | unit => rfl
  | rawPtr _ | refMut _ _ | sum _ _ | unsafeCell _ | adt _ =>
    simp [Ty.canUnfoldShared] at h

theorem projInput_dir_eq_nil_of_giveBack_none {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {dir : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ dir projs →
      giveBackDataTy? [r] τ = none →
      dir.flatMap activeBorrowMutTys = [] := by
  intro v τ dir projs hpi hg
  induction hpi with
  | ignore _ => rfl
  | pair _ _ iha ihb =>
    unfold giveBackDataTy? combinePairBackTy at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    rw [List.flatMap_append, iha hga, ihb hgb, List.nil_append]
  | sumLeft _ _ _ iha =>
    unfold giveBackDataTy? at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    exact iha hga
  | sumRight _ _ _ ihb =>
    unfold giveBackDataTy? at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    exact ihb hgb
  | shared _ => simp [activeBorrowMutTys]
  | sharedOpaque _ _ _ _ _ => split <;> simp [activeBorrowMutTys]
  | sharedNested _ hunf _ _ _ ih =>
    rw [List.flatMap_append, ih (giveBackDataTy?_singleton_eq_none_of_hasMutBorrows_false r
      (hasMutBorrows_false_of_canUnfoldShared hunf))]
    split <;> simp [activeBorrowMutTys]
  | «mut» _ =>
    dsimp only [giveBackDataTy?] at hg
    have hc : ([r].contains r) = Bool.true := by simp
    rw [hc] at hg; cases hg
  | symProj _ _ _ _ _ => rfl

theorem projInput_dir_mem_countBorrowMut {Ω : LLBCSharp.State} {r : RegionVar} {ℓ : Loan} {τ_s : Ty} :
    ∀ {v : Val} {τ : Ty} {dir : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ dir projs →
      (ℓ, τ_s) ∈ dir.flatMap activeBorrowMutTys →
      0 < v.countBorrowMut ℓ := by
  intro v τ dir projs hpi h
  induction hpi with
  | ignore _ | symProj _ _ _ _ _ => cases h
  | pair _ _ ih₀ ih₁ =>
    rw [List.flatMap_append] at h
    rcases List.mem_append.mp h with h0 | h1
    · have := ih₀ h0; dsimp only [Val.countBorrowMut]; omega
    · have := ih₁ h1; dsimp only [Val.countBorrowMut]; omega
  | sumLeft _ _ _ ih₀ => exact ih₀ h
  | sumRight _ _ _ ih₁ => exact ih₁ h
  | shared _ => simp [activeBorrowMutTys] at h
  | sharedOpaque _ _ _ _ _ => split at h <;> simp [activeBorrowMutTys] at h
  | sharedNested _ hunf _ _ hinner =>
    have hnil := projInput_dir_eq_nil_of_giveBack_none hinner
      (giveBackDataTy?_singleton_eq_none_of_hasMutBorrows_false r
        (hasMutBorrows_false_of_canUnfoldShared hunf))
    rw [List.flatMap_append, hnil, List.append_nil] at h
    split at h <;> simp [activeBorrowMutTys] at h
  | «mut» _ =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, activeBorrowMutTys,
      List.mem_singleton] at h
    obtain ⟨rfl, _⟩ := Prod.mk.inj h
    simp only [Val.countBorrowMut, beq_self_eq_true, ↓reduceIte]; omega

theorem projInputNested_dir_mem_countBorrowMut {Ω : LLBCSharp.State}
    {r : RegionVar} {ℓ : Loan} {τ_s : Ty} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty}
      {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      (ℓ, τ_s) ∈ dir.flatMap activeBorrowMutTys →
      0 < v.countBorrowMut ℓ := by
  intro allowAny v τ dir nest projs pipe hpi hm
  induction hpi with
  | base h => exact projInput_dir_mem_countBorrowMut h hm
  | pair _ _ ih₀ ih₁ =>
    rw [List.flatMap_append] at hm
    rcases List.mem_append.mp hm with h0 | h1
    · have := ih₀ h0; dsimp only [Val.countBorrowMut]; omega
    · have := ih₁ h1; dsimp only [Val.countBorrowMut]; omega
  | sumLeft _ _ _ ih₀ => exact ih₀ hm
  | sumRight _ _ _ ih₁ => exact ih₁ hm
  | mutNested _ _ _ _ _ =>
    split at hm
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, activeBorrowMutTys,
        List.mem_singleton] at hm
      obtain ⟨rfl, _⟩ := Prod.mk.inj hm
      simp only [Val.countBorrowMut, beq_self_eq_true, ↓reduceIte]; omega
    · cases hm
  | symProjInner _ _ _ _ => cases hm

theorem projInputNested_nest_mem_countBorrowMut {Ω : LLBCSharp.State}
    {r : RegionVar} {ℓ : Loan} {τ_s : Ty} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty}
      {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      (ℓ, τ_s) ∈ nest.flatMap activeBorrowMutTys →
      0 < v.countBorrowMut ℓ := by
  intro allowAny v τ dir nest projs pipe hpi hm
  induction hpi with
  | base _ => cases hm
  | pair _ _ ih₀ ih₁ =>
    rw [List.flatMap_append] at hm
    rcases List.mem_append.mp hm with h0 | h1
    · have := ih₀ h0; dsimp only [Val.countBorrowMut]; omega
    · have := ih₁ h1; dsimp only [Val.countBorrowMut]; omega
  | sumLeft _ _ _ ih₀ => exact ih₀ hm
  | sumRight _ _ _ ih₁ => exact ih₁ hm
  | mutNested _ _ _ hinner ih =>
    split at hm
    · cases hm
    · rw [List.flatMap_append] at hm
      rcases List.mem_append.mp hm with h0 | h1
      · have := projInputNested_dir_mem_countBorrowMut hinner h0
        dsimp only [Val.countBorrowMut]; split <;> omega
      · have := ih h1; dsimp only [Val.countBorrowMut]; split <;> omega
  | symProjInner _ _ _ _ => cases hm

theorem eqUpToRegions_hasTopRef_ns {τ₁ τ₂ : Ty} (h : EqUpToRegions τ₁ τ₂) :
    τ₁.hasTopRef = τ₂.hasTopRef := by
  induction h with
  | pair _ _ ih₀ ih₁ => simp [Ty.hasTopRef, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => simp [Ty.hasTopRef, ih₀, ih₁]
  | _ => rfl

theorem projInput_borrowsOut_match {Ω : LLBCSharp.State} {regions : List RegionVar}
    {L : Loan → LLBC.Loan} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {v_llbc : LLBC.Val} {dir : List Val} {projs : List AbsProj},
      WellTypedArgNested Ω regions Bool.false v τ →
      WellTypedArgLLBCFacts L S_sym τ v v_llbc →
      ProjInput Ω r v τ dir projs →
      List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutAtNested r τ v_llbc)
        (dir.flatMap activeBorrowMutTys) := by
  intro v τ v_llbc dir projs hwt hfacts hpi
  induction hpi generalizing v_llbc with
  | ignore hnoReg =>
    rw [llbcBorrowsOutAtNested_eq_nil_of_containsRegion_false hnoReg]
    exact .nil
  | @pair v₀ v₁ τ₀ τ₁ dir₀ dir₁ projs₀ projs₁ h₀ h₁ ih₀ ih₁ =>
    have pairComb :
        ∀ (hw₀ : WellTypedArgNested Ω regions Bool.false v₀ τ₀)
          (hw₁ : WellTypedArgNested Ω regions Bool.false v₁ τ₁),
          List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
            (llbcBorrowsOutAtNested r (.pair τ₀ τ₁) v_llbc)
            ((dir₀ ++ dir₁).flatMap activeBorrowMutTys) := by
      intro hw₀ hw₁
      obtain ⟨v0, v1, rfl, hf0, hf1⟩ := hfacts
      dsimp only [llbcBorrowsOutAtNested]; rw [List.flatMap_append]
      exact list_forall₂_append_ns (ih₀ hw₀ hf0) (ih₁ hw₁ hf1)
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] hnb
        rw [projInput_dir_eq_nil_of_giveBack_none (.pair h₀ h₁) hg,
          llbcBorrowsOutAtNested_eq_nil_of_hasBorrows_false hnb]
        exact .nil
      | pair hw₀ hw₁ => exact pairComb (.base hw₀) (.base hw₁)
    | pair hw₀ hw₁ => exact pairComb hw₀ hw₁
  | @sumLeft _ _ τ₀ τ₁ dir₀ _ h₀ _ hnm _ =>
    have hg0 : giveBackDataTy? [r] τ₀ = none := by
      dsimp only [giveBackDataTy?] at hnm
      cases h0g : giveBackDataTy? [r] τ₀ <;> cases h1g : giveBackDataTy? [r] τ₁ <;>
        simp [h0g, h1g] at hnm
      rfl
    have hdir0 := projInput_dir_eq_nil_of_giveBack_none h₀ hg0
    have hll : llbcBorrowsOutAtNested r (.sum τ₀ τ₁) v_llbc = [] := by
      cases v_llbc <;> rfl
    rw [hdir0, hll]; exact .nil
  | @sumRight _ _ τ₀ τ₁ dir₁ _ h₁ _ hnm _ =>
    have hg1 : giveBackDataTy? [r] τ₁ = none := by
      dsimp only [giveBackDataTy?] at hnm
      cases h0g : giveBackDataTy? [r] τ₀ <;> cases h1g : giveBackDataTy? [r] τ₁ <;>
        simp [h0g, h1g] at hnm
      rfl
    have hdir1 := projInput_dir_eq_nil_of_giveBack_none h₁ hg1
    have hll : llbcBorrowsOutAtNested r (.sum τ₀ τ₁) v_llbc = [] := by
      cases v_llbc <;> rfl
    rw [hdir1, hll]; exact .nil
  | shared _ =>
    rw [show llbcBorrowsOutAtNested r (.ref _ _) v_llbc = [] from by cases v_llbc <;> rfl]
    simp [activeBorrowMutTys]
  | sharedOpaque _ _ _ _ _ =>
    rw [show llbcBorrowsOutAtNested r (.ref _ _) v_llbc = [] from by cases v_llbc <;> rfl]
    split <;> simp [activeBorrowMutTys]
  | sharedNested _ hunf _ _ hinner =>
    rw [show llbcBorrowsOutAtNested r (.ref _ _) v_llbc = [] from by cases v_llbc <;> rfl]
    have hnil := projInput_dir_eq_nil_of_giveBack_none hinner
      (giveBackDataTy?_singleton_eq_none_of_hasMutBorrows_false r
        (hasMutBorrows_false_of_canUnfoldShared hunf))
    rw [List.flatMap_append, hnil, List.append_nil]
    split <;> simp [activeBorrowMutTys]
  | @«mut» ℓ v_in τ_in hnoBor =>
    obtain ⟨vin, rfl, _⟩ := hfacts
    dsimp only [llbcBorrowsOutAtNested]
    simp only [beq_self_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, activeBorrowMutTys]
    exact .cons ⟨rfl, rfl⟩ .nil
  | @symProj σ τ_sv τ hreg hflat heq =>
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic _ hp _ _ => simp [Val.isPlainVal] at hp
      | symProj _ _ _ _ hhead _ _ =>
        rw [llbcBorrowsOutAtNested_eq_nil_of_isSymProjHead hhead]
        exact .nil

theorem projInputNested_dir_eq_nil_of_hasMutBorrows_false {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty}
      {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      τ.hasMutBorrows = Bool.false →
      dir.flatMap activeBorrowMutTys = []
  | _, _, _, _, _, _, _, .base h, hm =>
    projInput_dir_eq_nil_of_giveBack_none h (giveBackDataTy?_singleton_eq_none_of_hasMutBorrows_false r hm)
  | _, _, _, _, _, _, _, .pair h₀ h₁, hm => by
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm
    simp [List.flatMap_append, projInputNested_dir_eq_nil_of_hasMutBorrows_false h₀ hm.1,
      projInputNested_dir_eq_nil_of_hasMutBorrows_false h₁ hm.2]
  | _, _, _, _, _, _, _, .sumLeft h₀ _ _, hm => by
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm
    exact projInputNested_dir_eq_nil_of_hasMutBorrows_false h₀ hm.1
  | _, _, _, _, _, _, _, .sumRight h₁ _ _, hm => by
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm
    exact projInputNested_dir_eq_nil_of_hasMutBorrows_false h₁ hm.2
  | _, _, _, _, _, _, _, .mutNested _ _ _ _, hm => by simp [Ty.hasMutBorrows] at hm
  | _, _, _, _, _, _, _, .symProjInner _ _ _ _, _ => rfl

theorem projInputNested_dir_eq_nil_of_hasBorrows_false {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty}
      {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      τ.hasBorrows = Bool.false →
      dir.flatMap activeBorrowMutTys = []
  | _, _, _, _, _, _, _, .base h, hb =>
    projInput_dir_eq_nil_of_giveBack_none h (giveBackDataTy?_eq_none_of_hasBorrows_false [r] hb)
  | _, _, _, _, _, _, _, .pair h₀ h₁, hb => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp [List.flatMap_append, projInputNested_dir_eq_nil_of_hasBorrows_false h₀ hb.1,
      projInputNested_dir_eq_nil_of_hasBorrows_false h₁ hb.2]
  | _, _, _, _, _, _, _, .sumLeft h₀ _ _, hb => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    exact projInputNested_dir_eq_nil_of_hasBorrows_false h₀ hb.1
  | _, _, _, _, _, _, _, .sumRight h₁ _ _, hb => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    exact projInputNested_dir_eq_nil_of_hasBorrows_false h₁ hb.2
  | _, _, _, _, _, _, _, .mutNested _ _ _ _, hb => by simp [Ty.hasBorrows] at hb
  | _, _, _, _, _, _, _, .symProjInner _ _ _ _, hb => rfl

theorem projInputNested_borrowsOut_match {Ω : LLBCSharp.State}
    {regions : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {v_llbc : LLBC.Val} {dir nest : List Val} {projs pipe : List AbsProj},
      WellTypedArgNested Ω regions Bool.false v τ →
      WellTypedArgLLBCFacts L S_sym τ v v_llbc →
      τ.noNestedMutInSum = Bool.true →
      ProjInputNested Ω r Bool.false v τ dir nest projs pipe →
      List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutAtNested r τ v_llbc)
        (dir.flatMap activeBorrowMutTys) := by
  intro v τ v_llbc dir nest projs pipe hwt hfacts hnsum hpi
  generalize ha : Bool.false = allowAny at hwt hpi
  induction hpi generalizing v_llbc with
  | base h => subst ha; exact projInput_borrowsOut_match hwt hfacts h
  | @pair _ v₀ v₁ τ₀ τ₁ dir₀ dir₁ _ _ projs₀ projs₁ _ _ h₀ h₁ ih₀ ih₁ =>
    subst ha
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hnsum
    have pairCombine :
        ∀ (hw₀ : WellTypedArgNested Ω regions Bool.false v₀ τ₀)
          (hw₁ : WellTypedArgNested Ω regions Bool.false v₁ τ₁),
          List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
            (llbcBorrowsOutAtNested r (.pair τ₀ τ₁) v_llbc)
            ((dir₀ ++ dir₁).flatMap activeBorrowMutTys) := by
      intro hw₀ hw₁
      obtain ⟨v0, v1, rfl, hf0, hf1⟩ := hfacts
      dsimp only [llbcBorrowsOutAtNested]; rw [List.flatMap_append]
      exact list_forall₂_append_ns (ih₀ hf0 hnsum.1 rfl hw₀) (ih₁ hf1 hnsum.2 rfl hw₁)
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        rw [projInputNested_dir_eq_nil_of_hasBorrows_false (.pair h₀ h₁) hnb,
          llbcBorrowsOutAtNested_eq_nil_of_hasBorrows_false hnb]
        exact .nil
      | pair hw₀ hw₁ => exact pairCombine (.base hw₀) (.base hw₁)
    | pair hw₀ hw₁ => exact pairCombine hw₀ hw₁
  | @sumLeft _ _ _ τ₀ τ₁ _ _ _ _ h₀ _ _ _ =>
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    have hdir : _ = [] := projInputNested_dir_eq_nil_of_hasMutBorrows_false h₀ hnsum.1.2
    have hll : llbcBorrowsOutAtNested r (.sum τ₀ τ₁) v_llbc = [] := by
      cases v_llbc <;> rfl
    rw [hdir, hll]; exact .nil
  | @sumRight _ _ _ τ₀ τ₁ _ _ _ _ h₁ _ _ _ =>
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    have hdir : _ = [] := projInputNested_dir_eq_nil_of_hasMutBorrows_false h₁ hnsum.2
    have hll : llbcBorrowsOutAtNested r (.sum τ₀ τ₁) v_llbc = [] := by
      cases v_llbc <;> rfl
    rw [hdir, hll]; exact .nil
  | @mutNested _ ℓ v_in ρ' τ_in _ _ _ _ hbor hflat _ _ =>
    obtain ⟨vin, rfl, _⟩ := hfacts
    dsimp only [llbcBorrowsOutAtNested]
    by_cases hr : r == ρ'
    · have hr' : (ρ' == r) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hr).symm
      simp only [hr, hr', ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        activeBorrowMutTys]
      exact .cons ⟨rfl, rfl⟩ .nil
    · have hr' : (ρ' == r) = Bool.false :=
        Bool.eq_false_iff.mpr fun h => hr (beq_iff_eq.mpr (beq_iff_eq.mp h).symm)
      simp [hr, hr']
  | symProjInner _ _ _ _ => cases ha

theorem hasNestedMut_false_of_hasBorrows_false :
    ∀ (τ : Ty), τ.hasBorrows = Bool.false → τ.hasNestedMut = Bool.false := by
  intro τ; induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.hasNestedMut, ih₀ h.1, ih₁ h.2]
  | sum _ _ ih₀ ih₁ =>
    intro h; simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.hasNestedMut, ih₀ h.1, ih₁ h.2]
  | ref _ _ | refMut _ _ => intro h; simp [Ty.hasBorrows] at h
  | unsafeCell _ ih => intro h; exact ih h
  | bool | int | unit | rawPtr _ | adt _ => intro _; rfl

theorem collectNestedOuterRegions_eq_nil_of_containsRegion_false {r : RegionVar} :
    ∀ {τ : Ty}, τ.containsRegion r = Bool.false → τ.collectNestedOuterRegions r = [] := by
  intro τ; induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    simp [Ty.collectNestedOuterRegions, ih₀ h.1, ih₁ h.2]
  | sum _ _ ih₀ ih₁ =>
    intro h; simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    simp [Ty.collectNestedOuterRegions, ih₀ h.1, ih₁ h.2]
  | ref _ _ ih =>
    intro h; simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    exact ih h.2
  | unsafeCell _ ih => intro h; exact ih h
  | refMut _ _ ih =>
    intro h; simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    dsimp only [Ty.collectNestedOuterRegions]; simp [h.2]; exact ih h.2
  | bool | int | unit | rawPtr _ | adt _ => intro _; rfl

theorem wellTypedArgNested_base_pendingLoans_nil {Ω : LLBCSharp.State}
    {regions : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {v_llbc : LLBC.Val} {dir : List Val} {projs : List AbsProj},
      WellTypedArgNested Ω regions allowAny v τ →
      WellTypedArgLLBCFacts L S_sym τ v v_llbc →
      τ.noNestedMutInSum = Bool.true →
      ProjInput Ω r v τ dir projs →
      llbcNestedPendingLoansAt r τ v_llbc = [] := by
  intro allowAny v τ v_llbc dir projs hwt hfacts hns hpi
  induction hpi generalizing allowAny v_llbc with
  | ignore hnoReg =>
    exact (llbcNestedSlots_eq_nil_of_outer v_llbc
      (collectNestedOuterRegions_eq_nil_of_containsRegion_false hnoReg)).1
  | @pair v₀ v₁ τ₀ τ₁ _ _ _ _ h₀ h₁ ih₀ ih₁ =>
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hns
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        exact llbcNestedPendingLoansAt_eq_nil_of_hasNestedMut_false (hasNestedMut_false_of_hasBorrows_false _ hnb)
      | pair hw₀ hw₁ =>
        obtain ⟨v0, v1, rfl, hf0, hf1⟩ := hfacts
        dsimp only [llbcNestedPendingLoansAt]
        rw [ih₀ (allowAny := allowAny) (.base hw₀) hf0 hns.1,
          ih₁ (allowAny := allowAny) (.base hw₁) hf1 hns.2]; rfl
    | pair hw₀ hw₁ =>
      obtain ⟨v0, v1, rfl, hf0, hf1⟩ := hfacts
      dsimp only [llbcNestedPendingLoansAt]
      rw [ih₀ (allowAny := allowAny) hw₀ hf0 hns.1,
        ih₁ (allowAny := allowAny) hw₁ hf1 hns.2]; rfl
  | sumLeft _ _ _ _ | sumRight _ _ _ _ =>
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hns
    exact llbcNestedPendingLoansAt_eq_nil_of_hasNestedMut_false
      (by simp [Ty.hasNestedMut, hns.1.1.1, hns.1.1.2])
  | shared _ | sharedOpaque _ _ _ _ _ | sharedNested _ _ _ _ _ => rfl
  | «mut» hnoBor =>
    obtain ⟨vin, rfl, _⟩ := hfacts
    dsimp only [llbcNestedPendingLoansAt]
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | symProj _ hflat _ =>
    exact llbcNestedPendingLoansAt_eq_nil_of_hasNestedMut_false
      (hasNestedMut_eq_false_of_flatMut_noSum hflat hns)

theorem projInputNested_isNested_eq_nil_of_hasNestedMut_false {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty}
      {dir nest : List Val} {projs pipe : List AbsProj},
      τ.hasNestedMut = Bool.false →
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      nest = [] ∧ pipe = [] := by
  intro allowAny v τ dir nest projs pipe hnn hpi
  induction hpi with
  | base _ | symProjInner _ _ _ _ => exact ⟨rfl, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    obtain ⟨rfl, rfl⟩ := ih₀ hnn.1
    obtain ⟨rfl, rfl⟩ := ih₁ hnn.2
    exact ⟨rfl, rfl⟩
  | sumLeft _ _ _ ih₀ =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    exact ih₀ hnn.1
  | sumRight _ _ _ ih₁ =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    exact ih₁ hnn.2
  | mutNested hbor hflat _ _ _ => simp [Ty.hasNestedMut, hbor, hflat] at hnn

theorem projInputNested_pendingLoans_match {Ω : LLBCSharp.State}
    {regions : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {v_llbc : LLBC.Val}
      {dir nest : List Val} {projs pipe : List AbsProj},
      WellTypedArgNested Ω regions allowAny v τ →
      WellTypedArgLLBCFacts L S_sym τ v v_llbc →
      τ.noNestedMutInSum = Bool.true →
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      llbcNestedPendingLoansAt r τ v_llbc =
        pipe.filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) ∧
      ∀ p ∈ pipe, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r] := by
  intro allowAny v τ v_llbc dir nest projs pipe hwt hfacts hnsum hpi
  induction hpi generalizing v_llbc with
  | base hb =>
    exact ⟨wellTypedArgNested_base_pendingLoans_nil hwt hfacts hnsum hb, fun _ hp => by cases hp⟩
  | @pair allowAny' v₀ v₁ τ₀ τ₁ _ _ _ _ _ _ pipe₀ pipe₁ h₀ h₁ ih₀ ih₁ =>
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hnsum
    have pairComb :
        ∀ (hw₀ : WellTypedArgNested Ω regions allowAny' v₀ τ₀)
          (hw₁ : WellTypedArgNested Ω regions allowAny' v₁ τ₁),
          llbcNestedPendingLoansAt r (.pair τ₀ τ₁) v_llbc =
            (pipe₀ ++ pipe₁).filterMap (fun p =>
              match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) ∧
          ∀ p ∈ pipe₀ ++ pipe₁, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r] := by
      intro hw₀ hw₁
      obtain ⟨v0, v1, rfl, hf0, hf1⟩ := hfacts
      obtain ⟨hl0, hm0⟩ := ih₀ hw₀ hf0 hnsum.1
      obtain ⟨hl1, hm1⟩ := ih₁ hw₁ hf1 hnsum.2
      refine ⟨by dsimp only [llbcNestedPendingLoansAt]; rw [List.filterMap_append, hl0, hl1], fun p hp => ?_⟩
      rcases List.mem_append.mp hp with hp0 | hp1
      · exact hm0 p hp0
      · exact hm1 p hp1
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        have hnn := hasNestedMut_false_of_hasBorrows_false _ hnb
        obtain ⟨_, hpi_nil⟩ := projInputNested_isNested_eq_nil_of_hasNestedMut_false hnn (.pair h₀ h₁)
        rw [hpi_nil]
        exact ⟨llbcNestedPendingLoansAt_eq_nil_of_hasNestedMut_false hnn, fun _ hp => by cases hp⟩
      | pair hw₀ hw₁ => exact pairComb (.base hw₀) (.base hw₁)
    | pair hw₀ hw₁ => exact pairComb hw₀ hw₁
  | @sumLeft _ _ _ τ₀ τ₁ _ _ _ _ h₀ _ _ _ =>
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    have hnn : (Ty.sum τ₀ τ₁).hasNestedMut = Bool.false := by simp [Ty.hasNestedMut, hnsum.1.1.1, hnsum.1.1.2]
    obtain ⟨_, hpi_nil⟩ := projInputNested_isNested_eq_nil_of_hasNestedMut_false hnsum.1.1.1 h₀
    rw [hpi_nil]
    exact ⟨llbcNestedPendingLoansAt_eq_nil_of_hasNestedMut_false hnn, fun _ hp => by cases hp⟩
  | @sumRight _ _ _ τ₀ τ₁ _ _ _ _ h₁ _ _ _ =>
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    have hnn : (Ty.sum τ₀ τ₁).hasNestedMut = Bool.false := by simp [Ty.hasNestedMut, hnsum.1.1.1, hnsum.1.1.2]
    obtain ⟨_, hpi_nil⟩ := projInputNested_isNested_eq_nil_of_hasNestedMut_false hnsum.1.1.2 h₁
    rw [hpi_nil]
    exact ⟨llbcNestedPendingLoansAt_eq_nil_of_hasNestedMut_false hnn, fun _ hp => by cases hp⟩
  | @mutNested _ ℓ _ ρ' τ_in _ _ _ _ hbor hflat _ hinner =>
    obtain ⟨vin, rfl, _⟩ := hfacts
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    obtain ⟨_, hpipe⟩ := projInputNested_isNested_eq_nil_of_hasNestedMut_false hnsum.1 hinner
    rw [hpipe]
    dsimp only [llbcNestedPendingLoansAt]
    have hne_sym : (ρ' != r) = (r != ρ') := bne_comm
    rw [hne_sym, hbor, hflat]
    by_cases hcond : r != ρ' && τ_in.containsRegion r
    · simp [hcond]
    · have hcf : (r != ρ' && τ_in.containsRegion r) = Bool.false := Bool.eq_false_iff.mpr hcond
      simp [hcf]
  | @symProjInner σ τ_sv τ _ hflat _ _ =>
    have hnn := hasNestedMut_eq_false_of_flatMut_noSum hflat hnsum
    exact ⟨llbcNestedPendingLoansAt_eq_nil_of_hasNestedMut_false hnn, fun _ hp => by cases hp⟩

theorem projInput_noMutProjBorrows_of_giveBack_none {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {dir : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ dir projs →
      giveBackDataTy? [r] τ = none →
      ∀ p ∈ projs, p.isProjBorrows = Bool.false ∨
        ∃ σ τ_p R, p = .projBorrows σ τ_p R ∧ giveBackDataTy? R τ_p = none := by
  intro v τ dir projs hpi hg p hp
  induction hpi with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ => cases hp
  | sharedNested _ hunf _ _ hinner =>
    rw [projInput_projs_eq_nil_of_canUnfoldShared hinner hunf] at hp
    cases hp
  | pair _ _ iha ihb =>
    unfold giveBackDataTy? combinePairBackTy at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    rcases List.mem_append.mp hp with hp0 | hp1
    · exact iha hga hp0
    · exact ihb hgb hp1
  | sumLeft _ _ _ iha =>
    unfold giveBackDataTy? at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    exact iha hga hp
  | sumRight _ _ _ ihb =>
    unfold giveBackDataTy? at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    exact ihb hgb hp
  | symProj _ _ _ _ _ =>
    simp only [List.mem_singleton] at hp; rw [hp]; exact .inr ⟨_, _, _, rfl, hg⟩

theorem absProjMutOutputs_of_noMutProjBorrows {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, p.isProjBorrows = Bool.false ∨
        ∃ σ τ_p R, p = .projBorrows σ τ_p R ∧ giveBackDataTy? R τ_p = none) →
      ps.filterMap AbsProj.projBorrowsSlotData? = [] ∧
        ((emp : IProp GF) ⊢ absProjMutOutputs (GF := GF) γt S_sym ps [])
  | [], _ => ⟨rfl, .rfl⟩
  | p :: ps, h => by
    obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
      (S_sym := S_sym) (fun q hq => h q (.tail _ hq))
    cases p with
    | projBorrows σ τ_p R =>
      rcases h _ (.head _) with hb | ⟨_, _, _, heq, hg⟩
      · cases hb
      · injection heq with hs ht hr; subst hs ht hr
        dsimp only [List.filterMap_cons, AbsProj.projBorrowsSlotData?, absProjMutOutputs]
        rw [hg]; exact ⟨hf, hent⟩
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact ⟨hf, hent⟩

theorem projInput_mutProj_match {γt : LLBC.ThreadId} {Ω : LLBCSharp.State}
    {regions : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {v_llbc : LLBC.Val} {dir : List Val} {projs : List AbsProj},
      WellTypedArgNested Ω regions allowAny v τ →
      WellTypedArgLLBCFacts L S_sym τ v v_llbc →
      ProjInput Ω r v τ dir projs →
      (projs.filterMap AbsProj.projBorrowsSlotData?).length = (llbcMutProjSlotsAt r τ v_llbc).length ∧
      ∀ hvs, hvs.length = (llbcMutProjSlotsAt r τ v_llbc).length →
        concreteProjMut (GF := GF) γt r (llbcMutProjSlotsAt r τ v_llbc) hvs ⊢
          absProjMutOutputs (GF := GF) γt S_sym projs hvs := by
  intro allowAny v τ v_llbc dir projs hwt hfacts hpi
  induction hpi generalizing v_llbc with
  | ignore hnoReg =>
    rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hnoReg]
    refine ⟨rfl, fun hvs hlen => ?_⟩
    cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
  | @pair v₀ v₁ τ₀ τ₁ _ _ projs₀ projs₁ h₀ h₁ ih₀ ih₁ =>
    have pairComb :
        ∀ (hw₀ : WellTypedArgNested Ω regions allowAny v₀ τ₀)
          (hw₁ : WellTypedArgNested Ω regions allowAny v₁ τ₁),
          ((projs₀ ++ projs₁).filterMap AbsProj.projBorrowsSlotData?).length =
            (llbcMutProjSlotsAt r (.pair τ₀ τ₁) v_llbc).length ∧
          ∀ hvs, hvs.length = (llbcMutProjSlotsAt r (.pair τ₀ τ₁) v_llbc).length →
            concreteProjMut (GF := GF) γt r (llbcMutProjSlotsAt r (.pair τ₀ τ₁) v_llbc) hvs ⊢
              absProjMutOutputs (GF := GF) γt S_sym (projs₀ ++ projs₁) hvs := by
      intro hw₀ hw₁
      obtain ⟨v0, v1, rfl, hf0, hf1⟩ := hfacts
      obtain ⟨hl0, he0⟩ := ih₀ hw₀ hf0
      obtain ⟨hl1, he1⟩ := ih₁ hw₁ hf1
      dsimp only [llbcMutProjSlotsAt]
      refine ⟨by rw [List.filterMap_append, List.length_append, List.length_append, hl0, hl1], ?_⟩
      exact concreteProjMut_append_ent_absProjMutOutputs hl0 he0 he1
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] hnb
        obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
          (S_sym := S_sym) (projInput_noMutProjBorrows_of_giveBack_none (.pair h₀ h₁) hg)
        rw [llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false
          (mayEmitDirectMutProj_false_of_hasBorrows_false hnb)]
        refine ⟨by rw [hf]; rfl, fun hvs hlen => ?_⟩
        cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine.trans hent
      | pair hw₀ hw₁ => exact pairComb (.base hw₀) (.base hw₁)
    | pair hw₀ hw₁ => exact pairComb hw₀ hw₁
  | @sumLeft _ _ τ₀ τ₁ _ _ h₀ _ hnm _ =>
    obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
      (S_sym := S_sym) (projInput_noMutProjBorrows_of_giveBack_none (.sumLeft h₀ (by assumption) hnm) hnm)
    have hll : llbcMutProjSlotsAt r (.sum τ₀ τ₁) v_llbc = [] := by simp [llbcMutProjSlotsAt, hnm]
    rw [hll]
    refine ⟨by rw [hf]; rfl, fun hvs hlen => ?_⟩
    cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine.trans hent
  | @sumRight _ _ τ₀ τ₁ _ _ h₁ _ hnm _ =>
    obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
      (S_sym := S_sym) (projInput_noMutProjBorrows_of_giveBack_none (.sumRight h₁ (by assumption) hnm) hnm)
    have hll : llbcMutProjSlotsAt r (.sum τ₀ τ₁) v_llbc = [] := by simp [llbcMutProjSlotsAt, hnm]
    rw [hll]
    refine ⟨by rw [hf]; rfl, fun hvs hlen => ?_⟩
    cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine.trans hent
  | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ =>
    dsimp only [llbcMutProjSlotsAt]
    refine ⟨rfl, fun hvs hlen => ?_⟩
    cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
  | sharedNested _ hunf _ _ hinner =>
    rw [projInput_projs_eq_nil_of_canUnfoldShared hinner hunf]
    dsimp only [llbcMutProjSlotsAt]
    refine ⟨rfl, fun hvs hlen => ?_⟩
    cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
  | @symProj σ τ_sv τ hreg _ _ =>
    have ⟨shrOrig, _, hS, _⟩ : ∃ shrOrig hv_sb,
        S_sym σ = some (.owned v_llbc shrOrig) ∧
          SymShrTokMatch shrOrig (symShrLeaves τ_sv v_llbc hv_sb) := by
      cases τ <;> exact hfacts
    have hhead : τ.isSymProjHead = Bool.true := by assumption
    cases hg : giveBackDataTy? [r] τ with
    | none =>
      have hll : llbcMutProjSlotsAt r τ v_llbc = [] := by
        cases τ <;> simp [Ty.isSymProjHead] at hhead <;> simp [llbcMutProjSlotsAt, hg]
      rw [hll]
      refine ⟨by simp [AbsProj.projBorrowsSlotData?, hg], fun hvs hlen => ?_⟩
      cases hvs with | cons => cases hlen | nil =>
        dsimp only [absProjMutOutputs]; simp only [hg]; exact BI.Affine.affine
    | some dty =>
      have hbor : τ.hasBorrows = Bool.true := by
        by_cases hb : τ.hasBorrows = Bool.true
        · exact hb
        · have := giveBackDataTy?_eq_none_of_hasBorrows_false [r] (Bool.eq_false_iff.mpr hb)
          rw [this] at hg; cases hg
      have hll : llbcMutProjSlotsAt r τ v_llbc = [(τ, v_llbc)] := by
        cases τ with
        | sum _ _ => dsimp only [llbcMutProjSlotsAt]; rw [hg]; simp; exact hbor
        | adt s =>
          have hsb : s.hasBorrows = Bool.true := hbor
          dsimp only [llbcMutProjSlotsAt]; rw [hsb, hg]; simp
        | _ => simp [Ty.isSymProjHead] at hhead
      rw [hll]
      refine ⟨by simp [AbsProj.projBorrowsSlotData?, hg], fun hvs hlen => ?_⟩
      cases hvs with
      | nil => cases hlen
      | cons hv tl =>
        cases tl with
        | cons => cases hlen
        | nil =>
          dsimp only [concreteProjMut, absProjMutOutputs]
          simp only [hg, projMutAtom, hS]
          exact BI.sep_mono .rfl BI.Affine.affine

end NestedArgsAndRet

end LeanDev.LLBCSharp.IrisWP
