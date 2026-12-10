/-
  Signature-Only Residual Slot Inference for Generic Instantiations (`GFunDecl`).

  Pure module importing only `LeanDev.LLBCSharp.Generic.Syntax` and
  `LeanDev.Translation.InferRemSlots` (zero Iris imports).
-/
import LeanDev.LLBCSharp.Generic.Syntax
import LeanDev.Translation.InferRemSlots

namespace LeanDev.LLBCSharp.Generic

/-- Infer `remSlotTys` for the concrete instantiation `substGFunDecl θ gfd`. -/
def inferSubstRemSlotTys (θ : TySubst) (gfd : GFunDecl) :
    List (LLBC.RegionVar × List LLBC.Ty) :=
  inferRemSlotTysDecl (substGFunDecl θ gfd).decl

/-- Infer `remEdgeSlotTys` for the concrete instantiation `substGFunDecl θ gfd`. -/
def inferSubstRemEdgeSlotTys (θ : TySubst) (gfd : GFunDecl) :
    List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty) :=
  inferRemEdgeSlotTysDecl (substGFunDecl θ gfd).decl

/-- Instantiate `gfd` under `θ` with signature-inferred `remSlotTys` and `remEdgeSlotTys`. -/
def substGFunDeclAuto (θ : TySubst) (gfd : GFunDecl) : LLBCSharp.SafeFunDecl :=
  substGFunDecl θ gfd (inferSubstRemSlotTys θ gfd) (inferSubstRemEdgeSlotTys θ gfd)

@[simp] theorem substGFunDeclAuto_decl (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDeclAuto θ gfd).decl = (substGFunDecl θ gfd).decl := rfl

/-- When `gfd` carries no manual residual-slot annotations, `substGFunDeclAuto` agrees
    with `LLBCSharp.SafeFunDecl.inferOfDecl` on the underlying `LLBC.FunDecl`. -/
theorem substGFunDeclAuto_eq_inferOfDecl (θ : TySubst) (gfd : GFunDecl)
    (hrem : gfd.remSlotTys = [] := by rfl)
    (hremE : gfd.remEdgeSlotTys = [] := by rfl) :
    substGFunDeclAuto θ gfd = LLBCSharp.SafeFunDecl.inferOfDecl (substGFunDecl θ gfd).decl := by
  simp only [substGFunDeclAuto, substGFunDecl, LLBCSharp.SafeFunDecl.inferOfDecl,
    inferSubstRemSlotTys, inferSubstRemEdgeSlotTys, inferRemSlotTysDecl, inferRemEdgeSlotTysDecl,
    hrem, hremE, List.map_nil, List.nil_append]

end LeanDev.LLBCSharp.Generic
