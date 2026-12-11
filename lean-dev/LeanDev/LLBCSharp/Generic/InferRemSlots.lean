/-
  Signature-Only Residual Slot Inference Helpers for Generic Instantiations (`GFunDecl`).

  With `remSlotTys` and `remEdgeSlotTys` removed from `GFunDecl`, `substGFunDecl`, and
  `SafeFunDecl`, `substGFunDecl θ gfd` already infers residual slots automatically from the
  instantiated signature via `SafeFunDecl.toSymbolicFunDecl`.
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

/-- Alias for `substGFunDecl` (residual slots are now always inferred automatically). -/
abbrev substGFunDeclAuto (θ : TySubst) (gfd : GFunDecl) : LLBCSharp.SafeFunDecl :=
  substGFunDecl θ gfd

@[simp] theorem substGFunDeclAuto_decl (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDeclAuto θ gfd).decl = (substGFunDecl θ gfd).decl := rfl

theorem substGFunDeclAuto_eq_inferOfDecl (θ : TySubst) (gfd : GFunDecl) :
    substGFunDeclAuto θ gfd = LLBCSharp.SafeFunDecl.inferOfDecl (substGFunDecl θ gfd).decl := rfl

end LeanDev.LLBCSharp.Generic
