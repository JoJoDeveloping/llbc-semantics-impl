/-
  External / Bodyless Function Signatures (`LLBC.FunSig`) and Low-Level `PL` Signature
  Compatibility (`PL.FunDecl.MatchesLLBCSig`).
-/
import LeanDev.LLBC.Syntax
import LeanDev.PL.Compilation

namespace LeanDev.LLBC

/-- Bodyless `LLBC` function signature (`fn name<regions>(params) -> retTy`),
    representing an external or abstract interface declaration without an `LLBC` body. -/
structure FunSig where
  name     : FunName
  regions  : List RegionVar
  params   : List (Var × Ty)
  retTy    : Ty
  emitBack : Bool := Bool.false
  deriving DecidableEq, Repr, Inhabited

/-- Extract the `FunSig` signature from a concrete `LLBC.FunDecl`. -/
def FunDecl.sig (fd : FunDecl) : FunSig :=
  { name := fd.name, regions := fd.regions, params := fd.params, retTy := fd.retTy }

@[simp] theorem FunDecl.sig_name (fd : FunDecl) : fd.sig.name = fd.name := rfl
@[simp] theorem FunDecl.sig_regions (fd : FunDecl) : fd.sig.regions = fd.regions := rfl
@[simp] theorem FunDecl.sig_params (fd : FunDecl) : fd.sig.params = fd.params := rfl
@[simp] theorem FunDecl.sig_retTy (fd : FunDecl) : fd.sig.retTy = fd.retTy := rfl
@[simp] theorem FunDecl.sig_emitBack (fd : FunDecl) : fd.sig.emitBack = Bool.false := rfl

end LeanDev.LLBC

namespace LeanDev.PL

/-- Predicate asserting that a low-level `PL.FunDecl` matches an `LLBC.FunSig`:
    matching function name, parameter arity, return cell size, and duplicate-free
    compiled variable list (`params ++ retVar :: locals.map Prod.fst`). -/
def FunDecl.MatchesLLBCSig (plFd : FunDecl) (sig : LLBC.FunSig) : Prop :=
  plFd.name = sig.name ∧
  plFd.params.length = sig.params.length ∧
  plFd.retSz = sig.retTy.sizeof ∧
  (plFd.params ++ plFd.retVar :: plFd.locals.map Prod.fst).Nodup

/-- Compiling an `LLBC.FunDecl` whose variable names are duplicate-free produces a
    `PL.FunDecl` matching `fd.sig`. -/
theorem compileFunDecl_matchesLLBCSig (fd : LLBC.FunDecl)
    (hnodup : (fd.params.map Prod.fst ++ fd.retVar :: fd.locals.map Prod.fst).Nodup) :
    (compileFunDecl fd).MatchesLLBCSig fd.sig := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · simp [compileFunDecl]
  · simpa [compileFunDecl, compileVarDecl, List.map_map, Function.comp_def] using hnodup

end LeanDev.PL
