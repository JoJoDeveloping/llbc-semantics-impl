/-
  Symbolic Signature Stubs (`LLBC.FunSig.toSymbolicStub`) for External Functions
  in `LLBC#`.
-/
import LeanDev.LLBC.Extern
import LeanDev.Translation.Syntax

namespace LeanDev.LLBC

/-- Convert a bodyless `LLBC.FunSig` into a symbolic `LLBCSharp.FunDecl` stub
    for borrow checking calls against external functions. -/
def FunSig.toSymbolicStub (sig : FunSig) : LLBCSharp.FunDecl :=
  { name               := sig.name
    regions            := sig.regions
    params             := sig.params.map (fun (x, τ) => (x, LLBCSharp.toSymbolicTy τ))
    locals             := []
    retVar             := "_extern_ret"
    retTy              := LLBCSharp.toSymbolicTy sig.retTy
    body               := .panic
    emitBack           := sig.emitBack
    outlives           := sig.outlives
    pureShrOk          := sig.pureShrOk }

namespace FunSig

@[simp]
theorem toSymbolicStub_name (sig : FunSig) :
    sig.toSymbolicStub.name = sig.name := rfl

@[simp]
theorem toSymbolicStub_regions (sig : FunSig) :
    sig.toSymbolicStub.regions = sig.regions := rfl

@[simp]
theorem toSymbolicStub_params (sig : FunSig) :
    sig.toSymbolicStub.params = sig.params.map (fun (x, τ) => (x, LLBCSharp.toSymbolicTy τ)) := rfl

@[simp]
theorem toSymbolicStub_retTy (sig : FunSig) :
    sig.toSymbolicStub.retTy = LLBCSharp.toSymbolicTy sig.retTy := rfl

@[simp]
theorem toSymbolicStub_emitBack (sig : FunSig) :
    sig.toSymbolicStub.emitBack = sig.emitBack := rfl

@[simp]
theorem toSymbolicStub_outlives (sig : FunSig) :
    sig.toSymbolicStub.outlives = sig.outlives := rfl

@[simp]
theorem toSymbolicStub_pureShrOk (sig : FunSig) :
    sig.toSymbolicStub.pureShrOk = sig.pureShrOk := rfl

@[simp]
theorem toSymbolicFunDecl_name_eq_stub (fd : FunDecl) :
    (LLBCSharp.toSymbolicFunDecl fd).name = fd.sig.toSymbolicStub.name := rfl

@[simp]
theorem toSymbolicFunDecl_regions_eq_stub (fd : FunDecl) :
    (LLBCSharp.toSymbolicFunDecl fd).regions = fd.sig.toSymbolicStub.regions := rfl

@[simp]
theorem toSymbolicFunDecl_params_eq_stub (fd : FunDecl) :
    (LLBCSharp.toSymbolicFunDecl fd).params = fd.sig.toSymbolicStub.params := by
  simp only [LLBCSharp.toSymbolicFunDecl, toSymbolicStub_params, FunDecl.sig_params]
  congr 1

@[simp]
theorem toSymbolicFunDecl_retTy_eq_stub (fd : FunDecl) :
    (LLBCSharp.toSymbolicFunDecl fd).retTy = fd.sig.toSymbolicStub.retTy := rfl

@[simp]
theorem toSymbolicFunDecl_emitBack_eq_stub (fd : FunDecl) :
    (LLBCSharp.toSymbolicFunDecl fd).emitBack = fd.sig.toSymbolicStub.emitBack := rfl

@[simp]
theorem toSymbolicFunDecl_outlives_eq_stub (fd : FunDecl) :
    (LLBCSharp.toSymbolicFunDecl fd).outlives = fd.sig.toSymbolicStub.outlives := rfl

@[simp]
theorem toSymbolicFunDecl_pureShrOk_eq_stub (fd : FunDecl) :
    (LLBCSharp.toSymbolicFunDecl fd).pureShrOk = fd.sig.toSymbolicStub.pureShrOk := rfl

end FunSig

end LeanDev.LLBC
