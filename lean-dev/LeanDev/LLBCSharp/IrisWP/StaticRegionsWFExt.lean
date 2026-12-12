import LeanDev.LLBCSharp.IrisWP.OwnStateNested
import LeanDev.LLBCSharp.StateWF.StaticWF

/-!
# `'static` Region Abstraction Well-Formedness Re-Exports (`StaticRegionsWFExt`)

Thin compatibility shim re-exporting `StateWF.StaticWF` (`State.StaticRegionsWF`) under the
`IrisWP` namespace now that `Val.isStaticShrPayload` and `RegionAbs.staticWF` are unified
directly in `Basic/Val.lean` and `StateWF/StaticWF.lean`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open LeanDev.LLBCSharp

theorem State.StaticRegionsWF.toExt {Ω : LLBCSharp.State} (hwf : Ω.StaticRegionsWF) :
    State.StaticRegionsWFExt Ω := hwf

theorem Val.isStaticAbsValExt_substSym (σ : SymId) {w v : LLBCSharp.Val}
    (hw : w.isPlainVal = Bool.true) (hv : v.isStaticAbsVal = Bool.true) :
    (LLBCSharp.Val.substSym σ w v).isStaticAbsVal = Bool.true :=
  LLBCSharp.Val.isStaticAbsVal_substSym σ hw hv

end LeanDev.LLBCSharp.IrisWP

namespace LeanDev.LLBCSharp

theorem ReorgITreeM.preserves_staticRegionsWFExt {E : LeanDev.ITree.Effect} {R : Type}
    {m : SymMode} {Ω Ω' : State} {k e : ContITree E R}
    (hreorg : ReorgITreeM m Ω Ω' k e) (hwf : Ω.StaticRegionsWF) : Ω'.StaticRegionsWF :=
  hreorg.preserves_staticRegionsWF hwf

theorem StateRelITree.preserves_staticRegionsWFExt {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l) (hwf : Ω_l.StaticRegionsWF) : Ω_r.StaticRegionsWF :=
  hrel.preserves_staticRegionsWF hwf

theorem EvalOp.preserves_staticRegionsWFExt {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (hwf : Ω.StaticRegionsWF) : Ω'.StaticRegionsWF :=
  heval.preserves_staticRegionsWF hwf

theorem EvalArgs.preserves_staticRegionsWFExt {m : SymMode} {Ω Ω' : State}
    {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω ops vs Ω') (hwf : Ω.StaticRegionsWF) : Ω'.StaticRegionsWF :=
  hargs.preserves_staticRegionsWF hwf

theorem EvalRval.preserves_staticRegionsWFExt {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (hrv : EvalRval m Ω rv v Ω') (hwf : Ω.StaticRegionsWF) : Ω'.StaticRegionsWF :=
  hrv.preserves_staticRegionsWF hwf

end LeanDev.LLBCSharp
