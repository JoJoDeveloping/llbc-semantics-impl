/-
  Signature-Only Inference of Residual Slot Types (`remSlotTys` and `remEdgeSlotTys`) —
  `LLBC.FunSig` & `SafeProg` Helpers and `rfl` Sanity Checks.

  Core signature inference (`inferRemSlotTysSig`, `inferRemEdgeSlotTysSig`, `inferRemSlotTysDecl`,
  `inferRemEdgeSlotTysDecl`) lives in `LeanDev.Translation.Syntax` so `SafeFunDecl` carries zero
  `remSlotTys` / `remEdgeSlotTys` fields.
-/
import LeanDev.Translation.Syntax
import LeanDev.LLBC.Extern
import LeanDev.LLBCSharp.Basic.SemanticsITree

namespace LeanDev.LLBCSharp

/-! ## 1. `LLBC.FunSig`, `SafeFunDecl`, and `SafeProg` Helpers -/

/-- Infer `remSlotTys` from an `LLBC.FunSig`. -/
def inferRemSlotTysFunSig (sig : LLBC.FunSig) : List (LLBC.RegionVar × List LLBC.Ty) :=
  inferRemSlotTysSig sig.regions (sig.params.map (toSymbolicTy ∘ Prod.snd)) (toSymbolicTy sig.retTy)

/-- Infer `remEdgeSlotTys` from an `LLBC.FunSig`. -/
def inferRemEdgeSlotTysFunSig (sig : LLBC.FunSig) :
    List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty) :=
  inferRemEdgeSlotTysSig sig.regions (sig.params.map (toSymbolicTy ∘ Prod.snd))
    (toSymbolicTy sig.retTy) sig.outlives

/-- Build a `SafeFunDecl` from an `LLBC.FunDecl` (residual slots are inferred automatically in
    `SafeFunDecl.toSymbolicFunDecl`). -/
abbrev SafeFunDecl.inferOfDecl (decl : LLBC.FunDecl) : SafeFunDecl :=
  SafeFunDecl.ofDecl decl

/-- Build a `SafeProg` from an `LLBC.Prog`. -/
def SafeProg.inferOfProg (prog : LLBC.Prog) : SafeProg :=
  prog.map SafeFunDecl.ofDecl

@[simp] theorem SafeProg.toLLBCProg_inferOfProg (prog : LLBC.Prog) :
    (SafeProg.inferOfProg prog).toLLBCProg = prog := by
  unfold SafeProg.toLLBCProg SafeProg.inferOfProg
  simp [Function.comp_def]

/-- Syntactic Stage 1b depth-2 nested signature predicate (definitionally equal to
    `FunDecl.isStage1bNested2Sig` without importing `IrisWP`). -/
abbrev FunDecl.isNested2SigBool (fd : FunDecl) : Bool :=
  !(nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty &&
  fd.outlives.isEmpty &&
  wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy &&
  (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy ==
    nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)

/-- Whether any declaration in `prog` needs Stage 1b/2b residual-slot inference (`nestedInner` or
    `outlives` non-empty). -/
def progNeedsRemSlotInference (prog : LLBC.Prog) : Bool :=
  prog.any fun fd =>
    !(nestedInnerRegionsDagOf fd.regions (fd.params.map (toSymbolicTy ∘ Prod.snd))
        (toSymbolicTy fd.retTy)).isEmpty || !fd.outlives.isEmpty

/-! ## 2. Kernel Reduction (`rfl`) Sanity Checks -/

section SanityChecks

-- `choose_outlives` / `id_second_outlives`: `(Bool, &'0 mut Int, &'1 mut Int) -> &'1 mut Int where '0 : '1`
example :
    inferRemSlotTysSig [0, 1] [.bool, .refMut 0 .int, .refMut 1 .int] (.refMut 1 .int) = [] := rfl

example :
    inferRemEdgeSlotTysSig [0, 1] [.bool, .refMut 0 .int, .refMut 1 .int] (.refMut 1 .int) [(0, 1)] =
      [((1, 0), [.int])] := rfl

-- `f_mut2`: `(&'a mut &'c mut Int, &'b mut &'c mut Int) -> ()`
example :
    inferRemSlotTysSig [0, 1, 2]
      [.refMut 0 (.refMut 2 .int), .refMut 1 (.refMut 2 .int)] .unit =
      [(2, [.int, .int])] := rfl

-- `rebor_pair_swap`: `&'b mut (&'a mut Int, &'a mut Int) -> &'b mut (&'a mut Int)`
example :
    inferRemSlotTysSig [0, 1]
      [.refMut 1 (.pair (.refMut 0 .int) (.refMut 0 .int))]
      (.refMut 1 (.refMut 0 .int)) =
      [(0, [.int])] := rfl

-- `choose<'0, (&'2 mut Int, &'2 mut Int)>`
example :
    inferRemSlotTysSig [0, 2]
      [.bool,
       .refMut 0 (.pair (.refMut 2 .int) (.refMut 2 .int)),
       .refMut 0 (.pair (.refMut 2 .int) (.refMut 2 .int))]
      (.refMut 0 (.pair (.refMut 2 .int) (.refMut 2 .int))) =
      [(2, [.pair .int .int])] := rfl

-- `set_mut3`: `(&'0 mut &'1 mut &'2 mut Int, Int) -> ()`
example :
    inferRemSlotTysSig [0, 1, 2]
      [.refMut 0 (.refMut 1 (.refMut 2 .int)), .int] .unit =
      [(1, [.int]), (2, [.int])] := rfl

-- Transitively closed linear chain `[(0, 1), (1, 2), (0, 2)]`: `(&'0 mut Int) -> &'2 mut Int`
example :
    inferRemEdgeSlotTysSig [0, 1, 2] [.refMut 0 .int] (.refMut 2 .int) [(0, 1), (1, 2), (0, 2)] =
      [((1, 0), [.int]), ((2, 1), [.int])] := rfl

end SanityChecks

end LeanDev.LLBCSharp
