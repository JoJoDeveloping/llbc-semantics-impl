/-
  Signature-Only Inference of Residual Slot Types (`remSlotTys` and `remEdgeSlotTys`).

  Pure module importing only `LeanDev.Translation.Syntax`, `LeanDev.LLBC.Extern`, and
  `LeanDev.LLBCSharp.Basic.SemanticsITree` (zero Iris or `LinkedProgNested` imports).
-/
import LeanDev.Translation.Syntax
import LeanDev.LLBC.Extern
import LeanDev.LLBCSharp.Basic.SemanticsITree

namespace LeanDev.LLBCSharp

/-! ## 1. Canonical `DataTy → LLBC.Ty` Representative & Multiset Slot Subtraction -/

/-- Canonical `LLBC.Ty` representative whose erased `DataTy` equals `dt`. -/
def dataTyToDummyLLBCTy : LLBC.DataTy → LLBC.Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair a b => .pair (dataTyToDummyLLBCTy a) (dataTyToDummyLLBCTy b)
  | .sum a b => .sum (dataTyToDummyLLBCTy a) (dataTyToDummyLLBCTy b)
  | .ptr => .rawPtr .unit
  | .cellId => .unsafeCell .unit
  | .adt nm model =>
    .adt (.mk nm .nil 0 model { isFreeze := true, isSend := true, isSync := true } [] [])

@[simp] theorem eraseTyData_toSymbolicTy_dataTyToDummyLLBCTy (dt : LLBC.DataTy) :
    LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy (dataTyToDummyLLBCTy dt)) = dt := by
  induction dt <;> simp [dataTyToDummyLLBCTy, toSymbolicTy, *] <;> constructor <;> rfl

private def eraseFirstDataTyOpt (d : DataTy) : List DataTy → Option (List DataTy)
  | [] => none
  | x :: xs => if x == d then some xs else (eraseFirstDataTyOpt d xs).map (x :: ·)

/-- Remove every `d ∈ retSlots` left-to-right from `paramSlots` by exact whole-slot match. -/
def eraseAllExact? (paramSlots : List DataTy) : List DataTy → Option (List DataTy)
  | [] => some paramSlots
  | d :: ds => (eraseFirstDataTyOpt d paramSlots).bind (fun rest => eraseAllExact? rest ds)

/-- Decompose `.pair` nodes into leaf `DataTy`s while keeping `.adt` and `.sum` atomic. -/
def flattenPairDataTy : DataTy → List DataTy
  | .pair a b => flattenPairDataTy a ++ flattenPairDataTy b
  | d => [d]

private def eraseFirstDataTy (d : DataTy) : List DataTy → List DataTy
  | [] => []
  | x :: xs => if x == d then xs else x :: eraseFirstDataTy d xs

/-- Whole-slot-first multiset subtraction `paramSlots \ retSlots`, falling back to `.pair`
    leaf decomposition only when `eraseAllExact? paramSlots retSlots = none`. -/
def subtractSlotDataTys (paramSlots retSlots : List DataTy) : List DataTy :=
  match eraseAllExact? paramSlots retSlots with
  | some rem => rem
  | none =>
    let paramLeaves := paramSlots.flatMap flattenPairDataTy
    let retLeaves := retSlots.flatMap flattenPairDataTy
    retLeaves.foldl (fun acc d => eraseFirstDataTy d acc) paramLeaves

/-! ## 2. Signature-Only Nested Inner Residual Slots (`inferRemSlotTysSig`) -/

/-- Infer nested inner `pipe_ρ → main_ρ` residual slot types (`remSlotTys`) purely from
    `(regions, paramTys, retTy)`. -/
def inferRemSlotTysSig (regions : List LLBC.RegionVar) (paramTys : List Ty) (retTy : Ty) :
    List (LLBC.RegionVar × List LLBC.Ty) :=
  let nestedInner := nestedInnerRegionsDagOf regions paramTys retTy
  nestedInner.filterMap fun ρ =>
    let paramNest := paramTys.flatMap (Ty.nestedMutInnerDataTysAtDag ρ)
    let retNest := retTy.nestedMutInnerDataTysAtDag ρ
    let rem := subtractSlotDataTys paramNest retNest
    if rem.isEmpty then none else some (ρ, rem.map dataTyToDummyLLBCTy)

/-! ## 3. Signature-Only Sibling Outlives Edge Slots (`inferRemEdgeSlotTysSig`) -/

/-- Flat/moveable direct mutable borrow pointee `DataTy`s at region `r` (excluding nested
    `&^r mut τ_in` layers and symbolic-projector heads). -/
def Ty.flatDirectMutDataTysAt (r : RegionVar) : Ty → List DataTy
  | .pair τ₀ τ₁ => τ₀.flatDirectMutDataTysAt r ++ τ₁.flatDirectMutDataTysAt r
  | .refMut ρ' τ_in =>
    if ρ' == r && !(τ_in.hasBorrows && τ_in.nestedMutShapeOk) then [eraseTyData τ_in]
    else []
  | _ => []

private def outlReachableAux (outlChildren : RegionVar → List RegionVar) (r_to : RegionVar) :
    Nat → RegionVar → Bool
  | 0, r_from => r_from == r_to
  | n + 1, r_from =>
    r_from == r_to || (outlChildren r_from).any (outlReachableAux outlChildren r_to n)

private def lookupEdgeSlots (acc : List ((RegionVar × RegionVar) × List DataTy))
    (rs rl : RegionVar) : List DataTy :=
  ((acc.find? (fun p => p.1 == (rs, rl))).map Prod.snd).getD []

private def setEdgeSlots (acc : List ((RegionVar × RegionVar) × List DataTy))
    (rs rl : RegionVar) (slots : List DataTy) : List ((RegionVar × RegionVar) × List DataTy) :=
  if slots.isEmpty then acc else ((rs, rl), slots) :: acc

private def peelOutlOne (outlChildren : RegionVar → List RegionVar)
    (reachesLocalMutSink : RegionVar → Bool) (paramTys : List Ty) (retTy : Ty)
    (regs : List RegionVar) (fuel : Nat)
    (acc : List ((RegionVar × RegionVar) × List DataTy)) (r_long : RegionVar) :
    List ((RegionVar × RegionVar) × List DataTy) :=
  let activeShorts := (outlChildren r_long).filter reachesLocalMutSink
  let immediateActiveShorts := activeShorts.filter fun r_t =>
    activeShorts.all fun r_s => outlReachableAux outlChildren r_s fuel r_t
  match immediateActiveShorts with
  | [r_target] =>
    let ownIn := paramTys.flatMap (Ty.flatDirectMutDataTysAt r_long)
    let relayedIn := regs.flatMap fun r_anc =>
      if (outlChildren r_anc).contains r_long then lookupEdgeSlots acc r_long r_anc else []
    let unretLong := subtractSlotDataTys (ownIn ++ relayedIn) (retTy.flatDirectMutDataTysAt r_long)
    setEdgeSlots acc r_target r_long unretLong
  | _ => acc

private def peelOutlEdges (outlChildren : RegionVar → List RegionVar)
    (reachesLocalMutSink : RegionVar → Bool) (paramTys : List Ty) (retTy : Ty)
    (regs : List RegionVar) (reachFuel : Nat) :
    Nat → List RegionVar → List ((RegionVar × RegionVar) × List DataTy) →
    List ((RegionVar × RegionVar) × List DataTy)
  | 0, _, acc => acc
  | n + 1, rem, acc =>
    if rem.isEmpty then acc
    else
      let ready := rem.filter fun u => rem.all fun anc => !(outlChildren anc).contains u
      let blocked := rem.filter fun u => rem.any fun anc => (outlChildren anc).contains u
      if ready.isEmpty then acc
      else
        let acc' := ready.foldl
          (peelOutlOne outlChildren reachesLocalMutSink paramTys retTy regs reachFuel) acc
        peelOutlEdges outlChildren reachesLocalMutSink paramTys retTy regs reachFuel n blocked acc'

/-- Infer sibling `outlives` edge residual slot types (`remEdgeSlotTys`) purely from
    `(regions, paramTys, retTy, outlives)`. Returns `[]` definitionally when `outlives.isEmpty`. -/
def inferRemEdgeSlotTysSig (regions : List LLBC.RegionVar) (paramTys : List Ty) (retTy : Ty)
    (outlives : List (LLBC.RegionVar × LLBC.RegionVar)) :
    List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty) :=
  if outlives.isEmpty then []
  else
    let regs := regions.eraseDups
    let fuel := regions.length
    let nestedInner := nestedInnerRegionsDagOf regions paramTys retTy
    let outerOf := outerRegionsOfInnerDagTys paramTys retTy
    let outlChildren := outlivesChildrenFor regions nestedInner outerOf outlives
    let hasLocalMutSink (r : RegionVar) : Bool :=
      !(retTy.flatDirectMutDataTysAt r).isEmpty ||
      !(paramTys.flatMap (Ty.nestedMutInnerDataTysAtDag r)).isEmpty
    let reachesLocalMutSink (r : RegionVar) : Bool :=
      regs.any fun r' => outlReachableAux outlChildren r' fuel r && hasLocalMutSink r'
    let edgeAcc := peelOutlEdges outlChildren reachesLocalMutSink paramTys retTy regs fuel fuel regs []
    let remSlotsOf := inferRemSlotTysSig regions paramTys retTy
    regs.flatMap fun r_long =>
      (outlChildren r_long).filterMap fun r_short =>
        let slots := lookupEdgeSlots edgeAcc r_short r_long
        if !slots.isEmpty || remSlotsOf.any (fun p => p.1 == r_short) then
          some ((r_short, r_long), slots.map dataTyToDummyLLBCTy)
        else
          none

/-! ## 4. `LLBC.FunDecl`, `LLBC.FunSig`, `SafeFunDecl`, and `SafeProg` Wrappers -/

/-- Infer `remSlotTys` from an `LLBC.FunDecl` signature. -/
def inferRemSlotTysDecl (fd : LLBC.FunDecl) : List (LLBC.RegionVar × List LLBC.Ty) :=
  inferRemSlotTysSig fd.regions (fd.params.map (toSymbolicTy ∘ Prod.snd)) (toSymbolicTy fd.retTy)

/-- Infer `remEdgeSlotTys` from an `LLBC.FunDecl` signature. -/
def inferRemEdgeSlotTysDecl (fd : LLBC.FunDecl) :
    List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty) :=
  inferRemEdgeSlotTysSig fd.regions (fd.params.map (toSymbolicTy ∘ Prod.snd))
    (toSymbolicTy fd.retTy) fd.outlives

/-- Infer `remSlotTys` from an `LLBC.FunSig`. -/
def inferRemSlotTysFunSig (sig : LLBC.FunSig) : List (LLBC.RegionVar × List LLBC.Ty) :=
  inferRemSlotTysSig sig.regions (sig.params.map (toSymbolicTy ∘ Prod.snd)) (toSymbolicTy sig.retTy)

/-- Infer `remEdgeSlotTys` from an `LLBC.FunSig`. -/
def inferRemEdgeSlotTysFunSig (sig : LLBC.FunSig) :
    List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty) :=
  inferRemEdgeSlotTysSig sig.regions (sig.params.map (toSymbolicTy ∘ Prod.snd))
    (toSymbolicTy sig.retTy) sig.outlives

/-- Build a `SafeFunDecl` from an `LLBC.FunDecl` with signature-inferred residual slots. -/
def SafeFunDecl.inferOfDecl (decl : LLBC.FunDecl) : SafeFunDecl :=
  { decl := decl
    remSlotTys := inferRemSlotTysDecl decl
    remEdgeSlotTys := inferRemEdgeSlotTysDecl decl }

/-- Build a `SafeProg` from an `LLBC.Prog` with signature-inferred residual slots. -/
def SafeProg.inferOfProg (prog : LLBC.Prog) : SafeProg :=
  prog.map SafeFunDecl.inferOfDecl

@[simp] theorem SafeProg.toLLBCProg_inferOfProg (prog : LLBC.Prog) :
    (SafeProg.inferOfProg prog).toLLBCProg = prog := by
  unfold SafeProg.toLLBCProg SafeProg.inferOfProg
  simp [Function.comp_def, SafeFunDecl.inferOfDecl]

/-- Whether any declaration in `prog` needs Stage 1b/2b residual-slot inference (`nestedInner` or
    `outlives` non-empty). -/
def progNeedsRemSlotInference (prog : LLBC.Prog) : Bool :=
  prog.any fun fd =>
    !(nestedInnerRegionsDagOf fd.regions (fd.params.map (toSymbolicTy ∘ Prod.snd))
        (toSymbolicTy fd.retTy)).isEmpty || !fd.outlives.isEmpty

/-! ## 5. Kernel Reduction (`rfl`) Sanity Checks -/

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
