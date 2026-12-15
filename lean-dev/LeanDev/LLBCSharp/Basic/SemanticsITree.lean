/-
  ITree-Instrumented Operational and Symbolic Semantics (`SemanticsITree`)
  Replaces `Semantics.lean` with `SemEnv E` / `ContITree E R` / native `EraseTuple`
  signatures (`HLLC`-free, zero `tmpVar`/`letTuple`).
-/
import LeanDev.LLBCSharp.Basic.SemanticsBase
import LeanDev.LLBCSharp.Basic.RefinementITree

namespace LeanDev.LLBCSharp

open LeanDev.ITree (Effect ITree BaseE SumE)

/-! ## 1. Non-Empty Tuple Codec (`EraseTupleD`, `EraseTuple`, `FnSem E`, `FnLean E`) -/

/-- Native Lean type interpretation of a list of `DataTy`s without trailing `× Unit`. -/
@[reducible] def EraseTupleD : List DataTy → Type
  | [] => Unit
  | [τ] => eraseDataTy τ
  | τ :: τ₁ :: τs => eraseDataTy τ × EraseTupleD (τ₁ :: τs)

/-- Native Lean type interpretation of a list of `Ty`s without trailing `× Unit`. -/
@[reducible] def EraseTuple : List Ty → Type
  | [] => Unit
  | [τ] => eraseTy τ
  | τ :: τ₁ :: τs => eraseTy τ × EraseTuple (τ₁ :: τs)

/-- Encode a native tuple `xs : EraseTupleD τs` into `List DataVal`. -/
def toDataTupleD : (τs : List DataTy) → EraseTupleD τs → List DataVal
  | [], _ => []
  | [τ], x => [toDataValD τ x]
  | τ :: τ₁ :: τs, xs => toDataValD τ xs.1 :: toDataTupleD (τ₁ :: τs) xs.2

/-- Decode a `List DataVal` into `EraseTupleD τs`, returning `none` on length or type mismatch. -/
def ofDataTupleD : (τs : List DataTy) → List DataVal → Option (EraseTupleD τs)
  | [], [] => some ()
  | [τ], [v] => ofDataValD τ v
  | τ :: τ₁ :: τs, v :: vs =>
    match ofDataValD τ v, ofDataTupleD (τ₁ :: τs) vs with
    | some x, some xs => some (x, xs)
    | _, _ => none
  | _, _ => none

/-- Encode a native tuple `xs : EraseTuple τs` into `List DataVal`. -/
def toDataTuple : (τs : List Ty) → EraseTuple τs → List DataVal
  | [], _ => []
  | [τ], x => [toDataVal τ x]
  | τ :: τ₁ :: τs, xs => toDataVal τ xs.1 :: toDataTuple (τ₁ :: τs) xs.2

/-- Decode a `List DataVal` into `EraseTuple τs`, returning `none` on length or type mismatch. -/
def ofDataTuple : (τs : List Ty) → List DataVal → Option (EraseTuple τs)
  | [], [] => some ()
  | [τ], [v] => ofDataVal τ v
  | τ :: τ₁ :: τs, v :: vs =>
    match ofDataVal τ v, ofDataTuple (τ₁ :: τs) vs with
    | some x, some xs => some (x, xs)
    | _, _ => none
  | _, _ => none

@[simp]
theorem toDataTupleD_length (τs : List DataTy) (xs : EraseTupleD τs) :
    (toDataTupleD τs xs).length = τs.length := by
  induction τs with
  | nil => rfl
  | cons τ τs ih =>
    cases τs with
    | nil => rfl
    | cons τ₁ τs' => simp [toDataTupleD, ih xs.2]

@[simp]
theorem toDataTuple_length (τs : List Ty) (xs : EraseTuple τs) :
    (toDataTuple τs xs).length = τs.length := by
  induction τs with
  | nil => rfl
  | cons τ τs ih =>
    cases τs with
    | nil => rfl
    | cons τ₁ τs' => simp [toDataTuple, ih xs.2]

@[simp]
theorem ofDataTupleD_toDataTupleD (τs : List DataTy) (xs : EraseTupleD τs) :
    ofDataTupleD τs (toDataTupleD τs xs) = some xs := by
  induction τs with
  | nil => cases xs; rfl
  | cons τ τs ih =>
    cases τs with
    | nil => simp [toDataTupleD, ofDataTupleD]
    | cons τ₁ τs' =>
      rcases xs with ⟨x, xs'⟩
      simp [toDataTupleD, ofDataTupleD, ih xs']

@[simp]
theorem ofDataTuple_toDataTuple (τs : List Ty) (xs : EraseTuple τs) :
    ofDataTuple τs (toDataTuple τs xs) = some xs := by
  induction τs with
  | nil => cases xs; rfl
  | cons τ τs ih =>
    cases τs with
    | nil => simp [toDataTuple, ofDataTuple]
    | cons τ₁ τs' =>
      rcases xs with ⟨x, xs'⟩
      simp [toDataTuple, ofDataTuple, ih xs']

@[simp]
theorem ofDataTupleD_eq_some_iff {τs : List DataTy} {vs : List DataVal} {xs : EraseTupleD τs} :
    ofDataTupleD τs vs = some xs ↔ toDataTupleD τs xs = vs := by
  constructor
  · intro h
    induction τs generalizing vs with
    | nil =>
      cases vs with
      | nil => cases xs; rfl
      | cons _ _ => simp [ofDataTupleD] at h
    | cons τ τs ih =>
      cases τs with
      | nil =>
        cases vs with
        | nil => simp [ofDataTupleD] at h
        | cons v vs' =>
          cases vs' with
          | nil =>
            simp only [ofDataTupleD, ofDataValD_eq_some_iff] at h
            simp [toDataTupleD, h]
          | cons _ _ => simp [ofDataTupleD] at h
      | cons τ₁ τs' =>
        cases vs with
        | nil => simp [ofDataTupleD] at h
        | cons v vs' =>
          simp only [ofDataTupleD] at h
          cases h₀ : ofDataValD τ v <;> cases h₁ : ofDataTupleD (τ₁ :: τs') vs' <;> simp [h₀, h₁] at h
          rcases h with rfl
          simp [toDataTupleD, ofDataValD_eq_some_iff.mp h₀, ih h₁]
  · rintro rfl; exact ofDataTupleD_toDataTupleD τs xs

@[simp]
theorem ofDataTuple_eq_some_iff {τs : List Ty} {vs : List DataVal} {xs : EraseTuple τs} :
    ofDataTuple τs vs = some xs ↔ toDataTuple τs xs = vs := by
  constructor
  · intro h
    induction τs generalizing vs with
    | nil =>
      cases vs with
      | nil => cases xs; rfl
      | cons _ _ => simp [ofDataTuple] at h
    | cons τ τs ih =>
      cases τs with
      | nil =>
        cases vs with
        | nil => simp [ofDataTuple] at h
        | cons v vs' =>
          cases vs' with
          | nil =>
            simp only [ofDataTuple, ofDataVal_eq_some_iff] at h
            simp [toDataTuple, h]
          | cons _ _ => simp [ofDataTuple] at h
      | cons τ₁ τs' =>
        cases vs with
        | nil => simp [ofDataTuple] at h
        | cons v vs' =>
          simp only [ofDataTuple] at h
          cases h₀ : ofDataVal τ v <;> cases h₁ : ofDataTuple (τ₁ :: τs') vs' <;> simp [h₀, h₁] at h
          rcases h with rfl
          simp [toDataTuple, ofDataVal_eq_some_iff.mp h₀, ih h₁]
  · rintro rfl; exact ofDataTuple_toDataTuple τs xs

/-- Total decoder from `DataVal` into `eraseDataTy τ`, falling back to `defaultEraseDataVal τ`. -/
def fromDataValD (τ : DataTy) (dv : DataVal) : eraseDataTy τ :=
  (ofDataValD τ dv).getD (defaultEraseDataVal τ)

@[simp]
theorem fromDataValD_toDataValD (τ : DataTy) (x : eraseDataTy τ) :
    fromDataValD τ (toDataValD τ x) = x := by
  simp [fromDataValD]

theorem toDataValD_fromDataValD_of_hasTy {τ : DataTy} {dv : DataVal} (h : DataValHasTy dv τ) :
    toDataValD τ (fromDataValD τ dv) = dv := by
  obtain ⟨x, rfl⟩ := exists_of_dataValHasTy h
  simp

/-- Total decoder from `List DataVal` into `EraseTupleD τs`, falling back to defaults. -/
def fromDataTupleD : (τs : List DataTy) → List DataVal → EraseTupleD τs
  | [], _ => ()
  | [τ], dvs => fromDataValD τ (dvs.headD (defaultValOfDataTy τ))
  | τ :: τ₁ :: τs, dvs =>
    (fromDataValD τ (dvs.headD (defaultValOfDataTy τ)),
     fromDataTupleD (τ₁ :: τs) dvs.tail)

@[simp]
theorem fromDataTupleD_toDataTupleD (τs : List DataTy) (x : EraseTupleD τs) :
    fromDataTupleD τs (toDataTupleD τs x) = x := by
  induction τs with
  | nil => cases x; rfl
  | cons τ τs ih =>
    cases τs with
    | nil => simp [toDataTupleD, fromDataTupleD]
    | cons τ₁ τs' =>
      rcases x with ⟨x₀, xs⟩
      simp [toDataTupleD, fromDataTupleD, ih xs]

theorem toDataTupleD_fromDataTupleD_of_forall2 {τs : List DataTy} {dvs : List DataVal}
    (h : List.Forall₂ DataValHasTy dvs τs) :
    toDataTupleD τs (fromDataTupleD τs dvs) = dvs := by
  induction τs generalizing dvs with
  | nil => cases h; rfl
  | cons τ τs ih =>
    cases h with
    | cons hhd htl =>
      cases τs with
      | nil =>
        cases htl
        simp [fromDataTupleD, toDataTupleD, toDataValD_fromDataValD_of_hasTy hhd]
      | cons τ₁ τs' =>
        simp [fromDataTupleD, toDataTupleD, toDataValD_fromDataValD_of_hasTy hhd, ih htl]

/-- Normalize a backward closure's inputs onto the canonical `toDataTupleD inTys` image. -/
def normalizeBackIn {E : Effect} (inTys : List DataTy) (b : BackClosure E) : BackClosure E :=
  fun inVals => b (toDataTupleD inTys (fromDataTupleD inTys inVals))

@[simp]
theorem normalizeBackIn_toDataTupleD {E : Effect} (inTys : List DataTy) (b : BackClosure E)
    (x : EraseTupleD inTys) :
    normalizeBackIn inTys b (toDataTupleD inTys x) = b (toDataTupleD inTys x) := by
  simp [normalizeBackIn]

theorem normalizeBackIn_of_forall2 {E : Effect} {inTys : List DataTy} {inVals : List DataVal}
    (b : BackClosure E) (h : List.Forall₂ DataValHasTy inVals inTys) :
    normalizeBackIn inTys b inVals = b inVals := by
  simp [normalizeBackIn, toDataTupleD_fromDataTupleD_of_forall2 h]

@[simp]
theorem normalizeBackIn_idemp {E : Effect} (inTys : List DataTy) (b : BackClosure E) :
    normalizeBackIn inTys (normalizeBackIn inTys b) = normalizeBackIn inTys b := by
  funext inVals; simp [normalizeBackIn]

/-- Direct `&^ρ mut τ` pointee `DataTy`s in `τ` (aligned 1-to-1 with `A.vals` & `llbcLoansAt`). -/
def Ty.directMutDataTysAt (ρ : RegionVar) : Ty → List DataTy
  | .pair τ₀ τ₁ => τ₀.directMutDataTysAt ρ ++ τ₁.directMutDataTysAt ρ
  | .refMut ρ' τ => if ρ' == ρ then [eraseTyData τ] else []
  | _ => []

/-- Symbolic-projector give-back `DataTy`s in `τ` (aligned 1-to-1 with `A.projs` & `llbcMutProjSlotsAt`). -/
def Ty.projMutDataTysAt (ρ : RegionVar) : Ty → List DataTy
  | .pair τ₀ τ₁ => τ₀.projMutDataTysAt ρ ++ τ₁.projMutDataTysAt ρ
  | .adt s => (giveBackDataTy? [ρ] (.adt s)).toList
  | .sum τ₀ τ₁ => (giveBackDataTy? [ρ] (.sum τ₀ τ₁)).toList
  | _ => []

/-- Extract the erased `DataTy` pointee and symbolic-projector give-back types at region `ρ` in `τ`,
    ordered as `directMut ++ projMut`. -/
def Ty.mutBorrowDataTysAt (ρ : RegionVar) (τ : Ty) : List DataTy :=
  τ.directMutDataTysAt ρ ++ τ.projMutDataTysAt ρ

/-- Backward-closure output `DataTy`s across `fd.params` at region `ρ`,
    ordered as `directMut ++ projMut` matching `RegionAbs.outSlotData` / `InterpAbs`. -/
@[reducible] def FunDecl.backOutDataTysAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  (fd.params.map Prod.snd).flatMap (fun τ => τ.directMutDataTysAt ρ) ++
  (fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt ρ)

/-- Slot-level give-back `DataTy` list for `τ` projected onto singleton region `[ρ]`. -/
def Ty.slotDataTysAt (ρ : RegionVar) (τ : Ty) : List DataTy :=
  (giveBackDataTy? [ρ] τ).toList

/-- Internal return payload of an ITree function: direct `DataVal` and backward closures. -/
abbrev FnRetData (E : Effect) := DataVal × List (BackClosure E)

/-- Internal panic-unwind payload of an ITree function: panic-edge backward closures. -/
abbrev FnPanicData (E : Effect) := List (BackClosure E)

/-- Internal normal-or-unwind outcome of an ITree function (`FnRetData E ⊕ FnPanicData E`). -/
abbrev FnOutcome (E : Effect) := FnRetData E ⊕ FnPanicData E

/-- Internal semantic signature of a compiled/external LLBC# function. -/
abbrev FnSem (E : Effect) := List DataVal → ITree (BaseE ⊕ₑ E) (FnOutcome E)

/-- Semantic function environment mapping `FunName` to `FnSem E`. -/
abbrev FnEnv (E : Effect) := FunName → Option (FnSem E)

/-- Native Lean backward-closure type for `DataTy` input/output lists. -/
@[reducible] def EraseBackClosure (E : Effect) (inTys outTys : List DataTy) : Type :=
  EraseTupleD inTys → ITree (BaseE ⊕ₑ E) (EraseTupleD outTys)

/-- Native Lean tuple of backward closures across a function's region parameters. -/
@[reducible] def EraseBackTuple (E : Effect) (fd : FunDecl) : List RegionVar → Type
  | [] => Unit
  | [ρ] =>
    EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ) (fd.backOutDataTysAt ρ)
  | ρ :: ρ₁ :: ρs =>
    EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ) (fd.backOutDataTysAt ρ) ×
    EraseBackTuple E fd (ρ₁ :: ρs)

/-- Native Lean return type of `fd` (pairing direct return with backward closures when `hasNonStaticMutSignature`). -/
@[reducible] def EraseReturn (E : Effect) (fd : FunDecl) : Type :=
  if fd.hasNonStaticMutSignature && !fd.regions.isEmpty then
    eraseTy fd.retTy × EraseBackTuple E fd fd.regions
  else
    eraseTy fd.retTy

/-- User-facing native Lean function signature for `fd : FunDecl`. -/
@[reducible] def FnLean (E : Effect) (fd : FunDecl) : Type :=
  EraseTuple (fd.params.map Prod.snd) → ITree (BaseE ⊕ₑ E) (EraseReturn E fd)

/-- Wrap a typed native backward closure `EraseBackClosure` into a total `BackClosure E`
    using canonical `fromDataTupleD` input decoding. -/
def wrapBackClosure {E : Effect} (inTys outTys : List DataTy)
    (b : EraseBackClosure E inTys outTys) : BackClosure E :=
  fun inVals => toDataTupleD outTys <$> b (fromDataTupleD inTys inVals)

/-- Wrap an `EraseBackTuple` into a list of `BackClosure E`s. -/
def wrapBackTuple {E : Effect} (fd : FunDecl) :
    (rs : List RegionVar) → EraseBackTuple E fd rs → List (BackClosure E)
  | [], _ => []
  | [ρ], b =>
    [wrapBackClosure (fd.retTy.mutBorrowDataTysAt ρ) (fd.backOutDataTysAt ρ) b]
  | ρ :: ρ₁ :: ρs, bs =>
    wrapBackClosure (fd.retTy.mutBorrowDataTysAt ρ) (fd.backOutDataTysAt ρ) bs.1 ::
    wrapBackTuple fd (ρ₁ :: ρs) bs.2

/-- Native Lean tuple of Stage 1a panic-edge backward closures across a function's region parameters. -/
@[reducible] def ErasePanicBackTuple (E : Effect) (fd : FunDecl) : List RegionVar → Type
  | [] => Unit
  | [ρ] =>
    EraseBackClosure E [] (fd.backOutDataTysAt ρ)
  | ρ :: ρ₁ :: ρs =>
    EraseBackClosure E [] (fd.backOutDataTysAt ρ) ×
    ErasePanicBackTuple E fd (ρ₁ :: ρs)

/-- Native Lean panic-edge return payload of `fd` (Tier 3). -/
@[reducible] def ErasePanicReturn (E : Effect) (fd : FunDecl) : Type :=
  if fd.hasNonStaticMutSignature && !fd.regions.isEmpty then
    ErasePanicBackTuple E fd fd.regions
  else
    Unit

/-- Tier 3 user-facing native Lean function signature for unwinding mutable-borrow `fd : FunDecl`. -/
@[reducible] def FnLeanPanic (E : Effect) (fd : FunDecl) : Type :=
  EraseTuple (fd.params.map Prod.snd) →
    ITree (BaseE ⊕ₑ E) (EraseReturn E fd ⊕ ErasePanicReturn E fd)

/-- Wrap an `ErasePanicBackTuple` into a list of `BackClosure E`s. -/
def wrapPanicBackTuple {E : Effect} (fd : FunDecl) :
    (rs : List RegionVar) → ErasePanicBackTuple E fd rs → List (BackClosure E)
  | [], _ => []
  | [ρ], b =>
    [wrapBackClosure [] (fd.backOutDataTysAt ρ) b]
  | ρ :: ρ₁ :: ρs, bs =>
    wrapBackClosure [] (fd.backOutDataTysAt ρ) bs.1 ::
    wrapPanicBackTuple fd (ρ₁ :: ρs) bs.2

/-- Encode a native `ErasePanicReturn E fd` value as `FnPanicData E`. -/
def wrapPanicReturnData {E : Effect} (fd : FunDecl) : ErasePanicReturn E fd → FnPanicData E :=
  if h : fd.hasNonStaticMutSignature && !fd.regions.isEmpty then
    fun pbs =>
      let pbs' : ErasePanicBackTuple E fd fd.regions :=
        cast (by simp [ErasePanicReturn, h]) pbs
      wrapPanicBackTuple fd fd.regions pbs'
  else
    fun _ => []

/-- Encode a native `EraseReturn E fd` value as `FnRetData E`. -/
def wrapReturnData {E : Effect} (fd : FunDecl) : EraseReturn E fd → FnRetData E :=
  if h : fd.hasNonStaticMutSignature && !fd.regions.isEmpty then
    fun res =>
      let res' : eraseTy fd.retTy × EraseBackTuple E fd fd.regions :=
        cast (by simp [EraseReturn, h]) res
      (toDataVal fd.retTy res'.1, wrapBackTuple fd fd.regions res'.2)
  else
    fun res =>
      let res' : eraseTy fd.retTy :=
        cast (by simp [EraseReturn, h]) res
      (toDataVal fd.retTy res', [])

/-! ### Stage 1b Nested `(pipe_ρ, main_ρ, Rem_ρ)` Tuple & Signature Adapters -/

/-- Input `DataTy`s for `pipe_ρ`'s backward closure (`pendingProjLoans` from nested params
    plus `childOut` inputs forwarded from outer `main_{ρ'}` on nested returns). -/
@[reducible] def FunDecl.pipeInDataTysAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt ρ) ++
  fd.retTy.nestedMutInnerDataTysAt ρ

/-- Number of param-side `pendingProjLoans` input slots on `pipe_ρ`. -/
@[reducible] def FunDecl.pipeInPendLenAt (fd : FunDecl) (ρ : RegionVar) : Nat :=
  ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt ρ)).length

/-- Output `DataTy`s for `pipe_ρ`'s backward closure (`pendingProjBorrows` from nested returns
    followed by residual `Rem_ρ` slots forwarded to `main_ρ`, matching `A_pipe.allOutSlotData ++ A_pipe.childOutTys`). -/
@[reducible] def FunDecl.pipeOutDataTysAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  fd.retTy.nestedMutInnerDataTysAt ρ ++ fd.remSlotTysFor ρ

/-- Input `DataTy`s for `main_ρ`'s backward closure (`retTy` borrows/projLoans plus `Rem_ρ`). -/
@[reducible] def FunDecl.mainInDataTysAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  fd.retTy.mutBorrowDataTysAt ρ ++ fd.retTy.nestedMutInnerDataTysAt ρ ++ fd.remSlotTysFor ρ

/-- Output `DataTy`s for `main_ρ`'s backward closure (direct & proj borrows plus nested param inner `projBorrows`). -/
@[reducible] def FunDecl.mainOutDataTysAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  fd.backOutDataTysAt ρ ++ (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt ρ)

/-- `childVals` output `DataTy`s exported by a non-inner outer region `ρ_out` for `fd.retTy`. -/
@[reducible] def FunDecl.outerChildDataTysAt (fd : FunDecl) (ρ_out : RegionVar) : List DataTy :=
  let paramTys := fd.params.map Prod.snd
  let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
  let outerOf := outerRegionsOfInnerTys paramTys fd.retTy
  (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ_out)).flatMap
    (fun ρ_in => Ty.nestedMutInnerDataTysForOuter ρ_out ρ_in fd.retTy)

/-- Expected `childOutTys` list aligned 1-to-1 with `buildNestedAbsList` / `InstSig.mk` at a call to `fd`. -/
@[reducible] def FunDecl.callExpectedChildTys (fd : FunDecl) : List (List DataTy) :=
  fd.regions.flatMap fun ρ =>
    if fd.nestedInnerRegions.contains ρ then [fd.remSlotTysFor ρ, []]
    else [fd.outerChildDataTysAt ρ]

/-- Total backward-closure output `DataTy`s for an outer (non-inner) region `ρ` in `fd`,
    exporting `retHVs ++ childVals` (`backOutDataTysAt ++ outerChildDataTysAt`). -/
@[reducible] def FunDecl.outerBackOutDataTysAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  fd.backOutDataTysAt ρ ++ fd.outerChildDataTysAt ρ

/-- Native Lean backward-closure type for region `ρ` with Stage 1b `(pipe_ρ, main_ρ)` pair
    when `isNestedInnerRegion fd.params fd.retTy ρ = true`. -/
@[reducible] def EraseBackRegionNested (E : Effect) (fd : FunDecl) (ρ : RegionVar) : Type :=
  if isNestedInnerRegion fd.params fd.retTy ρ then
    EraseBackClosure E (fd.pipeInDataTysAt ρ) (fd.pipeOutDataTysAt ρ) ×
    EraseBackClosure E (fd.mainInDataTysAt ρ) (fd.mainOutDataTysAt ρ)
  else
    EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ) (fd.outerBackOutDataTysAt ρ)

/-- Native Lean tuple of backward closures across `fd.regions` supporting Stage 1b nested pairs. -/
@[reducible] def EraseBackTupleNested (E : Effect) (fd : FunDecl) : List RegionVar → Type
  | [] => Unit
  | [ρ] => EraseBackRegionNested E fd ρ
  | ρ :: ρ₁ :: ρs => EraseBackRegionNested E fd ρ × EraseBackTupleNested E fd (ρ₁ :: ρs)

/-- Stage 1b native Lean return type supporting nested `(pipe_ρ, main_ρ)` backward pairs. -/
@[reducible] def EraseReturnNested (E : Effect) (fd : FunDecl) : Type :=
  if fd.hasNonStaticMutSignature && !fd.regions.isEmpty then
    eraseTy fd.retTy × EraseBackTupleNested E fd fd.regions
  else
    eraseTy fd.retTy

/-- Stage 1b native Lean function signature supporting nested `(pipe_ρ, main_ρ)` backward pairs. -/
@[reducible] def FnLeanNested (E : Effect) (fd : FunDecl) : Type :=
  EraseTuple (fd.params.map Prod.snd) → ITree (BaseE ⊕ₑ E) (EraseReturnNested E fd)

/-- Wrap an `EraseBackTupleNested` into a flat `List (BackClosure E)` aligned with
    `buildNestedAbsList`'s `[pipe_ρ, main_ρ]` / `[main_ρ]` ordering. -/
def wrapBackTupleNested {E : Effect} (fd : FunDecl) :
    (rs : List RegionVar) → EraseBackTupleNested E fd rs → List (BackClosure E)
  | [], _ => []
  | [ρ], b =>
    if h : isNestedInnerRegion fd.params fd.retTy ρ then
      let bp : EraseBackClosure E (fd.pipeInDataTysAt ρ) (fd.pipeOutDataTysAt ρ) ×
               EraseBackClosure E (fd.mainInDataTysAt ρ) (fd.mainOutDataTysAt ρ) :=
        cast (by simp only [EraseBackTupleNested, EraseBackRegionNested, h, ↓reduceIte]) b
      [wrapBackClosure (fd.pipeInDataTysAt ρ) (fd.pipeOutDataTysAt ρ) bp.1,
       wrapBackClosure (fd.mainInDataTysAt ρ) (fd.mainOutDataTysAt ρ) bp.2]
    else
      let bm : EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ) (fd.outerBackOutDataTysAt ρ) :=
        cast (by simp only [EraseBackTupleNested, EraseBackRegionNested, h, Bool.false_eq_true, ↓reduceIte]) b
      [wrapBackClosure (fd.retTy.mutBorrowDataTysAt ρ) (fd.outerBackOutDataTysAt ρ) bm]
  | ρ :: ρ₁ :: ρs, bs =>
    let head : List (BackClosure E) :=
      if h : isNestedInnerRegion fd.params fd.retTy ρ then
        let bp : EraseBackClosure E (fd.pipeInDataTysAt ρ) (fd.pipeOutDataTysAt ρ) ×
                 EraseBackClosure E (fd.mainInDataTysAt ρ) (fd.mainOutDataTysAt ρ) :=
          cast (by simp only [EraseBackRegionNested, h, ↓reduceIte]) bs.1
        [wrapBackClosure (fd.pipeInDataTysAt ρ) (fd.pipeOutDataTysAt ρ) bp.1,
         wrapBackClosure (fd.mainInDataTysAt ρ) (fd.mainOutDataTysAt ρ) bp.2]
      else
        let bm : EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ) (fd.outerBackOutDataTysAt ρ) :=
          cast (by simp only [EraseBackRegionNested, h, Bool.false_eq_true, ↓reduceIte]) bs.1
        [wrapBackClosure (fd.retTy.mutBorrowDataTysAt ρ) (fd.outerBackOutDataTysAt ρ) bm]
    head ++ wrapBackTupleNested fd (ρ₁ :: ρs) bs.2

/-- Encode a native `EraseReturnNested E fd` value as `FnRetData E`. -/
def wrapReturnDataNested {E : Effect} (fd : FunDecl) : EraseReturnNested E fd → FnRetData E :=
  if h : fd.hasNonStaticMutSignature && !fd.regions.isEmpty then
    fun res =>
      let res' : eraseTy fd.retTy × EraseBackTupleNested E fd fd.regions :=
        cast (by simp [EraseReturnNested, h]) res
      (toDataVal fd.retTy res'.1, wrapBackTupleNested fd fd.regions res'.2)
  else
    fun res =>
      let res' : eraseTy fd.retTy :=
        cast (by simp [EraseReturnNested, h]) res
      (toDataVal fd.retTy res', [])

/-- Stage 1b panic-edge input `DataTy`s for `pipe_ρ` (param-side `pendingProjLoans` only). -/
@[reducible] def FunDecl.pipeInDataTysPanicAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt ρ)

/-- Stage 1b panic-edge output `DataTy`s for `pipe_ρ` (`remSlotTysPanicFor ρ`). -/
@[reducible] def FunDecl.pipeOutDataTysPanicAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  fd.remSlotTysPanicFor ρ

/-- Stage 1b panic-edge input `DataTy`s for `main_ρ` (`remSlotTysPanicFor ρ`). -/
@[reducible] def FunDecl.mainInDataTysPanicAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  fd.remSlotTysPanicFor ρ

/-- Stage 1b panic-edge output `DataTy`s for outer `main_ρ` (`backOutDataTysAt ρ`). -/
@[reducible] def FunDecl.outerBackOutDataTysPanicAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  fd.backOutDataTysAt ρ

/-- Expected panic-edge `childOutTys` list aligned 1-to-1 with `buildNestedAbsList` / `InstSigPanic`. -/
@[reducible] def FunDecl.callExpectedChildTysPanic (fd : FunDecl) : List (List DataTy) :=
  fd.regions.flatMap fun ρ =>
    if fd.nestedInnerRegions.contains ρ then [fd.remSlotTysPanicFor ρ, []]
    else [[]]

/-- Native Lean panic-edge backward-closure type for region `ρ` in Stage 1b nested mode. -/
@[reducible] def ErasePanicBackRegionNested (E : Effect) (fd : FunDecl) (ρ : RegionVar) : Type :=
  if isNestedInnerRegion fd.params fd.retTy ρ then
    EraseBackClosure E (fd.pipeInDataTysPanicAt ρ) (fd.pipeOutDataTysPanicAt ρ) ×
    EraseBackClosure E (fd.mainInDataTysPanicAt ρ) (fd.mainOutDataTysAt ρ)
  else
    EraseBackClosure E [] (fd.outerBackOutDataTysPanicAt ρ)

/-- Native Lean tuple of panic-edge backward closures across `fd.regions` in Stage 1b nested mode. -/
@[reducible] def ErasePanicBackTupleNested (E : Effect) (fd : FunDecl) : List RegionVar → Type
  | [] => Unit
  | [ρ] => ErasePanicBackRegionNested E fd ρ
  | ρ :: ρ₁ :: ρs => ErasePanicBackRegionNested E fd ρ × ErasePanicBackTupleNested E fd (ρ₁ :: ρs)

/-- Stage 1b native Lean panic-edge return payload (Tier 3). -/
@[reducible] def ErasePanicReturnNested (E : Effect) (fd : FunDecl) : Type :=
  if fd.hasNonStaticMutSignature && !fd.regions.isEmpty then
    ErasePanicBackTupleNested E fd fd.regions
  else
    Unit

/-- Stage 1b Tier 3 native Lean function signature for unwinding mutable-borrow `fd : FunDecl`. -/
@[reducible] def FnLeanPanicNested (E : Effect) (fd : FunDecl) : Type :=
  EraseTuple (fd.params.map Prod.snd) →
    ITree (BaseE ⊕ₑ E) (EraseReturnNested E fd ⊕ ErasePanicReturnNested E fd)

/-- Wrap an `ErasePanicBackTupleNested` into a flat `List (BackClosure E)` aligned with
    `buildNestedAbsList`'s `[pipe_ρ, main_ρ]` / `[main_ρ]` ordering. -/
def wrapPanicBackTupleNested {E : Effect} (fd : FunDecl) :
    (rs : List RegionVar) → ErasePanicBackTupleNested E fd rs → List (BackClosure E)
  | [], _ => []
  | [ρ], b =>
    if h : isNestedInnerRegion fd.params fd.retTy ρ then
      let bp : EraseBackClosure E (fd.pipeInDataTysPanicAt ρ) (fd.pipeOutDataTysPanicAt ρ) ×
               EraseBackClosure E (fd.mainInDataTysPanicAt ρ) (fd.mainOutDataTysAt ρ) :=
        cast (by simp only [ErasePanicBackTupleNested, ErasePanicBackRegionNested, h, ↓reduceIte]) b
      [wrapBackClosure (fd.pipeInDataTysPanicAt ρ) (fd.pipeOutDataTysPanicAt ρ) bp.1,
       wrapBackClosure (fd.mainInDataTysPanicAt ρ) (fd.mainOutDataTysAt ρ) bp.2]
    else
      let bm : EraseBackClosure E [] (fd.outerBackOutDataTysPanicAt ρ) :=
        cast (by simp only [ErasePanicBackTupleNested, ErasePanicBackRegionNested, h, Bool.false_eq_true, ↓reduceIte]) b
      [wrapBackClosure [] (fd.outerBackOutDataTysPanicAt ρ) bm]
  | ρ :: ρ₁ :: ρs, bs =>
    let head : List (BackClosure E) :=
      if h : isNestedInnerRegion fd.params fd.retTy ρ then
        let bp : EraseBackClosure E (fd.pipeInDataTysPanicAt ρ) (fd.pipeOutDataTysPanicAt ρ) ×
                 EraseBackClosure E (fd.mainInDataTysPanicAt ρ) (fd.mainOutDataTysAt ρ) :=
          cast (by simp only [ErasePanicBackRegionNested, h, ↓reduceIte]) bs.1
        [wrapBackClosure (fd.pipeInDataTysPanicAt ρ) (fd.pipeOutDataTysPanicAt ρ) bp.1,
         wrapBackClosure (fd.mainInDataTysPanicAt ρ) (fd.mainOutDataTysAt ρ) bp.2]
      else
        let bm : EraseBackClosure E [] (fd.outerBackOutDataTysPanicAt ρ) :=
          cast (by simp only [ErasePanicBackRegionNested, h, Bool.false_eq_true, ↓reduceIte]) bs.1
        [wrapBackClosure [] (fd.outerBackOutDataTysPanicAt ρ) bm]
    head ++ wrapPanicBackTupleNested fd (ρ₁ :: ρs) bs.2

/-- Encode a native `ErasePanicReturnNested E fd` value as `FnPanicData E`. -/
def wrapPanicReturnDataNested {E : Effect} (fd : FunDecl) :
    ErasePanicReturnNested E fd → FnPanicData E :=
  if h : fd.hasNonStaticMutSignature && !fd.regions.isEmpty then
    fun pbs =>
      let pbs' : ErasePanicBackTupleNested E fd fd.regions :=
        cast (by simp [ErasePanicReturnNested, h]) pbs
      wrapPanicBackTupleNested fd fd.regions pbs'
  else
    fun _ => []

/-- Wrap a Tier 1 / Tier 2 native `FnLeanNested E fd` into an internal semantic `FnSem E`. -/
def wrapFnToSemNested {E : Effect} (fd : FunDecl) (f_lean : FnLeanNested E fd) : FnSem E :=
  fun argVals =>
    match ofDataTuple (fd.params.map Prod.snd) argVals with
    | some argTup =>
      if fd.hasNonStaticMutSignature then
        ITree.bind (f_lean argTup) (fun res => .ret (.inl (wrapReturnDataNested fd res)))
      else
        ITree.bind (f_lean argTup).catchUnwind fun
          | .inl res => .ret (.inl (wrapReturnDataNested fd res))
          | .inr ()  => .ret (.inr [])
    | none => ITree.ub

/-- Wrap a Tier 1 / Tier 2 native `FnLean E fd` into an internal semantic `FnSem E`. -/
def wrapFnToSem {E : Effect} (fd : FunDecl) (f_lean : FnLean E fd) : FnSem E :=
  fun argVals =>
    match ofDataTuple (fd.params.map Prod.snd) argVals with
    | some argTup =>
      if fd.hasNonStaticMutSignature then
        ITree.bind (f_lean argTup) (fun res => .ret (.inl (wrapReturnData fd res)))
      else
        ITree.bind (f_lean argTup).catchUnwind fun
          | .inl res => .ret (.inl (wrapReturnData fd res))
          | .inr ()  => .ret (.inr [])
    | none => ITree.ub

/-- Wrap a Tier 3 native `FnLeanPanic E fd` into an internal semantic `FnSem E`. -/
def wrapFnToSemPanic {E : Effect} (fd : FunDecl) (f_lean : FnLeanPanic E fd) : FnSem E :=
  fun argVals =>
    match ofDataTuple (fd.params.map Prod.snd) argVals with
    | some argTup =>
      ITree.bind (f_lean argTup) fun
        | .inl res => .ret (.inl (wrapReturnData fd res))
        | .inr pbs => .ret (.inr (wrapPanicReturnData fd pbs))
    | none => ITree.ub

/-- Wrap a Tier 3 native `FnLeanPanicNested E fd` into an internal semantic `FnSem E`. -/
def wrapFnToSemPanicNested {E : Effect} (fd : FunDecl) (f_lean : FnLeanPanicNested E fd) : FnSem E :=
  fun argVals =>
    match ofDataTuple (fd.params.map Prod.snd) argVals with
    | some argTup =>
      ITree.bind (f_lean argTup) fun
        | .inl res => .ret (.inl (wrapReturnDataNested fd res))
        | .inr pbs => .ret (.inr (wrapPanicReturnDataNested fd pbs))
    | none => ITree.ub

/-! ### Stage 2b General DAG `(pipe_ρ, main_ρ, Rem_ρ)` Tuple & Signature Adapters -/

/-- Input `DataTy`s for `pipe_ρ`'s backward closure in general DAG mode:
    param-side `pendingProjLoans` followed by `childOut` inputs forwarded along
    `fd.outerRegionsOfInnerDag ρ` (depth ≥ 3 and multi-outer). -/
@[reducible] def FunDecl.pipeInDataTysDagAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag ρ) ++
  ((fd.outerRegionsOfInnerDag ρ).filter (fun ρ' => fd.regions.contains ρ')).flatMap
    (fun ρ' => fd.dagOuterEdgeDataTysAt ρ' ρ)

/-- Number of param-side `pendingProjLoans` input slots on `pipe_ρ` in general DAG mode. -/
@[reducible] def FunDecl.pipeInPendLenDagAt (fd : FunDecl) (ρ : RegionVar) : Nat :=
  ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag ρ)).length

/-- Output `DataTy`s for `pipe_ρ`'s backward closure in general DAG mode
    (`pendingProjBorrows` from nested returns followed by `Rem_ρ`). -/
@[reducible] def FunDecl.pipeOutDataTysDagAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  fd.retTy.nestedMutInnerDataTysAtDag ρ ++ fd.remSlotTysFor ρ

/-- `childOut` residual `DataTy`s received by `main_ρ` from non-redundant `outlivesChildrenFor` edges. -/
@[reducible] def FunDecl.outlInDataTysAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives ρ).flatMap
    (fun r_short => fd.remEdgeSlotTysFor r_short ρ)

/-- Total `childOutTys` exported by `main_{ρ_out}` in general DAG mode (`nestEdgesOut ++ outlEdgesOut`). -/
@[reducible] def FunDecl.outerChildDataTysDagAt (fd : FunDecl) (ρ_out : RegionVar) : List DataTy :=
  let paramTys := fd.params.map Prod.snd
  let nestedInner := nestedInnerRegionsDagOf fd.regions paramTys fd.retTy
  let outerOf := outerRegionsOfInnerDagTys paramTys fd.retTy
  let outlChildren := outlivesChildrenFor fd.regions nestedInner outerOf fd.outlives
  (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ_out)).flatMap
    (fun ρ_in => Ty.nestedMutInnerDataTysForOuterDag ρ_out ρ_in fd.retTy) ++
  (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ_out)).flatMap
    (fun r_long => fd.remEdgeSlotTysFor ρ_out r_long)

/-- Input `DataTy`s for `main_ρ`'s backward closure in general DAG mode. -/
@[reducible] def FunDecl.mainInDataTysDagAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  fd.retTy.mutBorrowDataTysAt ρ ++
  (if fd.nestedInnerRegionsDag.contains ρ then
     fd.retTy.nestedMutInnerDataTysAtDag ρ ++ fd.remSlotTysFor ρ
   else []) ++
  fd.outlInDataTysAt ρ

/-- Output `DataTy`s for `main_ρ`'s backward closure in general DAG mode
    (`backOutDataTysAt ++ nestedParamInner (if inner) ++ outerChildDataTysDagAt`). -/
@[reducible] def FunDecl.mainOutDataTysDagAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  fd.backOutDataTysAt ρ ++
  (if fd.nestedInnerRegionsDag.contains ρ then
     (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag ρ)
   else []) ++
  fd.outerChildDataTysDagAt ρ

/-- Expected `childOutTys` list aligned 1-to-1 with `buildDagAbsList` / `InstSig.mkDag`. -/
@[reducible] def FunDecl.callExpectedChildTysDag (fd : FunDecl) : List (List DataTy) :=
  fd.regions.flatMap fun ρ =>
    if fd.nestedInnerRegionsDag.contains ρ then [fd.remSlotTysFor ρ, fd.outerChildDataTysDagAt ρ]
    else [fd.outerChildDataTysDagAt ρ]

/-- Expected per-edge `edgeOutTys.map Prod.snd` lists aligned 1-to-1 with `buildDagAbsList` / `InstSig.mkDag`. -/
@[reducible] def FunDecl.callExpectedEdgeTysDag (fd : FunDecl) : List (List (List DataTy)) :=
  let paramTys := fd.params.map Prod.snd
  let nestedInner := nestedInnerRegionsDagOf fd.regions paramTys fd.retTy
  let outerOf := outerRegionsOfInnerDagTys paramTys fd.retTy
  let outlChildren := outlivesChildrenFor fd.regions nestedInner outerOf fd.outlives
  fd.regions.flatMap fun ρ =>
    let nestEdgeTys := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).map
      (fun r_in => fd.dagOuterEdgeDataTysAt ρ r_in)
    let outlEdgeTys := (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).map
      (fun r_long => fd.remEdgeSlotTysFor ρ r_long)
    if nestedInner.contains ρ then [[fd.remSlotTysFor ρ], nestEdgeTys ++ outlEdgeTys]
    else [nestEdgeTys ++ outlEdgeTys]

/-- Native Lean backward-closure type for region `ρ` in Stage 2b general DAG mode. -/
@[reducible] def EraseBackRegionDag (E : Effect) (fd : FunDecl) (ρ : RegionVar) : Type :=
  if fd.nestedInnerRegionsDag.contains ρ then
    EraseBackClosure E (fd.pipeInDataTysDagAt ρ) (fd.pipeOutDataTysDagAt ρ) ×
    EraseBackClosure E (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ)
  else
    EraseBackClosure E (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ)

/-- Native Lean tuple of backward closures across `fd.regions` in Stage 2b general DAG mode. -/
@[reducible] def EraseBackTupleDag (E : Effect) (fd : FunDecl) : List RegionVar → Type
  | [] => Unit
  | [ρ] => EraseBackRegionDag E fd ρ
  | ρ :: ρ₁ :: ρs => EraseBackRegionDag E fd ρ × EraseBackTupleDag E fd (ρ₁ :: ρs)

/-- Stage 2b native Lean return type supporting general DAG backward closures. -/
@[reducible] def EraseReturnDag (E : Effect) (fd : FunDecl) : Type :=
  if fd.hasNonStaticMutSignature && !fd.regions.isEmpty then
    eraseTy fd.retTy × EraseBackTupleDag E fd fd.regions
  else
    eraseTy fd.retTy

/-- Stage 2b native Lean function signature supporting general DAG backward closures. -/
@[reducible] def FnLeanDag (E : Effect) (fd : FunDecl) : Type :=
  EraseTuple (fd.params.map Prod.snd) → ITree (BaseE ⊕ₑ E) (EraseReturnDag E fd)

/-- Wrap an `EraseBackTupleDag` into a flat `List (BackClosure E)` aligned with
    `buildDagAbsList`'s `[pipe_ρ, main_ρ]` / `[main_ρ]` ordering. -/
def wrapBackTupleDag {E : Effect} (fd : FunDecl) :
    (rs : List RegionVar) → EraseBackTupleDag E fd rs → List (BackClosure E)
  | [], _ => []
  | [ρ], b =>
    if h : fd.nestedInnerRegionsDag.contains ρ then
      let bp : EraseBackClosure E (fd.pipeInDataTysDagAt ρ) (fd.pipeOutDataTysDagAt ρ) ×
               EraseBackClosure E (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ) :=
        cast (by simp only [EraseBackTupleDag, EraseBackRegionDag, h, ↓reduceIte]) b
      [wrapBackClosure (fd.pipeInDataTysDagAt ρ) (fd.pipeOutDataTysDagAt ρ) bp.1,
       wrapBackClosure (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ) bp.2]
    else
      let bm : EraseBackClosure E (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ) :=
        cast (by simp only [EraseBackTupleDag, EraseBackRegionDag, h, Bool.false_eq_true, ↓reduceIte]) b
      [wrapBackClosure (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ) bm]
  | ρ :: ρ₁ :: ρs, bs =>
    let head : List (BackClosure E) :=
      if h : fd.nestedInnerRegionsDag.contains ρ then
        let bp : EraseBackClosure E (fd.pipeInDataTysDagAt ρ) (fd.pipeOutDataTysDagAt ρ) ×
                 EraseBackClosure E (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ) :=
          cast (by simp only [EraseBackRegionDag, h, ↓reduceIte]) bs.1
        [wrapBackClosure (fd.pipeInDataTysDagAt ρ) (fd.pipeOutDataTysDagAt ρ) bp.1,
         wrapBackClosure (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ) bp.2]
      else
        let bm : EraseBackClosure E (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ) :=
          cast (by simp only [EraseBackRegionDag, h, Bool.false_eq_true, ↓reduceIte]) bs.1
        [wrapBackClosure (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ) bm]
    head ++ wrapBackTupleDag fd (ρ₁ :: ρs) bs.2

/-- Encode a native `EraseReturnDag E fd` value as `FnRetData E`. -/
def wrapReturnDataDag {E : Effect} (fd : FunDecl) : EraseReturnDag E fd → FnRetData E :=
  if h : fd.hasNonStaticMutSignature && !fd.regions.isEmpty then
    fun res =>
      let res' : eraseTy fd.retTy × EraseBackTupleDag E fd fd.regions :=
        cast (by simp [EraseReturnDag, h]) res
      (toDataVal fd.retTy res'.1, wrapBackTupleDag fd fd.regions res'.2)
  else
    fun res =>
      let res' : eraseTy fd.retTy :=
        cast (by simp [EraseReturnDag, h]) res
      (toDataVal fd.retTy res', [])

/-- Stage 2b DAG panic-edge input `DataTy`s for `pipe_ρ` (param-side `pendingProjLoans` only). -/
@[reducible] def FunDecl.pipeInDataTysDagPanicAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag ρ)

/-- Stage 2b DAG panic-edge output `DataTy`s for `pipe_ρ` (`remSlotTysPanicFor ρ`). -/
@[reducible] def FunDecl.pipeOutDataTysDagPanicAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  fd.remSlotTysPanicFor ρ

/-- Stage 2b DAG panic-edge `childOut` residual `DataTy`s received by `main_ρ` along `outlivesChildrenFor`. -/
@[reducible] def FunDecl.outlInDataTysPanicAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives ρ).flatMap
    (fun r_short => fd.remEdgeSlotTysPanicFor r_short ρ)

/-- Stage 2b DAG panic-edge `childOutTys` exported by `main_{ρ_out}` (`outlEdgesOut` only). -/
@[reducible] def FunDecl.outerChildDataTysDagPanicAt (fd : FunDecl) (ρ_out : RegionVar) : List DataTy :=
  let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives
  (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ_out)).flatMap
    (fun r_long => fd.remEdgeSlotTysPanicFor ρ_out r_long)

/-- Stage 2b DAG panic-edge input `DataTy`s for `main_ρ`. -/
@[reducible] def FunDecl.mainInDataTysDagPanicAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  (if fd.nestedInnerRegionsDag.contains ρ then fd.remSlotTysPanicFor ρ else []) ++
  fd.outlInDataTysPanicAt ρ

/-- Stage 2b DAG panic-edge output `DataTy`s for `main_ρ`. -/
@[reducible] def FunDecl.mainOutDataTysDagPanicAt (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  fd.backOutDataTysAt ρ ++
  (if fd.nestedInnerRegionsDag.contains ρ then
     (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag ρ)
   else []) ++
  fd.outerChildDataTysDagPanicAt ρ

/-- Expected panic-edge `childOutTys` list aligned 1-to-1 with `buildDagAbsList` / `InstSigDagPanic`. -/
@[reducible] def FunDecl.callExpectedChildTysDagPanic (fd : FunDecl) : List (List DataTy) :=
  fd.regions.flatMap fun ρ =>
    if fd.nestedInnerRegionsDag.contains ρ then
      [fd.remSlotTysPanicFor ρ, fd.outerChildDataTysDagPanicAt ρ]
    else
      [fd.outerChildDataTysDagPanicAt ρ]

/-- Expected panic-edge per-edge `edgeOutTys.map Prod.snd` lists aligned 1-to-1 with `InstSigDagPanic`. -/
@[reducible] def FunDecl.callExpectedEdgeTysDagPanic (fd : FunDecl) : List (List (List DataTy)) :=
  let paramTys := fd.params.map Prod.snd
  let nestedInner := nestedInnerRegionsDagOf fd.regions paramTys fd.retTy
  let outerOf := outerRegionsOfInnerDagTys paramTys fd.retTy
  let outlChildren := outlivesChildrenFor fd.regions nestedInner outerOf fd.outlives
  fd.regions.flatMap fun ρ =>
    let nestEdgeTys := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).map
      (fun _ => [])
    let outlEdgeTys := (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).map
      (fun r_long => fd.remEdgeSlotTysPanicFor ρ r_long)
    if nestedInner.contains ρ then [[fd.remSlotTysPanicFor ρ], nestEdgeTys ++ outlEdgeTys]
    else [nestEdgeTys ++ outlEdgeTys]

/-- Native Lean panic-edge backward-closure type for region `ρ` in Stage 2b general DAG mode. -/
@[reducible] def ErasePanicBackRegionDag (E : Effect) (fd : FunDecl) (ρ : RegionVar) : Type :=
  if fd.nestedInnerRegionsDag.contains ρ then
    EraseBackClosure E (fd.pipeInDataTysDagPanicAt ρ) (fd.pipeOutDataTysDagPanicAt ρ) ×
    EraseBackClosure E (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ)
  else
    EraseBackClosure E (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ)

/-- Native Lean tuple of panic-edge backward closures across `fd.regions` in Stage 2b general DAG mode. -/
@[reducible] def ErasePanicBackTupleDag (E : Effect) (fd : FunDecl) : List RegionVar → Type
  | [] => Unit
  | [ρ] => ErasePanicBackRegionDag E fd ρ
  | ρ :: ρ₁ :: ρs => ErasePanicBackRegionDag E fd ρ × ErasePanicBackTupleDag E fd (ρ₁ :: ρs)

/-- Stage 2b native Lean panic-edge return payload (Tier 3). -/
@[reducible] def ErasePanicReturnDag (E : Effect) (fd : FunDecl) : Type :=
  if fd.hasNonStaticMutSignature && !fd.regions.isEmpty then
    ErasePanicBackTupleDag E fd fd.regions
  else
    Unit

/-- Stage 2b Tier 3 native Lean function signature supporting general DAG panic-edge backward closures. -/
@[reducible] def FnLeanPanicDag (E : Effect) (fd : FunDecl) : Type :=
  EraseTuple (fd.params.map Prod.snd) →
    ITree (BaseE ⊕ₑ E) (EraseReturnDag E fd ⊕ ErasePanicReturnDag E fd)

/-- Wrap an `ErasePanicBackTupleDag` into a flat `List (BackClosure E)` aligned with
    `buildDagAbsList`'s `[pipe_ρ, main_ρ]` / `[main_ρ]` ordering. -/
def wrapPanicBackTupleDag {E : Effect} (fd : FunDecl) :
    (rs : List RegionVar) → ErasePanicBackTupleDag E fd rs → List (BackClosure E)
  | [], _ => []
  | [ρ], b =>
    if h : fd.nestedInnerRegionsDag.contains ρ then
      let bp : EraseBackClosure E (fd.pipeInDataTysDagPanicAt ρ) (fd.pipeOutDataTysDagPanicAt ρ) ×
               EraseBackClosure E (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ) :=
        cast (by simp only [ErasePanicBackTupleDag, ErasePanicBackRegionDag, h, ↓reduceIte]) b
      [wrapBackClosure (fd.pipeInDataTysDagPanicAt ρ) (fd.pipeOutDataTysDagPanicAt ρ) bp.1,
       wrapBackClosure (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ) bp.2]
    else
      let bm : EraseBackClosure E (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ) :=
        cast (by simp only [ErasePanicBackTupleDag, ErasePanicBackRegionDag, h, Bool.false_eq_true, ↓reduceIte]) b
      [wrapBackClosure (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ) bm]
  | ρ :: ρ₁ :: ρs, bs =>
    let head : List (BackClosure E) :=
      if h : fd.nestedInnerRegionsDag.contains ρ then
        let bp : EraseBackClosure E (fd.pipeInDataTysDagPanicAt ρ) (fd.pipeOutDataTysDagPanicAt ρ) ×
                 EraseBackClosure E (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ) :=
          cast (by simp only [ErasePanicBackRegionDag, h, ↓reduceIte]) bs.1
        [wrapBackClosure (fd.pipeInDataTysDagPanicAt ρ) (fd.pipeOutDataTysDagPanicAt ρ) bp.1,
         wrapBackClosure (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ) bp.2]
      else
        let bm : EraseBackClosure E (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ) :=
          cast (by simp only [ErasePanicBackRegionDag, h, Bool.false_eq_true, ↓reduceIte]) bs.1
        [wrapBackClosure (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ) bm]
    head ++ wrapPanicBackTupleDag fd (ρ₁ :: ρs) bs.2

/-- Encode a native `ErasePanicReturnDag E fd` value as `FnPanicData E`. -/
def wrapPanicReturnDataDag {E : Effect} (fd : FunDecl) : ErasePanicReturnDag E fd → FnPanicData E :=
  if h : fd.hasNonStaticMutSignature && !fd.regions.isEmpty then
    fun pbs =>
      let pbs' : ErasePanicBackTupleDag E fd fd.regions :=
        cast (by simp [ErasePanicReturnDag, h]) pbs
      wrapPanicBackTupleDag fd fd.regions pbs'
  else
    fun _ => []

/-- Wrap a Tier 1 / Tier 2 native `FnLeanDag E fd` into an internal semantic `FnSem E`. -/
def wrapFnToSemDag {E : Effect} (fd : FunDecl) (f_lean : FnLeanDag E fd) : FnSem E :=
  fun argVals =>
    match ofDataTuple (fd.params.map Prod.snd) argVals with
    | some argTup =>
      if fd.hasNonStaticMutSignature then
        ITree.bind (f_lean argTup) (fun res => .ret (.inl (wrapReturnDataDag fd res)))
      else
        ITree.bind (f_lean argTup).catchUnwind fun
          | .inl res => .ret (.inl (wrapReturnDataDag fd res))
          | .inr ()  => .ret (.inr [])
    | none => ITree.ub

/-- Wrap a Tier 3 native `FnLeanPanicDag E fd` into an internal semantic `FnSem E`. -/
def wrapFnToSemPanicDag {E : Effect} (fd : FunDecl) (f_lean : FnLeanPanicDag E fd) : FnSem E :=
  fun argVals =>
    match ofDataTuple (fd.params.map Prod.snd) argVals with
    | some argTup =>
      ITree.bind (f_lean argTup) fun
        | .inl res => .ret (.inl (wrapReturnDataDag fd res))
        | .inr pbs => .ret (.inr (wrapPanicReturnDataDag fd pbs))
    | none => ITree.ub

@[simp]
theorem wrapBackClosure_toDataTupleD {E : Effect} (inTys outTys : List DataTy)
    (b : EraseBackClosure E inTys outTys) (inTup : EraseTupleD inTys) :
    wrapBackClosure inTys outTys b (toDataTupleD inTys inTup) =
      ITree.bind (b inTup) (fun outTup => .ret (toDataTupleD outTys outTup)) := by
  simp [wrapBackClosure]; rfl

@[simp]
theorem normalizeBackIn_wrapBackClosure {E : Effect} (inTys outTys : List DataTy)
    (b : EraseBackClosure E inTys outTys) :
    normalizeBackIn inTys (wrapBackClosure inTys outTys b) = wrapBackClosure inTys outTys b := by
  funext inVals
  simp [normalizeBackIn, wrapBackClosure]

@[simp]
theorem wrapFnToSem_toDataTuple {E : Effect} (fd : FunDecl) (f_lean : FnLean E fd)
    (args : EraseTuple (fd.params.map Prod.snd)) :
    wrapFnToSem fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      if fd.hasNonStaticMutSignature then
        ITree.bind (f_lean args) (fun res => .ret (.inl (wrapReturnData fd res)))
      else
        ITree.bind (f_lean args).catchUnwind fun
          | .inl res => .ret (.inl (wrapReturnData fd res))
          | .inr ()  => .ret (.inr []) := by
  simp [wrapFnToSem]

@[simp]
theorem wrapFnToSemNested_toDataTuple {E : Effect} (fd : FunDecl) (f_lean : FnLeanNested E fd)
    (args : EraseTuple (fd.params.map Prod.snd)) :
    wrapFnToSemNested fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      if fd.hasNonStaticMutSignature then
        ITree.bind (f_lean args) (fun res => .ret (.inl (wrapReturnDataNested fd res)))
      else
        ITree.bind (f_lean args).catchUnwind fun
          | .inl res => .ret (.inl (wrapReturnDataNested fd res))
          | .inr ()  => .ret (.inr []) := by
  simp [wrapFnToSemNested]

@[simp]
theorem wrapFnToSemDag_toDataTuple {E : Effect} (fd : FunDecl) (f_lean : FnLeanDag E fd)
    (args : EraseTuple (fd.params.map Prod.snd)) :
    wrapFnToSemDag fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      if fd.hasNonStaticMutSignature then
        ITree.bind (f_lean args) (fun res => .ret (.inl (wrapReturnDataDag fd res)))
      else
        ITree.bind (f_lean args).catchUnwind fun
          | .inl res => .ret (.inl (wrapReturnDataDag fd res))
          | .inr ()  => .ret (.inr []) := by
  simp [wrapFnToSemDag]

@[simp]
theorem wrapFnToSemPanic_toDataTuple {E : Effect} (fd : FunDecl) (f_lean : FnLeanPanic E fd)
    (args : EraseTuple (fd.params.map Prod.snd)) :
    wrapFnToSemPanic fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      ITree.bind (f_lean args) fun
        | .inl res => .ret (.inl (wrapReturnData fd res))
        | .inr pbs => .ret (.inr (wrapPanicReturnData fd pbs)) := by
  simp [wrapFnToSemPanic]

@[simp]
theorem wrapFnToSemPanicNested_toDataTuple {E : Effect} (fd : FunDecl)
    (f_lean : FnLeanPanicNested E fd) (args : EraseTuple (fd.params.map Prod.snd)) :
    wrapFnToSemPanicNested fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      ITree.bind (f_lean args) fun
        | .inl res => .ret (.inl (wrapReturnDataNested fd res))
        | .inr pbs => .ret (.inr (wrapPanicReturnDataNested fd pbs)) := by
  simp [wrapFnToSemPanicNested]

@[simp]
theorem wrapFnToSemPanicDag_toDataTuple {E : Effect} (fd : FunDecl)
    (f_lean : FnLeanPanicDag E fd) (args : EraseTuple (fd.params.map Prod.snd)) :
    wrapFnToSemPanicDag fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      ITree.bind (f_lean args) fun
        | .inl res => .ret (.inl (wrapReturnDataDag fd res))
        | .inr pbs => .ret (.inr (wrapPanicReturnDataDag fd pbs)) := by
  simp [wrapFnToSemPanicDag]

theorem exists_toDataVal_of_dataValHasTy {v : DataVal} {τ : Ty}
    (h : DataValHasTy v (eraseTyData τ)) :
    ∃ x : eraseTy τ, toDataVal τ x = v := by
  induction τ generalizing v with
  | bool => cases h; exact ⟨_, rfl⟩
  | int => cases h; exact ⟨_, rfl⟩
  | unit => cases h; exact ⟨(), rfl⟩
  | pair _ _ ih₀ ih₁ =>
    cases h with | pair h₀ h₁ =>
      obtain ⟨x₀, rfl⟩ := ih₀ h₀
      obtain ⟨x₁, rfl⟩ := ih₁ h₁
      exact ⟨(x₀, x₁), rfl⟩
  | sum _ _ ih₀ ih₁ =>
    cases h with
    | inl h₀ => obtain ⟨x₀, rfl⟩ := ih₀ h₀; exact ⟨.inl x₀, rfl⟩
    | inr h₁ => obtain ⟨x₁, rfl⟩ := ih₁ h₁; exact ⟨.inr x₁, rfl⟩
  | ref _ _ ih | refMut _ _ ih => exact ih h
  | rawPtr _ => cases h; exact ⟨⟨_, _⟩, rfl⟩
  | unsafeCell _ => cases h; exact ⟨_, rfl⟩
  | adt s =>
    cases h with
    | @adt n' _ mv _ hname hmodel =>
      subst hname
      obtain ⟨x, hx⟩ := LLBC.exists_of_modelValHasTy hmodel
      exact ⟨x, by simp [toDataVal, hx]⟩

theorem exists_toDataTuple_of_forall2_hasTy {τs : List Ty} {dvs : List DataVal}
    (h : List.Forall₂ (fun τ dv => DataValHasTy dv (eraseTyData τ)) τs dvs) :
    ∃ args : EraseTuple τs, toDataTuple τs args = dvs := by
  induction τs generalizing dvs with
  | nil => cases h; exact ⟨(), rfl⟩
  | cons τ τs ih =>
    cases h with | cons hhead htail =>
      obtain ⟨x, rfl⟩ := exists_toDataVal_of_dataValHasTy hhead
      cases τs with
      | nil => cases htail; exact ⟨x, rfl⟩
      | cons τ₁ τs' =>
        obtain ⟨xs, hxs⟩ := ih htail
        exact ⟨(x, xs), by simp [toDataTuple, hxs]⟩

theorem exists_toDataTupleD_of_forall2_hasTy {τs : List DataTy} {dvs : List DataVal}
    (h : List.Forall₂ (fun τ dv => DataValHasTy dv τ) τs dvs) :
    ∃ args : EraseTupleD τs, toDataTupleD τs args = dvs := by
  induction τs generalizing dvs with
  | nil => cases h; exact ⟨(), rfl⟩
  | cons τ τs ih =>
    cases h with | cons hhead htail =>
      obtain ⟨x, rfl⟩ := exists_of_dataValHasTy hhead
      cases τs with
      | nil => cases htail; exact ⟨x, rfl⟩
      | cons τ₁ τs' =>
        obtain ⟨xs, hxs⟩ := ih htail
        exact ⟨(x, xs), by simp [toDataTupleD, hxs]⟩

/-! ## 2. Bundled `EnvStateITree E` Operational Judgments & `SemWF` Preservation -/

/-- Mode-indexed copy judgment on `EnvStateITree E` (`S ⊢_m copy v = (v', ρ')`),
    explicitly binding any fresh symbolic identifiers introduced in `v'`. -/
inductive CopyValEnvI {E : Effect} (m : SymMode) :
    EnvStateITree E → Val → Val → SemEnv E → Prop where
  | scalar (S : EnvStateITree E) (l : Lit) :
      CopyValEnvI m S (.lit l) (.lit l) S.ρ
  | rawPtr (S : EnvStateITree E) (bi off : Nat) (τ : Ty) :
      CopyValEnvI m S (.rawPtr bi off τ) (.rawPtr bi off τ) S.ρ
  | sharedBorrow (S : EnvStateITree E) (ℓ : Loan) (τ : Ty) :
      CopyValEnvI m S (.borrowShr ℓ τ) (.borrowShr ℓ τ) S.ρ
  | sharedLoan {S : EnvStateITree E} {ℓ : Loan} {v v' : Val} {ρ' : SemEnv E}
      (hcopy : CopyValEnvI m S v v' ρ') :
      CopyValEnvI m S (.loanShr ℓ v) v' ρ'
  | sumLeft {S : EnvStateITree E} {v v' : Val} {τ₁ : Ty} {ρ' : SemEnv E}
      (hcopy : CopyValEnvI m S v v' ρ') :
      CopyValEnvI m S (.left v τ₁) (.left v' τ₁) ρ'
  | sumRight {S : EnvStateITree E} {v v' : Val} {τ₀ : Ty} {ρ' : SemEnv E}
      (hcopy : CopyValEnvI m S v v' ρ') :
      CopyValEnvI m S (.right v τ₀) (.right v' τ₀) ρ'
  | pair {S : EnvStateITree E} {v₀ v'₀ v₁ v'₁ : Val} {ρ₁ ρ₂ : SemEnv E}
      (hcopy₀ : CopyValEnvI m S v₀ v'₀ ρ₁)
      (hcopy₁ : CopyValEnvI m (S.stepTo S.Ω ρ₁) v₁ v'₁ ρ₂)
      (hdisj : ∀ σ : SymId, v'₀.containsSym σ = Bool.true → v'₁.containsSym σ = Bool.false := by
        intro σ hv₀; simp [Val.containsSym] at hv₀) :
      CopyValEnvI m S (.pair v₀ v₁) (.pair v'₀ v'₁) ρ₂
  | sym {S : EnvStateITree E} {σ σ' : SymId} {τ : Ty} {dv : DataVal}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hfresh : S.FreshSym σ')
      (hlook_ρ : S.ρ.getVar (.sym σ) = some dv)
      (hcopy : τ.isCopy = Bool.true := by rfl) :
      CopyValEnvI m S (.sym σ τ) (.sym σ' τ) (S.ρ.setVar (.sym σ') dv)

theorem CopyValEnvI.sizeof_eq {E : Effect} {m : SymMode} {S : EnvStateITree E}
    {v v' : Val} {ρ' : SemEnv E} (h : CopyValEnvI m S v v' ρ') : v'.sizeof = v.sizeof := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ | sym _ _ _ _ => rfl
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih | sumRight _ ih => simp [Val.sizeof, ih]
  | pair _ _ _ ih₀ ih₁ => simp [Val.sizeof, ih₀, ih₁]

/-- Mode-indexed operand evaluation on `EnvStateITree E` (`S ⊢_m op ⇓ (v, S')`). -/
inductive EvalOpEnvI {E : Effect} (m : SymMode) :
    EnvStateITree E → Operand → Val → EnvStateITree E → Prop where
  | move {S : EnvStateITree E} {Ω' : State} {p : Place} {h : Hole} {v : Val}
      (hres : ResolvePlace S.Ω .mov p h) (hlook : S.lookup h = some v)
      (hvalid : v.canMove = Bool.true) (hupd : S.Ω.update h (.bot p.ty) = some Ω')
      (hsize : v.sizeof = p.ty.sizeof := by rfl) :
      EvalOpEnvI m S (.move p) v (S.stepTo Ω' S.ρ)
  | copy {S : EnvStateITree E} {p : Place} {v v' : Val} {ρ' : SemEnv E}
      (hread : ReadPlace S.Ω .imm p v) (hcopy : CopyValEnvI m S v v' ρ') :
      EvalOpEnvI m S (.copy p) v' (S.stepTo S.Ω ρ')
  | const {S : EnvStateITree E} (l : Lit) :
      EvalOpEnvI m S (.lit l) (.lit l) S
  | sumLeft {S S' : EnvStateITree E} {op : Operand} {τ₁ : Ty} {v : Val}
      (heval : EvalOpEnvI m S op v S') :
      EvalOpEnvI m S (.left op τ₁) (.left v τ₁) S'
  | sumRight {S S' : EnvStateITree E} {op : Operand} {τ₀ : Ty} {v : Val}
      (heval : EvalOpEnvI m S op v S') :
      EvalOpEnvI m S (.right op τ₀) (.right v τ₀) S'
  | pair {S₀ S₁ S₂ : EnvStateITree E} {op₀ op₁ : Operand} {v₀ v₁ : Val}
      (heval₀ : EvalOpEnvI m S₀ op₀ v₀ S₁) (heval₁ : EvalOpEnvI m S₁ op₁ v₁ S₂)
      (hdisj : ∀ σ : SymId, v₀.containsSym σ = Bool.true →
        (∀ id w, S₁.Ω id = some w → w.containsSym σ = Bool.false) →
        v₁.containsSym σ = Bool.false := by
          intro σ hv₀ _; simp [Val.containsSym] at hv₀) :
      EvalOpEnvI m S₀ (.pair op₀ op₁) (.pair v₀ v₁) S₂

/-- Helper for `E-SharedBorrow` and `E-ReservedBorrow` on `EnvStateITree E`. -/
def SharedLoanStepEnvI {E : Effect} (S : EnvStateITree E) (v v' : Val) (ℓ : Loan) : Prop :=
  (∃ v'', v = .loanShr ℓ v'' ∧ v' = v) ∨
  ((∀ ℓ₀ v'', v ≠ .loanShr ℓ₀ v'') ∧ S.FreshLoan ℓ ∧ v' = .loanShr ℓ v)

/-- Translate a unary operator to LLBC unary operator. -/
def translateUnOpI : UnOp → LLBC.UnOp
  | .neg => .neg
  | .not => .not

/-- Translate a binary operator to LLBC binary operator. -/
def translateBinOpI : BinOp → LLBC.BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .le => .le
  | .eq => .eq

/-- Mode-indexed assignable rvalue evaluation on `EnvStateITree E` (`S ⊢_m rv ⇓ (v, S')`). -/
inductive EvalRvalEnvI {E : Effect} (m : SymMode) :
    EnvStateITree E → Rval → Val → EnvStateITree E → Prop where
  | op {S S' : EnvStateITree E} {o : Operand} {v : Val}
      (heval : EvalOpEnvI m S o v S') : EvalRvalEnvI m S (.op o) v S'
  | mutBorrow {S : EnvStateITree E} {Ω' : State} {p : Place} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty}
      (hres : ResolvePlace S.Ω .mut p h) (hlook : S.lookup h = some v)
      (hvalid : v.canTakeMutBor = Bool.true) (hfresh : S.FreshLoan ℓ)
      (hupd : S.Ω.update h (.loanMut ℓ τ) = some Ω') (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : EqUpToRegions v.ty τ := by first | exact .refl _ | decide | assumption) :
      EvalRvalEnvI m S (.mutBorrow p) (.borrowMut ℓ v) (S.stepTo Ω' S.ρ)
  | sharedBorrow {S : EnvStateITree E} {Ω' : State} {p : Place} {h : Hole} {v v' : Val} {ℓ : Loan}
      (hres : ResolvePlace S.Ω .imm p h) (hlook : S.lookup h = some v)
      (hvalid : v.canTakeImmBor = Bool.true) (hloan : SharedLoanStepEnvI S v v' ℓ)
      (hupd : S.Ω.update h v' = some Ω') (huniq : h.UniqueAbsIn S.Ω := by first | trivial | decide) :
      EvalRvalEnvI m S (.sharedBorrow p) (.borrowShr ℓ v.ty) (S.stepTo Ω' S.ρ)
  | reservedBorrow {S : EnvStateITree E} {Ω' : State} {p : Place} {h : Hole} {v v' : Val} {ℓ : Loan}
      (hres : ResolvePlace S.Ω .mut p h) (hlook : S.lookup h = some v)
      (hvalid : v.canTakeImmBor = Bool.true) (hloan : SharedLoanStepEnvI S v v' ℓ)
      (hupd : S.Ω.update h v' = some Ω') :
      EvalRvalEnvI m S (.reservedBorrow p) (.borrowRes ℓ v.ty) (S.stepTo Ω' S.ρ)
  | unOpNeg {S S' : EnvStateITree E} {o : Operand} {n : Int}
      (heval : EvalOpEnvI m S o (.int n) S') : EvalRvalEnvI m S (.unop .neg o) (.int (-n)) S'
  | unOpNot {S S' : EnvStateITree E} {o : Operand} {b : Bool}
      (heval : EvalOpEnvI m S o (.lit (.bool b)) S') :
      EvalRvalEnvI m S (.unop .not o) (.lit (.bool (!b))) S'
  | binOpAdd {S₀ S₁ S₂ : EnvStateITree E} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnvI m S₀ o₀ (.int n₀) S₁) (heval₁ : EvalOpEnvI m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnvI m S₀ (.binop .add o₀ o₁) (.int (n₀ + n₁)) S₂
  | binOpSub {S₀ S₁ S₂ : EnvStateITree E} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnvI m S₀ o₀ (.int n₀) S₁) (heval₁ : EvalOpEnvI m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnvI m S₀ (.binop .sub o₀ o₁) (.int (n₀ - n₁)) S₂
  | binOpMul {S₀ S₁ S₂ : EnvStateITree E} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnvI m S₀ o₀ (.int n₀) S₁) (heval₁ : EvalOpEnvI m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnvI m S₀ (.binop .mul o₀ o₁) (.int (n₀ * n₁)) S₂
  | binOpLe {S₀ S₁ S₂ : EnvStateITree E} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnvI m S₀ o₀ (.int n₀) S₁) (heval₁ : EvalOpEnvI m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnvI m S₀ (.binop .le o₀ o₁) (.lit (.bool (decide (n₀ ≤ n₁)))) S₂
  | binOpEq {S₀ S₁ S₂ : EnvStateITree E} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnvI m S₀ o₀ (.int n₀) S₁) (heval₁ : EvalOpEnvI m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnvI m S₀ (.binop .eq o₀ o₁) (.lit (.bool (decide (n₀ = n₁)))) S₂
  | unOpNegSym {S S' : EnvStateITree E} {o : Operand} {σ σ' : SymId}
      (hm : m = .llbcPlus ∨ m = .llbcSharp) (heval : EvalOpEnvI m S o (.sym σ .int) S')
      (hfresh : S'.FreshSym σ') :
      EvalRvalEnvI m S (.unop .neg o) (.sym σ' .int)
        (S'.stepTo S'.Ω (S'.ρ.setVar (.sym σ')
          (match S'.ρ.getVar (.sym σ) with
           | some w => (evalUnOpData .neg w).getD (defaultDataVal .int)
           | none => defaultDataVal .int)))
  | unOpNotSym {S S' : EnvStateITree E} {o : Operand} {σ σ' : SymId}
      (hm : m = .llbcPlus ∨ m = .llbcSharp) (heval : EvalOpEnvI m S o (.sym σ .bool) S')
      (hfresh : S'.FreshSym σ') :
      EvalRvalEnvI m S (.unop .not o) (.sym σ' .bool)
        (S'.stepTo S'.Ω (S'.ρ.setVar (.sym σ')
          (match S'.ρ.getVar (.sym σ) with
           | some w => (evalUnOpData .not w).getD (defaultDataVal .bool)
           | none => defaultDataVal .bool)))
  | binOpArithSym {S₀ S₁ S₂ : EnvStateITree E} {bop : BinOp} {o₀ o₁ : Operand} {v₀ v₁ : Val}
      {σ' : SymId} {dv₀? dv₁? : Option DataVal}
      (hm : m = .llbcPlus ∨ m = .llbcSharp) (hbop : bop = .add ∨ bop = .sub ∨ bop = .mul)
      (heval₀ : EvalOpEnvI m S₀ o₀ v₀ S₁) (heval₁ : EvalOpEnvI m S₁ o₁ v₁ S₂)
      (hv₀ : v₀.isIntOrSymInt = Bool.true) (hv₁ : v₁.isIntOrSymInt = Bool.true)
      (hsym : v₀.isConcrete = Bool.false ∨ v₁.isConcrete = Bool.false)
      (hfresh : S₂.FreshSym σ') (hev₀ : EvalValData S₁.Ω S₁.ρ.vars v₀ dv₀?)
      (hev₁ : EvalValData S₂.Ω S₂.ρ.vars v₁ dv₁?) :
      EvalRvalEnvI m S₀ (.binop bop o₀ o₁) (.sym σ' .int)
        (S₂.stepTo S₂.Ω (S₂.ρ.setVar (.sym σ')
          (match dv₀?, dv₁? with
           | some w₀, some w₁ => (evalBinOpData (translateBinOpI bop) w₀ w₁).getD (defaultDataVal .int)
           | _, _ => defaultDataVal .int)))
  | binOpCmpSym {S₀ S₁ S₂ : EnvStateITree E} {bop : BinOp} {o₀ o₁ : Operand} {v₀ v₁ : Val}
      {σ' : SymId} {dv₀? dv₁? : Option DataVal}
      (hm : m = .llbcPlus ∨ m = .llbcSharp) (hbop : bop = .le ∨ bop = .eq)
      (heval₀ : EvalOpEnvI m S₀ o₀ v₀ S₁) (heval₁ : EvalOpEnvI m S₁ o₁ v₁ S₂)
      (hv₀ : v₀.isIntOrSymInt = Bool.true) (hv₁ : v₁.isIntOrSymInt = Bool.true)
      (hsym : v₀.isConcrete = Bool.false ∨ v₁.isConcrete = Bool.false)
      (hfresh : S₂.FreshSym σ') (hev₀ : EvalValData S₁.Ω S₁.ρ.vars v₀ dv₀?)
      (hev₁ : EvalValData S₂.Ω S₂.ρ.vars v₁ dv₁?) :
      EvalRvalEnvI m S₀ (.binop bop o₀ o₁) (.sym σ' .bool)
        (S₂.stepTo S₂.Ω (S₂.ρ.setVar (.sym σ')
          (match dv₀?, dv₁? with
           | some w₀, some w₁ => (evalBinOpData (translateBinOpI bop) w₀ w₁).getD (defaultDataVal .bool)
           | _, _ => defaultDataVal .bool)))

/-- Releasing abstraction values updates mutable borrows in `Ω` (with fresh symbolic values)
    and records released `(u, σ, τ)` mutable-borrow and `(u, ℓ, τ)` shared-borrow triples. -/
inductive ReleaseAbsValsI :
    State → List Val → State →
    List (Unnamed × SymId × Ty) → List (Unnamed × Loan × Ty) → Prop where
  | nil (Ω : State) :
      ReleaseAbsValsI Ω [] Ω [] []
  | plain {Ω Ω' : State} {v : Val} {vs : List Val}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hrest : ReleaseAbsValsI Ω vs Ω' pairs shrPairs) :
      ReleaseAbsValsI Ω (v :: vs) Ω' pairs shrPairs
  | sharedBorrow {Ω Ω' : State} {ℓ : Loan} {τ : Ty} {vs : List Val} {u : Unnamed}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      (hfresh : Ω (.unnamed u) = none)
      (hrest : ReleaseAbsValsI (Ω.set (.unnamed u) (.borrowShr ℓ τ)) vs Ω' pairs shrPairs) :
      ReleaseAbsValsI Ω (.borrowShr ℓ τ :: vs) Ω' pairs ((u, ℓ, τ) :: shrPairs)
  | mutBorrow {Ω Ω' : State} {ℓ : Loan} {v' : Val} {vs : List Val} {u : Unnamed} {σ : SymId} {τ : Ty}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      (hfreshAnon : Ω (.unnamed u) = none)
      (hfreshSym : Ω.FreshSym σ)
      (hrest : ReleaseAbsValsI (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))) vs Ω' pairs shrPairs)
      (hsize : v'.sizeof = τ.sizeof := by rfl)
      (hty : v'.ty = τ := by first | rfl | assumption)
      (hv' : v'.isPlainOrIgnored = Bool.true := by rfl)
      (hnonNested : (τ.hasBorrows && τ.nestedMutShapeOk) = Bool.false := by rfl) :
      ReleaseAbsValsI Ω (.borrowMut ℓ v' :: vs) Ω' ((u, σ, τ) :: pairs) shrPairs

theorem ReleaseAbsValsI.abs_eq {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsI Ω vs Ω' pairs shrPairs) : Ω'.abs = Ω.abs := by
  induction h with
  | nil _ => rfl
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ ih => exact ih

/-- Argument list evaluation on bundled `EnvStateITree E`s. -/
inductive EvalArgsEnvI {E : Effect} (m : SymMode) :
    EnvStateITree E → List Operand → List Val → EnvStateITree E → Prop where
  | nil (S : EnvStateITree E) :
      EvalArgsEnvI m S [] [] S
  | cons {S₀ S₁ S₂ : EnvStateITree E} {op : Operand} {ops : List Operand} {v : Val} {vs : List Val}
      (hhead : EvalOpEnvI m S₀ op v S₁)
      (htail : EvalArgsEnvI m S₁ ops vs S₂) :
      EvalArgsEnvI m S₀ (op :: ops) (v :: vs) S₂

/-- Relational environment update binding `.anon u` for each released `.borrowShr ℓ τ` in `shrPairs`. -/
inductive BindShrReleasesEnvI {E : Effect} (Ω_rem : State) :
    List (Unnamed × Loan × Ty) → SemEnv E → SemEnv E → Prop where
  | nil (ρ : SemEnv E) :
      BindShrReleasesEnvI Ω_rem [] ρ ρ
  | cons {u : Unnamed} {ℓ : Loan} {τ : Ty} {rest : List (Unnamed × Loan × Ty)}
      {ρ ρ_out : SemEnv E} {dv? : Option DataVal}
      (heval : EvalValData Ω_rem ρ.vars (.borrowShr ℓ τ) dv?)
      (hrest : BindShrReleasesEnvI Ω_rem rest (ρ.setVarOpt (.anon u) dv?) ρ_out) :
      BindShrReleasesEnvI Ω_rem ((u, ℓ, τ) :: rest) ρ ρ_out

theorem CopyValEnvI.sym_bound_and_lookup {E : Effect} {m : SymMode} {S : EnvStateITree E}
    {v v' : Val} {ρ' : SemEnv E} (h : CopyValEnvI m S v v' ρ') :
    (∀ σ, (∃ dv, S.ρ.getVar (.sym σ) = some dv) → (∃ dv', ρ'.getVar (.sym σ) = some dv')) ∧
    (∀ a, ρ'.getBack a = S.ρ.getBack a) ∧
    (∀ σ, v'.containsSym σ = Bool.true → ∃ dv, ρ'.getVar (.sym σ) = some dv) := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ =>
    exact ⟨fun _ h => h, fun _ => rfl, fun _ hc => by simp [Val.containsSym] at hc⟩
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih | sumRight _ ih =>
    exact ⟨ih.1, ih.2.1, fun σ hc => ih.2.2 σ (by simpa [Val.containsSym] using hc)⟩
  | pair _ _ _ ih₀ ih₁ =>
    refine ⟨fun σ h => ih₁.1 σ (ih₀.1 σ h), fun a => (ih₁.2.1 a).trans (ih₀.2.1 a), fun σ hc => ?_⟩
    simp only [Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · exact ih₁.1 σ (ih₀.2.2 σ hc₀)
    · exact ih₁.2.2 σ hc₁
  | @sym _ _ σ' _ dv _ _ _ _ =>
    refine ⟨fun σ₁ ⟨dv₁, hlook⟩ => ?_, fun _ => rfl, fun σ₁ hc => ?_⟩
    · by_cases heq : σ₁ = σ'
      · subst heq; exact ⟨dv, by simp⟩
      · exact ⟨dv₁, by simp [heq, hlook]⟩
    · simp only [Val.containsSym, beq_iff_eq] at hc; subst hc
      exact ⟨dv, by simp⟩

theorem EvalOpEnvI.preserves_semWF_and_sym_bound {E : Effect} {m : SymMode}
    {S S' : EnvStateITree E} {op : Operand} {v : Val}
    (h : EvalOpEnvI m S op v S') (hwf : S.SemWF) :
    S'.SemWF ∧
    (∀ σ, (∃ dv, S.ρ.getVar (.sym σ) = some dv) → (∃ dv', S'.ρ.getVar (.sym σ) = some dv')) ∧
    (∀ σ, v.containsSym σ = Bool.true → ∃ dv, S'.ρ.getVar (.sym σ) = some dv) := by
  induction h with
  | move _ hlook _ hupd _ =>
    refine ⟨hwf.of_update hupd (fun _ hc => by simp [Val.containsSym] at hc), fun _ h => h,
      fun σ hc => hwf.sym_bound σ (EnvStateITree.containsValsSym_of_lookup hlook hc)⟩
  | copy _ hcopy =>
    obtain ⟨hmon, hback, hsym⟩ := hcopy.sym_bound_and_lookup
    refine ⟨{ sym_bound := fun σ hnot => hmon σ (hwf.sym_bound σ hnot)
              abs_bound := fun A hA => by dsimp only [EnvStateITree.stepTo]; rw [hback]; exact hwf.abs_bound A hA }, hmon, hsym⟩
  | const _ =>
    exact ⟨hwf, fun _ h => h, fun _ hc => by simp [Val.containsSym] at hc⟩
  | sumLeft _ ih | sumRight _ ih =>
    obtain ⟨hwf', hmon, hsym⟩ := ih hwf
    exact ⟨hwf', hmon, fun σ hc => hsym σ (by simpa [Val.containsSym] using hc)⟩
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨hwf₁, hmon₀, hsym₀⟩ := ih₀ hwf
    obtain ⟨hwf₂, hmon₁, hsym₁⟩ := ih₁ hwf₁
    refine ⟨hwf₂, fun σ h => hmon₁ σ (hmon₀ σ h), fun σ hc => ?_⟩
    simp only [Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · exact hmon₁ σ (hsym₀ σ hc₀)
    · exact hsym₁ σ hc₁

theorem EvalOpEnvI.preserves_semWF {E : Effect} {m : SymMode} {S S' : EnvStateITree E}
    {op : Operand} {v : Val} (h : EvalOpEnvI m S op v S') (hwf : S.SemWF) : S'.SemWF :=
  (h.preserves_semWF_and_sym_bound hwf).1

theorem EvalRvalEnvI.preserves_semWF_and_sym_bound {E : Effect} {m : SymMode}
    {S S' : EnvStateITree E} {rv : Rval} {v : Val}
    (h : EvalRvalEnvI m S rv v S') (hwf : S.SemWF) :
    S'.SemWF ∧ (∀ σ, v.containsSym σ = Bool.true → ∃ dv, S'.ρ.getVar (.sym σ) = some dv) := by
  cases h with
  | op heval =>
    obtain ⟨hwf', _, hsym⟩ := heval.preserves_semWF_and_sym_bound hwf
    exact ⟨hwf', hsym⟩
  | mutBorrow _ hlook _ _ hupd _ _ =>
    refine ⟨hwf.of_update hupd (fun _ hc => by simp [Val.containsSym] at hc), fun σ hc => ?_⟩
    exact hwf.sym_bound σ (EnvStateITree.containsValsSym_of_lookup hlook (by simpa [Val.containsSym] using hc))
  | sharedBorrow _ hlook _ hloan hupd _ | reservedBorrow _ hlook _ hloan hupd =>
    refine ⟨hwf.of_update hupd (fun σ hc => ?_), fun _ hc => by simp [Val.containsSym] at hc⟩
    rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact hwf.sym_bound σ (EnvStateITree.containsValsSym_of_lookup hlook hc)
    · exact hwf.sym_bound σ (EnvStateITree.containsValsSym_of_lookup hlook (by simpa [Val.containsSym] using hc))
  | unOpNeg heval | unOpNot heval =>
    exact ⟨heval.preserves_semWF hwf, fun _ hc => by simp [Val.containsSym] at hc⟩
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    exact ⟨h₁.preserves_semWF (h₀.preserves_semWF hwf), fun _ hc => by simp [Val.containsSym] at hc⟩
  | unOpNegSym _ heval _ | unOpNotSym _ heval _ =>
    refine ⟨(heval.preserves_semWF hwf).set_sym _ _, fun σ hc => ?_⟩
    simp only [Val.containsSym, beq_iff_eq] at hc; subst hc
    exact ⟨_, by simp only [EnvStateITree.ρ_stepTo, SemEnv.getVar_setVar, ↓reduceIte]; rfl⟩
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ _ _ =>
    refine ⟨(h₁.preserves_semWF (h₀.preserves_semWF hwf)).set_sym _ _, fun σ hc => ?_⟩
    simp only [Val.containsSym, beq_iff_eq] at hc; subst hc
    exact ⟨_, by simp only [EnvStateITree.ρ_stepTo, SemEnv.getVar_setVar, ↓reduceIte]; rfl⟩

theorem EvalRvalEnvI.preserves_semWF {E : Effect} {m : SymMode} {S S' : EnvStateITree E}
    {rv : Rval} {v : Val} (h : EvalRvalEnvI m S rv v S') (hwf : S.SemWF) : S'.SemWF :=
  (h.preserves_semWF_and_sym_bound hwf).1

theorem CopyValEnvI.toCopyVal {E : Effect} {m : SymMode} {S : EnvStateITree E} {v v' : Val}
    {ρ' : SemEnv E} (h : CopyValEnvI m S v v' ρ') : CopyVal m S.Ω v v' := by
  induction h with
  | scalar _ l => exact .scalar l
  | rawPtr _ bi off τ => exact .rawPtr bi off τ
  | sharedBorrow _ ℓ τ => exact .sharedBorrow ℓ τ
  | sharedLoan _ ih => exact .sharedLoan ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | sym hm hfresh _ hcopy => exact .sym hm hfresh hcopy

theorem EvalOpEnvI.toEvalOp {E : Effect} {m : SymMode} {S₀ S₁ : EnvStateITree E} {op : Operand}
    {v : Val} (h : EvalOpEnvI m S₀ op v S₁) : EvalOp m S₀.Ω op v S₁.Ω := by
  induction h with
  | move hres hlook hmove hupd hsize => exact .move hres hlook hmove hupd hsize
  | copy hread hcopy => exact .copy hread hcopy.toCopyVal
  | const c => exact .const c
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj

theorem EvalRvalEnvI.toEvalRval {E : Effect} {m : SymMode} {S₀ S₁ : EnvStateITree E} {rv : Rval}
    {v : Val} (h : EvalRvalEnvI m S₀ rv v S₁) : EvalRval m S₀.Ω rv v S₁.Ω := by
  cases h with
  | op heval => exact .op heval.toEvalOp
  | mutBorrow hres hlook hvalid hfresh hupd hsize hty => exact .mutBorrow hres hlook hvalid hfresh hupd hsize hty
  | sharedBorrow hres hlook hvalid hloan hupd huniq => exact .sharedBorrow hres hlook hvalid hloan hupd huniq
  | reservedBorrow hres hlook hvalid hloan hupd => exact .reservedBorrow hres hlook hvalid hloan hupd
  | unOpNeg heval => exact .unOpNeg heval.toEvalOp
  | unOpNot heval => exact .unOpNot heval.toEvalOp
  | binOpAdd h₀ h₁ => exact .binOpAdd h₀.toEvalOp h₁.toEvalOp
  | binOpSub h₀ h₁ => exact .binOpSub h₀.toEvalOp h₁.toEvalOp
  | binOpMul h₀ h₁ => exact .binOpMul h₀.toEvalOp h₁.toEvalOp
  | binOpLe h₀ h₁ => exact .binOpLe h₀.toEvalOp h₁.toEvalOp
  | binOpEq h₀ h₁ => exact .binOpEq h₀.toEvalOp h₁.toEvalOp
  | unOpNegSym hm heval hfresh => exact .unOpNegSym hm heval.toEvalOp hfresh
  | unOpNotSym hm heval hfresh => exact .unOpNotSym hm heval.toEvalOp hfresh
  | binOpArithSym hm hbop h₀ h₁ hv₀ hv₁ hsym hfresh _ _ =>
    exact .binOpArithSym hm hbop h₀.toEvalOp h₁.toEvalOp hv₀ hv₁ hsym hfresh
  | binOpCmpSym hm hbop h₀ h₁ hv₀ hv₁ hsym hfresh _ _ =>
    exact .binOpCmpSym hm hbop h₀.toEvalOp h₁.toEvalOp hv₀ hv₁ hsym hfresh

theorem EvalArgsEnvI.toEvalArgs {E : Effect} {m : SymMode} {S₀ S₁ : EnvStateITree E}
    {ops : List Operand} {vs : List Val} (h : EvalArgsEnvI m S₀ ops vs S₁) :
    EvalArgs m S₀.Ω ops vs S₁.Ω := by
  induction h with
  | nil _ => exact .nil _
  | cons hhead _ ih => exact .cons hhead.toEvalOp ih

theorem CopyVal.exists_envI_of_sym {E : Effect} {m : SymMode} {S : EnvStateITree E} {v v' : Val}
    (h : CopyVal m S.Ω v v')
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ∃ dv, S.ρ.getVar (.sym σ) = some dv) :
    ∃ ρ', CopyValEnvI m S v v' ρ' := by
  generalize hΩ : S.Ω = Ω at h
  induction h generalizing S with
  | scalar l => exact ⟨S.ρ, .scalar S l⟩
  | rawPtr bi off τ => exact ⟨S.ρ, .rawPtr S bi off τ⟩
  | sharedBorrow ℓ τ => exact ⟨S.ρ, .sharedBorrow S ℓ τ⟩
  | sharedLoan _ ih =>
    obtain ⟨ρ', h'⟩ := ih (fun σ hc => hsym σ (by simpa [Val.containsSym] using hc)) hΩ
    exact ⟨ρ', .sharedLoan h'⟩
  | sumLeft _ ih | sumRight _ ih =>
    obtain ⟨ρ', h'⟩ := ih (fun σ hc => hsym σ (by simpa [Val.containsSym] using hc)) hΩ
    exact ⟨ρ', by first | exact .sumLeft h' | exact .sumRight h'⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    obtain ⟨ρ₁, h₀⟩ := ih₀ (fun σ hc => hsym σ (by simp [Val.containsSym, hc])) hΩ
    obtain ⟨ρ₂, h₁⟩ := ih₁ (S := S.stepTo S.Ω ρ₁)
      (fun σ hc => h₀.sym_bound_and_lookup.1 σ (hsym σ (by simp [Val.containsSym, hc]))) hΩ
    exact ⟨ρ₂, .pair h₀ h₁ hdisj⟩
  | @sym σ σ' τ hm hfresh hcopy =>
    subst hΩ
    obtain ⟨dv, hlook_ρ⟩ := hsym σ (by simp [Val.containsSym])
    exact ⟨S.ρ.setVar (.sym σ') dv, .sym hm hfresh hlook_ρ hcopy⟩

theorem CopyVal.exists_envI {E : Effect} {m : SymMode} {S : EnvStateITree E} {v v' : Val}
    (h : CopyVal m S.Ω v v') (hwf : S.SemWF)
    (hcon : ∀ σ, v.containsSym σ = Bool.true → S.Ω.containsValsSym σ) :
    ∃ ρ', CopyValEnvI m S v v' ρ' :=
  h.exists_envI_of_sym (fun σ hc => hwf.sym_bound σ (hcon σ hc))

theorem EvalOp.exists_envI {E : Effect} {m : SymMode} {S₀ : EnvStateITree E} {Ω₁ : State}
    {op : Operand} {v : Val} (h : EvalOp m S₀.Ω op v Ω₁) (hwf : S₀.SemWF) :
    ∃ ρ₁, EvalOpEnvI m S₀ op v (S₀.stepTo Ω₁ ρ₁) := by
  generalize hΩ₀ : S₀.Ω = Ω₀ at h
  induction h generalizing S₀ with
  | move hres hlook hvalid hupd hsize =>
    subst hΩ₀; exact ⟨S₀.ρ, .move hres hlook hvalid hupd hsize⟩
  | copy hread hcopy =>
    subst hΩ₀
    cases hread with
    | mk hres hlook hsize =>
      obtain ⟨ρ', hcopy'⟩ := hcopy.exists_envI hwf
        (fun _ hc => EnvStateITree.containsValsSym_of_lookup hlook hc)
      exact ⟨ρ', .copy (.mk hres hlook hsize) hcopy'⟩
  | const l =>
    subst hΩ₀; exact ⟨S₀.ρ, .const l⟩
  | sumLeft _ ih =>
    obtain ⟨ρ₁, h'⟩ := ih hwf hΩ₀; exact ⟨ρ₁, .sumLeft h'⟩
  | sumRight _ ih =>
    obtain ⟨ρ₁, h'⟩ := ih hwf hΩ₀; exact ⟨ρ₁, .sumRight h'⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    obtain ⟨ρ₁, he₀⟩ := ih₀ hwf hΩ₀
    obtain ⟨ρ₂, he₁⟩ := ih₁ (he₀.preserves_semWF hwf) rfl
    exact ⟨ρ₂, .pair he₀ he₁ hdisj⟩

theorem EvalRval.exists_envI {E : Effect} {m : SymMode} {S₀ : EnvStateITree E} {Ω₁ : State}
    {rv : Rval} {v : Val} (h : EvalRval m S₀.Ω rv v Ω₁) (hwf : S₀.SemWF) :
    ∃ ρ₁, EvalRvalEnvI m S₀ rv v (S₀.stepTo Ω₁ ρ₁) := by
  generalize hΩ₀ : S₀.Ω = Ω₀ at h
  cases h with
  | op hop => subst hΩ₀; obtain ⟨ρ₁, h'⟩ := hop.exists_envI hwf; exact ⟨ρ₁, .op h'⟩
  | mutBorrow hres hlook hvalid hfresh hupd hsize hty =>
    subst hΩ₀; exact ⟨S₀.ρ, .mutBorrow hres hlook hvalid hfresh hupd hsize hty⟩
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    subst hΩ₀; exact ⟨S₀.ρ, .sharedBorrow hres hlook hvalid hloan hupd huniq⟩
  | reservedBorrow hres hlook hvalid hloan hupd =>
    subst hΩ₀; exact ⟨S₀.ρ, .reservedBorrow hres hlook hvalid hloan hupd⟩
  | unOpNeg hop => subst hΩ₀; obtain ⟨ρ₁, h'⟩ := hop.exists_envI hwf; exact ⟨ρ₁, .unOpNeg h'⟩
  | unOpNot hop => subst hΩ₀; obtain ⟨ρ₁, h'⟩ := hop.exists_envI hwf; exact ⟨ρ₁, .unOpNot h'⟩
  | binOpAdd h₀ h₁ =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_envI hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_envI (e₀.preserves_semWF hwf); exact ⟨ρ₂, .binOpAdd e₀ e₁⟩
  | binOpSub h₀ h₁ =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_envI hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_envI (e₀.preserves_semWF hwf); exact ⟨ρ₂, .binOpSub e₀ e₁⟩
  | binOpMul h₀ h₁ =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_envI hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_envI (e₀.preserves_semWF hwf); exact ⟨ρ₂, .binOpMul e₀ e₁⟩
  | binOpLe h₀ h₁ =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_envI hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_envI (e₀.preserves_semWF hwf); exact ⟨ρ₂, .binOpLe e₀ e₁⟩
  | binOpEq h₀ h₁ =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_envI hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_envI (e₀.preserves_semWF hwf); exact ⟨ρ₂, .binOpEq e₀ e₁⟩
  | unOpNegSym hm hop hfresh =>
    subst hΩ₀; obtain ⟨ρ₁, e⟩ := hop.exists_envI hwf; exact ⟨_, .unOpNegSym hm e hfresh⟩
  | unOpNotSym hm hop hfresh =>
    subst hΩ₀; obtain ⟨ρ₁, e⟩ := hop.exists_envI hwf; exact ⟨_, .unOpNotSym hm e hfresh⟩
  | binOpArithSym hm hbop h₀ h₁ hv₀ hv₁ hsym hfresh =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_envI hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_envI (e₀.preserves_semWF hwf)
    obtain ⟨dv₀?, ev₀⟩ := EvalValData.exists_of_isIntOrSymInt ρ₁.vars hv₀
    obtain ⟨dv₁?, ev₁⟩ := EvalValData.exists_of_isIntOrSymInt ρ₂.vars hv₁
    exact ⟨_, .binOpArithSym hm hbop e₀ e₁ hv₀ hv₁ hsym hfresh ev₀ ev₁⟩
  | binOpCmpSym hm hbop h₀ h₁ hv₀ hv₁ hsym hfresh =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_envI hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_envI (e₀.preserves_semWF hwf)
    obtain ⟨dv₀?, ev₀⟩ := EvalValData.exists_of_isIntOrSymInt ρ₁.vars hv₀
    obtain ⟨dv₁?, ev₁⟩ := EvalValData.exists_of_isIntOrSymInt ρ₂.vars hv₁
    exact ⟨_, .binOpCmpSym hm hbop e₀ e₁ hv₀ hv₁ hsym hfresh ev₀ ev₁⟩

theorem EvalArgs.exists_envI {E : Effect} {m : SymMode} {S₀ : EnvStateITree E} {Ω₁ : State}
    {ops : List Operand} {vs : List Val} (h : EvalArgs m S₀.Ω ops vs Ω₁) (hwf : S₀.SemWF) :
    ∃ ρ₁, EvalArgsEnvI m S₀ ops vs (S₀.stepTo Ω₁ ρ₁) := by
  generalize hΩ₀ : S₀.Ω = Ω₀ at h
  induction h generalizing S₀ with
  | nil _ => subst hΩ₀; exact ⟨S₀.ρ, .nil S₀⟩
  | cons hhead _ ih =>
    subst hΩ₀
    obtain ⟨ρ₁, hh⟩ := hhead.exists_envI hwf
    obtain ⟨ρ₂, ht⟩ := ih (hh.preserves_semWF hwf) rfl
    exact ⟨ρ₂, .cons hh ht⟩

/-! ## 3. ITree Translation Helpers & Reorganization (`ReorgITreeM`, `ReorgITree`) -/

/-- Translate a place `p` into a `SemEnv E` computation returning a `DataVal`. -/
def translatePlaceITree {E : Effect} (Ω : State) :
    Place → SemEnv E → ITree (BaseE ⊕ₑ E) DataVal
  | .var x _ => fun ρ =>
    match ρ.getVar (.prog x) with
    | some dv => .ret dv
    | none => ITree.ub
  | .deref p => translatePlaceITree Ω p
  | .proj p .fst => fun ρ =>
    ITree.bind (translatePlaceITree Ω p ρ) (fun | .pair a _ => .ret a | _ => ITree.ub)
  | .proj p .snd => fun ρ =>
    ITree.bind (translatePlaceITree Ω p ρ) (fun | .pair _ b => .ret b | _ => ITree.ub)
  | .proj p .left => fun ρ =>
    match readPlace? Ω .imm (.proj p .left) with
    | some v =>
      match v.stripLoans with
      | .sym σ _ | .symB σ _ =>
        match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub
      | _ => ITree.bind (translatePlaceITree Ω p ρ) (fun | .inl a => .ret a | _ => ITree.ub)
    | none => ITree.bind (translatePlaceITree Ω p ρ) (fun | .inl a => .ret a | _ => ITree.ub)
  | .proj p .right => fun ρ =>
    match readPlace? Ω .imm (.proj p .right) with
    | some v =>
      match v.stripLoans with
      | .sym σ _ | .symB σ _ =>
        match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub
      | _ => ITree.bind (translatePlaceITree Ω p ρ) (fun | .inr b => .ret b | _ => ITree.ub)
    | none => ITree.bind (translatePlaceITree Ω p ρ) (fun | .inr b => .ret b | _ => ITree.ub)

/-- Build the updated `DataVal` reader for the root variable of `p` when assigning `m_v` to `p`. -/
def translatePlaceUpdateITree {E : Effect} (Ω : State) :
    Place → (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) →
      (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal)
  | .var _ _, m_v => m_v
  | .deref p, m_v => translatePlaceUpdateITree Ω p m_v
  | .proj p .fst, m_v =>
    translatePlaceUpdateITree Ω p (fun ρ =>
      ITree.bind (m_v ρ) fun v_new =>
        ITree.bind (translatePlaceITree Ω p ρ) fun
          | .pair _ b => .ret (.pair v_new b)
          | _ => ITree.ub)
  | .proj p .snd, m_v =>
    translatePlaceUpdateITree Ω p (fun ρ =>
      ITree.bind (m_v ρ) fun v_new =>
        ITree.bind (translatePlaceITree Ω p ρ) fun
          | .pair a _ => .ret (.pair a v_new)
          | _ => ITree.ub)
  | .proj p .left, m_v =>
    translatePlaceUpdateITree Ω p (fun ρ =>
      ITree.bind (m_v ρ) fun dv => .ret (.inl dv))
  | .proj p .right, m_v =>
    translatePlaceUpdateITree Ω p (fun ρ =>
      ITree.bind (m_v ρ) fun dv => .ret (.inr dv))

/-- Translate an operand `op` to a `SemEnv E` computation returning a `DataVal`. -/
def translateOperandITree {E : Effect} (Ω : State) :
    Operand → SemEnv E → ITree (BaseE ⊕ₑ E) DataVal
  | .move p => translatePlaceITree Ω p
  | .copy p => translatePlaceITree Ω p
  | .lit l => fun _ => .ret (.lit (evalLitData l))
  | .left op _ => fun ρ => ITree.bind (translateOperandITree Ω op ρ) fun dv => .ret (.inl dv)
  | .right op _ => fun ρ => ITree.bind (translateOperandITree Ω op ρ) fun dv => .ret (.inr dv)
  | .pair op₀ op₁ => fun ρ =>
    ITree.bind (translateOperandITree Ω op₀ ρ) fun dv₀ =>
      ITree.bind (translateOperandITree Ω op₁ ρ) fun dv₁ =>
        .ret (.pair dv₀ dv₁)

/-- Translate an assignable rvalue `rv` to a `SemEnv E` computation returning a `DataVal`,
    emitting `ITree.ub` when pure operator evaluation returns `none`. -/
def translateRvalITree {E : Effect} (Ω : State) :
    Rval → SemEnv E → ITree (BaseE ⊕ₑ E) DataVal
  | .op op => translateOperandITree Ω op
  | .unop uop op => fun ρ =>
    ITree.bind (translateOperandITree Ω op ρ) fun dv =>
      match evalUnOpData (translateUnOpI uop) dv with
      | some dv' => .ret dv'
      | none => ITree.ub
  | .binop bop op₀ op₁ => fun ρ =>
    ITree.bind (translateOperandITree Ω op₀ ρ) fun dv₀ =>
      ITree.bind (translateOperandITree Ω op₁ ρ) fun dv₁ =>
        match evalBinOpData (translateBinOpI bop) dv₀ dv₁ with
        | some dv' => .ret dv'
        | none => ITree.ub
  | .mutBorrow p => translatePlaceITree Ω p
  | .sharedBorrow p => translatePlaceITree Ω p
  | .reservedBorrow p => translatePlaceITree Ω p
  | .rawPtr p => translatePlaceITree Ω p

/-- Continuation transformer for `ReorgITreeM.endMutBorrow` (0 `.later`s). -/
def applyReorgEndMutITree {E : Effect} {R : Type} (Ω : State) (h_loan h_borrow : Hole)
    (k : ContITree E R) : ContITree E R :=
  match holeToITreeState Ω h_borrow with
  | none => k
  | some m_v =>
    match h_loan.root with
    | .abs absId _ =>
      match Ω.findAbs? absId, Ω.lookup h_loan, Ω.lookup h_borrow with
      | some A, some (.loanMut ℓ τ), some (.borrowMut _ v) =>
        match Ω.update h_borrow (.bot (.refMut 0 v.ty)) with
        | some Ω₁ =>
          match Ω₁.update h_loan v with
          | some Ω' =>
            match Ω'.findAbs? absId with
            | some A' =>
              fun ρ =>
                match ρ.getBack absId with
                | some backA =>
                  ITree.bind (m_v ρ) fun dv_v =>
                    let back' : BackClosure E := fun remVals =>
                      let remTable := A'.inSlotData.zip remVals
                      let fullTable := ((SlotKey.loan ℓ, eraseTyData τ), dv_v) :: remTable
                      let fullArgs := A.inSlotData.map (lookupSlotDataVal fullTable)
                      backA (fullArgs ++ remVals.drop A'.inSlotData.length)
                    k (ρ.setBack absId back')
                | none => ITree.ub
            | none => k
          | none => k
        | none => k
      | _, _, _ => k
    | _ =>
      match holeUpdateITree h_loan m_v with
      | some (id_root, m_upd) =>
        fun ρ => ITree.bind (m_upd ρ) fun dv_upd => k (ρ.setVar (identKey id_root) dv_upd)
      | none => k

/-- Continuation transformer for `ReorgITreeM.endSharedLoan` (no-op on ITree continuations). -/
def applyReorgEndShrLoanITree {E : Effect} {R : Type} (_ : State) (_ : Hole)
    (k : ContITree E R) : ContITree E R := k

/-- Continuation transformer for `ReorgITreeM.expandPair` (`σ ↦ (σ₀, σ₁)` at hole `h`). -/
def applyReorgExpandPairITree {E : Effect} {R : Type} (Ω : State) (h : Hole)
    (σ₀ σ₁ : SymId) (k : ContITree E R) : ContITree E R :=
  let m_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal :=
    (holeToITreeState Ω h).getD (fun _ => .ret (.lit .unit))
  fun ρ =>
    ITree.bind (m_h ρ) fun
      | .pair dv₀ dv₁ => k ((ρ.setVar (.sym σ₀) dv₀).setVar (.sym σ₁) dv₁)
      | _ => ITree.ub

/-- Relational helper binding `.anon u` for each released `.borrowShr ℓ τ` in `shrPairs`. -/
inductive BindShrReleasesITree {E : Effect} {R : Type} (Ω_rem : State) :
    List (Unnamed × Loan × Ty) → ContITree E R → ContITree E R → Prop where
  | nil (k : ContITree E R) :
      BindShrReleasesITree Ω_rem [] k k
  | cons {u : Unnamed} {ℓ : Loan} {τ : Ty} {rest : List (Unnamed × Loan × Ty)}
      {k k_rest : ContITree E R} {m_shr : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (he : TranslateValITree Ω_rem (.borrowShr ℓ τ) m_shr)
      (hrest : BindShrReleasesITree Ω_rem rest k k_rest) :
      BindShrReleasesITree Ω_rem ((u, ℓ, τ) :: rest) k
        (fun ρ => ITree.bind (m_shr ρ) fun dv => k_rest (ρ.setVar (.anon u) dv))

/-- Bind each released mutable-borrow pair `(u, σ, τ)` at index `j` to `outVals[j]?.getD (defaultDataVal τ)`. -/
def bindEndAbsPairs {E : Effect} (outVals : List DataVal) :
    List (Unnamed × SymId × Ty) → Nat → SemEnv E → SemEnv E
  | [], _, ρ => ρ
  | (u, σ, τ) :: rest, j, ρ =>
    let dv := outVals[j]?.getD (defaultDataVal τ)
    bindEndAbsPairs outVals rest (j + 1) ((ρ.setVar (.sym σ) dv).setVar (.anon u) dv)

/-- Data describing how releasing a `projBorrows` slot of an ending abstraction feeds the matching
    `projLoans` input slot of an ancestor abstraction `ancId`. -/
structure ProjReleaseLink where
  ancId : AbsId
  inSlotsBefore : List (SlotKey × DataTy)
  inSlotsAfter : List (SlotKey × DataTy)
  ancSlot : SlotKey
  dty : DataTy
  childSlot : SlotKey
  deriving DecidableEq, Repr

/-- Step 2 of `endAbstraction`: release all `projBorrows` entries in `A.projs`,
    updating unique ancestor abstractions and recording `ProjReleaseLink`s for give-back threading. -/
inductive ReleaseAbsProjsI :
    State → List AbsProj → State → List ProjReleaseLink → Prop where
  | nil (Ω : State) :
      ReleaseAbsProjsI Ω [] Ω []
  | projBorrows {Ω Ω' : State} {σ : SymId} {τ τ' : Ty} {R R' : List RegionVar}
      {ps : List AbsProj} {ancId : AbsId}
      {A_anc : RegionAbs} {pre suf : List AbsProj} {dty : DataTy}
      {links : List ProjReleaseLink}
      (hanc : Ω.findAbs? ancId = some A_anc)
      (huniq : Ω.UniqueAbsAt ancId := by first | trivial | decide)
      (hprojs : A_anc.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
      (huniqSlot : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ ∧ p.regions = R'))
      (huniqLender : ∀ B ∈ Ω.abs, B.absId ≠ ancId → ∀ p ∈ B.projs,
        ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ ∧ p.regions = R'))
      (hmask : projMaskMatch τ R τ' R' = Bool.true)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide)
      (hdtyChild : giveBackDataTy? R τ = some dty)
      (hdtyAnc : giveBackDataTy? R' τ' = some dty)
      (hrest : ReleaseAbsProjsI (Ω.updateAbsProjs ancId (pre ++ suf)) ps Ω' links) :
      ReleaseAbsProjsI Ω (.projBorrows σ τ R :: ps) Ω'
        ({ ancId := ancId
           inSlotsBefore := A_anc.inSlotData
           inSlotsAfter := ({ A_anc with projs := pre ++ suf }).inSlotData
           ancSlot := .symProj σ R'
           dty := dty
           childSlot := .symProj σ R } :: links)
  | projBorrowsEmpty {Ω Ω' : State} {σ : SymId} {τ τ' : Ty} {R R' : List RegionVar}
      {ps : List AbsProj} {ancId : AbsId}
      {A_anc : RegionAbs} {pre suf : List AbsProj} {links : List ProjReleaseLink}
      (hanc : Ω.findAbs? ancId = some A_anc)
      (huniq : Ω.UniqueAbsAt ancId := by first | trivial | decide)
      (hprojs : A_anc.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
      (huniqSlot : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ ∧ p.regions = R'))
      (huniqLender : ∀ B ∈ Ω.abs, B.absId ≠ ancId → ∀ p ∈ B.projs,
        ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ ∧ p.regions = R'))
      (hmask : projMaskMatch τ R τ' R' = Bool.true)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide)
      (hdtyChild : giveBackDataTy? R τ = none)
      (hdtyAnc : giveBackDataTy? R' τ' = none)
      (hrest : ReleaseAbsProjsI (Ω.updateAbsProjs ancId (pre ++ suf)) ps Ω' links) :
      ReleaseAbsProjsI Ω (.projBorrows σ τ R :: ps) Ω' links

/-- Wrap an ancestor `BackClosure E` by fixing one released `projLoans` input slot `link.ancSlot`
    to `dv_child`. -/
def wrapBackSlot {E : Effect} (link : ProjReleaseLink) (dv_child : DataVal)
    (backAnc : BackClosure E) : BackClosure E :=
  fun remVals =>
    let remTable := link.inSlotsAfter.zip remVals
    let fullTable := ((link.ancSlot, link.dty), dv_child) :: remTable
    let fullArgs := link.inSlotsBefore.map (lookupSlotDataVal fullTable)
    backAnc (fullArgs ++ remVals.drop link.inSlotsAfter.length)

/-- Thread `ProjReleaseLink` outputs from `outTable` of the ended abstraction into each ancestor
    abstraction's `BackClosure E`. -/
def applyProjLinksITree {E : Effect} (outTable : List ((SlotKey × DataTy) × DataVal)) :
    List ProjReleaseLink → SemEnv E → Option (SemEnv E)
  | [], ρ => some ρ
  | link :: rest, ρ =>
    match ρ.getBack link.ancId with
    | some backAnc =>
      let dv_child := lookupSlotDataVal outTable (link.childSlot, link.dty)
      applyProjLinksITree outTable rest
        (ρ.setBack link.ancId (wrapBackSlot link dv_child backAnc))
    | none => none

/-- Continuation transformer for `ReorgITreeM.endAbstraction` (0 `.later`s):
    calls `backA []`, binds `.sym σ` and `.anon u` to `outVals[j]?.getD (defaultDataVal τ)`,
    and threads any `ProjReleaseLink`s into ancestor abstractions around `k_shr`. -/
def applyReorgEndAbsITree {E : Effect} {R : Type} (A : RegionAbs)
    (links : List ProjReleaseLink) (pairs : List (Unnamed × SymId × Ty))
    (k_shr : ContITree E R) : ContITree E R :=
  fun ρ =>
    match ρ.getBack A.absId with
    | some backA =>
      ITree.bind (backA []) fun outVals =>
        let ρ₁ := bindEndAbsPairs outVals pairs 0 ρ
        match applyProjLinksITree (A.outSlotData.zip outVals) links ρ₁ with
        | some ρ₂ => k_shr ρ₂
        | none => ITree.ub
    | none => ITree.ub

/-! ### Stage 1b Nested `endAbstractionNested` and `splitPendingMutBorrow` Helpers -/

/-- Rewrite `.pendingProjLoans ℓ τ R` to `.projLoans σ_new τ R` on `AbsProj`. -/
def AbsProj.resolvePendingLoan (ℓ : Loan) (σ_new : SymId) : AbsProj → AbsProj
  | .pendingProjLoans ℓ' τ R =>
    if ℓ' == ℓ then .projLoans σ_new τ R else .pendingProjLoans ℓ' τ R
  | p => p

/-- Rewrite `.pendingProjLoans ℓ τ R` to `.projLoans σ_new τ R` across all abstractions of `Ω`. -/
def State.resolvePendingLoanProjs (Ω : State) (ℓ : Loan) (σ_new : SymId) : State :=
  { Ω with abs := Ω.abs.map fun B => { B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) } }

/-- Releasing abstraction values including Stage 1b nested borrows `.borrowMut ℓ (.ignored τ_in)`
    (`τ_in.hasBorrows ∧ τ_in.nestedMutShapeOk`): emits `.borrowMut ℓ (.symB σ_new τ_in)` into `.unnamed u`
    and resolves matching `.pendingProjLoans ℓ τ_in R` to `.projLoans σ_new τ_in R` in `Ω`. -/
inductive ReleaseAbsValsNestedI (projs : List AbsProj) :
    State → List Val → State →
    List (Unnamed × SymId × Ty) →
    List (Unnamed × Loan × SymId × Ty) →
    List (Unnamed × Loan × Ty) → Prop where
  | nil (Ω : State) :
      ReleaseAbsValsNestedI projs Ω [] Ω [] [] []
  | plain {Ω Ω' : State} {v : Val} {vs : List Val}
      {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
      {shrPairs : List (Unnamed × Loan × Ty)}
      (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hrest : ReleaseAbsValsNestedI projs Ω vs Ω' pairs nestedPairs shrPairs) :
      ReleaseAbsValsNestedI projs Ω (v :: vs) Ω' pairs nestedPairs shrPairs
  | sharedBorrow {Ω Ω' : State} {ℓ : Loan} {τ : Ty} {vs : List Val} {u : Unnamed}
      {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
      {shrPairs : List (Unnamed × Loan × Ty)}
      (hfresh : Ω (.unnamed u) = none)
      (hrest : ReleaseAbsValsNestedI projs (Ω.set (.unnamed u) (.borrowShr ℓ τ)) vs Ω'
        pairs nestedPairs shrPairs) :
      ReleaseAbsValsNestedI projs Ω (.borrowShr ℓ τ :: vs) Ω'
        pairs nestedPairs ((u, ℓ, τ) :: shrPairs)
  | mutBorrow {Ω Ω' : State} {ℓ : Loan} {v' : Val} {vs : List Val} {u : Unnamed} {σ : SymId} {τ : Ty}
      {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
      {shrPairs : List (Unnamed × Loan × Ty)}
      (hfreshAnon : Ω (.unnamed u) = none) (hfreshSym : Ω.FreshSym σ)
      (hrest : ReleaseAbsValsNestedI projs (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))) vs Ω'
        pairs nestedPairs shrPairs)
      (hsize : v'.sizeof = τ.sizeof := by rfl) (hty : v'.ty = τ := by first | rfl | assumption)
      (hv' : v'.isPlainOrIgnored = Bool.true := by rfl)
      (hnonNested : (τ.hasBorrows && τ.nestedMutShapeOk) = Bool.false := by rfl) :
      ReleaseAbsValsNestedI projs Ω (.borrowMut ℓ v' :: vs) Ω'
        ((u, σ, τ) :: pairs) nestedPairs shrPairs
  | mutBorrowPending {Ω Ω' : State} {ℓ : Loan} {u : Unnamed} {σ_new : SymId} {τ_in : Ty}
      {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
      {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
      {shrPairs : List (Unnamed × Loan × Ty)}
      (hbor : τ_in.hasBorrows = Bool.true) (hshape : τ_in.nestedMutShapeOk = Bool.true)
      (hfreshAnon : Ω (.unnamed u) = none) (hfreshSym : Ω.FreshSym σ_new)
      (hrest : ReleaseAbsValsNestedI projs
        ((Ω.set (.unnamed u) (.borrowMut ℓ (.symB σ_new τ_in))).resolvePendingLoanProjs ℓ σ_new)
        vs Ω' pairs nestedPairs shrPairs)
      (hnotInProjs : (projs.any fun p => p.symId == σ_new) = Bool.false := by decide)
      (hnoRefInRef : τ_in.noRefInRef = Bool.true := by decide) :
      ReleaseAbsValsNestedI projs Ω (.borrowMut ℓ (.ignored τ_in) :: vs) Ω'
        ((u, σ_new, τ_in) :: pairs) ((u, ℓ, σ_new, τ_in) :: nestedPairs) shrPairs

/-- Rewire `pipe_ρ`'s `BackClosure` when `.pendingProjLoans ℓ τ R` resolves to `.projLoans σ_new τ R`. -/
def wrapBackResolvePendingLoan {E : Effect} (ℓ : Loan) (σ_new : SymId)
    (A_old : RegionAbs) (edgeChildTys : AbsId → AbsId → List DataTy) (backB : BackClosure E) :
    BackClosure E :=
  let A_new : RegionAbs := { A_old with projs := A_old.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) }
  fun remVals =>
    let newTable := (A_new.allInSlotData edgeChildTys).zip remVals
    let remapTable := A_old.projs.filterMap fun
      | .pendingProjLoans ℓ' τ R =>
        if ℓ' == ℓ then
          (giveBackDataTy? R τ).map fun dty =>
            ((SlotKey.pending ℓ R, dty), lookupSlotDataVal newTable (.symProj σ_new R, dty))
        else none
      | _ => none
    backB ((A_old.allInSlotData edgeChildTys).map (lookupSlotDataVal (remapTable ++ newTable)))

/-- Apply `wrapBackResolvePendingLoan` across every `(u, ℓ, σ_new, τ_in)` in `nestedPairs`
    and every abstraction containing `.pendingProjLoans ℓ`. -/
def applyPendingLoanWrapsITree {E : Effect} (edgeChildTys : AbsId → AbsId → List DataTy)
    (absList : List RegionAbs) :
    List (Unnamed × Loan × SymId × Ty) → SemEnv E → SemEnv E
  | [], ρ => ρ
  | (_, ℓ, σ_new, _) :: rest, ρ =>
    let ρ' := absList.foldl (fun acc B =>
      if B.projs.any (fun p => p.isPendingProjLoans && p.containsLoan ℓ) then
        match acc.getBack B.absId with
        | some backB =>
          acc.setBack B.absId (wrapBackResolvePendingLoan ℓ σ_new B edgeChildTys backB)
        | none => acc
      else acc) ρ
    applyPendingLoanWrapsITree edgeChildTys
      (absList.map fun B => { B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) })
      rest ρ'

/-- Partition `vals` according to the lengths of each edge's `DataTy` schema in `edgeOutTys`. -/
def sliceEdgeVals : List (AbsId × List DataTy) → List DataVal → List (AbsId × List DataVal)
  | [], _ => []
  | (cid, tys) :: rest, vals =>
    (cid, vals.take tys.length) :: sliceEdgeVals rest (vals.drop tys.length)

/-- Partially apply `edgeSlices C.absId` at `SlotKey.childOut prodId C.absId idx` across every
    `C ∈ absList` whose `waitsOn` contains `prodId`. -/
def applyChildOutsITree {E : Effect} (prodId : AbsId) (edgeSlices : AbsId → List DataVal)
    (edgeChildTys : AbsId → AbsId → List DataTy) : List RegionAbs → SemEnv E → SemEnv E
  | [], ρ => ρ
  | C :: rest, ρ =>
    let ρ' :=
      if C.waitsOn.contains prodId then
        let C_after : RegionAbs := C.removeWaitsOn prodId
        match ρ.getBack C.absId with
        | some backC =>
          ρ.setBack C.absId
            (BackClosure.partialApplyChildOut prodId C.absId (edgeSlices C.absId)
              (C.allInSlotData edgeChildTys) (C_after.allInSlotData edgeChildTys) backC)
        | none => ρ
      else ρ
    applyChildOutsITree prodId edgeSlices edgeChildTys rest ρ'

/-- Stage 1b nested-abstraction `wrapBackSlot` operating on `allInSlotData edgeChildTys`
    (preserving `pendingProjLoansData ++ childOutSlotData edgeChildTys` after `applyPendingLoanWrapsITree`). -/
def wrapBackSlotNested {E : Effect} (extraSlots : List (SlotKey × DataTy))
    (link : ProjReleaseLink) (dv_child : DataVal)
    (backAnc : BackClosure E) : BackClosure E :=
  fun remVals =>
    let remTable := (link.inSlotsAfter ++ extraSlots).zip remVals
    let fullTable := ((link.ancSlot, link.dty), dv_child) :: remTable
    let fullArgs := (link.inSlotsBefore ++ extraSlots).map (lookupSlotDataVal fullTable)
    backAnc fullArgs

/-- Stage 1b nested-abstraction `applyProjLinksITree` threading `ProjReleaseLink` outputs
    across ancestors that may have `pendingProjLoans` or `waitsOn ≠ []`. -/
def applyProjLinksNestedITree {E : Effect} (edgeChildTys : AbsId → AbsId → List DataTy)
    (absList : List RegionAbs) (outTable : List ((SlotKey × DataTy) × DataVal)) :
    List ProjReleaseLink → SemEnv E → Option (SemEnv E)
  | [], ρ => some ρ
  | link :: rest, ρ =>
    match ρ.getBack link.ancId with
    | some backAnc =>
      let dv_child := lookupSlotDataVal outTable (link.childSlot, link.dty)
      let extraSlots :=
        match absList.find? (fun B => B.absId == link.ancId) with
        | some B => B.pendingProjLoansData ++ B.childOutSlotData edgeChildTys
        | none => []
      applyProjLinksNestedITree edgeChildTys absList outTable rest
        (ρ.setBack link.ancId (wrapBackSlotNested extraSlots link dv_child backAnc))
    | none => none

/-- Continuation transformer for `ReorgITreeM.endAbstractionNested` (0 `.later`s):
    resolves pending loan wraps against `absPreResolve`, applies Stage 1b nested proj links
    over `allInSlotData edgeChildTys`, and then partially applies `childVals` onto waiting parents. -/
def applyReorgEndAbsNestedITree {E : Effect} {R : Type} (A : RegionAbs)
    (absPreResolve : List RegionAbs) (Ω_rem_afterProjs : State) (links : List ProjReleaseLink)
    (pairs : List (Unnamed × SymId × Ty))
    (nestedPairs : List (Unnamed × Loan × SymId × Ty))
    (k_shr : ContITree E R) : ContITree E R :=
  let edgeChildTys : AbsId → AbsId → List DataTy := fun pid cid =>
    if pid == A.absId then A.edgeOutTysFor cid else Ω_rem_afterProjs.edgeChildTysOf pid cid
  fun ρ =>
    match ρ.getBack A.absId with
    | some backA =>
      ITree.bind (backA []) fun allOuts =>
        let outVals := allOuts.take A.allOutSlotData.length
        let childVals := allOuts.drop A.allOutSlotData.length
        let slices := sliceEdgeVals A.edgeOutTys childVals
        let edgeSlices : AbsId → List DataVal := fun cid =>
          (slices.find? (fun p => p.1 == cid)).elim [] Prod.snd
        let ρ₁ := bindEndAbsPairs outVals pairs 0 ρ
        let ρ₂ := applyPendingLoanWrapsITree edgeChildTys absPreResolve nestedPairs ρ₁
        match applyProjLinksNestedITree edgeChildTys Ω_rem_afterProjs.abs (A.allOutSlotData.zip outVals) links ρ₂ with
        | some ρ₃ =>
          let ρ₄ := applyChildOutsITree A.absId edgeSlices edgeChildTys Ω_rem_afterProjs.abs ρ₃
          k_shr ρ₄
        | none => ITree.ub
    | none => ITree.ub

/-- Structural well-formedness predicate for `v_gb` at type `τ` under split region set `R`:
    permits plain values, `.loanMut` at `!hasBorrows` or nested `&^ρ' mut τ_in` (`ρ' ∈ R`),
    `.borrowMut` at `R.contains ρ'` with plain payload, `.borrowShr` at `R.contains ρ'`,
    `.symB` when `containsAnyRegion R ∨ !hasShrBorrows`, `.pair`, and `.left`/`.right`. -/
def SplitPendingArgOK (R : List RegionVar) : Val → Ty → Bool
  | .lit (.bool _), .bool => Bool.true
  | .lit (.int _), .int => Bool.true
  | .lit .unit, .unit => Bool.true
  | .rawPtr _ _ _, .rawPtr _ => Bool.true
  | .sym _ τ_s, τ' => (τ_s == τ') && (τ_s.hasBorrows == Bool.false)
  | .loanMut _ τ_r, τ' =>
      (τ_r == τ') &&
      (τ_r.hasBorrows == Bool.false ||
        match τ' with
        | .refMut ρ' _ => R.contains ρ' && τ_r.hasBorrows && τ_r.flatMut && τ_r.noRefInRef
        | _ => Bool.false)
  | .borrowMut _ w, .refMut ρ' τ' =>
      R.contains ρ' && (τ'.hasBorrows == Bool.false) &&
        SplitPendingArgOK R w τ'
  | .borrowShr _ τ_v, .ref ρ' τ' =>
      R.contains ρ' && decide (EqUpToRegions τ_v τ') && !τ'.hasTopRef && τ'.flatMut && τ'.noRawPtrRegions
  | .symB _ τ_s, τ' =>
      (τ_s == τ') && (τ_s.containsAnyRegion R || !τ_s.hasShrBorrows)
  | .left w τ₁_v, .sum τ₀ τ₁ =>
      (τ₁_v.sizeof == τ₁.sizeof) && SplitPendingArgOK R w τ₀
  | .right w τ₀_v, .sum τ₀ τ₁ =>
      (τ₀_v.sizeof == τ₀.sizeof) && SplitPendingArgOK R w τ₁
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
      SplitPendingArgOK R v₀ τ₀ && SplitPendingArgOK R v₁ τ₁
  | _, _ => Bool.false

/-- Whether type `τ` contains NO syntactic `.ref ρ _` node with `ρ ∈ R`
    (stopping at `.adt` and `.unsafeCell` boundaries). -/
def noShrRefIn (R : List RegionVar) : Ty → Bool
  | .ref ρ τ => !R.contains ρ && noShrRefIn R τ
  | .refMut _ τ => noShrRefIn R τ
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => noShrRefIn R τ₀ && noShrRefIn R τ₁
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ | .adt _ => Bool.true

/-- Whether type `τ` has NO shared-borrow projection obligations onto regions `R`
    (no syntactic `.ref ρ _` with `ρ ∈ R` and no top-level `.adt s` with shared-kind region args in `R`). -/
def noShrProjIn (R : List RegionVar) : Ty → Bool
  | .ref ρ τ => !R.contains ρ && noShrRefIn R τ
  | .refMut _ τ => noShrRefIn R τ
  | .adt s =>
    (List.range s.regionArgs.length).all fun idx =>
      match s.regionArgs[idx]?, s.regionBackModels[idx]? with
      | some ρ, some none => !R.contains ρ
      | _, _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => noShrProjIn R τ₀ && noShrProjIn R τ₁
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ => Bool.true

/-- Whether `v` contains no concrete `.borrowShr` and every `.symB σ τ_s` leaf in `v`
    that intersects `R` also satisfies `noShrProjIn R τ_s` (so `pipe_vals`/`pipe_projs`
    incur no linear shared-borrow / `symRawShrTok` obligation in `A_pipe`'s pure-shared conjunct). -/
def noShrPipeSymB (R : List RegionVar) : Val → Bool
  | .symB _ τ_s => !τ_s.containsAnyRegion R || noShrProjIn R τ_s
  | .borrowShr _ _ => Bool.false
  | .left w _ | .right w _ | .borrowMut _ w | .loanShr _ w => noShrPipeSymB R w
  | .pair v₀ v₁ => noShrPipeSymB R v₀ && noShrPipeSymB R v₁
  | .lit _ | .rawPtr _ _ _ | .bot _ | .sym _ _ | .loanMut _ _
  | .borrowRes _ _ | .ignored _ => Bool.true

/-- Split a nested give-back value `v : τ` with respect to inner regions `R` into
    `(v_outer, pipe_vals, pipe_projs)` where `v_outer` keeps outer loans/structure for
    `abs_ρ'` and `(pipe_vals, pipe_projs)` resolve `pendingProjBorrows` in `pipe_ρ`. -/
def splitPendingByTy (R : List RegionVar) : Val → Ty → Val × List Val × List AbsProj
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
    let (o₀, vs₀, ps₀) := splitPendingByTy R v₀ τ₀
    let (o₁, vs₁, ps₁) := splitPendingByTy R v₁ τ₁
    (.pair o₀ o₁, vs₀ ++ vs₁, ps₀ ++ ps₁)
  | .left v₀ _, .sum τ₀ τ₁ =>
    let (o₀, vs₀, ps₀) := splitPendingByTy R v₀ τ₀
    (.left o₀ τ₁, vs₀, ps₀)
  | .right v₁ _, .sum τ₀ τ₁ =>
    let (o₁, vs₁, ps₁) := splitPendingByTy R v₁ τ₁
    (.right o₁ τ₀, vs₁, ps₁)
  | .borrowMut ℓ w, .refMut ρ' τ' =>
    if R.contains ρ' then
      let (wo, _, _) := splitPendingByTy R w τ'
      (wo, [.borrowMut ℓ (.ignored τ')], [])
    else
      let (wo, ws, ps) := splitPendingByTy R w τ'
      (.borrowMut ℓ wo, ws, ps)
  | .borrowShr ℓ τ_v, .ref ρ' τ' =>
    if R.contains ρ' then (.ignored (.ref ρ' τ'), [.borrowShr ℓ τ_v], [])
    else (.borrowShr ℓ τ_v, [], [])
  | .loanMut ℓ τ', .refMut ρ' _ =>
    if R.contains ρ' && τ'.containsAnyRegion R then
      (.loanMut ℓ τ', [], [.pendingProjBorrows ℓ τ' R])
    else (.loanMut ℓ τ', [], [])
  | .symB σ _, τ =>
    if τ.containsAnyRegion R then (.ignored τ, [], [.projBorrows σ τ R])
    else (.symB σ τ, [], [])
  | v, _ => (v, [], [])

/-- Distribute `dv` previously emitted for `SlotKey.pending ℓ R` onto the resolved
    `pipe_vals` / `pipe_projs` output slots produced by `splitPendingByTy R v τ`. -/
def pipeResolvedOutTable (R : List RegionVar) (dv : DataVal) :
    Val → Ty → List ((SlotKey × DataTy) × DataVal)
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
    match splitRegGBsPair R τ₀ τ₁ dv with
    | (some dv₀, some dv₁) =>
      pipeResolvedOutTable R dv₀ v₀ τ₀ ++ pipeResolvedOutTable R dv₁ v₁ τ₁
    | (some dv₀, none) => pipeResolvedOutTable R dv₀ v₀ τ₀
    | (none, some dv₁) => pipeResolvedOutTable R dv₁ v₁ τ₁
    | (none, none) => []
  | .left v₀ _, .sum τ₀ τ₁ =>
    match splitRegGBsLeft R τ₀ τ₁ dv with
    | some dv₀ => pipeResolvedOutTable R dv₀ v₀ τ₀
    | none => []
  | .right v₁ _, .sum τ₀ τ₁ =>
    match splitRegGBsRight R τ₀ τ₁ dv with
    | some dv₁ => pipeResolvedOutTable R dv₁ v₁ τ₁
    | none => []
  | .borrowMut ℓ _, .refMut ρ' τ' =>
    if R.contains ρ' then [((.loan ℓ, eraseTyData τ'), dv)] else []
  | .loanMut ℓ τ', .refMut ρ' _ =>
    if R.contains ρ' then
      match giveBackDataTy? R τ' with
      | some dty => [((.pending ℓ R, dty), dv)]
      | none => []
    else []
  | .symB σ _, τ =>
    if τ.containsAnyRegion R then
      match giveBackDataTy? R τ with
      | some dty => [((.symProj σ R, dty), dv)]
      | none => []
    else []
  | _, _ => []

/-- Populate any outer `.loanMut` leaves preserved in `v_outer` (e.g. `loanMut ℓ_r` in `get`)
    from `remTable`, falling back to `dv_v` for immediate non-loan subtrees. -/
def outerMergeLoansVal (remTable : List ((SlotKey × DataTy) × DataVal)) :
    Val → DataVal → DataVal
  | .loanMut ℓ_r τ_r, _ => lookupSlotDataVal remTable (.loan ℓ_r, eraseTyData τ_r)
  | .pair a b, .pair da db =>
    .pair (outerMergeLoansVal remTable a da) (outerMergeLoansVal remTable b db)
  | .left a _, .inl da => .inl (outerMergeLoansVal remTable a da)
  | .right b _, .inr db => .inr (outerMergeLoansVal remTable b db)
  | .borrowMut _ w, dv => outerMergeLoansVal remTable w dv
  | _, dv => dv

/-- Continuation transformer for `ReorgITreeM.splitPendingMutBorrow` (0 `.later`s). -/
def applyReorgSplitPendingMutITree {E : Effect} {R_eff : Type}
    (Ω : State) (h_loan h_borrow : Hole) (pipeId : AbsId)
    (ℓ : Loan) (τ_in : Ty) (R_reg : List RegionVar)
    (pre_p suf_p : List AbsProj)
    (k : ContITree E R_eff) : ContITree E R_eff :=
  let edgeChildTys := Ω.edgeChildTysOf
  match holeToITreeState Ω h_borrow, h_loan.root, Ω.lookup h_borrow, Ω.findAbs? pipeId with
  | some m_v, .abs absId _, some (.borrowMut _ v_gb), some A_pipe =>
    let (v_outer, pipe_vals, pipe_projs) := splitPendingByTy R_reg v_gb τ_in
    match Ω.findAbs? absId, Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) with
    | some A_outer, some Ω₁ =>
      match Ω₁.update h_loan v_outer with
      | some Ω₂ =>
        match Ω₂.findAbs? absId with
        | some A_outer' =>
          let A_pipe' : RegionAbs :=
            { A_pipe with
              vals := A_pipe.vals ++ pipe_vals
              projs := pre_p ++ suf_p ++ pipe_projs
              noPureShr := A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb }
          fun ρ =>
            match ρ.getBack absId, ρ.getBack pipeId with
            | some backOuter, some backPipe =>
              ITree.bind (m_v ρ) fun dv_v =>
                let backOuter' : BackClosure E := fun remVals =>
                  let remTable := (A_outer'.allInSlotData edgeChildTys).zip remVals
                  let dv_loan := outerMergeLoansVal remTable v_outer dv_v
                  let fullTable := ((SlotKey.loan ℓ, eraseTyData τ_in), dv_loan) :: remTable
                  let fullArgs := (A_outer.allInSlotData edgeChildTys).map (lookupSlotDataVal fullTable)
                  backOuter (fullArgs ++ remVals.drop (A_outer'.allInSlotData edgeChildTys).length)
                let backPipe' : BackClosure E := fun pipeInVals =>
                  ITree.bind (backPipe pipeInVals) fun pipeOutVals =>
                    let oldOutTable := A_pipe.allOutSlotData.zip pipeOutVals
                    let dv_pending := match giveBackDataTy? R_reg τ_in with
                      | some dty => lookupSlotDataVal oldOutTable (.pending ℓ R_reg, dty)
                      | none => .lit .unit
                    let extraOut := pipeResolvedOutTable R_reg dv_pending v_gb τ_in
                    .ret (A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) ++
                      pipeOutVals.drop A_pipe.allOutSlotData.length)
                k ((ρ.setBack absId backOuter').setBack pipeId backPipe')
            | _, _ => ITree.ub
        | none => k
      | none => k
    | _, _ => k
  | _, _, _, _ => k

/-- Target `pipe_ρ` entry for multi-inner `splitPendingMutBorrowMulti`. -/
structure SplitPendingTarget where
  pipeId : AbsId
  R_reg : List RegionVar
  pre_p : List AbsProj
  suf_p : List AbsProj
  deriving DecidableEq, Repr

/-- Whether type `τ` contains no `.adt s` with a shared-kind region argument in `R`. -/
def noShrAdtIn (R : List RegionVar) : Ty → Bool
  | .adt s =>
    (List.range s.regionArgs.length).all fun idx =>
      match s.regionArgs[idx]?, s.regionBackModels[idx]? with
      | some ρ, some none => !R.contains ρ
      | _, _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => noShrAdtIn R τ₀ && noShrAdtIn R τ₁
  | .ref _ τ | .refMut _ τ => noShrAdtIn R τ
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ => Bool.true

/-- Stage 2b DAG structural well-formedness predicate for `v_gb` at type `τ` under split
    region set `R`: relaxes `flatMut → nestedMutShapeOk` for depth ≥ 3 nested mutable borrows. -/
def SplitPendingArgOKDag (R : List RegionVar) : Val → Ty → Bool
  | .lit (.bool _), .bool => Bool.true
  | .lit (.int _), .int => Bool.true
  | .lit .unit, .unit => Bool.true
  | .rawPtr _ _ _, .rawPtr _ => Bool.true
  | .sym _ τ_s, τ' => (τ_s == τ') && (τ_s.hasBorrows == Bool.false)
  | .loanMut _ τ_r, τ' =>
      (τ_r == τ') &&
      (τ_r.hasBorrows == Bool.false ||
        match τ' with
        | .refMut ρ' _ => R.contains ρ' && τ_r.hasBorrows && !τ_r.hasShrBorrows && τ_r.nestedMutShapeOk
        | _ => Bool.false)
  | .borrowMut _ w, .refMut ρ' τ' =>
      R.contains ρ' && τ'.nestedMutShapeOk && noShrAdtIn R τ' && SplitPendingArgOKDag R w τ'
  | .borrowShr _ τ_v, .ref ρ' τ' =>
      R.contains ρ' && decide (EqUpToRegions τ_v τ') && !τ'.hasTopRef && τ'.flatMut && τ'.noRawPtrRegions
  | .symB _ τ_s, τ' =>
      (τ_s == τ') && (τ_s.containsAnyRegion R || !τ_s.hasShrBorrows)
  | .left w τ₁_v, .sum τ₀ τ₁ =>
      (τ₁_v.sizeof == τ₁.sizeof) && SplitPendingArgOKDag R w τ₀
  | .right w τ₀_v, .sum τ₀ τ₁ =>
      (τ₀_v.sizeof == τ₀.sizeof) && SplitPendingArgOKDag R w τ₁
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
      SplitPendingArgOKDag R v₀ τ₀ && SplitPendingArgOKDag R v₁ τ₁
  | _, _ => Bool.false

/-- Ensures `t.R_reg` contains no nested inner region of an outer mutable borrow inside `v_gb`. -/
def SplitPendingTargetNoOverlap (R : List RegionVar) : Val → Ty → Bool
  | .borrowMut _ w, .refMut ρ' τ' =>
      !(R.contains ρ' && τ'.containsAnyRegion R) && SplitPendingTargetNoOverlap R w τ'
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
      SplitPendingTargetNoOverlap R v₀ τ₀ && SplitPendingTargetNoOverlap R v₁ τ₁
  | .left w _, .sum τ₀ _ => SplitPendingTargetNoOverlap R w τ₀
  | .right w _, .sum _ τ₁ => SplitPendingTargetNoOverlap R w τ₁
  | _, _ => Bool.true

/-- Collects borrow IDs of nested `.borrowMut ℓ w` nodes (`τ'.hasBorrows = true`) inside `v_gb`. -/
def nestedBorrowMutIds : Val → Ty → List Loan
  | .borrowMut ℓ w, .refMut _ τ' =>
      (if τ'.hasBorrows then [ℓ] else []) ++ nestedBorrowMutIds w τ'
  | .pair v₀ v₁, .pair τ₀ τ₁ => nestedBorrowMutIds v₀ τ₀ ++ nestedBorrowMutIds v₁ τ₁
  | .left w _, .sum τ₀ _ => nestedBorrowMutIds w τ₀
  | .right w _, .sum _ τ₁ => nestedBorrowMutIds w τ₁
  | _, _ => []

/-- Depth-unbounded DAG generalization of `splitPendingByTy`: recurses across `.borrowMut`
    and inspects `τ'.containsAnyRegion R` on nested `.loanMut` for depth ≥ 3 chains. -/
def splitPendingByTyDag (R : List RegionVar) : Val → Ty → Val × List Val × List AbsProj
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
    let (o₀, vs₀, ps₀) := splitPendingByTyDag R v₀ τ₀
    let (o₁, vs₁, ps₁) := splitPendingByTyDag R v₁ τ₁
    (.pair o₀ o₁, vs₀ ++ vs₁, ps₀ ++ ps₁)
  | .left v₀ _, .sum τ₀ τ₁ =>
    let (o₀, vs₀, ps₀) := splitPendingByTyDag R v₀ τ₀
    (.left o₀ τ₁, vs₀, ps₀)
  | .right v₁ _, .sum τ₀ τ₁ =>
    let (o₁, vs₁, ps₁) := splitPendingByTyDag R v₁ τ₁
    (.right o₁ τ₀, vs₁, ps₁)
  | .borrowMut ℓ w, .refMut ρ' τ' =>
    if R.contains ρ' then
      let (wo, ws, ps) := splitPendingByTyDag R w τ'
      (wo, [.borrowMut ℓ (.ignored τ')] ++ ws, ps)
    else
      let (wo, ws, ps) := splitPendingByTyDag R w τ'
      (.borrowMut ℓ wo, ws, ps)
  | .borrowShr ℓ τ_v, .ref ρ' τ' =>
    if R.contains ρ' then (.ignored (.ref ρ' τ'), [.borrowShr ℓ τ_v], [])
    else (.borrowShr ℓ τ_v, [], [])
  | .loanMut ℓ τ', .refMut _ _ =>
    if τ'.containsAnyRegion R then
      (.loanMut ℓ τ', [], [.pendingProjBorrows ℓ τ' R])
    else (.loanMut ℓ τ', [], [])
  | .symB σ _, τ =>
    if τ.containsAnyRegion R then (.ignored τ, [], [.projBorrows σ τ R])
    else (.symB σ τ, [], [])
  | v, _ => (v, [], [])

/-- DAG pair/sum `DataVal` give-back splitters using `giveBackDataTyDag?`. -/
def splitRegGBsPairDag (R : List RegionVar) (τ₀ τ₁ : Ty) (dv : DataVal) :
    Option DataVal × Option DataVal :=
  match giveBackDataTyDag? R τ₀, giveBackDataTyDag? R τ₁ with
  | some _, some _ =>
    match dv with
    | .pair dv₀ dv₁ => (some dv₀, some dv₁)
    | _ => (none, none)
  | some _, none => (some dv, none)
  | none, some _ => (none, some dv)
  | none, none => (none, none)

def splitRegGBsLeftDag (R : List RegionVar) (τ₀ _τ₁ : Ty) (dv : DataVal) : Option DataVal :=
  match giveBackDataTyDag? R τ₀ with
  | some _ =>
    match dv with
    | .inl dv₀ => some dv₀
    | _ => none
  | none => none

def splitRegGBsRightDag (R : List RegionVar) (_τ₀ τ₁ : Ty) (dv : DataVal) : Option DataVal :=
  match giveBackDataTyDag? R τ₁ with
  | some _ =>
    match dv with
    | .inr dv₁ => some dv₁
    | _ => none
  | none => none

/-- DAG generalization of `pipeResolvedOutTable` using `giveBackDataTyDag?` and
    recursing across non-matching outer `.borrowMut` for depth ≥ 3 chains. -/
def pipeResolvedOutTableDag (R : List RegionVar) (dv : DataVal) :
    Val → Ty → List ((SlotKey × DataTy) × DataVal)
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
    match splitRegGBsPairDag R τ₀ τ₁ dv with
    | (some dv₀, some dv₁) =>
      pipeResolvedOutTableDag R dv₀ v₀ τ₀ ++ pipeResolvedOutTableDag R dv₁ v₁ τ₁
    | (some dv₀, none) => pipeResolvedOutTableDag R dv₀ v₀ τ₀
    | (none, some dv₁) => pipeResolvedOutTableDag R dv₁ v₁ τ₁
    | (none, none) => []
  | .left v₀ _, .sum τ₀ τ₁ =>
    match splitRegGBsLeftDag R τ₀ τ₁ dv with
    | some dv₀ => pipeResolvedOutTableDag R dv₀ v₀ τ₀
    | none => []
  | .right v₁ _, .sum τ₀ τ₁ =>
    match splitRegGBsRightDag R τ₀ τ₁ dv with
    | some dv₁ => pipeResolvedOutTableDag R dv₁ v₁ τ₁
    | none => []
  | .borrowMut ℓ w, .refMut ρ' τ' =>
    if R.contains ρ' then [((.loan ℓ, eraseTyData τ'), dv)]
    else pipeResolvedOutTableDag R dv w τ'
  | .loanMut ℓ τ', .refMut _ _ =>
    if τ'.containsAnyRegion R then
      match giveBackDataTyDag? R τ' with
      | some dty => [((.pending ℓ R, dty), dv)]
      | none => []
    else []
  | .symB σ _, τ =>
    if τ.containsAnyRegion R then
      match giveBackDataTyDag? R τ with
      | some dty => [((.symProj σ R, dty), dv)]
      | none => []
    else []
  | _, _ => []

/-- Update every target `pipe_ρ` abstraction in `targets` simultaneously when resolving
    a multi-inner or depth-≥-3 `pendingProjBorrows ℓ τ_in`. -/
def updateAbsListMulti (Ω : State) (targets : List SplitPendingTarget)
    (v_gb : Val) (τ_in : Ty) : State :=
  { Ω with
    abs := Ω.abs.map fun A =>
      match targets.find? (fun t => t.pipeId == A.absId) with
      | some t =>
        let (_, pipe_vals, pipe_projs) := splitPendingByTyDag t.R_reg v_gb τ_in
        { A with
          vals := A.vals ++ pipe_vals
          projs := t.pre_p ++ t.suf_p ++ pipe_projs
          noPureShr := A.noPureShr || !noShrPipeSymB t.R_reg v_gb }
      | none => A }

/-- Continuation transformer for `ReorgITreeM.splitPendingMutBorrowMulti` (0 `.later`s). -/
def applyReorgSplitPendingMultiITree {E : Effect} {R_eff : Type}
    (Ω : State) (h_loan h_borrow : Hole)
    (ℓ : Loan) (τ_in : Ty) (targets : List SplitPendingTarget)
    (k : ContITree E R_eff) : ContITree E R_eff :=
  let edgeChildTys := Ω.edgeChildTysOf
  let R_all := targets.flatMap SplitPendingTarget.R_reg
  match holeToITreeState Ω h_borrow, h_loan.root, Ω.lookup h_borrow with
  | some m_v, .abs absId _, some (.borrowMut _ v_gb) =>
    let v_outer := (splitPendingByTyDag R_all v_gb τ_in).1
    match Ω.findAbs? absId, Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) with
    | some A_outer, some Ω₁ =>
      match Ω₁.update h_loan v_outer with
      | some Ω₂ =>
        match Ω₂.findAbs? absId with
        | some A_outer' =>
          fun ρ =>
            let updatePipeBacks (ρ₀ : SemEnv E) : Option (SemEnv E) :=
              targets.foldlM (fun ρ_acc t =>
                match Ω₂.findAbs? t.pipeId, ρ_acc.getBack t.pipeId with
                | some A_pipe, some backPipe =>
                  let (_, pipe_vals, pipe_projs) := splitPendingByTyDag t.R_reg v_gb τ_in
                  let A_pipe' : RegionAbs :=
                    { A_pipe with
                      vals := A_pipe.vals ++ pipe_vals
                      projs := t.pre_p ++ t.suf_p ++ pipe_projs
                      noPureShr := A_pipe.noPureShr || !noShrPipeSymB t.R_reg v_gb }
                  let backPipe' : BackClosure E := fun pipeInVals =>
                    ITree.bind (backPipe pipeInVals) fun pipeOutVals =>
                      let oldOutTable := A_pipe.allOutSlotData.zip pipeOutVals
                      let dv_pending := match giveBackDataTyDag? t.R_reg τ_in with
                        | some dty => lookupSlotDataVal oldOutTable (.pending ℓ t.R_reg, dty)
                        | none => .lit .unit
                      let extraOut := pipeResolvedOutTableDag t.R_reg dv_pending v_gb τ_in
                      .ret (A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) ++
                        pipeOutVals.drop A_pipe.allOutSlotData.length)
                  some (ρ_acc.setBack t.pipeId backPipe')
                | _, _ => none) ρ₀
            match ρ.getBack absId, updatePipeBacks ρ with
            | some backOuter, some ρ_pipes =>
              ITree.bind (m_v ρ) fun dv_v =>
                let backOuter' : BackClosure E := fun remVals =>
                  let remTable := (A_outer'.allInSlotData edgeChildTys).zip remVals
                  let dv_loan := outerMergeLoansVal remTable v_outer dv_v
                  let fullTable := ((SlotKey.loan ℓ, eraseTyData τ_in), dv_loan) :: remTable
                  let fullArgs := (A_outer.allInSlotData edgeChildTys).map (lookupSlotDataVal fullTable)
                  backOuter (fullArgs ++ remVals.drop (A_outer'.allInSlotData edgeChildTys).length)
                k (ρ_pipes.setBack absId backOuter')
            | _, _ => ITree.ub
        | none => k
      | none => k
    | _, _ => k
  | _, _, _ => k

/-- Rewrite `projLoans σ` across `AbsProj` when expanding `.symB σ (.pair τ₀ τ₁)` into `(σ₀, σ₁)`. -/
def AbsProj.expandSymPair (σ σ₀ σ₁ : SymId) (_τ₀ _τ₁ : Ty) : AbsProj → List AbsProj
  | .projLoans σ' (.pair τ₀' τ₁') R =>
    if σ' == σ then
      (if Ty.containsAnyRegion R τ₀' then [.projLoans σ₀ τ₀' R] else []) ++
      (if Ty.containsAnyRegion R τ₁' then [.projLoans σ₁ τ₁' R] else [])
    else [.projLoans σ' (.pair τ₀' τ₁') R]
  | p => [p]

/-- Rewrite `projLoans σ` across `AbsProj` when expanding `.symB σ (.ref ρ τ₀)`.
    Owning `projLoans` (`ρ ∈ R`) remove `ρ`; remaining regions keep `σ₀ : τ₀'` when `Ty.containsAnyRegion R' τ₀'`. -/
def AbsProj.expandSymRef (σ σ₀ : SymId) (_ρ : RegionVar) (_τ₀ : Ty) : AbsProj → List AbsProj
  | .projLoans σ' (.ref ρ' τ₀') R =>
    if σ' == σ then
      let R' := R.filter (· != ρ')
      if Ty.containsAnyRegion R' τ₀' then [.projLoans σ₀ τ₀' R'] else []
    else [.projLoans σ' (.ref ρ' τ₀') R]
  | p => [p]

/-- Rewrite `projLoans σ` across `AbsProj` when expanding `.symB σ (.refMut r τ₀)` with nested
    borrows (`τ₀.hasBorrows = true`) into `.borrowMut ℓ (.symB σ₀ τ₀)`:
    entries whose `R` contains `r'` are consumed into `ownerId`'s `.loanMut ℓ τ₀`, while inner
    regions (`r' ∉ R`) retain `[.projLoans σ₀ τ₀' R]` when `τ₀'.containsAnyRegion R`. -/
def AbsProj.expandSymRefMutNested (σ σ₀ : SymId) (_r : RegionVar) : AbsProj → List AbsProj
  | .projLoans σ' (.refMut r' τ₀') R =>
    if σ' == σ then
      if R.contains r' then []
      else if τ₀'.containsAnyRegion R || (giveBackDataTy? R τ₀').isSome then [.projLoans σ₀ τ₀' R] else []
    else [.projLoans σ' (.refMut r' τ₀') R]
  | p => [p]

/-- Rewrite `projLoans σ` across `AbsProj` on the left branch of `.symB σ (.sum τ₀ τ₁)`. -/
def AbsProj.expandSymSumLeft (σ σ₀ : SymId) (_τ₀ : Ty) : AbsProj → List AbsProj
  | .projLoans σ' (.sum τ₀' τ₁') R =>
    if σ' == σ then
      if Ty.containsAnyRegion R τ₀' then [.projLoans σ₀ τ₀' R] else []
    else [.projLoans σ' (.sum τ₀' τ₁') R]
  | p => [p]

/-- Rewrite `projLoans σ` across `AbsProj` on the right branch of `.symB σ (.sum τ₀ τ₁)`. -/
def AbsProj.expandSymSumRight (σ σ₁ : SymId) (_τ₁ : Ty) : AbsProj → List AbsProj
  | .projLoans σ' (.sum τ₀' τ₁') R =>
    if σ' == σ then
      if Ty.containsAnyRegion R τ₁' then [.projLoans σ₁ τ₁' R] else []
    else [.projLoans σ' (.sum τ₀' τ₁') R]
  | p => [p]

def RegionAbs.expandSymPair (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (A : RegionAbs) : RegionAbs :=
  { A with projs := A.projs.flatMap (AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁) }

def RegionAbs.expandSymRef (σ σ₀ : SymId) (ρ : RegionVar) (τ₀ : Ty) (A : RegionAbs) : RegionAbs :=
  { A with projs := A.projs.flatMap (AbsProj.expandSymRef σ σ₀ ρ τ₀) }

def RegionAbs.expandSymRefMutNested (σ σ₀ : SymId) (r : RegionVar) (A : RegionAbs) : RegionAbs :=
  { A with projs := A.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }

def RegionAbs.expandSymSumLeft (σ σ₀ : SymId) (τ₀ : Ty) (A : RegionAbs) : RegionAbs :=
  { A with projs := A.projs.flatMap (AbsProj.expandSymSumLeft σ σ₀ τ₀) }

def RegionAbs.expandSymSumRight (σ σ₁ : SymId) (τ₁ : Ty) (A : RegionAbs) : RegionAbs :=
  { A with projs := A.projs.flatMap (AbsProj.expandSymSumRight σ σ₁ τ₁) }

def State.expandSymPairProjs (Ω : State) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) : State :=
  { Ω with abs := Ω.abs.map (RegionAbs.expandSymPair σ σ₀ σ₁ τ₀ τ₁) }

def State.expandSymRefProjs (Ω : State) (ownerId : AbsId) (ℓ : Loan)
    (σ σ₀ : SymId) (ρ : RegionVar) (τ₀ : Ty) : State :=
  { Ω with
    abs := Ω.abs.map fun A =>
      let A' := A.expandSymRef σ σ₀ ρ τ₀
      if A.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (Val.mkSym σ₀ τ₀)] }
      else A' }

def State.expandSymRefMutNestedProjs (Ω : State) (ownerId : AbsId) (ℓ : Loan)
    (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty) : State :=
  { Ω with
    abs := Ω.abs.map fun A =>
      if A.absId == ownerId then
        { A with
          vals := A.vals ++ [.loanMut ℓ τ₀]
          projs := A.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }
      else
        { A with
          projs := A.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) } }

def State.expandSymSumLeftProjs (Ω : State) (σ σ₀ : SymId) (τ₀ : Ty) : State :=
  { Ω with abs := Ω.abs.map (RegionAbs.expandSymSumLeft σ σ₀ τ₀) }

def State.expandSymSumRightProjs (Ω : State) (σ σ₁ : SymId) (τ₁ : Ty) : State :=
  { Ω with abs := Ω.abs.map (RegionAbs.expandSymSumRight σ σ₁ τ₁) }

/-- Wrap the `BackClosure E` of every abstraction in `absList` carrying a `projLoans σ` entry. -/
def applyAbsBackWrap? {E : Effect} (σ : SymId)
    (wrapA : RegionAbs → BackClosure E → BackClosure E) :
    List RegionAbs → SemEnv E → Option (SemEnv E)
  | [], ρ => some ρ
  | A :: As, ρ =>
    if A.projs.any (fun p => p.isProjLoans && (p.symId == σ)) then
      match ρ.getBack A.absId with
      | some backA => applyAbsBackWrap? σ wrapA As (ρ.setBack A.absId (wrapA A backA))
      | none => none
    else
      applyAbsBackWrap? σ wrapA As ρ

def expandSymPairEntry (σ σ₀ σ₁ : SymId) (_τ₀ _τ₁ : Ty)
    (remTable : List ((SlotKey × DataTy) × DataVal)) :
    AbsProj → List ((SlotKey × DataTy) × DataVal)
  | .projLoans σ' (.pair τ₀' τ₁') R =>
    if σ' == σ then
      match giveBackDataTy? R τ₀', giveBackDataTy? R τ₁' with
      | some d₀, some d₁ =>
        let dv₀ := lookupSlotDataVal remTable (.symProj σ₀ R, d₀)
        let dv₁ := lookupSlotDataVal remTable (.symProj σ₁ R, d₁)
        [((.symProj σ R, .pair d₀ d₁), .pair dv₀ dv₁)]
      | some d₀, none =>
        [((.symProj σ R, d₀), lookupSlotDataVal remTable (.symProj σ₀ R, d₀))]
      | none, some d₁ =>
        [((.symProj σ R, d₁), lookupSlotDataVal remTable (.symProj σ₁ R, d₁))]
      | none, none => []
    else []
  | _ => []

def wrapBackExpandPair {E : Effect} (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty)
    (A : RegionAbs) (backA : BackClosure E) : BackClosure E :=
  let A' := A.expandSymPair σ σ₀ σ₁ τ₀ τ₁
  fun remVals =>
    let remTable := A'.inSlotData.zip remVals
    let extraTable := A.projs.flatMap (expandSymPairEntry σ σ₀ σ₁ τ₀ τ₁ remTable)
    let fullArgs := A.inSlotData.map (lookupSlotDataVal (extraTable ++ remTable))
    backA (fullArgs ++ remVals.drop A'.inSlotData.length)

def wrapBackExpandRefMut {E : Effect} (σ : SymId) (R : List RegionVar) (ℓ : Loan) (τ₀ : Ty)
    (A A' : RegionAbs) (backA : BackClosure E) : BackClosure E :=
  fun remVals =>
    let remTable := A'.inSlotData.zip remVals
    let dv := lookupSlotDataVal remTable (.loan ℓ, eraseTyData τ₀)
    let fullTable := ((SlotKey.symProj σ R, eraseTyData τ₀), dv) :: remTable
    let fullArgs := A.inSlotData.map (lookupSlotDataVal fullTable)
    backA (fullArgs ++ remVals.drop A'.inSlotData.length)

def expandSymRefMutNestedEntry (σ σ₀ : SymId) (_r : RegionVar) (ℓ : Loan)
    (isOwner : Bool) (remTable : List ((SlotKey × DataTy) × DataVal)) :
    AbsProj → List ((SlotKey × DataTy) × DataVal)
  | .projLoans σ' (.refMut r' τ₀') R' =>
    if σ' == σ then
      if isOwner && R'.contains r' then
        let dv := lookupSlotDataVal remTable (.loan ℓ, eraseTyData τ₀')
        [((.symProj σ R', eraseTyData τ₀'), dv)]
      else if !R'.contains r' then
        match giveBackDataTy? R' τ₀' with
        | some dty =>
          let dv := lookupSlotDataVal remTable (.symProj σ₀ R', dty)
          [((.symProj σ R', dty), dv)]
        | none => []
      else []
    else []
  | _ => []

def wrapBackExpandRefMutNested {E : Effect} (edgeChildTys : AbsId → AbsId → List DataTy)
    (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : SymId) (r : RegionVar)
    (A A' : RegionAbs) (backA : BackClosure E) : BackClosure E :=
  let isOwner := A.absId == ownerId
  fun remVals =>
    let remTable := (A'.allInSlotData edgeChildTys).zip remVals
    let extraTable := A.projs.flatMap (expandSymRefMutNestedEntry σ σ₀ r ℓ isOwner remTable)
    let fullArgs := (A.allInSlotData edgeChildTys).map (lookupSlotDataVal (extraTable ++ remTable))
    backA (fullArgs ++ remVals.drop (A'.allInSlotData edgeChildTys).length)

def wrapBackExpandRef {E : Effect} (σ σ₀ : SymId) (ρ : RegionVar) (τ₀ : Ty)
    (A : RegionAbs) (backA : BackClosure E) : BackClosure E :=
  let A' := A.expandSymRef σ σ₀ ρ τ₀
  fun remVals =>
    let remTable := A'.inSlotData.zip remVals
    let fullArgs := A.inSlotData.map (lookupSlotDataVal remTable)
    backA (fullArgs ++ remVals.drop A'.inSlotData.length)

def expandSymSumLeftEntry (σ σ₀ : SymId) (_τ₀ _τ₁ : Ty)
    (remTable : List ((SlotKey × DataTy) × DataVal)) :
    AbsProj → List ((SlotKey × DataTy) × DataVal)
  | .projLoans σ' (.sum τ₀' τ₁') R =>
    if σ' == σ then
      match giveBackDataTy? R τ₀', giveBackDataTy? R τ₁' with
      | some d₀, o₁ =>
        let dv₀ := lookupSlotDataVal remTable (.symProj σ₀ R, d₀)
        [((.symProj σ R, .sum d₀ (o₁.getD .unit)), .inl dv₀)]
      | none, some d₁ =>
        [((.symProj σ R, .sum .unit d₁), .inl (.lit .unit))]
      | none, none => []
    else []
  | _ => []

def wrapBackExpandSumLeft {E : Effect} (σ σ₀ : SymId) (τ₀ τ₁ : Ty)
    (A : RegionAbs) (backA : BackClosure E) : BackClosure E :=
  let A' := A.expandSymSumLeft σ σ₀ τ₀
  fun remVals =>
    let remTable := A'.inSlotData.zip remVals
    let extraTable := A.projs.flatMap (expandSymSumLeftEntry σ σ₀ τ₀ τ₁ remTable)
    let fullArgs := A.inSlotData.map (lookupSlotDataVal (extraTable ++ remTable))
    backA (fullArgs ++ remVals.drop A'.inSlotData.length)

def expandSymSumRightEntry (σ σ₁ : SymId) (_τ₀ _τ₁ : Ty)
    (remTable : List ((SlotKey × DataTy) × DataVal)) :
    AbsProj → List ((SlotKey × DataTy) × DataVal)
  | .projLoans σ' (.sum τ₀' τ₁') R =>
    if σ' == σ then
      match giveBackDataTy? R τ₀', giveBackDataTy? R τ₁' with
      | o₀, some d₁ =>
        let dv₁ := lookupSlotDataVal remTable (.symProj σ₁ R, d₁)
        [((.symProj σ R, .sum (o₀.getD .unit) d₁), .inr dv₁)]
      | some d₀, none =>
        [((.symProj σ R, .sum d₀ .unit), .inr (.lit .unit))]
      | none, none => []
    else []
  | _ => []

def wrapBackExpandSumRight {E : Effect} (σ σ₁ : SymId) (τ₀ τ₁ : Ty)
    (A : RegionAbs) (backA : BackClosure E) : BackClosure E :=
  let A' := A.expandSymSumRight σ σ₁ τ₁
  fun remVals =>
    let remTable := A'.inSlotData.zip remVals
    let extraTable := A.projs.flatMap (expandSymSumRightEntry σ σ₁ τ₀ τ₁ remTable)
    let fullArgs := A.inSlotData.map (lookupSlotDataVal (extraTable ++ remTable))
    backA (fullArgs ++ remVals.drop A'.inSlotData.length)

/-- Continuation transformer for `ReorgITreeM.expandSymPair`. -/
def applyReorgExpandSymPairITree {E : Effect} {R : Type} (Ω : State) (h : Hole)
    (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (k : ContITree E R) : ContITree E R :=
  let m_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal :=
    (holeToITreeState Ω h).getD (fun _ => .ret (.lit .unit))
  fun ρ =>
    ITree.bind (m_h ρ) fun
      | .pair dv₀ dv₁ =>
        let ρ₁ := (ρ.setVar (.sym σ₀) dv₀).setVar (.sym σ₁) dv₁
        match applyAbsBackWrap? σ (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁) Ω.abs ρ₁ with
        | some ρ₂ => k ρ₂
        | none => ITree.ub
      | _ => ITree.ub

/-- Continuation transformer for `ReorgITreeM.expandSymRefMut`. -/
def applyReorgExpandSymRefMutITree {E : Effect} {R_eff : Type} (Ω : State) (h : Hole)
    (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : SymId) (R_reg : List RegionVar) (τ₀ : Ty)
    (k : ContITree E R_eff) : ContITree E R_eff :=
  let m_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal :=
    (holeToITreeState Ω h).getD (fun _ => .ret (.lit .unit))
  fun ρ =>
    ITree.bind (m_h ρ) fun dv =>
      match Ω.findAbs? ownerId, ρ.getBack ownerId with
      | some A_owner, some backA =>
        let A_owner' : RegionAbs :=
          { A_owner with
            vals := A_owner.vals ++ [.loanMut ℓ τ₀]
            projs := A_owner.projs.filter fun p => !(p.isProjLoans && (p.symId == σ)) }
        let ρ₁ := ρ.setVar (.sym σ₀) dv
        k (ρ₁.setBack ownerId (wrapBackExpandRefMut σ R_reg ℓ τ₀ A_owner A_owner' backA))
      | _, _ => ITree.ub

/-- Continuation transformer for `ReorgITreeM.expandSymRefMutNested`. -/
def applyReorgExpandSymRefMutNestedITree {E : Effect} {R_eff : Type} (Ω : State) (h : Hole)
    (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty)
    (k : ContITree E R_eff) : ContITree E R_eff :=
  let edgeChildTys := Ω.edgeChildTysOf
  let m_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal :=
    (holeToITreeState Ω h).getD (fun _ => .ret (.lit .unit))
  fun ρ =>
    ITree.bind (m_h ρ) fun dv =>
      let ρ₁ := ρ.setVar (.sym σ₀) dv
      let wrapA (A : RegionAbs) (backA : BackClosure E) : BackClosure E :=
        let A_projs := A.expandSymRefMutNested σ σ₀ r
        let A' := if A.absId == ownerId then { A_projs with vals := A_projs.vals ++ [.loanMut ℓ τ₀] } else A_projs
        wrapBackExpandRefMutNested edgeChildTys ownerId ℓ σ σ₀ r A A' backA
      match applyAbsBackWrap? σ wrapA Ω.abs ρ₁ with
      | some ρ₂ => k ρ₂
      | none => ITree.ub

/-- Continuation transformer for `ReorgITreeM.expandSymRef`. -/
def applyReorgExpandSymRefITree {E : Effect} {R : Type} (Ω : State) (h : Hole)
    (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty) (k : ContITree E R) : ContITree E R :=
  let m_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal :=
    (holeToITreeState Ω h).getD (fun _ => .ret (.lit .unit))
  fun ρ =>
    ITree.bind (m_h ρ) fun dv =>
      let ρ₁ := ρ.setVar (.sym σ₀) dv
      match applyAbsBackWrap? σ (wrapBackExpandRef σ σ₀ r τ₀) Ω.abs ρ₁ with
      | some ρ₂ => k ρ₂
      | none => ITree.ub

/-- Continuation transformer for 2-branch `SymEvalStmtITree.expandSymSum`. -/
def applyExpandSymSumITree {E : Effect} {R : Type} (Ω : State) (h : Hole)
    (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (k₀ k₁ : ContITree E R) : ContITree E R :=
  let m_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal :=
    (holeToITreeState Ω h).getD (fun _ => .ret (.lit .unit))
  fun ρ =>
    ITree.bind (m_h ρ) fun
      | .inl dv₀ =>
        let ρ₁ := ρ.setVar (.sym σ₀) dv₀
        match applyAbsBackWrap? σ (wrapBackExpandSumLeft σ σ₀ τ₀ τ₁) Ω.abs ρ₁ with
        | some ρ₂ => k₀ ρ₂
        | none => ITree.ub
      | .inr dv₁ =>
        let ρ₁ := ρ.setVar (.sym σ₁) dv₁
        match applyAbsBackWrap? σ (wrapBackExpandSumRight σ σ₁ τ₀ τ₁) Ω.abs ρ₁ with
        | some ρ₂ => k₁ ρ₂
        | none => ITree.ub
      | _ => ITree.ub

/-- Continuation-free core of `ReorgITreeM` over `State` alone. -/
inductive ReorgCoreI (m : SymMode) : State → State → Prop where
  | endMutBorrow {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
      (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
      (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
      (hupd₂ : Ω₁.update h_loan v = some Ω')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true := by decide)
      (huniq : h_loan.UniqueAbsIn Ω := by first | trivial | decide)
      (hty : EqUpToRegions (stateValTy Ω v) τ := by first | exact .refl _ | decide | assumption)
      (hnoPending : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs,
        ¬ (p.isPendingProjBorrows = Bool.true ∧ p.containsLoan ℓ = Bool.true) := by decide)
      (hnonNestedSlot : h_loan.insideAbs = Bool.true → (τ.hasBorrows && τ.nestedMutShapeOk) = Bool.false := by decide)
      (hnotStatic : h_loan.insideStaticAbs Ω = Bool.false := by decide) :
      ReorgCoreI m Ω Ω'
  | endSharedReservedBorrow {Ω Ω' : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
      (hlook : Ω.lookup h = some v)
      (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v'))
      (hupd : Ω.update h (.bot v.ty) = some Ω') :
      ReorgCoreI m Ω Ω'
  | endSharedLoan {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hlook : Ω.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hupd : Ω.update h v = some Ω')
      (hfres_abs : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ := by intro h; cases h)
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide)
      (hnoTopBsr : h.insideAbs = Bool.true → v.hasTopBorrowShrRes = Bool.false := by
        intro h; first | cases h | rfl | decide)
      (hnotTopStatic : h.insideStaticAbs Ω = Bool.true → h.insideSharedValue = Bool.true := by decide) :
      ReorgCoreI m Ω Ω'
  | activateReserved {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_borrow : Hole}
      {ℓ : Loan} {τ τ_b : Ty} {v : Val}
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
      (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
      (hloanNotAbs : h_loan.insideAbs = Bool.false)
      (hborNotAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hnotInShr : h_loan.insideSharedValue = Bool.false)
      (hclear₁ : Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
      (hclear₂ : Ω₁.update h_loan v = some Ω₂)
      (hnoLoan : Ω₂.FreshLoan ℓ)
      (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
      (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : EqUpToRegions (stateValTy Ω v) τ := by first | exact .refl _ | decide | assumption) :
      ReorgCoreI m Ω Ω'
  | expandPair {Ω Ω' : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
      (hfresh₀ : Ω.FreshSym σ₀)
      (hfresh₁ : Ω.FreshSym σ₁)
      (hne : σ₀ ≠ σ₁)
      (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide) :
      ReorgCoreI m Ω Ω'
  | expandSymPair {Ω Ω₁ : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.symB σ (.pair τ₀ τ₁)))
      (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
      (hupd : Ω.update h (.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)) = some Ω₁)
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide)
      (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true) :
      ReorgCoreI m Ω (Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁)
  | expandSymRefMut {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {A_owner : RegionAbs}
      {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {R : List RegionVar}
      {pre suf : List AbsProj}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
      (hnoBor : τ₀.hasBorrows = Bool.false := by decide)
      (hfreshLoan : Ω.FreshLoan ℓ) (hfreshSym₀ : Ω.FreshSym σ₀)
      (hupd : Ω.update h (.borrowMut ℓ (.sym σ₀ τ₀)) = some Ω₁)
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide)
      (howner : Ω₁.findAbs? ownerId = some A_owner)
      (huniqOwner : Ω₁.UniqueAbsAt ownerId := by first | trivial | decide)
      (hprojs : A_owner.projs = pre ++ [.projLoans σ (.refMut r τ₀) R] ++ suf)
      (hmemReg : r ∈ R)
      (hnoOther : ∀ B ∈ Ω₁.abs, ∀ p ∈ (if B.absId == ownerId then pre ++ suf else B.projs),
        ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ))
      (hnotAbs : h.insideAbs = Bool.false) :
      ReorgCoreI m Ω (Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf))
  | expandSymRefMutNested {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {A_owner : RegionAbs}
      {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {R : List RegionVar}
      {pre suf : List AbsProj}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
      (hbor : τ₀.hasBorrows = Bool.true)
      (hshape : τ₀.nestedMutShapeOk = Bool.true := by decide)
      (hnoSelf : τ₀.containsRegion r = Bool.false := by decide)
      (hnoRefInRef : τ₀.noRefInRef = Bool.true := by decide)
      (hnoOwnerRef : τ₀.hasShrBorrows = Bool.false ∨ τ₀.containsAnyRegion R = Bool.false := by decide)
      (hfreshLoan : Ω.FreshLoan ℓ) (hfreshSym₀ : Ω.FreshSym σ₀)
      (hupd : Ω.update h (.borrowMut ℓ (.symB σ₀ τ₀)) = some Ω₁)
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide)
      (howner : Ω₁.findAbs? ownerId = some A_owner)
      (huniqOwner : Ω₁.UniqueAbsAt ownerId := by first | trivial | decide)
      (hprojs : A_owner.projs = pre ++ [.projLoans σ (.refMut r τ₀) R] ++ suf)
      (hmemReg : r ∈ R)
      (hnoOtherOwner : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ))
      (hnoOtherR : ∀ B ∈ Ω₁.abs, B.absId ≠ ownerId → ∀ p ∈ B.projs,
        p.isProjLoans = Bool.true → p.symId = σ →
        r ∉ p.regions ∧ (∀ r' τ₀', p.ty = .refMut r' τ₀' → r' ∉ p.regions))
      (hnotAbs : h.insideAbs = Bool.false) :
      ReorgCoreI m Ω (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀)
  | expandSymRef {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {A_owner : RegionAbs}
      {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
      (hflat : τ₀.flatMut = Bool.true := by decide)
      (hnoMut : τ₀.hasMutBorrowsIn τ₀.allRegions = Bool.false := by decide)
      (hfreshLoan : Ω.FreshLoan ℓ) (hfreshSym₀ : Ω.FreshSym σ₀)
      (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide)
      (howner : Ω₁.findAbs? ownerId = some A_owner)
      (huniqOwner : Ω₁.UniqueAbsAt ownerId := by first | trivial | decide)
      (hhasOwn : (A_owner.projs.any fun p => p.isProjLoans && (p.symId == σ) && (r ∈ p.regions)) = Bool.true)
      (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true) :
      ReorgCoreI m Ω (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀)
  | endAbstraction {Ω Ω_mid Ω' : State} {A : RegionAbs}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      {links : List ProjReleaseLink}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hA : Ω.findAbs? A.absId = some A)
      (hnoLoans : A.hasNoActiveLoans = Bool.true := by decide)
      (hwaits : A.waitsOn = [] := by decide)
      (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn := by decide)
      (hrel : ReleaseAbsValsI (Ω.removeAbs A.absId) A.vals Ω_mid pairs shrPairs)
      (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs Ω' links := by exact .nil _)
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide)
      (hnotStatic : A.isStatic = Bool.false := by decide) :
      ReorgCoreI m Ω Ω'
  | endAbstractionNested {Ω Ω_mid Ω_p : State} {A : RegionAbs}
      {pairs : List (Unnamed × SymId × Ty)}
      {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
      {shrPairs : List (Unnamed × Loan × Ty)}
      {links : List ProjReleaseLink}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hA : Ω.findAbs? A.absId = some A)
      (hnoLoans : A.hasNoActiveLoans = Bool.true := by decide)
      (hwaits : A.waitsOn = [] := by decide)
      (hrel : ReleaseAbsValsNestedI A.projs (Ω.removeAbs A.absId) A.vals Ω_mid
        pairs nestedPairs shrPairs)
      (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs Ω_p links := by exact .nil _)
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide)
      (hnotStatic : A.isStatic = Bool.false := by decide) :
      ReorgCoreI m Ω (Ω_p.removeWaitsOnAll A.absId)
  | splitPendingMutBorrow {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
      {pipeId : AbsId} {A_pipe : RegionAbs}
      {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {R_reg : List RegionVar}
      {pre_p suf_p : List AbsProj}
      (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
      (hloanAbs : h_loan.insideAbs = Bool.true)
      (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_borrow.insideAbs = Bool.false)
      (hborTy : τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true)
      (hvalid : v_gb.canSplitPendingMut = Bool.true)
      (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
      (hupd₂ : Ω₁.update h_loan (splitPendingByTy R_reg v_gb τ_in).1 = some Ω₂)
      (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
      (hpending : A_pipe.projs = pre_p ++ [.pendingProjBorrows ℓ τ_in R_reg] ++ suf_p)
      (huniqLoan : h_loan.UniqueAbsIn Ω := by first | trivial | decide)
      (huniqPipe : Ω₂.UniqueAbsAt pipeId := by first | trivial | decide)
      (hsplitOK : SplitPendingArgOK R_reg v_gb τ_in = Bool.true := by decide)
      (hnoOtherPend : ∀ B ∈ Ω₂.abs, ∀ p ∈ (if B.absId == pipeId then pre_p ++ suf_p else B.projs),
        ¬ (p.isPendingProjBorrows = Bool.true ∧
          (p.containsLoan ℓ = Bool.true ∨
            ∃ ℓ' τ' R', AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTy R_reg v_gb τ_in).2.2 ∧
              p.containsLoan ℓ' = Bool.true)))
      (hwaitsPipe : (match h_loan.root with | .abs absId _ => A_pipe.waitsOn.contains absId | _ => Bool.true) = Bool.true := by decide) :
      ReorgCoreI m Ω
        ((Ω₂.updateAbs pipeId
            (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
            (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).updateAbsNoPureShr
          pipeId (A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb))
  | splitPendingMutBorrowMulti {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
      {ℓ : Loan} {τ_in : Ty} {v_gb : Val}
      {targets : List SplitPendingTarget}
      (htargets_ne : targets ≠ [])
      (htargets_nd : (targets.map SplitPendingTarget.pipeId).Nodup)
      (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
      (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
      (hloanAbs : h_loan.insideAbs = Bool.true)
      (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_borrow.insideAbs = Bool.false)
      (hborTy : τ_in.hasBorrows = Bool.true ∧ τ_in.nestedMutShapeOk = Bool.true)
      (hvalid : v_gb.canSplitPendingMut = Bool.true)
      (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
      (hupd₂ : Ω₁.update h_loan (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in).1 = some Ω₂)
      (hpipes : ∀ t ∈ targets, ∃ A_pipe,
        Ω₂.findAbs? t.pipeId = some A_pipe ∧
        Ω₂.UniqueAbsAt t.pipeId ∧
        A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p ∧
        (match h_loan.root with | .abs absId _ => A_pipe.waitsOn.contains absId | _ => Bool.true) = Bool.true)
      (huniqLoan : h_loan.UniqueAbsIn Ω := by first | trivial | decide)
      (hsplitOK : SplitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in = Bool.true := by decide)
      (hnoOtherPend : ∀ B ∈ Ω₂.abs,
        ∀ p ∈ (match targets.find? (fun t => t.pipeId == B.absId) with
          | some t => t.pre_p ++ t.suf_p
          | none => B.projs),
          ¬ (p.isPendingProjBorrows = Bool.true ∧
            (p.containsLoan ℓ = Bool.true ∨
              ∃ t ∈ targets, ∃ ℓ' τ' R',
                AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTyDag t.R_reg v_gb τ_in).2.2 ∧
                p.containsLoan ℓ' = Bool.true)))
      (htargetNoOverlap : ∀ t ∈ targets, SplitPendingTargetNoOverlap t.R_reg v_gb τ_in = Bool.true)
      (hnoPendNestedBor : ∀ ℓ_m ∈ nestedBorrowMutIds v_gb τ_in, ∀ B ∈ Ω₂.abs, ∀ p ∈ B.projs,
        ¬ (p.isPendingProjLoans = Bool.true ∧ p.containsLoan ℓ_m = Bool.true)) :
      ReorgCoreI m Ω (updateAbsListMulti Ω₂ targets v_gb τ_in)
  | dropStaticMut {Ω Ω' : State} {h_bor : Hole} {ℓ : Loan} {v_plain : Val} {A : RegionAbs} {τ : Ty}
      (hlook : Ω.lookup h_bor = some (.borrowMut ℓ v_plain))
      (hnotInBor : h_bor.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_bor.insideAbs = Bool.false)
      (hplain : v_plain.isPlainVal = Bool.true)
      (hA : A ∈ Ω.abs)
      (hstatic : A.isStatic = Bool.true := by decide)
      (hloan : .loanMut ℓ τ ∈ A.vals)
      (hnoBor : τ.hasBorrows = Bool.false := by decide)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide)
      (hupd : Ω.update h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω') :
      ReorgCoreI m Ω Ω'
  | dropStaticLoanMut {Ω : State} {A : RegionAbs} {ℓ : Loan} {τ : Ty} {pre suf : List Val}
      (hA : Ω.findAbs? A.absId = some A)
      (hstatic : A.isStatic = Bool.true := by decide)
      (hvals : A.vals = pre ++ [.loanMut ℓ τ] ++ suf)
      (hnoBor : ¬ Ω.containsBorrowMut ℓ)
      (hfreshLoan : (Ω.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
      ReorgCoreI m Ω (Ω.updateAbsVals A.absId (pre ++ suf))
  | freezeStatic {Ω Ω₁ : State} {h_bor : Hole} {ℓ_leak ℓ_s : Loan} {v_plain : Val}
      {A : RegionAbs} {τ : Ty} {pre suf : List Val}
      (hlook : Ω.lookup h_bor = some (.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)))
      (hnotInBor : h_bor.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_bor.insideAbs = Bool.false)
      (hplainTy : v_plain.hasPlainTy τ = Bool.true := by decide)
      (hupd : Ω.update h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω₁)
      (hnoBorMut : ¬ Ω₁.containsBorrowMut ℓ_leak)
      (hA : Ω₁.findAbs? A.absId = some A)
      (hstatic : A.isStatic = Bool.true := by decide)
      (hvals : A.vals = pre ++ [.loanMut ℓ_leak τ] ++ suf)
      (hnoBor : τ.hasBorrows = Bool.false := by decide)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide)
      (huniq : Ω₁.UniqueAbsAt A.absId := by first | trivial | decide)
      (hfreshLeak : (Ω₁.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ_leak)
      (hnoBorRes : ¬ Ω₁.containsBorrowRes ℓ_s) :
      ReorgCoreI m Ω (Ω₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf))
  | clearStaticAbs {Ω : State} {A : RegionAbs}
      (hA : Ω.findAbs? A.absId = some A)
      (hstatic : A.isStatic = Bool.true := by decide)
      (hempty : A.vals = [] ∧ A.projs = [])
      (hwaits : A.waitsOn = [] := by decide)
      (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn := by decide)
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
      ReorgCoreI m Ω (Ω.removeAbs A.absId)
  | seq {Ω₀ Ω₁ Ω₂ : State}
      (h₁ : ReorgCoreI m Ω₀ Ω₁) (h₂ : ReorgCoreI m Ω₁ Ω₂) :
      ReorgCoreI m Ω₀ Ω₂
  | none {Ω : State} :
      ReorgCoreI m Ω Ω

/-- Mode-indexed state reorganization `ReorgITreeM m Ω Ω' k k_out` with ITree continuation transformation. -/
inductive ReorgITreeM {E : Effect} {R : Type} (m : SymMode) :
    State → State → ContITree E R → ContITree E R → Prop where
  | endMutBorrow {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
      {k : ContITree E R}
      (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
      (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
      (hupd₂ : Ω₁.update h_loan v = some Ω')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true := by decide)
      (huniq : h_loan.UniqueAbsIn Ω := by first | trivial | decide)
      (hty : EqUpToRegions (stateValTy Ω v) τ := by first | exact .refl _ | decide | assumption)
      (hnoPending : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs,
        ¬ (p.isPendingProjBorrows = Bool.true ∧ p.containsLoan ℓ = Bool.true) := by decide)
      (hnonNestedSlot : h_loan.insideAbs = Bool.true → (τ.hasBorrows && τ.nestedMutShapeOk) = Bool.false := by decide)
      (hnotStatic : h_loan.insideStaticAbs Ω = Bool.false := by decide) :
      ReorgITreeM m Ω Ω' k (applyReorgEndMutITree Ω h_loan h_borrow k)
  | endSharedReservedBorrow {Ω Ω' : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
      {k : ContITree E R}
      (hlook : Ω.lookup h = some v)
      (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
      (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v')) (hupd : Ω.update h (.bot v.ty) = some Ω') :
      ReorgITreeM m Ω Ω' k k
  | endSharedLoan {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val} {k : ContITree E R}
      (hlook : Ω.lookup h = some (.loanShr ℓ v)) (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hupd : Ω.update h v = some Ω')
      (hfres_abs : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ := by intro h; cases h)
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide)
      (hnoTopBsr : h.insideAbs = Bool.true → v.hasTopBorrowShrRes = Bool.false := by
        intro h; first | cases h | rfl | decide)
      (hnotTopStatic : h.insideStaticAbs Ω = Bool.true → h.insideSharedValue = Bool.true := by decide) :
      ReorgITreeM m Ω Ω' k (applyReorgEndShrLoanITree Ω h k)
  | activateReserved {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_borrow : Hole}
      {ℓ : Loan} {τ τ_b : Ty} {v : Val} {k : ContITree E R}
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
      (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
      (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
      (hclear₁ : Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
      (hclear₂ : Ω₁.update h_loan v = some Ω₂) (hnoLoan : Ω₂.FreshLoan ℓ)
      (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
      (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω') (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : EqUpToRegions (stateValTy Ω v) τ := by first | exact .refl _ | decide | assumption) :
      ReorgITreeM m Ω Ω' k k
  | expandPair {Ω Ω' : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {k : ContITree E R}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
      (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
      (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide) :
      ReorgITreeM m Ω Ω' k (applyReorgExpandPairITree Ω h σ₀ σ₁ k)
  | expandSymPair {Ω Ω₁ : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {k : ContITree E R}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.symB σ (.pair τ₀ τ₁)))
      (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
      (hupd : Ω.update h (.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)) = some Ω₁)
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide)
      (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true) :
      ReorgITreeM m Ω (Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁) k
        (applyReorgExpandSymPairITree Ω h σ σ₀ σ₁ τ₀ τ₁ k)
  | expandSymRefMut {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {A_owner : RegionAbs}
      {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {R_reg : List RegionVar}
      {pre suf : List AbsProj} {k : ContITree E R}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
      (hnoBor : τ₀.hasBorrows = Bool.false := by decide)
      (hfreshLoan : Ω.FreshLoan ℓ) (hfreshSym₀ : Ω.FreshSym σ₀)
      (hupd : Ω.update h (.borrowMut ℓ (.sym σ₀ τ₀)) = some Ω₁)
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide)
      (howner : Ω₁.findAbs? ownerId = some A_owner)
      (huniqOwner : Ω₁.UniqueAbsAt ownerId := by first | trivial | decide)
      (hprojs : A_owner.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf)
      (hmemReg : r ∈ R_reg)
      (hnoOther : ∀ B ∈ Ω₁.abs, ∀ p ∈ (if B.absId == ownerId then pre ++ suf else B.projs),
        ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ))
      (hnotAbs : h.insideAbs = Bool.false) :
      ReorgITreeM m Ω (Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)) k
        (applyReorgExpandSymRefMutITree Ω h ownerId ℓ σ σ₀ R_reg τ₀ k)
  | expandSymRefMutNested {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {A_owner : RegionAbs}
      {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {R_reg : List RegionVar}
      {pre suf : List AbsProj} {k : ContITree E R}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
      (hbor : τ₀.hasBorrows = Bool.true)
      (hshape : τ₀.nestedMutShapeOk = Bool.true := by decide)
      (hnoSelf : τ₀.containsRegion r = Bool.false := by decide)
      (hnoRefInRef : τ₀.noRefInRef = Bool.true := by decide)
      (hnoOwnerRef : τ₀.hasShrBorrows = Bool.false ∨ τ₀.containsAnyRegion R_reg = Bool.false := by decide)
      (hfreshLoan : Ω.FreshLoan ℓ) (hfreshSym₀ : Ω.FreshSym σ₀)
      (hupd : Ω.update h (.borrowMut ℓ (.symB σ₀ τ₀)) = some Ω₁)
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide)
      (howner : Ω₁.findAbs? ownerId = some A_owner)
      (huniqOwner : Ω₁.UniqueAbsAt ownerId := by first | trivial | decide)
      (hprojs : A_owner.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf)
      (hmemReg : r ∈ R_reg)
      (hnoOtherOwner : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ))
      (hnoOtherR : ∀ B ∈ Ω₁.abs, B.absId ≠ ownerId → ∀ p ∈ B.projs,
        p.isProjLoans = Bool.true → p.symId = σ →
        r ∉ p.regions ∧ (∀ r' τ₀', p.ty = .refMut r' τ₀' → r' ∉ p.regions))
      (hnotAbs : h.insideAbs = Bool.false) :
      ReorgITreeM m Ω (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀) k
        (applyReorgExpandSymRefMutNestedITree Ω h ownerId ℓ σ σ₀ r τ₀ k)
  | expandSymRef {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {A_owner : RegionAbs}
      {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {k : ContITree E R}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
      (hflat : τ₀.flatMut = Bool.true := by decide)
      (hnoMut : τ₀.hasMutBorrowsIn τ₀.allRegions = Bool.false := by decide)
      (hfreshLoan : Ω.FreshLoan ℓ) (hfreshSym₀ : Ω.FreshSym σ₀)
      (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide)
      (howner : Ω₁.findAbs? ownerId = some A_owner)
      (huniqOwner : Ω₁.UniqueAbsAt ownerId := by first | trivial | decide)
      (hhasOwn : (A_owner.projs.any fun p => p.isProjLoans && (p.symId == σ) && (r ∈ p.regions)) = Bool.true)
      (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true) :
      ReorgITreeM m Ω (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀) k
        (applyReorgExpandSymRefITree Ω h σ σ₀ r τ₀ k)
  | endAbstraction {Ω Ω_mid Ω' : State} {A : RegionAbs}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      {links : List ProjReleaseLink}
      {k k_shr : ContITree E R}
      (hm : m = .llbcPlus ∨ m = .llbcSharp) (hA : Ω.findAbs? A.absId = some A)
      (hnoLoans : A.hasNoActiveLoans = Bool.true := by decide)
      (hwaits : A.waitsOn = [] := by decide)
      (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn := by decide)
      (hrel : ReleaseAbsValsI (Ω.removeAbs A.absId) A.vals Ω_mid pairs shrPairs)
      (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs Ω' links := by exact .nil _)
      (hshr : BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr)
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide)
      (hnotStatic : A.isStatic = Bool.false := by decide) :
      ReorgITreeM m Ω Ω' k (applyReorgEndAbsITree A links pairs k_shr)
  | endAbstractionNested {Ω Ω_mid Ω_p : State} {A : RegionAbs}
      {pairs : List (Unnamed × SymId × Ty)}
      {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
      {shrPairs : List (Unnamed × Loan × Ty)}
      {links : List ProjReleaseLink}
      {k k_shr : ContITree E R}
      (hm : m = .llbcPlus ∨ m = .llbcSharp) (hA : Ω.findAbs? A.absId = some A)
      (hnoLoans : A.hasNoActiveLoans = Bool.true := by decide)
      (hwaits : A.waitsOn = [] := by decide)
      (hrel : ReleaseAbsValsNestedI A.projs (Ω.removeAbs A.absId) A.vals Ω_mid
        pairs nestedPairs shrPairs)
      (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs Ω_p links := by exact .nil _)
      (hshr : BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr)
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide)
      (hnotStatic : A.isStatic = Bool.false := by decide) :
      ReorgITreeM m Ω (Ω_p.removeWaitsOnAll A.absId) k
        (applyReorgEndAbsNestedITree A (Ω.removeAbs A.absId).abs Ω_p links pairs nestedPairs k_shr)
  | splitPendingMutBorrow {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
      {pipeId : AbsId} {A_pipe : RegionAbs}
      {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {R_reg : List RegionVar}
      {pre_p suf_p : List AbsProj} {k : ContITree E R}
      (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
      (hloanAbs : h_loan.insideAbs = Bool.true)
      (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_borrow.insideAbs = Bool.false)
      (hborTy : τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true)
      (hvalid : v_gb.canSplitPendingMut = Bool.true)
      (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
      (hupd₂ : Ω₁.update h_loan (splitPendingByTy R_reg v_gb τ_in).1 = some Ω₂)
      (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
      (hpending : A_pipe.projs = pre_p ++ [.pendingProjBorrows ℓ τ_in R_reg] ++ suf_p)
      (huniqLoan : h_loan.UniqueAbsIn Ω := by first | trivial | decide)
      (huniqPipe : Ω₂.UniqueAbsAt pipeId := by first | trivial | decide)
      (hsplitOK : SplitPendingArgOK R_reg v_gb τ_in = Bool.true := by decide)
      (hnoOtherPend : ∀ B ∈ Ω₂.abs, ∀ p ∈ (if B.absId == pipeId then pre_p ++ suf_p else B.projs),
        ¬ (p.isPendingProjBorrows = Bool.true ∧
          (p.containsLoan ℓ = Bool.true ∨
            ∃ ℓ' τ' R', AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTy R_reg v_gb τ_in).2.2 ∧
              p.containsLoan ℓ' = Bool.true)))
      (hwaitsPipe : (match h_loan.root with | .abs absId _ => A_pipe.waitsOn.contains absId | _ => Bool.true) = Bool.true := by decide) :
      ReorgITreeM m Ω
        ((Ω₂.updateAbs pipeId
            (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
            (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).updateAbsNoPureShr
          pipeId (A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb))
        k (applyReorgSplitPendingMutITree Ω h_loan h_borrow pipeId ℓ τ_in R_reg pre_p suf_p k)
  | splitPendingMutBorrowMulti {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
      {ℓ : Loan} {τ_in : Ty} {v_gb : Val}
      {targets : List SplitPendingTarget} {k : ContITree E R}
      (htargets_ne : targets ≠ [])
      (htargets_nd : (targets.map SplitPendingTarget.pipeId).Nodup)
      (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
      (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
      (hloanAbs : h_loan.insideAbs = Bool.true)
      (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_borrow.insideAbs = Bool.false)
      (hborTy : τ_in.hasBorrows = Bool.true ∧ τ_in.nestedMutShapeOk = Bool.true)
      (hvalid : v_gb.canSplitPendingMut = Bool.true)
      (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
      (hupd₂ : Ω₁.update h_loan (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in).1 = some Ω₂)
      (hpipes : ∀ t ∈ targets, ∃ A_pipe,
        Ω₂.findAbs? t.pipeId = some A_pipe ∧
        Ω₂.UniqueAbsAt t.pipeId ∧
        A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p ∧
        (match h_loan.root with | .abs absId _ => A_pipe.waitsOn.contains absId | _ => Bool.true) = Bool.true)
      (huniqLoan : h_loan.UniqueAbsIn Ω := by first | trivial | decide)
      (hsplitOK : SplitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in = Bool.true := by decide)
      (hnoOtherPend : ∀ B ∈ Ω₂.abs,
        ∀ p ∈ (match targets.find? (fun t => t.pipeId == B.absId) with
          | some t => t.pre_p ++ t.suf_p
          | none => B.projs),
          ¬ (p.isPendingProjBorrows = Bool.true ∧
            (p.containsLoan ℓ = Bool.true ∨
              ∃ t ∈ targets, ∃ ℓ' τ' R',
                AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTyDag t.R_reg v_gb τ_in).2.2 ∧
                p.containsLoan ℓ' = Bool.true)))
      (htargetNoOverlap : ∀ t ∈ targets, SplitPendingTargetNoOverlap t.R_reg v_gb τ_in = Bool.true)
      (hnoPendNestedBor : ∀ ℓ_m ∈ nestedBorrowMutIds v_gb τ_in, ∀ B ∈ Ω₂.abs, ∀ p ∈ B.projs,
        ¬ (p.isPendingProjLoans = Bool.true ∧ p.containsLoan ℓ_m = Bool.true)) :
      ReorgITreeM m Ω (updateAbsListMulti Ω₂ targets v_gb τ_in)
        k (applyReorgSplitPendingMultiITree Ω h_loan h_borrow ℓ τ_in targets k)
  | dropStaticMut {Ω Ω' : State} {h_bor : Hole} {ℓ : Loan} {v_plain : Val}
      {A : RegionAbs} {τ : Ty} {k : ContITree E R}
      (hlook : Ω.lookup h_bor = some (.borrowMut ℓ v_plain))
      (hnotInBor : h_bor.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_bor.insideAbs = Bool.false)
      (hplain : v_plain.isPlainVal = Bool.true)
      (hA : A ∈ Ω.abs)
      (hstatic : A.isStatic = Bool.true := by decide)
      (hloan : .loanMut ℓ τ ∈ A.vals)
      (hnoBor : τ.hasBorrows = Bool.false := by decide)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide)
      (hupd : Ω.update h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω') :
      ReorgITreeM m Ω Ω' k k
  | dropStaticLoanMut {Ω : State} {A : RegionAbs} {ℓ : Loan} {τ : Ty}
      {pre suf : List Val} {k : ContITree E R}
      (hA : Ω.findAbs? A.absId = some A)
      (hstatic : A.isStatic = Bool.true := by decide)
      (hvals : A.vals = pre ++ [.loanMut ℓ τ] ++ suf)
      (hnoBor : ¬ Ω.containsBorrowMut ℓ)
      (hfreshLoan : (Ω.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
      ReorgITreeM m Ω (Ω.updateAbsVals A.absId (pre ++ suf)) k k
  | freezeStatic {Ω Ω₁ : State} {h_bor : Hole} {ℓ_leak ℓ_s : Loan} {v_plain : Val}
      {A : RegionAbs} {τ : Ty} {pre suf : List Val} {k : ContITree E R}
      (hlook : Ω.lookup h_bor = some (.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)))
      (hnotInBor : h_bor.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_bor.insideAbs = Bool.false)
      (hplainTy : v_plain.hasPlainTy τ = Bool.true := by decide)
      (hupd : Ω.update h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω₁)
      (hnoBorMut : ¬ Ω₁.containsBorrowMut ℓ_leak)
      (hA : Ω₁.findAbs? A.absId = some A)
      (hstatic : A.isStatic = Bool.true := by decide)
      (hvals : A.vals = pre ++ [.loanMut ℓ_leak τ] ++ suf)
      (hnoBor : τ.hasBorrows = Bool.false := by decide)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide)
      (huniq : Ω₁.UniqueAbsAt A.absId := by first | trivial | decide)
      (hfreshLeak : (Ω₁.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ_leak)
      (hnoBorRes : ¬ Ω₁.containsBorrowRes ℓ_s) :
      ReorgITreeM m Ω (Ω₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf)) k k
  | clearStaticAbs {Ω : State} {A : RegionAbs} {k : ContITree E R}
      (hA : Ω.findAbs? A.absId = some A)
      (hstatic : A.isStatic = Bool.true := by decide)
      (hempty : A.vals = [] ∧ A.projs = [])
      (hwaits : A.waitsOn = [] := by decide)
      (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn := by decide)
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
      ReorgITreeM m Ω (Ω.removeAbs A.absId) k k
  | seq {Ω₀ Ω₁ Ω₂ : State} {k k₁ k₂ : ContITree E R}
      (h₁ : ReorgITreeM m Ω₀ Ω₁ k₁ k₂) (h₂ : ReorgITreeM m Ω₁ Ω₂ k k₁) :
      ReorgITreeM m Ω₀ Ω₂ k k₂
  | none {Ω : State} {k : ContITree E R} :
      ReorgITreeM m Ω Ω k k
  | congr {Ω₀ Ω₁ : State} {k k_out k_out' : ContITree E R}
      (h : ReorgITreeM m Ω₀ Ω₁ k k_out) (heq : ∀ ρ, k_out' ρ = k_out ρ) :
      ReorgITreeM m Ω₀ Ω₁ k k_out'

/-- `LLBC#` specialization of `ReorgITreeM`. -/
abbrev ReorgITree {E : Effect} {R : Type} :
    State → State → ContITree E R → ContITree E R → Prop :=
  ReorgITreeM .llbcSharp

theorem ReorgITreeM.toCoreI {E : Effect} {R : Type} {m : SymMode} {Ω Ω' : State}
    {k e : ContITree E R} (h : ReorgITreeM m Ω Ω' k e) : ReorgCoreI m Ω Ω' := by
  induction h with
  | endMutBorrow hloan hbor hnb hna hv hupd₁ hupd₂ hsize hpa huniq hty hnoPending hnonNestedSlot hnotStatic =>
    exact .endMutBorrow hloan hbor hnb hna hv hupd₁ hupd₂ hsize hpa huniq hty hnoPending hnonNestedSlot hnotStatic
  | endSharedReservedBorrow hlook hv hnb hna hloan hupd =>
    exact .endSharedReservedBorrow hlook hv hnb hna hloan hupd
  | endSharedLoan hlook hnoBor hupd hfres huniq hnoTopBsr hnotTopStatic =>
    exact .endSharedLoan hlook hnoBor hupd hfres huniq hnoTopBsr hnotTopStatic
  | activateReserved hloan hbor hlna hbna hv hns hc₁ hc₂ hnl hu₁ hu₂ hs ht =>
    exact .activateReserved hloan hbor hlna hbna hv hns hc₁ hc₂ hnl hu₁ hu₂ hs ht
  | expandPair hm hlook hf₀ hf₁ hne hupd huniq =>
    exact .expandPair hm hlook hf₀ hf₁ hne hupd huniq
  | expandSymPair hm hlook hf₀ hf₁ hne hupd huniq habsShr =>
    exact .expandSymPair hm hlook hf₀ hf₁ hne hupd huniq habsShr
  | expandSymRefMut hm hlook hnb hfl hf₀ hupd huniq hown huo hprojs hmr hno hnotAbs =>
    exact .expandSymRefMut hm hlook hnb hfl hf₀ hupd huniq hown huo hprojs hmr hno hnotAbs
  | expandSymRefMutNested hm hlook hbor hshape hnoSelf hnoRefInRef hnoOwnerRef hfl hf₀ hupd huniq hown huo hprojs hmr hnoO hnoR hnotAbs =>
    exact .expandSymRefMutNested hm hlook hbor hshape hnoSelf hnoRefInRef hnoOwnerRef hfl hf₀ hupd huniq hown huo hprojs hmr hnoO hnoR hnotAbs
  | expandSymRef hm hlook hflat hnoMut hfl hf₀ hupd huniq hown huo hho habsShr =>
    exact .expandSymRef hm hlook hflat hnoMut hfl hf₀ hupd huniq hown huo hho habsShr
  | endAbstraction hm hA hnl hwaits hnowaiter hrel hrelP _ huniq hnotStatic =>
    exact .endAbstraction hm hA hnl hwaits hnowaiter hrel hrelP huniq hnotStatic
  | endAbstractionNested hm hA hnl hwaits hrel hrelP _ huniq hnotStatic =>
    exact .endAbstractionNested hm hA hnl hwaits hrel hrelP huniq hnotStatic
  | splitPendingMutBorrow hloan hla hbor hnb hna hbt hv hu₁ hu₂ hp hpend hul hup hsok hnop hwp =>
    exact .splitPendingMutBorrow hloan hla hbor hnb hna hbt hv hu₁ hu₂ hp hpend hul hup hsok hnop hwp
  | splitPendingMutBorrowMulti hne hnd hdisj hloan hla hbor hnb hna hbt hv hu₁ hu₂ hpipes hul hsok hnop hnoov hnpb =>
    exact .splitPendingMutBorrowMulti hne hnd hdisj hloan hla hbor hnb hna hbt hv hu₁ hu₂ hpipes hul hsok hnop hnoov hnpb
  | dropStaticMut hlook hnb hna hplain hA hst hloan hnoBor hnr hupd =>
    exact .dropStaticMut hlook hnb hna hplain hA hst hloan hnoBor hnr hupd
  | dropStaticLoanMut hA hst hvals hnoBor hfl huniq =>
    exact .dropStaticLoanMut hA hst hvals hnoBor hfl huniq
  | freezeStatic hlook hnb hna hpt hupd hnbm hA hst hvals hnoBor hnr huniq hfl hnbr =>
    exact .freezeStatic hlook hnb hna hpt hupd hnbm hA hst hvals hnoBor hnr huniq hfl hnbr
  | clearStaticAbs hA hst hempty hwaits hnowaiter huniq =>
    exact .clearStaticAbs hA hst hempty hwaits hnowaiter huniq
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | none => exact .none
  | congr _ _ ih => exact ih

/-! ## 4. ITree Statement Evaluation & `BorrowChecksITree` (`SymEvalStmtITree`) -/

private theorem itree_map_eq_bind {E : Effect.{u}} {X Y : Type u} (g : X → Y) (s : ITree E X) :
    (g <$> s) = ITree.bind s (fun y => .ret (g y)) := rfl

theorem loopAux_hom {E : Effect.{u}} {A₁ A₂ B₁ B₂ : Type u}
    (g : A₁ → A₂) (h : B₁ → B₂)
    (body₁ : A₁ → ITree E (A₁ ⊕ B₁)) (body₂ : A₂ → ITree E (A₂ ⊕ B₂))
    (hstep : ∀ a, Sum.map g h <$> body₁ a = body₂ (g a))
    (t : ITree E (A₁ ⊕ B₁)) :
    h <$> ITree.loopAux body₁ t = ITree.loopAux body₂ (Sum.map g h <$> t) := by
  ext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [← ITree.fold_unfold t]
    cases t.unfold with
    | ret r =>
      cases r with
      | inl a' =>
        simp [itree_map_eq_bind, ITree.loop]
        rw [← hstep a']
        simpa [itree_map_eq_bind] using ih (body₁ a')
      | inr b => simp [itree_map_eq_bind]
    | later t' =>
      simp [itree_map_eq_bind]
      simpa [itree_map_eq_bind] using ih t'
    | vis i k =>
      simp [itree_map_eq_bind]
      funext o
      simpa [itree_map_eq_bind] using ih (k o)

theorem loop_hom {E : Effect.{u}} {A₁ A₂ B₁ B₂ : Type u}
    (g : A₁ → A₂) (h : B₁ → B₂)
    (body₁ : A₁ → ITree E (A₁ ⊕ B₁)) (body₂ : A₂ → ITree E (A₂ ⊕ B₂))
    (hstep : ∀ a, Sum.map g h <$> body₁ a = body₂ (g a)) (a₀ : A₁) :
    h <$> ITree.loop body₁ a₀ = ITree.loop body₂ (g a₀) := by
  rw [ITree.loop, ITree.loop, loopAux_hom g h body₁ body₂ hstep (body₁ a₀), hstep a₀]

theorem loop_hom_bind {E : Effect.{u}} {A₁ A₂ B₁ B₂ : Type u}
    (g : A₁ → A₂) (h : B₁ → B₂)
    (body₁ : A₁ → ITree E (A₁ ⊕ B₁)) (body₂ : A₂ → ITree E (A₂ ⊕ B₂))
    (hstep : ∀ a, ITree.bind (body₁ a) (fun y => .ret (Sum.map g h y)) = body₂ (g a)) (a₀ : A₁) :
    ITree.bind (ITree.loop body₁ a₀) (fun b => .ret (h b)) = ITree.loop body₂ (g a₀) :=
  loop_hom g h body₁ body₂ hstep a₀

private theorem DataEnv.lookup?_eq_some_of_unique_mem (ρ : DataEnv) {k : VarKey} {dv : DataVal}
    (hmem : (k, dv) ∈ ρ) (huniq : ∀ dv', (k, dv') ∈ ρ → dv' = dv) :
    ρ.lookup? k = some dv := by
  induction ρ with
  | nil => cases hmem
  | cons hd _ ih =>
    rcases hd with ⟨k', dv'⟩
    simp only [DataEnv.lookup?]
    by_cases he : k' = k
    · subst he; simp [huniq dv' List.mem_cons_self]
    · simp only [he, ↓reduceIte]
      rcases List.mem_cons.mp hmem with ⟨_, _⟩ | htl
      · subst_vars; exact absurd rfl he
      · exact ih htl (fun dv'' h => huniq dv'' (List.mem_cons_of_mem _ h))

private theorem DataEnv.lookup?_eq_none_of_not_mem (ρ : DataEnv) {k : VarKey}
    (hnot : ∀ dv, (k, dv) ∉ ρ) :
    ρ.lookup? k = none := by
  induction ρ with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨k', dv'⟩
    simp only [DataEnv.lookup?]
    have hne : k' ≠ k := fun he => hnot dv' (he ▸ List.mem_cons_self)
    simp only [hne, ↓reduceIte]
    exact ih (fun dv'' h => hnot dv'' (List.mem_cons_of_mem _ h))

private theorem BackEnv.lookup?_eq_some_of_unique_mem {E : Effect} (β : BackEnv E)
    {a : AbsId} {b : BackClosure E}
    (hmem : (a, b) ∈ β) (huniq : ∀ b', (a, b') ∈ β → b' = b) :
    β.lookup? a = some b := by
  induction β with
  | nil => cases hmem
  | cons hd _ ih =>
    rcases hd with ⟨a', b'⟩
    simp only [BackEnv.lookup?]
    by_cases he : a' = a
    · subst he; simp [huniq b' List.mem_cons_self]
    · simp only [he, ↓reduceIte]
      rcases List.mem_cons.mp hmem with ⟨_, _⟩ | htl
      · subst_vars; exact absurd rfl he
      · exact ih htl (fun b'' h => huniq b'' (List.mem_cons_of_mem _ h))

private theorem BackEnv.lookup?_eq_none_of_not_mem {E : Effect} (β : BackEnv E) {a : AbsId}
    (hnot : ∀ b, (a, b) ∉ β) :
    β.lookup? a = none := by
  induction β with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨a', b'⟩
    simp only [BackEnv.lookup?]
    have hne : a' ≠ a := fun he => hnot b' (he ▸ List.mem_cons_self)
    simp only [hne, ↓reduceIte]
    exact ih (fun b'' h => hnot b'' (List.mem_cons_of_mem _ h))

/-- Canonical live variable/symbolic bindings of `ρ` restricted to state `Ω`. -/
def SemEnv.restrictDataVars {E : Effect} (Ω : State) (ρ : SemEnv E) : DataEnv :=
  ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filterMap fun (id, v) =>
    if v.isBot = Bool.false then
      (ρ.getVar (identKey id)).map (fun dv => (identKey id, dv))
    else none) ++
  (Ω.allSymsI.eraseDups.filterMap fun σ =>
    (ρ.getVar (.sym σ)).map (fun dv => (.sym σ, dv)))

/-- Canonical live backward-closure bindings of `ρ` restricted to `Ω.abs`
    (normalizing `'static` abstraction closures to `fun _ => .ret []`). -/
def SemEnv.restrictBacks {E : Effect} (Ω : State) (ρ : SemEnv E) : BackEnv E :=
  (Ω.abs.map RegionAbs.absId).eraseDups.filterMap fun absId =>
    (ρ.getBack absId).map fun b =>
      (absId, if (Ω.findAbs? absId).any RegionAbs.isStatic then (fun _ => .ret []) else b)

/-- Canonicalize `ρ : SemEnv E` to the live variables, symbolic IDs, and abstractions of `Ω`. -/
def SemEnv.restrictToState {E : Effect} (Ω : State) (ρ : SemEnv E) : SemEnv E :=
  { vars := SemEnv.restrictDataVars Ω ρ
    backs := SemEnv.restrictBacks Ω ρ }

@[simp]
theorem SemEnv.getVar_restrictToState_ident {E : Effect} (Ω : State) (ρ : SemEnv E)
    {id : Ident} {v : Val} (hid : Ω id = some v) (hnb : v.isBot = Bool.false) :
    (ρ.restrictToState Ω).getVar (identKey id) = ρ.getVar (identKey id) := by
  have hmem_toList : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
    (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hid
  cases hval : ρ.getVar (identKey id) with
  | none =>
    dsimp only [SemEnv.getVar] at hval
    dsimp only [SemEnv.getVar, SemEnv.restrictToState, SemEnv.restrictDataVars]
    apply DataEnv.lookup?_eq_none_of_not_mem
    intro dv hmem
    rcases List.mem_append.mp hmem with h₁ | h₂
    · rcases List.mem_filterMap.mp h₁ with ⟨⟨id', v'⟩, _, hfm⟩
      split at hfm <;> try cases hfm
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
      rcases hfm with ⟨dv₀, hgv, hid', _⟩
      obtain rfl := identKey_inj.mp hid'
      rw [hval] at hgv; cases hgv
    · rcases List.mem_filterMap.mp h₂ with ⟨σ, _, hfm⟩
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
      rcases hfm with ⟨_, _, hkey, _⟩
      exact identKey_ne_sym id σ hkey.symm
  | some dv =>
    dsimp only [SemEnv.getVar] at hval
    dsimp only [SemEnv.getVar, SemEnv.restrictToState, SemEnv.restrictDataVars]
    refine DataEnv.lookup?_eq_some_of_unique_mem _ (List.mem_append_left _ ?_) ?_
    · refine List.mem_filterMap.mpr ⟨(id, v), hmem_toList, ?_⟩
      simp [hnb, hval]
    · intro dv' hmem
      rcases List.mem_append.mp hmem with h₁ | h₂
      · rcases List.mem_filterMap.mp h₁ with ⟨⟨id', v'⟩, _, hfm⟩
        split at hfm <;> try cases hfm
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
        rcases hfm with ⟨dv₀, hgv, hid', rfl⟩
        obtain rfl := identKey_inj.mp hid'
        rw [hval] at hgv; exact (Option.some.inj hgv).symm
      · rcases List.mem_filterMap.mp h₂ with ⟨σ, _, hfm⟩
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
        rcases hfm with ⟨_, _, hkey, _⟩
        exact absurd hkey.symm (identKey_ne_sym id σ)

@[simp]
theorem SemEnv.getVar_restrictToState_sym {E : Effect} (Ω : State) (ρ : SemEnv E)
    {σ : SymId} (hsym : Ω.containsSym σ) :
    (ρ.restrictToState Ω).getVar (.sym σ) = ρ.getVar (.sym σ) := by
  have hmem : σ ∈ Ω.allSymsI.eraseDups := by
    rw [List.mem_eraseDups]
    exact State.containsSym_iff_mem_allSymsI.mp hsym
  cases hval : ρ.getVar (.sym σ) with
  | none =>
    dsimp only [SemEnv.getVar] at hval
    dsimp only [SemEnv.getVar, SemEnv.restrictToState, SemEnv.restrictDataVars]
    apply DataEnv.lookup?_eq_none_of_not_mem
    intro dv hm
    rcases List.mem_append.mp hm with h₁ | h₂
    · rcases List.mem_filterMap.mp h₁ with ⟨⟨id', v'⟩, _, hfm⟩
      split at hfm <;> try cases hfm
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
      rcases hfm with ⟨_, _, hkey, _⟩
      exact identKey_ne_sym id' σ hkey
    · rcases List.mem_filterMap.mp h₂ with ⟨σ', _, hfm⟩
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
      rcases hfm with ⟨dv₀, hgv, hσ', _⟩
      cases hσ'; rw [hval] at hgv; cases hgv
  | some dv =>
    dsimp only [SemEnv.getVar] at hval
    dsimp only [SemEnv.getVar, SemEnv.restrictToState, SemEnv.restrictDataVars]
    refine DataEnv.lookup?_eq_some_of_unique_mem _ (List.mem_append_right _ ?_) ?_
    · refine List.mem_filterMap.mpr ⟨σ, hmem, ?_⟩
      simp [hval]
    · intro dv' hm
      rcases List.mem_append.mp hm with h₁ | h₂
      · rcases List.mem_filterMap.mp h₁ with ⟨⟨id', v'⟩, _, hfm⟩
        split at hfm <;> try cases hfm
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
        rcases hfm with ⟨_, _, hkey, _⟩
        exact absurd hkey (identKey_ne_sym id' σ)
      · rcases List.mem_filterMap.mp h₂ with ⟨σ', _, hfm⟩
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
        rcases hfm with ⟨dv₀, hgv, hσ', rfl⟩
        cases hσ'; rw [hval] at hgv; exact (Option.some.inj hgv).symm

theorem SemEnv.getBack_restrictToState_eq {E : Effect} (Ω : State) (ρ : SemEnv E)
    {A : RegionAbs} (hA : A ∈ Ω.abs) :
    (ρ.restrictToState Ω).getBack A.absId =
      (ρ.getBack A.absId).map (fun b =>
        if (Ω.findAbs? A.absId).any RegionAbs.isStatic then (fun _ => .ret []) else b) := by
  have hmem : A.absId ∈ (Ω.abs.map RegionAbs.absId).eraseDups := by
    rw [List.mem_eraseDups]
    exact List.mem_map_of_mem hA
  cases hval : ρ.getBack A.absId with
  | none =>
    dsimp only [SemEnv.getBack] at hval
    dsimp only [SemEnv.getBack, SemEnv.restrictToState, SemEnv.restrictBacks]
    apply BackEnv.lookup?_eq_none_of_not_mem
    intro b hm
    rcases List.mem_filterMap.mp hm with ⟨a', _, hfm⟩
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
    rcases hfm with ⟨_, hgb, ha', _⟩
    rw [ha', hval] at hgb; cases hgb
  | some b =>
    dsimp only [SemEnv.getBack] at hval
    dsimp only [SemEnv.getBack, SemEnv.restrictToState, SemEnv.restrictBacks]
    refine BackEnv.lookup?_eq_some_of_unique_mem _ ?_ ?_
    · refine List.mem_filterMap.mpr ⟨A.absId, hmem, ?_⟩
      simp [hval]
    · intro b' hm
      rcases List.mem_filterMap.mp hm with ⟨a', _, hfm⟩
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
      rcases hfm with ⟨_, hgb, ha', rfl⟩
      subst ha'
      rw [hval] at hgb
      cases hgb; rfl

@[simp]
theorem SemEnv.getBack_restrictToState_isSome {E : Effect} (Ω : State) (ρ : SemEnv E)
    {A : RegionAbs} (hA : A ∈ Ω.abs) :
    ((ρ.restrictToState Ω).getBack A.absId).isSome = (ρ.getBack A.absId).isSome := by
  rw [SemEnv.getBack_restrictToState_eq Ω ρ hA]
  cases ρ.getBack A.absId <;> rfl

theorem SemEnv.getBack_restrictToState {E : Effect} (Ω : State) (ρ : SemEnv E)
    {A : RegionAbs} (hA : A ∈ Ω.abs)
    (hns : (Ω.findAbs? A.absId).any RegionAbs.isStatic = Bool.false := by decide) :
    (ρ.restrictToState Ω).getBack A.absId = ρ.getBack A.absId := by
  rw [SemEnv.getBack_restrictToState_eq Ω ρ hA, hns]
  cases ρ.getBack A.absId <;> rfl

theorem SemEnv.getBack_restrictToState_of_findAbs? {E : Effect} (Ω : State) (ρ : SemEnv E)
    {A : RegionAbs} (hfind : Ω.findAbs? A.absId = some A)
    (hns : A.isStatic = Bool.false := by decide) :
    (ρ.restrictToState Ω).getBack A.absId = ρ.getBack A.absId := by
  have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hfind
  refine SemEnv.getBack_restrictToState Ω ρ hA ?_
  simp [hfind, hns]

private theorem findAbs?_eq_some_of_mem_of_uniqueAbsAt {Ω : State} {A : RegionAbs}
    (hA : A ∈ Ω.abs) (huniq : Ω.UniqueAbsAt A.absId) :
    Ω.findAbs? A.absId = some A := by
  dsimp only [State.findAbs?, State.UniqueAbsAt] at huniq ⊢
  generalize Ω.abs = As at hA huniq ⊢
  induction As with
  | nil => cases hA
  | cons B Bs ih =>
    by_cases hB : B.absId == A.absId
    · simp only [List.find?_cons, hB, List.countP_cons, ↓reduceIte] at huniq ⊢
      rcases List.mem_cons.mp hA with rfl | hBs
      · rfl
      · have hpos : 0 < Bs.countP (fun C => C.absId == A.absId) :=
          List.countP_pos_iff.mpr ⟨A, hBs, beq_self_eq_true _⟩
        omega
    · simp only [List.find?_cons, hB, List.countP_cons, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero] at huniq ⊢
      rcases List.mem_cons.mp hA with rfl | hBs
      · exact absurd (beq_self_eq_true _) hB
      · exact ih hBs huniq

theorem SemEnv.getBack_restrictToState_of_unique {E : Effect} (Ω : State) (ρ : SemEnv E)
    {A : RegionAbs} (hA : A ∈ Ω.abs) (huniq : Ω.UniqueAbsAt A.absId)
    (hns : A.isStatic = Bool.false) :
    (ρ.restrictToState Ω).getBack A.absId = ρ.getBack A.absId :=
  SemEnv.getBack_restrictToState_of_findAbs? Ω ρ (findAbs?_eq_some_of_mem_of_uniqueAbsAt hA huniq) hns

private theorem list_filterMap_congr {α β : Type _} {f g : α → Option β} (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.filterMap_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem SemEnv.restrictToState_eq_of_live_agree {E : Effect} (Ω : State) (ρ₁ ρ₂ : SemEnv E)
    (hvars : ∀ id v, Ω id = some v → v.isBot = Bool.false →
      ρ₁.getVar (identKey id) = ρ₂.getVar (identKey id))
    (hsyms : ∀ σ, Ω.containsSym σ → ρ₁.getVar (.sym σ) = ρ₂.getVar (.sym σ))
    (hbacks : ∀ A ∈ Ω.abs,
      if A.isStatic then (ρ₁.getBack A.absId).isSome = (ρ₂.getBack A.absId).isSome
      else ρ₁.getBack A.absId = ρ₂.getBack A.absId) :
    ρ₁.restrictToState Ω = ρ₂.restrictToState Ω := by
  dsimp only [SemEnv.restrictToState, SemEnv.restrictDataVars, SemEnv.restrictBacks]
  congr 1
  · congr 1
    · refine list_filterMap_congr _ fun ⟨id, v⟩ hmem => ?_
      have hid : Ω id = some v :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
      by_cases hnb : v.isBot = Bool.false
      · simp [hnb, hvars id v hid hnb]
      · simp [hnb]
    · refine list_filterMap_congr _ fun σ hmem => ?_
      rw [List.mem_eraseDups] at hmem
      have hsym : Ω.containsSym σ := State.containsSym_iff_mem_allSymsI.mpr hmem
      simp [hsyms σ hsym]
  · refine list_filterMap_congr _ fun a hmem => ?_
    rw [List.mem_eraseDups, List.mem_map] at hmem
    rcases hmem with ⟨A₀, hA₀, rfl⟩
    cases hfind : Ω.findAbs? A₀.absId with
    | none =>
      exfalso
      exact List.find?_eq_none.mp hfind A₀ hA₀ (beq_self_eq_true _)
    | some A =>
      have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hfind
      have hA_id : A.absId = A₀.absId := by
        dsimp only [State.findAbs?] at hfind
        have hpred := List.find?_some hfind
        exact eq_of_beq hpred
      have hb := hbacks A hA_mem
      rw [hA_id] at hb
      cases hs : A.isStatic
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hb
        simp [Option.any, hs, hb]
      · simp only [hs, ↓reduceIte] at hb
        cases h₁ : ρ₁.getBack A₀.absId <;> cases h₂ : ρ₂.getBack A₀.absId <;>
          simp [h₁, h₂] at hb <;> simp [Option.any, hs]

@[simp]
theorem SemEnv.restrictToState_idem {E : Effect} (Ω : State) (ρ : SemEnv E) :
    (ρ.restrictToState Ω).restrictToState Ω = ρ.restrictToState Ω := by
  change SemEnv.mk (SemEnv.restrictDataVars Ω (ρ.restrictToState Ω))
           (SemEnv.restrictBacks Ω (ρ.restrictToState Ω)) =
         SemEnv.mk (SemEnv.restrictDataVars Ω ρ) (SemEnv.restrictBacks Ω ρ)
  dsimp only [SemEnv.restrictDataVars, SemEnv.restrictBacks]
  congr 1
  · congr 1
    · refine list_filterMap_congr _ fun ⟨id, v⟩ hmem => ?_
      have hid : Ω id = some v :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
      by_cases hnb : v.isBot = Bool.false
      · simp [hnb, SemEnv.getVar_restrictToState_ident Ω ρ hid hnb]
      · simp [hnb]
    · refine list_filterMap_congr _ fun σ hmem => ?_
      rw [List.mem_eraseDups] at hmem
      have hsym : Ω.containsSym σ := State.containsSym_iff_mem_allSymsI.mpr hmem
      simp [SemEnv.getVar_restrictToState_sym Ω ρ hsym]
  · refine list_filterMap_congr _ fun a hmem => ?_
    rw [List.mem_eraseDups, List.mem_map] at hmem
    rcases hmem with ⟨A, hA, rfl⟩
    rw [SemEnv.getBack_restrictToState_eq Ω ρ hA]
    cases ρ.getBack A.absId <;> cases (Ω.findAbs? A.absId).any RegionAbs.isStatic <;> rfl

/-- Construct the ITree loop continuation transformer: iterates `e_body` via `ITree.loop`,
    then dispatches exit `(j, ρ_exit)` to `K_exit[j]?`. -/
def buildLoopITree {E : Effect} {R : Type}
    (e_body : ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))
    (K_exit : List (ContITree E R)) : ContITree E R :=
  fun ρ =>
    ITree.bind (ITree.loop e_body ρ) fun
      | (j, ρ_exit) =>
        match K_exit[j]? with
        | some k_j => k_j ρ_exit
        | none => ITree.ub

/-- Continuation transformer for `SymEvalStmtITree.assign` (`p := rv`, saving `v_p` into `.anon u`). -/
def applyAssignITree {E : Effect} {R : Type} (Ω : State) (p : Place) (rv : Rval)
    (v v_p : Val) (u : Unnamed) (k : ContITree E R) : ContITree E R :=
  let k_eval : ContITree E R := fun ρ =>
    ITree.bind (translateRvalITree Ω rv ρ) fun dv_rv =>
      let k_upd : ContITree E R := fun ρ_sym =>
        ITree.bind (translatePlaceUpdateITree Ω p (fun _ => .ret dv_rv) ρ_sym) fun dv_upd =>
          k (ρ_sym.setVar (.prog p.rootVar) dv_upd)
      match rv with
      | .op _ | .unop _ _ | .binop _ _ _ => bindValSymsValITree v dv_rv k_upd ρ
      | _ => k_upd ρ
  if v_p.isBot then k_eval
  else fun ρ => ITree.bind (translatePlaceITree Ω p ρ) fun dv_p => k_eval (ρ.setVar (.anon u) dv_p)

/-- Evaluate an operand argument list left-to-right in `SemEnv E` into `List DataVal`. -/
def EvalArgsListITree {E : Effect} (Ω : State) :
    List Operand → SemEnv E → ITree (BaseE ⊕ₑ E) (List DataVal)
  | [], _ => .ret []
  | op :: ops, ρ =>
    ITree.bind (translateOperandITree Ω op ρ) fun dv =>
      ITree.bind (EvalArgsListITree Ω ops ρ) fun dvs =>
        .ret (dv :: dvs)

/-- Bind trivial default backward closures for each region abstraction in `As`
    when the callee has no mutable borrows in its signature. -/
def bindDefaultCallBacks {E : Effect} : List RegionAbs → SemEnv E → SemEnv E
  | [], ρ => ρ
  | A :: As, ρ =>
    let back : BackClosure E := fun _ => .ret (A.borrowMutDataTys.map defaultValOfDataTy)
    bindDefaultCallBacks As (ρ.setBack A.absId back)

/-- Bind each returned `BackClosure E` in `backs` to the corresponding region abstraction in `As`. -/
def bindCallBacks {E : Effect} :
    List RegionAbs → List (BackClosure E) → SemEnv E → Option (SemEnv E)
  | [], [], ρ => some ρ
  | A :: As, b :: bs, ρ => bindCallBacks As bs (ρ.setBack A.absId b)
  | _, _, _ => none

/-- Flatten a single `DataVal` whose source shape is `srcTy` into the target leaf `DataTy` list
    expected by `A_main.allOutSlotData` (handling flattened multi-mut pairs such as `rebor_pair_swap`). -/
def flattenDataValToTys : DataTy → List DataTy → DataVal → List DataVal × List DataTy
  | srcTy, t :: ts, dv =>
    if srcTy == t then ([dv], ts)
    else
      match srcTy, dv with
      | .pair s₀ s₁, .pair d₀ d₁ =>
        let (vs₀, ts₁) := flattenDataValToTys s₀ (t :: ts) d₀
        let (vs₁, ts₂) := flattenDataValToTys s₁ ts₁ d₁
        (vs₀ ++ vs₁, ts₂)
      | _, _ => ([dv], ts)
  | _, [], dv => ([dv], [])

/-- Flatten a list of `DataVal`s from `srcTys` to `targetTys` using `flattenDataValToTys`. -/
def flattenDataValsToTys : List DataTy → List DataTy → List DataVal → List DataVal
  | [], _, dvs => dvs
  | _, _, [] => []
  | srcTy :: srcTys, targetTys, dv :: dvs =>
    let (vs, targetTys') := flattenDataValToTys srcTy targetTys dv
    vs ++ flattenDataValsToTys srcTys targetTys' dvs

/-- Adapt a nested `main_r` backward closure `b` from `srcTys` outputs to `targetTys` outputs. -/
def wrapNestedMainBack {E : Effect} (srcTys targetTys : List DataTy)
    (b : BackClosure E) : BackClosure E :=
  fun inVals => ITree.bind (b inVals) fun outVals => .ret (flattenDataValsToTys srcTys targetTys outVals)

/-- Region-directed binder for Stage 1b nested backward closures (inserting `wrapNestedMainBack`
    only when `fd.mainOutDataTysAt r ≠ A_main.allOutSlotData.map Prod.snd`). -/
def bindCallBacksNestedAux {E : Effect} (fd : FunDecl) :
    List RegionVar → List RegionAbs → List (BackClosure E) → SemEnv E → Option (SemEnv E)
  | [], [], [], ρ => some ρ
  | r :: rs, As, bs, ρ =>
    if fd.nestedInnerRegions.contains r then
      match As, bs with
      | A_pipe :: A_main :: As', b_pipe :: b_main :: bs' =>
        let srcTys := fd.mainOutDataTysAt r
        let tgtTys := A_main.allOutSlotData.map Prod.snd
        let b_main' :=
          if srcTys == tgtTys then b_main else wrapNestedMainBack srcTys tgtTys b_main
        bindCallBacksNestedAux fd rs As' bs'
          ((ρ.setBack A_pipe.absId b_pipe).setBack A_main.absId b_main')
      | _, _ => none
    else
      match As, bs with
      | A :: As', b :: bs' =>
        bindCallBacksNestedAux fd rs As' bs' (ρ.setBack A.absId b)
      | _, _ => none
  | _, _, _, _ => none

/-- Bind `fun _ => .ret []` onto every `'static` abstraction in `As`. -/
def bindStaticCallBacks {E : Effect} : List RegionAbs → SemEnv E → SemEnv E
  | [], ρ => ρ
  | A :: As, ρ =>
    if A.isStatic then
      bindStaticCallBacks As (ρ.setBack A.absId (fun _ => .ret []))
    else
      bindStaticCallBacks As ρ

theorem bindStaticCallBacks_of_all_not_isStatic {E : Effect} {As : List RegionAbs}
    (h : ∀ A ∈ As, A.isStatic = Bool.false) (ρ : SemEnv E) :
    bindStaticCallBacks As ρ = ρ := by
  induction As generalizing ρ with
  | nil => rfl
  | cons A As ih =>
    simp [bindStaticCallBacks, h A List.mem_cons_self,
      ih (fun B hB => h B (List.mem_cons_of_mem A hB))]

/-- Bind returned `BackClosure E`s in `backs` onto `(As.filter (!·.isStatic))` (1-to-1 with
    `fd.regions`) and `fun _ => .ret []` onto any `A ∈ As` with `A.isStatic = true`. -/
def bindCallBacksFor {E : Effect} (fd : FunDecl) (As : List RegionAbs)
    (backs : List (BackClosure E)) (ρ : SemEnv E) : Option (SemEnv E) :=
  let ρ_s := bindStaticCallBacks As ρ
  let As_fin := As.filter (!·.isStatic)
  if fd.nestedInnerRegions.isEmpty then bindCallBacks As_fin backs ρ_s
  else bindCallBacksNestedAux fd fd.regions As_fin backs ρ_s

/-- Region-directed binder for Stage 1b nested panic-edge backward closures (`As_panic` has no `'static` abstractions). -/
def bindCallPanicBacksNestedAux {E : Effect} (fd : FunDecl) :
    List RegionVar → List RegionAbs → List (BackClosure E) → SemEnv E → Option (SemEnv E)
  | [], [], [], ρ => some ρ
  | r :: rs, As, bs, ρ =>
    if fd.nestedInnerRegions.contains r then
      match As, bs with
      | A_pipe :: A_main :: As', b_pipe :: b_main :: bs' =>
        let srcTys := fd.mainOutDataTysAt r
        let tgtTys := A_main.allOutSlotData.map Prod.snd
        let b_main' :=
          if srcTys == tgtTys then b_main else wrapNestedMainBack srcTys tgtTys b_main
        bindCallPanicBacksNestedAux fd rs As' bs'
          ((ρ.setBack A_pipe.absId b_pipe).setBack A_main.absId b_main')
      | _, _ => none
    else
      match As, bs with
      | A :: As', b :: bs' =>
        let srcTys := fd.outerBackOutDataTysPanicAt r
        let tgtTys := A.allOutSlotData.map Prod.snd
        let b' := if srcTys == tgtTys then b else wrapNestedMainBack srcTys tgtTys b
        bindCallPanicBacksNestedAux fd rs As' bs' (ρ.setBack A.absId b')
      | _, _ => none
  | _, _, _, _ => none

/-- Bind panic-edge `BackClosure E`s in `backs` onto `As_panic` (Stage 1a/1b). -/
def bindCallPanicBacksFor {E : Effect} (fd : FunDecl) (As_panic : List RegionAbs)
    (backs : List (BackClosure E)) (ρ : SemEnv E) : Option (SemEnv E) :=
  if fd.nestedInnerRegions.isEmpty then bindCallBacks As_panic backs ρ
  else bindCallPanicBacksNestedAux fd fd.regions As_panic backs ρ

/-- Execute the normal-return branch of a Stage 1a/1b call once `dv_ret` and `backs` arrive. -/
def runCallOkBranch {E : Effect} {R : Type} (Ω : State) (dest : Place) (fd : FunDecl)
    (As : List RegionAbs) (v_out : Val) (dv_ret : DataVal) (backs : List (BackClosure E))
    (k : ContITree E R) (ρ : SemEnv E) : ITree (BaseE ⊕ₑ E) R :=
  let runCont (ρ_backs : SemEnv E) : ITree (BaseE ⊕ₑ E) R :=
    bindValSymsValITree (v_out.expandShrLoans As) dv_ret
      (fun ρ_sym =>
        ITree.bind (translatePlaceUpdateITree Ω dest (fun _ => .ret dv_ret) ρ_sym)
          fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
      ρ_backs
  if fd.hasNonStaticMutSignature then
    match bindCallBacksFor fd As backs ρ with
    | some ρ_backs => runCont ρ_backs
    | none => ITree.ub
  else
    runCont (bindDefaultCallBacks As ρ)

/-- Continuation transformer for 1-branch non-panicking `SymEvalStmtITree.callSymbolic`
    (`dest := fnName(args)`), introducing exactly one `ITree.later (fnSem argVals)` tick. -/
def applyCallSymbolicITree {E : Effect} {R : Type} (fnEnv : FnEnv E) (Ω : State)
    (dest : Place) (fnName : FunName) (args : List Operand) (fd : FunDecl)
    (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R) :
    ContITree E R :=
  let k_call : ContITree E R := fun ρ =>
    ITree.bind (EvalArgsListITree Ω args ρ) fun argVals =>
      match fnEnv fnName with
      | none => ITree.ub
      | some fnSem =>
        ITree.bind (ITree.later (fnSem argVals)) fun
          | .inl (dv_ret, backs) =>
            runCallOkBranch Ω dest fd As v_out dv_ret backs k ρ
          | .inr _ => ITree.ub
  if v_p.isBot then k_call
  else fun ρ => ITree.bind (translatePlaceITree Ω dest ρ) fun dv_p => k_call (ρ.setVar (.anon u) dv_p)

abbrev applyCallSymbolicNoPanicITree := @applyCallSymbolicITree

/-- Continuation transformer for `SymEvalStmtITree.callSymbolicWithPanic`, dispatching
    `.inl (dv_ret, okBacks)` to `k_ok` (saving `dest` into `.anon u` only on normal return)
    and `.inr panicBacks` to `k_unw` (without touching `dest` or `.anon u`). -/
def applyCallSymbolicWithPanicITree {E : Effect} {R : Type}
    (fnEnv : FnEnv E) (Ω₀ : State) (dest : Place) (fnName : FunName)
    (args : List Operand) (fd : FunDecl)
    (As_ok As_panic : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (k_ok k_unw : ContITree E R) : ContITree E R :=
  fun ρ =>
    ITree.bind (EvalArgsListITree Ω₀ args ρ) fun argVals =>
      match fnEnv fnName with
      | none => ITree.ub
      | some f_sem =>
        ITree.bind (ITree.later (f_sem argVals)) fun
          | .inl (dv_ret, okBacks) =>
            let runOk (ρ_base : SemEnv E) :=
              runCallOkBranch Ω₀ dest fd As_ok v_out dv_ret okBacks k_ok ρ_base
            if v_p.isBot then runOk ρ
            else ITree.bind (translatePlaceITree Ω₀ dest ρ) fun dv_p =>
              runOk (ρ.setVar (.anon u) dv_p)
          | .inr panicBacks =>
            if fd.hasNonStaticMutSignature then
              match bindCallPanicBacksFor fd As_panic panicBacks ρ with
              | some ρ_p => k_unw ρ_p
              | none => ITree.ub
            else
              k_unw (bindDefaultCallBacks As_panic ρ)

/-- Region-directed binder for Stage 2b DAG backward closures (`InstSigDag.mk`), adapting
    each `main_r` closure when `fd.mainOutDataTysDagAt r ≠ A_main.allOutSlotData.map Prod.snd ++ A_main.childOutTys`. -/
def bindCallBacksDagAux {E : Effect} (fd : FunDecl) :
    List RegionVar → List RegionAbs → List (BackClosure E) → SemEnv E → Option (SemEnv E)
  | [], [], [], ρ => some ρ
  | r :: rs, As, bs, ρ =>
    if fd.nestedInnerRegionsDag.contains r then
      match As, bs with
      | A_pipe :: A_main :: As', b_pipe :: b_main :: bs' =>
        let srcTys := fd.mainOutDataTysDagAt r
        let tgtTys := A_main.allOutSlotData.map Prod.snd ++ A_main.childOutTys
        let b_main' :=
          if srcTys == tgtTys then b_main else wrapNestedMainBack srcTys tgtTys b_main
        bindCallBacksDagAux fd rs As' bs'
          ((ρ.setBack A_pipe.absId b_pipe).setBack A_main.absId b_main')
      | _, _ => none
    else
      match As, bs with
      | A :: As', b :: bs' =>
        let srcTys := fd.mainOutDataTysDagAt r
        let tgtTys := A.allOutSlotData.map Prod.snd ++ A.childOutTys
        let b' := if srcTys == tgtTys then b else wrapNestedMainBack srcTys tgtTys b
        bindCallBacksDagAux fd rs As' bs' (ρ.setBack A.absId b')
      | _, _ => none
  | _, _, _, _ => none

/-- Bind returned Stage 2b DAG `BackClosure E`s in `backs` onto `(As.filter (!·.isStatic))`
    and `fun _ => .ret []` onto any `A ∈ As` with `A.isStatic = true`. -/
def bindCallBacksDagFor {E : Effect} (fd : FunDecl) (As : List RegionAbs)
    (backs : List (BackClosure E)) (ρ : SemEnv E) : Option (SemEnv E) :=
  bindCallBacksDagAux fd fd.regions (As.filter (!·.isStatic)) backs (bindStaticCallBacks As ρ)

/-- Region-directed binder for Stage 2b DAG panic-edge backward closures (`InstSigDagPanic.mk`). -/
def bindCallPanicBacksDagAux {E : Effect} (fd : FunDecl) :
    List RegionVar → List RegionAbs → List (BackClosure E) → SemEnv E → Option (SemEnv E)
  | [], [], [], ρ => some ρ
  | r :: rs, As, bs, ρ =>
    if fd.nestedInnerRegionsDag.contains r then
      match As, bs with
      | A_pipe :: A_main :: As', b_pipe :: b_main :: bs' =>
        let srcTys := fd.mainOutDataTysDagPanicAt r
        let tgtTys := A_main.allOutSlotData.map Prod.snd ++ A_main.childOutTys
        let b_main' :=
          if srcTys == tgtTys then b_main else wrapNestedMainBack srcTys tgtTys b_main
        bindCallPanicBacksDagAux fd rs As' bs'
          ((ρ.setBack A_pipe.absId b_pipe).setBack A_main.absId b_main')
      | _, _ => none
    else
      match As, bs with
      | A :: As', b :: bs' =>
        let srcTys := fd.mainOutDataTysDagPanicAt r
        let tgtTys := A.allOutSlotData.map Prod.snd ++ A.childOutTys
        let b' := if srcTys == tgtTys then b else wrapNestedMainBack srcTys tgtTys b
        bindCallPanicBacksDagAux fd rs As' bs' (ρ.setBack A.absId b')
      | _, _ => none
  | _, _, _, _ => none

/-- Bind Stage 2b DAG panic-edge `BackClosure E`s in `backs` onto `As_panic`. -/
def bindCallPanicBacksDagFor {E : Effect} (fd : FunDecl) (As_panic : List RegionAbs)
    (backs : List (BackClosure E)) (ρ : SemEnv E) : Option (SemEnv E) :=
  bindCallPanicBacksDagAux fd fd.regions As_panic backs ρ

/-- Execute the normal-return branch of a Stage 2b DAG call once `dv_ret` and `backs` arrive. -/
def runCallDagOkBranch {E : Effect} {R : Type} (Ω : State) (dest : Place) (fd : FunDecl)
    (As : List RegionAbs) (v_out : Val) (dv_ret : DataVal) (backs : List (BackClosure E))
    (k : ContITree E R) (ρ : SemEnv E) : ITree (BaseE ⊕ₑ E) R :=
  let runCont (ρ_backs : SemEnv E) : ITree (BaseE ⊕ₑ E) R :=
    bindValSymsValITree (v_out.expandShrLoans As) dv_ret
      (fun ρ_sym =>
        ITree.bind (translatePlaceUpdateITree Ω dest (fun _ => .ret dv_ret) ρ_sym)
          fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
      ρ_backs
  if fd.hasNonStaticMutSignature then
    match bindCallBacksDagFor fd As backs ρ with
    | some ρ_backs => runCont ρ_backs
    | none => ITree.ub
  else
    runCont (bindDefaultCallBacks As ρ)

/-- Continuation transformer for 1-branch non-panicking `SymEvalStmtITree.callSymbolicDag`. -/
def applyCallSymbolicDagITree {E : Effect} {R : Type} (fnEnv : FnEnv E) (Ω : State)
    (dest : Place) (fnName : FunName) (args : List Operand) (fd : FunDecl)
    (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R) :
    ContITree E R :=
  let k_call : ContITree E R := fun ρ =>
    ITree.bind (EvalArgsListITree Ω args ρ) fun argVals =>
      match fnEnv fnName with
      | none => ITree.ub
      | some fnSem =>
        ITree.bind (ITree.later (fnSem argVals)) fun
          | .inl (dv_ret, backs) =>
            runCallDagOkBranch Ω dest fd As v_out dv_ret backs k ρ
          | .inr _ => ITree.ub
  if v_p.isBot then k_call
  else fun ρ => ITree.bind (translatePlaceITree Ω dest ρ) fun dv_p => k_call (ρ.setVar (.anon u) dv_p)

abbrev applyCallSymbolicNoPanicDagITree := @applyCallSymbolicDagITree

/-- Continuation transformer for `SymEvalStmtITree.callSymbolicDagWithPanic` (Stage 2b general DAG calls). -/
def applyCallSymbolicDagWithPanicITree {E : Effect} {R : Type}
    (fnEnv : FnEnv E) (Ω₀ : State) (dest : Place) (fnName : FunName)
    (args : List Operand) (fd : FunDecl)
    (As_ok As_panic : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (k_ok k_unw : ContITree E R) : ContITree E R :=
  fun ρ =>
    ITree.bind (EvalArgsListITree Ω₀ args ρ) fun argVals =>
      match fnEnv fnName with
      | none => ITree.ub
      | some f_sem =>
        ITree.bind (ITree.later (f_sem argVals)) fun
          | .inl (dv_ret, okBacks) =>
            let runOk (ρ_base : SemEnv E) :=
              runCallDagOkBranch Ω₀ dest fd As_ok v_out dv_ret okBacks k_ok ρ_base
            if v_p.isBot then runOk ρ
            else ITree.bind (translatePlaceITree Ω₀ dest ρ) fun dv_p =>
              runOk (ρ.setVar (.anon u) dv_p)
          | .inr panicBacks =>
            if fd.hasNonStaticMutSignature then
              match bindCallPanicBacksDagFor fd As_panic panicBacks ρ with
              | some ρ_p => k_unw ρ_p
              | none => ITree.ub
            else
              k_unw (bindDefaultCallBacks As_panic ρ)

mutual

/-- Symbolic multi-path statement evaluation `prog; fnEnv ⊢ Ω ⊢ s ⇝ (S, K) ⇓ k`. -/
inductive SymEvalStmtITree {E : Effect} (prog : Prog) (fnEnv : FnEnv E) :
    ∀ {R : Type}, State → Stmt → List (Outcome × State) → List (ContITree E R) → ContITree E R → Prop where
  | reorg {Ω₀ Ω₁ : State} {s : Stmt} {S : List (Outcome × State)} {R : Type}
      {K : List (ContITree E R)} {k₀ k₁ : ContITree E R}
      (hreorg : ReorgITree Ω₀ Ω₁ k₁ k₀) (heval : SymEvalStmtITree prog fnEnv Ω₁ s S K k₁) :
      SymEvalStmtITree prog fnEnv Ω₀ s S K k₀
  | skip (Ω : State) {R : Type} (k : ContITree E R) : SymEvalStmtITree prog fnEnv Ω .skip [(.unit, Ω)] [k] k
  | seq {Ω : State} {s₀ s₁ : Stmt} {S₀ S : List (Outcome × State)} {R : Type}
      {K₀ K : List (ContITree E R)} {k₀ : ContITree E R}
      (heval₀ : SymEvalStmtITree prog fnEnv Ω s₀ S₀ K₀ k₀) (hcont : SymEvalContITree prog fnEnv S₀ s₁ S K K₀) :
      SymEvalStmtITree prog fnEnv Ω (.seq s₀ s₁) S K k₀
  | ifTrue {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {R : Type}
      {K : List (ContITree E R)} {k : ContITree E R} (hcond : EvalOp .llbcSharp Ω op .true Ω')
      (heval : SymEvalStmtITree prog fnEnv Ω' s₀ S K k) (htys : Ω.envTypesPreserved Ω' = Bool.true := by decide) :
      SymEvalStmtITree prog fnEnv Ω (.ite op s₀ s₁) S K k
  | ifFalse {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {R : Type}
      {K : List (ContITree E R)} {k : ContITree E R} (hcond : EvalOp .llbcSharp Ω op .false Ω')
      (heval : SymEvalStmtITree prog fnEnv Ω' s₁ S K k) (htys : Ω.envTypesPreserved Ω' = Bool.true := by decide) :
      SymEvalStmtITree prog fnEnv Ω (.ite op s₀ s₁) S K k
  | ifSymbolic {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId} {s₀ s₁ : Stmt}
      {S₀ S₁ : List (Outcome × State)} {R : Type} {K₀ K₁ : List (ContITree E R)} {k₀ k₁ : ContITree E R}
      (hcond : EvalOp .llbcSharp Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
      (heval₀ : SymEvalStmtITree prog fnEnv (Ω'.substSym σ .true) s₀ S₀ K₀ k₀)
      (heval₁ : SymEvalStmtITree prog fnEnv (Ω'.substSym σ .false) s₁ S₁ K₁ k₁)
      (htys : Ω.envTypesPreserved Ω' = Bool.true := by decide) :
      SymEvalStmtITree prog fnEnv Ω (.ite op s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁)
        (fun ρ => ITree.bind (translateOperandITree Ω op ρ) fun
          | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub)
  | matchSum {Ω : State} {p : Place} {s₀ s₁ s : Stmt} {v : Val} {S : List (Outcome × State)} {R : Type}
      {K : List (ContITree E R)} {k : ContITree E R}
      (hread : ReadPlace Ω .imm p v) (hbranch : MatchBranch v s₀ s₁ s) (heval : SymEvalStmtITree prog fnEnv Ω s S K k) :
      SymEvalStmtITree prog fnEnv Ω (.matchSum p s₀ s₁) S K k
  | matchSymbolic {Ω : State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
      {S₀ S₁ : List (Outcome × State)} {R : Type} {K₀ K₁ : List (ContITree E R)} {k₀ k₁ : ContITree E R}
      (hread : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
      (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
      (heval₀ : SymEvalStmtITree prog fnEnv (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀ K₀ k₀)
      (heval₁ : SymEvalStmtITree prog fnEnv (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁ K₁ k₁) :
      SymEvalStmtITree prog fnEnv Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁)
        (fun ρ => ITree.bind (translatePlaceITree Ω p ρ) fun
          | .inl dv => k₀ (ρ.setVar (.sym σ₀) dv) | .inr dv => k₁ (ρ.setVar (.sym σ₁) dv) | _ => ITree.ub)
  | output {Ω : State} {p : Place} {v v' : Val} {R : Type} {k : ContITree E R}
      (hread : ReadPlace Ω .imm p v) (hcopy : CopyVal .llbcSharp Ω v v') :
      SymEvalStmtITree prog fnEnv Ω (.output p) [(.unit, Ω)] [k] k
  | assign {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed} {R : Type} {k : ContITree E R}
      (hrv : EvalRval .llbcSharp Ω rv v Ω') (hres : ResolvePlace Ω' .mut p h) (hlook : Ω'.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω'.update h v = some Ω'')
      (hfresh : Ω'' (.unnamed u) = none) (hsize_p : v_p.sizeof = p.ty.sizeof := by rfl)
      (hsize_v : v.sizeof = p.ty.sizeof := by rfl) (htys_rv : Ω.envTypesPreserved Ω' = Bool.true := by decide)
      (hty_v : EqUpToRegions (stateValTy Ω' v) p.ty := by first | exact .refl _ | decide | assumption)
      (hty_p : (v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTyData (stateValTy Ω' v_p) = eraseTyData p.ty := by
        intro _; first | rfl | decide | assumption)
      (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v.ty v_p.ty := by
        intro _; first | exact .refl _ | decide | assumption) :
      SymEvalStmtITree prog fnEnv Ω (.assign p rv) [(.unit, Ω''.set (.unnamed u) v_p)] [k]
        (applyAssignITree Ω p rv v v_p u k)
  | ret (Ω : State) {R : Type} (k : ContITree E R) : SymEvalStmtITree prog fnEnv Ω .ret [(.ret, Ω)] [k] k
  | panic (Ω : State) {R : Type} (k : ContITree E R) : SymEvalStmtITree prog fnEnv Ω .panic [(.panic, Ω)] [k] k
  | abort (Ω : State) {R : Type} : SymEvalStmtITree prog fnEnv (R := R) Ω .abort [] [] (fun _ => ITree.abort)
  | brk (Ω : State) (i : Nat) {R : Type} (k : ContITree E R) : SymEvalStmtITree prog fnEnv Ω (.brk i) [(.brk i, Ω)] [k] k
  | cont (Ω : State) (i : Nat) {R : Type} (k : ContITree E R) : SymEvalStmtITree prog fnEnv Ω (.cont i) [(.cont i, Ω)] [k] k
  | loop {Ω : State} {s : Stmt} {S_body S : List (Outcome × State)} {R : Type}
      {K_body K : List (ContITree E R)} {k_body : ContITree E R}
      (hbody : SymEvalStmtITree prog fnEnv Ω s S_body K_body k_body) (hcont : SymEvalLoopContITree prog fnEnv S_body s S K K_body) :
      SymEvalStmtITree prog fnEnv Ω (.loop s) S K k_body
  | callSymbolic {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {fnName : FunName} {args : List Operand}
      {onUnwind : Stmt} {fd : FunDecl}
      {argVals : List Val} {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed} {R : Type} {k : ContITree E R}
      (hfd : prog.findFun? fnName = some fd) (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
      (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
      (habs : Ω_abs = Ω_n.pushAbsList As)
      (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω_abs.update h v_out = some Ω')
      (hfresh : Ω' (.unnamed u) = none) (hsize_p : v_p.sizeof = dest.ty.sizeof := by rfl)
      (hsize_v : v_out.sizeof = dest.ty.sizeof := by rfl) (htys_args : Ω₀.envTypesPreserved Ω_n = Bool.true := by decide)
      (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions := by decide)
      (hty_out : EqUpToRegions (stateValTy Ω_abs v_out) dest.ty := by first | exact .refl _ | decide | assumption)
      (hty_p : (v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTyData (stateValTy Ω_abs v_p) = eraseTyData dest.ty := by
        intro _; first | rfl | decide | assumption)
      (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v_out.ty v_p.ty := by
        intro _; first | exact .refl _ | decide | assumption)
      (hchild_call : (As.filter (!·.isStatic)).map RegionAbs.childOutTys = fd.callExpectedChildTys)
      (hnoPureShr_call : ∀ A ∈ As, A.noPureShr =
        (if A.isStatic then Bool.false
         else if fd.nestedInnerRegions.isEmpty then !fd.isPureShrCallee
         else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) := by decide)
      (houtlives : fd.outlives = [] := by decide) :
      SymEvalStmtITree prog fnEnv Ω₀ (.call dest fnName args onUnwind) [(.unit, Ω'.set (.unnamed u) v_p)] [k]
        (applyCallSymbolicITree fnEnv Ω₀ dest fnName args fd As v_out v_p u k)
  | callSymbolicDag {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {fnName : FunName} {args : List Operand}
      {onUnwind : Stmt} {fd : FunDecl}
      {argVals : List Val} {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed} {R : Type} {k : ContITree E R}
      (hfd : prog.findFun? fnName = some fd) (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
      (hinst : InstSigDag Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.outlives As v_out)
      (habs : Ω_abs = Ω_n.pushAbsList As)
      (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω_abs.update h v_out = some Ω')
      (hfresh : Ω' (.unnamed u) = none) (hsize_p : v_p.sizeof = dest.ty.sizeof := by rfl)
      (hsize_v : v_out.sizeof = dest.ty.sizeof := by rfl) (htys_args : Ω₀.envTypesPreserved Ω_n = Bool.true := by decide)
      (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions := by decide)
      (hty_out : EqUpToRegions (stateValTy Ω_abs v_out) dest.ty := by first | exact .refl _ | decide | assumption)
      (hty_p : (v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTyData (stateValTy Ω_abs v_p) = eraseTyData dest.ty := by
        intro _; first | rfl | decide | assumption)
      (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v_out.ty v_p.ty := by
        intro _; first | exact .refl _ | decide | assumption)
      (hchild_call : (As.filter (!·.isStatic)).map RegionAbs.childOutTys = fd.callExpectedChildTysDag)
      (hedge_call : (As.filter (!·.isStatic)).map (fun A => A.edgeOutTys.map Prod.snd) = fd.callExpectedEdgeTysDag)
      (hnoPureShr_call : ∀ A ∈ As, A.noPureShr =
        (if A.isStatic then Bool.false else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) := by decide) :
      SymEvalStmtITree prog fnEnv Ω₀ (.call dest fnName args onUnwind) [(.unit, Ω'.set (.unnamed u) v_p)] [k]
        (applyCallSymbolicDagITree fnEnv Ω₀ dest fnName args fd As v_out v_p u k)
  | callSymbolicWithPanic {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {fnName : FunName}
      {args : List Operand} {onUnwind : Stmt} {fd : FunDecl}
      {argVals : List Val} {As_ok As_panic : List RegionAbs} {v_out v_p : Val}
      {h : Hole} {u : Unnamed} {S_unw : List (Outcome × State)} {R : Type}
      {K_unw : List (ContITree E R)} {k_ok k_unw : ContITree E R}
      (hfd : prog.findFun? fnName = some fd) (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
      (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As_ok v_out)
      (habs : Ω_abs = Ω_n.pushAbsList As_ok)
      (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω_abs.update h v_out = some Ω')
      (hfresh : Ω' (.unnamed u) = none) (hsize_p : v_p.sizeof = dest.ty.sizeof := by rfl)
      (hsize_v : v_out.sizeof = dest.ty.sizeof := by rfl) (htys_args : Ω₀.envTypesPreserved Ω_n = Bool.true := by decide)
      (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions := by decide)
      (hty_out : EqUpToRegions (stateValTy Ω_abs v_out) dest.ty := by first | exact .refl _ | decide | assumption)
      (hty_p : (v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTyData (stateValTy Ω_abs v_p) = eraseTyData dest.ty := by
        intro _; first | rfl | decide | assumption)
      (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v_out.ty v_p.ty := by
        intro _; first | exact .refl _ | decide | assumption)
      (hchild_call : (As_ok.filter (!·.isStatic)).map RegionAbs.childOutTys = fd.callExpectedChildTys)
      (hnoPureShr_call : ∀ A ∈ As_ok, A.noPureShr =
        (if A.isStatic then Bool.false
         else if fd.nestedInnerRegions.isEmpty then !fd.isPureShrCallee
         else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) := by decide)
      (houtlives : fd.outlives = [] := by decide)
      (hinst_panic : InstSigPanic Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As_panic)
      (hchild_panic : As_panic.map RegionAbs.childOutTys = fd.callExpectedChildTysPanic)
      (hnoPureShr_panic : ∀ A ∈ As_panic, A.noPureShr =
        (if fd.nestedInnerRegions.isEmpty then !fd.isPureShrCallee
         else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) := by decide)
      (hunw : SymEvalStmtITree prog fnEnv (Ω_n.pushAbsList As_panic) onUnwind S_unw K_unw k_unw) :
      SymEvalStmtITree prog fnEnv Ω₀ (.call dest fnName args onUnwind)
        ((.unit, Ω'.set (.unnamed u) v_p) :: S_unw) (k_ok :: K_unw)
        (applyCallSymbolicWithPanicITree fnEnv Ω₀ dest fnName args fd As_ok As_panic v_out v_p u k_ok k_unw)
  | callSymbolicDagWithPanic {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {fnName : FunName}
      {args : List Operand} {onUnwind : Stmt} {fd : FunDecl}
      {argVals : List Val} {As_ok As_panic : List RegionAbs} {v_out v_p : Val}
      {h : Hole} {u : Unnamed} {S_unw : List (Outcome × State)} {R : Type}
      {K_unw : List (ContITree E R)} {k_ok k_unw : ContITree E R}
      (hfd : prog.findFun? fnName = some fd) (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
      (hinst : InstSigDag Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.outlives As_ok v_out)
      (habs : Ω_abs = Ω_n.pushAbsList As_ok)
      (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω_abs.update h v_out = some Ω')
      (hfresh : Ω' (.unnamed u) = none) (hsize_p : v_p.sizeof = dest.ty.sizeof := by rfl)
      (hsize_v : v_out.sizeof = dest.ty.sizeof := by rfl) (htys_args : Ω₀.envTypesPreserved Ω_n = Bool.true := by decide)
      (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions := by decide)
      (hty_out : EqUpToRegions (stateValTy Ω_abs v_out) dest.ty := by first | exact .refl _ | decide | assumption)
      (hty_p : (v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTyData (stateValTy Ω_abs v_p) = eraseTyData dest.ty := by
        intro _; first | rfl | decide | assumption)
      (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v_out.ty v_p.ty := by
        intro _; first | exact .refl _ | decide | assumption)
      (hchild_call : (As_ok.filter (!·.isStatic)).map RegionAbs.childOutTys = fd.callExpectedChildTysDag)
      (hedge_call : (As_ok.filter (!·.isStatic)).map (fun A => A.edgeOutTys.map Prod.snd) = fd.callExpectedEdgeTysDag)
      (hnoPureShr_call : ∀ A ∈ As_ok, A.noPureShr =
        (if A.isStatic then Bool.false else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) := by decide)
      (hinst_panic : InstSigDagPanic Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.outlives As_panic)
      (hchild_panic : As_panic.map RegionAbs.childOutTys = fd.callExpectedChildTysDagPanic)
      (hedge_panic : As_panic.map (fun A => A.edgeOutTys.map Prod.snd) = fd.callExpectedEdgeTysDagPanic)
      (hnoPureShr_panic : ∀ A ∈ As_panic, A.noPureShr =
        (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) := by decide)
      (hunw : SymEvalStmtITree prog fnEnv (Ω_n.pushAbsList As_panic) onUnwind S_unw K_unw k_unw) :
      SymEvalStmtITree prog fnEnv Ω₀ (.call dest fnName args onUnwind)
        ((.unit, Ω'.set (.unnamed u) v_p) :: S_unw) (k_ok :: K_unw)
        (applyCallSymbolicDagWithPanicITree fnEnv Ω₀ dest fnName args fd As_ok As_panic v_out v_p u k_ok k_unw)
  | expandSymSum {Ω Ω_mid₀ Ω_mid₁ : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
      {s : Stmt} {S₀ S₁ : List (Outcome × State)} {R : Type}
      {K₀ K₁ : List (ContITree E R)} {k₀ k₁ : ContITree E R}
      (hlook : Ω.lookup h = some (.symB σ (.sum τ₀ τ₁)))
      (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
      (hupd₀ : Ω.update h (.left (Val.mkSym σ₀ τ₀) τ₁) = some Ω_mid₀)
      (hupd₁ : Ω.update h (.right (Val.mkSym σ₁ τ₁) τ₀) = some Ω_mid₁)
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide)
      (heval₀ : SymEvalStmtITree prog fnEnv (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀) s S₀ K₀ k₀)
      (heval₁ : SymEvalStmtITree prog fnEnv (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁) s S₁ K₁ k₁)
      (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true := by decide) :
      SymEvalStmtITree prog fnEnv Ω s (S₀ ++ S₁) (K₀ ++ K₁)
        (applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁)
  | join {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)} {R : Type} {K₀ K : List (ContITree E R)} {k : ContITree E R}
      (heval : SymEvalStmtITree prog fnEnv Ω s S₀ K₀ k) (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
      (hjoin : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧ StateRelITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
      (hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀', ∃ k₁ k₀ : ContITree E R, (r, Ω₀') ∈ S₀ ∧ StateRelITree Ω₀' Ω₁ k₁ k₀) :
      SymEvalStmtITree prog fnEnv Ω s S K k
  | loopFixpoint {Ω₀ Ω_inv : State} {s : Stmt} {S_body S_exit S : List (Outcome × State)}
      {K_body : List (ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))} {R : Type} {K_exit K : List (ContITree E R)}
      {k_body : ContITree E (SemEnv E ⊕ (Nat × SemEnv E))} {k_loop : ContITree E R}
      (hinit : StateRelITree Ω₀ Ω_inv (fun ρ => buildLoopITree k_body K_exit (ρ.restrictToState Ω_inv)) k_loop)
      (hbody : SymEvalStmtITree prog fnEnv Ω_inv s S_body K_body k_body) (hlen_body : S_body.length = K_body.length)
      (hinv : ∀ (i : Nat) (hi : i < S_body.length),
        ((S_body[i]'hi).1 = .cont 0 ∧
          StateRelITree (S_body[i]'hi).2 Ω_inv (fun ρ => .ret (.inl (ρ.restrictToState Ω_inv))) (K_body[i]'(by omega))) ∨
        (∃ (j : Nat) (hj : j < S_exit.length), S_body[i]'hi = S_exit[j]'hj ∧
          K_body[i]'(by omega) = fun ρ => .ret (.inr (j, ρ.restrictToState (S_exit[j]'hj).2))))
      (hexit : ∀ r Ω', (r, Ω') ∈ S_exit → (r, Ω') ∈ S_body) (hcont : SymEvalLoopContITree prog fnEnv S_exit s S K K_exit) :
      SymEvalStmtITree prog fnEnv Ω₀ (.loop s) S K k_loop
  | postReorg {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)} {R : Type} {K₀ K : List (ContITree E R)} {k : ContITree E R}
      (heval : SymEvalStmtITree prog fnEnv Ω s S₀ K₀ k) (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
      (hreorg : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧ ReorgITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
      (hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀', ∃ k₁ k₀ : ContITree E R, (r, Ω₀') ∈ S₀ ∧ ReorgITree Ω₀' Ω₁ k₁ k₀) :
      SymEvalStmtITree prog fnEnv Ω s S K k
  | congr {Ω : State} {s : Stmt} {S : List (Outcome × State)} {R : Type} {K : List (ContITree E R)} {k k' : ContITree E R}
      (heval : SymEvalStmtITree prog fnEnv Ω s S K k) (heq : ∀ ρ, k' ρ = k ρ) :
      SymEvalStmtITree prog fnEnv Ω s S K k'

/-- Sequential continuation helper for `SymEvalStmtITree`. -/
inductive SymEvalContITree {E : Effect} (prog : Prog) (fnEnv : FnEnv E) :
    ∀ {R : Type}, List (Outcome × State) → Stmt → List (Outcome × State) →
      List (ContITree E R) → List (ContITree E R) → Prop where
  | nil (s₁ : Stmt) {R : Type} :
      SymEvalContITree prog fnEnv (R := R) [] s₁ [] [] []
  | consUnit {Ω : State} {rest S₁ S_rest : List (Outcome × State)} {s₁ : Stmt} {R : Type}
      {K₁ K_rest K₀_rest : List (ContITree E R)} {k_unit : ContITree E R}
      (heval₁ : SymEvalStmtITree prog fnEnv Ω s₁ S₁ K₁ k_unit)
      (hrest : SymEvalContITree prog fnEnv rest s₁ S_rest K_rest K₀_rest) :
      SymEvalContITree prog fnEnv ((.unit, Ω) :: rest) s₁ (S₁ ++ S_rest) (K₁ ++ K_rest) (k_unit :: K₀_rest)
  | consNonUnit {r : Outcome} {Ω : State} {rest S_rest : List (Outcome × State)} {s₁ : Stmt} {R : Type}
      {K_rest K₀_rest : List (ContITree E R)} {k : ContITree E R} (hr : r ≠ .unit)
      (hrest : SymEvalContITree prog fnEnv rest s₁ S_rest K_rest K₀_rest) :
      SymEvalContITree prog fnEnv ((r, Ω) :: rest) s₁ ((r, Ω) :: S_rest) (k :: K_rest) (k :: K₀_rest)

/-- Loop continuation helper for `SymEvalStmtITree`. -/
inductive SymEvalLoopContITree {E : Effect} (prog : Prog) (fnEnv : FnEnv E) :
    ∀ {R : Type}, List (Outcome × State) → Stmt → List (Outcome × State) →
      List (ContITree E R) → List (ContITree E R) → Prop where
  | nil (s : Stmt) {R : Type} :
      SymEvalLoopContITree prog fnEnv (R := R) [] s [] [] []
  | consBreakInner {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_rest K_exit_rest : List (ContITree E R)} {k : ContITree E R}
      (hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContITree prog fnEnv ((.brk 0, Ω) :: rest) s ((.unit, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)
  | consBreakOuter {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_rest K_exit_rest : List (ContITree E R)} {k : ContITree E R}
      (hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContITree prog fnEnv ((.brk (i + 1), Ω) :: rest) s ((.brk i, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)
  | consContinueInner {Ω : State} {rest S_loop S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_loop K_rest K_exit_rest : List (ContITree E R)} {k_loop : ContITree E R}
      (hloop : SymEvalStmtITree prog fnEnv Ω (.loop s) S_loop K_loop k_loop)
      (hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContITree prog fnEnv ((.cont 0, Ω) :: rest) s (S_loop ++ S_rest) (K_loop ++ K_rest) (k_loop :: K_exit_rest)
  | consContinueOuter {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_rest K_exit_rest : List (ContITree E R)} {k : ContITree E R}
      (hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContITree prog fnEnv ((.cont (i + 1), Ω) :: rest) s ((.cont i, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)
  | consPanic {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_rest K_exit_rest : List (ContITree E R)} {k : ContITree E R}
      (hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContITree prog fnEnv ((.panic, Ω) :: rest) s ((.panic, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)
  | consReturn {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_rest K_exit_rest : List (ContITree E R)} {k : ContITree E R}
      (hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContITree prog fnEnv ((.ret, Ω) :: rest) s ((.ret, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)

end

@[match_pattern] abbrev SymEvalStmtITree.callSymbolicNoPanic := @SymEvalStmtITree.callSymbolic
@[match_pattern] abbrev SymEvalStmtITree.callSymbolicNoPanicDag := @SymEvalStmtITree.callSymbolicDag

mutual

theorem SymEvalStmtITree.length_eq {E : Effect} {prog : Prog} {fnEnv : FnEnv E} {Ω : State}
    {s : Stmt} {S : List (Outcome × State)} {R : Type} {K : List (ContITree E R)} {k : ContITree E R}
    (h : SymEvalStmtITree prog fnEnv Ω s S K k) : S.length = K.length :=
  match h with
  | .reorg _ heval => SymEvalStmtITree.length_eq heval
  | .skip _ _ => rfl
  | .seq _ hcont => (SymEvalContITree.length_eq hcont).2
  | .ifTrue _ heval _ => SymEvalStmtITree.length_eq heval
  | .ifFalse _ heval _ => SymEvalStmtITree.length_eq heval
  | .ifSymbolic _ _ heval₀ heval₁ _ => by
    simp [SymEvalStmtITree.length_eq heval₀, SymEvalStmtITree.length_eq heval₁]
  | .matchSum _ _ heval => SymEvalStmtITree.length_eq heval
  | .matchSymbolic _ _ _ _ heval₀ heval₁ => by
    simp [SymEvalStmtITree.length_eq heval₀, SymEvalStmtITree.length_eq heval₁]
  | .output _ _ => rfl
  | .assign _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | .ret _ _ => rfl
  | .panic _ _ => rfl
  | .abort _ => rfl
  | .brk _ _ _ => rfl
  | .cont _ _ _ => rfl
  | .loop _ hcont => (SymEvalLoopContITree.length_eq hcont).2
  | .callSymbolic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | .callSymbolicDag _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | .callSymbolicWithPanic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hunw => by
    simp [SymEvalStmtITree.length_eq hunw]
  | .callSymbolicDagWithPanic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hunw => by
    simp [SymEvalStmtITree.length_eq hunw]
  | .expandSymSum _ _ _ _ _ _ heval₀ heval₁ _ => by
    have ih₀ := SymEvalStmtITree.length_eq heval₀
    have ih₁ := SymEvalStmtITree.length_eq heval₁
    simp [ih₀, ih₁]
  | .join _ _ hlen _ _ => hlen
  | .loopFixpoint _ _ _ _ _ hcont => (SymEvalLoopContITree.length_eq hcont).2
  | .postReorg _ _ hlen _ _ => hlen
  | .congr heval _ => SymEvalStmtITree.length_eq heval

theorem SymEvalContITree.length_eq {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {S₀ S : List (Outcome × State)} {s₁ : Stmt} {R : Type} {K K₀ : List (ContITree E R)}
    (h : SymEvalContITree prog fnEnv S₀ s₁ S K K₀) :
    S₀.length = K₀.length ∧ S.length = K.length :=
  match h with
  | .nil _ => ⟨rfl, rfl⟩
  | .consUnit heval₁ hrest =>
    let ih₁ := SymEvalStmtITree.length_eq heval₁
    let ⟨ih_s₀, ih_s⟩ := SymEvalContITree.length_eq hrest
    ⟨by simp [ih_s₀], by simp [ih₁, ih_s]⟩
  | .consNonUnit _ hrest =>
    let ⟨ih_s₀, ih_s⟩ := SymEvalContITree.length_eq hrest
    ⟨by simp [ih_s₀], by simp [ih_s]⟩

theorem SymEvalLoopContITree.length_eq {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {S_exit S : List (Outcome × State)} {s : Stmt} {R : Type} {K K_exit : List (ContITree E R)}
    (h : SymEvalLoopContITree prog fnEnv S_exit s S K K_exit) :
    S_exit.length = K_exit.length ∧ S.length = K.length :=
  match h with
  | .nil _ => ⟨rfl, rfl⟩
  | .consBreakInner hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContITree.length_eq hrest; ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consBreakOuter hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContITree.length_eq hrest; ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consContinueInner hloop hrest =>
    let ih_loop := SymEvalStmtITree.length_eq hloop
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContITree.length_eq hrest; ⟨by simp [ih₁], by simp [ih_loop, ih₂]⟩
  | .consContinueOuter hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContITree.length_eq hrest; ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consPanic hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContITree.length_eq hrest; ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consReturn hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContITree.length_eq hrest; ⟨by simp [ih₁], by simp [ih₂]⟩

end

/-- Wrap a body continuation `k_body` with initial bindings induced by `InitSym`:
    1. Parameter variables `.prog x_i` from `argVals`.
    2. Symbolic variables `.sym σ` inside `(v_param.expandShrLoans As)` from `argVals`.
    3. Backward closures for each `absId ∈ absIds` (`fun _ => .ret []` for `'static`
       abstractions and `fun vals => .ret vals` otherwise). -/
def initSymWrapITree {E : Effect} (fd : FunDecl) (absIds : List AbsId)
    (paramVals : List Val) (As : List RegionAbs)
    (k_body : ContITree E (FnOutcome E)) : FnSem E :=
  fun argVals =>
    let k_withAbs : ContITree E (FnOutcome E) := fun ρ =>
      let ρ_abs := absIds.foldl (fun acc absId =>
        let b : BackClosure E :=
          if (As.find? (·.absId == absId)).any RegionAbs.isStatic then
            fun _ => .ret []
          else
            fun vals => .ret vals
        acc.setBack absId b) ρ
      k_body ρ_abs
    let k_syms : ContITree E (FnOutcome E) :=
      (paramVals.zip argVals).foldr (fun (v_param, dv_param) acc =>
        bindValSymsValITree (v_param.expandShrLoans As) dv_param acc) k_withAbs
    let ρ_params : SemEnv E :=
      ((fd.params.map Prod.fst).zip argVals).foldl
        (fun acc (x, dv) => acc.setVar (.prog x) dv) SemEnv.empty
    k_syms ρ_params

/-- Look up the list of `BackClosure E`s for `absIds` in `ρ`, returning `none` if any is unbound. -/
def lookupBacksITree {E : Effect} (ρ : SemEnv E) : List AbsId → Option (List (BackClosure E))
  | [] => some []
  | id :: ids =>
    match ρ.getBack id, lookupBacksITree ρ ids with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- Normalize returned backward closures onto each region's `mutBorrowDataTysAt` canonical domain. -/
def normalizeFinalBacks {E : Effect} (fd : FunDecl) (backs : List (BackClosure E)) :
    List (BackClosure E) :=
  if backs.length = fd.regions.length then
    (fd.regions.zip backs).map (fun (r, b) => normalizeBackIn (fd.retTy.mutBorrowDataTysAt r) b)
  else
    backs

theorem normalizeFinalBacksAux_wrapBackTuple {E : Effect} (fd : FunDecl)
    (rs : List RegionVar) (bs : EraseBackTuple E fd rs) :
    (rs.zip (wrapBackTuple fd rs bs)).map
      (fun (r, b) => normalizeBackIn (fd.retTy.mutBorrowDataTysAt r) b) =
      wrapBackTuple fd rs bs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => simp [wrapBackTuple]
    | cons r₁ rs' =>
      rcases bs with ⟨b, bs'⟩
      simp [wrapBackTuple, ih bs']

@[simp]
theorem normalizeFinalBacks_wrapBackTuple {E : Effect} (fd : FunDecl)
    (bs : EraseBackTuple E fd fd.regions) :
    normalizeFinalBacks fd (wrapBackTuple fd fd.regions bs) = wrapBackTuple fd fd.regions bs := by
  have hlen : (wrapBackTuple fd fd.regions bs).length = fd.regions.length := by
    generalize fd.regions = rs at bs ⊢
    induction rs with
    | nil => rfl
    | cons _ rs ih => cases rs with | nil => rfl | cons _ _ => simp [wrapBackTuple, ih bs.2]
  simp [normalizeFinalBacks, hlen, normalizeFinalBacksAux_wrapBackTuple]

/-- Normalize panic-edge backward closures onto each region's `[]` (`Unit`) canonical domain. -/
def normalizeFinalBacksPanic {E : Effect} (fd : FunDecl) (backs : List (BackClosure E)) :
    List (BackClosure E) :=
  if backs.length = fd.regions.length then
    backs.map (normalizeBackIn [])
  else
    backs

theorem normalizeFinalBacksPanicAux_wrapPanicBackTuple {E : Effect} (fd : FunDecl)
    (rs : List RegionVar) (bs : ErasePanicBackTuple E fd rs) :
    (wrapPanicBackTuple fd rs bs).map (normalizeBackIn []) =
      wrapPanicBackTuple fd rs bs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => simp [wrapPanicBackTuple]
    | cons r₁ rs' =>
      rcases bs with ⟨b, bs'⟩
      simp [wrapPanicBackTuple, ih bs']

@[simp]
theorem normalizeFinalBacksPanic_wrapPanicBackTuple {E : Effect} (fd : FunDecl)
    (bs : ErasePanicBackTuple E fd fd.regions) :
    normalizeFinalBacksPanic fd (wrapPanicBackTuple fd fd.regions bs) =
      wrapPanicBackTuple fd fd.regions bs := by
  have hlen : (wrapPanicBackTuple fd fd.regions bs).length = fd.regions.length := by
    generalize fd.regions = rs at bs ⊢
    induction rs with
    | nil => rfl
    | cons _ rs ih => cases rs with | nil => rfl | cons _ _ => simp [wrapPanicBackTuple, ih bs.2]
  simp [normalizeFinalBacksPanic, hlen, normalizeFinalBacksPanicAux_wrapPanicBackTuple]

/-- Canonical target return continuation `finalContITree fd absIds` at the final symbolic state `Ω₁`. -/
def finalContITree {E : Effect} (fd : FunDecl) (absIds : List AbsId) :
    ContITree E (FnOutcome E) :=
  fun ρ =>
    let getRet : ITree (BaseE ⊕ₑ E) DataVal :=
      if fd.retTy == .unit then .ret (.lit .unit)
      else
        match ρ.getVar (.prog fd.retVar) with
        | some dv => .ret dv
        | none => ITree.ub
    ITree.bind getRet fun dv_ret =>
      if fd.hasNonStaticMutSignature then
        match lookupBacksITree ρ absIds with
        | some backs => .ret (.inl (dv_ret, normalizeFinalBacks fd backs))
        | none => ITree.ub
      else
        .ret (.inl (dv_ret, []))

/-- Canonical target panic-exit continuation `finalContPanicITree fd absIds` at `Ω₁_p`. -/
def finalContPanicITree {E : Effect} (fd : FunDecl) (absIds : List AbsId) :
    ContITree E (FnOutcome E) :=
  fun ρ =>
    if fd.hasNonStaticMutSignature then
      match lookupBacksITree ρ absIds with
      | some backs => .ret (.inr (normalizeFinalBacksPanic fd backs))
      | none => ITree.ub
    else
      .ret (.inr [])

/-- Top-level semantic borrow-checking predicate against an internal `FnSem E`. -/
def BorrowChecksSem {E : Effect} (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl)
    (fnSem : FnSem E) : Prop :=
  ∃ absIds A_ext paramVals Ω₀ S K e_body,
    InitSym fd absIds A_ext paramVals Ω₀ ∧
    SymEvalStmtITree prog fnEnv Ω₀ fd.body S K e_body ∧
    ∃ (_ : S.length = K.length),
      fd.regionsStaticWF = Bool.true ∧
      (∀ args : EraseTuple (fd.params.map Prod.snd),
        fnSem (toDataTuple (fd.params.map Prod.snd) args) =
          initSymWrapITree fd (Ω₀.abs.map RegionAbs.absId) paramVals Ω₀.abs e_body
            (toDataTuple (fd.params.map Prod.snd) args)) ∧
      (∀ (i : Nat) (hi : i < S.length),
        (∃ Ω' Ω₁_p, S[i]'hi = (.panic, Ω') ∧
          FinalSymPanic fd absIds A_ext Ω₀ Ω' Ω₁_p ∧
          StateRelITree Ω' Ω₁_p (finalContPanicITree fd absIds) (K[i]'(by omega))) ∨
        (∃ Ω' Ω₁, S[i]'hi = (.ret, Ω') ∧
          FinalSym fd absIds A_ext Ω₀ Ω' Ω₁ ∧
          StateRelITree Ω' Ω₁ (finalContITree fd absIds) (K[i]'(by omega)))) ∧
      fd.nestedInnerRegions = []

/-- Top-level Tier 1 / Tier 2 user-facing borrow-checking predicate against `FnLean E fd`. -/
def BorrowChecksITree {E : Effect} (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl)
    (f_lean : FnLean E fd) : Prop :=
  BorrowChecksSem prog fnEnv fd (wrapFnToSem fd f_lean)

/-- Top-level Tier 3 user-facing borrow-checking predicate against `FnLeanPanic E fd`. -/
def BorrowChecksITreePanic {E : Effect} (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl)
    (f_lean : FnLeanPanic E fd) : Prop :=
  BorrowChecksSem prog fnEnv fd (wrapFnToSemPanic fd f_lean)

/-! ### Stage 1b Nested `BorrowChecksSemNested` & `BorrowChecksITreeNested` -/

/-- Expected per-abstraction input `DataTy` list aligned with `wrapBackTupleNested` / `buildNestedAbsList`. -/
def FunDecl.nestedBackInDataTysList (fd : FunDecl) : List (List DataTy) :=
  fd.regions.flatMap fun ρ =>
    if isNestedInnerRegion fd.params fd.retTy ρ then
      [fd.pipeInDataTysAt ρ, fd.mainInDataTysAt ρ]
    else
      [fd.retTy.mutBorrowDataTysAt ρ]

/-- Normalize returned backward closures onto `fd.nestedBackInDataTysList`. -/
def normalizeFinalBacksNested {E : Effect} (fd : FunDecl) (backs : List (BackClosure E)) :
    List (BackClosure E) :=
  let inTysList := fd.nestedBackInDataTysList
  if backs.length = inTysList.length then
    (inTysList.zip backs).map (fun (inTys, b) => normalizeBackIn inTys b)
  else
    backs

theorem normalizeFinalBacksNested_wrapBackTupleNested {E : Effect} (fd : FunDecl) :
    ∀ (rs : List RegionVar) (bs : EraseBackTupleNested E fd rs),
      ((rs.flatMap fun ρ =>
          if isNestedInnerRegion fd.params fd.retTy ρ then
            [fd.pipeInDataTysAt ρ, fd.mainInDataTysAt ρ]
          else
            [fd.retTy.mutBorrowDataTysAt ρ]).zip (wrapBackTupleNested fd rs bs)).map
        (fun (inTys, b) => normalizeBackIn inTys b) =
      wrapBackTupleNested fd rs bs := by
  intro rs
  induction rs with
  | nil => intro _; rfl
  | cons ρ rs ih =>
    cases rs with
    | nil =>
      intro b
      dsimp only [wrapBackTupleNested]
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases h : isNestedInnerRegion fd.params fd.retTy ρ = Bool.true
      · simp only [h, ↓reduceDIte, ↓reduceIte, List.zip_cons_cons, List.zip_nil_right,
          List.map_cons, List.map_nil, normalizeBackIn_wrapBackClosure]
      · simp only [h, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, List.zip_cons_cons,
          List.zip_nil_right, List.map_cons, List.map_nil, normalizeBackIn_wrapBackClosure]
    | cons ρ₁ rs' =>
      intro bs
      have hih := ih bs.2
      dsimp only [wrapBackTupleNested] at hih ⊢
      rw [List.flatMap_cons]
      by_cases h : isNestedInnerRegion fd.params fd.retTy ρ = Bool.true
      · simp only [h, ↓reduceDIte, ↓reduceIte, List.cons_append, List.nil_append,
          List.zip_cons_cons, List.map_cons, normalizeBackIn_wrapBackClosure]
        exact congrArg (fun tl => _ :: _ :: tl) hih
      · simp only [h, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, List.cons_append,
          List.nil_append, List.zip_cons_cons, List.map_cons, normalizeBackIn_wrapBackClosure]
        exact congrArg (fun tl => _ :: tl) hih

/-- Extract the `giveBackDataTy? R τ` sub-value from `dv : eraseTyData τ` (inverse shape of `giveBackDataTy?`). -/
def extractGiveBackDataVal? (R : List RegionVar) : Ty → DataVal → Option DataVal
  | .pair τ₀ τ₁, .pair dv₀ dv₁ =>
    match extractGiveBackDataVal? R τ₀ dv₀, extractGiveBackDataVal? R τ₁ dv₁ with
    | some a, some b => some (.pair a b)
    | some a, none => some a
    | none, some b => some b
    | none, none => none
  | .sum τ₀ τ₁, dv =>
    match giveBackDataTy? R τ₀, giveBackDataTy? R τ₁ with
    | none, none => none
    | o₀, o₁ =>
      match dv with
      | .inl dv₀ =>
        some (.inl ((extractGiveBackDataVal? R τ₀ dv₀).getD (defaultValOfDataTy (o₀.getD .unit))))
      | .inr dv₁ =>
        some (.inr ((extractGiveBackDataVal? R τ₁ dv₁).getD (defaultValOfDataTy (o₁.getD .unit))))
      | _ => none
  | .refMut ρ' _, dv => if R.contains ρ' then some dv else none
  | .adt s, .adt name mv =>
    if name == s.name then symAdtBackVal? R s (.adt name mv) else none
  | _, _ => none

/-- Extract `outerChild` `DataVal`s for `(ρ_out, ρ_in)` in lockstep with `τ.directMutDataTysAt ρ_out`.
    Returns `(childVals, remainingInVals)` matching `Ty.nestedMutInnerDataTysForOuter ρ_out ρ_in τ`. -/
def extractOuterChildFromDirectVals (ρ_out ρ_in : RegionVar) :
    Ty → List DataVal → List DataVal × List DataVal
  | .pair τ₀ τ₁, dvs =>
    let (c₀, dvs₁) := extractOuterChildFromDirectVals ρ_out ρ_in τ₀ dvs
    let (c₁, dvs₂) := extractOuterChildFromDirectVals ρ_out ρ_in τ₁ dvs₁
    (c₀ ++ c₁, dvs₂)
  | .refMut ρ' τ_in, dvs =>
    if ρ' == ρ_out then
      match dvs with
      | [] => ([], [])
      | dv :: rest =>
        if ρ' != ρ_in && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion ρ_in then
          ([(extractGiveBackDataVal? [ρ_in] τ_in dv).getD
            (defaultValOfDataTy (giveBackDataTy [ρ_in] τ_in))], rest)
        else
          ([], rest)
    else ([], dvs)
  | _, dvs => ([], dvs)

/-- Compute the `childVals` (`outerChildDataTysAt fd ρ_out`) forwarded by outer region `ρ_out`
    from its backward-closure inputs `inVals`. -/
def outerChildValsFor (fd : FunDecl) (ρ_out : RegionVar) (inVals : List DataVal) : List DataVal :=
  let paramTys := fd.params.map Prod.snd
  let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
  let outerOf := outerRegionsOfInnerTys paramTys fd.retTy
  (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ_out)).flatMap
    (fun ρ_in => (extractOuterChildFromDirectVals ρ_out ρ_in fd.retTy inVals).1)

/-- Permute `fd.mainInDataTysAt r` inputs into `A_sig[main_r].allInSlotData` slot order
    (`direct ++ links_mut ++ projMut ++ nestedMut ++ links_sym`) using `Ω₁`. -/
def permMainNestedIn (fd : FunDecl) (Ω₁ : State) (id_main : AbsId) (r : RegionVar)
    (mainIns : List DataVal) : List DataVal :=
  let nDirect := (fd.retTy.directMutDataTysAt r).length
  let nProjMut := (fd.retTy.projMutDataTysAt r).length
  let nNestedMut := (fd.retTy.nestedMutInnerDataTysAt r).length
  let nLinksMut := ((Ω₁.findAbs? id_main).map (fun A => A.loansMutData.length)).getD nDirect - nDirect
  let direct := mainIns.take nDirect
  let rest₁ := mainIns.drop nDirect
  let projMut := rest₁.take nProjMut
  let rest₂ := rest₁.drop nProjMut
  let nestedMut := rest₂.take nNestedMut
  let rem := rest₂.drop nNestedMut
  direct ++ rem.take nLinksMut ++ projMut ++ nestedMut ++ rem.drop nLinksMut

/-- Region-list worker adapting raw `FinalSym.mkNested` backward closures onto
    `fd.nestedBackInDataTysList` / `outerBackOutDataTysAt` / `pipeOutDataTysAt`.
    Notice that for `pipe_r`, `b_pipe (pipeIns.take (fd.pipeInPendLenAt r))` intentionally
    drops any inputs beyond the `fd.pipeInPendLenAt r` `inPend` prefix: `FinalSym.mkNested`
    builds `pipe_r` with `childOutTys = []` (no `childOut` slots), and under `hresLoan_indep`
    the outer-to-pipe `hv_in` child-out slot is ignored. -/
def adaptFinalBacksNestedAux {E : Effect} (fd : FunDecl) (Ω₁ : State) :
    List RegionVar → List AbsId → List (BackClosure E) → List (BackClosure E)
  | [], _, _ => []
  | r :: rs, _ :: id₁ :: ids, b_pipe :: b_main :: bs =>
    if isNestedInnerRegion fd.params fd.retTy r then
      let nRem := (fd.remSlotTysFor r).length
      let b_pipe' : BackClosure E := fun pipeIns =>
        ITree.bind (b_pipe (pipeIns.take (fd.pipeInPendLenAt r))) fun outs =>
          .ret (outs.drop nRem ++ outs.take nRem)
      let b_main' : BackClosure E := fun mainIns =>
        b_main (permMainNestedIn fd Ω₁ id₁ r mainIns)
      b_pipe' :: b_main' :: adaptFinalBacksNestedAux fd Ω₁ rs ids bs
    else
      let b_outer' : BackClosure E := fun inVals =>
        ITree.bind (b_pipe inVals) fun outVals =>
          .ret (outVals ++ outerChildValsFor fd r inVals)
      b_outer' :: adaptFinalBacksNestedAux fd Ω₁ rs (id₁ :: ids) (b_main :: bs)
  | r :: _, [_], [b_main] =>
    if isNestedInnerRegion fd.params fd.retTy r then
      [b_main]
    else
      let b_outer' : BackClosure E := fun inVals =>
        ITree.bind (b_main inVals) fun outVals =>
          .ret (outVals ++ outerChildValsFor fd r inVals)
      [b_outer']
  | _, _, bs => bs

/-- Adapt raw `FinalSym.mkNested` backward closures (`childOutTys = []`, `main_r` `allInSlotData` order)
    onto canonical Stage 1b signature domains. Reduces definitionally to `backs` when `nestedInnerRegions = []`. -/
def adaptFinalBacksNested {E : Effect} (fd : FunDecl) (Ω₁ : State)
    (allAbsIds : List AbsId) (backs : List (BackClosure E)) : List (BackClosure E) :=
  if fd.nestedInnerRegions.isEmpty then backs
  else adaptFinalBacksNestedAux fd Ω₁ fd.regions allAbsIds backs

/-- Canonical target return continuation `finalContNestedITree` for Stage 1b nested functions. -/
def finalContNestedITree {E : Effect} (fd : FunDecl) (allAbsIds : List AbsId) (Ω₁ : State) :
    ContITree E (FnOutcome E) :=
  fun ρ =>
    let getRet : ITree (BaseE ⊕ₑ E) DataVal :=
      if fd.retTy == .unit then .ret (.lit .unit)
      else
        match ρ.getVar (.prog fd.retVar) with
        | some dv => .ret dv
        | none => ITree.ub
    ITree.bind getRet fun dv_ret =>
      if fd.hasNonStaticMutSignature then
        match lookupBacksITree ρ allAbsIds with
        | some backs => .ret (.inl (dv_ret, normalizeFinalBacksNested fd (adaptFinalBacksNested fd Ω₁ allAbsIds backs)))
        | none => ITree.ub
      else
        .ret (.inl (dv_ret, []))

/-- Expected per-abstraction panic-edge input `DataTy` list aligned with `wrapPanicBackTupleNested`. -/
def FunDecl.nestedBackInDataTysPanicList (fd : FunDecl) : List (List DataTy) :=
  fd.regions.flatMap fun ρ =>
    if isNestedInnerRegion fd.params fd.retTy ρ then
      [fd.pipeInDataTysPanicAt ρ, fd.mainInDataTysPanicAt ρ]
    else
      [[]]

/-- Normalize Stage 1b panic-edge backward closures onto `fd.nestedBackInDataTysPanicList`. -/
def normalizeFinalBacksNestedPanic {E : Effect} (fd : FunDecl) (backs : List (BackClosure E)) :
    List (BackClosure E) :=
  let inTysList := fd.nestedBackInDataTysPanicList
  if backs.length = inTysList.length then
    (inTysList.zip backs).map (fun (inTys, b) => normalizeBackIn inTys b)
  else
    backs

theorem normalizeFinalBacksNestedPanic_wrapPanicBackTupleNested {E : Effect} (fd : FunDecl) :
    ∀ (rs : List RegionVar) (bs : ErasePanicBackTupleNested E fd rs),
      ((rs.flatMap fun ρ =>
          if isNestedInnerRegion fd.params fd.retTy ρ then
            [fd.pipeInDataTysPanicAt ρ, fd.mainInDataTysPanicAt ρ]
          else
            [[]]).zip (wrapPanicBackTupleNested fd rs bs)).map
        (fun (inTys, b) => normalizeBackIn inTys b) =
      wrapPanicBackTupleNested fd rs bs := by
  intro rs
  induction rs with
  | nil => intro _; rfl
  | cons ρ rs ih =>
    cases rs with
    | nil =>
      intro b
      dsimp only [wrapPanicBackTupleNested]
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases h : isNestedInnerRegion fd.params fd.retTy ρ = Bool.true
      · simp only [h, ↓reduceDIte, ↓reduceIte, List.zip_cons_cons, List.zip_nil_right,
          List.map_cons, List.map_nil, normalizeBackIn_wrapBackClosure]
      · simp only [h, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, List.zip_cons_cons,
          List.zip_nil_right, List.map_cons, List.map_nil, normalizeBackIn_wrapBackClosure]
    | cons ρ₁ rs' =>
      intro bs
      have hih := ih bs.2
      dsimp only [wrapPanicBackTupleNested] at hih ⊢
      rw [List.flatMap_cons]
      by_cases h : isNestedInnerRegion fd.params fd.retTy ρ = Bool.true
      · simp only [h, ↓reduceDIte, ↓reduceIte, List.cons_append, List.nil_append,
          List.zip_cons_cons, List.map_cons, normalizeBackIn_wrapBackClosure]
        exact congrArg (fun tl => _ :: _ :: tl) hih
      · simp only [h, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, List.cons_append,
          List.nil_append, List.zip_cons_cons, List.map_cons, normalizeBackIn_wrapBackClosure]
        exact congrArg (fun tl => _ :: tl) hih

/-- Region-list worker adapting raw `FinalSymPanic.mkNested` backward closures onto
    Stage 1b panic-edge domains (`nDirect = nProjMut = nNestedMut = 0`, `A_out_ret_pipe = []`,
    `outerChildValsPanic = []`). -/
def adaptFinalBacksNestedPanicAux {E : Effect} (fd : FunDecl) (_Ω₁_p : State) :
    List RegionVar → List AbsId → List (BackClosure E) → List (BackClosure E)
  | [], _, _ => []
  | r :: rs, absIds, backs =>
    if isNestedInnerRegion fd.params fd.retTy r then
      match absIds, backs with
      | _ :: _ :: ids, b_pipe :: b_main :: bs =>
        let b_pipe' : BackClosure E := fun pipeIns =>
          b_pipe (pipeIns.take (fd.pipeInPendLenAt r))
        b_pipe' :: b_main :: adaptFinalBacksNestedPanicAux fd _Ω₁_p rs ids bs
      | _, _ => backs
    else
      match absIds, backs with
      | _ :: ids, b_outer :: bs =>
        b_outer :: adaptFinalBacksNestedPanicAux fd _Ω₁_p rs ids bs
      | _, _ => backs

/-- Adapt raw `FinalSymPanic.mkNested` backward closures onto canonical Stage 1b panic domains. -/
def adaptFinalBacksNestedPanic {E : Effect} (fd : FunDecl) (Ω₁_p : State)
    (allAbsIds : List AbsId) (backs : List (BackClosure E)) : List (BackClosure E) :=
  if fd.nestedInnerRegions.isEmpty then backs
  else adaptFinalBacksNestedPanicAux fd Ω₁_p fd.regions allAbsIds backs

/-- Canonical target panic-exit continuation `finalContNestedPanicITree` for Stage 1b nested functions. -/
def finalContNestedPanicITree {E : Effect} (fd : FunDecl) (allAbsIds : List AbsId) (Ω₁_p : State) :
    ContITree E (FnOutcome E) :=
  fun ρ =>
    if fd.hasNonStaticMutSignature then
      match lookupBacksITree ρ allAbsIds with
      | some backs =>
        .ret (.inr (normalizeFinalBacksNestedPanic fd
          (adaptFinalBacksNestedPanic fd Ω₁_p allAbsIds backs)))
      | none => ITree.ub
    else
      .ret (.inr [])

/-- Stage 1b semantic borrow-checking predicate supporting `(pipe_ρ, main_ρ, Rem_ρ)` abstractions. -/
def BorrowChecksSemNested {E : Effect} (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl)
    (fnSem : FnSem E) : Prop :=
  ∃ absIds A_ext paramVals Ω₀ S K e_body,
    InitSym fd absIds A_ext paramVals Ω₀ ∧
    SymEvalStmtITree prog fnEnv Ω₀ fd.body S K e_body ∧
    ∃ (_ : S.length = K.length),
      fd.regionsStaticWF = Bool.true ∧
      (∀ args : EraseTuple (fd.params.map Prod.snd),
        fnSem (toDataTuple (fd.params.map Prod.snd) args) =
          initSymWrapITree fd (Ω₀.abs.map RegionAbs.absId) paramVals Ω₀.abs e_body
            (toDataTuple (fd.params.map Prod.snd) args)) ∧
      (∀ (i : Nat) (hi : i < S.length),
        (∃ Ω' Ω₁_p, S[i]'hi = (.panic, Ω') ∧
          FinalSymPanic fd absIds A_ext Ω₀ Ω' Ω₁_p ∧
          StateRelITree Ω' Ω₁_p
            (finalContNestedPanicITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_p)
            (K[i]'(by omega))) ∨
        (∃ Ω' Ω₁, S[i]'hi = (.ret, Ω') ∧
          FinalSym fd absIds A_ext Ω₀ Ω' Ω₁ ∧
          StateRelITree Ω' Ω₁
            (finalContNestedITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁)
            (K[i]'(by omega))))

/-- Stage 1b Tier 1 / Tier 2 user-facing borrow-checking predicate against `FnLeanNested E fd`. -/
def BorrowChecksITreeNested {E : Effect} (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl)
    (f_lean : FnLeanNested E fd) : Prop :=
  BorrowChecksSemNested prog fnEnv fd (wrapFnToSemNested fd f_lean)

/-- Stage 1b Tier 3 user-facing borrow-checking predicate against `FnLeanPanicNested E fd`. -/
def BorrowChecksITreePanicNested {E : Effect} (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl)
    (f_lean : FnLeanPanicNested E fd) : Prop :=
  BorrowChecksSemNested prog fnEnv fd (wrapFnToSemPanicNested fd f_lean)

/-! ### Stage 2b General DAG `BorrowChecksSemDag` & `BorrowChecksITreeDag` -/

/-- Expected per-abstraction input `DataTy` list aligned with `wrapBackTupleDag` / `buildDagAbsList`. -/
def FunDecl.dagBackInDataTysList (fd : FunDecl) : List (List DataTy) :=
  fd.regions.flatMap fun ρ =>
    if fd.nestedInnerRegionsDag.contains ρ then
      [fd.pipeInDataTysDagAt ρ, fd.mainInDataTysDagAt ρ]
    else
      [fd.mainInDataTysDagAt ρ]

/-- Normalize returned backward closures onto `fd.dagBackInDataTysList`. -/
def normalizeFinalBacksDag {E : Effect} (fd : FunDecl) (backs : List (BackClosure E)) :
    List (BackClosure E) :=
  let inTysList := fd.dagBackInDataTysList
  if backs.length = inTysList.length then
    (inTysList.zip backs).map (fun (inTys, b) => normalizeBackIn inTys b)
  else
    backs

theorem normalizeFinalBacksDag_wrapBackTupleDag {E : Effect} (fd : FunDecl) :
    ∀ (rs : List RegionVar) (bs : EraseBackTupleDag E fd rs),
      ((rs.flatMap fun ρ =>
          if fd.nestedInnerRegionsDag.contains ρ then
            [fd.pipeInDataTysDagAt ρ, fd.mainInDataTysDagAt ρ]
          else
            [fd.mainInDataTysDagAt ρ]).zip (wrapBackTupleDag fd rs bs)).map
        (fun (inTys, b) => normalizeBackIn inTys b) =
      wrapBackTupleDag fd rs bs := by
  intro rs
  induction rs with
  | nil => intro _; rfl
  | cons ρ rs ih =>
    cases rs with
    | nil =>
      intro b
      dsimp only [wrapBackTupleDag]
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases h : fd.nestedInnerRegionsDag.contains ρ = Bool.true
      · simp only [h, ↓reduceDIte, ↓reduceIte, List.zip_cons_cons, List.zip_nil_right,
          List.map_cons, List.map_nil, normalizeBackIn_wrapBackClosure]
      · simp only [h, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, List.zip_cons_cons,
          List.zip_nil_right, List.map_cons, List.map_nil, normalizeBackIn_wrapBackClosure]
    | cons ρ₁ rs' =>
      intro bs
      have hih := ih bs.2
      dsimp only [wrapBackTupleDag] at hih ⊢
      rw [List.flatMap_cons]
      by_cases h : fd.nestedInnerRegionsDag.contains ρ = Bool.true
      · simp only [h, ↓reduceDIte, ↓reduceIte, List.cons_append, List.nil_append,
          List.zip_cons_cons, List.map_cons, normalizeBackIn_wrapBackClosure]
        exact congrArg (fun tl => _ :: _ :: tl) hih
      · simp only [h, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, List.cons_append,
          List.nil_append, List.zip_cons_cons, List.map_cons, normalizeBackIn_wrapBackClosure]
        exact congrArg (fun tl => _ :: tl) hih

/-- Total `giveBackDataTyDag` defaulting to `.unit`. -/
def giveBackDataTyDag (R : List RegionVar) (τ : Ty) : DataTy :=
  (giveBackDataTyDag? R τ).getD .unit

/-- Depth-unbounded `extractGiveBackDataValDag?`: recurses through outer `.refMut` layers
    when `R` does not contain the outer region (needed for depth ≥ 3 chains). -/
def extractGiveBackDataValDag? (R : List RegionVar) : Ty → DataVal → Option DataVal
  | .pair τ₀ τ₁, .pair dv₀ dv₁ =>
    match extractGiveBackDataValDag? R τ₀ dv₀, extractGiveBackDataValDag? R τ₁ dv₁ with
    | some a, some b => some (.pair a b)
    | some a, none => some a
    | none, some b => some b
    | none, none => none
  | .sum τ₀ τ₁, dv =>
    match giveBackDataTyDag? R τ₀, giveBackDataTyDag? R τ₁ with
    | none, none => none
    | o₀, o₁ =>
      match dv with
      | .inl dv₀ =>
        some (.inl ((extractGiveBackDataValDag? R τ₀ dv₀).getD (defaultValOfDataTy (o₀.getD .unit))))
      | .inr dv₁ =>
        some (.inr ((extractGiveBackDataValDag? R τ₁ dv₁).getD (defaultValOfDataTy (o₁.getD .unit))))
      | _ => none
  | .refMut ρ' τ_in, dv =>
    if R.contains ρ' then some dv else extractGiveBackDataValDag? R τ_in dv
  | .adt s, .adt name mv =>
    if name == s.name then symAdtBackVal? R s (.adt name mv) else none
  | _, _ => none

/-- Extract `outerChild` `DataVal`s for `(ρ_out, ρ_in)` in lockstep with `τ.directMutDataTysAt ρ_out`
    using depth-unbounded `nestedMutShapeOk` and `extractGiveBackDataValDag?`. -/
def extractOuterChildFromDirectValsDag (ρ_out ρ_in : RegionVar) :
    Ty → List DataVal → List DataVal × List DataVal
  | .pair τ₀ τ₁, dvs =>
    let (c₀, dvs₁) := extractOuterChildFromDirectValsDag ρ_out ρ_in τ₀ dvs
    let (c₁, dvs₂) := extractOuterChildFromDirectValsDag ρ_out ρ_in τ₁ dvs₁
    (c₀ ++ c₁, dvs₂)
  | .refMut ρ' τ_in, dvs =>
    if ρ' == ρ_out then
      match dvs with
      | [] => ([], [])
      | dv :: rest =>
        if ρ' != ρ_in && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion ρ_in &&
            (giveBackDataTyDag? [ρ_in] τ_in).isSome then
          ([(extractGiveBackDataValDag? [ρ_in] τ_in dv).getD
            (defaultValOfDataTy (giveBackDataTyDag [ρ_in] τ_in))], rest)
        else
          ([], rest)
    else ([], dvs)
  | _, dvs => ([], dvs)

/-- Compute the nested `childVals` forwarded by outer region `ρ_out` from `inVals`
    (`mainIns.take (fd.retTy.directMutDataTysAt ρ_out).length`), aligned with `outerChildDataTysDagAt`. -/
def outerChildValsForDag (fd : FunDecl) (ρ_out : RegionVar) (inVals : List DataVal) : List DataVal :=
  let paramTys := fd.params.map Prod.snd
  let nestedInner := nestedInnerRegionsDagOf fd.regions paramTys fd.retTy
  let outerOf := outerRegionsOfInnerDagTys paramTys fd.retTy
  (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ_out)).flatMap
    (fun ρ_in => (extractOuterChildFromDirectValsDag ρ_out ρ_in fd.retTy inVals).1)

/-- Permute `fd.mainInDataTysDagAt r` inputs into `A_sig[main_r].allInSlotData` slot order
    for `FinalSym.mkDag`. -/
def permMainDagIn (fd : FunDecl) (Ω₁ : State) (id_pipe? : Option AbsId) (id_main : AbsId)
    (r : RegionVar) (mainIns : List DataVal) : List DataVal :=
  let nDirect := (fd.retTy.directMutDataTysAt r).length
  let nProjMut := (fd.retTy.projMutDataTysAt r).length
  let isInner := fd.nestedInnerRegionsDag.contains r
  let nNestedMut := if isInner then (fd.retTy.nestedMutInnerDataTysAtDag r).length else 0
  let nRemPipe := if isInner then (fd.remSlotTysFor r).length else 0
  let nPipeMut := match id_pipe? with
    | some id_pipe => ((Ω₁.findAbs? id_pipe).map (fun A => A.borrowsMutData.length)).getD 0
    | none => 0
  let nLinksMut := ((Ω₁.findAbs? id_main).map (fun A => A.loansMutData.length)).getD nDirect - nDirect
  let nOutlMut := nLinksMut - nPipeMut
  let direct := mainIns.take nDirect
  let rest₁ := mainIns.drop nDirect
  let projMut := rest₁.take nProjMut
  let rest₂ := rest₁.drop nProjMut
  let nestedMut := rest₂.take nNestedMut
  let rest₃ := rest₂.drop nNestedMut
  let remPipe := rest₃.take nRemPipe
  let remOutlIn := rest₃.drop nRemPipe
  direct ++ remPipe.take nPipeMut ++ remOutlIn.take nOutlMut ++
    projMut ++ nestedMut ++ remPipe.drop nPipeMut ++ remOutlIn.drop nOutlMut

/-- Permute raw `FinalSym.mkDag` `main_r` outputs (`A_sig[main_r].allOutSlotData`) onto
    `fd.mainOutDataTysDagAt r` (`backOutDataTysAt ++ nestedParamInner ++ outerChildDataTysDagAt`). -/
def permMainDagOut (fd : FunDecl) (Ω₁ : State) (id_main : AbsId) (r : RegionVar)
    (mainIns outVals : List DataVal) : List DataVal :=
  let paramTys := fd.params.map Prod.snd
  let nDirectOut := (paramTys.flatMap (fun τ => τ.directMutDataTysAt r)).length
  let nProjOut := (paramTys.flatMap (fun τ => τ.projMutDataTysAt r)).length
  let nNestOut :=
    if fd.nestedInnerRegionsDag.contains r then
      (paramTys.flatMap (Ty.nestedMutInnerDataTysAtDag r)).length
    else 0
  let nOutlMutOut :=
    ((Ω₁.findAbs? id_main).map (fun A => A.borrowsMutData.length)).getD nDirectOut - nDirectOut
  let directOut := outVals.take nDirectOut
  let rest₁ := outVals.drop nDirectOut
  let outlMutOut := rest₁.take nOutlMutOut
  let rest₂ := rest₁.drop nOutlMutOut
  let projOut := rest₂.take nProjOut
  let rest₃ := rest₂.drop nProjOut
  let nestOut := rest₃.take nNestOut
  let outlSymOut := rest₃.drop nNestOut
  let nestChildVals := outerChildValsForDag fd r mainIns
  directOut ++ projOut ++ nestOut ++ nestChildVals ++ outlMutOut ++ outlSymOut

/-- Region-list worker adapting raw `FinalSym.mkDag` backward closures onto
    `fd.dagBackInDataTysList` / `pipeOutDataTysDagAt` / `mainOutDataTysDagAt`. -/
def adaptFinalBacksDagAux {E : Effect} (fd : FunDecl) (Ω₁ : State) :
    List RegionVar → List AbsId → List (BackClosure E) → List (BackClosure E)
  | [], _, _ => []
  | r :: rs, absIds, backs =>
    let permMain (id_pipe? : Option AbsId) (id_main : AbsId) (b_main : BackClosure E) : BackClosure E :=
      fun mainIns =>
        ITree.bind (b_main (permMainDagIn fd Ω₁ id_pipe? id_main r mainIns)) fun outVals =>
          .ret (permMainDagOut fd Ω₁ id_main r mainIns outVals)
    if fd.nestedInnerRegionsDag.contains r then
      match absIds, backs with
      | id_pipe :: id_main :: ids, b_pipe :: b_main :: bs =>
        let nRem := (fd.remSlotTysFor r).length
        let b_pipe' : BackClosure E := fun pipeIns =>
          ITree.bind (b_pipe (pipeIns.take (fd.pipeInPendLenDagAt r))) fun outs =>
            .ret (outs.drop nRem ++ outs.take nRem)
        let b_main' := permMain (some id_pipe) id_main b_main
        b_pipe' :: b_main' :: adaptFinalBacksDagAux fd Ω₁ rs ids bs
      | _, _ => backs
    else
      match absIds, backs with
      | id_main :: ids, b_main :: bs =>
        permMain none id_main b_main :: adaptFinalBacksDagAux fd Ω₁ rs ids bs
      | _, _ => backs

/-- Adapt raw `FinalSym.mkDag` backward closures onto canonical Stage 2b DAG domains. -/
def adaptFinalBacksDag {E : Effect} (fd : FunDecl) (Ω₁ : State)
    (allAbsIds : List AbsId) (backs : List (BackClosure E)) : List (BackClosure E) :=
  if fd.nestedInnerRegionsDag.isEmpty && fd.outlives.isEmpty then backs
  else adaptFinalBacksDagAux fd Ω₁ fd.regions allAbsIds backs

/-- Canonical target return continuation `finalContDagITree` for Stage 2b general DAG functions. -/
def finalContDagITree {E : Effect} (fd : FunDecl) (allAbsIds : List AbsId) (Ω₁ : State) :
    ContITree E (FnOutcome E) :=
  fun ρ =>
    let getRet : ITree (BaseE ⊕ₑ E) DataVal :=
      if fd.retTy == .unit then .ret (.lit .unit)
      else
        match ρ.getVar (.prog fd.retVar) with
        | some dv => .ret dv
        | none => ITree.ub
    ITree.bind getRet fun dv_ret =>
      if fd.hasNonStaticMutSignature then
        match lookupBacksITree ρ allAbsIds with
        | some backs => .ret (.inl (dv_ret, normalizeFinalBacksDag fd (adaptFinalBacksDag fd Ω₁ allAbsIds backs)))
        | none => ITree.ub
      else
        .ret (.inl (dv_ret, []))

/-- Expected per-abstraction panic-edge input `DataTy` list aligned with `wrapPanicBackTupleDag`. -/
def FunDecl.dagBackInDataTysPanicList (fd : FunDecl) : List (List DataTy) :=
  fd.regions.flatMap fun ρ =>
    if fd.nestedInnerRegionsDag.contains ρ then
      [fd.pipeInDataTysDagPanicAt ρ, fd.mainInDataTysDagPanicAt ρ]
    else
      [fd.mainInDataTysDagPanicAt ρ]

/-- Normalize Stage 2b DAG panic-edge backward closures onto `fd.dagBackInDataTysPanicList`. -/
def normalizeFinalBacksDagPanic {E : Effect} (fd : FunDecl) (backs : List (BackClosure E)) :
    List (BackClosure E) :=
  let inTysList := fd.dagBackInDataTysPanicList
  if backs.length = inTysList.length then
    (inTysList.zip backs).map (fun (inTys, b) => normalizeBackIn inTys b)
  else
    backs

theorem normalizeFinalBacksDagPanic_wrapPanicBackTupleDag {E : Effect} (fd : FunDecl) :
    ∀ (rs : List RegionVar) (bs : ErasePanicBackTupleDag E fd rs),
      ((rs.flatMap fun ρ =>
          if fd.nestedInnerRegionsDag.contains ρ then
            [fd.pipeInDataTysDagPanicAt ρ, fd.mainInDataTysDagPanicAt ρ]
          else
            [fd.mainInDataTysDagPanicAt ρ]).zip (wrapPanicBackTupleDag fd rs bs)).map
        (fun (inTys, b) => normalizeBackIn inTys b) =
      wrapPanicBackTupleDag fd rs bs := by
  intro rs
  induction rs with
  | nil => intro _; rfl
  | cons ρ rs ih =>
    cases rs with
    | nil =>
      intro b
      dsimp only [wrapPanicBackTupleDag]
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases h : fd.nestedInnerRegionsDag.contains ρ = Bool.true
      · simp only [h, ↓reduceDIte, ↓reduceIte, List.zip_cons_cons, List.zip_nil_right,
          List.map_cons, List.map_nil, normalizeBackIn_wrapBackClosure]
      · simp only [h, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, List.zip_cons_cons,
          List.zip_nil_right, List.map_cons, List.map_nil, normalizeBackIn_wrapBackClosure]
    | cons ρ₁ rs' =>
      intro bs
      have hih := ih bs.2
      dsimp only [wrapPanicBackTupleDag] at hih ⊢
      rw [List.flatMap_cons]
      by_cases h : fd.nestedInnerRegionsDag.contains ρ = Bool.true
      · simp only [h, ↓reduceDIte, ↓reduceIte, List.cons_append, List.nil_append,
          List.zip_cons_cons, List.map_cons, normalizeBackIn_wrapBackClosure]
        exact congrArg (fun tl => _ :: _ :: tl) hih
      · simp only [h, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, List.cons_append,
          List.nil_append, List.zip_cons_cons, List.map_cons, normalizeBackIn_wrapBackClosure]
        exact congrArg (fun tl => _ :: tl) hih

/-- Permute `fd.mainInDataTysDagPanicAt r` inputs into `A_sig[main_r].allInSlotData` slot order
    for `FinalSymDagPanic.mk` (`nDirect = nProjMut = nNestedMut = 0`). -/
def permMainDagInPanic (fd : FunDecl) (Ω₁_p : State) (id_pipe? : Option AbsId) (id_main : AbsId)
    (r : RegionVar) (mainIns : List DataVal) : List DataVal :=
  let isInner := fd.nestedInnerRegionsDag.contains r
  let nRemPipe := if isInner then (fd.remSlotTysPanicFor r).length else 0
  let nPipeMut := match id_pipe? with
    | some id_pipe => ((Ω₁_p.findAbs? id_pipe).map (fun A => A.borrowsMutData.length)).getD 0
    | none => 0
  let nLinksMut := ((Ω₁_p.findAbs? id_main).map (fun A => A.loansMutData.length)).getD 0
  let nOutlMut := nLinksMut - nPipeMut
  let remPipe := mainIns.take nRemPipe
  let remOutlIn := mainIns.drop nRemPipe
  remPipe.take nPipeMut ++ remOutlIn.take nOutlMut ++
    remPipe.drop nPipeMut ++ remOutlIn.drop nOutlMut

/-- Permute raw `FinalSymDagPanic.mk` `main_r` outputs (`A_sig[main_r].allOutSlotData`) onto
    `fd.mainOutDataTysDagPanicAt r` (`nestChildVals = []`). -/
def permMainDagOutPanic (fd : FunDecl) (Ω₁_p : State) (id_main : AbsId) (r : RegionVar)
    (outVals : List DataVal) : List DataVal :=
  let paramTys := fd.params.map Prod.snd
  let nDirectOut := (paramTys.flatMap (fun τ => τ.directMutDataTysAt r)).length
  let nProjOut := (paramTys.flatMap (fun τ => τ.projMutDataTysAt r)).length
  let nNestOut :=
    if fd.nestedInnerRegionsDag.contains r then
      (paramTys.flatMap (Ty.nestedMutInnerDataTysAtDag r)).length
    else 0
  let nOutlMutOut :=
    ((Ω₁_p.findAbs? id_main).map (fun A => A.borrowsMutData.length)).getD nDirectOut - nDirectOut
  let directOut := outVals.take nDirectOut
  let rest₁ := outVals.drop nDirectOut
  let outlMutOut := rest₁.take nOutlMutOut
  let rest₂ := rest₁.drop nOutlMutOut
  let projOut := rest₂.take nProjOut
  let rest₃ := rest₂.drop nProjOut
  let nestOut := rest₃.take nNestOut
  let outlSymOut := rest₃.drop nNestOut
  directOut ++ projOut ++ nestOut ++ outlMutOut ++ outlSymOut

/-- Region-list worker adapting raw `FinalSymDagPanic.mk` backward closures onto
    `fd.dagBackInDataTysPanicList` / `pipeOutDataTysDagPanicAt` / `mainOutDataTysDagPanicAt`. -/
def adaptFinalBacksDagPanicAux {E : Effect} (fd : FunDecl) (Ω₁_p : State) :
    List RegionVar → List AbsId → List (BackClosure E) → List (BackClosure E)
  | [], _, _ => []
  | r :: rs, absIds, backs =>
    let permMain (id_pipe? : Option AbsId) (id_main : AbsId) (b_main : BackClosure E) : BackClosure E :=
      fun mainIns =>
        ITree.bind (b_main (permMainDagInPanic fd Ω₁_p id_pipe? id_main r mainIns)) fun outVals =>
          .ret (permMainDagOutPanic fd Ω₁_p id_main r outVals)
    if fd.nestedInnerRegionsDag.contains r then
      match absIds, backs with
      | id_pipe :: id_main :: ids, b_pipe :: b_main :: bs =>
        let b_pipe' : BackClosure E := fun pipeIns =>
          b_pipe (pipeIns.take (fd.pipeInPendLenDagAt r))
        let b_main' := permMain (some id_pipe) id_main b_main
        b_pipe' :: b_main' :: adaptFinalBacksDagPanicAux fd Ω₁_p rs ids bs
      | _, _ => backs
    else
      match absIds, backs with
      | id_main :: ids, b_main :: bs =>
        permMain none id_main b_main :: adaptFinalBacksDagPanicAux fd Ω₁_p rs ids bs
      | _, _ => backs

/-- Adapt raw `FinalSymDagPanic.mk` backward closures onto canonical Stage 2b DAG panic domains. -/
def adaptFinalBacksDagPanic {E : Effect} (fd : FunDecl) (Ω₁_p : State)
    (allAbsIds : List AbsId) (backs : List (BackClosure E)) : List (BackClosure E) :=
  if fd.nestedInnerRegionsDag.isEmpty && fd.outlives.isEmpty then backs
  else adaptFinalBacksDagPanicAux fd Ω₁_p fd.regions allAbsIds backs

/-- Canonical target panic-exit continuation `finalContDagPanicITree` for Stage 2b general DAG functions. -/
def finalContDagPanicITree {E : Effect} (fd : FunDecl) (allAbsIds : List AbsId) (Ω₁_p : State) :
    ContITree E (FnOutcome E) :=
  fun ρ =>
    if fd.hasNonStaticMutSignature then
      match lookupBacksITree ρ allAbsIds with
      | some backs =>
        .ret (.inr (normalizeFinalBacksDagPanic fd
          (adaptFinalBacksDagPanic fd Ω₁_p allAbsIds backs)))
      | none => ITree.ub
    else
      .ret (.inr [])

/-- Stage 2b semantic borrow-checking predicate supporting general DAG functions
    (`InitSymDag.mk`, `FinalSymDag.mk`, and `FinalSymDagPanic.mk`). -/
def BorrowChecksSemDag {E : Effect} (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl)
    (fnSem : FnSem E) : Prop :=
  ∃ absIds A_ext paramVals Ω₀ S K e_body,
    InitSymDag fd absIds A_ext paramVals Ω₀ ∧
    SymEvalStmtITree prog fnEnv Ω₀ fd.body S K e_body ∧
    ∃ (_ : S.length = K.length),
      fd.regionsStaticWF = Bool.true ∧
      (∀ args : EraseTuple (fd.params.map Prod.snd),
        fnSem (toDataTuple (fd.params.map Prod.snd) args) =
          initSymWrapITree fd (Ω₀.abs.map RegionAbs.absId) paramVals Ω₀.abs e_body
            (toDataTuple (fd.params.map Prod.snd) args)) ∧
      (∀ (i : Nat) (hi : i < S.length),
        (∃ Ω' Ω₁_p, S[i]'hi = (.panic, Ω') ∧
          FinalSymDagPanic fd absIds A_ext Ω₀ Ω' Ω₁_p ∧
          StateRelITree Ω' Ω₁_p
            (finalContDagPanicITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_p)
            (K[i]'(by omega))) ∨
        (∃ Ω' Ω₁, S[i]'hi = (.ret, Ω') ∧
          FinalSymDag fd absIds A_ext Ω₀ Ω' Ω₁ ∧
          StateRelITree Ω' Ω₁
            (finalContDagITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁)
            (K[i]'(by omega))))

/-- Stage 2b Tier 1 / Tier 2 user-facing borrow-checking predicate against `FnLeanDag E fd`. -/
def BorrowChecksITreeDag {E : Effect} (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl)
    (f_lean : FnLeanDag E fd) : Prop :=
  BorrowChecksSemDag prog fnEnv fd (wrapFnToSemDag fd f_lean)

/-- Stage 2b Tier 3 user-facing borrow-checking predicate against `FnLeanPanicDag E fd`. -/
def BorrowChecksITreePanicDag {E : Effect} (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl)
    (f_lean : FnLeanPanicDag E fd) : Prop :=
  BorrowChecksSemDag prog fnEnv fd (wrapFnToSemPanicDag fd f_lean)

end LeanDev.LLBCSharp
