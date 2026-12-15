import LeanDev.LLBCSharp.Generic.SubstCoreFanout
import LeanDev.LLBCSharp.Generic.SubstReorgFanoutTop
import LeanDev.LLBCSharp.Generic.SubstStmtHelpersFanout
import LeanDev.LinkedProgNested

/-!
# Path-Indexed Expand-Mode Multi-Region Fan-Out Substitution (`SubstTopExpandFanout.lean`)

Stage 3b-3 flat companion combining `expandRefMut = true` with multi-region fan-out
(`ValidTySubstMulti`, e.g., `id<(&'2 mut Int, &'3 mut Int)>`) via path-indexed loan and
symbolic-ID assignments `(loanOf, symOf) : LLBCSharp.SymId → List Bool → ...` for flat
Stage 1a `GenDeriv`s without `.callSymbolic`, `.postSplitPendingAndClear`,
`.endAbstraction*`, `.splitPendingMutBorrow`, or `.mergeAbs*`.

1. **Section 1:** `PathLoanFn`, `PathSymFn`, `flatTvarShapeOkExpandFanout`, `expandSymBVal`,
   `substGValExpandPath`, `substGStateExpandFanout`, freshness & hole-lookup/update lemmas.
2. **Section 2:** Operational judgments (`ResolvePlaceGen`, `ReadPlaceGen`, `UpdatePlaceGen`,
   `CopyValGen`, `SharedLoanStepGen`, `EvalOpGen`, `EvalRvalGen`), `envTypesPreserved`, and `substSym`.
3. **Section 3:** Flat `ReorgGen` lowering (`lowerReorgGenContExpandFanout`, `reorgGen_subst_itree_expandFanout`).
4. **Section 4:** Merge-free `StateRelGen` lowering including path-indexed `substSymBAt` and
   fanned-out `absPermProjs` (`synthStateRelGenITreeExpandFanout`, `stateRelGen_subst_expandFanout`).
5. **Section 5:** Stage 1a flat `InitSymGen → InitSym` and `FinalSymGen → FinalSym` lowering.
6. **Section 6:** Mutual statement lowering and top-level `synthGenFnSemFlatExpandFanout`,
   `borrowChecksSem_of_genDeriv_flat_expand_fanout_with`, and
   `borrowChecksSafeNested_of_genDeriv_flat_expand_fanout_with`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.ITree

/-! ## Section 1: Path-Indexed Expansion Core & State Structural Lemmas -/

/-- Path-indexed loan assignment mapping `(σ, treePath)` to a concrete `LLBC.Loan`. -/
abbrev PathLoanFn := LLBCSharp.SymId → List Bool → LLBC.Loan

/-- Path-indexed symbolic-value ID assignment mapping `(σ, treePath)` to a concrete `LLBCSharp.SymId`. -/
abbrev PathSymFn := LLBCSharp.SymId → List Bool → LLBCSharp.SymId

/-- Injectivity condition on a path-indexed ID map `(σ, p) ↦ f σ p`. -/
def PathFnInjective (f : LLBCSharp.SymId → List Bool → Nat) : Prop :=
  ∀ σ₁ p₁ σ₂ p₂, f σ₁ p₁ = f σ₂ p₂ → σ₁ = σ₂ ∧ p₁ = p₂

/-- Admissible concrete type shapes for path-indexed flat expand+fanout instantiation:
    nested products of borrow-free types and flat mutable references `&^ρ mut τ_in`
    with `!τ_in.hasBorrows`. -/
def flatTvarShapeOkExpandFanout : LLBCSharp.Ty → Bool
  | .pair τ₀ τ₁ => flatTvarShapeOkExpandFanout τ₀ && flatTvarShapeOkExpandFanout τ₁
  | .refMut _ τ_in => !τ_in.hasBorrows
  | τ => !τ.hasBorrows

theorem flatTvarShapeOkExpandFanout_noBorrows :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → flatTvarShapeOkExpandFanout τ = true
  | .pair τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [flatTvarShapeOkExpandFanout,
      flatTvarShapeOkExpandFanout_noBorrows h.1, flatTvarShapeOkExpandFanout_noBorrows h.2]
  | .ref _ _, h | .refMut _ _, h => by
    simp [LLBCSharp.Ty.hasBorrows] at h
  | .bool, h | .int, h | .unit, h | .rawPtr _, h
  | .sum _ _, h | .unsafeCell _, h | .adt _, h => by
    dsimp only [flatTvarShapeOkExpandFanout]
    rw [h]; rfl

/-- Recursively expand a symbolic borrow-bearing node `.symB σ _` of concrete type `τ`
    into concrete `.pair` / `.borrowMut` / `.sym` values using path-indexed `(loanOf, symOf)`. -/
def expandSymBVal (loanOf : PathLoanFn) (symOf : PathSymFn)
    (σ : LLBCSharp.SymId) : List Bool → LLBCSharp.Ty → LLBCSharp.Val
  | path, .pair τ₀ τ₁ =>
    .pair (expandSymBVal loanOf symOf σ (path ++ [false]) τ₀)
          (expandSymBVal loanOf symOf σ (path ++ [true]) τ₁)
  | path, .refMut _ τ_in =>
    if !τ_in.hasBorrows then
      .borrowMut (loanOf σ path) (.sym (symOf σ path) τ_in)
    else .symB σ (.refMut 0 τ_in)
  | path, τ =>
    if τ.hasBorrows then .symB σ τ
    else if path.isEmpty then .sym σ τ else .sym (symOf σ path) τ

/-- Lower a `GVal` to a concrete `LLBCSharp.Val` under `θ : TySubst` with path-indexed
    recursive `.symB` expansion across products of flat mutable references. -/
def substGValExpandPath (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) : GVal → LLBCSharp.Val
  | .lit l => .lit (LLBCSharp.toSymbolicLit l)
  | .unit => .unit
  | .bot τ => .bot (substGTySym θ τ)
  | .ignored τ => .ignored (substGTySym θ τ)
  | .pair v₀ v₁ =>
    .pair (substGValExpandPath loanOf symOf θ v₀) (substGValExpandPath loanOf symOf θ v₁)
  | .left v τ₁ => .left (substGValExpandPath loanOf symOf θ v) (substGTySym θ τ₁)
  | .right τ₀ v => .right (substGValExpandPath loanOf symOf θ v) (substGTySym θ τ₀)
  | .sym σ τ => .sym σ (substGTySym θ τ)
  | .symB σ τ => expandSymBVal loanOf symOf σ [] (substGTySym θ τ)
  | .borrowMut ℓ v => .borrowMut ℓ (substGValExpandPath loanOf symOf θ v)
  | .loanMut ℓ τ => .loanMut ℓ (substGTySym θ τ)
  | .borrowShr ℓ τ => .borrowShr ℓ (substGTySym θ τ)
  | .loanShr ℓ v => .loanShr ℓ (substGValExpandPath loanOf symOf θ v)
  | .resBorrowMut ℓ τ => .borrowRes ℓ (substGTySym θ τ)

/-- Extract concrete `.borrowMut (loanOf σ path) (.ignored τ_in)` slots from a `.projBorrows`
    of instantiated type `τ` projected onto region option `cOpt`. -/
def expandSymProjBorrowsVals (loanOf : PathLoanFn) (σ : LLBCSharp.SymId)
    (cOpt : Option LLBC.RegionVar) : List Bool → LLBCSharp.Ty → List LLBCSharp.Val
  | path, .pair τ₀ τ₁ =>
    expandSymProjBorrowsVals loanOf σ cOpt (path ++ [false]) τ₀ ++
    expandSymProjBorrowsVals loanOf σ cOpt (path ++ [true]) τ₁
  | path, .refMut ρ τ_in =>
    let hit := match cOpt with | some c => ρ == c | none => true
    if hit && !τ_in.hasBorrows then [.borrowMut (loanOf σ path) (.ignored τ_in)] else []
  | _, _ => []

/-- Extract concrete `.loanMut (loanOf σ path) τ_in` slots from a `.projLoans`
    of instantiated type `τ` projected onto region option `cOpt`. -/
def expandSymProjLoansVals (loanOf : PathLoanFn) (σ : LLBCSharp.SymId)
    (cOpt : Option LLBC.RegionVar) : List Bool → LLBCSharp.Ty → List LLBCSharp.Val
  | path, .pair τ₀ τ₁ =>
    expandSymProjLoansVals loanOf σ cOpt (path ++ [false]) τ₀ ++
    expandSymProjLoansVals loanOf σ cOpt (path ++ [true]) τ₁
  | path, .refMut ρ τ_in =>
    let hit := match cOpt with | some c => ρ == c | none => true
    if hit && !τ_in.hasBorrows then [.loanMut (loanOf σ path) τ_in] else []
  | _, _ => []

/-- Concrete region-abstraction values extracted from `projs : List GAbsProj` under path-indexed expansion. -/
def fanoutExtraValsExpandPath (loanOf : PathLoanFn) (tps : List TyParamDecl)
    (θ : TySubst) (cOpt : Option LLBC.RegionVar) (projs : List GAbsProj) :
    List LLBCSharp.Val :=
  projs.flatMap fun
    | .projBorrows σ τ R =>
      let R' := R.flatMap (mapRegion tps θ)
      let hit := match cOpt with | some c => R'.contains c | none => !R'.isEmpty
      if hit then expandSymProjBorrowsVals loanOf σ cOpt [] (substGTySym θ τ) else []
    | .projLoans σ τ R =>
      let R' := R.flatMap (mapRegion tps θ)
      let hit := match cOpt with | some c => R'.contains c | none => !R'.isEmpty
      if hit then expandSymProjLoansVals loanOf σ cOpt [] (substGTySym θ τ) else []
    | _ => []

/-- Residual concrete projectors from `projs` after path-indexed expansion (drops expanded
    flat-expandable `.projBorrows`/`.projLoans` whose concrete value slots moved into `vals`). -/
def fanoutMappedProjsExpandPath (tps : List TyParamDecl) (θ : TySubst)
    (cOpt : Option LLBC.RegionVar) (projs : List GAbsProj) : List LLBCSharp.AbsProj :=
  let sub := match cOpt with
    | some c => substGAbsProjAt? tps θ c
    | none => substGAbsProjDedup? tps θ
  projs.filterMap fun p =>
    match p with
    | .projBorrows _ τ R | .projLoans _ τ R =>
      let R' := R.flatMap (mapRegion tps θ)
      let hit := match cOpt with | some c => R'.contains c | none => !R'.isEmpty
      if hit && flatTvarShapeOkExpandFanout (substGTySym θ τ) then none else sub p
    | _ => sub p

/-- Lower a single concrete copy `idx` of generic abstraction `A` under path-indexed expansion. -/
def substGRegionAbsOneExpandPath (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta)
    (A : GRegionAbs) (idx : Nat) (regs : List LLBC.RegionVar)
    (cOpt : Option LLBC.RegionVar) : LLBCSharp.RegionAbs :=
  let mappedVals := if idx == 0 then A.vals.map (substGValExpandPath loanOf symOf θ) else []
  let extraVals := fanoutExtraValsExpandPath loanOf tps θ cOpt A.projs
  let mappedProjs := fanoutMappedProjsExpandPath tps θ cOpt A.projs
  { absId := fanoutAbsId A.absId idx
    regions := regs
    vals := mappedVals ++ extraVals
    projs := mappedProjs
    waitsOn := A.waitsOn.flatMap (mapFanoutTargetIds metaList A.isFannedOut A.regions idx)
    edgeOutTys := (A.edgeOutIds.flatMap (mapFanoutTargetIds metaList A.isFannedOut A.regions idx)).map (·, [])
    noPureShr := A.noPureShr }

/-- Fan out a single `GRegionAbs` into `0`, `1`, or `k` concrete `LLBCSharp.RegionAbs`s under
    path-indexed expansion. -/
def substGRegionAbsExpandFanout? (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta)
    (A : GRegionAbs) : List LLBCSharp.RegionAbs :=
  if A.isErased tps θ then []
  else if A.isFannedOut then
    (A.fanoutRegions tps θ).zipIdx.map fun (c, idx) =>
      substGRegionAbsOneExpandPath loanOf symOf tps θ metaList A idx [c] (some c)
  else
    [substGRegionAbsOneExpandPath loanOf symOf tps θ metaList A 0 (A.fanoutRegions tps θ) none]

/-- Lower a list of `GRegionAbs` with paired `(pipe, main)` interleaving against `metaList`. -/
def substGAbsListExpandFanoutAux (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta) :
    List GRegionAbs → List LLBCSharp.RegionAbs
  | [] => []
  | [A] => substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A
  | A₁ :: A₂ :: rest =>
    if isFanoutPipeMainPair A₁ A₂ then
      interleavePairs
        (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A₁)
        (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A₂) ++
      substGAbsListExpandFanoutAux loanOf symOf tps θ metaList rest
    else
      substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A₁ ++
      substGAbsListExpandFanoutAux loanOf symOf tps θ metaList (A₂ :: rest)

/-- Lower a `GState` to a concrete `LLBCSharp.State` with multi-region fan-out and
    path-indexed `.refMut` expansion. -/
def substGStateExpandFanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) : LLBCSharp.State :=
  let env' : LLBCSharp.Env :=
    Ω.env.foldr (fun (id, v) m =>
        Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) m id
          (substGValExpandPath loanOf symOf θ v))
      (Iris.Std.PartialMap.empty (M := LLBCSharp.StateF))
  { env := env'
    abs := substGAbsListExpandFanoutAux loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) Ω.abs }

/-! ### Value Type, Predicate, & Structural State Lemmas -/

theorem expandSymBVal_ty (loanOf : PathLoanFn) (symOf : PathSymFn)
    (σ : LLBCSharp.SymId) :
    ∀ (path : List Bool) (τ : LLBCSharp.Ty),
      LLBCSharp.EqUpToRegions (expandSymBVal loanOf symOf σ path τ).ty τ
  | path, .pair τ₀ τ₁ =>
    LLBCSharp.EqUpToRegions.pair
      (expandSymBVal_ty loanOf symOf σ (path ++ [false]) τ₀)
      (expandSymBVal_ty loanOf symOf σ (path ++ [true]) τ₁)
  | path, .refMut ρ τ_in => by
    dsimp only [expandSymBVal]
    cases !τ_in.hasBorrows
    · exact .refMut 0 ρ (.refl τ_in)
    · exact .refMut 0 ρ (.refl τ_in)
  | path, .bool | path, .int | path, .unit | path, .rawPtr _
  | path, .sum _ _ | path, .ref _ _ | path, .unsafeCell _ | path, .adt _ => by
    dsimp only [expandSymBVal]
    cases LLBCSharp.Ty.hasBorrows _
    · cases path.isEmpty <;> exact .refl _
    · exact .refl _

theorem substGValExpandPath_ty (loanOf : PathLoanFn) (symOf : PathSymFn) (θ : TySubst) :
    ∀ v : GVal,
      LLBCSharp.EqUpToRegions (substGValExpandPath loanOf symOf θ v).ty (substGTySym θ v.ty)
  | .lit l => by cases l <;> exact .refl _
  | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ | .sym _ _ =>
    .refl _
  | .symB σ τ => expandSymBVal_ty loanOf symOf σ [] (substGTySym θ τ)
  | .pair v₀ v₁ => by
    simpa [substGValExpandPath, LLBCSharp.Val.ty, GVal.ty, substGTySym, substGTy, LLBCSharp.toSymbolicTy] using
      LLBCSharp.EqUpToRegions.pair
        (substGValExpandPath_ty loanOf symOf θ v₀) (substGValExpandPath_ty loanOf symOf θ v₁)
  | .left v τ₁ => by
    simpa [substGValExpandPath, LLBCSharp.Val.ty, GVal.ty, substGTySym, substGTy, LLBCSharp.toSymbolicTy] using
      LLBCSharp.EqUpToRegions.sum (substGValExpandPath_ty loanOf symOf θ v) (.refl _)
  | .right τ₀ v => by
    simpa [substGValExpandPath, LLBCSharp.Val.ty, GVal.ty, substGTySym, substGTy, LLBCSharp.toSymbolicTy] using
      LLBCSharp.EqUpToRegions.sum (.refl _) (substGValExpandPath_ty loanOf symOf θ v)
  | .borrowMut _ v => by
    simpa [substGValExpandPath, LLBCSharp.Val.ty, GVal.ty, substGTySym, substGTy, LLBCSharp.toSymbolicTy] using
      LLBCSharp.EqUpToRegions.refMut 0 0 (substGValExpandPath_ty loanOf symOf θ v)
  | .loanShr _ v => substGValExpandPath_ty loanOf symOf θ v

/-- Whether `substGValExpandPath loanOf symOf θ v` has `.ty` strictly equal to `substGTySym θ v.ty`. -/
def GVal.preservesExactTyExpandPath (θ : TySubst) : GVal → Bool
  | .pair v₀ v₁ => v₀.preservesExactTyExpandPath θ && v₁.preservesExactTyExpandPath θ
  | .left v _ | .right _ v | .borrowMut _ v | .loanShr _ v => v.preservesExactTyExpandPath θ
  | .symB _ τ => (substGTySym θ τ).allRegions.all (· == 0)
  | _ => true

private theorem expandSymBVal_ty_eq_of_zero_regs (loanOf : PathLoanFn) (symOf : PathSymFn)
    (σ : LLBCSharp.SymId) :
    ∀ (path : List Bool) (τ : LLBCSharp.Ty),
      τ.allRegions.all (· == 0) = true →
      (expandSymBVal loanOf symOf σ path τ).ty = τ
  | path, .pair τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.allRegions, List.all_append, Bool.and_eq_true] at h
    simp [expandSymBVal, LLBCSharp.Val.ty,
      expandSymBVal_ty_eq_of_zero_regs loanOf symOf σ (path ++ [false]) τ₀ h.1,
      expandSymBVal_ty_eq_of_zero_regs loanOf symOf σ (path ++ [true]) τ₁ h.2]
  | path, .refMut ρ τ_in, h => by
    simp only [LLBCSharp.Ty.allRegions, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    dsimp only [expandSymBVal]
    cases !τ_in.hasBorrows <;> simp [LLBCSharp.Val.ty, h.1]
  | path, .bool, _ | path, .int, _ | path, .unit, _ | path, .rawPtr _, _
  | path, .sum _ _, _ | path, .ref _ _, _ | path, .unsafeCell _, _ | path, .adt _, _ => by
    dsimp only [expandSymBVal]
    cases LLBCSharp.Ty.hasBorrows _
    · cases path.isEmpty <;> rfl
    · rfl

theorem substGValExpandPath_ty_eq (loanOf : PathLoanFn) (symOf : PathSymFn) (θ : TySubst) :
    ∀ v : GVal, v.preservesExactTyExpandPath θ = true →
      (substGValExpandPath loanOf symOf θ v).ty = substGTySym θ v.ty
  | .lit l, _ => by cases l <;> rfl
  | .unit, _ | .bot _, _ | .ignored _, _ | .loanMut _ _, _ | .borrowShr _ _, _
  | .resBorrowMut _ _, _ | .sym _ _, _ => rfl
  | .symB σ τ, h => expandSymBVal_ty_eq_of_zero_regs loanOf symOf σ [] (substGTySym θ τ) h
  | .pair v₀ v₁, h => by
    simp only [GVal.preservesExactTyExpandPath, Bool.and_eq_true] at h
    simp [substGValExpandPath, GVal.ty, LLBCSharp.Val.ty, substGTySym_pair,
      substGValExpandPath_ty_eq loanOf symOf θ v₀ h.1,
      substGValExpandPath_ty_eq loanOf symOf θ v₁ h.2]
  | .left v τ₁, h => by
    simp [substGValExpandPath, GVal.ty, LLBCSharp.Val.ty, substGTySym_sum,
      substGValExpandPath_ty_eq loanOf symOf θ v h]
  | .right τ₀ v, h => by
    simp [substGValExpandPath, GVal.ty, LLBCSharp.Val.ty, substGTySym_sum,
      substGValExpandPath_ty_eq loanOf symOf θ v h]
  | .borrowMut _ v, h => by
    simp [substGValExpandPath, GVal.ty, LLBCSharp.Val.ty, substGTySym_refMut,
      substGValExpandPath_ty_eq loanOf symOf θ v h]
  | .loanShr _ v, h => substGValExpandPath_ty_eq loanOf symOf θ v h

theorem substGValExpandPath_sizeof (loanOf : PathLoanFn) (symOf : PathSymFn) (θ : TySubst)
    (v : GVal) :
    (substGValExpandPath loanOf symOf θ v).sizeof = (substGTySym θ v.ty).sizeof := by
  rw [← LLBCSharp.Val.sizeof_ty,
    LLBCSharp.sizeof_eq_of_eqUpToRegions (substGValExpandPath_ty loanOf symOf θ v)]

theorem expandSymBVal_stripLoans (loanOf : PathLoanFn) (symOf : PathSymFn) (σ : LLBCSharp.SymId) :
    ∀ path τ, (expandSymBVal loanOf symOf σ path τ).stripLoans =
      expandSymBVal loanOf symOf σ path τ
  | path, .pair _ _ => rfl
  | path, .refMut _ τ_in => by dsimp only [expandSymBVal]; cases !τ_in.hasBorrows <;> rfl
  | path, .bool | path, .int | path, .unit | path, .rawPtr _
  | path, .sum _ _ | path, .ref _ _ | path, .unsafeCell _ | path, .adt _ => by
    dsimp only [expandSymBVal]
    cases LLBCSharp.Ty.hasBorrows _
    · cases path.isEmpty <;> rfl
    · rfl

theorem substGValExpandPath_stripLoans (loanOf : PathLoanFn) (symOf : PathSymFn) (θ : TySubst) :
    ∀ v : GVal,
      (substGValExpandPath loanOf symOf θ v).stripLoans =
        substGValExpandPath loanOf symOf θ v.stripLoans
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .pair _ _ | .left _ _ | .right _ _ | .sym _ _
  | .borrowMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .symB σ τ => expandSymBVal_stripLoans loanOf symOf σ [] (substGTySym θ τ)
  | .loanMut ℓ τ => rfl
  | .loanShr _ v => substGValExpandPath_stripLoans loanOf symOf θ v

theorem expandSymBVal_isBot (loanOf : PathLoanFn) (symOf : PathSymFn) (σ : LLBCSharp.SymId) :
    ∀ path τ, (expandSymBVal loanOf symOf σ path τ).isBot = false
  | path, .pair _ _ => rfl
  | path, .refMut _ τ_in => by dsimp only [expandSymBVal]; cases !τ_in.hasBorrows <;> rfl
  | path, .bool | path, .int | path, .unit | path, .rawPtr _
  | path, .sum _ _ | path, .ref _ _ | path, .unsafeCell _ | path, .adt _ => by
    dsimp only [expandSymBVal]
    cases LLBCSharp.Ty.hasBorrows _
    · cases path.isEmpty <;> rfl
    · rfl

theorem substGValExpandPath_isBot (loanOf : PathLoanFn) (symOf : PathSymFn) (θ : TySubst) :
    ∀ v : GVal, (substGValExpandPath loanOf symOf θ v).isBot = v.isBot
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .pair _ _ | .left _ _ | .right _ _
  | .sym _ _ | .borrowMut _ _ | .loanMut _ _ | .borrowShr _ _
  | .loanShr _ _ | .resBorrowMut _ _ => rfl
  | .symB σ τ => expandSymBVal_isBot loanOf symOf σ [] (substGTySym θ τ)

theorem expandSymBVal_hasOuterLoan (loanOf : PathLoanFn) (symOf : PathSymFn)
    (σ : LLBCSharp.SymId) :
    ∀ path τ, (expandSymBVal loanOf symOf σ path τ).hasOuterLoan = false
  | path, .pair τ₀ τ₁ => by
    simp [expandSymBVal, LLBCSharp.Val.hasOuterLoan,
      expandSymBVal_hasOuterLoan loanOf symOf σ (path ++ [false]) τ₀,
      expandSymBVal_hasOuterLoan loanOf symOf σ (path ++ [true]) τ₁]
  | path, .refMut _ τ_in => by dsimp only [expandSymBVal]; cases !τ_in.hasBorrows <;> rfl
  | path, .bool | path, .int | path, .unit | path, .rawPtr _
  | path, .sum _ _ | path, .ref _ _ | path, .unsafeCell _ | path, .adt _ => by
    dsimp only [expandSymBVal]
    cases LLBCSharp.Ty.hasBorrows _
    · cases path.isEmpty <;> rfl
    · rfl

theorem substGValExpandPath_hasOuterLoan (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) :
    ∀ v : GVal, (substGValExpandPath loanOf symOf θ v).hasOuterLoan = v.hasOuterLoan
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _
  | .sym _ _ | .borrowMut _ _ | .loanMut _ _ | .borrowShr _ _
  | .loanShr _ _ | .resBorrowMut _ _ => rfl
  | .left v _ | .right _ v => substGValExpandPath_hasOuterLoan loanOf symOf θ v
  | .pair v₀ v₁ => by
    simp [substGValExpandPath, GVal.hasOuterLoan, LLBCSharp.Val.hasOuterLoan,
      substGValExpandPath_hasOuterLoan loanOf symOf θ v₀,
      substGValExpandPath_hasOuterLoan loanOf symOf θ v₁]
  | .symB σ τ => expandSymBVal_hasOuterLoan loanOf symOf σ [] (substGTySym θ τ)

theorem expandSymBVal_canMove (loanOf : PathLoanFn) (symOf : PathSymFn) (σ : LLBCSharp.SymId) :
    ∀ path τ, (expandSymBVal loanOf symOf σ path τ).canMove = true
  | path, .pair τ₀ τ₁ => by
    simp [expandSymBVal, LLBCSharp.Val.canMove, LLBCSharp.Val.canTakeMutBor,
      expandSymBVal_canMove loanOf symOf σ (path ++ [false]) τ₀,
      expandSymBVal_canMove loanOf symOf σ (path ++ [true]) τ₁]
  | path, .refMut _ τ_in => by
    dsimp only [expandSymBVal]
    cases !τ_in.hasBorrows <;> rfl
  | path, .bool | path, .int | path, .unit | path, .rawPtr _
  | path, .sum _ _ | path, .ref _ _ | path, .unsafeCell _ | path, .adt _ => by
    dsimp only [expandSymBVal]
    cases LLBCSharp.Ty.hasBorrows _
    · cases path.isEmpty <;> rfl
    · rfl

theorem substGValExpandPath_canMove (loanOf : PathLoanFn) (symOf : PathSymFn) (θ : TySubst) :
    ∀ v : GVal, (substGValExpandPath loanOf symOf θ v).canMove = v.canMove
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .loanShr _ _
  | .resBorrowMut _ _ | .sym _ _ => rfl
  | .symB σ τ => expandSymBVal_canMove loanOf symOf σ [] (substGTySym θ τ)
  | .left v _ | .right _ v | .borrowMut _ v => substGValExpandPath_canMove loanOf symOf θ v
  | .pair v₀ v₁ => by
    simp [substGValExpandPath, GVal.canMove, LLBCSharp.Val.canMove, LLBCSharp.Val.canTakeMutBor,
      substGValExpandPath_canMove loanOf symOf θ v₀,
      substGValExpandPath_canMove loanOf symOf θ v₁]

theorem substGValExpandPath_canTakeImmBor (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) :
    ∀ v : GVal, (substGValExpandPath loanOf symOf θ v).canTakeImmBor = v.canTakeImmBor
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _
  | .resBorrowMut _ _ | .sym _ _ => rfl
  | .symB σ τ => by
    have hloop : ∀ path τc, (expandSymBVal loanOf symOf σ path τc).canTakeImmBor = true := by
      intro path τc
      induction τc generalizing path with
      | pair τ₀ τ₁ ih₀ ih₁ =>
        simp [expandSymBVal, LLBCSharp.Val.canTakeImmBor,
          ih₀ (path ++ [false]), ih₁ (path ++ [true])]
      | refMut _ τ_in _ =>
        dsimp only [expandSymBVal]; cases !τ_in.hasBorrows <;> rfl
      | bool | int | unit | rawPtr _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
        dsimp only [expandSymBVal]
        cases LLBCSharp.Ty.hasBorrows _
        · cases path.isEmpty <;> rfl
        · rfl
    exact hloop [] (substGTySym θ τ)
  | .left v _ | .right _ v | .borrowMut _ v | .loanShr _ v =>
    substGValExpandPath_canTakeImmBor loanOf symOf θ v
  | .pair v₀ v₁ => by
    simp [substGValExpandPath, GVal.canTakeImmBor, LLBCSharp.Val.canTakeImmBor,
      substGValExpandPath_canTakeImmBor loanOf symOf θ v₀,
      substGValExpandPath_canTakeImmBor loanOf symOf θ v₁]

theorem expandSymBVal_isPlainVal (loanOf : PathLoanFn) (symOf : PathSymFn)
    (σ : LLBCSharp.SymId) :
    ∀ {path : List Bool} {τ : LLBCSharp.Ty},
      τ.hasBorrows = false →
      (expandSymBVal loanOf symOf σ path τ).isPlainVal = true
  | path, .pair τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [expandSymBVal, LLBCSharp.Val.isPlainVal,
      expandSymBVal_isPlainVal loanOf symOf σ h.1,
      expandSymBVal_isPlainVal loanOf symOf σ h.2]
  | path, .refMut _ _, h | path, .ref _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | path, .bool, _ | path, .int, _ | path, .unit, _ | path, .rawPtr _, _
  | path, .sum _ _, h | path, .unsafeCell _, h | path, .adt _, h => by
    dsimp only [expandSymBVal]
    cases hhb : LLBCSharp.Ty.hasBorrows _
    · cases path.isEmpty <;> rfl
    · first | (rw [hhb] at h; cases h) | simp [LLBCSharp.Ty.hasBorrows] at hhb

theorem substGValExpandPath_isPlainVal_of_isPlain (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (_hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {v : GVal}, v.isPlain tps = true →
      (substGValExpandPath loanOf symOf θ v).isPlainVal = true := by
  intro v h
  induction v with
  | lit l => cases l <;> rfl
  | unit => rfl
  | sym _ τ =>
    simp [substGValExpandPath, LLBCSharp.Val.isPlainVal]
  | symB σ τ =>
    simp [GVal.isPlain] at h
  | left v _ ih => exact ih h
  | right _ v ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [GVal.isPlain, Bool.and_eq_true] at h
    simp [substGValExpandPath, LLBCSharp.Val.isPlainVal, ih₀ h.1, ih₁ h.2]
  | bot _ | ignored _ | borrowMut _ _ | loanMut _ _
  | borrowShr _ _ | loanShr _ _ | resBorrowMut _ _ =>
    simp [GVal.isPlain] at h

theorem expandSymBVal_hasTopBorrowShrRes (loanOf : PathLoanFn) (symOf : PathSymFn)
    (σ : LLBCSharp.SymId) :
    ∀ path τ, (expandSymBVal loanOf symOf σ path τ).hasTopBorrowShrRes = false
  | path, .pair τ₀ τ₁ => by
    simp [expandSymBVal, LLBCSharp.Val.hasTopBorrowShrRes,
      expandSymBVal_hasTopBorrowShrRes loanOf symOf σ (path ++ [false]) τ₀,
      expandSymBVal_hasTopBorrowShrRes loanOf symOf σ (path ++ [true]) τ₁]
  | path, .refMut _ τ_in => by dsimp only [expandSymBVal]; cases !τ_in.hasBorrows <;> rfl
  | path, .bool | path, .int | path, .unit | path, .rawPtr _
  | path, .sum _ _ | path, .ref _ _ | path, .unsafeCell _ | path, .adt _ => by
    dsimp only [expandSymBVal]
    cases LLBCSharp.Ty.hasBorrows _
    · cases path.isEmpty <;> rfl
    · rfl

theorem substGValExpandPath_hasTopBorrowShrRes (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) :
    ∀ v : GVal,
      (substGValExpandPath loanOf symOf θ v).hasTopBorrowShrRes = v.hasTopBorrowShrResGen
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .loanShr _ _
  | .resBorrowMut _ _ | .sym _ _ => rfl
  | .symB σ τ => expandSymBVal_hasTopBorrowShrRes loanOf symOf σ [] (substGTySym θ τ)
  | .left v _ | .right _ v | .borrowMut _ v =>
    substGValExpandPath_hasTopBorrowShrRes loanOf symOf θ v
  | .pair v₀ v₁ => by
    simp [substGValExpandPath, GVal.hasTopBorrowShrResGen, LLBCSharp.Val.hasTopBorrowShrRes,
      substGValExpandPath_hasTopBorrowShrRes loanOf symOf θ v₀,
      substGValExpandPath_hasTopBorrowShrRes loanOf symOf θ v₁]

theorem expandSymBVal_containsBorrowShrRes_false (loanOf : PathLoanFn) (symOf : PathSymFn)
    (σ : LLBCSharp.SymId) (ℓ : LLBC.Loan) :
    ∀ path τ, (expandSymBVal loanOf symOf σ path τ).containsBorrowShrRes ℓ = false
  | path, .pair τ₀ τ₁ => by
    simp [expandSymBVal, LLBCSharp.Val.containsBorrowShrRes,
      expandSymBVal_containsBorrowShrRes_false loanOf symOf σ ℓ (path ++ [false]) τ₀,
      expandSymBVal_containsBorrowShrRes_false loanOf symOf σ ℓ (path ++ [true]) τ₁]
  | path, .refMut _ τ_in => by dsimp only [expandSymBVal]; cases !τ_in.hasBorrows <;> rfl
  | path, .bool | path, .int | path, .unit | path, .rawPtr _
  | path, .sum _ _ | path, .ref _ _ | path, .unsafeCell _ | path, .adt _ => by
    dsimp only [expandSymBVal]
    cases LLBCSharp.Ty.hasBorrows _
    · cases path.isEmpty <;> rfl
    · rfl

theorem substGValExpandPath_containsBorrowShrRes (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) (ℓ : LLBC.Loan) :
    ∀ v : GVal,
      (substGValExpandPath loanOf symOf θ v).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _
  | .sym _ _ => rfl
  | .symB σ τ => expandSymBVal_containsBorrowShrRes_false loanOf symOf σ ℓ [] (substGTySym θ τ)
  | .left v _ | .right _ v | .borrowMut _ v | .loanShr _ v =>
    substGValExpandPath_containsBorrowShrRes loanOf symOf θ ℓ v
  | .pair v₀ v₁ => by
    simp [substGValExpandPath, GVal.containsBorrowShrRes, LLBCSharp.Val.containsBorrowShrRes,
      substGValExpandPath_containsBorrowShrRes loanOf symOf θ ℓ v₀,
      substGValExpandPath_containsBorrowShrRes loanOf symOf θ ℓ v₁]

theorem expandSymBVal_containsLoan_imp (loanOf : PathLoanFn) (symOf : PathSymFn)
    (σ : LLBCSharp.SymId) (ℓ : LLBC.Loan) :
    ∀ path τ, (expandSymBVal loanOf symOf σ path τ).containsLoan ℓ = true →
      ∃ p, loanOf σ p = ℓ
  | path, .pair τ₀ τ₁, h => by
    simp only [expandSymBVal, LLBCSharp.Val.containsLoan, Bool.or_eq_true] at h
    rcases h with h | h
    · exact expandSymBVal_containsLoan_imp loanOf symOf σ ℓ (path ++ [false]) τ₀ h
    · exact expandSymBVal_containsLoan_imp loanOf symOf σ ℓ (path ++ [true]) τ₁ h
  | path, .refMut _ τ_in, h => by
    dsimp only [expandSymBVal] at h
    cases hb : !τ_in.hasBorrows
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, LLBCSharp.Val.containsLoan] at h
    · simp only [hb, ↓reduceIte, LLBCSharp.Val.containsLoan, Bool.or_false, beq_iff_eq] at h
      exact ⟨path, h.symm⟩
  | path, .bool, h | path, .int, h | path, .unit, h | path, .rawPtr _, h
  | path, .sum _ _, h | path, .ref _ _, h | path, .unsafeCell _, h | path, .adt _, h => by
    dsimp only [expandSymBVal] at h
    split at h
    · simp [LLBCSharp.Val.containsLoan] at h
    · split at h <;> simp [LLBCSharp.Val.containsLoan] at h

theorem substGValExpandPath_containsLoan_imp (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) (ℓ : LLBC.Loan) :
    ∀ {v : GVal}, (substGValExpandPath loanOf symOf θ v).containsLoan ℓ = true →
      v.containsLoan ℓ = true ∨ ∃ σ p, v.containsSym σ = true ∧ loanOf σ p = ℓ := by
  intro v h
  induction v with
  | lit l => cases l <;> simp [substGValExpandPath, LLBCSharp.Val.containsLoan] at h
  | unit | bot _ | ignored _ | sym _ _ =>
    simp [substGValExpandPath, LLBCSharp.Val.containsLoan] at h
  | symB σ τ =>
    obtain ⟨p, hp⟩ := expandSymBVal_containsLoan_imp loanOf symOf σ ℓ [] (substGTySym θ τ) h
    exact Or.inr ⟨σ, p, by simp [GVal.containsSym], hp⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [substGValExpandPath, LLBCSharp.Val.containsLoan, Bool.or_eq_true] at h
    rcases h with h | h
    · rcases ih₀ h with hl | ⟨σ, p, hs, hp⟩
      · exact Or.inl (by simp [GVal.containsLoan, hl])
      · exact Or.inr ⟨σ, p, by simp [GVal.containsSym, hs], hp⟩
    · rcases ih₁ h with hl | ⟨σ, p, hs, hp⟩
      · exact Or.inl (by simp [GVal.containsLoan, hl])
      · exact Or.inr ⟨σ, p, by simp [GVal.containsSym, hs], hp⟩
  | left v _ ih | right _ v ih =>
    rcases ih h with hl | ⟨σ, p, hs, hp⟩
    · exact Or.inl hl
    · exact Or.inr ⟨σ, p, hs, hp⟩
  | borrowMut ℓ' v ih =>
    simp only [substGValExpandPath, LLBCSharp.Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact Or.inl (by simp [GVal.containsLoan])
    · rcases ih h with hl | ⟨σ, p, hs, hp⟩
      · exact Or.inl (by simp [GVal.containsLoan, hl])
      · exact Or.inr ⟨σ, p, hs, hp⟩
  | loanMut ℓ' _ | borrowShr ℓ' _ | resBorrowMut ℓ' _ =>
    simp only [substGValExpandPath, LLBCSharp.Val.containsLoan, beq_iff_eq] at h
    subst h; exact Or.inl (by simp [GVal.containsLoan])
  | loanShr ℓ' v ih =>
    simp only [substGValExpandPath, LLBCSharp.Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact Or.inl (by simp [GVal.containsLoan])
    · rcases ih h with hl | ⟨σ, p, hs, hp⟩
      · exact Or.inl (by simp [GVal.containsLoan, hl])
      · exact Or.inr ⟨σ, p, hs, hp⟩

theorem expandSymBVal_containsSym_imp (loanOf : PathLoanFn) (symOf : PathSymFn)
    (σ₀ σ : LLBCSharp.SymId) :
    ∀ path τ, (expandSymBVal loanOf symOf σ₀ path τ).containsSym σ = true →
      σ = σ₀ ∨ ∃ p, symOf σ₀ p = σ
  | path, .pair τ₀ τ₁, h => by
    simp only [expandSymBVal, LLBCSharp.Val.containsSym, Bool.or_eq_true] at h
    rcases h with h | h
    · exact expandSymBVal_containsSym_imp loanOf symOf σ₀ σ (path ++ [false]) τ₀ h
    · exact expandSymBVal_containsSym_imp loanOf symOf σ₀ σ (path ++ [true]) τ₁ h
  | path, .refMut _ τ_in, h => by
    dsimp only [expandSymBVal] at h
    cases hb : !τ_in.hasBorrows <;>
      simp [hb, LLBCSharp.Val.containsSym, beq_iff_eq] at h
    · exact Or.inl h
    · exact Or.inr ⟨path, h.symm⟩
  | path, .bool, h | path, .int, h | path, .unit, h | path, .rawPtr _, h
  | path, .sum _ _, h | path, .ref _ _, h | path, .unsafeCell _, h | path, .adt _, h => by
    dsimp only [expandSymBVal] at h
    split at h
    · simp only [LLBCSharp.Val.containsSym, beq_iff_eq] at h
      exact Or.inl h
    · split at h <;> simp only [LLBCSharp.Val.containsSym, beq_iff_eq] at h
      · exact Or.inl h
      · exact Or.inr ⟨path, h.symm⟩

theorem substGValExpandPath_containsSym_imp (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) (σ : LLBCSharp.SymId) :
    ∀ {v : GVal}, (substGValExpandPath loanOf symOf θ v).containsSym σ = true →
      v.containsSym σ = true ∨ ∃ σ₀ p, v.containsSym σ₀ = true ∧ symOf σ₀ p = σ := by
  intro v h
  induction v with
  | lit l => cases l <;> simp [substGValExpandPath, LLBCSharp.Val.containsSym] at h
  | unit | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ =>
    simp [substGValExpandPath, LLBCSharp.Val.containsSym] at h
  | sym σ' _ =>
    simp only [substGValExpandPath, LLBCSharp.Val.containsSym, beq_iff_eq] at h
    subst h; exact Or.inl (by simp [GVal.containsSym])
  | symB σ₀ τ =>
    rcases expandSymBVal_containsSym_imp loanOf symOf σ₀ σ [] (substGTySym θ τ) h with rfl | ⟨p, hp⟩
    · exact Or.inl (by simp [GVal.containsSym])
    · exact Or.inr ⟨σ₀, p, by simp [GVal.containsSym], hp⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [substGValExpandPath, LLBCSharp.Val.containsSym, Bool.or_eq_true] at h
    rcases h with h | h
    · rcases ih₀ h with hs | ⟨σ₀, p, hs, hp⟩
      · exact Or.inl (by simp [GVal.containsSym, hs])
      · exact Or.inr ⟨σ₀, p, by simp [GVal.containsSym, hs], hp⟩
    · rcases ih₁ h with hs | ⟨σ₀, p, hs, hp⟩
      · exact Or.inl (by simp [GVal.containsSym, hs])
      · exact Or.inr ⟨σ₀, p, by simp [GVal.containsSym, hs], hp⟩
  | left v _ ih | right _ v ih | borrowMut _ v ih | loanShr _ v ih =>
    rcases ih h with hs | ⟨σ₀, p, hs, hp⟩
    · exact Or.inl hs
    · exact Or.inr ⟨σ₀, p, hs, hp⟩

theorem expandSymProjBorrowsVals_containsLoan_imp (loanOf : PathLoanFn) (σ₀ : LLBCSharp.SymId)
    (cOpt : Option LLBC.RegionVar) (ℓ : LLBC.Loan) :
    ∀ path τ, (expandSymProjBorrowsVals loanOf σ₀ cOpt path τ).any (·.containsLoan ℓ) = true →
      ∃ p, loanOf σ₀ p = ℓ
  | path, .pair τ₀ τ₁, h => by
    simp only [expandSymProjBorrowsVals, List.any_append, Bool.or_eq_true] at h
    rcases h with h | h
    · exact expandSymProjBorrowsVals_containsLoan_imp loanOf σ₀ cOpt ℓ (path ++ [false]) τ₀ h
    · exact expandSymProjBorrowsVals_containsLoan_imp loanOf σ₀ cOpt ℓ (path ++ [true]) τ₁ h
  | path, .refMut ρ τ_in, h => by
    dsimp only [expandSymProjBorrowsVals] at h
    cases cOpt with
    | some c =>
      by_cases hc : (ρ == c) && !τ_in.hasBorrows
      · simp only [hc, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false,
          LLBCSharp.Val.containsLoan, beq_iff_eq] at h
        exact ⟨path, h.symm⟩
      · simp [hc] at h
    | none =>
      by_cases hc : !τ_in.hasBorrows
      · simp only [Bool.true_and, hc, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false,
          LLBCSharp.Val.containsLoan, beq_iff_eq] at h
        exact ⟨path, h.symm⟩
      · simp [hc] at h
  | _, .bool, h | _, .int, h | _, .unit, h | _, .rawPtr _, h
  | _, .sum _ _, h | _, .ref _ _, h | _, .unsafeCell _, h | _, .adt _, h => by
    simp [expandSymProjBorrowsVals] at h

theorem expandSymProjLoansVals_containsLoan_imp (loanOf : PathLoanFn) (σ₀ : LLBCSharp.SymId)
    (cOpt : Option LLBC.RegionVar) (ℓ : LLBC.Loan) :
    ∀ path τ, (expandSymProjLoansVals loanOf σ₀ cOpt path τ).any (·.containsLoan ℓ) = true →
      ∃ p, loanOf σ₀ p = ℓ
  | path, .pair τ₀ τ₁, h => by
    simp only [expandSymProjLoansVals, List.any_append, Bool.or_eq_true] at h
    rcases h with h | h
    · exact expandSymProjLoansVals_containsLoan_imp loanOf σ₀ cOpt ℓ (path ++ [false]) τ₀ h
    · exact expandSymProjLoansVals_containsLoan_imp loanOf σ₀ cOpt ℓ (path ++ [true]) τ₁ h
  | path, .refMut ρ τ_in, h => by
    dsimp only [expandSymProjLoansVals] at h
    cases cOpt with
    | some c =>
      by_cases hc : (ρ == c) && !τ_in.hasBorrows
      · simp only [hc, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false,
          LLBCSharp.Val.containsLoan, beq_iff_eq] at h
        exact ⟨path, h.symm⟩
      · simp [hc] at h
    | none =>
      by_cases hc : !τ_in.hasBorrows
      · simp only [Bool.true_and, hc, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false,
          LLBCSharp.Val.containsLoan, beq_iff_eq] at h
        exact ⟨path, h.symm⟩
      · simp [hc] at h
  | _, .bool, h | _, .int, h | _, .unit, h | _, .rawPtr _, h
  | _, .sum _ _, h | _, .ref _ _, h | _, .unsafeCell _, h | _, .adt _, h => by
    simp [expandSymProjLoansVals] at h

theorem expandSymProjBorrowsVals_containsSym_false (loanOf : PathLoanFn) (σ₀ : LLBCSharp.SymId)
    (cOpt : Option LLBC.RegionVar) (σ : LLBCSharp.SymId) :
    ∀ path τ, (expandSymProjBorrowsVals loanOf σ₀ cOpt path τ).any (·.containsSym σ) = false
  | path, .pair τ₀ τ₁ => by
    simp [expandSymProjBorrowsVals, List.any_append,
      expandSymProjBorrowsVals_containsSym_false loanOf σ₀ cOpt σ (path ++ [false]) τ₀,
      expandSymProjBorrowsVals_containsSym_false loanOf σ₀ cOpt σ (path ++ [true]) τ₁]
  | path, .refMut ρ τ_in => by
    dsimp only [expandSymProjBorrowsVals]
    by_cases hc : (match cOpt with | some c => ρ == c | none => true) && !τ_in.hasBorrows <;>
      simp [hc, LLBCSharp.Val.containsSym]
  | _, .bool | _, .int | _, .unit | _, .rawPtr _
  | _, .sum _ _ | _, .ref _ _ | _, .unsafeCell _ | _, .adt _ => rfl

theorem expandSymProjLoansVals_containsSym_false (loanOf : PathLoanFn) (σ₀ : LLBCSharp.SymId)
    (cOpt : Option LLBC.RegionVar) (σ : LLBCSharp.SymId) :
    ∀ path τ, (expandSymProjLoansVals loanOf σ₀ cOpt path τ).any (·.containsSym σ) = false
  | path, .pair τ₀ τ₁ => by
    simp [expandSymProjLoansVals, List.any_append,
      expandSymProjLoansVals_containsSym_false loanOf σ₀ cOpt σ (path ++ [false]) τ₀,
      expandSymProjLoansVals_containsSym_false loanOf σ₀ cOpt σ (path ++ [true]) τ₁]
  | path, .refMut ρ τ_in => by
    dsimp only [expandSymProjLoansVals]
    by_cases hc : (match cOpt with | some c => ρ == c | none => true) && !τ_in.hasBorrows <;>
      simp [hc, LLBCSharp.Val.containsSym]
  | _, .bool | _, .int | _, .unit | _, .rawPtr _
  | _, .sum _ _ | _, .ref _ _ | _, .unsafeCell _ | _, .adt _ => rfl

/-! ### `substGStateExpandFanout` Lookup, Mutation, Freshness, & Uniqueness -/

theorem substGAbsListExpandFanoutAux_perm_flatMap (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta) :
    ∀ As : List GRegionAbs,
      (substGAbsListExpandFanoutAux loanOf symOf tps θ metaList As).Perm
        (As.flatMap (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList))
  | [] => .nil
  | [A] => by simp [substGAbsListExpandFanoutAux]
  | A₁ :: A₂ :: rest => by
    dsimp only [substGAbsListExpandFanoutAux]
    split
    · have ih := substGAbsListExpandFanoutAux_perm_flatMap loanOf symOf tps θ metaList rest
      have hi := interleavePairs_perm
        (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A₁)
        (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A₂)
      simpa [List.flatMap_cons, List.append_assoc] using List.Perm.append hi ih
    · have ih := substGAbsListExpandFanoutAux_perm_flatMap loanOf symOf tps θ metaList (A₂ :: rest)
      simpa [List.flatMap_cons] using List.Perm.append_left _ ih

theorem mem_substGAbsListExpandFanoutAux_iff (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta)
    {As : List GRegionAbs} {Ac : LLBCSharp.RegionAbs} :
    Ac ∈ substGAbsListExpandFanoutAux loanOf symOf tps θ metaList As ↔
      ∃ A ∈ As, Ac ∈ substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A := by
  rw [(substGAbsListExpandFanoutAux_perm_flatMap loanOf symOf tps θ metaList As).mem_iff]
  exact List.mem_flatMap

theorem mem_substGRegionAbsExpandFanout?_absId (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {θ : TySubst} {metaList : List FanoutMeta}
    {A : GRegionAbs} {Ac : LLBCSharp.RegionAbs}
    (h : Ac ∈ substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A) :
    ∃ idx < A.fanoutCount tps θ, Ac.absId = fanoutAbsId A.absId idx := by
  dsimp only [substGRegionAbsExpandFanout?] at h
  by_cases her : A.isErased tps θ
  · simp [her] at h
  · have herf : A.isErased tps θ = false := Bool.eq_false_iff.mpr her
    simp only [herf, Bool.false_eq_true, ↓reduceIte] at h
    cases hf : A.isFannedOut
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h
      subst h
      exact ⟨0, GRegionAbs.fanoutCount_pos_of_not_erased herf, rfl⟩
    · simp only [hf, ↓reduceIte, List.mem_map] at h
      rcases h with ⟨⟨c, idx⟩, hzip, rfl⟩
      have hlt : idx < (A.fanoutRegions tps θ).length := by
        simpa using (mem_zipIdx_reorg (A.fanoutRegions tps θ) 0 c idx hzip).2.1
      refine ⟨idx, ?_, rfl⟩
      simpa [GRegionAbs.fanoutCount, herf, hf] using hlt

theorem substGRegionAbsExpandFanout?_map_absId (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta) (A : GRegionAbs) :
    (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A).map (·.absId) =
      A.fanoutIds tps θ := by
  dsimp only [substGRegionAbsExpandFanout?, GRegionAbs.fanoutIds, GRegionAbs.fanoutCount]
  split
  · rfl
  · split
    · have hzip : ∀ (rs : List LLBC.RegionVar) (k : Nat),
          (rs.zipIdx k).map (fun p => fanoutAbsId A.absId p.2) =
            (List.range rs.length).map (fun i => fanoutAbsId A.absId (k + i)) := by
        intro rs
        induction rs with
        | nil => intro k; rfl
        | cons r rs ih =>
          intro k
          simp only [List.zipIdx_cons, List.map_cons, List.length_cons, List.range_succ_eq_map,
            List.map_map, Function.comp_def, Nat.add_zero]
          refine congrArg (fanoutAbsId A.absId k :: ·) ?_
          simpa [Nat.add_assoc, Nat.add_comm 1] using ih (k + 1)
      simp only [List.map_map, Function.comp_def, substGRegionAbsOneExpandPath]
      simpa using hzip (A.fanoutRegions tps θ) 0
    · simp [substGRegionAbsOneExpandPath, List.range_one]

private theorem nodup_map_of_inj_ef {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    refine ⟨?_, nodup_map_of_inj_ef hinj hnd.2⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨y, hy, heq⟩
    exact hnd.1 (hinj y x heq ▸ hy)

private theorem nodup_map_absId_of_uniqueAbsAt :
    ∀ {As : List GRegionAbs}, (∀ aid, (As.filter (·.absId == aid)).length ≤ 1) →
      (As.map GRegionAbs.absId).Nodup
  | [], _ => List.nodup_nil
  | A :: As, huniq => by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_absId_of_uniqueAbsAt (fun aid => ?_)⟩
    · intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨B, hB, hEq⟩
      have hu := huniq A.absId
      have hpos : 0 < (As.filter (·.absId == A.absId)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hB, beq_iff_eq.mpr hEq⟩)
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at hu
      omega
    · have hu := huniq aid
      simp only [List.filter_cons] at hu
      split at hu
      · simp only [List.length_cons] at hu; omega
      · exact hu

private theorem uniqueAbsAt_of_nodup_map_absId :
    ∀ {As : List LLBCSharp.RegionAbs}, (As.map (·.absId)).Nodup →
      ∀ x, (As.filter (·.absId == x)).length ≤ 1
  | [], _, _ => by simp
  | A :: As, hnd, x => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    by_cases hx : A.absId = x
    · have hnone : As.filter (·.absId == x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro B hB
        simp only [beq_iff_eq]
        intro hBeq
        exact hnd.1 (hx ▸ hBeq ▸ List.mem_map.mpr ⟨B, hB, rfl⟩)
      simp [hx, hnone]
    · have hxf : (A.absId == x) = false := beq_false_of_ne hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte]
      exact uniqueAbsAt_of_nodup_map_absId hnd.2 x

theorem substGAbsListExpandFanout_absIds_nodup (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {As : List GRegionAbs}
    (hnd : (As.map GRegionAbs.absId).Nodup) :
    ((substGAbsListExpandFanoutAux loanOf symOf tps θ (mkFanoutMeta tps θ As) As).map
      LLBCSharp.RegionAbs.absId).Nodup := by
  rw [(substGAbsListExpandFanoutAux_perm_flatMap loanOf symOf tps θ
    (mkFanoutMeta tps θ As) As |>.map _).nodup_iff, List.map_flatMap]
  generalize mkFanoutMeta tps θ As = metaList
  induction As with
  | nil => exact List.nodup_nil
  | cons A Bs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.nodup_append]
    have hndA : ((substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A).map (·.absId)).Nodup := by
      rw [substGRegionAbsExpandFanout?_map_absId]; exact fanoutIds_nodup tps θ A
    refine ⟨hndA, ih hnd.2, ?_⟩
    intro cid hA cid' hBs heq
    rw [substGRegionAbsExpandFanout?_map_absId, mem_fanoutIds_iff] at hA
    rw [List.mem_flatMap] at hBs
    rcases hA with ⟨i, _, rfl⟩
    rcases hBs with ⟨B, hBmem, hB⟩
    rw [substGRegionAbsExpandFanout?_map_absId, mem_fanoutIds_iff] at hB
    rcases hB with ⟨j, _, rfl⟩
    have hne : A.absId ≠ B.absId := fun he => hnd.1 (he ▸ List.mem_map.mpr ⟨B, hBmem, rfl⟩)
    exact absurd heq (fanoutAbsId_ne_of_fst_ne hne)

theorem substGStateExpandFanout_uniqueAbsAt (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState}
    (huniq : ∀ aid, Ω.UniqueAbsAt aid) (x : LLBCSharp.AbsId) :
    (substGStateExpandFanout loanOf symOf tps θ Ω).UniqueAbsAt x := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, substGStateExpandFanout]
  rw [List.countP_eq_length_filter]
  exact uniqueAbsAt_of_nodup_map_absId
    (substGAbsListExpandFanout_absIds_nodup loanOf symOf tps θ
      (nodup_map_absId_of_uniqueAbsAt huniq)) x

private theorem get?_lowerGEnvExpandPath (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) (env : List (LLBCSharp.Ident × GVal)) (q : LLBCSharp.Ident) :
    Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
        (env.foldr (fun (k, v) m =>
            Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) m k
              (substGValExpandPath loanOf symOf θ v))
          (Iris.Std.PartialMap.empty (M := LLBCSharp.StateF))) q =
      (env.lookup q).map (substGValExpandPath loanOf symOf θ) := by
  induction env with
  | nil => simp [List.lookup]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.foldr_cons, List.lookup]
    rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]
    by_cases hqk : k = q
    · subst hqk; simp
    · have hqk' : (q == k) = false := beq_false_of_ne (Ne.symm hqk)
      simp only [hqk, hqk']
      exact ih

theorem substGStateExpandFanout_lookupIdent? (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (id : LLBCSharp.Ident) :
    (substGStateExpandFanout loanOf symOf tps θ Ω) id =
      (Ω.lookupIdent? id).map (substGValExpandPath loanOf symOf θ) :=
  get?_lowerGEnvExpandPath loanOf symOf θ Ω.env id

theorem substGStateExpandFanout_lookupVar? (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (x : LLBC.Var) :
    (substGStateExpandFanout loanOf symOf tps θ Ω) (.var x) =
      (Ω.lookupVar? x).map (substGValExpandPath loanOf symOf θ) :=
  substGStateExpandFanout_lookupIdent? loanOf symOf tps θ Ω (.var x)

theorem substGStateExpandFanout_setIdent (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState)
    (id : LLBCSharp.Ident) (v : GVal) :
    substGStateExpandFanout loanOf symOf tps θ (Ω.setIdent id v) =
      (substGStateExpandFanout loanOf symOf tps θ Ω).set id
        (substGValExpandPath loanOf symOf θ v) := by
  apply LLBCSharp.State.ext
  · intro q
    rw [substGStateExpandFanout_lookupIdent?]
    dsimp only [GState.setIdent, GState.lookupIdent?]
    rw [assocSet_lookup]
    by_cases hq : q = id
    · subst hq; simp
    · have hqb : (q == id) = false := beq_false_of_ne hq
      simp only [hqb, Bool.false_eq_true, ↓reduceIte]
      rw [LLBCSharp.State.set_ne _ _ hq, substGStateExpandFanout_lookupIdent?]
      rfl
  · rfl

theorem substGStateExpandFanout_eraseIdent (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (id : LLBCSharp.Ident) :
    substGStateExpandFanout loanOf symOf tps θ (Ω.eraseIdent id) =
      (substGStateExpandFanout loanOf symOf tps θ Ω).erase id := by
  apply LLBCSharp.State.ext
  · intro q
    rw [substGStateExpandFanout_lookupIdent?]
    dsimp only [GState.eraseIdent, GState.lookupIdent?]
    rw [assocErase_lookup]
    change _ = Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
      (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF)
        (substGStateExpandFanout loanOf symOf tps θ Ω).env id) q
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
    by_cases hq : q = id
    · subst hq; simp
    · have hqb : (q == id) = false := beq_false_of_ne hq
      simp only [hqb, Bool.false_eq_true, ↓reduceIte, Ne.symm hq]
      change _ = (substGStateExpandFanout loanOf symOf tps θ Ω) q
      rw [substGStateExpandFanout_lookupIdent?]
      rfl
  · rfl

theorem substGStateExpandFanout_freshAbsId (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {aid : LLBCSharp.AbsId}
    (h : Ω.FreshAbsId aid) (idx : Nat) :
    (substGStateExpandFanout loanOf symOf tps θ Ω).FreshAbsId (fanoutAbsId aid idx) := by
  intro ⟨Ac, hAc, hEq⟩
  simp only [substGStateExpandFanout, mem_substGAbsListExpandFanoutAux_iff] at hAc
  rcases hAc with ⟨A, hA, hsub⟩
  obtain ⟨j, _, hAid⟩ := mem_substGRegionAbsExpandFanout?_absId loanOf symOf hsub
  have ha := (fanoutAbsId_inj (hEq.symm.trans hAid)).1
  have hhas : Ω.hasAbsId aid = true :=
    List.any_eq_true.mpr ⟨A, hA, beq_iff_eq.mpr ha.symm⟩
  rw [h] at hhas
  cases hhas

private theorem mem_of_lookup_eq_some_ef {k : LLBCSharp.Ident} {v : GVal} :
    ∀ {xs : List (LLBCSharp.Ident × GVal)}, xs.lookup k = some v → (k, v) ∈ xs
  | [], h => by cases h
  | (k', v') :: xs, h => by
    simp only [List.lookup] at h
    by_cases heq : k == k'
    · simp only [heq, Option.some.injEq] at h
      subst h
      have hkk' : k = k' := beq_iff_eq.mp heq
      subst hkk'; exact List.mem_cons_self
    · have hef : (k == k') = false := beq_false_of_ne (fun h' => heq (beq_iff_eq.mpr h'))
      simp only [hef] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some_ef h)

private theorem mem_substGRegionAbsExpandFanout?_unpack (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {θ : TySubst} {metaList : List FanoutMeta}
    {A : GRegionAbs} {Bc : LLBCSharp.RegionAbs}
    (h : Bc ∈ substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A) :
    ∃ idx cOpt regs,
      Bc = substGRegionAbsOneExpandPath loanOf symOf tps θ metaList A idx regs cOpt := by
  dsimp only [substGRegionAbsExpandFanout?] at h
  by_cases her : A.isErased tps θ
  · simp [her] at h
  · have herf : A.isErased tps θ = false := Bool.eq_false_iff.mpr her
    simp only [herf, Bool.false_eq_true, ↓reduceIte] at h
    cases hf : A.isFannedOut
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h
      subst h
      exact ⟨0, none, A.fanoutRegions tps θ, rfl⟩
    · simp only [hf, ↓reduceIte, List.mem_map] at h
      rcases h with ⟨⟨c, idx⟩, _, rfl⟩
      exact ⟨idx, some c, [c], rfl⟩

private theorem containsLoan_substGAbsProjAt?_of_some_ef {tps : List TyParamDecl} {θ : TySubst}
    {c : LLBC.RegionVar} {pg : GAbsProj} {pc : LLBCSharp.AbsProj} {ℓ : LLBC.Loan}
    (h : substGAbsProjAt? tps θ c pg = some pc)
    (hln : pc.containsLoan ℓ = true) :
    pg.containsLoan ℓ = true := by
  cases pg <;> dsimp only [substGAbsProjAt?] at h <;> split at h
  · cases h; simp [LLBCSharp.AbsProj.containsLoan] at hln
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsLoan] at hln
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hln
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hln
  · cases h

private theorem containsLoan_substGAbsProjDedup?_of_some_ef {tps : List TyParamDecl} {θ : TySubst}
    {pg : GAbsProj} {pc : LLBCSharp.AbsProj} {ℓ : LLBC.Loan}
    (h : substGAbsProjDedup? tps θ pg = some pc)
    (hln : pc.containsLoan ℓ = true) :
    pg.containsLoan ℓ = true := by
  cases pg <;> dsimp only [substGAbsProjDedup?] at h <;> split at h
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsLoan] at hln
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsLoan] at hln
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hln
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hln

private theorem containsSym_substGAbsProjAt?_of_some_ef {tps : List TyParamDecl} {θ : TySubst}
    {c : LLBC.RegionVar} {pg : GAbsProj} {pc : LLBCSharp.AbsProj} {σ : LLBCSharp.SymId}
    (h : substGAbsProjAt? tps θ c pg = some pc)
    (hsym : pc.containsSym σ = true) :
    pg.containsSym σ = true := by
  cases pg <;> dsimp only [substGAbsProjAt?] at h <;> split at h
  · cases h; simpa [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym] using hsym
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym] using hsym
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsSym] at hsym
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsSym] at hsym
  · cases h

private theorem containsSym_substGAbsProjDedup?_of_some_ef {tps : List TyParamDecl} {θ : TySubst}
    {pg : GAbsProj} {pc : LLBCSharp.AbsProj} {σ : LLBCSharp.SymId}
    (h : substGAbsProjDedup? tps θ pg = some pc)
    (hsym : pc.containsSym σ = true) :
    pg.containsSym σ = true := by
  cases pg <;> dsimp only [substGAbsProjDedup?] at h <;> split at h
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym] using hsym
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym] using hsym
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsSym] at hsym
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsSym] at hsym

private theorem fanoutExtraValsExpandPath_containsLoan_imp (loanOf : PathLoanFn)
    (tps : List TyParamDecl) (θ : TySubst) (cOpt : Option LLBC.RegionVar)
    (projs : List GAbsProj) {v : LLBCSharp.Val} {ℓ : LLBC.Loan}
    (hv : v ∈ fanoutExtraValsExpandPath loanOf tps θ cOpt projs)
    (hln : v.containsLoan ℓ = true) :
    ∃ pg ∈ projs, ∃ σ p, pg.containsSym σ = true ∧ loanOf σ p = ℓ := by
  dsimp only [fanoutExtraValsExpandPath] at hv
  rw [List.mem_flatMap] at hv
  rcases hv with ⟨pg, hpg, hv_pg⟩
  cases pg with
  | projBorrows σ τ R =>
    dsimp only at hv_pg
    cases cOpt with
    | some c =>
      dsimp only at hv_pg
      split at hv_pg
      · obtain ⟨p, hp⟩ := expandSymProjBorrowsVals_containsLoan_imp loanOf σ (some c) ℓ []
          (substGTySym θ τ) (List.any_eq_true.mpr ⟨v, hv_pg, hln⟩)
        exact ⟨_, hpg, σ, p, by simp [GAbsProj.containsSym], hp⟩
      · cases hv_pg
    | none =>
      dsimp only at hv_pg
      split at hv_pg
      · obtain ⟨p, hp⟩ := expandSymProjBorrowsVals_containsLoan_imp loanOf σ none ℓ []
          (substGTySym θ τ) (List.any_eq_true.mpr ⟨v, hv_pg, hln⟩)
        exact ⟨_, hpg, σ, p, by simp [GAbsProj.containsSym], hp⟩
      · cases hv_pg
  | projLoans σ τ R =>
    dsimp only at hv_pg
    cases cOpt with
    | some c =>
      dsimp only at hv_pg
      split at hv_pg
      · obtain ⟨p, hp⟩ := expandSymProjLoansVals_containsLoan_imp loanOf σ (some c) ℓ []
          (substGTySym θ τ) (List.any_eq_true.mpr ⟨v, hv_pg, hln⟩)
        exact ⟨_, hpg, σ, p, by simp [GAbsProj.containsSym], hp⟩
      · cases hv_pg
    | none =>
      dsimp only at hv_pg
      split at hv_pg
      · obtain ⟨p, hp⟩ := expandSymProjLoansVals_containsLoan_imp loanOf σ none ℓ []
          (substGTySym θ τ) (List.any_eq_true.mpr ⟨v, hv_pg, hln⟩)
        exact ⟨_, hpg, σ, p, by simp [GAbsProj.containsSym], hp⟩
      · cases hv_pg
  | pendingProjBorrows _ _ _ | pendingProjLoans _ _ _ => cases hv_pg

private theorem fanoutExtraValsExpandPath_containsSym_false (loanOf : PathLoanFn)
    (tps : List TyParamDecl) (θ : TySubst) (cOpt : Option LLBC.RegionVar)
    (projs : List GAbsProj) {v : LLBCSharp.Val} (σ : LLBCSharp.SymId)
    (hv : v ∈ fanoutExtraValsExpandPath loanOf tps θ cOpt projs) :
    v.containsSym σ = false := by
  dsimp only [fanoutExtraValsExpandPath] at hv
  rw [List.mem_flatMap] at hv
  rcases hv with ⟨pg, _, hv_pg⟩
  cases pg with
  | projBorrows σ₀ τ R =>
    dsimp only at hv_pg
    cases cOpt with
    | some c =>
      dsimp only at hv_pg
      split at hv_pg
      · have hno := expandSymProjBorrowsVals_containsSym_false loanOf σ₀ (some c) σ [] (substGTySym θ τ)
        rw [List.any_eq_false] at hno
        exact Bool.eq_false_iff.mpr (fun ht => by have := hno v hv_pg; simp [ht] at this)
      · cases hv_pg
    | none =>
      dsimp only at hv_pg
      split at hv_pg
      · have hno := expandSymProjBorrowsVals_containsSym_false loanOf σ₀ none σ [] (substGTySym θ τ)
        rw [List.any_eq_false] at hno
        exact Bool.eq_false_iff.mpr (fun ht => by have := hno v hv_pg; simp [ht] at this)
      · cases hv_pg
  | projLoans σ₀ τ R =>
    dsimp only at hv_pg
    cases cOpt with
    | some c =>
      dsimp only at hv_pg
      split at hv_pg
      · have hno := expandSymProjLoansVals_containsSym_false loanOf σ₀ (some c) σ [] (substGTySym θ τ)
        rw [List.any_eq_false] at hno
        exact Bool.eq_false_iff.mpr (fun ht => by have := hno v hv_pg; simp [ht] at this)
      · cases hv_pg
    | none =>
      dsimp only at hv_pg
      split at hv_pg
      · have hno := expandSymProjLoansVals_containsSym_false loanOf σ₀ none σ [] (substGTySym θ τ)
        rw [List.any_eq_false] at hno
        exact Bool.eq_false_iff.mpr (fun ht => by have := hno v hv_pg; simp [ht] at this)
      · cases hv_pg
  | pendingProjBorrows _ _ _ | pendingProjLoans _ _ _ => cases hv_pg

private theorem fanoutMappedProjsExpandPath_mem_unpack (tps : List TyParamDecl) (θ : TySubst)
    (cOpt : Option LLBC.RegionVar) (projs : List GAbsProj) {pc : LLBCSharp.AbsProj}
    (hpc : pc ∈ fanoutMappedProjsExpandPath tps θ cOpt projs) :
    ∃ pg ∈ projs,
      (match cOpt with | some c => substGAbsProjAt? tps θ c | none => substGAbsProjDedup? tps θ) pg =
        some pc := by
  dsimp only [fanoutMappedProjsExpandPath] at hpc
  rw [List.mem_filterMap] at hpc
  rcases hpc with ⟨pg, hpg, hsub⟩
  refine ⟨pg, hpg, ?_⟩
  cases pg with
  | projBorrows _ τ R | projLoans _ τ R =>
    dsimp only at hsub
    cases cOpt with
    | some c =>
      dsimp only at hsub
      split at hsub
      · cases hsub
      · exact hsub
    | none =>
      dsimp only at hsub
      split at hsub
      · cases hsub
      · exact hsub
  | pendingProjBorrows _ _ _ | pendingProjLoans _ _ _ => exact hsub

theorem substGStateExpandFanout_freshLoan (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {ℓ : LLBC.Loan}
    (hne : ∀ σ p,
      ((∃ B ∈ Ω.abs, B.isErased tps θ = false ∧ ∃ p' ∈ B.projs, p'.containsSym σ = true) ∨
       (∃ id v, Ω.lookupIdent? id = some v ∧ v.containsSym σ = true) ∨
       (∃ B ∈ Ω.abs, B.isErased tps θ = false ∧ ∃ v ∈ B.vals, v.containsSym σ = true)) →
      loanOf σ p ≠ ℓ)
    (hfresh : Ω.FreshLoan ℓ) :
    (substGStateExpandFanout loanOf symOf tps θ Ω).FreshLoan ℓ := by
  intro hc
  have h1 : Ω.containsLoan ℓ = true := by
    simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
    rcases hc with ⟨id, v, hid, hv⟩ | ⟨Bc, hBc, hln⟩
    · rw [substGStateExpandFanout_lookupIdent?] at hid
      cases hl : Ω.lookupIdent? id with
      | none => rw [hl] at hid; cases hid
      | some vg =>
        rw [hl] at hid
        simp only [Option.map_some, Option.some.injEq] at hid
        subst hid
        rcases substGValExpandPath_containsLoan_imp loanOf symOf θ ℓ hv with hvg | ⟨σ, p, hsym, hp⟩
        · exact Or.inl ⟨(id, vg), mem_of_lookup_eq_some_ef hl, hvg⟩
        · exact absurd hp (hne σ p (Or.inr (Or.inl ⟨id, vg, hl, hsym⟩)))
    · simp only [substGStateExpandFanout, mem_substGAbsListExpandFanoutAux_iff] at hBc
      rcases hBc with ⟨A, hA, hsub⟩
      have hner : A.isErased tps θ = false := by
        cases he : A.isErased tps θ
        · rfl
        · simp [substGRegionAbsExpandFanout?, he] at hsub
      obtain ⟨idx, cOpt, regs, rfl⟩ :=
        mem_substGRegionAbsExpandFanout?_unpack loanOf symOf hsub
      simp only [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan,
        LLBCSharp.RegionAbs.containsProjsLoan, Bool.or_eq_true, List.any_eq_true] at hln
      refine Or.inr ⟨A, hA, ?_⟩
      simp only [GRegionAbs.containsLoan, Bool.or_eq_true, List.any_eq_true]
      rcases hln with ⟨v, hv_mem, hv_ln⟩ | ⟨pc, hpc_mem, hpc_ln⟩
      · dsimp only [substGRegionAbsOneExpandPath] at hv_mem
        rw [List.mem_append] at hv_mem
        rcases hv_mem with hv_map | hv_extra
        · split at hv_map
          · rw [List.mem_map] at hv_map
            obtain ⟨vg, hvg, rfl⟩ := hv_map
            rcases substGValExpandPath_containsLoan_imp loanOf symOf θ ℓ hv_ln with hgl | ⟨σ, p, hsym, hp⟩
            · exact Or.inl ⟨vg, hvg, hgl⟩
            · exact absurd hp (hne σ p (Or.inr (Or.inr ⟨A, hA, hner, vg, hvg, hsym⟩)))
          · cases hv_map
        · obtain ⟨pg, hpg, σ, p, hsym, hp⟩ :=
            fanoutExtraValsExpandPath_containsLoan_imp loanOf tps θ cOpt A.projs hv_extra hv_ln
          exact absurd hp (hne σ p (Or.inl ⟨A, hA, hner, pg, hpg, hsym⟩))
      · dsimp only [substGRegionAbsOneExpandPath] at hpc_mem
        obtain ⟨pg, hpg, hpm⟩ := fanoutMappedProjsExpandPath_mem_unpack tps θ cOpt A.projs hpc_mem
        refine Or.inr ⟨pg, hpg, ?_⟩
        cases cOpt with
        | some c => exact containsLoan_substGAbsProjAt?_of_some_ef hpm hpc_ln
        | none => exact containsLoan_substGAbsProjDedup?_of_some_ef hpm hpc_ln
  rw [hfresh] at h1
  cases h1

theorem substGStateExpandFanout_freshSym (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {σ : LLBCSharp.SymId}
    (hne : ∀ σ₀ p,
      ((∃ id v, Ω.lookupIdent? id = some v ∧ v.containsSym σ₀ = true) ∨
       (∃ B ∈ Ω.abs, B.isErased tps θ = false ∧ ∃ v ∈ B.vals, v.containsSym σ₀ = true)) →
      symOf σ₀ p ≠ σ)
    (hfresh : Ω.FreshSym σ) :
    (substGStateExpandFanout loanOf symOf tps θ Ω).FreshSym σ := by
  intro hc
  have h1 : Ω.containsSym σ = true := by
    simp only [GState.containsSym, Bool.or_eq_true, List.any_eq_true]
    rcases hc with ⟨id, v, hid, hv⟩ | ⟨Bc, hBc, hsym⟩
    · rw [substGStateExpandFanout_lookupIdent?] at hid
      cases hl : Ω.lookupIdent? id with
      | none => rw [hl] at hid; cases hid
      | some vg =>
        rw [hl] at hid
        simp only [Option.map_some, Option.some.injEq] at hid
        subst hid
        rcases substGValExpandPath_containsSym_imp loanOf symOf θ σ hv with hvg | ⟨σ₀, p, hsym0, hp⟩
        · exact Or.inl ⟨(id, vg), mem_of_lookup_eq_some_ef hl, hvg⟩
        · exact absurd hp (hne σ₀ p (Or.inl ⟨id, vg, hl, hsym0⟩))
    · simp only [substGStateExpandFanout, mem_substGAbsListExpandFanoutAux_iff] at hBc
      rcases hBc with ⟨A, hA, hsub⟩
      have hner : A.isErased tps θ = false := by
        cases he : A.isErased tps θ
        · rfl
        · simp [substGRegionAbsExpandFanout?, he] at hsub
      obtain ⟨idx, cOpt, regs, rfl⟩ :=
        mem_substGRegionAbsExpandFanout?_unpack loanOf symOf hsub
      simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsValsSym,
        LLBCSharp.RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true] at hsym
      refine Or.inr ⟨A, hA, ?_⟩
      simp only [GRegionAbs.containsSym, Bool.or_eq_true, List.any_eq_true]
      rcases hsym with ⟨v, hv_mem, hv_sym⟩ | ⟨pc, hpc_mem, hpc_sym⟩
      · dsimp only [substGRegionAbsOneExpandPath] at hv_mem
        rw [List.mem_append] at hv_mem
        rcases hv_mem with hv_map | hv_extra
        · split at hv_map
          · rw [List.mem_map] at hv_map
            obtain ⟨vg, hvg, rfl⟩ := hv_map
            rcases substGValExpandPath_containsSym_imp loanOf symOf θ σ hv_sym with hgs | ⟨σ₀, p, hsym0, hp⟩
            · exact Or.inl ⟨vg, hvg, hgs⟩
            · exact absurd hp (hne σ₀ p (Or.inr ⟨A, hA, hner, vg, hvg, hsym0⟩))
          · cases hv_map
        · have hno := fanoutExtraValsExpandPath_containsSym_false loanOf tps θ cOpt A.projs σ hv_extra
          rw [hno] at hv_sym; cases hv_sym
      · dsimp only [substGRegionAbsOneExpandPath] at hpc_mem
        obtain ⟨pg, hpg, hpm⟩ := fanoutMappedProjsExpandPath_mem_unpack tps θ cOpt A.projs hpc_mem
        refine Or.inr ⟨pg, hpg, ?_⟩
        cases cOpt with
        | some c => exact containsSym_substGAbsProjAt?_of_some_ef hpm hpc_sym
        | none => exact containsSym_substGAbsProjDedup?_of_some_ef hpm hpc_sym
  rw [hfresh] at h1
  cases h1

theorem substGStateExpandFanout_not_containsBorrowShrRes (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {ℓ : LLBC.Loan}
    (hno : Ω.containsBorrowShrRes ℓ = false) :
    ¬ (substGStateExpandFanout loanOf symOf tps θ Ω).containsBorrowShrRes ℓ := by
  intro hc
  have h1 : Ω.containsBorrowShrRes ℓ = true := by
    simp only [GState.containsBorrowShrRes, Bool.or_eq_true, List.any_eq_true]
    rcases hc with ⟨id, v, hid, hv⟩ | ⟨Bc, hBc, hres⟩
    · rw [substGStateExpandFanout_lookupIdent?] at hid
      cases hl : Ω.lookupIdent? id with
      | none => rw [hl] at hid; cases hid
      | some vg =>
        rw [hl] at hid
        simp only [Option.map_some, Option.some.injEq] at hid
        subst hid
        rw [substGValExpandPath_containsBorrowShrRes] at hv
        exact Or.inl ⟨(id, vg), mem_of_lookup_eq_some_ef hl, hv⟩
    · simp only [substGStateExpandFanout, mem_substGAbsListExpandFanoutAux_iff] at hBc
      rcases hBc with ⟨A, hA, hsub⟩
      obtain ⟨idx, cOpt, regs, rfl⟩ :=
        mem_substGRegionAbsExpandFanout?_unpack loanOf symOf hsub
      dsimp only [LLBCSharp.RegionAbs.containsBorrowShrRes, substGRegionAbsOneExpandPath] at hres
      rw [List.any_eq_true] at hres
      rcases hres with ⟨v, hv_mem, hv_res⟩
      refine Or.inr ⟨A, hA, ?_⟩
      dsimp only [GRegionAbs.containsBorrowShrRes]
      rw [List.any_eq_true]
      rw [List.mem_append] at hv_mem
      rcases hv_mem with hv_map | hv_extra
      · split at hv_map
        · rw [List.mem_map] at hv_map
          obtain ⟨vg, hvg, rfl⟩ := hv_map
          rw [substGValExpandPath_containsBorrowShrRes] at hv_res
          exact ⟨vg, hvg, hv_res⟩
        · cases hv_map
      · have hno_res : ∀ (σ : LLBCSharp.SymId) (cOpt' : Option LLBC.RegionVar)
            (path : List Bool) (τc : LLBCSharp.Ty),
            (expandSymProjBorrowsVals loanOf σ cOpt' path τc).any (·.containsBorrowShrRes ℓ) = false := by
          intro σ cOpt' path τc
          induction τc generalizing path with
          | pair _ _ ih₀ ih₁ => simp [expandSymProjBorrowsVals, ih₀, ih₁]
          | refMut ρ τ_in =>
            dsimp only [expandSymProjBorrowsVals]
            cases cOpt' with
            | some c =>
              by_cases hc : (ρ == c && !τ_in.hasBorrows) = true
              · simp [hc, LLBCSharp.Val.containsBorrowShrRes]
              · simp [hc]
            | none =>
              by_cases hb : (!τ_in.hasBorrows) = true
              · simp [hb, LLBCSharp.Val.containsBorrowShrRes]
              · simp [hb]
          | _ => rfl
        have hno_resL : ∀ (σ : LLBCSharp.SymId) (cOpt' : Option LLBC.RegionVar)
            (path : List Bool) (τc : LLBCSharp.Ty),
            (expandSymProjLoansVals loanOf σ cOpt' path τc).any (·.containsBorrowShrRes ℓ) = false := by
          intro σ cOpt' path τc
          induction τc generalizing path with
          | pair _ _ ih₀ ih₁ => simp [expandSymProjLoansVals, ih₀, ih₁]
          | refMut ρ τ_in =>
            dsimp only [expandSymProjLoansVals]
            cases cOpt' with
            | some c =>
              by_cases hc : (ρ == c && !τ_in.hasBorrows) = true
              · simp [hc, LLBCSharp.Val.containsBorrowShrRes]
              · simp [hc]
            | none =>
              by_cases hb : (!τ_in.hasBorrows) = true
              · simp [hb, LLBCSharp.Val.containsBorrowShrRes]
              · simp [hb]
          | _ => rfl
        dsimp only [fanoutExtraValsExpandPath] at hv_extra
        rw [List.mem_flatMap] at hv_extra
        rcases hv_extra with ⟨pg, _, hv_pg⟩
        cases pg with
        | projBorrows σ τ R =>
          dsimp only at hv_pg
          cases cOpt <;> dsimp only at hv_pg <;> split at hv_pg
          · have hnt := List.any_eq_true.mpr ⟨v, hv_pg, hv_res⟩
            rw [hno_res] at hnt; cases hnt
          · cases hv_pg
          · have hnt := List.any_eq_true.mpr ⟨v, hv_pg, hv_res⟩
            rw [hno_res] at hnt; cases hnt
          · cases hv_pg
        | projLoans σ τ R =>
          dsimp only at hv_pg
          cases cOpt <;> dsimp only at hv_pg <;> split at hv_pg
          · have hnt := List.any_eq_true.mpr ⟨v, hv_pg, hv_res⟩
            rw [hno_resL] at hnt; cases hnt
          · cases hv_pg
          · have hnt := List.any_eq_true.mpr ⟨v, hv_pg, hv_res⟩
            rw [hno_resL] at hnt; cases hnt
          · cases hv_pg
        | pendingProjBorrows _ _ _ | pendingProjLoans _ _ _ => cases hv_pg
  rw [hno] at h1
  cases h1

/-! ### `findAbs?`, Abstraction Updates, `lookupHole?`, & `updateHole?` -/

theorem substGStateExpandFanout_uniqueAbsAt_fanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {aid : LLBCSharp.AbsId}
    (huniq : Ω.UniqueAbsAt aid) (idx : Nat) :
    (substGStateExpandFanout loanOf symOf tps θ Ω).UniqueAbsAt (fanoutAbsId aid idx) := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, substGStateExpandFanout]
  dsimp only [GState.UniqueAbsAt] at huniq
  rw [List.countP_eq_length_filter]
  have hperm := substGAbsListExpandFanoutAux_perm_flatMap loanOf symOf tps θ
    (mkFanoutMeta tps θ Ω.abs) Ω.abs
  rw [(hperm.filter _).length_eq]
  have hle : ∀ xs : List GRegionAbs,
      ((xs.flatMap (substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs))).filter
        (fun A => A.absId == fanoutAbsId aid idx)).length ≤
        (xs.filter (fun B => B.absId == aid)).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons B Bs ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons]
      have hsub_le :
          ((substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) B).filter
            (fun A => A.absId == fanoutAbsId aid idx)).length ≤
            if (B.absId == aid) = true then 1 else 0 := by
        by_cases hBeq : B.absId = aid
        · subst hBeq
          simp only [beq_self_eq_true, ↓reduceIte]
          have hnd : ((substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) B).map (·.absId)).Nodup := by
            rw [substGRegionAbsExpandFanout?_map_absId]; exact fanoutIds_nodup tps θ B
          exact uniqueAbsAt_of_nodup_map_absId hnd (fanoutAbsId B.absId idx)
        · have hBf : (B.absId == aid) = false := beq_false_of_ne hBeq
          simp only [hBf, Bool.false_eq_true, ↓reduceIte, Nat.le_zero]
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro X hX
          simp only [beq_iff_eq]
          obtain ⟨j, _, hXid⟩ := mem_substGRegionAbsExpandFanout?_absId loanOf symOf hX
          rw [hXid]
          exact fanoutAbsId_ne_of_fst_ne hBeq
      cases hBeq : (B.absId == aid)
      · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hsub_le ⊢; omega
      · simp only [hBeq, ↓reduceIte, List.length_cons] at hsub_le ⊢; omega
  exact Nat.le_trans (hle Ω.abs) huniq

private theorem find?_eq_of_perm_of_unique_ef {α : Type} {p : α → Bool}
    {xs ys : List α} (hperm : xs.Perm ys) (huniq : (ys.filter p).length ≤ 1) :
    xs.find? p = ys.find? p := by
  have hxuniq : (xs.filter p).length ≤ 1 := by rwa [hperm.filter p |>.length_eq]
  cases hf : ys.find? p with
  | none =>
    rw [List.find?_eq_none] at hf ⊢
    intro a ha; exact hf a (hperm.subset ha)
  | some y =>
    have hy : y ∈ ys := List.mem_of_find?_eq_some hf
    have hpy : p y = true := List.find?_some hf
    have hmemx : y ∈ xs := (hperm.mem_iff).mpr hy
    cases hfx : xs.find? p with
    | none =>
      have := (List.find?_eq_none.mp hfx) y hmemx
      rw [hpy] at this; exact absurd rfl this
    | some x =>
      have hx : x ∈ xs := List.mem_of_find?_eq_some hfx
      have hpx : p x = true := List.find?_some hfx
      have hxf : x ∈ xs.filter p := List.mem_filter.mpr ⟨hx, hpx⟩
      have hyf : y ∈ xs.filter p := List.mem_filter.mpr ⟨hmemx, hpy⟩
      rcases l_eq : xs.filter p with _ | ⟨z, zs⟩
      · rw [l_eq] at hxf; cases hxf
      · rw [l_eq, List.length_cons] at hxuniq
        have hzs : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hzs; rw [l_eq] at hxf hyf
        simp only [List.mem_singleton] at hxf hyf
        rw [hxf, hyf]

private theorem find?_flatMap_eq_of_unique_ef (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta)
    {aid : LLBCSharp.AbsId} {A : GRegionAbs} {xs : List GRegionAbs}
    (hA : xs.find? (fun B => B.absId == aid) = some A)
    (huniq : (xs.filter (fun B => B.absId == aid)).length ≤ 1) (idx : Nat) :
    (xs.flatMap (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList)).find?
        (fun Bc => Bc.absId == fanoutAbsId aid idx) =
      (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A).find?
        (fun Bc => Bc.absId == fanoutAbsId aid idx) := by
  induction xs with
  | nil => cases hA
  | cons B Bs ih =>
    simp only [List.find?_cons, List.flatMap_cons] at hA ⊢
    by_cases hB : (B.absId == aid) = true
    · simp only [hB, Option.some.injEq] at hA
      subst hA
      have hnone : ∀ C ∈ Bs, C.absId ≠ aid := by
        intro C hC heq
        simp only [List.filter_cons, hB, ↓reduceIte, List.length_cons] at huniq
        have hBm : C.absId == aid := beq_iff_eq.mpr heq
        have hpos : 0 < (Bs.filter (fun X => X.absId == aid)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hC, hBm⟩)
        omega
      have htail : (Bs.flatMap (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList)).find?
          (fun Bc => Bc.absId == fanoutAbsId aid idx) = none := by
        rw [List.find?_eq_none]
        intro Bc hBc
        rw [List.mem_flatMap] at hBc
        rcases hBc with ⟨C, hC, hsub⟩
        obtain ⟨j, _, hBid⟩ := mem_substGRegionAbsExpandFanout?_absId loanOf symOf hsub
        simp only [beq_iff_eq]
        rw [hBid]
        have hne : C.absId ≠ aid := fun he => hnone C hC he
        exact fanoutAbsId_ne_of_fst_ne hne
      cases hf : (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList B).find?
          (fun Bc => Bc.absId == fanoutAbsId aid idx) with
      | some Bc => rw [List.find?_append, hf]; rfl
      | none => rw [List.find?_append, hf, htail]; rfl
    · have hBf : (B.absId == aid) = false := Bool.eq_false_iff.mpr hB
      simp only [hBf] at hA
      have huniqBs : (Bs.filter (fun C => C.absId == aid)).length ≤ 1 := by
        simpa [List.filter_cons, hBf] using huniq
      have hhead : (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList B).find?
          (fun Bc => Bc.absId == fanoutAbsId aid idx) = none := by
        rw [List.find?_eq_none]
        intro Bc hBc
        obtain ⟨j, _, hBid⟩ := mem_substGRegionAbsExpandFanout?_absId loanOf symOf hBc
        simp only [beq_iff_eq]
        rw [hBid]
        exact fanoutAbsId_ne_of_fst_ne (fun he => hB (beq_iff_eq.mpr he))
      rw [List.find?_append, hhead]
      exact ih hA huniqBs

private theorem substGRegionAbsExpandFanout?_length (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta) (A : GRegionAbs) :
    (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A).length =
      A.fanoutCount tps θ := by
  dsimp only [substGRegionAbsExpandFanout?, GRegionAbs.fanoutCount]
  split
  · rfl
  · split
    · simp [List.length_map, List.length_zipIdx]
    · rfl

private theorem find?_substGRegionAbsExpandFanout?_eq_getElem? (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta)
    {A : GRegionAbs} {idx : Nat} (hidx : idx < A.fanoutCount tps θ) :
    (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A).find?
        (fun Bc => Bc.absId == fanoutAbsId A.absId idx) =
      (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A)[idx]? := by
  have hlen := substGRegionAbsExpandFanout?_length loanOf symOf tps θ metaList A
  have hid_eq : ∀ (k : Nat) (hk : k < (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A).length),
      (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A)[k].absId = fanoutAbsId A.absId k := by
    intro k hk
    have hmap := substGRegionAbsExpandFanout?_map_absId loanOf symOf tps θ metaList A
    have h1 := congrArg (·[k]?) hmap
    simp only [List.getElem?_map, GRegionAbs.fanoutIds, List.getElem?_range (hlen ▸ hk)] at h1
    simp only [List.getElem?_eq_getElem hk, Option.map_some, Option.some.injEq] at h1
    exact h1
  have hk_lt : idx < (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A).length := hlen ▸ hidx
  have hmem : (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A)[idx] ∈
      substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A := List.getElem_mem hk_lt
  have heq_id := hid_eq idx hk_lt
  cases hfind : (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A).find?
      (fun Bc => Bc.absId == fanoutAbsId A.absId idx) with
  | none =>
    have hf := (List.find?_eq_none.mp hfind) _ hmem
    simp [heq_id] at hf
  | some Bc =>
    have hBmem := List.mem_of_find?_eq_some hfind
    have hBid : Bc.absId = fanoutAbsId A.absId idx :=
      beq_iff_eq.mp (List.find?_some (p := fun Bc : LLBCSharp.RegionAbs => Bc.absId == fanoutAbsId A.absId idx) hfind)
    have heq_el : Bc = (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A)[idx] := by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hBmem
      have hjid := hBid.trans heq_id.symm
      rw [hid_eq j hj, hid_eq idx hk_lt] at hjid
      have hij := (fanoutAbsId_inj hjid).2
      subst hij; rfl
    rw [heq_el, List.getElem?_eq_getElem hk_lt]

theorem substGStateExpandFanout_findAbs?_of_not_erased (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (_hner : A.isErased tps θ = false) {idx : Nat} (hidx : idx < A.fanoutCount tps θ) :
    (substGStateExpandFanout loanOf symOf tps θ Ω).findAbs? (fanoutAbsId aid idx) =
      (substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) A)[idx]? := by
  have hAid : A.absId = aid := beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid) hA)
  have huniqC := substGStateExpandFanout_uniqueAbsAt_fanout loanOf symOf tps θ huniq idx
  dsimp only [LLBCSharp.State.UniqueAbsAt, substGStateExpandFanout] at huniqC
  rw [List.countP_eq_length_filter] at huniqC
  have hperm := substGAbsListExpandFanoutAux_perm_flatMap loanOf symOf tps θ
    (mkFanoutMeta tps θ Ω.abs) Ω.abs
  have huniqF : ((Ω.abs.flatMap (substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs))).filter
      (fun Bc => Bc.absId == fanoutAbsId aid idx)).length ≤ 1 := by
    rw [← (hperm.filter _).length_eq]; exact huniqC
  dsimp only [LLBCSharp.State.findAbs?, substGStateExpandFanout]
  rw [find?_eq_of_perm_of_unique_ef hperm huniqF]
  rw [find?_flatMap_eq_of_unique_ef loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) hA huniq idx]
  rw [← hAid]
  exact find?_substGRegionAbsExpandFanout?_eq_getElem? loanOf symOf tps θ _ hidx

theorem substGStateExpandFanout_findAbs?_of_erased (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (huniq : Ω.UniqueAbsAt aid) (hA : Ω.lookupAbs? aid = some A)
    (her : A.isErased tps θ = true) (idx : Nat) :
    (substGStateExpandFanout loanOf symOf tps θ Ω).findAbs? (fanoutAbsId aid idx) = none := by
  have hperm := substGAbsListExpandFanoutAux_perm_flatMap loanOf symOf tps θ
    (mkFanoutMeta tps θ Ω.abs) Ω.abs
  have huniqC := substGStateExpandFanout_uniqueAbsAt_fanout loanOf symOf tps θ huniq idx
  dsimp only [LLBCSharp.State.UniqueAbsAt, substGStateExpandFanout] at huniqC
  rw [List.countP_eq_length_filter] at huniqC
  have huniqF : ((Ω.abs.flatMap (substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs))).filter
      (fun Bc => Bc.absId == fanoutAbsId aid idx)).length ≤ 1 := by
    rw [← (hperm.filter _).length_eq]; exact huniqC
  dsimp only [LLBCSharp.State.findAbs?, substGStateExpandFanout]
  rw [find?_eq_of_perm_of_unique_ef hperm huniqF]
  rw [find?_flatMap_eq_of_unique_ef loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) hA huniq idx]
  simp [substGRegionAbsExpandFanout?, her]

private theorem uniqueAbsAt_all_eq_ef {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    ∀ B ∈ Ω.abs, B.absId = aid → B = A := by
  intro B hB hEq
  have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hAid : A.absId = aid := beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid) hA)
  by_cases hBA : B = A
  · exact hBA
  · have hlen : (Ω.abs.filter (fun C => C.absId == aid)).length ≤ 1 := huniq
    have h1 : A ∈ Ω.abs.filter (fun C => C.absId == aid) :=
      List.mem_filter.mpr ⟨hmemA, beq_iff_eq.mpr hAid⟩
    have h2 : B ∈ Ω.abs.filter (fun C => C.absId == aid) :=
      List.mem_filter.mpr ⟨hB, beq_iff_eq.mpr hEq⟩
    rcases l_eq : Ω.abs.filter (fun C => C.absId == aid) with _ | ⟨x, xs⟩
    · rw [l_eq] at h1; cases h1
    · rw [l_eq, List.length_cons] at hlen
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hxs; rw [l_eq] at h1 h2
      simp only [List.mem_singleton] at h1 h2
      exact absurd (h2.trans h1.symm) hBA

private theorem interleavePairs_map_ef {α β : Type} (g : α → β) :
    ∀ xs ys : List α, (interleavePairs xs ys).map g = interleavePairs (xs.map g) (ys.map g)
  | [], ys => by simp [interleavePairs]
  | x :: xs, [] => by simp [interleavePairs]
  | x :: xs, y :: ys => by
    simp only [List.map_cons, interleavePairs, interleavePairs_map_ef g xs ys]

private theorem substGAbsListExpandFanoutAux_map (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta)
    (f : GRegionAbs → GRegionAbs) (g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs) :
    ∀ xs : List GRegionAbs,
      (∀ B ∈ xs, substGRegionAbsExpandFanout? loanOf symOf tps θ metaList (f B) =
        (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList B).map g) →
      (∀ B₁ ∈ xs, ∀ B₂ ∈ xs, isFanoutPipeMainPair (f B₁) (f B₂) = isFanoutPipeMainPair B₁ B₂) →
      substGAbsListExpandFanoutAux loanOf symOf tps θ metaList (xs.map f) =
        (substGAbsListExpandFanoutAux loanOf symOf tps θ metaList xs).map g
  | [], _, _ => rfl
  | [B], hsub, _ => hsub B List.mem_cons_self
  | B₁ :: B₂ :: rest, hsub, hpair => by
    simp only [List.map_cons, substGAbsListExpandFanoutAux]
    rw [hpair B₁ List.mem_cons_self B₂ (List.mem_cons_of_mem _ List.mem_cons_self)]
    split
    · rw [List.map_append, interleavePairs_map_ef,
        hsub B₁ List.mem_cons_self, hsub B₂ (List.mem_cons_of_mem _ List.mem_cons_self),
        substGAbsListExpandFanoutAux_map loanOf symOf tps θ metaList f g rest
          (fun C hC => hsub C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC)))
          (fun C₁ hC₁ C₂ hC₂ => hpair C₁ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC₁))
            C₂ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC₂)))]
    · rw [List.map_append, hsub B₁ List.mem_cons_self]
      exact congrArg (_ ++ ·)
        (substGAbsListExpandFanoutAux_map loanOf symOf tps θ metaList f g (B₂ :: rest)
          (fun C hC => hsub C (List.mem_cons_of_mem _ hC))
          (fun C₁ hC₁ C₂ hC₂ => hpair C₁ (List.mem_cons_of_mem _ hC₁) C₂ (List.mem_cons_of_mem _ hC₂)))
termination_by xs => xs.length

private theorem mkFanoutMeta_map_eq_self_ef (tps : List TyParamDecl) (θ : TySubst)
    (f : GRegionAbs → GRegionAbs)
    (hf : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
      (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
      (f B).fanoutCount tps θ = B.fanoutCount tps θ) :
    ∀ xs : List GRegionAbs, mkFanoutMeta tps θ (xs.map f) = mkFanoutMeta tps θ xs
  | [] => rfl
  | B :: Bs => by
    rcases hf B with ⟨h1, h2, h3, h4, h5⟩
    simp only [List.map_cons, mkFanoutMeta, List.filterMap_cons, h4]
    cases hEr : B.isErased tps θ
    · simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, h3, h5]
      exact congrArg (_ :: ·) (mkFanoutMeta_map_eq_self_ef tps θ f hf Bs)
    · simp only [↓reduceIte]
      exact mkFanoutMeta_map_eq_self_ef tps θ f hf Bs

theorem substGRegionAbsExpandFanout?_zero_of_not_erased (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hner : A.isErased tps θ = false) :
    ∃ Ac : LLBCSharp.RegionAbs,
      (substGStateExpandFanout loanOf symOf tps θ Ω).findAbs? (fanoutAbsId aid 0) = some Ac ∧
      Ac.absId = fanoutAbsId aid 0 ∧
      ∃ extra, Ac.vals = A.vals.map (substGValExpandPath loanOf symOf θ) ++ extra := by
  have hAid : A.absId = aid :=
    beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid) hA)
  have hpos : 0 < A.fanoutCount tps θ := GRegionAbs.fanoutCount_pos_of_not_erased hner
  have hfind := substGStateExpandFanout_findAbs?_of_not_erased loanOf symOf tps θ hA huniq hner hpos
  dsimp only [substGRegionAbsExpandFanout?] at hfind
  simp only [hner, Bool.false_eq_true, ↓reduceIte] at hfind
  cases hf : A.isFannedOut
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero] at hfind
    exact ⟨_, hfind, by simp [substGRegionAbsOneExpandPath, hAid],
      _, rfl⟩
  · simp only [hf, ↓reduceIte] at hfind
    cases hreg : A.fanoutRegions tps θ with
    | nil =>
      have hcnt : A.fanoutCount tps θ = 0 := by simp [GRegionAbs.fanoutCount, hner, hf, hreg]
      omega
    | cons c cs =>
      simp only [hreg, List.zipIdx_cons, List.map_cons, List.getElem?_cons_zero, Nat.zero_add] at hfind
      exact ⟨_, hfind, by simp [substGRegionAbsOneExpandPath, hAid], _, rfl⟩

theorem substGStateExpandFanout_updateAbsVals (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hner : A.isErased tps θ = false) (vals' : List GVal) :
    ∃ Ac : LLBCSharp.RegionAbs,
      (substGStateExpandFanout loanOf symOf tps θ Ω).findAbs? (fanoutAbsId aid 0) = some Ac ∧
      substGStateExpandFanout loanOf symOf tps θ (Ω.updateAbsVals aid vals') =
        (substGStateExpandFanout loanOf symOf tps θ Ω).updateAbsVals (fanoutAbsId aid 0)
          (vals'.map (substGValExpandPath loanOf symOf θ) ++
            Ac.vals.drop (A.vals.map (substGValExpandPath loanOf symOf θ)).length) := by
  have hAid : A.absId = aid :=
    beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid) hA)
  have hpos : 0 < A.fanoutCount tps θ := GRegionAbs.fanoutCount_pos_of_not_erased hner
  have hlen := substGRegionAbsExpandFanout?_length loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) A
  cases hsubA : substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) A with
  | nil => rw [hsubA] at hlen; simp at hlen; omega
  | cons Ac rest =>
    have hfind := substGStateExpandFanout_findAbs?_of_not_erased loanOf symOf tps θ hA huniq hner hpos
    rw [hsubA, List.getElem?_cons_zero] at hfind
    refine ⟨Ac, hfind, ?_⟩
    let f : GRegionAbs → GRegionAbs := fun B => if B.absId == aid then { B with vals := vals' } else B
    let extra := Ac.vals.drop (A.vals.map (substGValExpandPath loanOf symOf θ)).length
    let g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs := fun C =>
      if C.absId == fanoutAbsId aid 0 then
        { C with vals := vals'.map (substGValExpandPath loanOf symOf θ) ++ extra }
      else C
    have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
        (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
        (f B).fanoutCount tps θ = B.fanoutCount tps θ := by
      intro B; dsimp only [f]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hpair : ∀ B₁ B₂ : GRegionAbs, isFanoutPipeMainPair (f B₁) (f B₂) = isFanoutPipeMainPair B₁ B₂ := by
      intro B₁ B₂; dsimp only [f]; split <;> split <;> rfl
    apply LLBCSharp.State.ext
    · intro _; rfl
    · dsimp only [substGStateExpandFanout, GState.updateAbsVals, LLBCSharp.State.updateAbsVals]
      rw [mkFanoutMeta_map_eq_self_ef tps θ f hmeta Ω.abs]
      apply substGAbsListExpandFanoutAux_map loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) f g Ω.abs
      · intro B hB
        by_cases hBeq : B.absId = aid
        · have hBA : B = A := uniqueAbsAt_all_eq_ef hA huniq B hB hBeq
          subst hBA
          have hcondB : (B.absId == aid) = true := beq_iff_eq.mpr hAid
          dsimp only [f]
          rw [hcondB]; simp only [↓reduceIte]
          have her' : ({ B with vals := vals' } : GRegionAbs).isErased tps θ = false := hner
          have hfB_eq : ({ B with vals := vals' } : GRegionAbs).isFannedOut = B.isFannedOut := rfl
          have hreg_eq : ({ B with vals := vals' } : GRegionAbs).fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
          have hzip_ge1 : ∀ (k : Nat) (xs : List LLBC.RegionVar), ∀ p ∈ xs.zipIdx k, k ≤ p.2 := by
            intro k xs
            induction xs generalizing k with
            | nil => intro p hp; cases hp
            | cons x xs ih =>
              intro p hp
              simp only [List.zipIdx_cons, List.mem_cons] at hp
              rcases hp with rfl | hp'
              · exact Nat.le_refl k
              · exact Nat.le_of_succ_le (ih (k + 1) p hp')
          dsimp only [substGRegionAbsExpandFanout?] at hsubA ⊢
          simp only [hner, Bool.false_eq_true, ↓reduceIte] at hsubA ⊢
          rw [her']; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hfB_eq]
          cases hfB : B.isFannedOut
          · simp only [hfB, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at hsubA
            rcases hsubA with ⟨rfl, rfl⟩
            simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true]
            dsimp only [g, substGRegionAbsOneExpandPath]
            have heq0 : (fanoutAbsId B.absId 0 == fanoutAbsId aid 0) = true := by
              rw [hAid, beq_self_eq_true]
            rw [heq0]; simp only [↓reduceIte]
            congr 1
            dsimp only [extra, substGRegionAbsOneExpandPath]
            rw [beq_self_eq_true]; simp only [↓reduceIte]
            rw [List.drop_left' (by simp)]
          · simp only [hfB, ↓reduceIte] at hsubA ⊢
            rw [hreg_eq]
            cases hreg : B.fanoutRegions tps θ with
            | nil => rw [hreg] at hsubA; simp at hsubA
            | cons c₀ cs =>
              rw [hreg] at hsubA
              simp only [List.zipIdx_cons, Nat.zero_add, List.map_cons, List.cons.injEq] at hsubA ⊢
              rcases hsubA with ⟨rfl, rfl⟩
              constructor
              · dsimp only [g, substGRegionAbsOneExpandPath]
                have heq0 : (fanoutAbsId B.absId 0 == fanoutAbsId aid 0) = true := by
                  rw [hAid, beq_self_eq_true]
                rw [heq0]; simp only [↓reduceIte]
                congr 1
                dsimp only [extra, substGRegionAbsOneExpandPath]
                rw [beq_self_eq_true]; simp only [↓reduceIte]
                rw [List.drop_left' (by simp)]
              · simp only [List.map_map, Function.comp_def]
                apply List.map_congr_left
                intro p hp
                have hp1 : 1 ≤ p.2 := hzip_ge1 1 cs p hp
                have hne0 : (fanoutAbsId B.absId p.2 == fanoutAbsId aid 0) = false :=
                  beq_false_of_ne (fun he => by have := (fanoutAbsId_inj he).2; omega)
                have hp0 : (p.2 == 0) = false := beq_false_of_ne (fun he => by omega)
                dsimp only [g, substGRegionAbsOneExpandPath]
                simp [hne0, hp0, hfB_eq]
        · have hBf : (B.absId == aid) = false := beq_false_of_ne hBeq
          dsimp only [f]; rw [hBf]; simp only [Bool.false_eq_true, ↓reduceIte]
          symm
          have hid_eq : ∀ C ∈ substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) B, g C = C := by
            intro C hC
            obtain ⟨j, _, hCid⟩ := mem_substGRegionAbsExpandFanout?_absId loanOf symOf hC
            have hne : (C.absId == fanoutAbsId aid 0) = false :=
              beq_false_of_ne (by rw [hCid]; exact fanoutAbsId_ne_of_fst_ne hBeq)
            dsimp only [g]; simp [hne]
          exact (List.map_congr_left hid_eq).trans (List.map_id _)
      · exact fun B₁ _ B₂ _ => hpair B₁ B₂

theorem substGStateExpandFanout_updateAbsNoPureShr (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (b : Bool) :
    substGStateExpandFanout loanOf symOf tps θ (Ω.updateAbsNoPureShr aid b) =
      (A.fanoutIds tps θ).foldl (fun S cid => S.updateAbsNoPureShr cid b)
        (substGStateExpandFanout loanOf symOf tps θ Ω) := by
  have hAid : A.absId = aid :=
    beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid) hA)
  let f : GRegionAbs → GRegionAbs := fun B => if B.absId == aid then { B with noPureShr := b } else B
  let g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs := fun C =>
    if (A.fanoutIds tps θ).contains C.absId then { C with noPureShr := b } else C
  have hfold : ∀ (cids : List LLBCSharp.AbsId) (S : LLBCSharp.State),
      let S' := cids.foldl (fun (S : LLBCSharp.State) cid => S.updateAbsNoPureShr cid b) S
      (∀ id, S'.get? id = S.get? id) ∧
      S'.abs = S.abs.map (fun C => if cids.contains C.absId then { C with noPureShr := b } else C) := by
    intro cids
    induction cids with
    | nil => intro S; exact ⟨fun _ => rfl, (List.map_id _).symm⟩
    | cons cid cids ih =>
      intro S
      obtain ⟨henv, habs⟩ := ih (S.updateAbsNoPureShr cid b)
      constructor
      · intro id; exact henv id
      · change (cids.foldl (fun (S : LLBCSharp.State) cid => S.updateAbsNoPureShr cid b)
            (S.updateAbsNoPureShr cid b)).abs = _
        rw [habs, LLBCSharp.State.updateAbsNoPureShr, List.map_map]
        apply List.map_congr_left
        intro C _
        dsimp only [Function.comp_def, List.elem_eq_mem]
        by_cases h1 : C.absId = cid
        · subst h1; simp
        · by_cases h2 : C.absId ∈ cids
          · simp [h1, h2]
          · simp [h1, h2, beq_false_of_ne h1]
  obtain ⟨henv, habs⟩ := hfold (A.fanoutIds tps θ) (substGStateExpandFanout loanOf symOf tps θ Ω)
  apply LLBCSharp.State.ext
  · intro id; exact (henv id).symm
  · change substGAbsListExpandFanoutAux loanOf symOf tps θ (mkFanoutMeta tps θ (Ω.updateAbsNoPureShr aid b).abs)
        (Ω.updateAbsNoPureShr aid b).abs =
      ((A.fanoutIds tps θ).foldl (fun (S : LLBCSharp.State) cid => S.updateAbsNoPureShr cid b)
        (substGStateExpandFanout loanOf symOf tps θ Ω)).abs
    rw [habs]
    have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
        (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
        (f B).fanoutCount tps θ = B.fanoutCount tps θ := by
      intro B; dsimp only [f]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    dsimp only [GState.updateAbsNoPureShr, substGStateExpandFanout]
    rw [mkFanoutMeta_map_eq_self_ef tps θ f hmeta Ω.abs]
    apply substGAbsListExpandFanoutAux_map loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) f g Ω.abs
    · intro B hB
      by_cases hBeq : B.absId = aid
      · have hBA : B = A := uniqueAbsAt_all_eq_ef hA huniq B hB hBeq
        subst hBA
        dsimp only [f]
        have hcondB : (B.absId == aid) = true := beq_iff_eq.mpr hAid
        rw [hcondB]; simp only [↓reduceIte]
        have hg_on : ∀ C ∈ substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) B,
            g C = { C with noPureShr := b } := by
          intro C hC
          have hm : C.absId ∈ B.fanoutIds tps θ := by
            rw [← substGRegionAbsExpandFanout?_map_absId loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) B]
            exact List.mem_map.mpr ⟨C, hC, rfl⟩
          dsimp only [g]; simp [hm]
        dsimp only [substGRegionAbsExpandFanout?]
        have hEr : ({ B with noPureShr := b } : GRegionAbs).isErased tps θ = B.isErased tps θ := rfl
        have hFan : ({ B with noPureShr := b } : GRegionAbs).isFannedOut = B.isFannedOut := rfl
        have hReg : ({ B with noPureShr := b } : GRegionAbs).fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
        rw [hEr, hFan, hReg]
        by_cases her : B.isErased tps θ
        · simp [her]
        · have herf : B.isErased tps θ = false := Bool.eq_false_iff.mpr her
          simp only [herf, Bool.false_eq_true, ↓reduceIte]
          cases hf : B.isFannedOut
          · simp only [Bool.false_eq_true, ↓reduceIte, List.map_singleton, List.cons.injEq, and_true]
            rw [hg_on _ (by simp [substGRegionAbsExpandFanout?, herf, hf])]
            rfl
          · simp only [↓reduceIte, List.map_map]
            apply List.map_congr_left
            intro p hp
            dsimp only [Function.comp_def]
            rw [hg_on _ (by
              simp only [substGRegionAbsExpandFanout?, herf, Bool.false_eq_true, ↓reduceIte, hf,
                List.mem_map]
              exact ⟨p, hp, rfl⟩)]
            rfl
      · dsimp only [f]; rw [beq_false_of_ne hBeq]; simp only [Bool.false_eq_true, ↓reduceIte]
        symm
        have hg_off : ∀ C ∈ substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) B,
            g C = C := by
          intro C hC
          obtain ⟨i, _, hCid⟩ := mem_substGRegionAbsExpandFanout?_absId loanOf symOf hC
          have hnot : ¬ (C.absId ∈ A.fanoutIds tps θ) := by
            intro hm
            obtain ⟨j, _, hAid'⟩ := mem_fanoutIds_iff.mp hm
            exact hBeq ((fanoutAbsId_inj (hCid.symm.trans hAid')).1.trans hAid)
          dsimp only [g]; simp [hnot]
        exact (List.map_congr_left hg_off).trans (List.map_id _)
    · intro B₁ _ B₂ _; dsimp only [f]; split <;> split <;> rfl

private theorem state_lookup_substGValHole_ef (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) (Ωc : LLBCSharp.State) :
    ∀ {h : GHole} {base : LLBCSharp.Hole} {v w : GVal},
      Ωc.lookup base = some (substGValExpandPath loanOf symOf θ v) →
      GHole.lookupVal? v h = some w →
      Ωc.lookup (substGValHole base h) = some (substGValExpandPath loanOf symOf θ w) := by
  intro h
  induction h with
  | hole =>
    intro base v w hbase hlook
    simp only [GHole.lookupVal?, Option.some.injEq] at hlook
    subst hlook; exact hbase
  | pairL h _ ih =>
    intro base v w hbase hlook
    cases v with
    | pair v₀ v₁ =>
      have hstep : Ωc.lookup (.step base .fst) = some (substGValExpandPath loanOf symOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValExpandPath]
      exact ih hstep hlook
    | _ => cases hlook
  | pairR _ h ih =>
    intro base v w hbase hlook
    cases v with
    | pair v₀ v₁ =>
      have hstep : Ωc.lookup (.step base .snd) = some (substGValExpandPath loanOf symOf θ v₁) := by
        simp [LLBCSharp.State.lookup, hbase, substGValExpandPath]
      exact ih hstep hlook
    | _ => cases hlook
  | sumLeft h _ ih =>
    intro base v w hbase hlook
    cases v with
    | left v₀ τ₁ =>
      have hstep : Ωc.lookup (.step base .left) = some (substGValExpandPath loanOf symOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValExpandPath]
      exact ih hstep hlook
    | _ => cases hlook
  | sumRight _ h ih =>
    intro base v w hbase hlook
    cases v with
    | right τ₀ v₀ =>
      have hstep : Ωc.lookup (.step base .right) = some (substGValExpandPath loanOf symOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValExpandPath]
      exact ih hstep hlook
    | _ => cases hlook
  | borrowMut _ h ih =>
    intro base v w hbase hlook
    cases v with
    | borrowMut ℓ v₀ =>
      have hstep : Ωc.lookup (.step base .borrowMut) = some (substGValExpandPath loanOf symOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValExpandPath]
      exact ih hstep hlook
    | _ => cases hlook
  | loanShr _ h ih =>
    intro base v w hbase hlook
    cases v with
    | loanShr ℓ v₀ =>
      have hstep : Ωc.lookup (.step base .loanShr) = some (substGValExpandPath loanOf symOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValExpandPath]
      exact ih hstep hlook
    | _ => cases hlook
  | inVar _ _ | inAbs _ _ _ =>
    intro base v w _ hlook
    cases v <;> cases hlook

private theorem lookupVal?_some_valStepOnly_ef :
    ∀ {h : GHole} {v w : GVal}, h.lookupVal? v = some w → h.valStepOnly = true := by
  intro h
  induction h with
  | hole => intro _ _ _; rfl
  | pairL _ _ ih => intro v _ hw; cases v <;> first | cases hw | exact ih hw
  | pairR _ _ ih => intro v _ hw; cases v <;> first | cases hw | exact ih hw
  | sumLeft _ _ ih => intro v _ hw; cases v <;> first | cases hw | exact ih hw
  | sumRight _ _ ih => intro v _ hw; cases v <;> first | cases hw | exact ih hw
  | borrowMut _ _ ih => intro v _ hw; cases v <;> first | cases hw | exact ih hw
  | loanShr _ _ ih => intro v _ hw; cases v <;> first | cases hw | exact ih hw
  | inVar _ _ | inAbs _ _ _ => intro v _ hw; cases v <;> cases hw

private theorem lookupHole?_some_isRootedClean_ef {Ω : GState} {h : GHole} {v : GVal}
    (hlook : Ω.lookupHole? h = some v) : h.isRootedClean = true := by
  cases h with
  | inVar _ h' =>
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    obtain ⟨w, _, hw⟩ := hlook
    exact lookupVal?_some_valStepOnly_ef hw
  | inAbs _ _ h' =>
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    obtain ⟨_, _, w, _, hw⟩ := hlook
    exact lookupVal?_some_valStepOnly_ef hw
  | _ => cases hlook

theorem substGStateExpandFanout_lookupHole? (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {h : GHole} {v : GVal}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : h.UniqueAbsIn Ω)
    (hlook : Ω.lookupHole? h = some v) :
    (substGStateExpandFanout loanOf symOf tps θ Ω).lookup (substGHoleFanout h) =
      some (substGValExpandPath loanOf symOf θ v) := by
  cases h with
  | inVar id h' =>
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    obtain ⟨v₀, hid, hv₀⟩ := hlook
    apply state_lookup_substGValHole_ef loanOf symOf θ _ _ hv₀
    simp [LLBCSharp.State.lookup, substGStateExpandFanout_lookupIdent?, hid]
  | inAbs aid idx h' =>
    have hrc := lookupHole?_some_isRootedClean_ef hlook
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    obtain ⟨A, hA, v₀, hv_idx, hv₀⟩ := hlook
    have hAmem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
    have hner : A.isErased tps θ = false := by
      cases he : A.isErased tps θ
      · rfl
      · have hempty := (her A hAmem he).1; simp [hempty] at hv_idx
    have huniqA : Ω.UniqueAbsAt aid := by
      have hvs : h'.valStepOnly = true := hrc
      simpa [GHole.UniqueAbsIn, GHole.absId?, hvs] using huniq
    obtain ⟨Ac, hfind, _, extra, hvals⟩ :=
      substGRegionAbsExpandFanout?_zero_of_not_erased loanOf symOf tps θ hA huniqA hner
    have hvals_idx : Ac.vals[idx]? = some (substGValExpandPath loanOf symOf θ v₀) := by
      have hlen : idx < (A.vals.map (substGValExpandPath loanOf symOf θ)).length := by
        simpa using (List.getElem?_eq_some_iff.mp hv_idx).1
      rw [hvals, List.getElem?_append_left hlen, List.getElem?_map, hv_idx]; rfl
    apply state_lookup_substGValHole_ef loanOf symOf θ _ _ hv₀
    simp [LLBCSharp.State.lookup, hfind, hvals_idx]
  | _ => cases hlook

private theorem state_update_substGValHole_ef (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) (Ωc : LLBCSharp.State) :
    ∀ {h : GHole} {base : LLBCSharp.Hole} {v w v' : GVal},
      Ωc.lookup base = some (substGValExpandPath loanOf symOf θ v) →
      GHole.updateVal? v h w = some v' →
      Ωc.update (substGValHole base h) (substGValExpandPath loanOf symOf θ w) =
        Ωc.update base (substGValExpandPath loanOf symOf θ v') := by
  intro h
  induction h with
  | hole =>
    intro base v w v' _ hupd
    simp only [GHole.updateVal?, Option.some.injEq] at hupd; subst hupd; rfl
  | pairL h _ ih =>
    intro base v w v' hbase hupd
    cases v with
    | pair v₀ v₁ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .fst) = some (substGValExpandPath loanOf symOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValExpandPath]
      rw [substGValHole, ih hstep hv₀']
      simp [LLBCSharp.State.update, hbase, substGValExpandPath]
    | _ => cases hupd
  | pairR _ h ih =>
    intro base v w v' hbase hupd
    cases v with
    | pair v₀ v₁ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₁', hv₁', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .snd) = some (substGValExpandPath loanOf symOf θ v₁) := by
        simp [LLBCSharp.State.lookup, hbase, substGValExpandPath]
      rw [substGValHole, ih hstep hv₁']
      simp [LLBCSharp.State.update, hbase, substGValExpandPath]
    | _ => cases hupd
  | sumLeft h _ ih =>
    intro base v w v' hbase hupd
    cases v with
    | left v₀ τ₁ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .left) = some (substGValExpandPath loanOf symOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValExpandPath]
      rw [substGValHole, ih hstep hv₀']
      simp [LLBCSharp.State.update, hbase, substGValExpandPath]
    | _ => cases hupd
  | sumRight _ h ih =>
    intro base v w v' hbase hupd
    cases v with
    | right τ₀ v₀ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .right) = some (substGValExpandPath loanOf symOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValExpandPath]
      rw [substGValHole, ih hstep hv₀']
      simp [LLBCSharp.State.update, hbase, substGValExpandPath]
    | _ => cases hupd
  | borrowMut _ h ih =>
    intro base v w v' hbase hupd
    cases v with
    | borrowMut ℓ v₀ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .borrowMut) = some (substGValExpandPath loanOf symOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValExpandPath]
      rw [substGValHole, ih hstep hv₀']
      simp [LLBCSharp.State.update, hbase, substGValExpandPath]
    | _ => cases hupd
  | loanShr _ h ih =>
    intro base v w v' hbase hupd
    cases v with
    | loanShr ℓ v₀ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .loanShr) = some (substGValExpandPath loanOf symOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValExpandPath]
      rw [substGValHole, ih hstep hv₀']
      simp [LLBCSharp.State.update, hbase, substGValExpandPath]
    | _ => cases hupd
  | inVar _ _ | inAbs _ _ _ =>
    intro base v w v' _ hupd
    cases v <;> cases hupd

private theorem list_set_append_left_ef {α : Type} :
    ∀ (xs ys : List α) {i : Nat} (a : α), i < xs.length →
      (xs ++ ys).set i a = xs.set i a ++ ys
  | [], _, _, _, h => by cases h
  | _ :: _, _, 0, _, _ => rfl
  | _ :: xs, ys, i + 1, a, h => by
    simp only [List.cons_append, List.set_cons_succ, List.length_cons] at h ⊢
    exact congrArg (_ :: ·) (list_set_append_left_ef xs ys a (by omega))

theorem substGStateExpandFanout_updateHole? (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω Ω' : GState} {h : GHole} {w : GVal}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : h.UniqueAbsIn Ω)
    (hupd : Ω.updateHole? h w = some Ω') :
    (substGStateExpandFanout loanOf symOf tps θ Ω).update (substGHoleFanout h)
        (substGValExpandPath loanOf symOf θ w) =
      some (substGStateExpandFanout loanOf symOf tps θ Ω') := by
  cases h with
  | inVar id h' =>
    simp only [GState.updateHole?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hupd
    obtain ⟨v₀, hid, v', hv', rfl⟩ := hupd
    have hbase : (substGStateExpandFanout loanOf symOf tps θ Ω).lookup (.id id) =
        some (substGValExpandPath loanOf symOf θ v₀) := by
      simp [LLBCSharp.State.lookup, substGStateExpandFanout_lookupIdent?, hid]
    rw [substGHoleFanout, state_update_substGValHole_ef loanOf symOf θ _ hbase hv']
    simp [LLBCSharp.State.update, substGStateExpandFanout_setIdent]
  | inAbs aid idx h' =>
    simp only [GState.updateHole?, Option.bind_eq_some_iff] at hupd
    obtain ⟨A, hA, hrest⟩ := hupd
    split at hrest
    · rename_i hlen
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
      obtain ⟨v₀, hv_idx, v', hv', rfl⟩ := hrest
      have hAmem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
      have hner : A.isErased tps θ = false := by
        cases he : A.isErased tps θ
        · rfl
        · have hempty := (her A hAmem he).1; simp [hempty] at hlen
      have huniqA : Ω.UniqueAbsAt aid := by
        simpa [GHole.UniqueAbsIn, GHole.absId?] using huniq
      obtain ⟨Ac, hfind, hupdState⟩ :=
        substGStateExpandFanout_updateAbsVals loanOf symOf tps θ hA huniqA hner (A.vals.set idx v')
      obtain ⟨Ac₀, hfind₀, _, extra, hvals⟩ :=
        substGRegionAbsExpandFanout?_zero_of_not_erased loanOf symOf tps θ hA huniqA hner
      have hAcEq : Ac = Ac₀ := by rw [hfind] at hfind₀; cases hfind₀; rfl
      rw [hAcEq] at hupdState
      have hlenm : idx < (A.vals.map (substGValExpandPath loanOf symOf θ)).length := by
        simpa using hlen
      have hlenAc : idx < Ac₀.vals.length := by
        rw [hvals, List.length_append]; omega
      have hvals_idx : Ac₀.vals[idx]? = some (substGValExpandPath loanOf symOf θ v₀) := by
        rw [hvals, List.getElem?_append_left hlenm, List.getElem?_map, hv_idx]; rfl
      have hbase : (substGStateExpandFanout loanOf symOf tps θ Ω).lookup
          (.abs (fanoutAbsId aid 0) idx) = some (substGValExpandPath loanOf symOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hfind₀, hvals_idx]
      rw [substGHoleFanout, state_update_substGValHole_ef loanOf symOf θ _ hbase hv']
      simp only [LLBCSharp.State.update, hfind₀, hlenAc, ↓reduceIte, Option.some.injEq]
      rw [hupdState]
      congr 2
      rw [hvals, list_set_append_left_ef _ _ _ hlenm, List.map_set, List.drop_left' rfl]
    · cases hrest
  | _ => cases hupd

private theorem substGValHole_absId?_ef (base : LLBCSharp.Hole) :
    ∀ {h : GHole}, h.valStepOnly = true → (substGValHole base h).absId? = base.absId?
  | .hole, _ => rfl
  | .pairL _ _, hh | .pairR _ _, hh | .sumLeft _ _, hh | .sumRight _ _, hh
  | .borrowMut _ _, hh | .loanShr _ _, hh => substGValHole_absId?_ef (.step base _) hh
  | .inVar _ _, hh | .inAbs _ _ _, hh => by cases hh

private theorem uniqueAbsIn_of_all_ef {Ω : GState} (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (h : GHole) : h.UniqueAbsIn Ω := by
  cases h with
  | inAbs aid _ _ => exact huniq aid
  | _ => simp [GHole.UniqueAbsIn, GHole.absId?]

theorem substGStateExpandFanout_uniqueAbsIn (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {h : GHole}
    (hh : h.isRootedClean = true) (huniq : h.UniqueAbsIn Ω) :
    (substGHoleFanout h).UniqueAbsIn (substGStateExpandFanout loanOf symOf tps θ Ω) := by
  cases h with
  | inVar x h' =>
    have habs : (substGValHole (.id x) h').absId? = none := substGValHole_absId?_ef (.id x) hh
    simp [LLBCSharp.Hole.UniqueAbsIn, substGHoleFanout, habs]
  | inAbs aid idx h' =>
    have habs : (substGValHole (.abs aid idx) h').absId? = some aid :=
      substGValHole_absId?_ef (.abs aid idx) hh
    have hvs : h'.valStepOnly = true := hh
    have huniqA : Ω.UniqueAbsAt aid := by simpa [GHole.UniqueAbsIn, GHole.absId?, hvs] using huniq
    have hfid : (substGHoleFanout (.inAbs aid idx h')).absId? = some (fanoutAbsId aid 0) := by
      dsimp only [substGHoleFanout]
      exact substGValHole_absId?_ef (.abs (fanoutAbsId aid 0) idx) hh
    simp only [LLBCSharp.Hole.UniqueAbsIn, hfid]
    exact substGStateExpandFanout_uniqueAbsAt_fanout loanOf symOf tps θ huniqA 0
  | _ => cases hh

/-! ### `substSym` and `substLoan` Commutation -/

private theorem val_substSym_of_containsSym_false (σ : LLBCSharp.SymId) (w : LLBCSharp.Val) :
    ∀ v : LLBCSharp.Val, v.containsSym σ = false → LLBCSharp.Val.substSym σ w v = v
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .ignored _, _
  | .loanMut _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _ => rfl
  | .symB σ' τ, h => by
    simp only [LLBCSharp.Val.containsSym] at h
    have hne : σ ≠ σ' := fun he => by subst he; simp at h
    dsimp only [LLBCSharp.Val.substSym]
    split
    · rename_i hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      first | exact absurd hs.1 hne | exact absurd hs.1.symm hne
    · rfl
  | .sym σ' τ, h => by
    simp only [LLBCSharp.Val.containsSym] at h
    have hne : σ ≠ σ' := fun he => by subst he; simp at h
    dsimp only [LLBCSharp.Val.substSym]
    split
    · rename_i hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      first | exact absurd hs.1 hne | exact absurd hs.1.symm hne
    · rfl
  | .left v _, h => by
    simp only [LLBCSharp.Val.containsSym] at h
    simp [LLBCSharp.Val.substSym, val_substSym_of_containsSym_false σ w v h]
  | .right v _, h => by
    simp only [LLBCSharp.Val.containsSym] at h
    simp [LLBCSharp.Val.substSym, val_substSym_of_containsSym_false σ w v h]
  | .pair v₀ v₁, h => by
    simp only [LLBCSharp.Val.containsSym, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Val.substSym, val_substSym_of_containsSym_false σ w v₀ h.1,
      val_substSym_of_containsSym_false σ w v₁ h.2]
  | .borrowMut _ v, h => by
    simp only [LLBCSharp.Val.containsSym] at h
    simp [LLBCSharp.Val.substSym, val_substSym_of_containsSym_false σ w v h]
  | .loanShr _ v, h => by
    simp only [LLBCSharp.Val.containsSym] at h
    simp [LLBCSharp.Val.substSym, val_substSym_of_containsSym_false σ w v h]

theorem substGValExpandPath_substSym (loanOf : PathLoanFn) (symOf : PathSymFn) (θ : TySubst)
    (σ_old : LLBCSharp.SymId) (w : GVal) :
    ∀ v : GVal,
      v.noSymB σ_old = true →
      (∀ σ₀ p, v.containsSym σ₀ = true → symOf σ₀ p ≠ σ_old) →
      GVal.symSizeMatches false (fun _ => 0) θ σ_old w v = true →
      substGValExpandPath loanOf symOf θ (GVal.substSym σ_old w v) =
        LLBCSharp.Val.substSym σ_old (substGValExpandPath loanOf symOf θ w)
          (substGValExpandPath loanOf symOf θ v)
  | .lit l, _, _, _ => by cases l <;> rfl
  | .unit, _, _, _ | .bot _, _, _, _ | .ignored _, _, _, _
  | .loanMut _ _, _, _, _ | .borrowShr _ _, _, _, _ | .resBorrowMut _ _, _, _, _ => rfl
  | .sym σ τ, _, _, hsz => by
    dsimp only [GVal.substSym, substGValExpandPath]
    by_cases h : σ = σ_old
    · subst h
      simp only [GVal.symSizeMatches, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hsz
      have hwt : (substGValWith false (fun _ => 0) θ w).sizeof = (substGTySym θ w.ty).sizeof := by
        rw [← LLBCSharp.Val.sizeof_ty]
        exact sizeof_eq_of_eqUpToRegions (substGValWith_ty false (fun _ => 0) θ w)
      have hszw : (substGValExpandPath loanOf symOf θ w).sizeof = (substGTySym θ τ).sizeof := by
        rw [substGValExpandPath_sizeof, ← hwt, hsz]
      simp [↓reduceIte, LLBCSharp.Val.substSym, hszw]
    · have hne : (σ == σ_old) = false := beq_false_of_ne h
      simp [hne, substGValExpandPath, LLBCSharp.Val.substSym]
  | .symB σ τ, hnb, hne_sym, _ => by
    have hσ : σ ≠ σ_old := by simpa [GVal.noSymB, beq_iff_eq] using hnb
    have hno : (expandSymBVal loanOf symOf σ [] (substGTySym θ τ)).containsSym σ_old = false := by
      cases hc : (expandSymBVal loanOf symOf σ [] (substGTySym θ τ)).containsSym σ_old
      · rfl
      · rcases expandSymBVal_containsSym_imp loanOf symOf σ σ_old [] (substGTySym θ τ) hc with rfl | ⟨p, hp⟩
        · exact absurd rfl hσ
        · exact absurd hp (hne_sym σ p (by simp [GVal.containsSym]))
    dsimp only [GVal.substSym, substGValExpandPath]
    exact (val_substSym_of_containsSym_false σ_old (substGValExpandPath loanOf symOf θ w) _ hno).symm
  | .left v τ₁, hnb, hne_sym, hsz => by
    simp [GVal.substSym, substGValExpandPath, LLBCSharp.Val.substSym,
      substGValExpandPath_substSym loanOf symOf θ σ_old w v hnb hne_sym hsz]
  | .right τ₀ v, hnb, hne_sym, hsz => by
    simp [GVal.substSym, substGValExpandPath, LLBCSharp.Val.substSym,
      substGValExpandPath_substSym loanOf symOf θ σ_old w v hnb hne_sym hsz]
  | .pair v₀ v₁, hnb, hne_sym, hsz => by
    simp only [GVal.noSymB, Bool.and_eq_true] at hnb
    simp only [GVal.symSizeMatches, Bool.and_eq_true] at hsz
    simp [GVal.substSym, substGValExpandPath, LLBCSharp.Val.substSym,
      substGValExpandPath_substSym loanOf symOf θ σ_old w v₀ hnb.1
        (fun σ₀ p hs => hne_sym σ₀ p (by simp [GVal.containsSym, hs])) hsz.1,
      substGValExpandPath_substSym loanOf symOf θ σ_old w v₁ hnb.2
        (fun σ₀ p hs => hne_sym σ₀ p (by simp [GVal.containsSym, hs])) hsz.2]
  | .borrowMut ℓ v, hnb, hne_sym, hsz => by
    simp [GVal.substSym, substGValExpandPath, LLBCSharp.Val.substSym,
      substGValExpandPath_substSym loanOf symOf θ σ_old w v hnb hne_sym hsz]
  | .loanShr ℓ v, hnb, hne_sym, hsz => by
    simp [GVal.substSym, substGValExpandPath, LLBCSharp.Val.substSym,
      substGValExpandPath_substSym loanOf symOf θ σ_old w v hnb hne_sym hsz]

private theorem lookup_map_snd_ef {α β γ : Type} [BEq α] [LawfulBEq α] (f : β → γ) (q : α) :
    ∀ xs : List (α × β), (xs.map fun (k, v) => (k, f v)).lookup q = (xs.lookup q).map f
  | [] => rfl
  | (k, v) :: rest => by
    simp only [List.map_cons, List.lookup]
    cases q == k
    · exact lookup_map_snd_ef f q rest
    · rfl

theorem substGStateExpandFanout_substSym (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {σ_old : LLBCSharp.SymId} {w : GVal}
    (hnb : Ω.noSymBFanout σ_old) (hsz : Ω.symSizeMatchesAtFanout θ σ_old w)
    (hne_sym : ∀ σ₀ p,
      ((∃ id v, Ω.lookupIdent? id = some v ∧ v.containsSym σ₀ = true) ∨
       (∃ B ∈ Ω.abs, B.isErased tps θ = false ∧ ∃ v ∈ B.vals, v.containsSym σ₀ = true)) →
      symOf σ₀ p ≠ σ_old) :
    substGStateExpandFanout loanOf symOf tps θ (Ω.substSym σ_old w) =
      (substGStateExpandFanout loanOf symOf tps θ Ω).substSym σ_old
        (substGValExpandPath loanOf symOf θ w) := by
  let f : GRegionAbs → GRegionAbs := fun A => { A with vals := A.vals.map (GVal.substSym σ_old w) }
  let g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs :=
    LLBCSharp.RegionAbs.substSym σ_old (substGValExpandPath loanOf symOf θ w)
  have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
      (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
      (f B).fanoutCount tps θ = B.fanoutCount tps θ := by
    intro _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  apply LLBCSharp.State.ext
  · intro q
    rw [substGStateExpandFanout_lookupIdent?, LLBCSharp.State.substSym_apply,
      substGStateExpandFanout_lookupIdent?]
    dsimp only [GState.substSym, GState.lookupIdent?]
    rw [lookup_map_snd_ef (GVal.substSym σ_old w) q Ω.env]
    cases hlook : Ω.env.lookup q with
    | none => rfl
    | some v =>
      simp only [Option.map_some]
      exact congrArg some (substGValExpandPath_substSym loanOf symOf θ σ_old w v
        (hnb.1 q v hlook) (fun σ₀ p hs => hne_sym σ₀ p (Or.inl ⟨q, v, hlook, hs⟩))
        (hsz.1 q v hlook))
  · dsimp only [substGStateExpandFanout, GState.substSym, LLBCSharp.State.substSym]
    rw [mkFanoutMeta_map_eq_self_ef tps θ f hmeta Ω.abs]
    apply substGAbsListExpandFanoutAux_map loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) f g Ω.abs
    · intro B hB
      dsimp only [substGRegionAbsExpandFanout?]
      have hEr : (f B).isErased tps θ = B.isErased tps θ := rfl
      have hFan : (f B).isFannedOut = B.isFannedOut := rfl
      have hReg : (f B).fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
      rw [hEr]
      by_cases her : B.isErased tps θ
      · simp [her]
      · have herf : B.isErased tps θ = false := Bool.eq_false_iff.mpr her
        simp only [herf, Bool.false_eq_true, ↓reduceIte]
        have hvals_eq : (B.vals.map (GVal.substSym σ_old w)).map (substGValExpandPath loanOf symOf θ) =
            (B.vals.map (substGValExpandPath loanOf symOf θ)).map
              (LLBCSharp.Val.substSym σ_old (substGValExpandPath loanOf symOf θ w)) := by
          simp only [List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro v hv
          exact substGValExpandPath_substSym loanOf symOf θ σ_old w v
            (hnb.2 B hB v hv) (fun σ₀ p hs => hne_sym σ₀ p (Or.inr ⟨B, hB, herf, v, hv, hs⟩))
            (hsz.2 B hB v hv)
        have hextra_eq : ∀ cOpt v, v ∈ fanoutExtraValsExpandPath loanOf tps θ cOpt B.projs →
            LLBCSharp.Val.substSym σ_old (substGValExpandPath loanOf symOf θ w) v = v := by
          intro cOpt v hv
          exact val_substSym_of_containsSym_false σ_old _ v
            (fanoutExtraValsExpandPath_containsSym_false loanOf tps θ cOpt B.projs σ_old hv)
        have hprojs : (f B).projs = B.projs := rfl
        have hwaits : (f B).waitsOn = B.waitsOn := rfl
        have hedge : (f B).edgeOutIds = B.edgeOutIds := rfl
        have hnps : (f B).noPureShr = B.noPureShr := rfl
        have hfid : (f B).absId = B.absId := rfl
        have hvals' : (f B).vals = B.vals.map (GVal.substSym σ_old w) := rfl
        have hreg_list : (f B).regions = B.regions := rfl
        rw [hFan, hReg]
        cases hf : B.isFannedOut
        · simp only [Bool.false_eq_true, ↓reduceIte, List.map_singleton]
          dsimp only [g, LLBCSharp.RegionAbs.substSym, substGRegionAbsOneExpandPath]
          simp only [beq_self_eq_true, ↓reduceIte, List.map_append]
          rw [hFan, hprojs, hwaits, hedge, hnps, hfid, hvals', hreg_list, hvals_eq,
            (List.map_congr_left (hextra_eq none)).trans (List.map_id _)]
        · simp only [↓reduceIte, List.map_map]
          apply List.map_congr_left
          intro p hp
          dsimp only [Function.comp_def, g, LLBCSharp.RegionAbs.substSym, substGRegionAbsOneExpandPath]
          cases hz : p.2 == 0
          · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
            rw [hFan, hprojs, hwaits, hedge, hnps, hfid, hreg_list,
              (List.map_congr_left (hextra_eq (some p.1))).trans (List.map_id _)]
          · simp only [↓reduceIte, List.map_append]
            rw [hFan, hprojs, hwaits, hedge, hnps, hfid, hvals', hreg_list, hvals_eq,
              (List.map_congr_left (hextra_eq (some p.1))).trans (List.map_id _)]
    · intro B₁ _ B₂ _; rfl

/-! ## Section 2: Operational Judgments, `envTypesPreserved`, & `EvalStmtGen` Helpers -/

def GVal.hasNoSymBNode : GVal → Bool
  | .symB _ _ => false
  | .left v _ | .right _ v | .borrowMut _ v | .loanShr _ v => v.hasNoSymBNode
  | .pair v₀ v₁ => v₀.hasNoSymBNode && v₁.hasNoSymBNode
  | _ => true

private theorem substGValExpandPath_containsSym_of_hasNoSymBNode
    (loanOf : PathLoanFn) (symOf : PathSymFn) (θ : TySubst) (σ : LLBCSharp.SymId)
    {v : GVal} (h : v.hasNoSymBNode = true) :
    (substGValExpandPath loanOf symOf θ v).containsSym σ = v.containsSym σ := by
  induction v with
  | lit l => cases l <;> rfl
  | unit | bot _ | ignored _ | sym _ _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ => rfl
  | symB _ _ => cases h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [GVal.hasNoSymBNode, Bool.and_eq_true] at h
    simp [substGValExpandPath, LLBCSharp.Val.containsSym, GVal.containsSym, ih₀ h.1, ih₁ h.2]

theorem copyValGen_hasNoSymBNode {tps : List TyParamDecl} {Ω : GState} :
    ∀ {v v' : GVal}, CopyValGen tps Ω v v' → v'.hasNoSymBNode = true
  | _, _, .scalar _ | _, _, .unit | _, _, .sharedBorrow _ _ | _, _, .sym _ _ => rfl
  | _, _, .sharedLoan hc => copyValGen_hasNoSymBNode hc
  | _, _, .sumLeft hc => by dsimp only [GVal.hasNoSymBNode]; exact copyValGen_hasNoSymBNode hc
  | _, _, .sumRight hc => by dsimp only [GVal.hasNoSymBNode]; exact copyValGen_hasNoSymBNode hc
  | _, _, .pair h₀ h₁ _ => by
    simp [GVal.hasNoSymBNode, copyValGen_hasNoSymBNode h₀, copyValGen_hasNoSymBNode h₁]

def CopyValGen.symFreshFromSymOf {tps : List TyParamDecl} (symOf : PathSymFn) :
    ∀ {Ω : GState} {v v' : GVal}, CopyValGen tps Ω v v' → Prop
  | _, _, _, .sharedLoan hc | _, _, _, .sumLeft hc | _, _, _, .sumRight hc =>
    hc.symFreshFromSymOf symOf
  | _, _, _, .pair h₀ h₁ _ => h₀.symFreshFromSymOf symOf ∧ h₁.symFreshFromSymOf symOf
  | _, _, _, .sym (σ' := σ') _ _ => ∀ σ₀ p, symOf σ₀ p ≠ σ'
  | _, _, _, _ => True

theorem copyValGen_substExpandFanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) {Ω : GState} :
    ∀ {v v' : GVal} (hc : CopyValGen tps Ω v v'),
      hc.symFreshFromSymOf symOf →
      LLBCSharp.CopyVal .llbcSharp (substGStateExpandFanout loanOf symOf tps θ Ω)
        (substGValExpandPath loanOf symOf θ v) (substGValExpandPath loanOf symOf θ v')
  | _, _, .scalar l, _ => by cases l <;> exact LLBCSharp.CopyVal.scalar _
  | _, _, .unit, _ => LLBCSharp.CopyVal.scalar .unit
  | _, _, .sharedBorrow ℓ τ, _ => LLBCSharp.CopyVal.sharedBorrow ℓ (substGTySym θ τ)
  | _, _, .sharedLoan hc, hf =>
    LLBCSharp.CopyVal.sharedLoan (copyValGen_substExpandFanout loanOf symOf hval hc hf)
  | _, _, .sumLeft hc, hf =>
    LLBCSharp.CopyVal.sumLeft (copyValGen_substExpandFanout loanOf symOf hval hc hf)
  | _, _, .sumRight hc, hf =>
    LLBCSharp.CopyVal.sumRight (copyValGen_substExpandFanout loanOf symOf hval hc hf)
  | _, _, .pair (v'₀ := v'₀) (v'₁ := v'₁) h₀ h₁ hdisj, hf => by
    refine LLBCSharp.CopyVal.pair
      (copyValGen_substExpandFanout loanOf symOf hval h₀ hf.1)
      (copyValGen_substExpandFanout loanOf symOf hval h₁ hf.2) (fun σ hσ => ?_)
    rw [substGValExpandPath_containsSym_of_hasNoSymBNode loanOf symOf θ σ
      (copyValGen_hasNoSymBNode h₀)] at hσ
    rw [substGValExpandPath_containsSym_of_hasNoSymBNode loanOf symOf θ σ
      (copyValGen_hasNoSymBNode h₁)]
    exact hdisj σ hσ
  | _, _, .sym hfresh hcopy, hf => by
    refine LLBCSharp.CopyVal.sym (Or.inr rfl) ?_ (substGTySym_isCopy_of_isCopyOf_multi hval hcopy)
    exact substGStateExpandFanout_freshSym loanOf symOf tps θ (fun σ₀ p _ => hf σ₀ p) hfresh

theorem sharedLoanStepGen_substExpandFanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {v v' : GVal} {ℓ : LLBC.Loan}
    (hne : ∀ σ p, loanOf σ p ≠ ℓ)
    (hstep : SharedLoanStepGen Ω v v' ℓ) :
    LLBCSharp.SharedLoanStep (substGStateExpandFanout loanOf symOf tps θ Ω)
      (substGValExpandPath loanOf symOf θ v) (substGValExpandPath loanOf symOf θ v') ℓ := by
  cases hstep with
  | reuse heq => subst heq; exact Or.inl ⟨_, rfl, rfl⟩
  | fresh hnot hfresh =>
    refine Or.inr ⟨fun ℓ₀ w heq => ?_,
      substGStateExpandFanout_freshLoan loanOf symOf tps θ (fun σ p _ => hne σ p) hfresh, rfl⟩
    cases v with
    | loanShr ℓ' v'' => exact hnot ℓ' v'' rfl
    | symB σ τ =>
      dsimp only [substGValExpandPath] at heq
      have hne_shr : ∀ path τc, expandSymBVal loanOf symOf σ path τc ≠ .loanShr ℓ₀ w := by
        intro path τc
        induction τc generalizing path with
        | pair _ _ => intro h; cases h
        | refMut _ τ_in => dsimp only [expandSymBVal]; cases !τ_in.hasBorrows <;> intro h <;> cases h
        | _ =>
          dsimp only [expandSymBVal]
          cases LLBCSharp.Ty.hasBorrows _
          · cases path.isEmpty <;> intro h <;> cases h
          · intro h; cases h
      exact hne_shr [] (substGTySym θ τ) heq
    | lit l => cases l <;> cases heq
    | _ => cases heq

theorem substGValExpandPath_sizeof_of_sizeEq (loanOf : PathLoanFn) (symOf : PathSymFn) (θ : TySubst)
    {v : GVal} {τ : GTy} (h : SizeEq v.ty τ) :
    (substGValExpandPath loanOf symOf θ v).sizeof = (substGTySym θ τ).sizeof := by
  rw [substGValExpandPath_sizeof]
  exact sizeof_substGTySym_eq_of_sizeEq h θ

mutual
theorem resolvePlaceGen_substExpandFanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid) :
    ∀ {k : LLBCSharp.Cap} {p : GPlace} {h : GHole},
      ResolvePlaceGen Ω k p h →
      LLBCSharp.ResolvePlace (substGStateExpandFanout loanOf symOf tps θ Ω) k
        (substGPlaceSym θ p) (substGHoleFanout h)
  | _, _, _, .base hdom => by
    simp only [GState.inDom, GState.lookupVar?, Option.isSome_iff_exists] at hdom
    obtain ⟨v, hv⟩ := hdom
    exact LLBCSharp.ResolvePlace.base (by
      simp only [LLBCSharp.State.inDom, Option.isSome_iff_exists]
      exact ⟨substGValExpandPath loanOf symOf θ v, by
        simp [substGStateExpandFanout_lookupIdent?, hv]⟩)
  | _, _, _, .projPairFst hp hlook => by
    have hlookc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hlook
    dsimp only [substGValExpandPath] at hlookc
    rw [substGHoleFanout_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.projPairFst
      (resolvePlaceInGen_substExpandFanout loanOf symOf tps θ her huniq hp) hlookc
  | _, .proj p .snd, _, .projPairSnd (v₀ := v₀) hp hlook hpair hnoTvar hfst => by
    have hlookc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hlook
    dsimp only [substGValExpandPath] at hlookc
    rcases hpair with ⟨τ₀, τ₁, hpt⟩
    have hty := substGPlaceSym_ty θ hnoTvar
    have hty_pair : (substGPlaceSym θ p).ty = .pair (substGTySym θ τ₀) (substGTySym θ τ₁) := by
      rw [hty, hpt]; rfl
    have hsz := substGValExpandPath_sizeof_of_sizeEq loanOf symOf θ (sizeEqBool_sound hfst)
    rw [hpt, GTy.projTy] at hsz
    have hfstc : (substGValExpandPath loanOf symOf θ v₀).sizeof = (substGPlaceSym θ p).ty.fstSize := by
      simpa [hty_pair, LLBCSharp.Ty.fstSize] using hsz
    rw [substGHoleFanout_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.projPairSnd
      (resolvePlaceInGen_substExpandFanout loanOf symOf tps θ her huniq hp) hlookc hfstc
  | _, _, _, .projSumLeft hp hlook => by
    have hlookc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hlook
    dsimp only [substGValExpandPath] at hlookc
    rw [substGHoleFanout_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.projSumLeft
      (resolvePlaceInGen_substExpandFanout loanOf symOf tps θ her huniq hp) hlookc
  | _, _, _, .projSumRight hp hlook => by
    have hlookc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hlook
    dsimp only [substGValExpandPath] at hlookc
    rw [substGHoleFanout_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.projSumRight
      (resolvePlaceInGen_substExpandFanout loanOf symOf tps θ her huniq hp) hlookc
  | _, _, _, .derefMutBorrow hk hp hlook => by
    have hlookc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hlook
    dsimp only [substGValExpandPath] at hlookc
    rw [substGHoleFanout_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.derefMutBorrow hk
      (resolvePlaceInGen_substExpandFanout loanOf symOf tps θ her huniq hp) hlookc
  | _, _, _, .derefSharedBorrow hp hlook hloan => by
    have hlookc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hlook
    have hloanc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hloan
    dsimp only [substGValExpandPath] at hlookc hloanc
    exact LLBCSharp.ResolvePlace.derefSharedBorrow
      (resolvePlaceInGen_substExpandFanout loanOf symOf tps θ her huniq hp) hlookc hloanc

theorem resolvePlaceInGen_substExpandFanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid) :
    ∀ {k : LLBCSharp.Cap} {p : GPlace} {h : GHole},
      ResolvePlaceInGen Ω k p h →
      LLBCSharp.ResolvePlaceIn (substGStateExpandFanout loanOf symOf tps θ Ω) k
        (substGPlaceSym θ p) (substGHoleFanout h)
  | _, _, _, .sub hp =>
    LLBCSharp.ResolvePlaceIn.sub (resolvePlaceGen_substExpandFanout loanOf symOf tps θ her huniq hp)
  | _, _, _, .sharedLoan hp hlook => by
    have hlookc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hlook
    dsimp only [substGValExpandPath] at hlookc
    rw [substGHoleFanout_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlaceIn.sharedLoan
      (resolvePlaceInGen_substExpandFanout loanOf symOf tps θ her huniq hp) hlookc
end

theorem readPlaceGen_substExpandFanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    {k : LLBCSharp.Cap} {p : GPlace} {v : GVal} (hr : ReadPlaceGen Ω k p v) :
    LLBCSharp.ReadPlace (substGStateExpandFanout loanOf symOf tps θ Ω) k
      (substGPlaceSym θ p) (substGValExpandPath loanOf symOf θ v) := by
  rcases hr with ⟨hnoTvar, hres, hlook, hsize⟩
  refine LLBCSharp.ReadPlace.mk
    (resolvePlaceGen_substExpandFanout loanOf symOf tps θ her huniq hres)
    (substGStateExpandFanout_lookupHole? loanOf symOf tps θ her (uniqueAbsIn_of_all_ef huniq _) hlook) ?_
  rw [substGPlaceSym_ty θ hnoTvar]
  exact substGValExpandPath_sizeof_of_sizeEq loanOf symOf θ (sizeEqBool_sound hsize)

def EvalOpGen.symFreshFromSymOf {tps : List TyParamDecl} (symOf : PathSymFn) :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal}, EvalOpGen tps Ω op v Ω' → Prop
  | _, _, _, _, .copy _ hcopy => hcopy.symFreshFromSymOf symOf
  | _, _, _, _, .sumLeft he => he.symFreshFromSymOf symOf
  | _, _, _, _, .sumRight he => he.symFreshFromSymOf symOf
  | _, _, _, _, .pair he₀ he₁ _ => he₀.symFreshFromSymOf symOf ∧ he₁.symFreshFromSymOf symOf
  | _, _, _, _, _ => True

private theorem resolvePlaceGen_mov_inVar_ef {Ω : GState} {p : GPlace} {h : GHole}
    (hr : ResolvePlaceGen Ω .mov p h) : ∃ x h', h = GHole.inVar x h' := by
  cases hr with
  | base _ => exact ⟨_, _, rfl⟩
  | projPairFst hp _ | projPairSnd hp _ _ _ _ | projSumLeft hp _
  | projSumRight hp _ | derefMutBorrow _ hp _ =>
    obtain ⟨x, h', heq⟩ := match hp with
      | .sub hr' => resolvePlaceGen_mov_inVar_ef hr'
    rw [heq]
    exact ⟨x, _, rfl⟩

private theorem lookupVal?_containsSym_of_eq {σ : LLBCSharp.SymId} (loanOf : PathLoanFn)
    (symOf : PathSymFn) (θ : TySubst) :
    ∀ {h : GHole} {v w : GVal},
      h.lookupVal? v = some w →
      (substGValExpandPath loanOf symOf θ w).containsSym σ = true →
      (substGValExpandPath loanOf symOf θ v).containsSym σ = true := by
  intro h; induction h with
  | hole => intro _ _ hw hcs; simp only [GHole.lookupVal?, Option.some.injEq] at hw; subst hw; exact hcs
  | pairL _ _ ih => intro v _ hw hcs; cases v <;> first | cases hw | simp [substGValExpandPath, LLBCSharp.Val.containsSym, ih hw hcs]
  | pairR _ _ ih => intro v _ hw hcs; cases v <;> first | cases hw | simp [substGValExpandPath, LLBCSharp.Val.containsSym, ih hw hcs]
  | sumLeft _ _ ih => intro v _ hw hcs; cases v <;> first | cases hw | simp [substGValExpandPath, LLBCSharp.Val.containsSym, ih hw hcs]
  | sumRight _ _ ih => intro v _ hw hcs; cases v <;> first | cases hw | simp [substGValExpandPath, LLBCSharp.Val.containsSym, ih hw hcs]
  | borrowMut _ _ ih => intro v _ hw hcs; cases v <;> first | cases hw | simp [substGValExpandPath, LLBCSharp.Val.containsSym, ih hw hcs]
  | loanShr _ _ ih => intro v _ hw hcs; cases v <;> first | cases hw | simp [substGValExpandPath, LLBCSharp.Val.containsSym, ih hw hcs]
  | inVar _ _ | inAbs _ _ _ => intro v _ hw _; cases v <;> cases hw

private theorem updateVal?_containsSym_imp_ef (loanOf : PathLoanFn) (symOf : PathSymFn) (θ : TySubst)
    {τ : GTy} :
    ∀ {h : GHole} {v v' : GVal},
      h.updateVal? v (.bot τ) = some v' →
      (∀ σ, v'.containsSym σ = true → v.containsSym σ = true) ∧
      (∀ σ_c, (substGValExpandPath loanOf symOf θ v').containsSym σ_c = true →
        (substGValExpandPath loanOf symOf θ v).containsSym σ_c = true) := by
  intro h; induction h with
  | hole =>
    intro v v' huv
    simp only [GHole.updateVal?, Option.some.injEq] at huv
    subst huv
    exact ⟨(fun _ h => by cases h), (fun _ h => by dsimp only [substGValExpandPath] at h; cases h)⟩
  | pairL h _ ih =>
    intro v v' huv
    cases v with
    | pair v₀ v₁ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at huv
      obtain ⟨v₀', hv₀', rfl⟩ := huv
      obtain ⟨h1, h2⟩ := ih hv₀'
      refine ⟨fun σ h => ?_, fun σ_c h => ?_⟩
      · simp only [GVal.containsSym, Bool.or_eq_true] at h ⊢
        exact h.elim (fun ha => Or.inl (h1 σ ha)) Or.inr
      · simp only [substGValExpandPath, LLBCSharp.Val.containsSym, Bool.or_eq_true] at h ⊢
        exact h.elim (fun ha => Or.inl (h2 σ_c ha)) Or.inr
    | _ => cases huv
  | pairR _ h ih =>
    intro v v' huv
    cases v with
    | pair v₀ v₁ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at huv
      obtain ⟨v₁', hv₁', rfl⟩ := huv
      obtain ⟨h1, h2⟩ := ih hv₁'
      refine ⟨fun σ h => ?_, fun σ_c h => ?_⟩
      · simp only [GVal.containsSym, Bool.or_eq_true] at h ⊢
        exact h.elim Or.inl (fun hb => Or.inr (h1 σ hb))
      · simp only [substGValExpandPath, LLBCSharp.Val.containsSym, Bool.or_eq_true] at h ⊢
        exact h.elim Or.inl (fun hb => Or.inr (h2 σ_c hb))
    | _ => cases huv
  | sumLeft h _ ih =>
    intro v v' huv
    cases v with
    | left v₀ _ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at huv
      obtain ⟨v₀', hv₀', rfl⟩ := huv
      obtain ⟨h1, h2⟩ := ih hv₀'
      exact ⟨h1, h2⟩
    | _ => cases huv
  | sumRight _ h ih =>
    intro v v' huv
    cases v with
    | right _ v₁ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at huv
      obtain ⟨v₁', hv₁', rfl⟩ := huv
      obtain ⟨h1, h2⟩ := ih hv₁'
      exact ⟨h1, h2⟩
    | _ => cases huv
  | borrowMut _ h ih =>
    intro v v' huv
    cases v with
    | borrowMut _ v₀ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at huv
      obtain ⟨v₀', hv₀', rfl⟩ := huv
      obtain ⟨h1, h2⟩ := ih hv₀'
      exact ⟨h1, h2⟩
    | _ => cases huv
  | loanShr _ h ih =>
    intro v v' huv
    cases v with
    | loanShr _ v₀ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at huv
      obtain ⟨v₀', hv₀', rfl⟩ := huv
      obtain ⟨h1, h2⟩ := ih hv₀'
      exact ⟨h1, h2⟩
    | _ => cases huv
  | inVar _ _ | inAbs _ _ _ =>
    intro v v' huv; cases v <;> cases huv

private theorem evalOpGen_abs_eq {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal}, EvalOpGen tps Ω op v Ω' → Ω'.abs = Ω.abs
  | _, _, _, _, .move _ hres _ _ hupd _ => by
    obtain ⟨x, h', heq⟩ := resolvePlaceGen_mov_inVar_ef hres
    subst heq
    simp only [GState.updateHole?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hupd
    obtain ⟨_, _, _, _, rfl⟩ := hupd
    rfl
  | _, _, _, _, .copy _ _ | _, _, _, _, .const _ | _, _, _, _, .unit => rfl
  | _, _, _, _, .sumLeft he | _, _, _, _, .sumRight he => evalOpGen_abs_eq he
  | _, _, _, _, .pair he₀ he₁ _ => (evalOpGen_abs_eq he₁).trans (evalOpGen_abs_eq he₀)

private theorem evalOpGen_lookupIdent?_shrink {tps : List TyParamDecl}
    (loanOf : PathLoanFn) (symOf : PathSymFn) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal}, EvalOpGen tps Ω op v Ω' →
      ∀ id w', Ω'.lookupIdent? id = some w' →
        ∃ w, Ω.lookupIdent? id = some w ∧
          (∀ σ, w'.containsSym σ = true → w.containsSym σ = true) ∧
          (∀ σ_c, (substGValExpandPath loanOf symOf θ w').containsSym σ_c = true →
            (substGValExpandPath loanOf symOf θ w).containsSym σ_c = true)
  | Ω, _, _, _, .move _ hres _ _ hupd _, id, w', hid => by
    obtain ⟨x, h', heq⟩ := resolvePlaceGen_mov_inVar_ef hres
    subst heq
    simp only [GState.updateHole?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hupd
    obtain ⟨v_root, hx, v_new, hv_new, rfl⟩ := hupd
    by_cases hix : id = x
    · subst hix
      dsimp only [GState.lookupIdent?, GState.setIdent] at hid
      rw [assocSet_lookup] at hid
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid
      subst hid
      exact ⟨v_root, hx, updateVal?_containsSym_imp_ef loanOf symOf θ hv_new⟩
    · dsimp only [GState.lookupIdent?, GState.setIdent] at hid
      rw [assocSet_lookup, beq_false_of_ne hix] at hid
      exact ⟨w', hid, fun _ h => h, fun _ h => h⟩
  | _, _, _, _, .copy _ _, _, w', hid | _, _, _, _, .const _, _, w', hid
  | _, _, _, _, .unit, _, w', hid => ⟨w', hid, fun _ h => h, fun _ h => h⟩
  | _, _, _, _, .sumLeft he, id, w', hid | _, _, _, _, .sumRight he, id, w', hid =>
    evalOpGen_lookupIdent?_shrink loanOf symOf θ he id w' hid
  | _, _, _, _, .pair he₀ he₁ _, id, w', hid => by
    obtain ⟨w₁, hw₁, ha₁, hb₁⟩ := evalOpGen_lookupIdent?_shrink loanOf symOf θ he₁ id w' hid
    obtain ⟨w₀, hw₀, ha₀, hb₀⟩ := evalOpGen_lookupIdent?_shrink loanOf symOf θ he₀ id w₁ hw₁
    exact ⟨w₀, hw₀, fun σ h => ha₀ σ (ha₁ σ h), fun σ_c h => hb₀ σ_c (hb₁ σ_c h)⟩

private theorem updateVal?_bot_removed_in_lookup {σ : LLBCSharp.SymId} {τ : GTy} :
    ∀ {h : GHole} {v_root v_new v_h : GVal},
      h.updateVal? v_root (.bot τ) = some v_new →
      h.lookupVal? v_root = some v_h →
      v_root.containsSym σ = true →
      v_new.containsSym σ = false →
      v_h.containsSym σ = true := by
  intro h; induction h with
  | hole =>
    intro _ _ v_h huv hl h1 _
    simp only [GHole.updateVal?, Option.some.injEq] at huv; subst huv
    simp only [GHole.lookupVal?, Option.some.injEq] at hl; subst hl
    exact h1
  | pairL _ _ ih =>
    intro v_root _ v_h huv hl h1 h2
    cases v_root with
    | pair v₀ v₁ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at huv
      obtain ⟨v₀', hv₀', rfl⟩ := huv
      simp only [GVal.containsSym, Bool.or_eq_false_iff, Bool.or_eq_true] at h1 h2
      exact ih hv₀' hl (h1.resolve_right (by rw [h2.2]; decide)) h2.1
    | _ => cases huv
  | pairR _ _ ih =>
    intro v_root _ v_h huv hl h1 h2
    cases v_root with
    | pair v₀ v₁ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at huv
      obtain ⟨v₁', hv₁', rfl⟩ := huv
      simp only [GVal.containsSym, Bool.or_eq_false_iff, Bool.or_eq_true] at h1 h2
      exact ih hv₁' hl (h1.resolve_left (by rw [h2.1]; decide)) h2.2
    | _ => cases huv
  | sumLeft _ _ ih =>
    intro v_root _ v_h huv hl h1 h2
    cases v_root with
    | left v₀ _ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at huv
      obtain ⟨v₀', hv₀', rfl⟩ := huv
      exact ih hv₀' hl h1 h2
    | _ => cases huv
  | sumRight _ _ ih =>
    intro v_root _ v_h huv hl h1 h2
    cases v_root with
    | right _ v₁ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at huv
      obtain ⟨v₁', hv₁', rfl⟩ := huv
      exact ih hv₁' hl h1 h2
    | _ => cases huv
  | borrowMut _ _ ih =>
    intro v_root _ v_h huv hl h1 h2
    cases v_root with
    | borrowMut _ v₀ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at huv
      obtain ⟨v₀', hv₀', rfl⟩ := huv
      exact ih hv₀' hl h1 h2
    | _ => cases huv
  | loanShr _ _ ih =>
    intro v_root _ v_h huv hl h1 h2
    cases v_root with
    | loanShr _ v₀ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at huv
      obtain ⟨v₀', hv₀', rfl⟩ := huv
      exact ih hv₀' hl h1 h2
    | _ => cases huv
  | inVar _ _ | inAbs _ _ _ =>
    intro v_root _ _ huv; cases v_root <;> cases huv

private theorem freshSym_imp_lookupIdent?_ef {Ω : GState} {σ : LLBCSharp.SymId}
    (hf : Ω.FreshSym σ) : ∀ id w, Ω.lookupIdent? id = some w → w.containsSym σ = false := by
  intro id w hid
  simp only [GState.FreshSym, GState.containsSym, Bool.or_eq_false_iff, List.any_eq_false] at hf
  exact Bool.eq_false_iff.mpr (hf.1 (id, w) (mem_of_lookup_eq_some_ef hid))

private theorem evalOpGen_env_sym_in_val_of_fresh {tps : List TyParamDecl} {σ : LLBCSharp.SymId} :
    ∀ {Ω₀ Ω₁ : GState} {op : GOperand} {v : GVal},
      EvalOpGen tps Ω₀ op v Ω₁ →
      (∀ id w₁, Ω₁.lookupIdent? id = some w₁ → w₁.containsSym σ = false) →
      (∃ id w₀, Ω₀.lookupIdent? id = some w₀ ∧ w₀.containsSym σ = true) →
      v.containsSym σ = true
  | Ω₀, Ω₁, _, _, .move _ hres hlook _ hupd _, h_env1, ⟨id, w₀, hid, hw₀⟩ => by
    obtain ⟨x, h', heq⟩ := resolvePlaceGen_mov_inVar_ef hres
    subst heq
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    simp only [GState.updateHole?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hupd
    obtain ⟨w_root, hx, hval⟩ := hlook
    obtain ⟨w_root', hx', v_new, hv_new, rfl⟩ := hupd
    by_cases hix : id = x
    · subst hix
      rw [hx] at hid; cases hid
      rw [hx'] at hx; cases hx
      have hnew : v_new.containsSym σ = false := h_env1 id v_new (by
        dsimp only [GState.lookupIdent?, GState.setIdent]
        rw [assocSet_lookup]; simp)
      exact updateVal?_bot_removed_in_lookup hv_new hval hw₀ hnew
    · have h0 := h_env1 id w₀ (by
        dsimp only [GState.lookupIdent?, GState.setIdent]
        rw [assocSet_lookup, beq_false_of_ne hix]
        exact hid)
      rw [hw₀] at h0; cases h0
  | _, _, _, _, .copy _ _, h_env1, ⟨id, w₀, hid, hw₀⟩
  | _, _, _, _, .const _, h_env1, ⟨id, w₀, hid, hw₀⟩
  | _, _, _, _, .unit, h_env1, ⟨id, w₀, hid, hw₀⟩ => by
    have h0 := h_env1 id w₀ hid; rw [hw₀] at h0; cases h0
  | _, _, _, _, .sumLeft he, h_env1, hex =>
    by simpa [GVal.containsSym] using evalOpGen_env_sym_in_val_of_fresh he h_env1 hex
  | _, _, _, _, .sumRight he, h_env1, hex =>
    by simpa [GVal.containsSym] using evalOpGen_env_sym_in_val_of_fresh he h_env1 hex
  | Ω₀, Ω₂, _, _, .pair (Ω₁ := Ω₁) he₀ he₁ _, h_env2, ⟨id, w₀, hid, hw₀⟩ => by
    by_cases hmid : ∃ id₁ w₁, Ω₁.lookupIdent? id₁ = some w₁ ∧ w₁.containsSym σ = true
    · simp only [GVal.containsSym, Bool.or_eq_true]
      exact Or.inr (evalOpGen_env_sym_in_val_of_fresh he₁ h_env2 hmid)
    · simp only [not_exists, not_and] at hmid
      have h_env1 : ∀ id₁ w₁, Ω₁.lookupIdent? id₁ = some w₁ → w₁.containsSym σ = false :=
        fun id₁ w₁ h1 => Bool.eq_false_iff.mpr (hmid id₁ w₁ h1)
      simp only [GVal.containsSym, Bool.or_eq_true]
      exact Or.inl (evalOpGen_env_sym_in_val_of_fresh he₀ h_env1 ⟨id, w₀, hid, hw₀⟩)

private theorem copyValGen_containsSym_elim {tps : List TyParamDecl} {Ω : GState} (symOf : PathSymFn)
    (loanOf : PathLoanFn) (θ : TySubst) :
    ∀ {v v' : GVal} (hc : CopyValGen tps Ω v v'),
      hc.symFreshFromSymOf symOf →
      ∀ σ_c, (substGValExpandPath loanOf symOf θ v').containsSym σ_c = true →
        (∀ id w, Ω.lookupIdent? id = some w → w.containsSym σ_c = false) ∧
        v'.containsSym σ_c = true ∧ ∀ σ₀ p, symOf σ₀ p ≠ σ_c
  | _, _, .scalar l, _, σ_c, h => by cases l <;> cases h
  | _, _, .unit, _, σ_c, h => by cases h
  | _, _, .sharedBorrow _ _, _, σ_c, h => by cases h
  | _, _, .sharedLoan hc, hf, σ_c, h => copyValGen_containsSym_elim symOf loanOf θ hc hf σ_c h
  | _, _, .sumLeft hc, hf, σ_c, h => copyValGen_containsSym_elim symOf loanOf θ hc hf σ_c h
  | _, _, .sumRight hc, hf, σ_c, h => copyValGen_containsSym_elim symOf loanOf θ hc hf σ_c h
  | _, _, .pair h₀ h₁ _, hf, σ_c, h => by
    simp only [substGValExpandPath, LLBCSharp.Val.containsSym, Bool.or_eq_true] at h
    rcases h with h0 | h1
    · obtain ⟨hf0, hv0, hne⟩ := copyValGen_containsSym_elim symOf loanOf θ h₀ hf.1 σ_c h0
      exact ⟨hf0, by simp [GVal.containsSym, hv0], hne⟩
    · obtain ⟨hf1, hv1, hne⟩ := copyValGen_containsSym_elim symOf loanOf θ h₁ hf.2 σ_c h1
      exact ⟨hf1, by simp [GVal.containsSym, hv1], hne⟩
  | _, _, .sym hfresh _, hf, σ_c, h => by
    simp only [substGValExpandPath, LLBCSharp.Val.containsSym, beq_iff_eq] at h
    subst h
    exact ⟨freshSym_imp_lookupIdent?_ef hfresh, by simp [GVal.containsSym], hf⟩

private theorem evalOpGen_containsSym_elim {tps : List TyParamDecl} (loanOf : PathLoanFn)
    (symOf : PathSymFn) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal} (he : EvalOpGen tps Ω op v Ω'),
      he.symFreshFromSymOf symOf →
      ∀ σ_c, (substGValExpandPath loanOf symOf θ v).containsSym σ_c = true →
        (∃ id w, Ω.lookupIdent? id = some w ∧ (substGValExpandPath loanOf symOf θ w).containsSym σ_c = true) ∨
        ((∀ id w, Ω.lookupIdent? id = some w → w.containsSym σ_c = false) ∧
          v.containsSym σ_c = true ∧ ∀ σ₀ p, symOf σ₀ p ≠ σ_c)
  | Ω, _, _, _, .move _ hres hlook _ _ _, _, σ_c, hcs => by
    obtain ⟨x, h', heq⟩ := resolvePlaceGen_mov_inVar_ef hres
    subst heq
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    obtain ⟨w, hid, hw⟩ := hlook
    exact Or.inl ⟨x, w, hid, lookupVal?_containsSym_of_eq loanOf symOf θ hw hcs⟩
  | Ω, _, _, _, .copy _ hcopy, hf, σ_c, hcs =>
    Or.inr (copyValGen_containsSym_elim symOf loanOf θ hcopy hf σ_c hcs)
  | _, _, _, _, .const l, _, σ_c, hcs => by cases l <;> cases hcs
  | _, _, _, _, .unit, _, σ_c, hcs => by cases hcs
  | _, _, _, _, .sumLeft heval, hf, σ_c, hcs =>
    evalOpGen_containsSym_elim loanOf symOf θ heval hf σ_c hcs
  | _, _, _, _, .sumRight heval, hf, σ_c, hcs =>
    evalOpGen_containsSym_elim loanOf symOf θ heval hf σ_c hcs
  | Ω₀, _, _, _, .pair heval₀ heval₁ hdisj, hf, σ_c, hcs => by
    simp only [substGValExpandPath, LLBCSharp.Val.containsSym, Bool.or_eq_true] at hcs
    rcases hcs with h0 | h1
    · rcases evalOpGen_containsSym_elim loanOf symOf θ heval₀ hf.1 σ_c h0 with h | ⟨hf0, hv0, hne0⟩
      · exact Or.inl h
      · exact Or.inr ⟨hf0, by simp [GVal.containsSym, hv0], hne0⟩
    · rcases evalOpGen_containsSym_elim loanOf symOf θ heval₁ hf.2 σ_c h1 with ⟨id, w, hid, hw⟩ | ⟨hf1, hv1, hne1⟩
      · obtain ⟨w₀, hw₀, _, hb₀⟩ := evalOpGen_lookupIdent?_shrink loanOf symOf θ heval₀ id w hid
        exact Or.inl ⟨id, w₀, hw₀, hb₀ σ_c hw⟩
      · refine Or.inr ⟨fun id w₀ h0 => ?_, by simp [GVal.containsSym, hv1], hne1⟩
        cases hc0 : w₀.containsSym σ_c
        · rfl
        · have hv0 := evalOpGen_env_sym_in_val_of_fresh heval₀ hf1 ⟨id, w₀, h0, hc0⟩
          have hf_false := hdisj σ_c hv0 hf1
          rw [hf_false] at hv1
          cases hv1

theorem evalOpGen_substExpandFanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal}
      (_her : ErasedAbsEmptyVals tps θ Ω) (_huniq : ∀ aid, Ω.UniqueAbsAt aid)
      (he : EvalOpGen tps Ω op v Ω'),
      he.symFreshFromSymOf symOf →
      LLBCSharp.EvalOp .llbcSharp (substGStateExpandFanout loanOf symOf tps θ Ω)
        (substGOperandSym θ op) (substGValExpandPath loanOf symOf θ v)
        (substGStateExpandFanout loanOf symOf tps θ Ω')
  | Ω, Ω', _, v, her, huniq, .move hnoTvar hres hlook hvalid hupd hsize, _ => by
    have hlookc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hlook
    have hupdc := substGStateExpandFanout_updateHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hupd
    have htyc : (substGPlaceSym θ _).ty = substGTySym θ (GPlace.ty _) := substGPlaceSym_ty θ hnoTvar
    refine LLBCSharp.EvalOp.move
      (resolvePlaceGen_substExpandFanout loanOf symOf tps θ her huniq hres)
      hlookc (by simpa [substGValExpandPath_canMove] using hvalid)
      (by simpa [htyc, substGValExpandPath] using hupdc) ?_
    rw [htyc]
    exact substGValExpandPath_sizeof_of_sizeEq loanOf symOf θ (sizeEqBool_sound hsize)
  | _, _, _, _, her, huniq, .copy hread hcopy, hf =>
    LLBCSharp.EvalOp.copy
      (readPlaceGen_substExpandFanout loanOf symOf tps θ her huniq hread)
      (copyValGen_substExpandFanout loanOf symOf hval hcopy hf)
  | _, _, _, _, _, _, .const l, _ => by cases l <;> exact LLBCSharp.EvalOp.const _
  | _, _, _, _, _, _, .unit, _ => LLBCSharp.EvalOp.const .unit
  | _, _, _, _, her, huniq, .sumLeft heval, hf =>
    LLBCSharp.EvalOp.sumLeft (evalOpGen_substExpandFanout loanOf symOf hval her huniq heval hf)
  | _, _, _, _, her, huniq, .sumRight heval, hf =>
    LLBCSharp.EvalOp.sumRight (evalOpGen_substExpandFanout loanOf symOf hval her huniq heval hf)
  | _, _, _, _, her, huniq, .pair (Ω₁ := Ω₁) (v₀ := v₀) (v₁ := v₁) he₀ he₁ hdisj, hf => by
    refine LLBCSharp.EvalOp.pair
      (evalOpGen_substExpandFanout loanOf symOf hval her huniq he₀ hf.1)
      (evalOpGen_substExpandFanout loanOf symOf hval
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her he₀)
        (evalOpGen_uniqueAbsAt_fanout huniq he₀) he₁ hf.2) ?_
    intro σ_c hv₀c h_env1c
    cases hv₁c : (substGValExpandPath loanOf symOf θ v₁).containsSym σ_c
    · rfl
    · rcases evalOpGen_containsSym_elim loanOf symOf θ he₁ hf.2 σ_c hv₁c with
        ⟨id, w, hid, hw⟩ | ⟨h_env1, hv1, hne1⟩
      · have h0 := h_env1c id (substGValExpandPath loanOf symOf θ w) (by
          change (substGStateExpandFanout loanOf symOf tps θ Ω₁) id = _
          rw [substGStateExpandFanout_lookupIdent?, hid]; rfl)
        rw [hw] at h0; cases h0
      · rcases substGValExpandPath_containsSym_imp loanOf symOf θ σ_c hv₀c with
          hv₀ | ⟨σ₀, p, _, hp⟩
        · have hf_false := hdisj σ_c hv₀ h_env1
          rw [hf_false] at hv1; cases hv1
        · exact absurd hp (hne1 σ₀ p)

private theorem substGValExpandPath_canTakeMutBor (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) :
    ∀ v : GVal, (substGValExpandPath loanOf symOf θ v).canTakeMutBor = v.canTakeMutBor
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .loanShr _ _
  | .resBorrowMut _ _ | .sym _ _ => rfl
  | .symB σ τ => by
    have hloop : ∀ path τc, (expandSymBVal loanOf symOf σ path τc).canTakeMutBor = true := by
      intro path τc
      induction τc generalizing path with
      | pair _ _ ih₀ ih₁ =>
        simp [expandSymBVal, LLBCSharp.Val.canTakeMutBor, ih₀, ih₁]
      | refMut _ τ_in => dsimp only [expandSymBVal]; cases !τ_in.hasBorrows <;> rfl
      | _ =>
        dsimp only [expandSymBVal]
        cases LLBCSharp.Ty.hasBorrows _
        · cases path.isEmpty <;> rfl
        · rfl
    exact hloop [] (substGTySym θ τ)
  | .left v _ | .right _ v | .borrowMut _ v => substGValExpandPath_canTakeMutBor loanOf symOf θ v
  | .pair v₀ v₁ => by
    simp [substGValExpandPath, GVal.canTakeMutBor, GVal.canMove, LLBCSharp.Val.canTakeMutBor,
      substGValExpandPath_canTakeMutBor loanOf symOf θ v₀,
      substGValExpandPath_canTakeMutBor loanOf symOf θ v₁]

def EvalRvalGen.symFreshFromSymOf {tps : List TyParamDecl} (symOf : PathSymFn) :
    ∀ {Ω : GState} {rv : GRval} {v : GVal} {Ω' : GState}, EvalRvalGen tps Ω rv v Ω' → Prop
  | _, _, _, _, .op he => he.symFreshFromSymOf symOf
  | _, _, _, _, .unOpNeg he => he.symFreshFromSymOf symOf
  | _, _, _, _, .unOpNot he => he.symFreshFromSymOf symOf
  | _, _, _, _, .binOpAdd he₀ he₁ | _, _, _, _, .binOpSub he₀ he₁
  | _, _, _, _, .binOpMul he₀ he₁ | _, _, _, _, .binOpLe he₀ he₁
  | _, _, _, _, .binOpEq he₀ he₁ => he₀.symFreshFromSymOf symOf ∧ he₁.symFreshFromSymOf symOf
  | _, _, _, _, _ => True

def EvalRvalGen.loanFreshFromLoanOf {tps : List TyParamDecl} (loanOf : PathLoanFn) :
    ∀ {Ω : GState} {rv : GRval} {v : GVal} {Ω' : GState}, EvalRvalGen tps Ω rv v Ω' → Prop
  | _, _, _, _, .mutBorrow (ℓ := ℓ) _ _ _ _ _ _ _ _ => ∀ σ p, loanOf σ p ≠ ℓ
  | _, _, _, _, .sharedBorrow (ℓ := ℓ) _ _ _ _ _ _ _ => ∀ σ p, loanOf σ p ≠ ℓ
  | _, _, _, _, .reservedBorrow (ℓ := ℓ) _ _ _ _ _ _ => ∀ σ p, loanOf σ p ≠ ℓ
  | _, _, _, _, _ => True

def EvalRvalGen.exactTyForExpandPath {tps : List TyParamDecl} (θ : TySubst) :
    ∀ {Ω : GState} {rv : GRval} {v : GVal} {Ω' : GState}, EvalRvalGen tps Ω rv v Ω' → Prop
  | _, _, _, _, .sharedBorrow (v := v) _ _ _ _ _ _ _ => GVal.preservesExactTyExpandPath θ v = true
  | _, _, _, _, .reservedBorrow (v := v) _ _ _ _ _ _ => GVal.preservesExactTyExpandPath θ v = true
  | _, _, _, _, _ => True

theorem evalRvalGen_substExpandFanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω Ω' : GState} {rv : GRval} {v : GVal}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hr : EvalRvalGen tps Ω rv v Ω')
    (hsym : hr.symFreshFromSymOf symOf) (hloan : hr.loanFreshFromLoanOf loanOf)
    (hex : hr.exactTyForExpandPath θ) :
    LLBCSharp.EvalRval .llbcSharp (substGStateExpandFanout loanOf symOf tps θ Ω)
      (substGRvalSym θ rv) (substGValExpandPath loanOf symOf θ v)
      (substGStateExpandFanout loanOf symOf tps θ Ω') := by
  cases hr with
  | op he =>
    exact LLBCSharp.EvalRval.op (evalOpGen_substExpandFanout loanOf symOf hval her huniq he hsym)
  | mutBorrow hnoTvar hres hlook hvalid hfresh hupd hsize hty =>
    have hlookc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hlook
    have hupdc := substGStateExpandFanout_updateHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hupd
    refine LLBCSharp.EvalRval.mutBorrow
      (resolvePlaceGen_substExpandFanout loanOf symOf tps θ her huniq hres)
      hlookc (by simpa [substGValExpandPath_canTakeMutBor] using hvalid)
      (substGStateExpandFanout_freshLoan loanOf symOf tps θ (fun σ p _ => hloan σ p) hfresh)
      (by simpa [substGValExpandPath] using hupdc)
      (substGValExpandPath_sizeof_of_sizeEq loanOf symOf θ (sizeEqBool_sound hsize))
      (LLBCSharp.EqUpToRegions.trans (substGValExpandPath_ty loanOf symOf θ _)
        (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ))
  | sharedBorrow hnoTvar hres hlook hvalid hstep hupd huniq_h =>
    have hlookc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hlook
    have hupdc := substGStateExpandFanout_updateHole? loanOf symOf tps θ her huniq_h hupd
    have hhclean := lookupHole?_some_isRootedClean_ef hlook
    have heqc := substGValExpandPath_ty_eq loanOf symOf θ _ hex
    dsimp only [substGRvalSym, substGValExpandPath]
    rw [← heqc]
    exact LLBCSharp.EvalRval.sharedBorrow
      (resolvePlaceGen_substExpandFanout loanOf symOf tps θ her huniq hres)
      hlookc (by simpa [substGValExpandPath_canTakeImmBor] using hvalid)
      (sharedLoanStepGen_substExpandFanout loanOf symOf tps θ hloan hstep)
      hupdc (substGStateExpandFanout_uniqueAbsIn loanOf symOf tps θ hhclean huniq_h)
  | reservedBorrow hnoTvar hres hlook hvalid hstep hupd =>
    have hlookc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hlook
    have hupdc := substGStateExpandFanout_updateHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hupd
    have heqc := substGValExpandPath_ty_eq loanOf symOf θ _ hex
    dsimp only [substGRvalSym, substGValExpandPath]
    rw [← heqc]
    exact LLBCSharp.EvalRval.reservedBorrow
      (resolvePlaceGen_substExpandFanout loanOf symOf tps θ her huniq hres)
      hlookc (by simpa [substGValExpandPath_canTakeImmBor] using hvalid)
      (sharedLoanStepGen_substExpandFanout loanOf symOf tps θ hloan hstep)
      hupdc
  | unOpNeg he =>
    exact LLBCSharp.EvalRval.unOpNeg (evalOpGen_substExpandFanout loanOf symOf hval her huniq he hsym)
  | unOpNot he =>
    exact LLBCSharp.EvalRval.unOpNot (evalOpGen_substExpandFanout loanOf symOf hval her huniq he hsym)
  | binOpAdd he₀ he₁ =>
    exact LLBCSharp.EvalRval.binOpAdd
      (evalOpGen_substExpandFanout loanOf symOf hval her huniq he₀ hsym.1)
      (evalOpGen_substExpandFanout loanOf symOf hval
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her he₀)
        (evalOpGen_uniqueAbsAt_fanout huniq he₀) he₁ hsym.2)
  | binOpSub he₀ he₁ =>
    exact LLBCSharp.EvalRval.binOpSub
      (evalOpGen_substExpandFanout loanOf symOf hval her huniq he₀ hsym.1)
      (evalOpGen_substExpandFanout loanOf symOf hval
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her he₀)
        (evalOpGen_uniqueAbsAt_fanout huniq he₀) he₁ hsym.2)
  | binOpMul he₀ he₁ =>
    exact LLBCSharp.EvalRval.binOpMul
      (evalOpGen_substExpandFanout loanOf symOf hval her huniq he₀ hsym.1)
      (evalOpGen_substExpandFanout loanOf symOf hval
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her he₀)
        (evalOpGen_uniqueAbsAt_fanout huniq he₀) he₁ hsym.2)
  | binOpLe he₀ he₁ =>
    exact LLBCSharp.EvalRval.binOpLe
      (evalOpGen_substExpandFanout loanOf symOf hval her huniq he₀ hsym.1)
      (evalOpGen_substExpandFanout loanOf symOf hval
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her he₀)
        (evalOpGen_uniqueAbsAt_fanout huniq he₀) he₁ hsym.2)
  | binOpEq he₀ he₁ =>
    exact LLBCSharp.EvalRval.binOpEq
      (evalOpGen_substExpandFanout loanOf symOf hval her huniq he₀ hsym.1)
      (evalOpGen_substExpandFanout loanOf symOf hval
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her he₀)
        (evalOpGen_uniqueAbsAt_fanout huniq he₀) he₁ hsym.2)

def EvalArgsGen.symFreshFromSymOf {tps : List TyParamDecl} (symOf : PathSymFn) :
    ∀ {Ω : GState} {ops : List GOperand} {vs : List GVal} {Ω' : GState},
      EvalArgsGen tps Ω ops vs Ω' → Prop
  | _, _, _, _, .nil _ => True
  | _, _, _, _, .cons hhead htail => hhead.symFreshFromSymOf symOf ∧ htail.symFreshFromSymOf symOf

theorem evalArgsGen_substExpandFanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {Ω Ω' : GState} {ops : List GOperand} {vs : List GVal},
      ErasedAbsEmptyVals tps θ Ω → (∀ aid, Ω.UniqueAbsAt aid) →
      (ha : EvalArgsGen tps Ω ops vs Ω') → ha.symFreshFromSymOf symOf →
      LLBCSharp.EvalArgs .llbcSharp (substGStateExpandFanout loanOf symOf tps θ Ω)
        (ops.map (substGOperandSym θ)) (vs.map (substGValExpandPath loanOf symOf θ))
        (substGStateExpandFanout loanOf symOf tps θ Ω')
  | _, _, _, _, _, _, .nil _, _ => LLBCSharp.EvalArgs.nil _
  | _, _, _, _, her, huniq, .cons hhead htail, hf =>
    LLBCSharp.EvalArgs.cons
      (evalOpGen_substExpandFanout loanOf symOf hval her huniq hhead hf.1)
      (evalArgsGen_substExpandFanout loanOf symOf hval
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her hhead)
        (evalOpGen_uniqueAbsAt_fanout huniq hhead) htail hf.2)

/-! ### `envTypesPreserved` & `substLoan` for `substGStateExpandFanout` -/

theorem evalOpGen_envTypesPreservedStrong_expandFanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal},
      ErasedAbsEmptyVals tps θ Ω → (∀ aid, Ω.UniqueAbsAt aid) →
      (he : EvalOpGen tps Ω op v Ω') → he.MoveTyEqFanout →
      EnvTypesPreservedStrongFanout
        (substGStateExpandFanout loanOf symOf tps θ Ω)
        (substGStateExpandFanout loanOf symOf tps θ Ω')
  | Ω, Ω', _, v, her, huniq, .move _ hres hlook _ hupd _, hm => by
    have hlookc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hlook
    have hupdc := substGStateExpandFanout_updateHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hupd
    refine state_update_preserves_envTypesStrong_fanout hlookc (by simpa [substGValExpandPath] using hupdc) ?_
    exact LLBCSharp.EqUpToRegions.symm
      (LLBCSharp.EqUpToRegions.trans (substGValExpandPath_ty loanOf symOf θ v)
        (eqUpToRegions_substGTySym_of_eqUpToRegions hm θ))
  | Ω, _, _, _, _, _, .copy _ _, _ | Ω, _, _, _, _, _, .const _, _ | Ω, _, _, _, _, _, .unit, _ =>
    EnvTypesPreservedStrongFanout.refl _
  | _, _, _, _, her, huniq, .sumLeft he, hm | _, _, _, _, her, huniq, .sumRight he, hm =>
    evalOpGen_envTypesPreservedStrong_expandFanout loanOf symOf tps θ her huniq he hm
  | _, _, _, _, her, huniq, .pair he₀ he₁ _, hm =>
    EnvTypesPreservedStrongFanout.trans
      (evalOpGen_envTypesPreservedStrong_expandFanout loanOf symOf tps θ her huniq he₀ hm.1)
      (evalOpGen_envTypesPreservedStrong_expandFanout loanOf symOf tps θ
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her he₀)
        (evalOpGen_uniqueAbsAt_fanout huniq he₀) he₁ hm.2)

theorem evalRvalGen_envTypesPreservedStrong_expandFanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {rv : GRval} {v : GVal},
      ErasedAbsEmptyVals tps θ Ω → (∀ aid, Ω.UniqueAbsAt aid) →
      (hr : EvalRvalGen tps Ω rv v Ω') → hr.MoveTyEqFanout →
      EnvTypesPreservedStrongFanout
        (substGStateExpandFanout loanOf symOf tps θ Ω)
        (substGStateExpandFanout loanOf symOf tps θ Ω')
  | _, _, _, _, her, huniq, .op he, hm
  | _, _, _, _, her, huniq, .unOpNeg he, hm
  | _, _, _, _, her, huniq, .unOpNot he, hm =>
    evalOpGen_envTypesPreservedStrong_expandFanout loanOf symOf tps θ her huniq he hm
  | _, _, _, _, her, huniq, .mutBorrow (τ := τ) _ _ hlook _ _ hupd _ hty, _ => by
    have hlookc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hlook
    have hupdc := substGStateExpandFanout_updateHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hupd
    refine state_update_preserves_envTypesStrong_fanout hlookc (by simpa [substGValExpandPath] using hupdc) ?_
    exact LLBCSharp.EqUpToRegions.symm
      (LLBCSharp.EqUpToRegions.trans (substGValExpandPath_ty loanOf symOf θ _)
        (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ))
  | _, _, _, _, her, huniq, .sharedBorrow _ _ hlook _ hstep hupd _, _
  | _, _, _, _, her, huniq, .reservedBorrow _ _ hlook _ hstep hupd, _ => by
    have hlookc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hlook
    have hupdc := substGStateExpandFanout_updateHole? loanOf symOf tps θ her
      (uniqueAbsIn_of_all_ef huniq _) hupd
    refine state_update_preserves_envTypesStrong_fanout hlookc hupdc ?_
    cases hstep with
    | reuse heq => subst heq; exact LLBCSharp.EqUpToRegions.refl _
    | fresh _ _ =>
      simp only [substGValExpandPath]
      exact LLBCSharp.EqUpToRegions.refl _
  | _, _, _, _, her, huniq, .binOpAdd he₀ he₁, hm
  | _, _, _, _, her, huniq, .binOpSub he₀ he₁, hm
  | _, _, _, _, her, huniq, .binOpMul he₀ he₁, hm
  | _, _, _, _, her, huniq, .binOpLe he₀ he₁, hm
  | _, _, _, _, her, huniq, .binOpEq he₀ he₁, hm =>
    EnvTypesPreservedStrongFanout.trans
      (evalOpGen_envTypesPreservedStrong_expandFanout loanOf symOf tps θ her huniq he₀ hm.1)
      (evalOpGen_envTypesPreservedStrong_expandFanout loanOf symOf tps θ
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her he₀)
        (evalOpGen_uniqueAbsAt_fanout huniq he₀) he₁ hm.2)

theorem evalArgsGen_envTypesPreservedStrong_expandFanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {ops : List GOperand} {vs : List GVal},
      ErasedAbsEmptyVals tps θ Ω → (∀ aid, Ω.UniqueAbsAt aid) →
      (ha : EvalArgsGen tps Ω ops vs Ω') → ha.MoveTyEqFanout →
      EnvTypesPreservedStrongFanout
        (substGStateExpandFanout loanOf symOf tps θ Ω)
        (substGStateExpandFanout loanOf symOf tps θ Ω')
  | _, _, _, _, _, _, .nil _, _ => EnvTypesPreservedStrongFanout.refl _
  | _, _, _, _, her, huniq, .cons hhead htail, hm =>
    EnvTypesPreservedStrongFanout.trans
      (evalOpGen_envTypesPreservedStrong_expandFanout loanOf symOf tps θ her huniq hhead hm.1)
      (evalArgsGen_envTypesPreservedStrong_expandFanout loanOf symOf tps θ
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her hhead)
        (evalOpGen_uniqueAbsAt_fanout huniq hhead) htail hm.2)

private theorem expandSymBVal_substLoan (loanOf : PathLoanFn) (symOf : PathSymFn) (σ : LLBCSharp.SymId)
    (ℓ_new ℓ_old : LLBC.Loan) (hne : ∀ σ₀ p, loanOf σ₀ p ≠ ℓ_old) :
    ∀ path τ, (expandSymBVal loanOf symOf σ path τ).substLoan ℓ_new ℓ_old =
      expandSymBVal loanOf symOf σ path τ
  | path, .pair τ₀ τ₁ => by
    simp [expandSymBVal, LLBCSharp.Val.substLoan,
      expandSymBVal_substLoan loanOf symOf σ ℓ_new ℓ_old hne (path ++ [false]) τ₀,
      expandSymBVal_substLoan loanOf symOf σ ℓ_new ℓ_old hne (path ++ [true]) τ₁]
  | path, .refMut _ τ_in => by
    dsimp only [expandSymBVal]
    cases !τ_in.hasBorrows
    · rfl
    · simp [LLBCSharp.Val.substLoan, beq_false_of_ne (hne σ path)]
  | path, .bool | path, .int | path, .unit | path, .rawPtr _
  | path, .sum _ _ | path, .ref _ _ | path, .unsafeCell _ | path, .adt _ => by
    dsimp only [expandSymBVal]
    cases LLBCSharp.Ty.hasBorrows _
    · cases path.isEmpty <;> rfl
    · rfl

theorem substGValExpandPath_substLoan (loanOf : PathLoanFn) (symOf : PathSymFn) (θ : TySubst)
    (ℓ_new ℓ_old : LLBC.Loan) (hne : ∀ σ p, loanOf σ p ≠ ℓ_old) :
    ∀ v : GVal,
      substGValExpandPath loanOf symOf θ (v.substLoan ℓ_new ℓ_old) =
        (substGValExpandPath loanOf symOf θ v).substLoan ℓ_new ℓ_old
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .sym _ _ => rfl
  | .symB σ τ => (expandSymBVal_substLoan loanOf symOf σ ℓ_new ℓ_old hne [] (substGTySym θ τ)).symm
  | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .left v _ => by
    simp [GVal.substLoan, substGValExpandPath, LLBCSharp.Val.substLoan,
      substGValExpandPath_substLoan loanOf symOf θ ℓ_new ℓ_old hne v]
  | .right _ v => by
    simp [GVal.substLoan, substGValExpandPath, LLBCSharp.Val.substLoan,
      substGValExpandPath_substLoan loanOf symOf θ ℓ_new ℓ_old hne v]
  | .pair v₀ v₁ => by
    simp [GVal.substLoan, substGValExpandPath, LLBCSharp.Val.substLoan,
      substGValExpandPath_substLoan loanOf symOf θ ℓ_new ℓ_old hne v₀,
      substGValExpandPath_substLoan loanOf symOf θ ℓ_new ℓ_old hne v₁]
  | .borrowMut ℓ v => by
    simp [GVal.substLoan, substGValExpandPath, LLBCSharp.Val.substLoan,
      substGValExpandPath_substLoan loanOf symOf θ ℓ_new ℓ_old hne v]
  | .loanShr ℓ v => by
    simp [GVal.substLoan, substGValExpandPath, LLBCSharp.Val.substLoan,
      substGValExpandPath_substLoan loanOf symOf θ ℓ_new ℓ_old hne v]

private theorem expandSymProjBorrowsVals_substLoan (loanOf : PathLoanFn) (σ : LLBCSharp.SymId)
    (ℓ_new ℓ_old : LLBC.Loan) (hne : ∀ σ₀ p, loanOf σ₀ p ≠ ℓ_old) :
    ∀ cOpt path τ,
      (expandSymProjBorrowsVals loanOf σ cOpt path τ).map (LLBCSharp.Val.substLoan ℓ_new ℓ_old) =
        expandSymProjBorrowsVals loanOf σ cOpt path τ
  | cOpt, path, .pair τ₀ τ₁ => by
    simp [expandSymProjBorrowsVals, List.map_append,
      expandSymProjBorrowsVals_substLoan loanOf σ ℓ_new ℓ_old hne cOpt (path ++ [false]) τ₀,
      expandSymProjBorrowsVals_substLoan loanOf σ ℓ_new ℓ_old hne cOpt (path ++ [true]) τ₁]
  | cOpt, path, .refMut ρ τ_in => by
    dsimp only [expandSymProjBorrowsVals]
    cases cOpt with
    | some c =>
      by_cases hc : (ρ == c && !τ_in.hasBorrows) = true
      · simp [hc, LLBCSharp.Val.substLoan, beq_false_of_ne (hne σ path)]
      · simp [hc]
    | none =>
      by_cases hb : (!τ_in.hasBorrows) = true
      · simp [hb, LLBCSharp.Val.substLoan, beq_false_of_ne (hne σ path)]
      · simp [hb]
  | _, _, .bool | _, _, .int | _, _, .unit | _, _, .rawPtr _
  | _, _, .sum _ _ | _, _, .ref _ _ | _, _, .unsafeCell _ | _, _, .adt _ => rfl

private theorem expandSymProjLoansVals_substLoan (loanOf : PathLoanFn) (σ : LLBCSharp.SymId)
    (ℓ_new ℓ_old : LLBC.Loan) (hne : ∀ σ₀ p, loanOf σ₀ p ≠ ℓ_old) :
    ∀ cOpt path τ,
      (expandSymProjLoansVals loanOf σ cOpt path τ).map (LLBCSharp.Val.substLoan ℓ_new ℓ_old) =
        expandSymProjLoansVals loanOf σ cOpt path τ
  | cOpt, path, .pair τ₀ τ₁ => by
    simp [expandSymProjLoansVals, List.map_append,
      expandSymProjLoansVals_substLoan loanOf σ ℓ_new ℓ_old hne cOpt (path ++ [false]) τ₀,
      expandSymProjLoansVals_substLoan loanOf σ ℓ_new ℓ_old hne cOpt (path ++ [true]) τ₁]
  | cOpt, path, .refMut ρ τ_in => by
    dsimp only [expandSymProjLoansVals]
    cases cOpt with
    | some c =>
      by_cases hc : (ρ == c && !τ_in.hasBorrows) = true
      · simp [hc, LLBCSharp.Val.substLoan, beq_false_of_ne (hne σ path)]
      · simp [hc]
    | none =>
      by_cases hb : (!τ_in.hasBorrows) = true
      · simp [hb, LLBCSharp.Val.substLoan, beq_false_of_ne (hne σ path)]
      · simp [hb]
  | _, _, .bool | _, _, .int | _, _, .unit | _, _, .rawPtr _
  | _, _, .sum _ _ | _, _, .ref _ _ | _, _, .unsafeCell _ | _, _, .adt _ => rfl

private theorem fanoutExtraValsExpandPath_substLoan (loanOf : PathLoanFn) (tps : List TyParamDecl)
    (θ : TySubst) (cOpt : Option LLBC.RegionVar) (ℓ_new ℓ_old : LLBC.Loan)
    (hne : ∀ σ₀ p, loanOf σ₀ p ≠ ℓ_old) (projs : List GAbsProj) :
    fanoutExtraValsExpandPath loanOf tps θ cOpt (projs.map (GAbsProj.substLoan ℓ_new ℓ_old)) =
      (fanoutExtraValsExpandPath loanOf tps θ cOpt projs).map (LLBCSharp.Val.substLoan ℓ_new ℓ_old) := by
  dsimp only [fanoutExtraValsExpandPath]
  rw [List.flatMap_map, List.map_flatMap]
  congr 1; funext p
  cases p with
  | projBorrows σ τ R =>
    dsimp only [Function.comp_def, GAbsProj.substLoan]
    cases cOpt with
    | some c =>
      by_cases hhit : (R.flatMap (mapRegion tps θ)).contains c = true
      · simp only [hhit, ↓reduceIte]
        exact (expandSymProjBorrowsVals_substLoan loanOf σ ℓ_new ℓ_old hne (some c) [] _).symm
      · have hhf : (R.flatMap (mapRegion tps θ)).contains c = false := Bool.eq_false_iff.mpr hhit
        simp only [hhf, Bool.false_eq_true, ↓reduceIte, List.map_nil]
    | none =>
      by_cases hhit : (!(R.flatMap (mapRegion tps θ)).isEmpty) = true
      · simp only [hhit, ↓reduceIte]
        exact (expandSymProjBorrowsVals_substLoan loanOf σ ℓ_new ℓ_old hne none [] _).symm
      · have hhf : (!(R.flatMap (mapRegion tps θ)).isEmpty) = false := Bool.eq_false_iff.mpr hhit
        simp only [hhf, Bool.false_eq_true, ↓reduceIte, List.map_nil]
  | projLoans σ τ R =>
    dsimp only [Function.comp_def, GAbsProj.substLoan]
    cases cOpt with
    | some c =>
      by_cases hhit : (R.flatMap (mapRegion tps θ)).contains c = true
      · simp only [hhit, ↓reduceIte]
        exact (expandSymProjLoansVals_substLoan loanOf σ ℓ_new ℓ_old hne (some c) [] _).symm
      · have hhf : (R.flatMap (mapRegion tps θ)).contains c = false := Bool.eq_false_iff.mpr hhit
        simp only [hhf, Bool.false_eq_true, ↓reduceIte, List.map_nil]
    | none =>
      by_cases hhit : (!(R.flatMap (mapRegion tps θ)).isEmpty) = true
      · simp only [hhit, ↓reduceIte]
        exact (expandSymProjLoansVals_substLoan loanOf σ ℓ_new ℓ_old hne none [] _).symm
      · have hhf : (!(R.flatMap (mapRegion tps θ)).isEmpty) = false := Bool.eq_false_iff.mpr hhit
        simp only [hhf, Bool.false_eq_true, ↓reduceIte, List.map_nil]
  | _ => rfl

private theorem filterMap_map_comm_ef {α β γ δ : Type} (f : α → Option γ) (g : γ → δ)
    (h₁ : α → β) (h₂ : β → Option δ) (hstep : ∀ a, h₂ (h₁ a) = (f a).map g) :
    ∀ xs : List α, (xs.map h₁).filterMap h₂ = (xs.filterMap f).map g
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.filterMap_cons, hstep]
    cases f x <;> simp [filterMap_map_comm_ef f g h₁ h₂ hstep xs]

private theorem fanoutMappedProjsExpandPath_substLoan (tps : List TyParamDecl) (θ : TySubst)
    (cOpt : Option LLBC.RegionVar) (ℓ_new ℓ_old : LLBC.Loan) (projs : List GAbsProj) :
    fanoutMappedProjsExpandPath tps θ cOpt (projs.map (GAbsProj.substLoan ℓ_new ℓ_old)) =
      (fanoutMappedProjsExpandPath tps θ cOpt projs).map (LLBCSharp.AbsProj.substLoan ℓ_new ℓ_old) := by
  dsimp only [fanoutMappedProjsExpandPath]
  apply filterMap_map_comm_ef
  intro p
  cases p with
  | projBorrows σ τ R =>
    cases cOpt with
    | some c =>
      dsimp only [GAbsProj.substLoan]
      by_cases hhit : ((R.flatMap (mapRegion tps θ)).contains c &&
          flatTvarShapeOkExpandFanout (substGTySym θ τ)) = true
      · rw [hhit]; rfl
      · have hhf : ((R.flatMap (mapRegion tps θ)).contains c &&
            flatTvarShapeOkExpandFanout (substGTySym θ τ)) = false := Bool.eq_false_iff.mpr hhit
        rw [hhf]
        simpa [GAbsProj.substLoan] using
          substGAbsProjAt?_substLoan tps θ c ℓ_new ℓ_old (.projBorrows σ τ R)
    | none =>
      dsimp only [GAbsProj.substLoan]
      by_cases hhit : (!(R.flatMap (mapRegion tps θ)).isEmpty &&
          flatTvarShapeOkExpandFanout (substGTySym θ τ)) = true
      · rw [hhit]; rfl
      · have hhf : (!(R.flatMap (mapRegion tps θ)).isEmpty &&
            flatTvarShapeOkExpandFanout (substGTySym θ τ)) = false := Bool.eq_false_iff.mpr hhit
        rw [hhf]
        simpa [GAbsProj.substLoan] using
          substGAbsProjDedup?_substLoan tps θ ℓ_new ℓ_old (.projBorrows σ τ R)
  | projLoans σ τ R =>
    cases cOpt with
    | some c =>
      dsimp only [GAbsProj.substLoan]
      by_cases hhit : ((R.flatMap (mapRegion tps θ)).contains c &&
          flatTvarShapeOkExpandFanout (substGTySym θ τ)) = true
      · rw [hhit]; rfl
      · have hhf : ((R.flatMap (mapRegion tps θ)).contains c &&
            flatTvarShapeOkExpandFanout (substGTySym θ τ)) = false := Bool.eq_false_iff.mpr hhit
        rw [hhf]
        simpa [GAbsProj.substLoan] using
          substGAbsProjAt?_substLoan tps θ c ℓ_new ℓ_old (.projLoans σ τ R)
    | none =>
      dsimp only [GAbsProj.substLoan]
      by_cases hhit : (!(R.flatMap (mapRegion tps θ)).isEmpty &&
          flatTvarShapeOkExpandFanout (substGTySym θ τ)) = true
      · rw [hhit]; rfl
      · have hhf : (!(R.flatMap (mapRegion tps θ)).isEmpty &&
            flatTvarShapeOkExpandFanout (substGTySym θ τ)) = false := Bool.eq_false_iff.mpr hhit
        rw [hhf]
        simpa [GAbsProj.substLoan] using
          substGAbsProjDedup?_substLoan tps θ ℓ_new ℓ_old (.projLoans σ τ R)
  | _ =>
    cases cOpt with
    | some c => exact substGAbsProjAt?_substLoan tps θ c ℓ_new ℓ_old _
    | none => exact substGAbsProjDedup?_substLoan tps θ ℓ_new ℓ_old _

theorem substGStateExpandFanout_substLoan (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (ℓ_new ℓ_old : LLBC.Loan)
    (hne : ∀ σ p, loanOf σ p ≠ ℓ_old) :
    substGStateExpandFanout loanOf symOf tps θ (Ω.substLoan ℓ_new ℓ_old) =
      (substGStateExpandFanout loanOf symOf tps θ Ω).substLoan ℓ_new ℓ_old := by
  let f : GRegionAbs → GRegionAbs := GRegionAbs.substLoan ℓ_new ℓ_old
  let g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs := LLBCSharp.RegionAbs.substLoan ℓ_new ℓ_old
  have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
      (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
      (f B).fanoutCount tps θ = B.fanoutCount tps θ := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  apply LLBCSharp.State.ext
  · intro q
    rw [substGStateExpandFanout_lookupIdent?, LLBCSharp.State.substLoan_apply,
      substGStateExpandFanout_lookupIdent?]
    dsimp only [GState.substLoan, GState.lookupIdent?]
    rw [lookup_map_snd_ef (GVal.substLoan ℓ_new ℓ_old) q Ω.env]
    cases Ω.env.lookup q with
    | none => rfl
    | some v =>
      exact congrArg some (substGValExpandPath_substLoan loanOf symOf θ ℓ_new ℓ_old hne v)
  · dsimp only [substGStateExpandFanout, GState.substLoan, LLBCSharp.State.substLoan]
    rw [mkFanoutMeta_map_eq_self_ef tps θ f hmeta Ω.abs]
    apply substGAbsListExpandFanoutAux_map loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) f g Ω.abs
    · intro B _
      dsimp only [f, substGRegionAbsExpandFanout?]
      have hEr : (GRegionAbs.substLoan ℓ_new ℓ_old B).isErased tps θ = B.isErased tps θ := rfl
      have hFan : (GRegionAbs.substLoan ℓ_new ℓ_old B).isFannedOut = B.isFannedOut := rfl
      have hReg : (GRegionAbs.substLoan ℓ_new ℓ_old B).fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
      rw [hEr, hFan, hReg]
      by_cases her : B.isErased tps θ
      · simp [her]
      · have herf : B.isErased tps θ = false := Bool.eq_false_iff.mpr her
        simp only [herf, Bool.false_eq_true, ↓reduceIte]
        have hvals : (B.vals.map (GVal.substLoan ℓ_new ℓ_old)).map (substGValExpandPath loanOf symOf θ) =
            (B.vals.map (substGValExpandPath loanOf symOf θ)).map
              (LLBCSharp.Val.substLoan ℓ_new ℓ_old) := by
          simp only [List.map_map, Function.comp_def]
          exact List.map_congr_left (fun v _ =>
            substGValExpandPath_substLoan loanOf symOf θ ℓ_new ℓ_old hne v)
        cases hf : B.isFannedOut
        · simp only [Bool.false_eq_true, ↓reduceIte, List.map_singleton]
          dsimp only [g, LLBCSharp.RegionAbs.substLoan, substGRegionAbsOneExpandPath,
            GRegionAbs.substLoan]
          simp only [List.map_append, hvals,
            fanoutExtraValsExpandPath_substLoan loanOf tps θ none ℓ_new ℓ_old hne,
            fanoutMappedProjsExpandPath_substLoan tps θ none ℓ_new ℓ_old]
          rfl
        · simp only [↓reduceIte, List.map_map]
          apply List.map_congr_left
          intro p _
          dsimp only [Function.comp_def, g, LLBCSharp.RegionAbs.substLoan,
            substGRegionAbsOneExpandPath, GRegionAbs.substLoan]
          cases hz : p.2 == 0
          · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append,
              fanoutExtraValsExpandPath_substLoan loanOf tps θ (some p.1) ℓ_new ℓ_old hne,
              fanoutMappedProjsExpandPath_substLoan tps θ (some p.1) ℓ_new ℓ_old]
            rfl
          · simp only [↓reduceIte, List.map_append, hvals,
              fanoutExtraValsExpandPath_substLoan loanOf tps θ (some p.1) ℓ_new ℓ_old hne,
              fanoutMappedProjsExpandPath_substLoan tps θ (some p.1) ℓ_new ℓ_old]
            rfl
    · intro _ _ _ _; rfl

/-! ## Section 3: Flat `ReorgGen` Lowering (without `.endAbstraction*` or `.splitPendingMutBorrow`) -/

private theorem substGValExpandPath_canEndMutBor (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) :
    ∀ v : GVal, (substGValExpandPath loanOf symOf θ v).canEndMutBor = v.canEndMutBor
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .loanShr _ _
  | .resBorrowMut _ _ | .sym _ _ => rfl
  | .symB σ τ => by
    have hloop : ∀ path τc, (expandSymBVal loanOf symOf σ path τc).canEndMutBor = true := by
      intro path τc
      induction τc generalizing path with
      | pair _ _ ih₀ ih₁ =>
        simp [expandSymBVal, LLBCSharp.Val.canEndMutBor, ih₀, ih₁]
      | refMut _ τ_in => dsimp only [expandSymBVal]; cases !τ_in.hasBorrows <;> rfl
      | _ =>
        dsimp only [expandSymBVal]
        cases LLBCSharp.Ty.hasBorrows _
        · cases path.isEmpty <;> rfl
        · rfl
    exact hloop [] (substGTySym θ τ)
  | .left v _ | .right _ v | .borrowMut _ v =>
    substGValExpandPath_canEndMutBor loanOf symOf θ v
  | .pair v₀ v₁ => by
    simp [substGValExpandPath, GVal.canEndMutBor, LLBCSharp.Val.canEndMutBor,
      substGValExpandPath_canEndMutBor loanOf symOf θ v₀,
      substGValExpandPath_canEndMutBor loanOf symOf θ v₁]

private theorem isPlain_imp_hasNoSymBNode {tps : List TyParamDecl} :
    ∀ {v : GVal}, v.isPlain tps = true → v.hasNoSymBNode = true := by
  intro v h
  induction v with
  | lit l => cases l <;> rfl
  | unit | sym _ _ => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [GVal.isPlain, Bool.and_eq_true] at h
    simp [GVal.hasNoSymBNode, ih₀ h.1, ih₁ h.2]
  | left _ _ ih | right _ _ ih => exact ih h
  | bot _ | ignored _ | symB _ _ | borrowMut _ _ | loanMut _ _
  | borrowShr _ _ | loanShr _ _ | resBorrowMut _ _ => simp [GVal.isPlain] at h

private theorem substGValExpandPath_eq_substGValWith_of_hasNoSymBNode
    (loanOf : PathLoanFn) (symOf : PathSymFn) (θ : TySubst)
    (expandRefMut : Bool) (loanOf' : LLBCSharp.SymId → LLBC.Loan) :
    ∀ {v : GVal}, v.hasNoSymBNode = true →
      substGValExpandPath loanOf symOf θ v = substGValWith expandRefMut loanOf' θ v := by
  intro v h
  induction v with
  | lit l => cases l <;> rfl
  | unit | bot _ | ignored _ | sym _ _
  | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ => rfl
  | symB _ _ => cases h
  | left _ _ ih => simp [substGValExpandPath, substGValWith, ih h]
  | right _ _ ih => simp [substGValExpandPath, substGValWith, ih h]
  | borrowMut _ _ ih => simp [substGValExpandPath, substGValWith, ih h]
  | loanShr _ _ ih => simp [substGValExpandPath, substGValWith, ih h]
  | pair _ _ ih₀ ih₁ =>
    simp only [GVal.hasNoSymBNode, Bool.and_eq_true] at h
    simp [substGValExpandPath, substGValWith, ih₀ h.1, ih₁ h.2]

private theorem substGValExpandPath_hasPlainTy_multi (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) {v : GVal} {τ : GTy}
    (hp : v.isPlain tps = true) (heq : v.ty.eqUpToRegions τ = true)
    (hb : τ.hasBorrowsOf tps = false) (hnr : τ.noRawPtrRegionsOf tps = true) :
    (substGValExpandPath loanOf symOf θ v).hasPlainTy (substGTySym θ τ) = true := by
  rw [substGValExpandPath_eq_substGValWith_of_hasNoSymBNode loanOf symOf θ false (fun _ => 0)
    (isPlain_imp_hasNoSymBNode hp)]
  exact substGValWith_hasPlainTy_multi false (fun _ => 0) hval hp heq hb hnr

private theorem substGStateExpandFanout_noPendingProjBorrows (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {ℓ : LLBC.Loan}
    (hno : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, ¬ (p = .pendingProjBorrows ℓ p.ty p.regions)) :
    ∀ B ∈ (substGStateExpandFanout loanOf symOf tps θ Ω).abs, ∀ p ∈ B.projs,
      ¬ (p.isPendingProjBorrows = true ∧ p.containsLoan ℓ = true) := by
  intro Bc hBc pc hpc ⟨hp_pend, hp_loan⟩
  simp only [substGStateExpandFanout, mem_substGAbsListExpandFanoutAux_iff] at hBc
  rcases hBc with ⟨B, hB, hsub⟩
  obtain ⟨idx, cOpt, regs, _, rfl⟩ := mem_substGRegionAbsExpandFanout?_unpack loanOf symOf hsub
  dsimp only [substGRegionAbsOneExpandPath] at hpc
  obtain ⟨pg, hpg, hpm⟩ := fanoutMappedProjsExpandPath_mem_unpack tps θ cOpt B.projs hpc
  cases pg with
  | pendingProjBorrows ℓ' τ' R' =>
    cases cOpt with
    | some c =>
      dsimp only [substGAbsProjAt?] at hpm
      split at hpm <;> cases hpm
      simp only [LLBCSharp.AbsProj.containsLoan, beq_iff_eq] at hp_loan
      subst hp_loan
      exact hno B hB (.pendingProjBorrows ℓ τ' R') hpg rfl
    | none =>
      dsimp only [substGAbsProjDedup?] at hpm
      split at hpm <;> cases hpm
      simp only [LLBCSharp.AbsProj.containsLoan, beq_iff_eq] at hp_loan
      subst hp_loan
      exact hno B hB (.pendingProjBorrows ℓ τ' R') hpg rfl
  | projLoans _ _ _ | projBorrows _ _ _ =>
    cases cOpt with
    | some c =>
      dsimp only [substGAbsProjAt?] at hpm
      split at hpm <;> cases hpm <;> cases hp_pend
    | none =>
      dsimp only [substGAbsProjDedup?] at hpm
      split at hpm <;> cases hpm <;> cases hp_pend
  | pendingProjLoans _ _ _ =>
    cases cOpt with
    | some c =>
      dsimp only [substGAbsProjAt?] at hpm
      split at hpm <;> cases hpm <;> cases hp_pend
    | none =>
      dsimp only [substGAbsProjDedup?] at hpm
      split at hpm <;> cases hpm <;> cases hp_pend

/-- Predicate selecting flat `ReorgGen` derivations (no `.endAbstraction*` or `.splitPendingMutBorrow`). -/
def ReorgGen.noAbsEndOrSplitExpandFanout {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState}, ReorgGen tps Ω Ω' → Prop
  | _, _, .refl _ => True
  | _, _, .trans h₀₁ h₁₂ => h₀₁.noAbsEndOrSplitExpandFanout ∧ h₁₂.noAbsEndOrSplitExpandFanout
  | _, _, .endMutBorrow .. => True
  | _, _, .endShrBorrow .. => True
  | _, _, .endSharedLoan .. => True
  | _, _, .activateReserved .. => True
  | _, _, .endAbstraction ..
  | _, _, .endAbstractionNested ..
  | _, _, .splitPendingMutBorrow ..
  | _, _, .dropStaticMut ..
  | _, _, .dropStaticLoanMut ..
  | _, _, .dropStaticLoanShr ..
  | _, _, .freezeStatic ..
  | _, _, .clearStaticAbs .. => False

/-- Side-conditions required for path-indexed lowering of a flat `ReorgGen` derivation. -/
def ReorgGen.validForConcreteExpandFanout {tps : List TyParamDecl}
    (loanOf : PathLoanFn) (_symOf : PathSymFn) (θ : TySubst) :
    ∀ {Ω Ω' : GState}, ReorgGen tps Ω Ω' → Prop
  | _, _, .refl _ => True
  | _, _, .trans h₀₁ h₁₂ =>
    h₀₁.validForConcreteExpandFanout loanOf _symOf θ ∧
    h₁₂.validForConcreteExpandFanout loanOf _symOf θ
  | _, _, .endMutBorrow (v := v) .. =>
    GVal.preservesExactTyExpandPath θ v = true
  | _, _, .endShrBorrow .. => True
  | _, _, .endSharedLoan (h := h) (ℓ := ℓ) .. =>
    h.insideAbs = true → ∀ σ p, loanOf σ p ≠ ℓ
  | _, _, .activateReserved (ℓ := ℓ) .. =>
    ∀ σ p, loanOf σ p ≠ ℓ
  | _, _, .endAbstraction ..
  | _, _, .endAbstractionNested ..
  | _, _, .splitPendingMutBorrow ..
  | _, _, .dropStaticMut ..
  | _, _, .dropStaticLoanMut ..
  | _, _, .dropStaticLoanShr ..
  | _, _, .freezeStatic ..
  | _, _, .clearStaticAbs .. => True

/-- Computably lower the continuation transformer of a flat `ReorgGen` derivation. -/
def lowerReorgGenContExpandFanout {E : Effect} {R : Type} (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} (θ : TySubst) :
    ∀ {Ω Ω' : GState}, ReorgGen tps Ω Ω' → LLBCSharp.ContITree E R → LLBCSharp.ContITree E R
  | _, _, .refl _ => fun k => k
  | _, _, .trans h₀₁ h₁₂ => fun k =>
      lowerReorgGenContExpandFanout loanOf symOf θ h₀₁
        (lowerReorgGenContExpandFanout loanOf symOf θ h₁₂ k)
  | Ω, _, .endMutBorrow (h_loan := hl) (h_borrow := hb) .. => fun k =>
      LLBCSharp.applyReorgEndMutITree (substGStateExpandFanout loanOf symOf tps θ Ω)
        (substGHoleFanout hl) (substGHoleFanout hb) k
  | _, _, .endShrBorrow .. => fun k => k
  | Ω, _, .endSharedLoan (h := h) .. => fun k =>
      LLBCSharp.applyReorgEndShrLoanITree (substGStateExpandFanout loanOf symOf tps θ Ω)
        (substGHoleFanout h) k
  | _, _, .activateReserved ..
  | _, _, .endAbstraction ..
  | _, _, .endAbstractionNested ..
  | _, _, .splitPendingMutBorrow ..
  | _, _, .dropStaticMut ..
  | _, _, .dropStaticLoanMut ..
  | _, _, .dropStaticLoanShr ..
  | _, _, .freezeStatic ..
  | _, _, .clearStaticAbs .. => fun k => k

theorem reorgGen_erasedAbsEmptyVals_ef (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} (hr : ReorgGen tps Ω Ω'),
      hr.noAbsEndOrSplitExpandFanout → ErasedAbsEmptyVals tps θ Ω →
      (∀ aid, Ω.UniqueAbsAt aid) → ErasedAbsEmptyVals tps θ Ω'
  | _, _, .refl _, _, her, _ => her
  | _, _, .trans h₀₁ h₁₂, hn, her, huniq =>
    reorgGen_erasedAbsEmptyVals_ef tps θ h₁₂ hn.2
      (reorgGen_erasedAbsEmptyVals_ef tps θ h₀₁ hn.1 her huniq)
      (uniqueAbsAt_reorgGen_ef h₀₁ hn.1 huniq)
  | Ω, _, .endMutBorrow _ _ _ _ _ hupd₁ hupd₂ _ _ _ _ _ _ _, _, her, huniqAll =>
    let huniq_bor := uniqueAbsIn_of_all_ef huniqAll _
    let her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_bor hupd₁
    let huniq₁ := fun aid => uniqueAbsAt_updateHole? (huniqAll aid) hupd₁
    erasedAbsEmptyVals_updateHole? tps θ her₁ (uniqueAbsIn_of_all_ef huniq₁ _) hupd₂
  | Ω, _, .endShrBorrow _ _ _ _ _ hupd, _, her, huniqAll =>
    erasedAbsEmptyVals_updateHole? tps θ her (uniqueAbsIn_of_all_ef huniqAll _) hupd
  | _, _, .endSharedLoan _ _ hupd _ _ huniq _, _, her, _ =>
    erasedAbsEmptyVals_updateHole? tps θ her huniq hupd
  | Ω, _, .activateReserved _ _ _ _ _ _ _ _ _ hupd₁ hupd₂ _ _, _, her, huniqAll =>
    let her₃ := erasedAbsEmptyVals_updateHole? tps θ her (uniqueAbsIn_of_all_ef huniqAll _) hupd₁
    let huniq₃ := fun aid => uniqueAbsAt_updateHole? (huniqAll aid) hupd₁
    erasedAbsEmptyVals_updateHole? tps θ her₃ (uniqueAbsIn_of_all_ef huniq₃ _) hupd₂
  | _, _, .endAbstraction .., hn, _, _
  | _, _, .endAbstractionNested .., hn, _, _
  | _, _, .splitPendingMutBorrow .., hn, _, _
  | _, _, .dropStaticMut .., hn, _, _
  | _, _, .dropStaticLoanMut .., hn, _, _
  | _, _, .dropStaticLoanShr .., hn, _, _
  | _, _, .freezeStatic .., hn, _, _
  | _, _, .clearStaticAbs .., hn, _, _ => by cases hn
where
  uniqueAbsAt_reorgGen_ef {tps : List TyParamDecl} :
      ∀ {Ω Ω' : GState} (hr : ReorgGen tps Ω Ω'),
        hr.noAbsEndOrSplitExpandFanout → (∀ aid, Ω.UniqueAbsAt aid) → ∀ aid, Ω'.UniqueAbsAt aid
    | _, _, .refl _, _, huniq, aid => huniq aid
    | _, _, .trans h₀₁ h₁₂, hn, huniq, aid =>
      uniqueAbsAt_reorgGen_ef h₁₂ hn.2 (uniqueAbsAt_reorgGen_ef h₀₁ hn.1 huniq) aid
    | _, _, .endMutBorrow _ _ _ _ _ hupd₁ hupd₂ _ _ _ _ _ _ _, _, huniq, aid =>
      uniqueAbsAt_updateHole? (uniqueAbsAt_updateHole? (huniq aid) hupd₁) hupd₂
    | _, _, .endShrBorrow _ _ _ _ _ hupd, _, huniq, aid => uniqueAbsAt_updateHole? (huniq aid) hupd
    | _, _, .endSharedLoan _ _ hupd _ _ _ _, _, huniq, aid => uniqueAbsAt_updateHole? (huniq aid) hupd
    | _, _, .activateReserved _ _ _ _ _ _ _ _ _ hupd₁ hupd₂ _ _, _, huniq, aid =>
      uniqueAbsAt_updateHole? (uniqueAbsAt_updateHole? (huniq aid) hupd₁) hupd₂
    | _, _, .endAbstraction .., hn, _, _
    | _, _, .endAbstractionNested .., hn, _, _
    | _, _, .splitPendingMutBorrow .., hn, _, _
    | _, _, .dropStaticMut .., hn, _, _
    | _, _, .dropStaticLoanMut .., hn, _, _
    | _, _, .dropStaticLoanShr .., hn, _, _
    | _, _, .freezeStatic .., hn, _, _
    | _, _, .clearStaticAbs .., hn, _, _ => by cases hn

private theorem substGHoleFanout_insideStaticAbs_false_ef
    (loanOf : PathLoanFn) (symOf : PathSymFn) {tps : List TyParamDecl} {θ : TySubst}
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    {Ω : GState} {h : GHole} (hclean : h.isRootedClean = true) (huniq : h.UniqueAbsIn Ω)
    (hns : h.insideStaticAbs Ω = false) :
    (substGHoleFanout h).insideStaticAbs (substGStateExpandFanout loanOf symOf tps θ Ω) = false := by
  cases h with
  | inVar x h' =>
    dsimp only [GHole.isRootedClean] at hclean
    dsimp only [LLBCSharp.Hole.insideStaticAbs, substGHoleFanout]
    rw [substGValHole_absId?_ef (.id x) hclean]
    rfl
  | inAbs aid idx h' =>
    dsimp only [GHole.isRootedClean, GHole.UniqueAbsIn, GHole.insideStaticAbs, GHole.absId?] at hclean huniq hns
    dsimp only [LLBCSharp.Hole.insideStaticAbs, substGHoleFanout]
    rw [substGValHole_absId?_ef (.abs (fanoutAbsId aid 0) idx) hclean]
    dsimp only [LLBCSharp.Hole.absId?, Option.bind_some] at hns ⊢
    cases hA : Ω.lookupAbs? aid with
    | none =>
      have hfr : Ω.FreshAbsId aid := by
        dsimp only [GState.FreshAbsId, GState.hasAbsId]
        dsimp only [GState.lookupAbs?] at hA
        rw [List.any_eq_false]
        intro B hB
        exact List.find?_eq_none.mp hA B hB
      have hfr_c := substGStateExpandFanout_freshAbsId loanOf symOf tps θ hfr 0
      have hnone : (substGStateExpandFanout loanOf symOf tps θ Ω).findAbs? (fanoutAbsId aid 0) = none := by
        dsimp only [LLBCSharp.State.findAbs?]
        rw [List.find?_eq_none]
        intro Bc hBc heq
        exact hfr_c ⟨Bc, hBc, beq_iff_eq.mp heq⟩
      rw [hnone]
    | some A =>
      rw [hA] at hns
      cases her : A.isErased tps θ with
      | true =>
        rw [substGStateExpandFanout_findAbs?_of_erased loanOf symOf tps θ huniq hA her 0]
      | false =>
        have hpos := GRegionAbs.fanoutCount_pos_of_not_erased (tps := tps) (θ := θ) her
        rw [substGStateExpandFanout_findAbs?_of_not_erased loanOf symOf tps θ hA huniq her hpos]
        cases hopt : (substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) A)[0]? with
        | none => rfl
        | some Ac =>
          have hmem : Ac ∈ substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) A :=
            List.mem_of_getElem? hopt
          dsimp only [substGRegionAbsExpandFanout?] at hmem
          rw [her] at hmem
          simp only [Bool.false_eq_true, ↓reduceIte] at hmem
          dsimp only [Option.bind_some, LLBCSharp.RegionAbs.isStatic]
          simp only [beq_eq_false_iff_ne]
          intro heq
          split at hmem
          · obtain ⟨⟨c, i⟩, hci, hAc⟩ := List.mem_map.mp hmem
            subst hAc
            dsimp only [substGRegionAbsOneExpandPath] at heq
            injection heq with hc_eq _
            have hcm : c ∈ A.fanoutRegions tps θ := by
              obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hci
              rw [List.getElem_zipIdx] at hEq
              exact (Prod.mk.inj hEq).1 ▸ List.getElem_mem (by simpa using hk)
            rw [hc_eq] at hcm
            have hfc := fanoutRegions_containsStatic_false hnc hns
            rw [List.contains_iff_mem.mpr hcm] at hfc
            cases hfc
          · simp only [List.mem_singleton] at hmem
            subst hmem
            dsimp only [substGRegionAbsOneExpandPath] at heq
            have hfc := fanoutRegions_containsStatic_false hnc hns
            rw [heq] at hfc
            cases hfc
  | _ => cases hclean

private theorem substGHoleFanout_insideStaticAbs_imp_true_ef
    (loanOf : PathLoanFn) (symOf : PathSymFn) {tps : List TyParamDecl} {θ : TySubst}
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    {Ω : GState} {h : GHole} (hclean : h.isRootedClean = true) (huniq : h.UniqueAbsIn Ω)
    (hc : (substGHoleFanout h).insideStaticAbs (substGStateExpandFanout loanOf symOf tps θ Ω) = true) :
    h.insideStaticAbs Ω = true := by
  cases hns : h.insideStaticAbs Ω with
  | true => rfl
  | false =>
    rw [substGHoleFanout_insideStaticAbs_false_ef loanOf symOf hnc hclean huniq hns] at hc
    cases hc

theorem reorgGen_subst_itree_expandFanout {E : Effect} {R : Type}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {Ω Ω' : GState} (hr : ReorgGen tps Ω Ω'),
      hr.noAbsEndOrSplitExpandFanout →
      hr.validForConcreteExpandFanout loanOf symOf θ →
      ErasedAbsEmptyVals tps θ Ω →
      (∀ aid, Ω.UniqueAbsAt aid) →
      ∀ (k : LLBCSharp.ContITree E R),
        LLBCSharp.ReorgITreeM .llbcSharp
          (substGStateExpandFanout loanOf symOf tps θ Ω)
          (substGStateExpandFanout loanOf symOf tps θ Ω')
          k (lowerReorgGenContExpandFanout loanOf symOf θ hr k)
  | _, _, .refl _, _, _, _, _, k => LLBCSharp.ReorgITreeM.none
  | _, _, .trans h₀₁ h₁₂, hn, hv, her, huniq, k =>
    LLBCSharp.ReorgITreeM.seq
      (reorgGen_subst_itree_expandFanout loanOf symOf hval h₀₁ hn.1 hv.1 her huniq
        (lowerReorgGenContExpandFanout loanOf symOf θ h₁₂ k))
      (reorgGen_subst_itree_expandFanout loanOf symOf hval h₁₂ hn.2 hv.2
        (reorgGen_erasedAbsEmptyVals_ef tps θ h₀₁ hn.1 her huniq)
        (reorgGen_erasedAbsEmptyVals_ef.uniqueAbsAt_reorgGen_ef h₀₁ hn.1 huniq) k)
  | Ω, Ω', .endMutBorrow (h_loan := hl) (h_borrow := hb) (v := v) (τ := τ)
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hty hplain_abs hnr huniq hnoPending hnotStatic,
      _, hv, her, huniqAll, k => by
    have hclean_loan := lookupHole?_some_isRootedClean_ef hloan
    have hclean_bor := lookupHole?_some_isRootedClean_ef hbor
    have huniq_bor := uniqueAbsIn_of_all_ef huniqAll hb
    have huniq_loan₁ := uniqueAbsIn_of_all_ef (fun aid => uniqueAbsAt_updateHole? (huniqAll aid) hupd₁) hl
    have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_bor hupd₁
    have hloanc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her huniq hloan
    have hborc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her huniq_bor hbor
    have hupd₁c := substGStateExpandFanout_updateHole? loanOf symOf tps θ her huniq_bor hupd₁
    have hupd₂c := substGStateExpandFanout_updateHole? loanOf symOf tps θ her₁ huniq_loan₁ hupd₂
    dsimp only [substGValExpandPath] at hloanc hborc hupd₁c
    have hbot : substGTySym θ (.refMut 0 v.ty) =
        .refMut 0 (substGValExpandPath loanOf symOf θ v).ty := by
      rw [substGValExpandPath_ty_eq loanOf symOf θ v hv]; rfl
    rw [hbot] at hupd₁c
    exact LLBCSharp.ReorgITreeM.endMutBorrow hloanc hborc
      (by simpa [substGHoleFanout_insideBorrowedValue hclean_bor] using hnotInBor)
      (by simpa [substGHoleFanout_insideAbs hclean_bor] using hnotInAbs)
      (by simpa [substGValExpandPath_canEndMutBor] using hvalid)
      hupd₁c hupd₂c
      (substGValExpandPath_sizeof_of_sizeEq loanOf symOf θ (sizeEqBool_sound hsize))
      (fun hAbs => by
        rw [substGHoleFanout_insideAbs hclean_loan] at hAbs
        have ⟨hvp, htb⟩ := hplain_abs hAbs
        have hnr' := noRawPtrRegionsGen_imp_of_hasBorrows_false tps τ (hnr hAbs) htb
        exact substGValExpandPath_hasPlainTy_multi loanOf symOf hval hvp hty htb hnr')
      (substGStateExpandFanout_uniqueAbsIn loanOf symOf tps θ hclean_loan huniq)
      (by
        rw [LLBCSharp.stateValTy_eq, LLBCSharp.eqUpToRegions_eraseRegions_left_iff]
        exact LLBCSharp.EqUpToRegions.trans (substGValExpandPath_ty loanOf symOf θ v)
          (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ))
      (substGStateExpandFanout_noPendingProjBorrows loanOf symOf tps θ hnoPending)
      (fun hAbs => by
        rw [substGHoleFanout_insideAbs hclean_loan] at hAbs
        have htb' := substGTySym_hasBorrows_false_multi hval (hplain_abs hAbs).2
        simp [htb'])
      (substGHoleFanout_insideStaticAbs_false_ef loanOf symOf
        (fun _ htp => hval.not_containsStatic htp) hclean_loan huniq hnotStatic)
  | Ω, Ω', .endShrBorrow (h := h) (h_loan := hl) (ℓ := ℓ) (v := v)
      hlook hv hnotInBor hnotInAbs hloan hupd, _, _, her, huniqAll, k => by
    have hclean := lookupHole?_some_isRootedClean_ef hlook
    have huniq_h := uniqueAbsIn_of_all_ef huniqAll h
    have huniq_loan := uniqueAbsIn_of_all_ef huniqAll hl
    have hlookc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her huniq_h hlook
    have hloanc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her huniq_loan hloan
    have hupdc := substGStateExpandFanout_updateHole? loanOf symOf tps θ her huniq_h hupd
    have hvc : ∃ τ_b, substGValExpandPath loanOf symOf θ v = .borrowShr ℓ τ_b ∨
        substGValExpandPath loanOf symOf θ v = .borrowRes ℓ τ_b := by
      rcases hv with ⟨τ_b, rfl | rfl⟩
      · exact ⟨substGTySym θ τ_b, Or.inl rfl⟩
      · exact ⟨substGTySym θ τ_b, Or.inr rfl⟩
    have hbot : substGValExpandPath loanOf symOf θ (.bot v.ty) =
        .bot (substGValExpandPath loanOf symOf θ v).ty := by
      rcases hv with ⟨τ_b, rfl | rfl⟩ <;> rfl
    rw [hbot] at hupdc
    exact LLBCSharp.ReorgITreeM.endSharedReservedBorrow hlookc hvc
      (by simpa [substGHoleFanout_insideBorrowedValue hclean] using hnotInBor)
      (by simpa [substGHoleFanout_insideAbs hclean] using hnotInAbs)
      hloanc hupdc
  | Ω, Ω', .endSharedLoan (h := h) (ℓ := ℓ) (v := v)
      hlook hnoBor hupd hfres_abs hnoTopBsr huniq hnotTopStatic, _, hv, her, _, k => by
    have hclean := lookupHole?_some_isRootedClean_ef hlook
    have hlookc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her huniq hlook
    have hupdc := substGStateExpandFanout_updateHole? loanOf symOf tps θ her huniq hupd
    dsimp only [substGValExpandPath] at hlookc
    exact LLBCSharp.ReorgITreeM.endSharedLoan hlookc
      (substGStateExpandFanout_not_containsBorrowShrRes loanOf symOf tps θ hnoBor)
      hupdc
      (fun hAbs => by
        rw [substGHoleFanout_insideAbs hclean] at hAbs
        exact substGStateExpandFanout_freshLoan loanOf symOf tps θ (fun σ p _ => hv hAbs σ p) (hfres_abs hAbs))
      (substGStateExpandFanout_uniqueAbsIn loanOf symOf tps θ hclean huniq)
      (fun hAbs => by
        rw [substGHoleFanout_insideAbs hclean] at hAbs
        rw [substGValExpandPath_hasTopBorrowShrRes]
        exact hnoTopBsr hAbs)
      (fun hst => by
        rw [substGHoleFanout_insideSharedValue hclean]
        exact hnotTopStatic (substGHoleFanout_insideStaticAbs_imp_true_ef loanOf symOf
          (fun _ htp => hval.not_containsStatic htp) hclean huniq hst))
  | Ω, Ω', .activateReserved (h_loan := hl) (h_borrow := hb) (ℓ := ℓ) (τ := τ) (τ_b := τ_b) (v := v)
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty,
      _, hv, her, huniqAll, k => by
    have hclean_loan := lookupHole?_some_isRootedClean_ef hloan
    have hclean_bor := lookupHole?_some_isRootedClean_ef hbor
    have huniq_loan := uniqueAbsIn_of_all_ef huniqAll hl
    have huniq_bor := uniqueAbsIn_of_all_ef huniqAll hb
    have huniq_loan₁ := uniqueAbsIn_of_all_ef (fun aid => uniqueAbsAt_updateHole? (huniqAll aid) hclear₁) hl
    have huniq_loan₃ := uniqueAbsIn_of_all_ef (fun aid => uniqueAbsAt_updateHole? (huniqAll aid) hupd₁) hl
    have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_bor hclear₁
    have her₃ := erasedAbsEmptyVals_updateHole? tps θ her huniq_bor hupd₁
    have hloanc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her huniq_loan hloan
    have hborc := substGStateExpandFanout_lookupHole? loanOf symOf tps θ her huniq_bor hbor
    have hclear₁c := substGStateExpandFanout_updateHole? loanOf symOf tps θ her huniq_bor hclear₁
    have hclear₂c := substGStateExpandFanout_updateHole? loanOf symOf tps θ her₁ huniq_loan₁ hclear₂
    have hupd₁c := substGStateExpandFanout_updateHole? loanOf symOf tps θ her huniq_bor hupd₁
    have hupd₂c := substGStateExpandFanout_updateHole? loanOf symOf tps θ her₃ huniq_loan₃ hupd₂
    dsimp only [substGValExpandPath] at hloanc hborc hclear₁c hupd₁c hupd₂c
    exact LLBCSharp.ReorgITreeM.activateReserved hloanc hborc
      (by simpa [substGHoleFanout_insideAbs hclean_loan] using hloanNotAbs)
      (by simpa [substGHoleFanout_insideAbs hclean_bor] using hborNotAbs)
      (by simpa [substGValExpandPath_canEndMutBor] using hvalid)
      (by simpa [substGHoleFanout_insideSharedValue hclean_loan] using hnotInShr)
      hclear₁c hclear₂c
      (substGStateExpandFanout_freshLoan loanOf symOf tps θ (fun σ p _ => hv σ p) hnoLoan)
      hupd₁c hupd₂c
      (substGValExpandPath_sizeof_of_sizeEq loanOf symOf θ (sizeEqBool_sound hsize))
      (by
        rw [LLBCSharp.stateValTy_eq, LLBCSharp.eqUpToRegions_eraseRegions_left_iff]
        exact LLBCSharp.EqUpToRegions.trans (substGValExpandPath_ty loanOf symOf θ v)
          (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ))
  | _, _, .endAbstraction .., hn, _, _, _, _
  | _, _, .endAbstractionNested .., hn, _, _, _, _
  | _, _, .splitPendingMutBorrow .., hn, _, _, _, _
  | _, _, .dropStaticMut .., hn, _, _, _, _
  | _, _, .dropStaticLoanMut .., hn, _, _, _, _
  | _, _, .dropStaticLoanShr .., hn, _, _, _, _
  | _, _, .freezeStatic .., hn, _, _, _, _
  | _, _, .clearStaticAbs .., hn, _, _, _, _ => by cases hn

/-! ## Section 4: Merge-Free `StateRelGen` Lowering -/

/-- Reader ITree for `ToSymbolic`/`MoveValue`/`ReborrowMutBorrow` matching `LLBCSharp.HoleOrValITree`. -/
def holeOrFallbackReaderITreeEF {E : Effect} (Ω : LLBCSharp.State) (h : LLBCSharp.Hole)
    (v : LLBCSharp.Val) : LLBCSharp.SemEnv E → ITree (LeanDev.ITree.BaseE ⊕ₑ E) LLBCSharp.DataVal :=
  match LLBCSharp.holeToITreeState Ω h with
  | some f => f
  | none =>
    match v with
    | .bot τ => fun _ => .ret (LLBCSharp.defaultDataVal τ)
    | _ => fun _ => ITree.ub

private theorem holeToITreeState_eq_none_of_lookup_notInAbs_ef {E : Effect} {Ω : LLBCSharp.State}
    {h : LLBCSharp.Hole} {v : LLBCSharp.Val}
    (hlook : Ω.lookup h = some v) (hna : h.insideAbs = false) (hno : v.hasOuterLoan = false)
    (hnone : LLBCSharp.holeToITreeState (E := E) Ω h = none) :
    ∃ τ, v = .bot τ := by
  obtain ⟨f_h, hf_h⟩ := LLBCSharp.evalHoleITree_ne_none (E := E) hna
  have hstrip : v.stripLoans = v := by
    cases v <;> simp_all [LLBCSharp.Val.hasOuterLoan, LLBCSharp.Val.stripLoans]
  dsimp only [LLBCSharp.holeToITreeState] at hnone
  rw [hlook, Option.map_some, hstrip] at hnone
  cases hv : v with
  | bot τ => exact ⟨τ, rfl⟩
  | loanMut _ _ => simp [hv, LLBCSharp.Val.hasOuterLoan] at hno
  | sym _ _ | symB _ _ => simp [hv] at hnone
  | borrowMut _ w =>
    cases w <;> simp [hv] at hnone
    all_goals rw [hf_h] at hnone; cases hnone
  | lit _ | rawPtr _ _ _ | pair _ _ | left _ _ | right _ _ | borrowShr _ _ | borrowRes _ _
  | loanShr _ _ | ignored _ =>
    simp only [hv] at hnone
    rw [hf_h] at hnone
    cases hnone

theorem holeOrValITree_holeOrFallback_ef {E : Effect} {Ω : LLBCSharp.State}
    {h : LLBCSharp.Hole} {v : LLBCSharp.Val}
    (hlook : Ω.lookup h = some v) (hna : h.insideAbs = false) (hno : v.hasOuterLoan = false) :
    LLBCSharp.HoleOrValITree (E := E) Ω h v (holeOrFallbackReaderITreeEF Ω h v) := by
  dsimp only [holeOrFallbackReaderITreeEF]
  cases hs : LLBCSharp.holeToITreeState (E := E) Ω h with
  | some f => exact .someHole hs
  | none =>
    obtain ⟨τ, rfl⟩ := holeToITreeState_eq_none_of_lookup_notInAbs_ef hlook hna hno hs
    exact .noneHole hs (.bot τ)

private theorem holeToITreeState_ne_none_of_not_bot_not_loanMut_ef {E : Effect}
    (Ω : LLBCSharp.State) {h : LLBCSharp.Hole} {v : LLBCSharp.Val}
    (hlook : Ω.lookup h = some v) (hna : h.insideAbs = false)
    (hnb : ∀ τ, v.stripLoans ≠ .bot τ) (hnl : ∀ ℓ τ, v.stripLoans ≠ .loanMut ℓ τ) :
    ∃ f, LLBCSharp.holeToITreeState (E := E) Ω h = some f := by
  obtain ⟨f_eval, heval⟩ := LLBCSharp.evalHoleITree_ne_none (E := E) hna
  unfold LLBCSharp.holeToITreeState
  rw [hlook, Option.map_some]
  cases hs : v.stripLoans with
  | bot τ => exact False.elim (hnb τ hs)
  | loanMut ℓ τ => exact False.elim (hnl ℓ τ hs)
  | sym σ _ | symB σ _ => exact ⟨_, rfl⟩
  | borrowMut _ w =>
    cases w with
    | sym σ _ | symB σ _ => exact ⟨_, rfl⟩
    | lit _ | rawPtr _ _ _ | bot _ | ignored _ | pair _ _ | left _ _ | right _ _
    | borrowMut _ _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | loanShr _ _ =>
      exact ⟨f_eval, heval⟩
  | lit _ | rawPtr _ _ _ | ignored _ | pair _ _ | left _ _ | right _ _
  | borrowShr _ _ | borrowRes _ _ | loanShr _ _ =>
    exact ⟨f_eval, heval⟩

private theorem holeToITreeState_borrowMut_ef {E : Effect}
    (Ω_c : LLBCSharp.State) {h_c : LLBCSharp.Hole} {ℓ : LLBC.Loan} {v_c : LLBCSharp.Val}
    (hlook : Ω_c.lookup h_c = some (.borrowMut ℓ v_c)) (hna : h_c.insideAbs = false) :
    ∃ f, LLBCSharp.holeToITreeState (E := E) Ω_c h_c = some f := by
  refine holeToITreeState_ne_none_of_not_bot_not_loanMut_ef Ω_c hlook hna ?_ ?_
  · intro τ h; simp [LLBCSharp.Val.stripLoans] at h
  · intro ℓ' τ h; simp [LLBCSharp.Val.stripLoans] at h

theorem substGValExpandPath_ty_of_isPlain (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) {tps : List TyParamDecl} :
    ∀ {v : GVal}, v.isPlain tps = true →
      (substGValExpandPath loanOf symOf θ v).ty = substGTySym θ v.ty := by
  intro v hp
  induction v with
  | lit l => cases l <;> rfl
  | unit | sym _ _ => rfl
  | left _ _ ih =>
    dsimp only [GVal.isPlain] at hp
    simp [substGValExpandPath, LLBCSharp.Val.ty, GVal.ty, substGTySym_sum, ih hp]
  | right _ _ ih =>
    dsimp only [GVal.isPlain] at hp
    simp [substGValExpandPath, LLBCSharp.Val.ty, GVal.ty, substGTySym_sum, ih hp]
  | pair _ _ ih₀ ih₁ =>
    simp only [GVal.isPlain, Bool.and_eq_true] at hp
    simp [substGValExpandPath, LLBCSharp.Val.ty, GVal.ty, substGTySym_pair, ih₀ hp.1, ih₁ hp.2]
  | bot _ | ignored _ | symB _ _ | borrowMut _ _ | loanMut _ _
  | borrowShr _ _ | loanShr _ _ | resBorrowMut _ _ => simp [GVal.isPlain] at hp

theorem substGValExpandPath_ty_of_hasNoBorrowsOrBotGen (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) :
    ∀ {v : GVal}, v.hasNoBorrowsOrBotGen = true →
      (substGValExpandPath loanOf symOf θ v).ty = substGTySym θ v.ty := by
  intro v hb
  induction v with
  | lit l => cases l <;> rfl
  | unit | sym _ _ | loanMut _ _ => rfl
  | bot _ | ignored _ | symB _ _ | borrowMut _ _ | borrowShr _ _ | resBorrowMut _ _ =>
    simp [GVal.hasNoBorrowsOrBotGen] at hb
  | loanShr _ _ ih => exact ih hb
  | left _ _ ih =>
    dsimp only [GVal.hasNoBorrowsOrBotGen] at hb
    simp [substGValExpandPath, LLBCSharp.Val.ty, GVal.ty, substGTySym_sum, ih hb]
  | right _ _ ih =>
    dsimp only [GVal.hasNoBorrowsOrBotGen] at hb
    simp [substGValExpandPath, LLBCSharp.Val.ty, GVal.ty, substGTySym_sum, ih hb]
  | pair _ _ ih₀ ih₁ =>
    simp only [GVal.hasNoBorrowsOrBotGen, Bool.and_eq_true] at hb
    simp [substGValExpandPath, LLBCSharp.Val.ty, GVal.ty, substGTySym_pair, ih₀ hb.1, ih₁ hb.2]

theorem substGValExpandPath_hasNoLoansOrBorrows (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) {tps : List TyParamDecl} :
    ∀ {v : GVal}, v.hasNoLoansOrBorrows tps = true →
      (substGValExpandPath loanOf symOf θ v).hasNoLoansOrBorrows = true := by
  intro v h
  induction v with
  | lit l => cases l <;> rfl
  | unit | bot _ | ignored _ | sym _ _ => rfl
  | symB _ _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | loanShr _ _ | resBorrowMut _ _ =>
    simp [GVal.hasNoLoansOrBorrows] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [GVal.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    simp [substGValExpandPath, LLBCSharp.Val.hasNoLoansOrBorrows, ih₀ h.1, ih₁ h.2]

theorem substGValExpandPath_hasNoBorrowsOrBot (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) :
    ∀ {v : GVal}, v.hasNoBorrowsOrBotGen = true →
      (substGValExpandPath loanOf symOf θ v).hasNoBorrowsOrBot = true := by
  intro v h
  induction v with
  | lit l => cases l <;> rfl
  | unit | sym _ _ | loanMut _ _ => rfl
  | bot _ | ignored _ | symB _ _ | borrowMut _ _ | borrowShr _ _ | resBorrowMut _ _ =>
    simp [GVal.hasNoBorrowsOrBotGen] at h
  | loanShr _ _ ih => exact ih h
  | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [GVal.hasNoBorrowsOrBotGen, Bool.and_eq_true] at h
    simp [substGValExpandPath, LLBCSharp.Val.hasNoBorrowsOrBot, ih₀ h.1, ih₁ h.2]

/-- Collect left-to-right `.refMut` regions of a flat `Ty`. -/
def tyRefMutRegionsEF : LLBCSharp.Ty → List LLBC.RegionVar
  | .pair τ₀ τ₁ => tyRefMutRegionsEF τ₀ ++ tyRefMutRegionsEF τ₁
  | .refMut ρ _ => [ρ]
  | _ => []

/-- Collect left-to-right `.refMut` paths, regions, and inner types of a flat `Ty`. -/
def tyRefMutEntriesEF (path : List Bool) : LLBCSharp.Ty → List (List Bool × LLBC.RegionVar × LLBCSharp.Ty)
  | .pair τ₀ τ₁ =>
    tyRefMutEntriesEF (path ++ [false]) τ₀ ++ tyRefMutEntriesEF (path ++ [true]) τ₁
  | .refMut ρ τ_in => [(path, ρ, τ_in)]
  | _ => []

private theorem expandSymProjBorrowsVals_of_not_mem (loanOf : PathLoanFn) (σ : LLBCSharp.SymId)
    (c : LLBC.RegionVar) :
    ∀ path τ, c ∉ tyRefMutRegionsEF τ →
      expandSymProjBorrowsVals loanOf σ (some c) path τ = [] := by
  intro path τ hc
  induction τ generalizing path with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [tyRefMutRegionsEF, List.mem_append, not_or] at hc
    simp [expandSymProjBorrowsVals, ih₀ (path ++ [false]) hc.1, ih₁ (path ++ [true]) hc.2]
  | refMut ρ τ_in =>
    simp only [tyRefMutRegionsEF, List.mem_singleton] at hc
    dsimp only [expandSymProjBorrowsVals]
    have hne : (ρ == c) = false := beq_false_of_ne (Ne.symm hc)
    simp [hne]
  | _ => rfl

private theorem expandSymProjBorrowsVals_of_mem_nodup (loanOf : PathLoanFn) (σ : LLBCSharp.SymId)
    (c : LLBC.RegionVar) :
    ∀ path τ, flatTvarShapeOkExpandFanout τ = true → (tyRefMutRegionsEF τ).Nodup →
      c ∈ tyRefMutRegionsEF τ →
      ∃ p_hit τ_in, (p_hit, c, τ_in) ∈ tyRefMutEntriesEF path τ ∧
        expandSymProjBorrowsVals loanOf σ (some c) path τ =
          [.borrowMut (loanOf σ p_hit) (.ignored τ_in)] := by
  intro path τ hok hnd hc
  induction τ generalizing path with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [flatTvarShapeOkExpandFanout, Bool.and_eq_true] at hok
    simp only [tyRefMutRegionsEF, List.nodup_append, List.mem_append] at hnd hc
    rcases hc with hc0 | hc1
    · obtain ⟨p_hit, τ_in, hmem, hres⟩ := ih₀ (path ++ [false]) hok.1 hnd.1 hc0
      have hnot1 : c ∉ tyRefMutRegionsEF τ₁ := fun h => hnd.2.2 c hc0 c h rfl
      refine ⟨p_hit, τ_in, List.mem_append.mpr (Or.inl hmem), ?_⟩
      simp [expandSymProjBorrowsVals, hres, expandSymProjBorrowsVals_of_not_mem loanOf σ c _ _ hnot1]
    · obtain ⟨p_hit, τ_in, hmem, hres⟩ := ih₁ (path ++ [true]) hok.2 hnd.2.1 hc1
      have hnot0 : c ∉ tyRefMutRegionsEF τ₀ := fun h => hnd.2.2 c h c hc1 rfl
      refine ⟨p_hit, τ_in, List.mem_append.mpr (Or.inr hmem), ?_⟩
      simp [expandSymProjBorrowsVals, hres, expandSymProjBorrowsVals_of_not_mem loanOf σ c _ _ hnot0]
  | refMut ρ τ_in =>
    simp only [tyRefMutRegionsEF, List.mem_singleton] at hc
    subst hc
    dsimp only [flatTvarShapeOkExpandFanout] at hok
    dsimp only [expandSymProjBorrowsVals, tyRefMutEntriesEF]
    simp [hok]
  | _ => simp [tyRefMutRegionsEF] at hc

private theorem expandSymProjBorrowsVals_none_single (loanOf : PathLoanFn) (σ : LLBCSharp.SymId) :
    ∀ path τ c, flatTvarShapeOkExpandFanout τ = true → tyRefMutRegionsEF τ = [c] →
      ∃ p_hit τ_in, (p_hit, c, τ_in) ∈ tyRefMutEntriesEF path τ ∧
        expandSymProjBorrowsVals loanOf σ none path τ =
          [.borrowMut (loanOf σ p_hit) (.ignored τ_in)] := by
  intro path τ c hok hreg
  induction τ generalizing path with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [flatTvarShapeOkExpandFanout, Bool.and_eq_true] at hok
    simp only [tyRefMutRegionsEF] at hreg
    cases hr0 : tyRefMutRegionsEF τ₀ with
    | nil =>
      rw [hr0, List.nil_append] at hreg
      obtain ⟨p_hit, τ_in, hmem, hres⟩ := ih₁ (path ++ [true]) hok.2 hreg
      have hnil0 : expandSymProjBorrowsVals loanOf σ none (path ++ [false]) τ₀ = [] := by
        clear ih₀ ih₁ hreg hmem hres hok
        generalize path ++ [false] = p0
        induction τ₀ generalizing p0 with
        | pair a b iha ihb =>
          simp only [tyRefMutRegionsEF, List.append_eq_nil_iff] at hr0
          simp [expandSymProjBorrowsVals, iha hr0.1 _, ihb hr0.2 _]
        | refMut _ _ => simp [tyRefMutRegionsEF] at hr0
        | _ => rfl
      refine ⟨p_hit, τ_in, List.mem_append.mpr (Or.inr hmem), ?_⟩
      simp [expandSymProjBorrowsVals, hnil0, hres]
    | cons r₀ rs₀ =>
      rw [hr0, List.cons_append] at hreg
      injection hreg with hrc htail
      subst hrc
      obtain ⟨hrs0, hr1⟩ := List.append_eq_nil_iff.mp htail
      subst hrs0
      obtain ⟨p_hit, τ_in, hmem, hres⟩ := ih₀ (path ++ [false]) hok.1 hr0
      have hnil1 : expandSymProjBorrowsVals loanOf σ none (path ++ [true]) τ₁ = [] := by
        clear ih₀ ih₁ hr0 hmem hres hok htail
        generalize path ++ [true] = p1
        induction τ₁ generalizing p1 with
        | pair a b iha ihb =>
          simp only [tyRefMutRegionsEF, List.append_eq_nil_iff] at hr1
          dsimp only [expandSymProjBorrowsVals]
          simp only [List.append_eq_nil_iff]
          exact ⟨iha hr1.1 _, ihb hr1.2 _⟩
        | refMut _ _ => simp [tyRefMutRegionsEF] at hr1
        | _ => rfl
      refine ⟨p_hit, τ_in, List.mem_append.mpr (Or.inl hmem), ?_⟩
      simp [expandSymProjBorrowsVals, hres, hnil1]
  | refMut ρ τ_in =>
    simp only [tyRefMutRegionsEF, List.cons.injEq, and_true] at hreg
    subst hreg
    dsimp only [flatTvarShapeOkExpandFanout] at hok
    exact ⟨path, τ_in, List.mem_singleton.mpr rfl, by simp [expandSymProjBorrowsVals, hok]⟩
  | _ => simp [tyRefMutRegionsEF] at hreg

theorem flatTvarShapeOk_hasBorrows_false_imp_tyRefMutRegions_nil :
    ∀ {τ : LLBCSharp.Ty}, flatTvarShapeOkExpandFanout τ = true → τ.hasBorrows = false →
      tyRefMutRegionsEF τ = [] := by
  intro τ hok hb
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [flatTvarShapeOkExpandFanout, Bool.and_eq_true] at hok
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp [tyRefMutRegionsEF, ih₀ hok.1 hb.1, ih₁ hok.2 hb.2]
  | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hb
  | _ => rfl

/-- Computable `ToAbsITree` synthesis for `expandSymBVal` when `flatTvarShapeOkExpandFanout τc = true`. -/
def synthExpandSymBValToAbsITree {E : Effect} {R : Type} (loanOf : PathLoanFn) (symOf : PathSymFn)
    (aid : LLBCSharp.AbsId) (σ : LLBCSharp.SymId)
    (m_u : LLBCSharp.SemEnv E → ITree (LeanDev.ITree.BaseE ⊕ₑ E) LLBCSharp.DataVal) :
    List Bool → Nat → LLBCSharp.Ty → LLBCSharp.ContITree E R → LLBCSharp.ContITree E R
  | path, idx, .pair τ₀ τ₁, k =>
    let k₁ := synthExpandSymBValToAbsITree loanOf symOf aid σ
      (fun ρ => ITree.bind (m_u ρ) (fun | .pair _ dv_r => .ret dv_r | _ => ITree.ub))
      (path ++ [true]) (idx + (tyRefMutRegionsEF τ₀).length) τ₁ k
    synthExpandSymBValToAbsITree loanOf symOf aid σ
      (fun ρ => ITree.bind (m_u ρ) (fun | .pair dv_l _ => .ret dv_l | _ => ITree.ub))
      (path ++ [false]) idx τ₀ k₁
  | path, idx, .refMut _ τ_in, k =>
    LLBCSharp.synthesizeToAbsMutBorrowITree m_u (.sym (symOf σ path) τ_in) []
      (fanoutAbsId aid idx) k
  | _, _, _, k => k

def expandSymBValAbsList (loanOf : PathLoanFn) (aid : LLBCSharp.AbsId) (σ : LLBCSharp.SymId)
    (path : List Bool) (idx : Nat) : LLBCSharp.Ty → List LLBCSharp.RegionAbs
  | .pair τ₀ τ₁ =>
    expandSymBValAbsList loanOf aid σ (path ++ [false]) idx τ₀ ++
    expandSymBValAbsList loanOf aid σ (path ++ [true]) (idx + (tyRefMutRegionsEF τ₀).length) τ₁
  | .refMut ρ τ_in =>
    [{ absId := fanoutAbsId aid idx, regions := [ρ],
       vals := [.borrowMut (loanOf σ path) (.ignored τ_in)], projs := [] }]
  | _ => []

theorem expandSymBValAbsList_map_absId (loanOf : PathLoanFn) (aid : LLBCSharp.AbsId)
    (σ : LLBCSharp.SymId) :
    ∀ path idx τ, (expandSymBValAbsList loanOf aid σ path idx τ).map (·.absId) =
      (List.range (tyRefMutRegionsEF τ).length).map (fun j => fanoutAbsId aid (idx + j)) := by
  intro path idx τ
  induction τ generalizing path idx with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [expandSymBValAbsList, tyRefMutRegionsEF, List.map_append, List.length_append,
      List.range_add, List.map_map]
    rw [ih₀ (path ++ [false]) idx, ih₁ (path ++ [true]) (idx + (tyRefMutRegionsEF τ₀).length)]
    congr 1
    simp only [Function.comp_def]
    apply List.map_congr_left
    intro j _; rw [Nat.add_assoc]
  | refMut ρ τ_in =>
    simp [expandSymBValAbsList, tyRefMutRegionsEF, List.range_succ]
  | _ => simp [expandSymBValAbsList, tyRefMutRegionsEF]

theorem expandSymBVal_toAbsITree {E : Effect} {R : Type} (loanOf : PathLoanFn)
    (symOf : PathSymFn) (aid : LLBCSharp.AbsId) (σ : LLBCSharp.SymId) :
    ∀ (m_u : LLBCSharp.SemEnv E → ITree (LeanDev.ITree.BaseE ⊕ₑ E) LLBCSharp.DataVal)
      (path : List Bool) (idx : Nat) (τ : LLBCSharp.Ty) (k : LLBCSharp.ContITree E R),
      flatTvarShapeOkExpandFanout τ = true →
      τ.containsRegion LLBCSharp.staticRegion = false →
      LLBCSharp.ToAbsITree m_u (expandSymBVal loanOf symOf σ path τ)
        (expandSymBValAbsList loanOf aid σ path idx τ) k
        (synthExpandSymBValToAbsITree loanOf symOf aid σ m_u path idx τ k) := by
  intro m_u path idx τ k hok hns
  induction τ generalizing m_u path idx k with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [flatTvarShapeOkExpandFanout, Bool.and_eq_true] at hok
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hns
    dsimp only [expandSymBVal, expandSymBValAbsList, synthExpandSymBValToAbsITree]
    refine .pair (ih₀ _ (path ++ [false]) idx _ hok.1 hns.1)
      (ih₁ _ (path ++ [true]) (idx + (tyRefMutRegionsEF τ₀).length) k hok.2 hns.2) ?_
    intro x hx₀ hx₁
    rw [expandSymBValAbsList_map_absId, List.mem_map] at hx₀ hx₁
    obtain ⟨j₀, hj₀, rfl⟩ := hx₀
    obtain ⟨j₁, _, he⟩ := hx₁
    rw [List.mem_range] at hj₀
    have := (fanoutAbsId_inj he).2
    omega
  | refMut ρ τ_in =>
    dsimp only [flatTvarShapeOkExpandFanout] at hok
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hns
    have hρ_ns : [ρ].contains LLBCSharp.staticRegion = false := by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false]
      rw [beq_eq_false_iff_ne]
      exact fun heq => beq_eq_false_iff_ne.mp hns.1 heq
    dsimp only [expandSymBVal, expandSymBValAbsList, synthExpandSymBValToAbsITree]
    simp only [hok, ↓reduceIte]
    exact .mutBorrow (fanoutAbsId aid idx) [ρ] (by simp [LLBCSharp.Val.hasNoBorrowsOrBot])
      (.empty (by simp [LLBCSharp.Val.hasNoLoansOrBorrows])) (by simp) rfl rfl hρ_ns
  | bool =>
    simp only [expandSymBVal, expandSymBValAbsList, synthExpandSymBValToAbsITree,
      LLBCSharp.Ty.hasBorrows]
    cases path.isEmpty <;> exact .empty (by simp [LLBCSharp.Val.hasNoLoansOrBorrows])
  | int =>
    simp only [expandSymBVal, expandSymBValAbsList, synthExpandSymBValToAbsITree,
      LLBCSharp.Ty.hasBorrows]
    cases path.isEmpty <;> exact .empty (by simp [LLBCSharp.Val.hasNoLoansOrBorrows])
  | unit =>
    simp only [expandSymBVal, expandSymBValAbsList, synthExpandSymBValToAbsITree,
      LLBCSharp.Ty.hasBorrows]
    cases path.isEmpty <;> exact .empty (by simp [LLBCSharp.Val.hasNoLoansOrBorrows])
  | rawPtr _ =>
    simp only [expandSymBVal, expandSymBValAbsList, synthExpandSymBValToAbsITree,
      LLBCSharp.Ty.hasBorrows]
    cases path.isEmpty <;> exact .empty (by simp [LLBCSharp.Val.hasNoLoansOrBorrows])
  | ref ρ τ_in =>
    simp [flatTvarShapeOkExpandFanout, LLBCSharp.Ty.hasBorrows] at hok
  | sum τ₀ τ₁ =>
    have hb : (LLBCSharp.Ty.sum τ₀ τ₁).hasBorrows = false := by
      simpa [flatTvarShapeOkExpandFanout, Bool.not_eq_true'] using hok
    dsimp only [expandSymBVal, expandSymBValAbsList, synthExpandSymBValToAbsITree]
    rw [hb]
    cases path.isEmpty <;> exact .empty (by simp [LLBCSharp.Val.hasNoLoansOrBorrows])
  | unsafeCell τ₀ =>
    have hb : (LLBCSharp.Ty.unsafeCell τ₀).hasBorrows = false := by
      simpa [flatTvarShapeOkExpandFanout, Bool.not_eq_true'] using hok
    dsimp only [expandSymBVal, expandSymBValAbsList, synthExpandSymBValToAbsITree]
    rw [hb]
    cases path.isEmpty <;> exact .empty (by simp [LLBCSharp.Val.hasNoLoansOrBorrows])
  | adt s =>
    have hb : (LLBCSharp.Ty.adt s).hasBorrows = false := by
      simpa [flatTvarShapeOkExpandFanout, Bool.not_eq_true'] using hok
    dsimp only [expandSymBVal, expandSymBValAbsList, synthExpandSymBValToAbsITree]
    rw [hb]
    cases path.isEmpty <;> exact .empty (by simp [LLBCSharp.Val.hasNoLoansOrBorrows])

theorem expandSymBValAbsList_eq_zipIdx (loanOf : PathLoanFn)
    (σ : LLBCSharp.SymId) (aid : LLBCSharp.AbsId) :
    ∀ path idx τc, flatTvarShapeOkExpandFanout τc = true →
      expandSymBValAbsList loanOf aid σ path idx τc =
        ((tyRefMutEntriesEF path τc).zipIdx idx).map fun ((p_hit, c, τ_in), j) =>
          { absId := fanoutAbsId aid j, regions := [c],
            vals := [.borrowMut (loanOf σ p_hit) (.ignored τ_in)], projs := [] } := by
  intro path idx τc hok
  induction τc generalizing path idx with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [flatTvarShapeOkExpandFanout, Bool.and_eq_true] at hok
    dsimp only [expandSymBValAbsList, tyRefMutEntriesEF]
    rw [ih₀ (path ++ [false]) idx hok.1,
        ih₁ (path ++ [true]) (idx + (tyRefMutRegionsEF τ₀).length) hok.2]
    have hlen : (tyRefMutEntriesEF (path ++ [false]) τ₀).length = (tyRefMutRegionsEF τ₀).length := by
      clear ih₀ ih₁ hok
      generalize path ++ [false] = p0
      induction τ₀ generalizing p0 with
      | pair a b iha ihb => simp [tyRefMutEntriesEF, tyRefMutRegionsEF, iha, ihb]
      | refMut _ _ => rfl
      | _ => rfl
    rw [List.zipIdx_append, hlen, List.map_append]
  | refMut ρ τ_in => simp [expandSymBValAbsList, tyRefMutEntriesEF]
  | _ => simp [expandSymBValAbsList, tyRefMutEntriesEF]

theorem expandSymBValAbsList_eq_substGRegionAbs_of_fanout (loanOf : PathLoanFn)
    (symOf : PathSymFn) (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) (σ : LLBCSharp.SymId) (τ : GTy)
    (aid : LLBCSharp.AbsId) (r : LLBC.RegionVar)
    (hok : flatTvarShapeOkExpandFanout (substGTySym θ τ) = true)
    (hmap : mapRegion tps θ r = tyRefMutRegionsEF (substGTySym θ τ))
    (hnd : (tyRefMutRegionsEF (substGTySym θ τ)).Nodup)
    (hne : tyRefMutRegionsEF (substGTySym θ τ) ≠ []) :
    let A : GRegionAbs :=
      { absId := aid, regions := [r], isImplicit := true, projs := [.projBorrows σ τ [r]] }
    substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A =
      expandSymBValAbsList loanOf aid σ [] 0 (substGTySym θ τ) := by
  intro A
  rw [expandSymBValAbsList_eq_zipIdx loanOf σ aid [] 0 (substGTySym θ τ) hok]
  have hregs : A.fanoutRegions tps θ = tyRefMutRegionsEF (substGTySym θ τ) := by
    simp only [A, GRegionAbs.fanoutRegions, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      mapRegionDedup, hmap, eraseDups_eq_self_of_nodup hnd]
  have hAer : A.isErased tps θ = false := by
    simp only [A, GRegionAbs.isErased, List.flatMap_cons, List.flatMap_nil, List.append_nil, hmap]
    cases he : tyRefMutRegionsEF (substGTySym θ τ)
    · exact absurd he hne
    · rfl
  dsimp only [substGRegionAbsExpandFanout?]
  simp only [hAer, Bool.false_eq_true, ↓reduceIte, hregs]
  have hentries_regs : ∀ (p0 : List Bool) (τc : LLBCSharp.Ty),
      (tyRefMutEntriesEF p0 τc).map (fun e => e.2.1) = tyRefMutRegionsEF τc := by
    intro p0 τc
    induction τc generalizing p0 with
    | pair τ₀ τ₁ ih₀ ih₁ => simp [tyRefMutEntriesEF, tyRefMutRegionsEF, ih₀, ih₁]
    | refMut _ _ => rfl
    | _ => rfl
  cases hfan : A.isFannedOut
  · simp [A, GRegionAbs.isFannedOut] at hfan
  · have hzip_eq : (tyRefMutRegionsEF (substGTySym θ τ)).zipIdx =
        ((tyRefMutEntriesEF [] (substGTySym θ τ)).zipIdx 0).map (fun ((_, c, _), j) => (c, j)) := by
      rw [← hentries_regs [] (substGTySym θ τ)]
      generalize tyRefMutEntriesEF [] (substGTySym θ τ) = es
      generalize 0 = k₀
      induction es generalizing k₀ with
      | nil => rfl
      | cons e es ih => simp [List.zipIdx_cons, ih]
    simp only [↓reduceIte, hzip_eq, List.map_map]
    symm
    apply List.map_congr_left
    intro ⟨⟨p_hit, c, τ_in⟩, j⟩ hj
    have hmem_zip : ∀ {α : Type} {xs : List α} {k : Nat} {x : α} {idx : Nat},
        (x, idx) ∈ xs.zipIdx k → x ∈ xs := by
      intro α xs k x idx hm
      induction xs generalizing k with
      | nil => cases hm
      | cons y ys ih =>
        simp only [List.zipIdx_cons, List.mem_cons] at hm
        rcases hm with ⟨rfl, _⟩ | hm'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih hm')
    have hmem_e : (p_hit, c, τ_in) ∈ tyRefMutEntriesEF [] (substGTySym θ τ) := hmem_zip hj
    have hmem_r : c ∈ tyRefMutRegionsEF (substGTySym θ τ) := by
      rw [← hentries_regs [] (substGTySym θ τ), List.mem_map]
      exact ⟨(p_hit, c, τ_in), hmem_e, rfl⟩
    obtain ⟨p', τ_in', hmem', hvals_c⟩ :=
      expandSymProjBorrowsVals_of_mem_nodup loanOf σ c [] (substGTySym θ τ) hok hnd hmem_r
    have hsame : p' = p_hit ∧ τ_in' = τ_in := by
      have hidx_eq : ∀ (p0 : List Bool) (τc : LLBCSharp.Ty), (tyRefMutRegionsEF τc).Nodup →
          ∀ p₁ τ₁ p₂ τ₂, (p₁, c, τ₁) ∈ tyRefMutEntriesEF p0 τc →
            (p₂, c, τ₂) ∈ tyRefMutEntriesEF p0 τc → p₁ = p₂ ∧ τ₁ = τ₂ := by
        clear hmem_e hmem' hmem_r hj hvals_c hzip_eq hfan hregs hAer A hne hnd hmap hok
        intro p0 τc hndc p₁ τ₁ p₂ τ₂ hm₁ hm₂
        induction τc generalizing p0 with
        | pair a b iha ihb =>
          simp only [tyRefMutEntriesEF, List.mem_append] at hm₁ hm₂
          simp only [tyRefMutRegionsEF, List.nodup_append] at hndc
          rcases hm₁ with hm₁ | hm₁ <;> rcases hm₂ with hm₂ | hm₂
          · exact iha _ hndc.1 hm₁ hm₂
          · have hca : c ∈ tyRefMutRegionsEF a := by
              rw [← hentries_regs (p0 ++ [false]) a, List.mem_map]; exact ⟨_, hm₁, rfl⟩
            have hcb : c ∈ tyRefMutRegionsEF b := by
              rw [← hentries_regs (p0 ++ [true]) b, List.mem_map]; exact ⟨_, hm₂, rfl⟩
            exact False.elim (hndc.2.2 c hca c hcb rfl)
          · have hcb : c ∈ tyRefMutRegionsEF b := by
              rw [← hentries_regs (p0 ++ [true]) b, List.mem_map]; exact ⟨_, hm₁, rfl⟩
            have hca : c ∈ tyRefMutRegionsEF a := by
              rw [← hentries_regs (p0 ++ [false]) a, List.mem_map]; exact ⟨_, hm₂, rfl⟩
            exact False.elim (hndc.2.2 c hca c hcb rfl)
          · exact ihb _ hndc.2.1 hm₁ hm₂
        | refMut ρ τ_x =>
          simp only [tyRefMutEntriesEF, List.mem_singleton, Prod.mk.injEq] at hm₁ hm₂
          exact ⟨hm₁.1.trans hm₂.1.symm, hm₁.2.2.trans hm₂.2.2.symm⟩
        | _ => simp [tyRefMutEntriesEF] at hm₁
      exact hidx_eq [] (substGTySym θ τ) hnd p' τ_in' p_hit τ_in hmem' hmem_e
    rcases hsame with ⟨rfl, rfl⟩
    dsimp only [Function.comp_def, substGRegionAbsOneExpandPath, A, fanoutExtraValsExpandPath,
      fanoutMappedProjsExpandPath]
    simp [hmap, hmem_r, hvals_c, hok]

/-- Predicate selecting merge-free `StateRelGen` derivations. -/
def StateRelGen.noMergeExpandFanout {tps : List TyParamDecl} :
    ∀ {Ω_l Ω_r : GState}, StateRelGen tps Ω_l Ω_r → Prop
  | _, _, .refl _ => True
  | _, _, .trans h₀₁ h₁₂ => h₀₁.noMergeExpandFanout ∧ h₁₂.noMergeExpandFanout
  | _, _, .toSymbolic .. => True
  | _, _, .moveValue .. => True
  | _, _, .toAbs .. => True
  | _, _, .toAbsSymB .. => True
  | _, _, .substSymBAt .. => True
  | _, _, .substLoan .. => True
  | _, _, .reborrowMutBorrow .. => True
  | _, _, .mergeAbs .. => False
  | _, _, .mergeAbsWaits .. => False
  | _, _, .mergeParentChildWaits .. => False
  | _, _, .absPerm .. => True
  | _, _, .absPermProjs .. => True
  | _, _, .absClearValue .. => True
  | _, _, .absTaintNoPureShr .. => True
  | _, _, .dropStaticMut .. => False
  | _, _, .dropStaticLoanMut .. => False
  | _, _, .dropStaticShr .. => False
  | _, _, .dropStaticLoanShr .. => False
  | _, _, .clearStaticAbs .. => False
  | _, _, .introEmptyAbs .. => False

/-- Predicate selecting `ToAbsGen` derivations without `.symB` nodes. -/
def ToAbsGen.noSymBExpandFanout {tps : List TyParamDecl} :
    ∀ {v : GVal} {As : List GRegionAbs}, ToAbsGen tps v As → Prop
  | _, _, .empty _ => True
  | _, _, .plain .. => True
  | _, _, .sumLeft h | _, _, .sumRight h => h.noSymBExpandFanout
  | _, _, .pair h₀ h₁ _ => h₀.noSymBExpandFanout ∧ h₁.noSymBExpandFanout
  | _, _, .sharedBorrow .. | _, _, .mutLoan .. => True
  | _, _, .sharedLoan _ _ _ v_s _ => v_s.hasNoSymBNode = true
  | _, _, .mutBorrow (hinner := hinner) .. => hinner.noSymBExpandFanout
  | _, _, .symB .. => False

private theorem toAbsGen_noSymB_props {tps : List TyParamDecl} :
    ∀ {v : GVal} {As : List GRegionAbs} (h : ToAbsGen tps v As), h.noSymBExpandFanout →
      v.hasNoSymBNode = true ∧
      ∀ A ∈ As, A.projs = [] ∧ A.isImplicit = false ∧ A.isPipe = false ∧
        A.waitsOn = [] ∧ A.edgeOutIds = [] ∧ A.isFannedOut = false
  | v, _, .empty hplain, hn => by
    refine ⟨?_, fun A hA => by cases hA⟩
    clear hn
    induction v with
    | lit l => cases l <;> rfl
    | unit | bot _ | ignored _ | sym _ _ => rfl
    | symB _ _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | loanShr _ _ | resBorrowMut _ _ =>
      simp [GVal.hasNoLoansOrBorrows] at hplain
    | left _ _ ih | right _ _ ih => exact ih hplain
    | pair _ _ ih₀ ih₁ =>
      simp only [GVal.hasNoLoansOrBorrows, Bool.and_eq_true] at hplain
      simp [GVal.hasNoSymBNode, ih₀ hplain.1, ih₁ hplain.2]
  | _, _, .plain _ _ hp _, _ =>
    ⟨isPlain_imp_hasNoSymBNode hp, fun A hA => by
      simp only [List.mem_singleton] at hA; subst hA; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | _, _, .sumLeft h, hn => by
    obtain ⟨hv, hA⟩ := toAbsGen_noSymB_props h hn
    exact ⟨hv, hA⟩
  | _, _, .sumRight h, hn => by
    obtain ⟨hv, hA⟩ := toAbsGen_noSymB_props h hn
    exact ⟨hv, hA⟩
  | _, _, .pair h₀ h₁ _, hn => by
    obtain ⟨hv₀, hA₀⟩ := toAbsGen_noSymB_props h₀ hn.1
    obtain ⟨hv₁, hA₁⟩ := toAbsGen_noSymB_props h₁ hn.2
    refine ⟨by simp [GVal.hasNoSymBNode, hv₀, hv₁], fun A hA => ?_⟩
    rcases List.mem_append.mp hA with ha | ha
    · exact hA₀ A ha
    · exact hA₁ A ha
  | _, _, .sharedBorrow .., _ =>
    ⟨rfl, fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | _, _, .sharedLoan _ _ _ _ _, hn =>
    ⟨hn, fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | _, _, .mutLoan .., _ =>
    ⟨rfl, fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | _, _, .mutBorrow (As := As_in) (hinner := hinner) .., hn => by
    obtain ⟨hv_in, hA_in⟩ := toAbsGen_noSymB_props hinner hn
    refine ⟨hv_in, fun A hA => ?_⟩
    simp only [List.mem_singleton] at hA; subst hA
    have hp_nil : (As_in.flatMap GRegionAbs.projs) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro B hB; exact (hA_in B hB).1
    exact ⟨hp_nil, rfl, rfl, rfl, rfl, rfl⟩
  | _, _, .symB .., hn => by cases hn

private theorem expandSymBVal_hasNoLoansOrBorrows (loanOf : PathLoanFn) (symOf : PathSymFn)
    (σ : LLBCSharp.SymId) :
    ∀ (path : List Bool) (τ : LLBCSharp.Ty),
      τ.hasBorrows = false →
      (expandSymBVal loanOf symOf σ path τ).hasNoLoansOrBorrows = true := by
  intro path τ hb
  induction τ generalizing path with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp [expandSymBVal, LLBCSharp.Val.hasNoLoansOrBorrows, ih₀ _ hb.1, ih₁ _ hb.2]
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hb
  | bool | int | unit | rawPtr _ =>
    simp only [expandSymBVal, LLBCSharp.Ty.hasBorrows]
    cases path.isEmpty <;> rfl
  | sum _ _ | unsafeCell _ | adt _ =>
    simp only [expandSymBVal, hb, Bool.false_eq_true, ↓reduceIte]
    cases path.isEmpty <;> rfl

private theorem find?_append_eq_none_of_mem_left {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α) {m : α}, xs.find? p = some m → (xs ++ ys).find? p = some m
  | [], _, _, h => by cases h
  | x :: xs, ys, m, h => by
    simp only [List.find?_cons] at h
    rw [List.cons_append, List.find?_cons]
    cases hx : p x <;> simp only [hx] at h ⊢
    · exact find?_append_eq_none_of_mem_left p xs ys h
    · exact h

private theorem list_flatMap_congr_ef {α β : Type} {f g : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, list_flatMap_congr_ef (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem substGAbsListExpandFanoutAux_append_noPair (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta) :
    ∀ (xs ys : List GRegionAbs),
      (∀ B ∈ xs, ∀ A ∈ ys, isFanoutPipeMainPair B A = false) →
      (∀ A₁ ∈ ys, ∀ A₂ ∈ ys, isFanoutPipeMainPair A₁ A₂ = false) →
      substGAbsListExpandFanoutAux loanOf symOf tps θ metaList (xs ++ ys) =
        substGAbsListExpandFanoutAux loanOf symOf tps θ metaList xs ++
          ys.flatMap (substGRegionAbsExpandFanout? loanOf symOf tps θ metaList)
  | [], ys, _, hy => by
    rw [List.nil_append]
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      cases ys with
      | nil => simp [substGAbsListExpandFanoutAux]
      | cons b ys' =>
        have hfp : isFanoutPipeMainPair a b = false :=
          hy a List.mem_cons_self b (List.mem_cons_of_mem a List.mem_cons_self)
        have htail : ∀ A₁ ∈ b :: ys', ∀ A₂ ∈ b :: ys', isFanoutPipeMainPair A₁ A₂ = false :=
          fun A₁ h1 A₂ h2 => hy A₁ (List.mem_cons_of_mem a h1) A₂ (List.mem_cons_of_mem a h2)
        dsimp only [substGAbsListExpandFanoutAux]
        rw [hfp]; simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.nil_append]
        exact congrArg (_ ++ ·) (by simpa using ih (fun _ h => by cases h) htail)
  | [x], [], _, _ => by simp [substGAbsListExpandFanoutAux]
  | [x], a :: ys, hxy, hy => by
    have hfp : isFanoutPipeMainPair x a = false := hxy x List.mem_cons_self a List.mem_cons_self
    rw [List.singleton_append]
    dsimp only [substGAbsListExpandFanoutAux]
    rw [hfp]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub := substGAbsListExpandFanoutAux_append_noPair loanOf symOf tps θ metaList [] (a :: ys)
      (fun _ h => by cases h) hy
    rw [List.nil_append] at hsub
    rw [hsub]; rfl
  | x :: x' :: xs, ys, hxy, hy => by
    have hxy' : ∀ B ∈ x' :: xs, ∀ A ∈ ys, isFanoutPipeMainPair B A = false :=
      fun B hB A hA => hxy B (List.mem_cons_of_mem x hB) A hA
    have hxt : ∀ B ∈ xs, ∀ A ∈ ys, isFanoutPipeMainPair B A = false :=
      fun B hB A hA => hxy B (List.mem_cons_of_mem x (List.mem_cons_of_mem x' hB)) A hA
    rw [List.cons_append, List.cons_append]
    dsimp only [substGAbsListExpandFanoutAux]
    cases hp : isFanoutPipeMainPair x x'
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]
      exact congrArg (_ ++ ·) (substGAbsListExpandFanoutAux_append_noPair loanOf symOf tps θ metaList (x' :: xs) ys hxy' hy)
    · simp only [↓reduceIte, List.append_assoc]
      exact congrArg (_ ++ ·) (substGAbsListExpandFanoutAux_append_noPair loanOf symOf tps θ metaList xs ys hxt hy)

private theorem mapFanoutTargetIds_append_right_of_not_mem (meta1 meta2 : List FanoutMeta)
    (srcFanned : Bool) (srcRegs : List LLBC.RegionVar) (idx : Nat) (tid : LLBCSharp.AbsId)
    (hnot : ∀ m ∈ meta2, m.1 ≠ tid) :
    mapFanoutTargetIds (meta1 ++ meta2) srcFanned srcRegs idx tid =
      mapFanoutTargetIds meta1 srcFanned srcRegs idx tid := by
  dsimp only [mapFanoutTargetIds]
  cases hf : meta1.find? (fun m => m.1 == tid) with
  | some m =>
    rw [find?_append_eq_none_of_mem_left _ meta1 meta2 hf]
  | none =>
    have hf2 : meta2.find? (fun m => m.1 == tid) = none := by
      rw [List.find?_eq_none]
      intro m hm
      simp only [beq_iff_eq]
      exact hnot m hm
    simp only [List.find?_append, hf, hf2]
    rfl

theorem substGStateExpandFanout_pushAbsList (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {As : List GRegionAbs}
    (hnoSelf : ∀ A ∈ As, A.isPipe = false ∧ A.waitsOn = [] ∧ A.edgeOutIds = [])
    (hnoEdge : ∀ A ∈ As, ∀ B ∈ Ω.abs, A.absId ∉ B.waitsOn ∧ A.absId ∉ B.edgeOutIds) :
    substGStateExpandFanout loanOf symOf tps θ (Ω.pushAbsList As) =
      (substGStateExpandFanout loanOf symOf tps θ Ω).pushAbsList
        (As.flatMap (substGRegionAbsExpandFanout? loanOf symOf tps θ [])) := by
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateExpandFanout, GState.pushAbsList, LLBCSharp.State.pushAbsList]
    have hmeta_app : mkFanoutMeta tps θ (Ω.abs ++ As) =
        mkFanoutMeta tps θ Ω.abs ++ mkFanoutMeta tps θ As := by
      simp [mkFanoutMeta, List.filterMap_append]
    rw [hmeta_app]
    have hcross : ∀ B ∈ Ω.abs, ∀ A ∈ As, isFanoutPipeMainPair B A = false := by
      intro B hB A hA
      have hnot := (hnoEdge A hA B hB).2
      simp [isFanoutPipeMainPair, hnot]
    have hys : ∀ A₁ ∈ As, ∀ A₂ ∈ As, isFanoutPipeMainPair A₁ A₂ = false := by
      intro A₁ h1 A₂ _
      dsimp only [isFanoutPipeMainPair]
      simp [(hnoSelf A₁ h1).1]
    rw [substGAbsListExpandFanoutAux_append_noPair loanOf symOf tps θ _ Ω.abs As hcross hys]
    congr 1
    · have hmap_eq : ∀ (m2 : List FanoutMeta) (xs : List GRegionAbs),
          (∀ B ∈ xs, ∀ A ∈ As, A.absId ∉ B.waitsOn ∧ A.absId ∉ B.edgeOutIds) →
          (∀ m ∈ m2, ∃ A ∈ As, m.1 = A.absId) →
          substGAbsListExpandFanoutAux loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs ++ m2) xs =
            substGAbsListExpandFanoutAux loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) xs := by
        intro m2 xs hne hm2
        have hsub_eq : ∀ B ∈ xs,
            substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs ++ m2) B =
              substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) B := by
          intro B hB
          have hone_eq : ∀ idx regs cOpt,
              substGRegionAbsOneExpandPath loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs ++ m2) B idx regs cOpt =
                substGRegionAbsOneExpandPath loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) B idx regs cOpt := by
            intro idx regs cOpt
            dsimp only [substGRegionAbsOneExpandPath]
            congr 1
            · apply list_flatMap_congr_ef
              intro w hw
              apply mapFanoutTargetIds_append_right_of_not_mem
              intro m hm hmw
              obtain ⟨A, hA, hmA⟩ := hm2 m hm
              exact (hne B hB A hA).1 (hmA ▸ hmw ▸ hw)
            · congr 1
              apply list_flatMap_congr_ef
              intro e he
              apply mapFanoutTargetIds_append_right_of_not_mem
              intro m hm hme
              obtain ⟨A, hA, hmA⟩ := hm2 m hm
              exact (hne B hB A hA).2 (hmA ▸ hme ▸ he)
          dsimp only [substGRegionAbsExpandFanout?]
          cases B.isErased tps θ
          · cases B.isFannedOut
            · simp [hone_eq]
            · simp only [↓reduceIte]; apply List.map_congr_left; intro p _; exact hone_eq _ _ _
          · rfl
        have hlen_rec : ∀ (n : Nat) (xs : List GRegionAbs), xs.length ≤ n →
            (∀ B ∈ xs,
              substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs ++ m2) B =
                substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) B) →
            substGAbsListExpandFanoutAux loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs ++ m2) xs =
              substGAbsListExpandFanoutAux loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) xs := by
          intro n
          induction n with
          | zero =>
            intro xs hlen _
            cases xs with
            | nil => rfl
            | cons _ _ => simp at hlen
          | succ n ih =>
            intro xs hlen hsub
            match xs with
            | [] => rfl
            | [x] => exact hsub x List.mem_cons_self
            | x :: x' :: rest =>
              dsimp only [substGAbsListExpandFanoutAux]
              cases isFanoutPipeMainPair x x'
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hsub x List.mem_cons_self]
                exact congrArg (_ ++ ·) (ih (x' :: rest) (by simp at hlen; omega)
                  (fun B hB => hsub B (List.mem_cons_of_mem x hB)))
              · simp only [↓reduceIte]
                rw [hsub x' (List.mem_cons_of_mem x List.mem_cons_self), hsub x List.mem_cons_self]
                exact congrArg (_ ++ ·) (ih rest (by simp at hlen; omega)
                  (fun B hB => hsub B (List.mem_cons_of_mem x (List.mem_cons_of_mem x' hB))))
        exact hlen_rec xs.length xs (Nat.le_refl _) hsub_eq
      apply hmap_eq
      · intro B hB A hA; exact hnoEdge A hA B hB
      · intro m hm
        simp only [mkFanoutMeta, List.mem_filterMap] at hm
        obtain ⟨A, hA, hfa⟩ := hm
        by_cases her : A.isErased tps θ
        · simp [her] at hfa
        · simp only [her, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfa
          exact ⟨A, hA, hfa ▸ rfl⟩
    · apply list_flatMap_congr_ef
      intro A hA
      obtain ⟨_, hwait, hedge⟩ := hnoSelf A hA
      have hone_nil : ∀ idx regs cOpt,
          substGRegionAbsOneExpandPath loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs ++ mkFanoutMeta tps θ As) A idx regs cOpt =
            substGRegionAbsOneExpandPath loanOf symOf tps θ [] A idx regs cOpt := by
        intro idx regs cOpt
        dsimp only [substGRegionAbsOneExpandPath]
        simp [hwait, hedge]
      dsimp only [substGRegionAbsExpandFanout?]
      cases A.isErased tps θ
      · cases A.isFannedOut
        · simp [hone_nil]
        · simp only [↓reduceIte]; apply List.map_congr_left; intro p _; exact hone_nil _ _ _
      · rfl

def ToAbsGen.allNotErased (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {v : GVal} {As : List GRegionAbs}, ToAbsGen tps v As → Prop
  | _, _, .empty _ => True
  | _, _, .plain absId regs _ _ =>
    ({ absId := absId, regions := regs } : GRegionAbs).isErased tps θ = false
  | _, _, .sumLeft h | _, _, .sumRight h => h.allNotErased tps θ
  | _, _, .pair h₀ h₁ _ => h₀.allNotErased tps θ ∧ h₁.allNotErased tps θ
  | _, _, .sharedBorrow absId regs _ _ _
  | _, _, .sharedLoan absId regs _ _ _
  | _, _, .mutLoan absId regs _ _ _ =>
    ({ absId := absId, regions := regs } : GRegionAbs).isErased tps θ = false
  | _, _, .mutBorrow absId regs _ hinner _ _ _ _ =>
    ({ absId := absId, regions := regs } : GRegionAbs).isErased tps θ = false ∧
    hinner.allNotErased tps θ
  | _, _, .symB absId regs .. =>
    ({ absId := absId, regions := regs, isImplicit := true } : GRegionAbs).isErased tps θ = false

private theorem toAbsGen_allNotErased_imp {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {v : GVal} {As : List GRegionAbs} (h : ToAbsGen tps v As),
      h.allNotErased tps θ → ∀ A ∈ As, A.isErased tps θ = false
  | _, _, .empty _, _, _, hA => by cases hA
  | _, _, .plain .., hne, A, hA => by
    simp only [List.mem_singleton] at hA; subst hA
    exact hne
  | _, _, .sumLeft h, hne, A, hA => toAbsGen_allNotErased_imp h hne A hA
  | _, _, .sumRight h, hne, A, hA => toAbsGen_allNotErased_imp h hne A hA
  | _, _, .pair h₀ h₁ _, hne, A, hA => by
    rcases List.mem_append.mp hA with ha | ha
    · exact toAbsGen_allNotErased_imp h₀ hne.1 A ha
    · exact toAbsGen_allNotErased_imp h₁ hne.2 A ha
  | _, _, .sharedBorrow .., hne, A, hA
  | _, _, .sharedLoan .., hne, A, hA
  | _, _, .mutLoan .., hne, A, hA => by
    simp only [List.mem_singleton] at hA; subst hA
    exact hne
  | _, _, .mutBorrow .., hne, A, hA => by
    simp only [List.mem_singleton] at hA; subst hA
    exact hne.1
  | _, _, .symB .., hne, A, hA => by
    simp only [List.mem_singleton] at hA; subst hA
    exact hne

def synthToAbsGenITreeNoSymBEF {E : Effect} {R : Type}
    (loanOf : PathLoanFn) (symOf : PathSymFn) (tps : List TyParamDecl) (θ : TySubst)
    (m_u : LLBCSharp.SemEnv E → ITree (LeanDev.ITree.BaseE ⊕ₑ E) LLBCSharp.DataVal) :
    {v : GVal} → {As : List GRegionAbs} → ToAbsGen tps v As →
      LLBCSharp.ContITree E R → LLBCSharp.ContITree E R
  | _, _, .empty _, k => k
  | _, _, .plain absId .., k => fun ρ => k (ρ.setBack (fanoutAbsId absId 0) (fun _ => .ret []))
  | _, _, .sumLeft h, k =>
    synthToAbsGenITreeNoSymBEF loanOf symOf tps θ
      (fun ρ => ITree.bind (m_u ρ) (fun | .inl dv' => .ret dv' | _ => ITree.ub)) h k
  | _, _, .sumRight h, k =>
    synthToAbsGenITreeNoSymBEF loanOf symOf tps θ
      (fun ρ => ITree.bind (m_u ρ) (fun | .inr dv' => .ret dv' | _ => ITree.ub)) h k
  | _, _, .pair h₀ h₁ _, k =>
    let k_r := synthToAbsGenITreeNoSymBEF loanOf symOf tps θ
      (fun ρ => ITree.bind (m_u ρ) (fun | .pair _ dv_r => .ret dv_r | _ => ITree.ub)) h₁ k
    synthToAbsGenITreeNoSymBEF loanOf symOf tps θ
      (fun ρ => ITree.bind (m_u ρ) (fun | .pair dv_l _ => .ret dv_l | _ => ITree.ub)) h₀ k_r
  | _, _, .sharedBorrow absId .., k =>
    fun ρ => k (ρ.setBack (fanoutAbsId absId 0) (fun _ => .ret []))
  | _, _, .sharedLoan absId _ _ v_s _, k =>
    LLBCSharp.synthesizeToAbsSharedLoanITree m_u (substGValExpandPath loanOf symOf θ v_s)
      (fanoutAbsId absId 0) k
  | _, _, .mutLoan absId .., k =>
    fun ρ => k (ρ.setBack (fanoutAbsId absId 0) (fun _ => .ret []))
  | _, _, .mutBorrow (v := v_in) (As := As_in) (absId := absId) .., k =>
    LLBCSharp.synthesizeToAbsMutBorrowITree m_u (substGValExpandPath loanOf symOf θ v_in)
      (As_in.flatMap (substGRegionAbsExpandFanout? loanOf symOf tps θ []))
      (fanoutAbsId absId 0) k
  | _, _, .symB .., k => k

private theorem flatMap_vals_of_noSymB_allNotErased (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) :
    ∀ (As : List GRegionAbs),
      (∀ B ∈ As, B.projs = [] ∧ B.isFannedOut = false ∧ B.isErased tps θ = false) →
      (As.flatMap (substGRegionAbsExpandFanout? loanOf symOf tps θ [])).flatMap LLBCSharp.RegionAbs.vals =
        (As.flatMap GRegionAbs.vals).map (substGValExpandPath loanOf symOf θ)
  | [], _ => rfl
  | B :: Bs, h => by
    have hB := h B List.mem_cons_self
    have hBs : ∀ C ∈ Bs, C.projs = [] ∧ C.isFannedOut = false ∧ C.isErased tps θ = false :=
      fun C hC => h C (List.mem_cons_of_mem B hC)
    have hsub : substGRegionAbsExpandFanout? loanOf symOf tps θ [] B =
        [{ absId := fanoutAbsId B.absId 0, regions := B.fanoutRegions tps θ,
           vals := B.vals.map (substGValExpandPath loanOf symOf θ), projs := [],
           waitsOn := B.waitsOn.flatMap (mapFanoutTargetIds [] B.isFannedOut B.regions 0),
           edgeOutTys := (B.edgeOutIds.flatMap (mapFanoutTargetIds [] B.isFannedOut B.regions 0)).map (·, []),
           noPureShr := B.noPureShr }] := by
      simp [substGRegionAbsExpandFanout?, hB.2.2, hB.2.1, substGRegionAbsOneExpandPath,
        fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath, hB.1]
    simp only [List.flatMap_cons, hsub, List.cons_append, List.nil_append, List.map_append]
    exact congrArg (_ ++ ·) (flatMap_vals_of_noSymB_allNotErased loanOf symOf tps θ Bs hBs)

private theorem flatMap_projs_of_noSymB_allNotErased (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) :
    ∀ (As : List GRegionAbs),
      (∀ B ∈ As, B.projs = [] ∧ B.isFannedOut = false ∧ B.isErased tps θ = false) →
      (As.flatMap (substGRegionAbsExpandFanout? loanOf symOf tps θ [])).flatMap LLBCSharp.RegionAbs.projs = []
  | [], _ => rfl
  | B :: Bs, h => by
    have hB := h B List.mem_cons_self
    have hBs : ∀ C ∈ Bs, C.projs = [] ∧ C.isFannedOut = false ∧ C.isErased tps θ = false :=
      fun C hC => h C (List.mem_cons_of_mem B hC)
    have hsub : substGRegionAbsExpandFanout? loanOf symOf tps θ [] B =
        [{ absId := fanoutAbsId B.absId 0, regions := B.fanoutRegions tps θ,
           vals := B.vals.map (substGValExpandPath loanOf symOf θ), projs := [],
           waitsOn := B.waitsOn.flatMap (mapFanoutTargetIds [] B.isFannedOut B.regions 0),
           edgeOutTys := (B.edgeOutIds.flatMap (mapFanoutTargetIds [] B.isFannedOut B.regions 0)).map (·, []),
           noPureShr := B.noPureShr }] := by
      simp [substGRegionAbsExpandFanout?, hB.2.2, hB.2.1, substGRegionAbsOneExpandPath,
        fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath, hB.1]
    simp only [List.flatMap_cons, hsub, List.cons_append, List.nil_append]
    exact flatMap_projs_of_noSymB_allNotErased loanOf symOf tps θ Bs hBs

theorem toAbsGen_toITree_noSymB_ef {E : Effect} {R : Type}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ (m_u : LLBCSharp.SemEnv E → ITree (LeanDev.ITree.BaseE ⊕ₑ E) LLBCSharp.DataVal)
      {v : GVal} {As : List GRegionAbs} (h : ToAbsGen tps v As),
      h.noSymBExpandFanout →
      h.allNotErased tps θ →
      ∀ (k : LLBCSharp.ContITree E R),
        LLBCSharp.ToAbsITree m_u (substGValExpandPath loanOf symOf θ v)
          (As.flatMap (substGRegionAbsExpandFanout? loanOf symOf tps θ [])) k
          (synthToAbsGenITreeNoSymBEF loanOf symOf tps θ m_u h k) := by
  intro m_u v As h hn hner k
  induction h generalizing m_u k with
  | empty hplain =>
    rename_i v₀
    simp only [List.flatMap_nil]
    dsimp only [synthToAbsGenITreeNoSymBEF]
    exact .empty (substGValExpandPath_hasNoLoansOrBorrows loanOf symOf θ hplain)
  | plain absId regs hplain hnoStaticReg =>
    rename_i v_p
    have hner0 : ({ absId := absId, regions := regs, vals := [v_p] } : GRegionAbs).isErased tps θ = false := hner
    have hfan0 : ({ absId := absId, regions := regs, vals := [v_p] } : GRegionAbs).isFannedOut = false := rfl
    have hsub : ([{ absId := absId, regions := regs, vals := [v_p] }] : List GRegionAbs).flatMap
        (substGRegionAbsExpandFanout? loanOf symOf tps θ []) =
        [{ absId := fanoutAbsId absId 0, regions := (regs.flatMap (mapRegionDedup tps θ)).eraseDups,
           vals := [substGValExpandPath loanOf symOf θ v_p] }] := by
      simp [substGRegionAbsExpandFanout?, hner0, hfan0, substGRegionAbsOneExpandPath,
        GRegionAbs.fanoutRegions, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
    rw [hsub]
    exact .plain (fanoutAbsId absId 0) ((regs.flatMap (mapRegionDedup tps θ)).eraseDups)
      (substGValExpandPath_isPlainVal_of_isPlain loanOf symOf hval hplain)
      (fanoutRegions_containsStatic_false (A := { absId := absId, regions := regs })
        (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | sumLeft _ ih =>
    exact .sumLeft (ih _ hn hner k)
  | sumRight _ ih =>
    exact .sumRight (ih _ hn hner k)
  | pair h₀ h₁ hdisj ih₀ ih₁ =>
    rename_i v₀ v₁ As₀ As₁
    rw [List.flatMap_append]
    refine .pair (ih₀ _ hn.1 hner.1 _) (ih₁ _ hn.2 hner.2 k) ?_
    intro id hid0 hid1
    simp only [List.mem_map, List.mem_flatMap] at hid0 hid1
    obtain ⟨A₀, ⟨B₀, hB₀, hA₀⟩, rfl⟩ := hid0
    obtain ⟨A₁, ⟨B₁, hB₁, hA₁⟩, heq⟩ := hid1
    have hp0 := (toAbsGen_noSymB_props h₀ hn.1).2 B₀ hB₀
    have hp1 := (toAbsGen_noSymB_props h₁ hn.2).2 B₁ hB₁
    have he0 : B₀.isErased tps θ = false := toAbsGen_allNotErased_imp h₀ hner.1 B₀ hB₀
    have he1 : B₁.isErased tps θ = false := toAbsGen_allNotErased_imp h₁ hner.2 B₁ hB₁
    dsimp only [substGRegionAbsExpandFanout?] at hA₀ hA₁
    simp only [he0, hp0.2.2.2.2.2, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hA₀
    simp only [he1, hp1.2.2.2.2.2, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hA₁
    subst hA₀; subst hA₁
    have hbid : B₀.absId = B₁.absId := (fanoutAbsId_inj heq.symm).1
    exact hdisj B₀.absId (List.mem_map.mpr ⟨B₀, hB₀, rfl⟩) (hbid ▸ List.mem_map.mpr ⟨B₁, hB₁, rfl⟩)
  | sharedBorrow absId regs ℓ τ hnoStaticReg =>
    have hner0 : ({ absId := absId, regions := regs, vals := [.borrowShr ℓ τ] } : GRegionAbs).isErased tps θ = false := hner
    have hfan0 : ({ absId := absId, regions := regs, vals := [.borrowShr ℓ τ] } : GRegionAbs).isFannedOut = false := rfl
    have hsub : ([{ absId := absId, regions := regs, vals := [.borrowShr ℓ τ] }] : List GRegionAbs).flatMap
        (substGRegionAbsExpandFanout? loanOf symOf tps θ []) =
        [{ absId := fanoutAbsId absId 0, regions := (regs.flatMap (mapRegionDedup tps θ)).eraseDups,
           vals := [.borrowShr ℓ (substGTySym θ τ)] }] := by
      simp [substGRegionAbsExpandFanout?, hner0, hfan0, substGRegionAbsOneExpandPath,
        GRegionAbs.fanoutRegions, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath,
        substGValExpandPath]
    rw [hsub]
    exact .sharedBorrow (fanoutAbsId absId 0) ((regs.flatMap (mapRegionDedup tps θ)).eraseDups) ℓ (substGTySym θ τ)
      (fanoutRegions_containsStatic_false (A := { absId := absId, regions := regs })
        (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | sharedLoan absId regs ℓ v_s hnoStaticReg =>
    have hner0 : ({ absId := absId, regions := regs, vals := [.loanShr ℓ v_s] } : GRegionAbs).isErased tps θ = false := hner
    have hfan0 : ({ absId := absId, regions := regs, vals := [.loanShr ℓ v_s] } : GRegionAbs).isFannedOut = false := rfl
    have hsub : ([{ absId := absId, regions := regs, vals := [.loanShr ℓ v_s] }] : List GRegionAbs).flatMap
        (substGRegionAbsExpandFanout? loanOf symOf tps θ []) =
        [{ absId := fanoutAbsId absId 0, regions := (regs.flatMap (mapRegionDedup tps θ)).eraseDups,
           vals := [.loanShr ℓ (substGValExpandPath loanOf symOf θ v_s)] }] := by
      simp [substGRegionAbsExpandFanout?, hner0, hfan0, substGRegionAbsOneExpandPath,
        GRegionAbs.fanoutRegions, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath,
        substGValExpandPath]
    rw [hsub]
    exact .sharedLoan (fanoutAbsId absId 0) ((regs.flatMap (mapRegionDedup tps θ)).eraseDups) ℓ
      (substGValExpandPath loanOf symOf θ v_s)
      (fanoutRegions_containsStatic_false (A := { absId := absId, regions := regs })
        (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | mutLoan absId regs ℓ τ hnoStaticReg =>
    have hner0 : ({ absId := absId, regions := regs, vals := [.loanMut ℓ τ] } : GRegionAbs).isErased tps θ = false := hner
    have hfan0 : ({ absId := absId, regions := regs, vals := [.loanMut ℓ τ] } : GRegionAbs).isFannedOut = false := rfl
    have hsub : ([{ absId := absId, regions := regs, vals := [.loanMut ℓ τ] }] : List GRegionAbs).flatMap
        (substGRegionAbsExpandFanout? loanOf symOf tps θ []) =
        [{ absId := fanoutAbsId absId 0, regions := (regs.flatMap (mapRegionDedup tps θ)).eraseDups,
           vals := [.loanMut ℓ (substGTySym θ τ)] }] := by
      simp [substGRegionAbsExpandFanout?, hner0, hfan0, substGRegionAbsOneExpandPath,
        GRegionAbs.fanoutRegions, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath,
        substGValExpandPath]
    rw [hsub]
    exact .mutLoan (fanoutAbsId absId 0) ((regs.flatMap (mapRegionDedup tps θ)).eraseDups) ℓ (substGTySym θ τ)
      (fanoutRegions_containsStatic_false (A := { absId := absId, regions := regs })
        (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | mutBorrow absId regs hnb hinner hnotMem hsize hty hnoStaticReg ih =>
    rename_i ℓ v_in As_in τ
    let vs0 := GVal.borrowMut ℓ (GVal.ignored τ) :: As_in.flatMap GRegionAbs.vals
    let ps0 := As_in.flatMap GRegionAbs.projs
    have hner0 : ({ absId := absId, regions := regs, vals := vs0, projs := ps0 } : GRegionAbs).isErased tps θ = false := hner.1
    have hprops := toAbsGen_noSymB_props hinner hn
    have hner_all : ∀ B ∈ As_in, B.projs = [] ∧ B.isFannedOut = false ∧ B.isErased tps θ = false := by
      intro B hB
      have hpB := hprops.2 B hB
      exact ⟨hpB.1, hpB.2.2.2.2.2, toAbsGen_allNotErased_imp hinner hner.2 B hB⟩
    have hvals_eq := flatMap_vals_of_noSymB_allNotErased loanOf symOf tps θ As_in hner_all
    have hprojs_eq := flatMap_projs_of_noSymB_allNotErased loanOf symOf tps θ As_in hner_all
    have hprojs_nil : ps0 = [] := by
      dsimp only [ps0]
      rw [List.flatMap_eq_nil_iff]; intro B hB; exact (hprops.2 B hB).1
    let As_in_c := As_in.flatMap (substGRegionAbsExpandFanout? loanOf symOf tps θ [])
    have hsub : ([{ absId := absId, regions := regs, vals := vs0, projs := ps0 }] : List GRegionAbs).flatMap
          (substGRegionAbsExpandFanout? loanOf symOf tps θ []) =
        [{ absId := fanoutAbsId absId 0, regions := (regs.flatMap (mapRegionDedup tps θ)).eraseDups,
           vals := .borrowMut ℓ (.ignored (substGTySym θ τ)) :: As_in_c.flatMap LLBCSharp.RegionAbs.vals,
           projs := As_in_c.flatMap LLBCSharp.RegionAbs.projs }] := by
      have hfan0 : ({ absId := absId, regions := regs, vals := vs0, projs := ps0 } : GRegionAbs).isFannedOut = false := rfl
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, substGRegionAbsExpandFanout?]
      rw [hner0, hfan0]
      simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_inj,
        substGRegionAbsOneExpandPath, GRegionAbs.fanoutRegions, hprojs_nil,
        fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath, vs0, List.map_cons,
        substGValExpandPath, List.flatMap_nil, List.filterMap_nil, List.map_nil,
        beq_self_eq_true]
      rw [hvals_eq, hprojs_eq]; simp
    rw [hsub]
    have hnotMem_c : fanoutAbsId absId 0 ∉ As_in_c.map LLBCSharp.RegionAbs.absId := by
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨Bc, hBc, hbid⟩ := hm
      rw [List.mem_flatMap] at hBc
      obtain ⟨B, hB, hBc_mem⟩ := hBc
      obtain ⟨_, _, hBid⟩ := mem_substGRegionAbsExpandFanout?_absId loanOf symOf hBc_mem
      have heq := (fanoutAbsId_inj (hBid.symm.trans hbid)).1
      exact hnotMem (heq ▸ List.mem_map.mpr ⟨B, hB, rfl⟩)
    have hty_c : (substGValExpandPath loanOf symOf θ v_in).ty = substGTySym θ τ := by
      rw [substGValExpandPath_ty_of_hasNoBorrowsOrBotGen loanOf symOf θ hnb, hty]
    have hsz_c : (substGValExpandPath loanOf symOf θ v_in).sizeof = (substGTySym θ τ).sizeof := by
      rw [substGValExpandPath_sizeof, hty]
    have hnb_c := substGValExpandPath_hasNoBorrowsOrBot loanOf symOf θ hnb
    have hinner_c := (ih m_u hn hner.2 k).toToAbs
    exact .mutBorrow (fanoutAbsId absId 0) ((regs.flatMap (mapRegionDedup tps θ)).eraseDups) hnb_c hinner_c hnotMem_c hsz_c hty_c
      (fanoutRegions_containsStatic_false (A := { absId := absId, regions := regs })
        (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | symB => exact False.elim hn

theorem list_perm_flatMap_ef {α β : Type} (f : α → List β) :
    ∀ {xs ys : List α}, xs.Perm ys → (xs.flatMap f).Perm (ys.flatMap f)
  | _, _, .nil => .nil
  | x :: _, _, .cons _ h => .append (.refl (f x)) (list_perm_flatMap_ef f h)
  | x :: y :: _, _, .swap _ _ _ => by
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact .append List.perm_append_comm (.refl _)
  | _, _, .trans h₁ h₂ => .trans (list_perm_flatMap_ef f h₁) (list_perm_flatMap_ef f h₂)

private theorem find?_implicitRegion_eq_id_ef {tps : List TyParamDecl}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {tp : TyParamDecl} (htp : tp ∈ tps) {r : LLBC.RegionVar}
    (hr : tp.implicitRegion = some r) :
    ∀ {tp' : TyParamDecl}, tps.find? (fun x => x.implicitRegion == some r) = some tp' → tp'.id = tp.id := by
  intro tp' hfind
  have hmem' : tp' ∈ tps := List.mem_of_find?_eq_some hfind
  have heq' : tp'.implicitRegion = some r := by
    have h1 := List.find?_some (p := fun (x : TyParamDecl) => x.implicitRegion == some r) hfind
    exact beq_iff_eq.mp h1
  if hne : tp'.id = tp.id then exact hne
  else exact False.elim (himp_uniq tp htp tp' hmem' hne (by simp [hr]) (heq'.trans hr.symm))

private theorem llbcTy_toSymbolicTy_allRegions_eq_ef :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).allRegions = τ.allRegions
  | .bool | .int | .unit | .rawPtr _ => rfl
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions,
      llbcTy_toSymbolicTy_allRegions_eq_ef τ₀, llbcTy_toSymbolicTy_allRegions_eq_ef τ₁]
  | .ref ρ τ | .refMut ρ τ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions,
      llbcTy_toSymbolicTy_allRegions_eq_ef τ]
  | .unsafeCell τ => llbcTy_toSymbolicTy_allRegions_eq_ef τ
  | .adt (.mk _ _ _ _ _ rs _) => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions,
      LLBC.AdtSpec.allRegions]

mutual
private theorem mapRegion_eq_nil_of_mem_allRegionsGen_ef {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ {τ : GTy} {r : LLBC.RegionVar},
      r ∈ τ.allRegionsGen tps → (substGTySym θ τ).allRegions = [] → mapRegion tps θ r = []
  | .bool, _, hm, _ | .int, _, hm, _ | .unit, _, hm, _ | .rawPtr _, _, hm, _ => by
    simp [GTy.allRegionsGen] at hm
  | .pair τ₀ τ₁, r, hm, h0 => by
    simp only [GTy.allRegionsGen, List.mem_append] at hm
    simp only [substGTySym_pair, LLBCSharp.Ty.allRegions, List.append_eq_nil_iff] at h0
    rcases hm with hm | hm
    · exact mapRegion_eq_nil_of_mem_allRegionsGen_ef himp_uniq hm h0.1
    · exact mapRegion_eq_nil_of_mem_allRegionsGen_ef himp_uniq hm h0.2
  | .sum τ₀ τ₁, r, hm, h0 => by
    simp only [GTy.allRegionsGen, List.mem_append] at hm
    simp only [substGTySym_sum, LLBCSharp.Ty.allRegions, List.append_eq_nil_iff] at h0
    rcases hm with hm | hm
    · exact mapRegion_eq_nil_of_mem_allRegionsGen_ef himp_uniq hm h0.1
    · exact mapRegion_eq_nil_of_mem_allRegionsGen_ef himp_uniq hm h0.2
  | .ref ρ τ₀, r, hm, h0 => by
    simp [substGTySym, LLBCSharp.toSymbolicTy, substGTy, LLBCSharp.Ty.allRegions] at h0
  | .refMut ρ τ₀, r, hm, h0 => by
    simp [substGTySym, LLBCSharp.toSymbolicTy, substGTy, LLBCSharp.Ty.allRegions] at h0
  | .unsafeCell τ₀, r, hm, h0 => by
    simp only [GTy.allRegionsGen] at hm
    simp only [substGTySym_unsafeCell, LLBCSharp.Ty.allRegions] at h0
    exact mapRegion_eq_nil_of_mem_allRegionsGen_ef himp_uniq hm h0
  | .adt (.mk nm args szm1 m fr se sy cp rs bms), r, hm, h0 => by
    simp only [GAdtSpec.allRegionsGen, GTy.allRegionsGen, List.mem_append] at hm
    have h0' : rs = [] ∧ (substGTyList θ args).allRegions = [] := by
      simpa [substGTySym, LLBCSharp.toSymbolicTy, substGTy, substGAdtSpec,
        LLBCSharp.Ty.allRegions, LLBC.AdtSpec.allRegions] using h0
    rcases hm with hmr | hma
    · rw [h0'.1] at hmr; cases hmr
    · exact mapRegion_eq_nil_of_mem_allRegionsGenList_ef himp_uniq hma h0'.2
  | .tvar α, r, hm, h0 => by
    dsimp only [GTy.allRegionsGen] at hm
    cases hf : tps.find? (·.id == α) with
    | none => simp [hf] at hm
    | some tp =>
      rw [hf] at hm
      have htp_mem : tp ∈ tps := List.mem_of_find?_eq_some hf
      have htp_id : tp.id = α := by
        have h1 := List.find?_some (p := fun (x : TyParamDecl) => x.id == α) hf
        exact beq_iff_eq.mp h1
      cases hnb : tp.noBorrows
      · simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hm
        cases himp : tp.implicitRegion with
        | none => simp [himp] at hm
        | some r_tp =>
          rw [himp, List.mem_singleton] at hm; subst hm
          dsimp only [mapRegion]
          cases hf2 : tps.find? (fun x => x.implicitRegion == some r) with
          | none =>
            have hc : (tp.implicitRegion == some r) = true := beq_iff_eq.mpr himp
            exfalso
            have := List.find?_eq_none.mp hf2 tp htp_mem
            simp [hc] at this
          | some tp' =>
            have hid' := find?_implicitRegion_eq_id_ef himp_uniq htp_mem himp hf2
            dsimp only; rw [hid', htp_id]
            exact h0
      · simp [hnb] at hm

private theorem mapRegion_eq_nil_of_mem_allRegionsGenList_ef {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ {args : GTyList} {r : LLBC.RegionVar},
      r ∈ args.allRegionsGen tps → (substGTyList θ args).allRegions = [] → mapRegion tps θ r = []
  | .nil, _, hm, _ => by simp [GTyList.allRegionsGen] at hm
  | .cons τ τs, r, hm, h0 => by
    simp only [GTyList.allRegionsGen, List.mem_append] at hm
    simp only [substGTyList, LLBC.TyList.allRegions, List.append_eq_nil_iff,
      ← llbcTy_toSymbolicTy_allRegions_eq_ef] at h0
    rcases hm with hm | hm
    · exact mapRegion_eq_nil_of_mem_allRegionsGen_ef himp_uniq hm h0.1
    · exact mapRegion_eq_nil_of_mem_allRegionsGenList_ef himp_uniq hm h0.2
end

private theorem mem_of_lookup_poly_ef {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {xs : List (α × β)}, xs.lookup k = some v → (k, v) ∈ xs
  | [], h => by cases h
  | (a, b) :: rest, h => by
    simp only [List.lookup_cons] at h
    by_cases hk : k = a
    · subst hk; simp only [beq_self_eq_true, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    · have hne : (k == a) = false := beq_false_of_ne hk
      rw [hne] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_poly_ef h)

private theorem assocSet_mem_self_ef {α β : Type} [BEq α] [LawfulBEq α] (k : α) (v : β) :
    ∀ (xs : List (α × β)), (k, v) ∈ assocSet k v xs
  | [] => List.mem_cons_self
  | (k', v') :: rest => by
    dsimp only [assocSet]
    by_cases hk : k' = k
    · subst hk; simp
    · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      exact Or.inr (assocSet_mem_self_ef k v rest)

private theorem assocSet_mem_of_lookup_ne_ef {α β : Type} [BEq α] [LawfulBEq α]
    (k : α) (w : β) {k' : α} {v' : β} (hne : k' ≠ k) :
    ∀ {xs : List (α × β)}, xs.lookup k' = some v' → (k', v') ∈ assocSet k w xs
  | [], h => by cases h
  | (a, b) :: rest, h => by
    simp only [List.lookup_cons] at h
    dsimp only [assocSet]
    by_cases ha : a = k
    · have hka : (k' == a) = false := beq_false_of_ne (ha ▸ hne)
      have ha_beq : (a == k) = true := beq_iff_eq.mpr ha
      simp only [ha_beq, ↓reduceIte, List.mem_cons]
      change (match k' == a with | true => some b | false => List.lookup k' rest) = some v' at h
      rw [hka] at h
      exact Or.inr (mem_of_lookup_poly_ef h)
    · simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      by_cases hk' : k' = a
      · subst hk'
        simp only [beq_self_eq_true, Option.some.injEq] at h
        subst h; exact Or.inl rfl
      · have hak' : (k' == a) = false := beq_false_of_ne hk'
        rw [hak'] at h
        exact Or.inr (assocSet_mem_of_lookup_ne_ef k w hne h)

private theorem gState_updateHole?_insideAbs_false_abs {Ω Ω' : GState} {h : GHole} {v : GVal}
    (hna : h.insideAbs = false) (hupd : Ω.updateHole? h v = some Ω') : Ω'.abs = Ω.abs := by
  cases h with
  | inVar id vh =>
    simp only [GState.updateHole?, Option.bind_eq_some_iff] at hupd
    rcases hupd with ⟨v₀, _, hrest⟩
    simp only [Option.map_eq_some_iff] at hrest
    rcases hrest with ⟨_, _, rfl⟩
    rfl
  | inAbs _ _ _ => simp [GHole.insideAbs] at hna
  | _ => simp [GState.updateHole?] at hupd

theorem state_substSymB_toSymbolic_ef (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {Ω_l : GState} {h : GHole} {σ_new σ_old : LLBCSharp.SymId} {τ : GTy}
    (her : ErasedAbsEmptyVals tps θ Ω_l)
    (hlook : Ω_l.lookupHole? h = some (.symB σ_old τ))
    (hnotInAbs : h.insideAbs = false)
    (hunique : (Ω_l.updateHole? h (.bot τ)).map (·.hasNoEnvOrValsSym σ_old) = some true)
    (hprojsTy : ∀ A ∈ Ω_l.abs, ∀ p ∈ A.projs, p.containsSym σ_old = true →
      A.isImplicit = true ∧ p.ty = τ ∧ ∀ r ∈ p.regions, r ∈ τ.allRegionsGen tps)
    (hbor : (substGTySym θ τ).hasBorrows = false)
    (hreg0 : (substGTySym θ τ).allRegions = [])
    (hnpair : match substGTySym θ τ with | .pair _ _ => False | _ => True) :
    let τc := substGTySym θ τ
    let Ω_c := substGStateExpandFanout loanOf symOf tps θ Ω_l
    substGStateExpandFanout loanOf symOf tps θ (Ω_l.substSymB σ_new σ_old) =
      (Ω_c.update (substGHoleFanout h) (.sym σ_new τc)).getD Ω_c := by
  intro τc Ω_c
  have hclean := lookupHole?_some_isRootedClean_ef hlook
  cases h with
  | inAbs _ _ _ => simp [GHole.insideAbs] at hnotInAbs
  | hole | pairL _ _ | pairR _ _ | sumLeft _ _ | sumRight _ _ | borrowMut _ _ | loanShr _ _ =>
    simp [GState.lookupHole?] at hlook
  | inVar id vh =>
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    rcases hlook with ⟨v₀, hid, hvh⟩
    have hlook_bot : ∃ Ω_b, Ω_l.updateHole? (.inVar id vh) (.bot τ) = some Ω_b ∧
        Ω_b.hasNoEnvOrValsSym σ_old = true := by
      simp only [Option.map_eq_some_iff] at hunique
      rcases hunique with ⟨Ω_b, hupd_b, hno_b⟩
      exact ⟨Ω_b, hupd_b, hno_b⟩
    rcases hlook_bot with ⟨Ω_b, hupd_b, hno_b⟩
    simp only [GState.updateHole?, hid, Option.bind_some, Option.map_eq_some_iff] at hupd_b
    rcases hupd_b with ⟨v₀', hv₀', rfl⟩
    have hno_env_all : ∀ k' v', k' ≠ id → Ω_l.env.lookup k' = some v' → v'.containsSym σ_old = false := by
      intro k' v' hne hk'
      simp only [GState.hasNoEnvOrValsSym, GState.setIdent, Bool.and_eq_true, List.all_eq_true] at hno_b
      have hm' : (k', v') ∈ assocSet id v₀' Ω_l.env := assocSet_mem_of_lookup_ne_ef id v₀' hne hk'
      simpa [Bool.not_eq_true'] using hno_b.1 (k', v') hm'
    have hno_vals_all : ∀ B ∈ Ω_l.abs, ∀ v' ∈ B.vals, v'.containsSym σ_old = false := by
      intro B hB v' hv'
      simp only [GState.hasNoEnvOrValsSym, GState.setIdent, Bool.and_eq_true, List.all_eq_true] at hno_b
      simpa [Bool.not_eq_true'] using hno_b.2 B hB v' hv'
    have hbot_vh : v₀'.containsSym σ_old = false := by
      simp only [GState.hasNoEnvOrValsSym, GState.setIdent, Bool.and_eq_true, List.all_eq_true] at hno_b
      simpa [Bool.not_eq_true'] using hno_b.1 (id, v₀') (assocSet_mem_self_ef id v₀' Ω_l.env)
    have hval_sb : ∀ (u : GVal), u.containsSym σ_old = false →
        substGValExpandPath loanOf symOf θ (u.substSymB σ_new σ_old) =
          substGValExpandPath loanOf symOf θ u := by
      intro u hu
      induction u with
      | lit _ | unit | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ | sym _ _ => rfl
      | symB σ' τ' =>
        dsimp only [GVal.containsSym] at hu
        cases hcmp : σ' == σ_old
        · simp [GVal.substSymB, hcmp]
        · have heq : σ' = σ_old := beq_iff_eq.mp hcmp
          subst heq
          simp at hu
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        simp [GVal.substSymB, substGValExpandPath, ih hu]
      | pair _ _ ih₀ ih₁ =>
        simp only [GVal.containsSym, Bool.or_eq_false_iff] at hu
        simp [GVal.substSymB, substGValExpandPath, ih₀ hu.1, ih₁ hu.2]
    have hupd_id : ∃ v₀_new, GHole.updateVal? v₀ vh (.symB σ_new τ) = some v₀_new ∧
        v₀_new = v₀.substSymB σ_new σ_old := by
      clear hno_env_all hno_vals_all hno_b hid hprojsTy hbor hreg0 hnpair hnotInAbs hunique her
      induction vh generalizing v₀ v₀' with
      | hole =>
        simp only [GHole.lookupVal?, Option.some.injEq] at hvh; subst hvh
        simp [GHole.updateVal?, GVal.substSymB]
      | pairL vh' _ ih =>
        cases v₀ with
        | pair a b =>
          simp only [GHole.updateVal?, Option.map_eq_some_iff] at hv₀'
          rcases hv₀' with ⟨a', ha', rfl⟩
          simp only [GVal.containsSym, Bool.or_eq_false_iff] at hbot_vh
          obtain ⟨a_new, ha_new, heqa_new⟩ := ih hclean (v₀ := a) (v₀' := a') hvh ha' hbot_vh.1
          have hb_eq : b = b.substSymB σ_new σ_old := by
            have hnb := hbot_vh.2
            clear ih hvh ha' ha_new heqa_new hbot_vh a a' a_new
            induction b with
            | lit _ | unit | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ | sym _ _ => rfl
            | symB σ' _ =>
              dsimp only [GVal.containsSym] at hnb
              cases hcmp : σ' == σ_old
              · simp [GVal.substSymB, hcmp]
              · have heq : σ' = σ_old := beq_iff_eq.mp hcmp
                subst heq; simp at hnb
            | left v τ₁ ih => exact congrArg (fun x => GVal.left x τ₁) (ih hnb)
            | right τ₀ v ih => exact congrArg (GVal.right τ₀) (ih hnb)
            | borrowMut ℓ v ih => exact congrArg (GVal.borrowMut ℓ) (ih hnb)
            | loanShr ℓ v ih => exact congrArg (GVal.loanShr ℓ) (ih hnb)
            | pair _ _ ih₀ ih₁ =>
              simp only [GVal.containsSym, Bool.or_eq_false_iff] at hnb
              dsimp only [GVal.substSymB]
              have h0 := ih₀ hnb.1; have h1 := ih₁ hnb.2
              rw [← h0, ← h1]
          exact ⟨.pair a_new b, by simp [GHole.updateVal?, ha_new], by simp [GVal.substSymB, ← hb_eq, heqa_new]⟩
        | _ => cases hvh
      | pairR _ vh' ih =>
        cases v₀ with
        | pair a b =>
          simp only [GHole.updateVal?, Option.map_eq_some_iff] at hv₀'
          rcases hv₀' with ⟨b', hb', rfl⟩
          simp only [GVal.containsSym, Bool.or_eq_false_iff] at hbot_vh
          obtain ⟨b_new, hb_new, heqb_new⟩ := ih hclean (v₀ := b) (v₀' := b') hvh hb' hbot_vh.2
          have ha_eq : a = a.substSymB σ_new σ_old := by
            have hna := hbot_vh.1
            clear ih hvh hb' hb_new heqb_new hbot_vh b b' b_new
            induction a with
            | lit _ | unit | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ | sym _ _ => rfl
            | symB σ' _ =>
              dsimp only [GVal.containsSym] at hna
              cases hcmp : σ' == σ_old
              · simp [GVal.substSymB, hcmp]
              · have heq : σ' = σ_old := beq_iff_eq.mp hcmp
                subst heq; simp at hna
            | left v τ₁ ih => exact congrArg (fun x => GVal.left x τ₁) (ih hna)
            | right τ₀ v ih => exact congrArg (GVal.right τ₀) (ih hna)
            | borrowMut ℓ v ih => exact congrArg (GVal.borrowMut ℓ) (ih hna)
            | loanShr ℓ v ih => exact congrArg (GVal.loanShr ℓ) (ih hna)
            | pair _ _ ih₀ ih₁ =>
              simp only [GVal.containsSym, Bool.or_eq_false_iff] at hna
              dsimp only [GVal.substSymB]
              have h0 := ih₀ hna.1; have h1 := ih₁ hna.2
              rw [← h0, ← h1]
          exact ⟨.pair a b_new, by simp [GHole.updateVal?, hb_new], by simp [GVal.substSymB, ← ha_eq, heqb_new]⟩
        | _ => cases hvh
      | sumLeft vh' _ ih =>
        cases v₀ with
        | left a c =>
          simp only [GHole.updateVal?, Option.map_eq_some_iff] at hv₀'
          rcases hv₀' with ⟨a', ha', rfl⟩
          obtain ⟨a_new, ha_new, heqa_new⟩ := ih hclean (v₀ := a) (v₀' := a') hvh ha' hbot_vh
          exact ⟨.left a_new c, by simp [GHole.updateVal?, ha_new], by simp [GVal.substSymB, heqa_new]⟩
        | _ => cases hvh
      | sumRight _ vh' ih =>
        cases v₀ with
        | right c b =>
          simp only [GHole.updateVal?, Option.map_eq_some_iff] at hv₀'
          rcases hv₀' with ⟨b', hb', rfl⟩
          obtain ⟨b_new, hb_new, heqb_new⟩ := ih hclean (v₀ := b) (v₀' := b') hvh hb' hbot_vh
          exact ⟨.right c b_new, by simp [GHole.updateVal?, hb_new], by simp [GVal.substSymB, heqb_new]⟩
        | _ => cases hvh
      | borrowMut _ vh' ih =>
        cases v₀ with
        | borrowMut ℓ a =>
          simp only [GHole.updateVal?, Option.map_eq_some_iff] at hv₀'
          rcases hv₀' with ⟨a', ha', rfl⟩
          obtain ⟨a_new, ha_new, heqa_new⟩ := ih hclean (v₀ := a) (v₀' := a') hvh ha' hbot_vh
          exact ⟨.borrowMut ℓ a_new, by simp [GHole.updateVal?, ha_new], by simp [GVal.substSymB, heqa_new]⟩
        | _ => cases hvh
      | loanShr _ vh' ih =>
        cases v₀ with
        | loanShr ℓ a =>
          simp only [GHole.updateVal?, Option.map_eq_some_iff] at hv₀'
          rcases hv₀' with ⟨a', ha', rfl⟩
          obtain ⟨a_new, ha_new, heqa_new⟩ := ih hclean (v₀ := a) (v₀' := a') hvh ha' hbot_vh
          exact ⟨.loanShr ℓ a_new, by simp [GHole.updateVal?, ha_new], by simp [GVal.substSymB, heqa_new]⟩
        | _ => cases hvh
      | inVar _ _ | inAbs _ _ _ => simp [GHole.lookupVal?] at hvh
    rcases hupd_id with ⟨v₀_new, hv₀_new, hsb_eq⟩
    have hupd_c : Ω_c.update (substGHoleFanout (.inVar id vh)) (.sym σ_new τc) =
        some ((substGStateExpandFanout loanOf symOf tps θ Ω_l).set id
          (substGValExpandPath loanOf symOf θ v₀_new)) := by
      have hupd_g : Ω_l.updateHole? (.inVar id vh) (.symB σ_new τ) =
          some (Ω_l.setIdent id v₀_new) := by
        simp [GState.updateHole?, hid, hv₀_new]
      have hres := substGStateExpandFanout_updateHole? loanOf symOf tps θ her
        (GHole.uniqueAbsIn_of_insideAbs_false Ω_l hnotInAbs) hupd_g
      have hset := substGStateExpandFanout_setIdent loanOf symOf tps θ Ω_l id v₀_new
      have hexp_new : substGValExpandPath loanOf symOf θ (.symB σ_new τ) = .sym σ_new τc := by
        dsimp only [substGValExpandPath, τc]
        cases hc : substGTySym θ τ with
        | pair _ _ => rw [hc] at hnpair; exact False.elim hnpair
        | ref _ _ | refMut _ _ => simp [hc, LLBCSharp.Ty.hasBorrows] at hbor
        | bool | int | unit | rawPtr _ => rfl
        | sum _ _ | unsafeCell _ | adt _ =>
          have hb' : (substGTySym θ τ).hasBorrows = false := hbor
          rw [hc] at hb'; simp [expandSymBVal, hb']
      rw [hexp_new, hset] at hres
      exact hres
    rw [hupd_c]; dsimp only [Option.getD]
    have hprojs_none : ∀ B ∈ Ω_l.abs, ∀ p ∈ B.projs, p.containsSym σ_old = true →
        p.regions.flatMap (mapRegion tps θ) = [] := by
      intro B hB p hp hcs
      obtain ⟨_, _, hregs⟩ := hprojsTy B hB p hp hcs
      rw [List.flatMap_eq_nil_iff]
      intro r hr
      exact mapRegion_eq_nil_of_mem_allRegionsGen_ef himp_uniq (hregs r hr) hreg0
    apply LLBCSharp.State.ext
    · intro k'
      rw [substGStateExpandFanout_lookupIdent?, LLBCSharp.State.set_apply]
      dsimp only [GState.substSymB, GState.lookupIdent?]
      rw [lookup_map_snd_ef (GVal.substSymB σ_new σ_old) k' Ω_l.env]
      by_cases hk : k' = id
      · subst hk
        dsimp only [GState.lookupIdent?] at hid
        simp [hid, hsb_eq]
      · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte, substGStateExpandFanout_lookupIdent?,
          GState.lookupIdent?]
        cases hlk : Ω_l.env.lookup k' with
        | none => rfl
        | some v' => simp only [Option.map_some]; exact congrArg some (hval_sb v' (hno_env_all k' v' hk hlk))
    · dsimp only [substGStateExpandFanout, GState.substSymB, Ω_c, LLBCSharp.State.set]
      let f : GRegionAbs → GRegionAbs := GRegionAbs.substSymB σ_new σ_old
      have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
          (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
          (f B).fanoutCount tps θ = B.fanoutCount tps θ := by
        intro _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      rw [show Ω_l.abs.map (GRegionAbs.substSymB σ_new σ_old) = Ω_l.abs.map f from rfl,
        mkFanoutMeta_map_eq_self_ef tps θ f hmeta Ω_l.abs]
      rw [show substGAbsListExpandFanoutAux loanOf symOf tps θ (mkFanoutMeta tps θ Ω_l.abs) Ω_l.abs =
          (substGAbsListExpandFanoutAux loanOf symOf tps θ (mkFanoutMeta tps θ Ω_l.abs) Ω_l.abs).map _root_.id from
        (List.map_id _).symm]
      apply substGAbsListExpandFanoutAux_map loanOf symOf tps θ (mkFanoutMeta tps θ Ω_l.abs) f _root_.id Ω_l.abs
      · intro B hB
        rw [List.map_id]
        dsimp only [substGRegionAbsExpandFanout?]
        have hEr : (f B).isErased tps θ = B.isErased tps θ := rfl
        have hFan : (f B).isFannedOut = B.isFannedOut := rfl
        have hReg : (f B).fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
        rw [hEr]
        by_cases her : B.isErased tps θ
        · simp [her]
        · have herf : B.isErased tps θ = false := Bool.eq_false_iff.mpr her
          simp only [herf, Bool.false_eq_true, ↓reduceIte]
          have hvals : (B.vals.map (GVal.substSymB σ_new σ_old)).map (substGValExpandPath loanOf symOf θ) =
              B.vals.map (substGValExpandPath loanOf symOf θ) := by
            rw [List.map_map]
            apply List.map_congr_left
            intro v' hv'
            exact hval_sb v' (hno_vals_all B hB v' hv')
          have hextra : ∀ cOpt,
              fanoutExtraValsExpandPath loanOf tps θ cOpt (B.projs.map (GAbsProj.substSymB σ_new σ_old)) =
                fanoutExtraValsExpandPath loanOf tps θ cOpt B.projs := by
            intro cOpt
            dsimp only [fanoutExtraValsExpandPath]
            rw [List.flatMap_map]
            apply list_flatMap_congr_ef
            intro p hp
            by_cases hcs : p.containsSym σ_old = true
            · have hR_nil := hprojs_none B hB p hp hcs
              cases p with
              | projLoans σ' τ' R =>
                dsimp only [GAbsProj.regions] at hR_nil
                cases cOpt <;> simp [GAbsProj.substSymB, hR_nil]
              | projBorrows σ' τ' R =>
                dsimp only [GAbsProj.regions] at hR_nil
                cases cOpt <;> simp [GAbsProj.substSymB, hR_nil]
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                simp [GAbsProj.containsSym] at hcs
            · cases p with
              | projLoans σ' τ' R =>
                simp only [GAbsProj.containsSym, beq_iff_eq] at hcs
                have hne : (σ' == σ_old) = false := beq_false_of_ne (Ne.symm hcs)
                simp [GAbsProj.substSymB, hne]
              | projBorrows σ' τ' R =>
                simp only [GAbsProj.containsSym, beq_iff_eq] at hcs
                have hne : (σ' == σ_old) = false := beq_false_of_ne (Ne.symm hcs)
                simp [GAbsProj.substSymB, hne]
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
          have hprojs : ∀ cOpt,
              fanoutMappedProjsExpandPath tps θ cOpt (B.projs.map (GAbsProj.substSymB σ_new σ_old)) =
                fanoutMappedProjsExpandPath tps θ cOpt B.projs := by
            have hfm : ∀ (f₁ f₂ : GAbsProj → Option LLBCSharp.AbsProj) (xs : List GAbsProj),
                (∀ q ∈ xs, f₁ q = f₂ q) → xs.filterMap f₁ = xs.filterMap f₂ := by
              intro f₁ f₂ xs hfg
              induction xs with
              | nil => rfl
              | cons q qs ihqs =>
                simp only [List.filterMap_cons]
                rw [hfg q List.mem_cons_self, ihqs (fun y hy => hfg y (List.mem_cons_of_mem _ hy))]
            intro cOpt
            cases cOpt with
            | none =>
              dsimp only [fanoutMappedProjsExpandPath]
              rw [List.filterMap_map]
              apply hfm
              intro p hp
              dsimp only [Function.comp_def]
              by_cases hcs : p.containsSym σ_old = true
              · have hR_nil := hprojs_none B hB p hp hcs
                cases p with
                | projLoans σ' τ' R =>
                  dsimp only [GAbsProj.regions] at hR_nil
                  have hR_nil' : ((R.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty = true := by
                    rw [flatMap_mapRegionDedup_eraseDups_isEmpty, hR_nil]; rfl
                  simp [GAbsProj.substSymB, substGAbsProjDedup?, hR_nil']
                | projBorrows σ' τ' R =>
                  dsimp only [GAbsProj.regions] at hR_nil
                  have hR_nil' : ((R.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty = true := by
                    rw [flatMap_mapRegionDedup_eraseDups_isEmpty, hR_nil]; rfl
                  simp [GAbsProj.substSymB, substGAbsProjDedup?, hR_nil']
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                  simp [GAbsProj.containsSym] at hcs
              · cases p with
                | projLoans σ' τ' R =>
                  simp only [GAbsProj.containsSym, beq_iff_eq] at hcs
                  have hne : (σ' == σ_old) = false := beq_false_of_ne (Ne.symm hcs)
                  simp [GAbsProj.substSymB, hne]
                | projBorrows σ' τ' R =>
                  simp only [GAbsProj.containsSym, beq_iff_eq] at hcs
                  have hne : (σ' == σ_old) = false := beq_false_of_ne (Ne.symm hcs)
                  simp [GAbsProj.substSymB, hne]
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
            | some c =>
              dsimp only [fanoutMappedProjsExpandPath]
              rw [List.filterMap_map]
              apply hfm
              intro p hp
              dsimp only [Function.comp_def]
              by_cases hcs : p.containsSym σ_old = true
              · have hR_nil := hprojs_none B hB p hp hcs
                cases p with
                | projLoans σ' τ' R =>
                  dsimp only [GAbsProj.regions] at hR_nil
                  simp [GAbsProj.substSymB, substGAbsProjAt?, hR_nil]
                | projBorrows σ' τ' R =>
                  dsimp only [GAbsProj.regions] at hR_nil
                  simp [GAbsProj.substSymB, substGAbsProjAt?, hR_nil]
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                  simp [GAbsProj.containsSym] at hcs
              · cases p with
                | projLoans σ' τ' R =>
                  simp only [GAbsProj.containsSym, beq_iff_eq] at hcs
                  have hne : (σ' == σ_old) = false := beq_false_of_ne (Ne.symm hcs)
                  simp [GAbsProj.substSymB, hne]
                | projBorrows σ' τ' R =>
                  simp only [GAbsProj.containsSym, beq_iff_eq] at hcs
                  have hne : (σ' == σ_old) = false := beq_false_of_ne (Ne.symm hcs)
                  simp [GAbsProj.substSymB, hne]
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
          have hfa : (f B).absId = B.absId := rfl
          have hfw : (f B).waitsOn = B.waitsOn := rfl
          have hfe : (f B).edgeOutIds = B.edgeOutIds := rfl
          have hfr : (f B).regions = B.regions := rfl
          have hfn : (f B).noPureShr = B.noPureShr := rfl
          have hfv : (f B).vals = B.vals.map (GVal.substSymB σ_new σ_old) := rfl
          have hfp : (f B).projs = B.projs.map (GAbsProj.substSymB σ_new σ_old) := rfl
          rw [hFan, hReg]
          cases B.isFannedOut
          · simp only [Bool.false_eq_true, ↓reduceIte, substGRegionAbsOneExpandPath]
            rw [hfa, hfw, hfe, hfr, hfn, hFan, hfv, hfp, hvals, hextra, hprojs]
          · simp only [↓reduceIte]
            apply List.map_congr_left
            intro p _
            dsimp only [substGRegionAbsOneExpandPath]
            rw [hfa, hfw, hfe, hfr, hfn, hFan, hfv, hfp, hvals, hextra, hprojs]
      · intro B₁ _ B₂ _; dsimp only [f]; rfl

theorem zipIdx_nodup_of_map_snd_ef :
    ∀ {xs : List (LLBC.RegionVar × Nat)}, (xs.map Prod.snd).Nodup → xs.Nodup
  | [], _ => .nil
  | _ :: _, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map_of_mem hm), zipIdx_nodup_of_map_snd_ef h.2⟩

private theorem zipIdx_find?_eq_some_ef (aid : LLBCSharp.AbsId) :
    ∀ (k0 : Nat) (xs : List LLBC.RegionVar) (q : LLBC.RegionVar × Nat),
      (xs.zipIdx k0).Nodup → q ∈ xs.zipIdx k0 →
      (xs.zipIdx k0).find? (fun z => fanoutAbsId aid z.2 == fanoutAbsId aid q.2) = some q
  | _, [], _, _, hm => by cases hm
  | k0, x :: xs, q, hnz, hmq => by
    simp only [List.zipIdx_cons, List.mem_cons, List.nodup_cons, List.find?_cons] at hnz hmq ⊢
    rcases hmq with rfl | hmq'
    · simp
    · have hne : (fanoutAbsId aid k0 == fanoutAbsId aid q.2) = false := by
        have hlt : k0 ≠ q.2 := by
          intro he
          have hge : ∀ (k1 : Nat) (ys : List LLBC.RegionVar) z, z ∈ ys.zipIdx k1 → k1 ≤ z.2 := by
            intro k1 ys z hz
            induction ys generalizing k1 with
            | nil => cases hz
            | cons y ys ihy =>
              simp only [List.zipIdx_cons, List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact Nat.le_refl k1
              · exact Nat.le_of_succ_le (ihy (k1 + 1) hz')
          have := hge (k0 + 1) xs q hmq'
          omega
        exact beq_false_of_ne (fun he => hlt (fanoutAbsId_inj he).2)
      simp [hne, zipIdx_find?_eq_some_ef aid (k0 + 1) xs q hnz.2 hmq']

theorem substGStateExpandFanout_updateAbsProjs_of_not_erased (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {A : GRegionAbs} {projs' : List GAbsProj}
    (hA : Ω.lookupAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (hner : A.isErased tps θ = false) :
    substGStateExpandFanout loanOf symOf tps θ (Ω.updateAbsProjs A.absId projs') =
      if A.isFannedOut then
        (A.fanoutRegions tps θ).zipIdx.foldl
          (fun S (c, idx) =>
            (S.updateAbsVals (fanoutAbsId A.absId idx)
              ((if idx == 0 then A.vals.map (substGValExpandPath loanOf symOf θ) else []) ++
                fanoutExtraValsExpandPath loanOf tps θ (some c) projs')).updateAbsProjs
              (fanoutAbsId A.absId idx) (fanoutMappedProjsExpandPath tps θ (some c) projs'))
          (substGStateExpandFanout loanOf symOf tps θ Ω)
      else
        ((substGStateExpandFanout loanOf symOf tps θ Ω).updateAbsVals (fanoutAbsId A.absId 0)
          (A.vals.map (substGValExpandPath loanOf symOf θ) ++
            fanoutExtraValsExpandPath loanOf tps θ none projs')).updateAbsProjs
          (fanoutAbsId A.absId 0) (fanoutMappedProjsExpandPath tps θ none projs') := by
  let f : GRegionAbs → GRegionAbs := fun B => if B.absId == A.absId then { B with projs := projs' } else B
  have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧
      (f B).isFannedOut = B.isFannedOut ∧ (f B).regions = B.regions ∧
      (f B).isErased tps θ = B.isErased tps θ ∧ (f B).fanoutCount tps θ = B.fanoutCount tps θ := by
    intro B; dsimp only [f]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hfold : ∀ (ps : List (LLBC.RegionVar × Nat)) (S : LLBCSharp.State),
      (ps.map Prod.snd).Nodup →
      ps.foldl (fun S (c, idx) =>
        (S.updateAbsVals (fanoutAbsId A.absId idx)
          ((if idx == 0 then A.vals.map (substGValExpandPath loanOf symOf θ) else []) ++
            fanoutExtraValsExpandPath loanOf tps θ (some c) projs')).updateAbsProjs
          (fanoutAbsId A.absId idx) (fanoutMappedProjsExpandPath tps θ (some c) projs')) S =
      { S with abs := S.abs.map (fun Bc =>
          match ps.find? (fun p => fanoutAbsId A.absId p.2 == Bc.absId) with
          | some (c, idx) =>
            { Bc with
              vals := (if idx == 0 then A.vals.map (substGValExpandPath loanOf symOf θ) else []) ++
                fanoutExtraValsExpandPath loanOf tps θ (some c) projs',
              projs := fanoutMappedProjsExpandPath tps θ (some c) projs' }
          | none => Bc) } := by
    intro ps
    induction ps with
    | nil => intro S _; cases S; simp
    | cons p0 ps ih =>
      intro S hnd
      rcases p0 with ⟨c0, idx0⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      rw [List.foldl_cons, ih _ hnd.2]
      cases S with | mk env abs =>
      dsimp only [LLBCSharp.State.updateAbsVals, LLBCSharp.State.updateAbsProjs]
      rw [List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro Bc _
      simp only [Function.comp_def, List.find?_cons]
      by_cases h0 : Bc.absId = fanoutAbsId A.absId idx0
      · have h0t : (fanoutAbsId A.absId idx0 == Bc.absId) = true := beq_iff_eq.mpr h0.symm
        have hfind_none : ps.find? (fun p => fanoutAbsId A.absId p.2 == Bc.absId) = none := by
          rw [List.find?_eq_none]
          intro p hp; simp only [beq_iff_eq]; intro heq
          exact hnd.1 ((fanoutAbsId_inj (heq.trans h0)).2 ▸ List.mem_map_of_mem hp)
        have hBct : (Bc.absId == fanoutAbsId A.absId idx0) = true := beq_iff_eq.mpr h0
        simp only [h0t, ↓reduceIte, hBct, hfind_none]
      · have h0f : (fanoutAbsId A.absId idx0 == Bc.absId) = false := beq_false_of_ne (Ne.symm h0)
        have hBc0 : (Bc.absId == fanoutAbsId A.absId idx0) = false := beq_false_of_ne h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte, hBc0]
  cases hfan : A.isFannedOut
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs := fun Bc =>
      if Bc.absId == fanoutAbsId A.absId 0 then
        { Bc with
          vals := A.vals.map (substGValExpandPath loanOf symOf θ) ++
            fanoutExtraValsExpandPath loanOf tps θ none projs',
          projs := fanoutMappedProjsExpandPath tps θ none projs' }
      else Bc
    apply LLBCSharp.State.ext
    · intro _; rfl
    · dsimp only [substGStateExpandFanout, GState.updateAbsProjs,
        LLBCSharp.State.updateAbsVals, LLBCSharp.State.updateAbsProjs]
      have hmap_comp : ∀ xs : List LLBCSharp.RegionAbs,
          (xs.map (fun Bc => if Bc.absId == fanoutAbsId A.absId 0 then
              { Bc with vals := A.vals.map (substGValExpandPath loanOf symOf θ) ++
                fanoutExtraValsExpandPath loanOf tps θ none projs' } else Bc)).map
            (fun Bc => if Bc.absId == fanoutAbsId A.absId 0 then
              { Bc with projs := fanoutMappedProjsExpandPath tps θ none projs' } else Bc) =
          xs.map g := by
        intro xs
        rw [List.map_map]
        apply List.map_congr_left
        intro Bc _
        dsimp only [Function.comp_def, g]
        by_cases h0 : Bc.absId = fanoutAbsId A.absId 0
        · simp [beq_iff_eq.mpr h0]
        · simp [beq_false_of_ne h0]
      rw [hmap_comp, mkFanoutMeta_map_eq_self_ef tps θ f hmeta Ω.abs]
      apply substGAbsListExpandFanoutAux_map loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) f g Ω.abs
      · intro B hB
        by_cases hEq : B.absId = A.absId
        · have hBA : B = A := uniqueAbsAt_all_eq_ef hA huniq B hB hEq
          subst hBA
          have hb : (B.absId == B.absId) = true := beq_self_eq_true _
          have her' : ({ B with projs := projs' } : GRegionAbs).isErased tps θ = false := hner
          have hfan' : ({ B with projs := projs' } : GRegionAbs).isFannedOut = false := hfan
          have hreg' : ({ B with projs := projs' } : GRegionAbs).fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
          simp only [f, hb, ↓reduceIte, substGRegionAbsExpandFanout?, her', hner, hfan', hfan,
            Bool.false_eq_true, ↓reduceIte, List.map_singleton,
            substGRegionAbsOneExpandPath, g, beq_self_eq_true, hreg']
        · have hBf : (B.absId == A.absId) = false := beq_false_of_ne hEq
          simp only [f, hBf, Bool.false_eq_true, ↓reduceIte]
          symm
          have hg_off : ∀ C ∈ substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) B, g C = C := by
            intro C hC
            obtain ⟨_, _, hCid⟩ := mem_substGRegionAbsExpandFanout?_absId loanOf symOf hC
            have hne : (C.absId == fanoutAbsId A.absId 0) = false :=
              beq_false_of_ne (fun he => hEq (fanoutAbsId_inj (hCid.symm.trans he)).1)
            dsimp only [g]; rw [hne]; rfl
          exact (List.map_congr_left hg_off).trans (List.map_id _)
      · intro B₁ _ B₂ _; dsimp only [f]; split <;> split <;> rfl
  · simp only [↓reduceIte]
    have hnd_idx : (((A.fanoutRegions tps θ).zipIdx).map Prod.snd).Nodup := by
      have hmap : ((A.fanoutRegions tps θ).zipIdx.map Prod.snd) =
          List.range (A.fanoutRegions tps θ).length := by
        generalize A.fanoutRegions tps θ = rs
        suffices h : ∀ (k : Nat) (xs : List LLBC.RegionVar),
            ((xs.zipIdx k).map Prod.snd) = (List.range xs.length).map (· + k) by
          simpa using h 0 rs
        intro k xs
        induction xs generalizing k with
        | nil => rfl
        | cons _ xs ih =>
          simp only [List.zipIdx_cons, List.map_cons, List.length_cons, List.range_succ_eq_map,
            List.map_map, Function.comp_def, Nat.zero_add]
          exact congrArg (k :: ·) (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih (k + 1))
      rw [hmap]; exact List.nodup_range
    rw [hfold _ _ hnd_idx]
    let g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs := fun Bc =>
      match (A.fanoutRegions tps θ).zipIdx.find? (fun p => fanoutAbsId A.absId p.2 == Bc.absId) with
      | some (c, idx) =>
        { Bc with
          vals := (if idx == 0 then A.vals.map (substGValExpandPath loanOf symOf θ) else []) ++
            fanoutExtraValsExpandPath loanOf tps θ (some c) projs',
          projs := fanoutMappedProjsExpandPath tps θ (some c) projs' }
      | none => Bc
    apply LLBCSharp.State.ext
    · intro _; rfl
    · dsimp only [substGStateExpandFanout, GState.updateAbsProjs]
      rw [mkFanoutMeta_map_eq_self_ef tps θ f hmeta Ω.abs]
      apply substGAbsListExpandFanoutAux_map loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) f g Ω.abs
      · intro B hB
        by_cases hEq : B.absId = A.absId
        · have hBA : B = A := uniqueAbsAt_all_eq_ef hA huniq B hB hEq
          subst hBA
          have hb : (B.absId == B.absId) = true := beq_self_eq_true _
          have her' : ({ B with projs := projs' } : GRegionAbs).isErased tps θ = false := hner
          have hfan' : ({ B with projs := projs' } : GRegionAbs).isFannedOut = true := hfan
          have hreg' : ({ B with projs := projs' } : GRegionAbs).fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
          simp only [f, hb, ↓reduceIte, substGRegionAbsExpandFanout?, her', hner, hfan', hfan,
            Bool.false_eq_true, ↓reduceIte, hreg', List.map_map]
          apply List.map_congr_left
          intro p hp
          dsimp only [Function.comp_def, g]
          have hfind : (B.fanoutRegions tps θ).zipIdx.find?
              (fun q => fanoutAbsId B.absId q.2 == fanoutAbsId B.absId p.2) = some p :=
            zipIdx_find?_eq_some_ef B.absId 0 (B.fanoutRegions tps θ) p
              (zipIdx_nodup_of_map_snd_ef hnd_idx) hp
          have hfan_eq : ({ B with projs := projs' } : GRegionAbs).isFannedOut = B.isFannedOut := rfl
          dsimp only [substGRegionAbsOneExpandPath]
          rw [hfind, hfan_eq]
        · have hBf : (B.absId == A.absId) = false := beq_false_of_ne hEq
          simp only [f, hBf, Bool.false_eq_true, ↓reduceIte]
          symm
          have hg_off : ∀ C ∈ substGRegionAbsExpandFanout? loanOf symOf tps θ (mkFanoutMeta tps θ Ω.abs) B, g C = C := by
            intro C hC
            obtain ⟨_, _, hCid⟩ := mem_substGRegionAbsExpandFanout?_absId loanOf symOf hC
            have hfind_none : (A.fanoutRegions tps θ).zipIdx.find?
                (fun q => fanoutAbsId A.absId q.2 == C.absId) = none := by
              rw [List.find?_eq_none]
              intro q _
              simp only [beq_iff_eq]
              intro he
              exact hEq (fanoutAbsId_inj (hCid.symm.trans he.symm)).1
            dsimp only [g]; rw [hfind_none]
          exact (List.map_congr_left hg_off).trans (List.map_id _)
      · intro B₁ _ B₂ _; dsimp only [f]; split <;> split <;> rfl

theorem foldl_updateAbsProjs_expandFanout {E : Effect} {R : Type}
    (loanOf : PathLoanFn) (_symOf : PathSymFn) (tps : List TyParamDecl) (θ : TySubst)
    (aid : LLBCSharp.AbsId) (baseVals : List LLBCSharp.Val) (projs0 projs' : List GAbsProj)
    (hperm : projs0.Perm projs') :
    ∀ (ps : List (LLBC.RegionVar × Nat)) (S : LLBCSharp.State) (k_r : LLBCSharp.ContITree E R),
      (ps.map Prod.snd).Nodup →
      (∀ p ∈ ps, ∃ A_c, S.findAbs? (fanoutAbsId aid p.2) = some A_c ∧
        A_c.vals = (if p.2 == 0 then baseVals else []) ++ fanoutExtraValsExpandPath loanOf tps θ (some p.1) projs0 ∧
        A_c.projs = fanoutMappedProjsExpandPath tps θ (some p.1) projs0 ∧
        A_c.pendingProjLoansData.Nodup ∧ A_c.pendingProjBorrowsData.Nodup) →
      (∀ p ∈ ps, S.UniqueAbsAt (fanoutAbsId aid p.2)) →
      LLBCSharp.StateRelITree S
        (ps.foldl (fun S (c, idx) =>
          (S.updateAbsVals (fanoutAbsId aid idx)
            ((if idx == 0 then baseVals else []) ++ fanoutExtraValsExpandPath loanOf tps θ (some c) projs')).updateAbsProjs
            (fanoutAbsId aid idx) (fanoutMappedProjsExpandPath tps θ (some c) projs')) S)
        k_r
        (ps.foldr (fun p k =>
          match S.findAbs? (fanoutAbsId aid p.2) with
          | some A_c =>
            let newVals := (if p.2 == 0 then baseVals else []) ++ fanoutExtraValsExpandPath loanOf tps θ (some p.1) projs'
            let newProjs := fanoutMappedProjsExpandPath tps θ (some p.1) projs'
            LLBCSharp.synthesizeAbsPermITree A_c newVals
              (LLBCSharp.synthesizeAbsPermProjsITree { A_c with vals := newVals } newProjs k)
          | none => k) k_r) := by
  intro ps
  induction ps with
  | nil => intro S k_r _ _ _; exact .refl S k_r
  | cons p0 ps ih =>
    intro S k_r hnd hinfo huniq
    rcases p0 with ⟨c0, idx0⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨A_c, hfind_c, hvals_c, hprojs_c, hpl_nd, hpb_nd⟩ := hinfo (c0, idx0) List.mem_cons_self
    have huniq_c := huniq (c0, idx0) List.mem_cons_self
    have hAc_id : A_c.absId = fanoutAbsId aid idx0 := by
      have h := List.find?_some (p := fun B : LLBCSharp.RegionAbs => B.absId == fanoutAbsId aid idx0) hfind_c
      exact beq_iff_eq.mp h
    let newVals0 := (if idx0 == 0 then baseVals else []) ++ fanoutExtraValsExpandPath loanOf tps θ (some c0) projs'
    let newProjs0 := fanoutMappedProjsExpandPath tps θ (some c0) projs'
    let S₁ := S.updateAbsVals (fanoutAbsId aid idx0) newVals0
    let S₂ := S₁.updateAbsProjs (fanoutAbsId aid idx0) newProjs0
    have hperm_extra : (fanoutExtraValsExpandPath loanOf tps θ (some c0) projs0).Perm
        (fanoutExtraValsExpandPath loanOf tps θ (some c0) projs') := by
      dsimp only [fanoutExtraValsExpandPath]
      exact list_perm_flatMap_ef _ hperm
    have hperm_vals : A_c.vals.Perm newVals0 := by
      rw [hvals_c]
      exact List.Perm.append (.refl _) hperm_extra
    have hperm_projs : A_c.projs.Perm newProjs0 := by
      rw [hprojs_c]
      dsimp only [fanoutMappedProjsExpandPath]
      exact hperm.filterMap _
    have hfind_mid : S₁.findAbs? (fanoutAbsId aid idx0) = some { A_c with vals := newVals0 } := by
      clear ih hnd hinfo huniq hperm_vals hperm_projs hperm_extra hvals_c hprojs_c hpl_nd hpb_nd
      cases S with | mk env abs =>
      dsimp only [S₁, LLBCSharp.State.findAbs?, LLBCSharp.State.updateAbsVals,
        LLBCSharp.State.UniqueAbsAt] at hfind_c huniq_c ⊢
      induction abs with
      | nil => cases hfind_c
      | cons B Bs ihB =>
        simp only [List.find?_cons, List.map_cons] at hfind_c ⊢
        by_cases hB : B.absId = fanoutAbsId aid idx0
        · have hBt : (B.absId == fanoutAbsId aid idx0) = true := beq_iff_eq.mpr hB
          simp only [hBt, ↓reduceIte, Option.some.injEq] at hfind_c ⊢
          subst hfind_c; rfl
        · have hBf : (B.absId == fanoutAbsId aid idx0) = false := beq_false_of_ne hB
          simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hfind_c ⊢
          rw [List.countP_cons, hBf] at huniq_c
          exact ihB hfind_c huniq_c
    have huniq_mid : S₁.UniqueAbsAt (fanoutAbsId aid idx0) := by
      dsimp only [LLBCSharp.State.UniqueAbsAt, S₁, LLBCSharp.State.updateAbsVals] at huniq_c ⊢
      rw [List.countP_map]
      have heq : ((fun B : LLBCSharp.RegionAbs => B.absId == fanoutAbsId aid idx0) ∘
          fun A : LLBCSharp.RegionAbs =>
            if (A.absId == fanoutAbsId aid idx0) = true then { A with vals := newVals0 } else A) =
          (fun x => x.absId == fanoutAbsId aid idx0) := by
        funext x; by_cases hx : x.absId = fanoutAbsId aid idx0 <;> simp [hx]
      rw [heq]; exact huniq_c
    have hstep1 := LLBCSharp.StateRelITree.absPerm (hA := hAc_id ▸ hfind_c) hperm_vals (hAc_id ▸ huniq_c)
      (k_r := LLBCSharp.synthesizeAbsPermProjsITree { A_c with vals := newVals0 } newProjs0
        (ps.foldr (fun p k =>
          match S.findAbs? (fanoutAbsId aid p.2) with
          | some A_c =>
            let newVals := (if p.2 == 0 then baseVals else []) ++ fanoutExtraValsExpandPath loanOf tps θ (some p.1) projs'
            let newProjs := fanoutMappedProjsExpandPath tps θ (some p.1) projs'
            LLBCSharp.synthesizeAbsPermITree A_c newVals
              (LLBCSharp.synthesizeAbsPermProjsITree { A_c with vals := newVals } newProjs k)
          | none => k) k_r))
    have hstep2 := LLBCSharp.StateRelITree.absPermProjs (E := E) (R := R)
      (Ω_l := S₁) (A := { A_c with vals := newVals0 }) (projs' := newProjs0)
      (hA := by have h := hfind_mid; rw [← hAc_id] at h; exact h) (hperm := by simpa using hperm_projs)
      (hpendNodup := ⟨hpl_nd, hpb_nd⟩) (huniq := by dsimp only; rw [hAc_id]; exact huniq_mid)
      (k_r := ps.foldr (fun p k =>
        match S.findAbs? (fanoutAbsId aid p.2) with
        | some A_c =>
          let newVals := (if p.2 == 0 then baseVals else []) ++ fanoutExtraValsExpandPath loanOf tps θ (some p.1) projs'
          let newProjs := fanoutMappedProjsExpandPath tps θ (some p.1) projs'
          LLBCSharp.synthesizeAbsPermITree A_c newVals
            (LLBCSharp.synthesizeAbsPermProjsITree { A_c with vals := newVals } newProjs k)
        | none => k) k_r)
    have hinfo_S2 : ∀ p ∈ ps, ∃ A_c', S₂.findAbs? (fanoutAbsId aid p.2) = some A_c' ∧
        A_c'.vals = (if p.2 == 0 then baseVals else []) ++ fanoutExtraValsExpandPath loanOf tps θ (some p.1) projs0 ∧
        A_c'.projs = fanoutMappedProjsExpandPath tps θ (some p.1) projs0 ∧
        A_c'.pendingProjLoansData.Nodup ∧ A_c'.pendingProjBorrowsData.Nodup := by
      intro p hp
      obtain ⟨A_p, hfp, hv, hpr, hl, hb⟩ := hinfo p (List.mem_cons_of_mem _ hp)
      have hne : fanoutAbsId aid p.2 ≠ fanoutAbsId aid idx0 :=
        fun he => hnd.1 ((fanoutAbsId_inj he).2 ▸ List.mem_map_of_mem hp)
      have hfp2 : S₂.findAbs? (fanoutAbsId aid p.2) = some A_p := by
        dsimp only [S₂, S₁, LLBCSharp.State.findAbs?, LLBCSharp.State.updateAbsVals, LLBCSharp.State.updateAbsProjs] at hfp ⊢
        clear ih hnd hinfo huniq hfind_c hfind_mid huniq_mid hstep1 hstep2
        generalize S.abs = Bs at hfp ⊢
        induction Bs with
        | nil => cases hfp
        | cons B Bs ihB =>
          simp only [List.find?_cons, List.map_cons] at hfp ⊢
          by_cases hB0 : B.absId = fanoutAbsId aid idx0
          · have hBp : (B.absId == fanoutAbsId aid p.2) = false := beq_false_of_ne (hB0 ▸ Ne.symm hne)
            have hBt : (B.absId == fanoutAbsId aid idx0) = true := beq_iff_eq.mpr hB0
            simp only [hBp, hBt, ↓reduceIte] at hfp ⊢
            exact ihB hfp
          · have hBf : (B.absId == fanoutAbsId aid idx0) = false := beq_false_of_ne hB0
            simp only [hBf, Bool.false_eq_true, ↓reduceIte]
            cases hBp : B.absId == fanoutAbsId aid p.2
            · simp only [hBp] at hfp ⊢; exact ihB hfp
            · simp only [hBp] at hfp ⊢; exact hfp
      exact ⟨A_p, hfp2, hv, hpr, hl, hb⟩
    have huniq_S2 : ∀ p ∈ ps, S₂.UniqueAbsAt (fanoutAbsId aid p.2) := by
      intro p hp
      have hu := huniq p (List.mem_cons_of_mem _ hp)
      dsimp only [LLBCSharp.State.UniqueAbsAt, S₂, S₁, LLBCSharp.State.updateAbsVals,
        LLBCSharp.State.updateAbsProjs] at hu ⊢
      have hpred1 : (((fun B : LLBCSharp.RegionAbs => B.absId == fanoutAbsId aid p.2) ∘
          (fun B => if (B.absId == fanoutAbsId aid idx0) = true then { B with projs := newProjs0 } else B)) ∘
          (fun B => if (B.absId == fanoutAbsId aid idx0) = true then { B with vals := newVals0 } else B)) =
          (fun B => B.absId == fanoutAbsId aid p.2) := by
        funext B
        dsimp only [Function.comp_def]
        split <;> (try split) <;> rfl
      rw [List.countP_map, List.countP_map, hpred1]
      exact hu
    have htail := ih S₂ k_r hnd.2 hinfo_S2 huniq_S2
    have hfoldr_eq : ps.foldr (fun p k =>
        match S₂.findAbs? (fanoutAbsId aid p.2) with
        | some A_c =>
          let newVals := (if p.2 == 0 then baseVals else []) ++ fanoutExtraValsExpandPath loanOf tps θ (some p.1) projs'
          let newProjs := fanoutMappedProjsExpandPath tps θ (some p.1) projs'
          LLBCSharp.synthesizeAbsPermITree A_c newVals
            (LLBCSharp.synthesizeAbsPermProjsITree { A_c with vals := newVals } newProjs k)
        | none => k) k_r =
      ps.foldr (fun p k =>
        match S.findAbs? (fanoutAbsId aid p.2) with
        | some A_c =>
          let newVals := (if p.2 == 0 then baseVals else []) ++ fanoutExtraValsExpandPath loanOf tps θ (some p.1) projs'
          let newProjs := fanoutMappedProjsExpandPath tps θ (some p.1) projs'
          LLBCSharp.synthesizeAbsPermITree A_c newVals
            (LLBCSharp.synthesizeAbsPermProjsITree { A_c with vals := newVals } newProjs k)
        | none => k) k_r := by
      have hnotmem : ¬ idx0 ∈ ps.map Prod.snd := hnd.1
      clear hstep1 hstep2 htail hfind_c hfind_mid hinfo huniq hinfo_S2 huniq_S2 ih hnd
        hvals_c hprojs_c hpl_nd hpb_nd huniq_c hperm_extra hperm_vals hperm_projs huniq_mid A_c hAc_id
      induction ps with
      | nil => rfl
      | cons p1 ps1 ih1 =>
        simp only [List.map_cons, List.mem_cons, not_or] at hnotmem
        have hne : fanoutAbsId aid p1.2 ≠ fanoutAbsId aid idx0 :=
          fun he => hnotmem.1 ((fanoutAbsId_inj he).2).symm
        have hfind_eq : S₂.findAbs? (fanoutAbsId aid p1.2) = S.findAbs? (fanoutAbsId aid p1.2) := by
          dsimp only [S₂, S₁, LLBCSharp.State.findAbs?, LLBCSharp.State.updateAbsVals, LLBCSharp.State.updateAbsProjs]
          generalize S.abs = Bs
          induction Bs with
          | nil => rfl
          | cons B Bs ihB =>
            simp only [List.map_cons, List.find?_cons]
            by_cases hB0 : B.absId = fanoutAbsId aid idx0
            · have hBp : (B.absId == fanoutAbsId aid p1.2) = false := beq_false_of_ne (hB0 ▸ Ne.symm hne)
              have hBt : (B.absId == fanoutAbsId aid idx0) = true := beq_iff_eq.mpr hB0
              simp only [hBp, hBt, ↓reduceIte]; exact ihB
            · have hBf : (B.absId == fanoutAbsId aid idx0) = false := beq_false_of_ne hB0
              simp only [hBf, Bool.false_eq_true, ↓reduceIte]
              cases B.absId == fanoutAbsId aid p1.2
              · exact ihB
              · rfl
        simp only [List.foldr_cons, hfind_eq, ih1 hnotmem.2]
    rw [hfoldr_eq] at htail
    rw [List.foldl_cons, List.foldr_cons, hfind_c]
    have hstep12 : LLBCSharp.StateRelITree S S₂
        (ps.foldr (fun p k =>
          match S.findAbs? (fanoutAbsId aid p.2) with
          | some A_c =>
            let newVals := (if p.2 == 0 then baseVals else []) ++ fanoutExtraValsExpandPath loanOf tps θ (some p.1) projs'
            let newProjs := fanoutMappedProjsExpandPath tps θ (some p.1) projs'
            LLBCSharp.synthesizeAbsPermITree A_c newVals
              (LLBCSharp.synthesizeAbsPermProjsITree { A_c with vals := newVals } newProjs k)
          | none => k) k_r)
        (LLBCSharp.synthesizeAbsPermITree A_c newVals0
          (LLBCSharp.synthesizeAbsPermProjsITree { A_c with vals := newVals0 } newProjs0
            (ps.foldr (fun p k =>
              match S.findAbs? (fanoutAbsId aid p.2) with
              | some A_c =>
                let newVals := (if p.2 == 0 then baseVals else []) ++ fanoutExtraValsExpandPath loanOf tps θ (some p.1) projs'
                let newProjs := fanoutMappedProjsExpandPath tps θ (some p.1) projs'
                LLBCSharp.synthesizeAbsPermITree A_c newVals
                  (LLBCSharp.synthesizeAbsPermProjsITree { A_c with vals := newVals } newProjs k)
              | none => k) k_r))) := by
      exact LLBCSharp.StateRelITree.trans
        (by simpa [S₁, hAc_id] using hstep1)
        (by simpa [S₂, S₁, hAc_id] using hstep2)
    exact .trans hstep12 htail

/-- Preorder tree paths to `.refMut _ τ_in` (`!τ_in.hasBorrows`) leaves of a concrete `Ty`. -/
def refMutPathsEF (path : List Bool) : LLBCSharp.Ty → List (List Bool)
  | .pair τ₀ τ₁ => refMutPathsEF (path ++ [false]) τ₀ ++ refMutPathsEF (path ++ [true]) τ₁
  | .refMut _ τ_in => if !τ_in.hasBorrows then [path] else []
  | _ => []

/-- Fold `LLBCSharp.State.substLoan` across `.refMut` leaf paths for `.substSymBAt`. -/
def applySubstSymBLoanFoldEF (loanOf : PathLoanFn) (σ_new σ_old : LLBCSharp.SymId)
    (Ω : LLBCSharp.State) : List (List Bool) → LLBCSharp.State
  | [] => Ω
  | p :: ps => applySubstSymBLoanFoldEF loanOf σ_new σ_old (Ω.substLoan (loanOf σ_new p) (loanOf σ_old p)) ps

/-- Stepwise concrete validity for `applySubstSymBLoanFoldEF`. -/
def validSubstSymBLoanFoldEF (loanOf : PathLoanFn) (σ_new σ_old : LLBCSharp.SymId) :
    LLBCSharp.State → List (List Bool) → Prop
  | _, [] => True
  | Ω, p :: ps =>
    Ω.FreshLoan (loanOf σ_new p) ∧
    Ω.ValidSubstLoan (loanOf σ_old p) ∧
    validSubstSymBLoanFoldEF loanOf σ_new σ_old (Ω.substLoan (loanOf σ_new p) (loanOf σ_old p)) ps

/-- Sequential `toSymbolic` ITree reader chain across leaf paths of a flat-expanded `.symB`. -/
def synthSubstSymBToSymITreeEF {E : Effect} {R : Type}
    (loanOf : PathLoanFn) (symOf : PathSymFn) (σ_new σ_old : LLBCSharp.SymId)
    (Ω_mid : LLBCSharp.State) (h_c : LLBCSharp.Hole) (p : List Bool) :
    LLBCSharp.Ty → LLBCSharp.ContITree E R → LLBCSharp.ContITree E R
  | .pair τ₀ τ₁, k_r =>
    synthSubstSymBToSymITreeEF loanOf symOf σ_new σ_old Ω_mid (.step h_c .fst) (p ++ [false]) τ₀
      (synthSubstSymBToSymITreeEF loanOf symOf σ_new σ_old
        (Ω_mid.update (.step h_c .fst) (expandSymBVal loanOf symOf σ_new (p ++ [false]) τ₀) |>.getD Ω_mid)
        (.step h_c .snd) (p ++ [true]) τ₁ k_r)
  | .refMut _ τ_in, k_r =>
    fun ρ => ITree.bind
      (holeOrFallbackReaderITreeEF Ω_mid (.step h_c .borrowMut) (.sym (symOf σ_old p) τ_in) ρ)
      (fun dv => k_r (ρ.setVar (.sym (symOf σ_new p)) dv))
  | τc, k_r =>
    let σo := if p.isEmpty then σ_old else symOf σ_old p
    let σn := if p.isEmpty then σ_new else symOf σ_new p
    fun ρ => ITree.bind
      (holeOrFallbackReaderITreeEF Ω_mid h_c (.sym σo τc) ρ)
      (fun dv => k_r (ρ.setVar (.sym σn) dv))

/-- Predicate ensuring a merge-free `StateRelGen` step satisfies the preconditions
    needed by path-indexed `expandRefMut = true` fan-out lowering. -/
def StateRelGen.validForConcreteExpandFanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    ∀ {Ω_l Ω_r : GState}, StateRelGen tps Ω_l Ω_r → Prop
  | _, _, .refl _ => True
  | _, _, .trans h₀₁ h₁₂ =>
    h₀₁.validForConcreteExpandFanout loanOf symOf tps fnRegs θ ∧
    h₁₂.validForConcreteExpandFanout loanOf symOf tps fnRegs θ
  | Ω_l, _, .toSymbolic (σ := σ) .. =>
    ∀ σ₀ p,
      ((∃ id v₀, Ω_l.lookupIdent? id = some v₀ ∧ v₀.containsSym σ₀ = true) ∨
       (∃ B ∈ Ω_l.abs, B.isErased tps θ = false ∧ ∃ v₀ ∈ B.vals, v₀.containsSym σ₀ = true)) →
      symOf σ₀ p ≠ σ
  | _, _, .moveValue .. => True
  | Ω_l, _, .toAbs (As := As) _ htoAbs _ _ =>
    htoAbs.noSymBExpandFanout ∧
    htoAbs.allNotErased tps θ ∧
    (∀ A ∈ As, ∀ B ∈ Ω_l.abs, A.absId ∉ B.waitsOn ∧ A.absId ∉ B.edgeOutIds)
  | Ω_l, _, .toAbsSymB (τ := τ) (absId := absId) (regions := regions) .. =>
    (∀ B ∈ Ω_l.abs, absId ∉ B.waitsOn ∧ absId ∉ B.edgeOutIds) ∧
    ((substGTySym θ τ).hasBorrows = false → regions.flatMap (mapRegion tps θ) = []) ∧
    ((substGTySym θ τ).hasBorrows = true →
      (∃ r, regions = [r]) ∧
      flatTvarShapeOkExpandFanout (substGTySym θ τ) = true ∧
      tyRefMutRegionsEF (substGTySym θ τ) ≠ [] ∧
      regions.flatMap (mapRegion tps θ) = tyRefMutRegionsEF (substGTySym θ τ))
  | Ω_l, _, .substSymBAt _ σ_new σ_old τ .. =>
    ((substGTySym θ τ).hasBorrows = false ∧
      (substGTySym θ τ).allRegions = [] ∧
      (match substGTySym θ τ with | .pair _ _ => False | _ => True) ∧
      (∀ σ₀ p,
        ((∃ id v₀, Ω_l.lookupIdent? id = some v₀ ∧ v₀.containsSym σ₀ = true) ∨
         (∃ B ∈ Ω_l.abs, B.isErased tps θ = false ∧ ∃ v₀ ∈ B.vals, v₀.containsSym σ₀ = true)) →
        symOf σ₀ p ≠ σ_new)) ∨
    (flatTvarShapeOkExpandFanout (substGTySym θ τ) = true ∧
      PathFnInjective loanOf ∧ PathFnInjective symOf ∧
      (∀ p, Ω_l.FreshLoan (loanOf σ_old p)) ∧
      (∀ p, Ω_l.FreshLoan (loanOf σ_new p)) ∧
      (∀ p, Ω_l.FreshSym (symOf σ_old p)) ∧
      (∀ p, Ω_l.FreshSym (symOf σ_new p)) ∧
      (∀ σ₀ p,
        ((∃ id v₀, Ω_l.lookupIdent? id = some v₀ ∧ v₀.containsSym σ₀ = true) ∨
         (∃ B ∈ Ω_l.abs, B.isErased tps θ = false ∧ ∃ v₀ ∈ B.vals, v₀.containsSym σ₀ = true)) →
        symOf σ₀ p ≠ σ_new) ∧
      validSubstSymBLoanFoldEF loanOf σ_new σ_old
        (substGStateExpandFanout loanOf symOf tps θ Ω_l)
        (refMutPathsEF [] (substGTySym θ τ)))
  | Ω_l, _, .substLoan ℓ_new ℓ_old _ _ =>
    (∀ σ p,
      ((∃ B ∈ Ω_l.abs, B.isErased tps θ = false ∧ ∃ p' ∈ B.projs, p'.containsSym σ = true) ∨
       (∃ id v, Ω_l.lookupIdent? id = some v ∧ v.containsSym σ = true) ∨
       (∃ B ∈ Ω_l.abs, B.isErased tps θ = false ∧ ∃ v ∈ B.vals, v.containsSym σ = true)) →
      loanOf σ p ≠ ℓ_new) ∧
    (∀ σ p, loanOf σ p ≠ ℓ_old) ∧
    (substGStateExpandFanout loanOf symOf tps θ Ω_l).ValidSubstLoan ℓ_old
  | Ω_l, _, .reborrowMutBorrow (ℓ₁ := ℓ₁) .. =>
    ∀ σ p,
      ((∃ B ∈ Ω_l.abs, B.isErased tps θ = false ∧ ∃ p' ∈ B.projs, p'.containsSym σ = true) ∨
       (∃ id v, Ω_l.lookupIdent? id = some v ∧ v.containsSym σ = true) ∨
       (∃ B ∈ Ω_l.abs, B.isErased tps θ = false ∧ ∃ v ∈ B.vals, v.containsSym σ = true)) →
      loanOf σ p ≠ ℓ₁
  | _, _, .mergeAbs .. | _, _, .mergeAbsWaits .. | _, _, .mergeParentChildWaits .. => False
  | _, _, .absPerm .. => True
  | Ω_l, _, .absPermProjs (A := A) .. =>
    ∀ idx A_c, (substGStateExpandFanout loanOf symOf tps θ Ω_l).findAbs? (fanoutAbsId A.absId idx) = some A_c →
      A_c.pendingProjLoansData.Nodup ∧ A_c.pendingProjBorrowsData.Nodup
  | _, _, .absClearValue .. => True
  | _, _, .absTaintNoPureShr .. => True
  | _, _, .dropStaticMut .. | _, _, .dropStaticLoanMut ..
  | _, _, .dropStaticShr .. | _, _, .dropStaticLoanShr ..
  | _, _, .clearStaticAbs .. | _, _, .introEmptyAbs .. => False

end LeanDev.LLBCSharp.Generic
