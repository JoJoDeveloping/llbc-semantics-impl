/-
  Stage 2b General-DAG Signature & Projection Foundations (`LLBCSharp/Basic/SemanticsDagBase.lean`):
  - Depth-unbounded nested-mut region & shape helpers (`Ty.nestedMutShapeOk`,
    `Ty.collectNestedOuterRegionsDag`, `giveBackDataTyDag?`, `nestedInnerRegionsDagOf`)
  - Acyclic region-DAG topological verification (`isDagAcyclic`, `exists_rank_of_isDagAcyclic`)
  - General-DAG well-shapedness (`wellShapedDagSig`, `retNestedChildMatchesEraseDag`)
  - General-DAG region-abstraction builder (`buildDagAbsList`) supporting arbitrary depth >= 3,
    multi-outer, multi-inner, and sibling `fd.outlives` edges with `fd.remEdgeSlotTysFor`
  - General-DAG projection/typing judgments (`ProjInputDag`, `WellTypedArgDag`,
    `ProjOutputDag`, `InitExternDag`)
-/
import LeanDev.LLBCSharp.Basic.RefinementBase
import LeanDev.LLBCSharp.Basic.DataVal

namespace LeanDev.LLBCSharp

/-! ## 1. Depth-Unbounded Nested-Mut Region, Shape, and Give-Back Helpers -/

/-- Whether `τ` is an ADT or sum type eligible for symbolic borrow/loan projection (`symProj`). -/
def Ty.isSymProjHeadDag : Ty → Bool
  | .adt _ | .sum _ _ => Bool.true
  | _ => Bool.false

/-- Whether `τ` contains any nested `&^ρ' mut τ_in` (`τ_in.hasBorrows ∧ τ_in.nestedMutShapeOk`). -/
def Ty.hasNestedMutDag : Ty → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasNestedMutDag || τ₁.hasNestedMutDag
  | .ref _ τ | .unsafeCell τ => τ.hasNestedMutDag
  | .refMut _ τ_in => (τ_in.hasBorrows && τ_in.nestedMutShapeOk) || τ_in.hasNestedMutDag
  | _ => Bool.false

/-- Whether `τ` avoids nested mutable references inside `.sum`, `.ref`, or `.unsafeCell`
    while permitting arbitrary `.refMut` nesting satisfying `nestedMutShapeOk`. -/
def Ty.noNestedMutInSumDag : Ty → Bool
  | .pair τ₀ τ₁ => τ₀.noNestedMutInSumDag && τ₁.noNestedMutInSumDag
  | .sum τ₀ τ₁ => !τ₀.hasNestedMutDag && !τ₁.hasNestedMutDag && !τ₀.hasMutBorrows && !τ₁.hasMutBorrows
  | .ref _ τ_in => !τ_in.hasNestedMutDag
  | .unsafeCell τ_in => !τ_in.hasNestedMutDag
  | .refMut _ τ_in => τ_in.nestedMutShapeOk && τ_in.noNestedMutInSumDag
  | _ => Bool.true

/-- Whether `τ` contains no `.adt` with a shared region (`regionBackModels` having `none`). -/
def Ty.noAdtShrRegion : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ | .ref _ _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.noAdtShrRegion && τ₁.noAdtShrRegion
  | .refMut _ τ => τ.noAdtShrRegion
  | .adt s => s.regionBackModels.all Option.isSome

/-- Whether `τ` inside one `.refMut` avoids `.adt` shared regions under further `.refMut`s. -/
def Ty.noDeepAdtShrInRefMut : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ | .ref _ _ | .adt _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.noDeepAdtShrInRefMut && τ₁.noDeepAdtShrInRefMut
  | .refMut _ τ => τ.noAdtShrRegion

/-- Parameter guard forbidding `.adt` shared regions at `.refMut` nesting depth ≥ 2. -/
def Ty.noDeepAdtShr : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ | .ref _ _ | .adt _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.noDeepAdtShr && τ₁.noDeepAdtShr
  | .refMut _ τ => τ.noDeepAdtShrInRefMut

/-- Collect distinct outer region variables `ρ'` (with `ρ' ≠ ρ`) wrapping inner region `ρ`
    inside any `&^ρ' mut τ_in` where `τ_in.hasBorrows ∧ τ_in.nestedMutShapeOk ∧ τ_in.containsRegion ρ`.
    For depth ≥ 3 (`&^'c mut &^'b mut &^'a mut Int`), collects all enclosing outers `['c, 'b]`
    for `'a` and `['c]` for `'b`. -/
def Ty.collectNestedOuterRegionsDag (ρ : RegionVar) : Ty → List RegionVar
  | .bool | .int | .unit | .rawPtr _ | .adt _ => []
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ =>
    (τ₀.collectNestedOuterRegionsDag ρ ++ τ₁.collectNestedOuterRegionsDag ρ).eraseDups
  | .ref _ τ | .unsafeCell τ => τ.collectNestedOuterRegionsDag ρ
  | .refMut ρ' τ_in =>
    let rest := τ_in.collectNestedOuterRegionsDag ρ
    if ρ' != ρ && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion ρ then
      (ρ' :: rest).eraseDups
    else
      rest

/-- Collect distinct outer regions `ρ'` wrapping inner region `ρ` across `(params, retTy)` under
    depth-unbounded `nestedMutShapeOk`. -/
def outerRegionsOfInnerDag (params : List (Var × Ty)) (retTy : Ty) (ρ : RegionVar) :
    List RegionVar :=
  let fromParams := params.flatMap (fun (_, τ) => τ.collectNestedOuterRegionsDag ρ)
  (fromParams ++ retTy.collectNestedOuterRegionsDag ρ).eraseDups

/-- Outer regions wrapping inner region `ρ` across `(paramTys, retTy)` under `nestedMutShapeOk`. -/
def outerRegionsOfInnerDagTys (paramTys : List Ty) (retTy : Ty) (ρ : RegionVar) :
    List RegionVar :=
  outerRegionsOfInnerDag (paramTys.map (fun τ => ("", τ))) retTy ρ

private theorem nodup_append_dag {α : Type _} :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ a ∈ xs, a ∉ ys) → (xs ++ ys).Nodup
  | [], _, _, hy, _ => hy
  | x :: xs, ys, hx, hy, hdisj => by
    rw [List.nodup_cons] at hx
    rw [List.cons_append, List.nodup_cons]
    exact ⟨fun hm => (List.mem_append.mp hm).elim hx.1 (hdisj x List.mem_cons_self),
      nodup_append_dag hx.2 hy (fun a ha => hdisj a (List.mem_cons_of_mem _ ha))⟩

private theorem nodup_reverse_dag {α : Type _} : ∀ {xs : List α}, xs.Nodup → xs.reverse.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.reverse_cons]
    exact nodup_append_dag (nodup_reverse_dag h.2) (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
      (fun a ha hax => h.1 (by simp only [List.mem_singleton] at hax; subst hax; simpa using ha))

private theorem nodup_eraseDupsBy_loop_dag {α : Type _} [BEq α] (r : α → α → Bool) [LawfulBEq α]
    (h_eq : ∀ x y, r x y = (x == y)) (xs acc : List α) (hacc : acc.Nodup) :
    (List.eraseDupsBy.loop r xs acc).Nodup := by
  induction xs generalizing acc with
  | nil =>
    dsimp only [List.eraseDupsBy.loop]
    exact nodup_reverse_dag hacc
  | cons x xs ih =>
    simp only [List.eraseDupsBy.loop]
    split
    · exact ih acc hacc
    · rename_i hnot
      refine ih (x :: acc) (List.nodup_cons.mpr ⟨fun hmem => ?_, hacc⟩)
      have htrue : (acc.any fun y => r x y) = true :=
        List.any_eq_true.mpr ⟨x, hmem, by rw [h_eq]; exact beq_self_eq_true x⟩
      rw [htrue] at hnot
      exact Bool.noConfusion hnot

private theorem nodup_eraseDups_dag {α : Type _} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup :=
  nodup_eraseDupsBy_loop_dag (· == ·) (fun _ _ => rfl) xs [] .nil

theorem outerRegionsOfInnerDag_nodup (params : List (Var × Ty)) (retTy : Ty) (ρ : RegionVar) :
    (outerRegionsOfInnerDag params retTy ρ).Nodup := by
  dsimp only [outerRegionsOfInnerDag]
  exact nodup_eraseDups_dag _

theorem outerRegionsOfInnerDagTys_nodup (paramTys : List Ty) (retTy : Ty) (ρ : RegionVar) :
    (outerRegionsOfInnerDagTys paramTys retTy ρ).Nodup :=
  outerRegionsOfInnerDag_nodup _ _ _

/-- Whether `ρ` occurs inside an outer `&^ρ' mut τ_in` (`τ_in.nestedMutShapeOk`) in `params` or `retTy`. -/
def isNestedInnerRegionDag (params : List (Var × Ty)) (retTy : Ty) (ρ : RegionVar) : Bool :=
  !(outerRegionsOfInnerDag params retTy ρ).isEmpty

/-- All declared `regions` that occur as nested inner regions under `nestedMutShapeOk`. -/
def nestedInnerRegionsDagOf (regions : List RegionVar) (paramTys : List Ty) (retTy : Ty) :
    List RegionVar :=
  regions.filter (fun ρ => isNestedInnerRegionDag (paramTys.map (fun τ => ("", τ))) retTy ρ)

/-- All declared `fd.regions` that occur as nested inner regions under `nestedMutShapeOk`. -/
def FunDecl.nestedInnerRegionsDag (fd : FunDecl) : List RegionVar :=
  nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy

/-- Outer regions wrapping `ρ` in `fd` under `nestedMutShapeOk`. -/
def FunDecl.outerRegionsOfInnerDag (fd : FunDecl) (ρ : RegionVar) : List RegionVar :=
  LLBCSharp.outerRegionsOfInnerDag fd.params fd.retTy ρ

/-- Whether `(paramTys, retTy)` contains any self-nested mutable borrow `&^ρ mut τ_in`. -/
def hasSelfNestedMutDagTys (paramTys : List Ty) (retTy : Ty) : Bool :=
  paramTys.any Ty.hasSelfNestedMut || retTy.hasSelfNestedMut

/-- Depth-unbounded give-back `DataTy` for `τ` projected onto `R` (now an `abbrev` for `giveBackDataTy?`). -/
abbrev giveBackDataTyDag? : List RegionVar → Ty → Option DataTy := giveBackDataTy?

mutual
private theorem giveBackDataTyLLBC?_eq_none_of_hasBorrows_false (R : List RegionVar) :
    ∀ {τ : LLBC.Ty}, τ.hasBorrows = Bool.false → giveBackDataTyLLBC? R τ = none
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ => rfl
  | .ref _ _, h => by simp [LLBC.Ty.hasBorrows] at h
  | .refMut _ _, h => by simp [LLBC.Ty.hasBorrows] at h
  | .pair τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [giveBackDataTyLLBC?, combinePairBackTy,
      giveBackDataTyLLBC?_eq_none_of_hasBorrows_false R h.1,
      giveBackDataTyLLBC?_eq_none_of_hasBorrows_false R h.2]
  | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [giveBackDataTyLLBC?,
      giveBackDataTyLLBC?_eq_none_of_hasBorrows_false R h.1,
      giveBackDataTyLLBC?_eq_none_of_hasBorrows_false R h.2]
  | .adt s, h => by
    rw [show (LLBC.Ty.adt s).hasBorrows = (!s.regionArgs.isEmpty || s.typeArgs.hasBorrows) from
      LLBC.AdtSpec.hasBorrows_eq s] at h
    rw [Bool.or_eq_false_iff] at h
    have hsz : sizeOf s.typeArgs < 1 + sizeOf s := by
      cases s; simp only [LLBC.AdtSpec.typeArgs, LLBC.AdtSpec.mk.sizeOf_spec]; omega
    have hargs : giveBackDataTyList? R s.typeArgs = none :=
      giveBackDataTyList?_eq_none_of_hasBorrows_false R h.2
    cases s with
    | mk nm args szm model flags rs bms =>
      have hnil : rs = [] := by
        cases rs with
        | nil => rfl
        | cons _ _ => exact Bool.noConfusion h.1
      simp only [giveBackDataTyLLBC?, combineAdtBackTys]
      have hargs' : giveBackDataTyList? R args = none := hargs
      rw [hnil, hargs']; rfl
termination_by τ => sizeOf τ

private theorem giveBackDataTyList?_eq_none_of_hasBorrows_false (R : List RegionVar) :
    ∀ {xs : LLBC.TyList}, xs.hasBorrows = Bool.false → giveBackDataTyList? R xs = none
  | .nil, _ => rfl
  | .cons τ τs, h => by
    have hτ : τ.hasBorrows = Bool.false ∧ τs.hasBorrows = Bool.false := by
      simpa [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] using h
    have ihτ := giveBackDataTyLLBC?_eq_none_of_hasBorrows_false R hτ.1
    have ihts := giveBackDataTyList?_eq_none_of_hasBorrows_false R hτ.2
    simp [giveBackDataTyList?, combinePairBackTy, ihτ, ihts]
termination_by xs => sizeOf xs
end

theorem giveBackDataTyDag?_eq_none_of_hasBorrows_false (R : List RegionVar) :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → giveBackDataTyDag? R τ = none
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ => rfl
  | .ref _ _, h => by simp [Ty.hasBorrows] at h
  | .refMut _ _, h => by simp [Ty.hasBorrows] at h
  | .pair τ₀ τ₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [giveBackDataTyDag?, giveBackDataTy?, combinePairBackTy,
      giveBackDataTyDag?_eq_none_of_hasBorrows_false R h.1,
      giveBackDataTyDag?_eq_none_of_hasBorrows_false R h.2]
  | .sum τ₀ τ₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [giveBackDataTyDag?, giveBackDataTy?,
      giveBackDataTyDag?_eq_none_of_hasBorrows_false R h.1,
      giveBackDataTyDag?_eq_none_of_hasBorrows_false R h.2]
  | .adt s, h => by
    dsimp only [Ty.hasBorrows] at h
    rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    rcases s with ⟨nm, args, szm, model, flags, rs, bms⟩
    have hnil : rs = [] := by
      cases rs with
      | nil => rfl
      | cons _ _ => exact Bool.noConfusion h.1
    have hargs : giveBackDataTyList? R args = none :=
      giveBackDataTyList?_eq_none_of_hasBorrows_false R h.2
    simp only [giveBackDataTyDag?, giveBackDataTy?, combineAdtBackTys]
    rw [hnil, hargs]; rfl

theorem giveBackDataTy?_eq_none_of_hasBorrows_false (R : List RegionVar)
    {τ : Ty} (h : τ.hasBorrows = Bool.false) : giveBackDataTy? R τ = none :=
  giveBackDataTyDag?_eq_none_of_hasBorrows_false R h

theorem giveBackDataTyDag?_eq_giveBackDataTy?_of_flatMut (R : List RegionVar)
    {τ : Ty} (_ : τ.flatMut = Bool.true) : giveBackDataTyDag? R τ = giveBackDataTy? R τ := rfl

/-- Whether `τ` may emit a direct Stage 1a `.projBorrows` slot on `ρ` via `symProj`. -/
def Ty.mayEmitDirectMutProjDag (ρ : RegionVar) : Ty → Bool
  | .pair τ₀ τ₁ => τ₀.mayEmitDirectMutProjDag ρ || τ₁.mayEmitDirectMutProjDag ρ
  | .sum τ₀ τ₁ => (giveBackDataTyDag? [ρ] (.sum τ₀ τ₁)).isSome
  | .adt s => s.hasBorrows && (giveBackDataTyDag? [ρ] (.adt s)).isSome
  | _ => Bool.false

/-- Pair/sum cleanliness check inside nested `&^ρ' mut τ_in`: forbids `.sum` values that
    give back borrows on inner `ρ`, while allowing dual mutable borrows across `.pair` and
    recursing across nested `.refMut` layers. -/
def Ty.nestedPairCleanAtDag (ρ : RegionVar) : Ty → Bool
  | .pair τ₀ τ₁ => τ₀.nestedPairCleanAtDag ρ && τ₁.nestedPairCleanAtDag ρ
  | .sum τ₀ τ₁ => (giveBackDataTyDag? [ρ] (.sum τ₀ τ₁)).isNone
  | .refMut _ τ_in => τ_in.nestedPairCleanAtDag ρ
  | _ => Bool.true

/-- Whether any nested `&^ρ' mut τ_in` inside `τ` satisfies `nestedPairCleanAtDag` on inner `ρ`. -/
def Ty.nestedParamInnerCleanDag (ρ : RegionVar) : Ty → Bool
  | .pair τ₀ τ₁ => τ₀.nestedParamInnerCleanDag ρ && τ₁.nestedParamInnerCleanDag ρ
  | .refMut ρ' τ_in =>
      if ρ' != ρ && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion ρ then
        τ_in.nestedPairCleanAtDag ρ
      else Bool.true
  | _ => Bool.true

/-- Collect `giveBackDataTyDag? [ρ] τ_in` for top-level nested `&^ρ' mut τ_in`
    (`τ_in.hasBorrows ∧ τ_in.nestedMutShapeOk`) containing inner region `ρ`. -/
def Ty.nestedMutInnerDataTysAtDag (ρ : RegionVar) : Ty → List DataTy
  | .pair τ₀ τ₁ => τ₀.nestedMutInnerDataTysAtDag ρ ++ τ₁.nestedMutInnerDataTysAtDag ρ
  | .refMut ρ' τ_in =>
    if ρ' != ρ && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion ρ then
      (giveBackDataTyDag? [ρ] τ_in).toList
    else []
  | _ => []

/-- Output `DataTy`s exported as `childVals` by an outer region `ρ_out` wrapping inner region
    `ρ_in` at a top-level `&^ρ_out mut τ_in` slot in `τ`. -/
def Ty.nestedMutInnerDataTysForOuterDag (ρ_out ρ_in : RegionVar) : Ty → List DataTy
  | .pair τ₀ τ₁ =>
    τ₀.nestedMutInnerDataTysForOuterDag ρ_out ρ_in ++
      τ₁.nestedMutInnerDataTysForOuterDag ρ_out ρ_in
  | .refMut ρ' τ_in =>
    if ρ' == ρ_out && ρ' != ρ_in && τ_in.hasBorrows && τ_in.nestedMutShapeOk &&
        τ_in.containsRegion ρ_in then
      (giveBackDataTyDag? [ρ_in] τ_in).toList
    else []
  | _ => []

/-- Whether every nested `&^ρ' mut τ_in` slot inside `τ` containing inner `r` with mutable
    borrows in `[r]` has a defined give-back type `(giveBackDataTyDag? [r] τ_in).isSome`.
    (Permits shared inner refs `&'a mut &'b Int`, multi-inner products
    `&'b mut (&'c mut Int, &'d mut Int)`, and depth ≥ 3 `&'c mut &'b mut &'a mut Int`.) -/
def Ty.nestedChildGiveBackSomeDag (r : RegionVar) : Ty → Bool
  | .pair τ₀ τ₁ => τ₀.nestedChildGiveBackSomeDag r && τ₁.nestedChildGiveBackSomeDag r
  | .refMut ρ' τ_in =>
      if ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r then
        !τ_in.hasMutBorrowsIn [r] || (giveBackDataTyDag? [r] τ_in).isSome
      else Bool.true
  | _ => Bool.true

/-- Ordered `(outerRegion, dty)` pairs for nested slots in `τ` targeting inner `r`. -/
def Ty.nestedRetChildPairsDag (r : RegionVar) : Ty → List (RegionVar × DataTy)
  | .pair τ₀ τ₁ => τ₀.nestedRetChildPairsDag r ++ τ₁.nestedRetChildPairsDag r
  | .refMut ρ' τ_in =>
      if ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r then
        match giveBackDataTyDag? [r] τ_in with
        | some dty => [(ρ', dty)]
        | none => []
      else []
  | _ => []

/-- Decidable Stage 2b DAG return-child alignment check:
    permits multiple outer parents (`outerActive.length ≥ 2`), intermediate regions
    (`r ∈ nestedInner ∩ outers`), and multi-inner products (`&'b mut (&'c mut Int, &'d mut Int)`),
    while checking that `retTy`'s nested slots targeting `r` have defined give-back types
    and align with `(outerOf r).filter (regions.contains)`. -/
def retNestedChildMatchesEraseDag (regions : List RegionVar) (paramTys : List Ty)
    (retTy : Ty) : Bool :=
  let nestedInner := nestedInnerRegionsDagOf regions paramTys retTy
  let outerOf := outerRegionsOfInnerDagTys paramTys retTy
  nestedInner.all fun r =>
    retTy.nestedChildGiveBackSomeDag r &&
    (retTy.nestedRetChildPairsDag r ==
      ((outerOf r).filter (fun ρ' => regions.contains ρ')).flatMap
        (fun ρ' => (retTy.nestedMutInnerDataTysForOuterDag ρ' r).map fun dty => (ρ', dty)))

/-- Recursive check inside `&^ρ' mut τ_in` whether a mutable leaf at `r` is a concrete `.borrowMut`. -/
def subHasConcreteMutAtDag (r : RegionVar) : Val → Ty → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
      subHasConcreteMutAtDag r v₀ τ₀ || subHasConcreteMutAtDag r v₁ τ₁
  | .symB _ _, _ => Bool.false
  | .borrowMut _ w, .refMut ρ τ_in =>
      if ρ == r then Bool.true else subHasConcreteMutAtDag r w τ_in
  | _, τ => (giveBackDataTyDag? [r] τ).isSome

/-- Recursive check inside `&^ρ' mut τ_in` whether a mutable leaf at `r` is a `.symB`. -/
def subHasSymMutAtDag (r : RegionVar) : Val → Ty → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
      subHasSymMutAtDag r v₀ τ₀ || subHasSymMutAtDag r v₁ τ₁
  | .symB _ _, τ => (giveBackDataTyDag? [r] τ).isSome
  | .borrowMut _ w, .refMut ρ τ_in =>
      if ρ == r then Bool.false else subHasSymMutAtDag r w τ_in
  | _, _ => Bool.false

/-- Whether `(v, τ)` contains a nested concrete mutable borrow inside `&^ρ' mut τ_in` at `r`. -/
def valHasConcreteNestedMutAtDag (r : RegionVar) : Val → Ty → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
      valHasConcreteNestedMutAtDag r v₀ τ₀ || valHasConcreteNestedMutAtDag r v₁ τ₁
  | .borrowMut _ v_in, .refMut ρ' τ_in =>
      if ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r then
        subHasConcreteMutAtDag r v_in τ_in
      else Bool.false
  | _, _ => Bool.false

/-- Whether `(v, τ)` contains a nested `.symB` inside `&^ρ' mut τ_in` at `r`. -/
def valHasSymNestedMutAtDag (r : RegionVar) : Val → Ty → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
      valHasSymNestedMutAtDag r v₀ τ₀ || valHasSymNestedMutAtDag r v₁ τ₁
  | .borrowMut _ v_in, .refMut ρ' τ_in =>
      if ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r then
        subHasSymMutAtDag r v_in τ_in
      else Bool.false
  | _, _ => Bool.false

/-- Decidable check that within `(v, τ)`, no nested `.symB` precedes a concrete nested `.borrowMut` at `r`
    and no single nested `&^ρ' mut τ_in` mixes concrete and `.symB` leaves at `r`. -/
def nestedArgMutOrderAuxDag (r : RegionVar) : Val → Ty → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
      nestedArgMutOrderAuxDag r v₀ τ₀ && nestedArgMutOrderAuxDag r v₁ τ₁ &&
      !(valHasSymNestedMutAtDag r v₀ τ₀ && valHasConcreteNestedMutAtDag r v₁ τ₁)
  | .borrowMut _ v_in, .refMut ρ' τ_in =>
      if ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r then
        !(subHasConcreteMutAtDag r v_in τ_in && subHasSymMutAtDag r v_in τ_in)
      else Bool.true
  | _, _ => Bool.true

/-- Decidable list check that no nested `.symB` precedes a concrete nested `.borrowMut` at `r`. -/
def nestedArgMutOrderListAuxDag (r : RegionVar) : List Val → List Ty → Bool
  | [], [] => Bool.true
  | v :: vs, τ :: τs =>
      nestedArgMutOrderAuxDag r v τ &&
      !(valHasSymNestedMutAtDag r v τ &&
        (vs.zip τs).any fun p => valHasConcreteNestedMutAtDag r p.1 p.2) &&
      nestedArgMutOrderListAuxDag r vs τs
  | _, _ => Bool.false

/-- Signature-wide DAG check that nested param mut slots are ordered concrete-before-`.symB`. -/
def nestedArgMutOrderOkDag (regions : List RegionVar) (argVals : List Val) (paramTys : List Ty) : Bool :=
  regions.all (fun r => nestedArgMutOrderListAuxDag r argVals paramTys)

/-- Per-edge `(ρ_out, ρ_in)` child-out `DataTy`s exported by `main_{ρ_out}` to `pipe_{ρ_in}` on `fd`. -/
def FunDecl.dagOuterEdgeDataTysAt (fd : FunDecl) (ρ_out ρ_in : RegionVar) : List DataTy :=
  Ty.nestedMutInnerDataTysForOuterDag ρ_out ρ_in fd.retTy

/-- Per-edge `(ρ_short, ρ_long)` residual `DataTy`s exported by `main_{ρ_short}` to `main_{ρ_long}`
    along a non-redundant `outlives` edge `(ρ_long, ρ_short) ∈ fd.outlives`. -/
def FunDecl.dagOutlivesEdgeDataTysAt (fd : FunDecl) (ρ_short ρ_long : RegionVar) : List DataTy :=
  fd.remEdgeSlotTysFor ρ_short ρ_long

/-! ## 2. Acyclic Region-DAG Topology & `wellShapedDagSig` -/

/-- Non-redundant shorter regions `r_short` waited on by `main_{r_long}` via `outlives`:
    `(r_long, r_short) ∈ outlives`, `r_short ∈ regions`, `r_short ≠ r_long`, and not already
    implied by `r_long ∈ nestedInner ∧ r_short ∈ outerOf r_long`. -/
def outlivesChildrenFor (regions nestedInner : List RegionVar)
    (outerOf : RegionVar → List RegionVar) (outlives : List (RegionVar × RegionVar))
    (r_long : RegionVar) : List RegionVar :=
  (outlives.filterMap fun (rl, rs) =>
    if rl == r_long && regions.contains rs && rs != r_long &&
        !(nestedInner.contains r_long && (outerOf r_long).contains rs) then
      some rs
    else none).eraseDups

theorem outlivesChildrenFor_nodup (regions nestedInner : List RegionVar)
    (outerOf : RegionVar → List RegionVar) (outlives : List (RegionVar × RegionVar))
    (r_long : RegionVar) :
    (outlivesChildrenFor regions nestedInner outerOf outlives r_long).Nodup := by
  dsimp only [outlivesChildrenFor]; exact nodup_eraseDups_dag _

/-- Node key `(ρ, isPipe)` for the region-level DAG (`(ρ, true)` = `pipe_ρ`, `(ρ, false)` = `main_ρ`). -/
abbrev DagNode := RegionVar × Bool

/-- Enumerate all DAG nodes for `(regions, nestedInner)`. -/
def dagNodeList (regions nestedInner : List RegionVar) : List DagNode :=
  regions.flatMap fun ρ =>
    if nestedInner.contains ρ then [(ρ, Bool.true), (ρ, Bool.false)] else [(ρ, Bool.false)]

/-- Predecessors (`waitsOn` targets) of node `nd` in the region-level DAG. -/
def dagPredsOfNode (regions nestedInner : List RegionVar)
    (outerOf : RegionVar → List RegionVar) (outlives : List (RegionVar × RegionVar))
    (nd : DagNode) : List DagNode :=
  if nd.2 then
    ((outerOf nd.1).filter (fun ρ' => regions.contains ρ')).map (fun ρ' => (ρ', Bool.false))
  else
    let pipePred := if nestedInner.contains nd.1 then [(nd.1, Bool.true)] else []
    let outlPreds := (outlivesChildrenFor regions nestedInner outerOf outlives nd.1).map
      (fun rs => (rs, Bool.false))
    pipePred ++ outlPreds

/-- One Kahn topological-peeling pass: split `rem` into nodes whose predecessors are all outside `rem`
    and nodes still blocked by at least one node in `rem`. -/
def peelDagStep (preds : DagNode → List DagNode) (rem : List DagNode) :
    List DagNode × List DagNode :=
  (rem.filter (fun u => (preds u).all (fun p => !rem.contains p)),
   rem.filter (fun u => (preds u).any (fun p => rem.contains p)))

/-- Fuel-indexed topological peeling assigning each peeled layer a descending index. -/
def peelDagLayers (preds : DagNode → List DagNode) : Nat → List DagNode → List (List DagNode)
  | 0, _ => []
  | n + 1, rem =>
    if rem.isEmpty then []
    else
      let (ready, blocked) := peelDagStep preds rem
      if ready.isEmpty then []
      else ready :: peelDagLayers preds n blocked

/-- Decidable acyclicity test for the region-level DAG `(regions, nestedInner, outerOf, outlives)`:
    succeeds iff Kahn peeling eliminates all nodes of `dagNodeList` within `nodes.length` steps. -/
def isDagAcyclic (regions nestedInner : List RegionVar)
    (outerOf : RegionVar → List RegionVar) (outlives : List (RegionVar × RegionVar)) : Bool :=
  let nodes := dagNodeList regions nestedInner
  let preds := dagPredsOfNode regions nestedInner outerOf outlives
  let layers := peelDagLayers preds nodes.length nodes
  nodes.all fun u => layers.any fun layer => layer.contains u

private def layerIdxOf (u : DagNode) : List (List DagNode) → Nat
  | [] => 0
  | layer :: rest => if layer.contains u then 0 else 1 + layerIdxOf u rest

private theorem mem_peelDagLayers_sub_rem {preds : DagNode → List DagNode} :
    ∀ (n : Nat) (rem : List DagNode), ∀ l ∈ peelDagLayers preds n rem, ∀ u ∈ l, u ∈ rem
  | 0, _, _, hl, _, _ => by cases hl
  | n + 1, rem, l, hl, u, hu => by
    dsimp only [peelDagLayers] at hl
    split at hl
    · cases hl
    · split at hl
      · cases hl
      · rcases List.mem_cons.mp hl with rfl | htl
        · exact (List.mem_filter.mp hu).1
        · have hu_b := mem_peelDagLayers_sub_rem n _ l htl u hu
          exact (List.mem_filter.mp hu_b).1

private theorem peelDagLayers_edge_lt {preds : DagNode → List DagNode} :
    ∀ (n : Nat) (rem : List DagNode) {u p : DagNode},
      (∃ l ∈ peelDagLayers preds n rem, u ∈ l) →
      p ∈ preds u →
      (∃ l ∈ peelDagLayers preds n rem, p ∈ l) →
      layerIdxOf p (peelDagLayers preds n rem) < layerIdxOf u (peelDagLayers preds n rem)
  | 0, _, _, _, ⟨_, hl, _⟩, _, _ => by cases hl
  | n + 1, rem, u, p, ⟨lu, hlu, hu⟩, hp_pred, ⟨lp, hlp, hp⟩ => by
    dsimp only [peelDagLayers] at hlu hlp ⊢
    split at hlu
    · cases hlu
    · split at hlu
      · cases hlu
      · rename_i hne_rem hne_ready
        simp only [hne_rem, hne_ready, Bool.false_eq_true, ↓reduceIte] at hlp ⊢
        let ready := (peelDagStep preds rem).1
        let blocked := (peelDagStep preds rem).2
        have hready_no_rem : ∀ w ∈ ready, ∀ q ∈ preds w, q ∉ rem := by
          intro w hw q hq hq_rem
          have hwf := (List.mem_filter.mp hw).2
          rw [List.all_eq_true] at hwf
          have := hwf q hq
          simp only [Bool.not_eq_true'] at this
          exact Bool.noConfusion ((List.contains_iff_mem.mpr hq_rem).symm.trans this)
        have hrem_p : p ∈ rem := by
          rcases List.mem_cons.mp hlp with rfl | htl
          · exact (List.mem_filter.mp hp).1
          · exact (List.mem_filter.mp (mem_peelDagLayers_sub_rem n blocked lp htl p hp)).1
        have hnot_ready_u : ¬ ready.contains u = Bool.true := by
          intro hru
          exact hready_no_rem u (List.contains_iff_mem.mp hru) p hp_pred hrem_p
        have hnu : ready.contains u = Bool.false := Bool.eq_false_iff.mpr hnot_ready_u
        have hu_tl : ∃ l ∈ peelDagLayers preds n blocked, u ∈ l := by
          rcases List.mem_cons.mp hlu with rfl | htl
          · exact False.elim (hnot_ready_u (List.contains_iff_mem.mpr hu))
          · exact ⟨lu, htl, hu⟩
        by_cases hp_ready : ready.contains p = Bool.true
        · dsimp only [layerIdxOf]
          rw [hp_ready, hnu]
          simp only [↓reduceIte, Bool.false_eq_true]
          omega
        · have hnp : ready.contains p = Bool.false := Bool.eq_false_iff.mpr hp_ready
          have hp_tl : ∃ l ∈ peelDagLayers preds n blocked, p ∈ l := by
            rcases List.mem_cons.mp hlp with rfl | htl
            · exact False.elim (hp_ready (List.contains_iff_mem.mpr hp))
            · exact ⟨lp, htl, hp⟩
          dsimp only [layerIdxOf]
          rw [hnp, hnu]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Nat.add_lt_add_left (peelDagLayers_edge_lt n (peelDagStep preds rem).2 hu_tl hp_pred hp_tl) 1

/-- Extract a strict topological rank function `rank : DagNode → Nat` from `isDagAcyclic = Bool.true`. -/
theorem exists_rank_of_isDagAcyclic {regions nestedInner : List RegionVar}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    (hacyc : isDagAcyclic regions nestedInner outerOf outlives = Bool.true) :
    ∃ rank : DagNode → Nat,
      ∀ u ∈ dagNodeList regions nestedInner,
        ∀ p ∈ dagPredsOfNode regions nestedInner outerOf outlives u,
          p ∈ dagNodeList regions nestedInner →
          rank p < rank u := by
  dsimp only [isDagAcyclic] at hacyc
  rw [List.all_eq_true] at hacyc
  let nodes := dagNodeList regions nestedInner
  let preds := dagPredsOfNode regions nestedInner outerOf outlives
  let layers := peelDagLayers preds nodes.length nodes
  refine ⟨fun u => layerIdxOf u layers, fun u hu p hp_pred hp_node => ?_⟩
  have hex : ∀ w ∈ nodes, ∃ l ∈ layers, w ∈ l := fun w hw => by
    have h1 := hacyc w hw
    rw [List.any_eq_true] at h1
    obtain ⟨l, hl, hwl⟩ := h1
    exact ⟨l, hl, List.contains_iff_mem.mp hwl⟩
  exact peelDagLayers_edge_lt nodes.length nodes (hex u hu) hp_pred (hex p hp_node)

/-- Decidable general-DAG signature well-formedness guard (Stage 2b Feature C):
    vacuously `true` when `nestedInnerDag = [] ∧ outlives = []`; otherwise checks:
    1. `regions.Nodup`, no self-nested mut borrows, `noNestedMutInSumDag` on params & retTy;
    2. `outlives` edges connect distinct declared regions;
    3. every `ρ ∈ nestedInnerDag` has declared `outerOfDag` parents (no `outerOf.length ≤ 1`
       and no `nestedInner ∩ outers = ∅` restriction!), aligned `outerMutInnerDataTys`,
       clean param pairs, and disjointness from direct `symProj`;
    4. `retNestedChildMatchesEraseDag` and `isDagAcyclic`. -/
def wellShapedDagSig (regions : List RegionVar) (paramTys : List Ty) (retTy : Ty)
    (outlives : List (RegionVar × RegionVar)) : Bool :=
  let nestedInner := nestedInnerRegionsDagOf regions paramTys retTy
  if nestedInner.isEmpty && outlives.isEmpty then Bool.true
  else
    let outerOf := outerRegionsOfInnerDagTys paramTys retTy
    regions.Nodup &&
    hasSelfNestedMutDagTys paramTys retTy == Bool.false &&
    paramTys.all Ty.noNestedMutInSumDag &&
    paramTys.all Ty.noDeepAdtShr &&
    retTy.noNestedMutInSumDag &&
    outlives.all (fun p => regions.contains p.1 && regions.contains p.2 && (p.1 != p.2)) &&
    nestedInner.all (fun ρ =>
      (outerOf ρ).all (fun ρ' => regions.contains ρ') &&
      (((outerOf ρ).filter (fun ρ' => regions.contains ρ')).flatMap
        (fun ρ' => retTy.nestedMutInnerDataTysForOuterDag ρ' ρ) ==
        retTy.nestedMutInnerDataTysAtDag ρ) &&
      paramTys.all (Ty.nestedParamInnerCleanDag ρ) &&
      ((paramTys.flatMap (Ty.nestedMutInnerDataTysAtDag ρ)).isEmpty ||
        paramTys.all (fun τ => !τ.mayEmitDirectMutProjDag ρ)) &&
      ((retTy.nestedMutInnerDataTysAtDag ρ).isEmpty || !retTy.mayEmitDirectMutProjDag ρ)) &&
    retNestedChildMatchesEraseDag regions paramTys retTy &&
    isDagAcyclic regions nestedInner outerOf outlives

section WellShapedDagSigAccessors

theorem wellShapedDagSig_unfold_ne {regions : List RegionVar}
    {paramTys : List Ty} {retTy : Ty} {outlives : List (RegionVar × RegionVar)}
    (hne : ¬ (nestedInnerRegionsDagOf regions paramTys retTy = [] ∧ outlives = []))
    (hws : wellShapedDagSig regions paramTys retTy outlives = Bool.true) :
    regions.Nodup ∧
    hasSelfNestedMutDagTys paramTys retTy = Bool.false ∧
    (∀ τ ∈ paramTys, τ.noNestedMutInSumDag = Bool.true) ∧
    retTy.noNestedMutInSumDag = Bool.true ∧
    (∀ p ∈ outlives, regions.contains p.1 = Bool.true ∧ regions.contains p.2 = Bool.true ∧ p.1 ≠ p.2) ∧
    (∀ ρ ∈ nestedInnerRegionsDagOf regions paramTys retTy,
      (∀ ρ' ∈ outerRegionsOfInnerDagTys paramTys retTy ρ, regions.contains ρ' = Bool.true) ∧
      ((outerRegionsOfInnerDagTys paramTys retTy ρ).filter (fun ρ' => regions.contains ρ')).flatMap
        (fun ρ' => retTy.nestedMutInnerDataTysForOuterDag ρ' ρ) = retTy.nestedMutInnerDataTysAtDag ρ ∧
      (∀ τ ∈ paramTys, τ.nestedParamInnerCleanDag ρ = Bool.true) ∧
      ((paramTys.flatMap (Ty.nestedMutInnerDataTysAtDag ρ)).isEmpty = Bool.true ∨
        ∀ τ ∈ paramTys, τ.mayEmitDirectMutProjDag ρ = Bool.false) ∧
      ((retTy.nestedMutInnerDataTysAtDag ρ).isEmpty = Bool.true ∨
        retTy.mayEmitDirectMutProjDag ρ = Bool.false)) ∧
    retNestedChildMatchesEraseDag regions paramTys retTy = Bool.true ∧
    isDagAcyclic regions (nestedInnerRegionsDagOf regions paramTys retTy)
      (outerRegionsOfInnerDagTys paramTys retTy) outlives = Bool.true := by
  have hne_b : ((nestedInnerRegionsDagOf regions paramTys retTy).isEmpty && outlives.isEmpty) = Bool.false := by
    cases h1 : nestedInnerRegionsDagOf regions paramTys retTy <;> cases h2 : outlives
    · exact absurd ⟨h1, h2⟩ hne
    · simp
    · simp
    · simp
  simp only [wellShapedDagSig, hne_b, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne,
    List.all_eq_true] at hws
  rcases hws with ⟨⟨⟨⟨⟨⟨⟨⟨hnd, hself⟩, hns_p⟩, _⟩, hns_r⟩, houtl⟩, hper⟩, hret⟩, hacyc⟩
  refine ⟨of_decide_eq_true hnd, hself, hns_p, hns_r, ?_, ?_, hret, hacyc⟩
  · intro p hp; rcases houtl p hp with ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · intro ρ hρ
    rcases hper ρ hρ with ⟨⟨⟨⟨ho, hch⟩, hcl⟩, hdm_p⟩, hdm_r⟩
    exact ⟨ho, hch, hcl, hdm_p, hdm_r⟩

theorem wellShapedDagSig_params_noDeepAdtShr {regions : List RegionVar}
    {paramTys : List Ty} {retTy : Ty} {outlives : List (RegionVar × RegionVar)}
    (hne : ¬ (nestedInnerRegionsDagOf regions paramTys retTy = [] ∧ outlives = []))
    (hws : wellShapedDagSig regions paramTys retTy outlives = Bool.true) :
    ∀ τ ∈ paramTys, τ.noDeepAdtShr = Bool.true := by
  have hne_b : ((nestedInnerRegionsDagOf regions paramTys retTy).isEmpty && outlives.isEmpty) = Bool.false := by
    cases h1 : nestedInnerRegionsDagOf regions paramTys retTy <;> cases h2 : outlives
    · exact absurd ⟨h1, h2⟩ hne
    · simp
    · simp
    · simp
  simp only [wellShapedDagSig, hne_b, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, List.all_eq_true] at hws
  exact hws.1.1.1.1.1.2

end WellShapedDagSigAccessors

/-! ## 3. General-DAG Region-Abstraction Builder (`buildDagAbsList`) -/

/-- Look up the `AbsId` assigned to region `ρ` in an `(AbsId × RegionVar)` table. -/
def lookupDagAbsId? (pairs : List (AbsId × RegionVar)) (ρ : RegionVar) : Option AbsId :=
  pairs.findSome? (fun (id, r) => if r == ρ then some id else none)

private theorem lookupDagAbsId?_of_mem {absIds : List AbsId} {rs : List RegionVar}
    (hlen : absIds.length = rs.length) (hnd : rs.Nodup) {ρ : RegionVar} (hρ : ρ ∈ rs) :
    ∃ aid ∈ absIds, lookupDagAbsId? (absIds.zip rs) ρ = some aid := by
  induction rs generalizing absIds with
  | nil => cases hρ
  | cons r rs ih =>
    cases absIds with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hρ with rfl | htl
      · exact ⟨a, List.mem_cons_self, by simp [lookupDagAbsId?]⟩
      · obtain ⟨aid, haid, hlk⟩ := ih hlen hnd.2 htl
        have hne : (r == ρ) = Bool.false := beq_false_of_ne (fun h => hnd.1 (h ▸ htl))
        refine ⟨aid, List.mem_cons_of_mem _ haid, ?_⟩
        dsimp only [lookupDagAbsId?] at hlk ⊢
        rw [List.zip_cons_cons, List.findSome?_cons]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact hlk

private theorem lookupDagAbsId?_some_iff {absIds : List AbsId} {rs : List RegionVar}
    (hlen : absIds.length = rs.length) (hnd : rs.Nodup) {ρ : RegionVar} {aid : AbsId} :
    lookupDagAbsId? (absIds.zip rs) ρ = some aid ↔
      ∃ i, ∃ hi : i < rs.length, rs[i] = ρ ∧ absIds[i]'(hlen ▸ hi) = aid := by
  induction rs generalizing absIds with
  | nil =>
    cases absIds <;> simp [lookupDagAbsId?]
  | cons r rs ih =>
    cases absIds with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnd
      constructor
      · intro hlk
        by_cases hρ : (r == ρ) = Bool.true
        · have hreq : r = ρ := beq_iff_eq.mp hρ
          have ha_eq : a = aid := by
            dsimp only [lookupDagAbsId?] at hlk
            rw [List.zip_cons_cons, List.findSome?_cons] at hlk
            simp only [hρ, ↓reduceIte, Option.some.injEq] at hlk
            exact hlk
          exact ⟨0, Nat.zero_lt_succ _, hreq, ha_eq⟩
        · have hrf : (r == ρ) = Bool.false := Bool.eq_false_iff.mpr hρ
          have hlk' : lookupDagAbsId? (as.zip rs) ρ = some aid := by
            dsimp only [lookupDagAbsId?] at hlk ⊢
            rw [List.zip_cons_cons, List.findSome?_cons] at hlk
            simpa [hrf] using hlk
          obtain ⟨i, hi, hr, ha⟩ := (ih hlen hnd.2).mp hlk'
          exact ⟨i + 1, Nat.succ_lt_succ hi, hr, ha⟩
      · rintro ⟨i, hi, hr, ha⟩
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hr ha
          simp [lookupDagAbsId?, hr, ha]
        | succ i' =>
          simp only [List.getElem_cons_succ] at hr ha
          have hne : (r == ρ) = Bool.false := beq_false_of_ne (fun h => hnd.1 (h ▸ hr ▸ List.getElem_mem _))
          have htl := (ih hlen hnd.2).mpr ⟨i', Nat.lt_of_succ_lt_succ hi, hr, ha⟩
          dsimp only [lookupDagAbsId?] at htl ⊢
          rw [List.zip_cons_cons, List.findSome?_cons]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact htl

/-- Build the Stage 2b general-DAG region-abstraction list for `(regions, nestedInner, outlives)`:
    - for `ρ ∉ nestedInner`: one `main_ρ` waiting on non-redundant `outlivesChildrenFor` and
      emitting `nestEdgesOut ++ outlEdgesOut`;
    - for `ρ ∈ nestedInner`: `[pipe_ρ, main_ρ]` where `pipe_ρ` waits on `(outerOf ρ).filterMap main`
      (`edgeOutTys := [(id_main ρ, pipeChildTys ρ)]`), and `main_ρ` waits on
      `id_pipe ρ :: outlivesWaits` and emits `nestEdgesOut ++ outlEdgesOut` (supporting
      depth ≥ 3 intermediate regions, multi-outer, multi-inner, and sibling `outlives`!). -/
def buildDagAbsList (regions nestedInner : List RegionVar)
    (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar)
    (outlives : List (RegionVar × RegionVar))
    (pipeVals : RegionVar → List Val)
    (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val)
    (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy := fun _ => [])
    (outerEdgeTys : RegionVar → RegionVar → List DataTy := fun _ _ => [])
    (outlivesEdgeTys : RegionVar → RegionVar → List DataTy := fun _ _ => [])
    (noPureShr : Bool := Bool.false) : List RegionAbs :=
  let mainPairs := absIds.zip regions
  let pipePairs := pipeIds.zip nestedInner
  regions.flatMap fun ρ =>
    let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
    let nestEdgesOut := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
      (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
    let outlEdgesOut :=
      (regions.filter (fun r_long => (outlivesChildrenFor regions nestedInner outerOf outlives r_long).contains ρ)).filterMap
        fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlivesEdgeTys ρ r_long)
    let mainWaitsOutl := (outlivesChildrenFor regions nestedInner outerOf outlives ρ).filterMap
      (lookupDagAbsId? mainPairs)
    if nestedInner.contains ρ then
      let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
      let pipeWaits := ((outerOf ρ).filter (fun ρ' => regions.contains ρ')).filterMap
        (lookupDagAbsId? mainPairs)
      [ { absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
          waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)],
          noPureShr := noPureShr },
        { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
          waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
          noPureShr := noPureShr } ]
    else
      [ { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
          waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
          noPureShr := noPureShr } ]

theorem mem_buildDagAbsList_noPureShr
    (regions nestedInner : List RegionVar)
    (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar)
    (outlives : List (RegionVar × RegionVar))
    (pipeVals : RegionVar → List Val) (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy)
    (outerEdgeTys : RegionVar → RegionVar → List DataTy)
    (outlivesEdgeTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool) :
    ∀ A ∈ buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr,
      A.noPureShr = noPureShr := by
  intro A hA
  simp only [buildDagAbsList, List.mem_flatMap] at hA
  rcases hA with ⟨ρ, _, hmem⟩
  split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  · rcases hmem with rfl | rfl <;> rfl
  · subst hmem; rfl

private theorem nodup_getElem_inj_dag {α : Type _} :
    ∀ {xs : List α}, xs.Nodup → ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      xs[i] = xs[j] → i = j
  | [], _, i, _, hi, _, _ => by cases hi
  | _ :: _, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    exfalso
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact hnd.1 (heq ▸ List.getElem_mem _)
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    exfalso
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact hnd.1 (heq.symm ▸ List.getElem_mem _)
  | _ :: _, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_succ] at heq
    exact congrArg Nat.succ (nodup_getElem_inj_dag hnd.2 (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hj) heq)

theorem buildDagAbsList_nodup_absId
    (regions nestedInner : List RegionVar)
    (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar)
    (outlives : List (RegionVar × RegionVar))
    (pipeVals : RegionVar → List Val) (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy)
    (outerEdgeTys : RegionVar → RegionVar → List DataTy)
    (outlivesEdgeTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool)
    (hndReg : regions.Nodup) (_hsub : ∀ ρ ∈ nestedInner, ρ ∈ regions)
    (hndNi : nestedInner.Nodup)
    (hlenMain : absIds.length = regions.length)
    (hlenPipe : pipeIds.length = nestedInner.length)
    (hnodupAll : (absIds ++ pipeIds).Nodup) :
    let As := buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr
    (As.map RegionAbs.absId).Nodup ∧
    (∀ A ∈ As, A.absId ∈ absIds ++ pipeIds) := by
  have hnd_a : absIds.Nodup := (List.nodup_append.mp hnodupAll).1
  have hnd_p : pipeIds.Nodup := (List.nodup_append.mp hnodupAll).2.1
  have hdisj_ap : ∀ id ∈ absIds, id ∉ pipeIds := fun id hid hmem =>
    (List.nodup_append.mp hnodupAll).2.2 id hid id hmem rfl
  have hinj_m : ∀ {r₁ r₂ aid}, r₁ ∈ regions → r₂ ∈ regions →
      lookupDagAbsId? (absIds.zip regions) r₁ = some aid →
      lookupDagAbsId? (absIds.zip regions) r₂ = some aid → r₁ = r₂ := by
    intro r₁ r₂ aid _ _ h1 h2
    obtain ⟨i₁, hi₁, hri₁, hai₁⟩ := (lookupDagAbsId?_some_iff hlenMain hndReg).mp h1
    obtain ⟨i₂, hi₂, hri₂, hai₂⟩ := (lookupDagAbsId?_some_iff hlenMain hndReg).mp h2
    have hidx : i₁ = i₂ := nodup_getElem_inj_dag hnd_a (hlenMain ▸ hi₁) (hlenMain ▸ hi₂) (hai₁.trans hai₂.symm)
    subst hidx; exact hri₁.symm.trans hri₂
  have hinj_p : ∀ {r₁ r₂ aid}, r₁ ∈ nestedInner → r₂ ∈ nestedInner →
      lookupDagAbsId? (pipeIds.zip nestedInner) r₁ = some aid →
      lookupDagAbsId? (pipeIds.zip nestedInner) r₂ = some aid → r₁ = r₂ := by
    intro r₁ r₂ aid _ _ h1 h2
    obtain ⟨i₁, hi₁, hri₁, hai₁⟩ := (lookupDagAbsId?_some_iff hlenPipe hndNi).mp h1
    obtain ⟨i₂, hi₂, hri₂, hai₂⟩ := (lookupDagAbsId?_some_iff hlenPipe hndNi).mp h2
    have hidx : i₁ = i₂ := nodup_getElem_inj_dag hnd_p (hlenPipe ▸ hi₁) (hlenPipe ▸ hi₂) (hai₁.trans hai₂.symm)
    subst hidx; exact hri₁.symm.trans hri₂
  let perReg : RegionVar → List RegionAbs := fun ρ =>
    let mainPairs := absIds.zip regions
    let pipePairs := pipeIds.zip nestedInner
    let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
    let nestEdgesOut := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
      (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
    let outlEdgesOut :=
      (regions.filter (fun r_long => (outlivesChildrenFor regions nestedInner outerOf outlives r_long).contains ρ)).filterMap
        fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlivesEdgeTys ρ r_long)
    let mainWaitsOutl := (outlivesChildrenFor regions nestedInner outerOf outlives ρ).filterMap
      (lookupDagAbsId? mainPairs)
    if nestedInner.contains ρ then
      let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
      let pipeWaits := ((outerOf ρ).filter (fun ρ' => regions.contains ρ')).filterMap
        (lookupDagAbsId? mainPairs)
      [ { absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
          waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)],
          noPureShr := noPureShr },
        { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
          waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
          noPureShr := noPureShr } ]
    else
      [ { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
          waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
          noPureShr := noPureShr } ]
  have hmem_all : ∀ A ∈ regions.flatMap perReg, A.absId ∈ absIds ++ pipeIds := by
    intro A hA
    obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hA
    obtain ⟨id_m, hid_m, hlk_m⟩ := lookupDagAbsId?_of_mem hlenMain hndReg hρ
    dsimp only [perReg] at hmem
    split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    · rename_i hni
      have hρ_ni := List.contains_iff_mem.mp hni
      obtain ⟨id_p, hid_p, hlk_p⟩ := lookupDagAbsId?_of_mem hlenPipe hndNi hρ_ni
      rcases hmem with rfl | rfl
      · dsimp only; rw [hlk_p]; exact List.mem_append_right _ hid_p
      · dsimp only; rw [hlk_m]; exact List.mem_append_left _ hid_m
    · subst hmem; dsimp only; rw [hlk_m]; exact List.mem_append_left _ hid_m
  have hnodup_map : ∀ {rs : List RegionVar}, rs.Nodup → (∀ ρ ∈ rs, ρ ∈ regions) →
      ((rs.flatMap perReg).map RegionAbs.absId).Nodup := by
    intro rs hrs hsub_rs
    induction rs with
    | nil => simp
    | cons r rs ih =>
      rw [List.nodup_cons] at hrs
      have hr_reg := hsub_rs r List.mem_cons_self
      have htail := ih hrs.2 fun x hx => hsub_rs x (List.mem_cons_of_mem _ hx)
      obtain ⟨id_m, hid_m, hlk_m⟩ := lookupDagAbsId?_of_mem hlenMain hndReg hr_reg
      rw [List.flatMap_cons, List.map_append]
      refine List.nodup_append.mpr ⟨?_, htail, ?_⟩
      · dsimp only [perReg]
        split
        · rename_i hni
          obtain ⟨id_p, hid_p, hlk_p⟩ :=
            lookupDagAbsId?_of_mem hlenPipe hndNi (List.contains_iff_mem.mp hni)
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
            List.nodup_nil, and_true, hlk_p, hlk_m]
          dsimp only [Option.getD]
          refine ⟨fun hEq => hdisj_ap id_m hid_m (hEq ▸ hid_p), by simp⟩
        · simp
      · intro id₁ h₁ id₂ h₂ heq
        subst heq
        obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp h₁
        obtain ⟨A₂, hA₂, hA₂_eq⟩ := List.mem_map.mp h₂
        obtain ⟨r₂, hr₂_rs, hA₂_in⟩ := List.mem_flatMap.mp hA₂
        have hr₂_reg := hsub_rs r₂ (List.mem_cons_of_mem _ hr₂_rs)
        have hne_r : r ≠ r₂ := fun h => hrs.1 (h ▸ hr₂_rs)
        obtain ⟨id_m₂, hid_m₂, hlk_m₂⟩ := lookupDagAbsId?_of_mem hlenMain hndReg hr₂_reg
        dsimp only [perReg] at hA₁ hA₂_in
        split at hA₁ <;> split at hA₂_in
        · rename_i hni₁ hni₂
          obtain ⟨id_p₁, hid_p₁, hlk_p₁⟩ := lookupDagAbsId?_of_mem hlenPipe hndNi (List.contains_iff_mem.mp hni₁)
          obtain ⟨id_p₂, hid_p₂, hlk_p₂⟩ := lookupDagAbsId?_of_mem hlenPipe hndNi (List.contains_iff_mem.mp hni₂)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hA₁ hA₂_in
          rcases hA₁ with rfl | rfl <;> rcases hA₂_in with rfl | rfl <;> dsimp only at hA₂_eq
          · rw [hlk_p₁, hlk_p₂] at hA₂_eq; dsimp only [Option.getD] at hA₂_eq
            exact hne_r (hinj_p (List.contains_iff_mem.mp hni₁) (List.contains_iff_mem.mp hni₂)
              hlk_p₁ (hA₂_eq ▸ hlk_p₂))
          · rw [hlk_p₁, hlk_m₂] at hA₂_eq; dsimp only [Option.getD] at hA₂_eq
            exact hdisj_ap id_m₂ hid_m₂ (hA₂_eq ▸ hid_p₁)
          · rw [hlk_m, hlk_p₂] at hA₂_eq; dsimp only [Option.getD] at hA₂_eq
            exact hdisj_ap id_m hid_m (hA₂_eq.symm ▸ hid_p₂)
          · rw [hlk_m, hlk_m₂] at hA₂_eq; dsimp only [Option.getD] at hA₂_eq
            exact hne_r (hinj_m hr_reg hr₂_reg hlk_m (hA₂_eq ▸ hlk_m₂))
        · rename_i hni₁ _
          obtain ⟨id_p₁, hid_p₁, hlk_p₁⟩ := lookupDagAbsId?_of_mem hlenPipe hndNi (List.contains_iff_mem.mp hni₁)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hA₁
          simp only [List.mem_singleton] at hA₂_in; subst hA₂_in
          rcases hA₁ with rfl | rfl <;> dsimp only at hA₂_eq
          · rw [hlk_p₁, hlk_m₂] at hA₂_eq; dsimp only [Option.getD] at hA₂_eq
            exact hdisj_ap id_m₂ hid_m₂ (hA₂_eq ▸ hid_p₁)
          · rw [hlk_m, hlk_m₂] at hA₂_eq; dsimp only [Option.getD] at hA₂_eq
            exact hne_r (hinj_m hr_reg hr₂_reg hlk_m (hA₂_eq ▸ hlk_m₂))
        · rename_i _ hni₂
          obtain ⟨id_p₂, hid_p₂, hlk_p₂⟩ := lookupDagAbsId?_of_mem hlenPipe hndNi (List.contains_iff_mem.mp hni₂)
          simp only [List.mem_singleton] at hA₁; subst hA₁
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hA₂_in
          rcases hA₂_in with rfl | rfl <;> dsimp only at hA₂_eq
          · rw [hlk_m, hlk_p₂] at hA₂_eq; dsimp only [Option.getD] at hA₂_eq
            exact hdisj_ap id_m hid_m (hA₂_eq.symm ▸ hid_p₂)
          · rw [hlk_m, hlk_m₂] at hA₂_eq; dsimp only [Option.getD] at hA₂_eq
            exact hne_r (hinj_m hr_reg hr₂_reg hlk_m (hA₂_eq ▸ hlk_m₂))
        · simp only [List.mem_singleton] at hA₁ hA₂_in; subst hA₁; subst hA₂_in
          dsimp only at hA₂_eq; rw [hlk_m, hlk_m₂] at hA₂_eq; dsimp only [Option.getD] at hA₂_eq
          exact hne_r (hinj_m hr_reg hr₂_reg hlk_m (hA₂_eq ▸ hlk_m₂))
  exact ⟨hnodup_map hndReg (fun _ h => h), hmem_all⟩

theorem buildDagAbsList_waitsOn_ranked
    (regions nestedInner : List RegionVar)
    (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar)
    (outlives : List (RegionVar × RegionVar))
    (pipeVals : RegionVar → List Val) (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy)
    (outerEdgeTys : RegionVar → RegionVar → List DataTy)
    (outlivesEdgeTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool)
    (hndReg : regions.Nodup) (hsub : ∀ ρ ∈ nestedInner, ρ ∈ regions)
    (hndNi : nestedInner.Nodup)
    (hlenMain : absIds.length = regions.length)
    (hlenPipe : pipeIds.length = nestedInner.length)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hacyc : isDagAcyclic regions nestedInner outerOf outlives = Bool.true) :
    let As := buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr
    (∀ A ∈ As, ∀ w ∈ A.waitsOn, ∃ B ∈ As, B.absId = w) ∧
    (∃ rank : AbsId → Nat, ∀ A ∈ As, ∀ w ∈ A.waitsOn, rank w < rank A.absId) := by
  classical
  have hnd_a : absIds.Nodup := (List.nodup_append.mp hnodupAll).1
  have hnd_p : pipeIds.Nodup := (List.nodup_append.mp hnodupAll).2.1
  have hdisj_ap : ∀ id ∈ absIds, id ∉ pipeIds := fun id hid hmem =>
    (List.nodup_append.mp hnodupAll).2.2 id hid id hmem rfl
  obtain ⟨nodeRank, hnodeRank⟩ := exists_rank_of_isDagAcyclic hacyc
  let As := buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
    pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr
  have hmem_main : ∀ ρ ∈ regions,
      ∃ A ∈ As, A.absId = (lookupDagAbsId? (absIds.zip regions) ρ).getD 0 := by
    intro ρ hρ
    let mainPairs := absIds.zip regions
    let pipePairs := pipeIds.zip nestedInner
    let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
    let nestEdgesOut := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
      (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
    let outlEdgesOut :=
      (regions.filter (fun r_long => (outlivesChildrenFor regions nestedInner outerOf outlives r_long).contains ρ)).filterMap
        fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlivesEdgeTys ρ r_long)
    let mainWaitsOutl := (outlivesChildrenFor regions nestedInner outerOf outlives ρ).filterMap
      (lookupDagAbsId? mainPairs)
    by_cases hni : nestedInner.contains ρ = Bool.true
    · let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
      let A_m : RegionAbs :=
        { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
          waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
          noPureShr := noPureShr }
      refine ⟨A_m, ?_, rfl⟩
      dsimp only [As, buildDagAbsList]
      refine List.mem_flatMap.mpr ⟨ρ, hρ, ?_⟩
      simp only [hni, ↓reduceIte]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · let A_m : RegionAbs :=
        { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
          waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
          noPureShr := noPureShr }
      refine ⟨A_m, ?_, rfl⟩
      dsimp only [As, buildDagAbsList]
      refine List.mem_flatMap.mpr ⟨ρ, hρ, ?_⟩
      have hnf : nestedInner.contains ρ = Bool.false := Bool.eq_false_iff.mpr hni
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_cons_self
  have hmem_pipe : ∀ ρ ∈ nestedInner,
      ∃ A ∈ As, A.absId = (lookupDagAbsId? (pipeIds.zip nestedInner) ρ).getD 0 := by
    intro ρ hρ
    let mainPairs := absIds.zip regions
    let pipePairs := pipeIds.zip nestedInner
    let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
    let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
    let pipeWaits := ((outerOf ρ).filter (fun ρ' => regions.contains ρ')).filterMap
      (lookupDagAbsId? mainPairs)
    let A_p : RegionAbs :=
      { absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
        waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)],
        noPureShr := noPureShr }
    refine ⟨A_p, ?_, rfl⟩
    dsimp only [As, buildDagAbsList]
    refine List.mem_flatMap.mpr ⟨ρ, hsub ρ hρ, ?_⟩
    have hni : nestedInner.contains ρ = Bool.true := List.contains_iff_mem.mpr hρ
    simp only [hni, ↓reduceIte]
    exact List.mem_cons_self
  have htargets : ∀ A ∈ As, ∀ w ∈ A.waitsOn, ∃ B ∈ As, B.absId = w := by
    intro A hA w hw
    dsimp only [As, buildDagAbsList] at hA
    obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hA
    by_cases hni : nestedInner.contains ρ
    · simp only [hni, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · simp only [List.mem_filterMap] at hw
        obtain ⟨ρ', hρ', hlk'⟩ := hw
        have hρ'_reg : ρ' ∈ regions := List.contains_iff_mem.mp (List.mem_filter.mp hρ').2
        obtain ⟨B, hB, hBid⟩ := hmem_main ρ' hρ'_reg
        exact ⟨B, hB, by rw [hBid, hlk']; rfl⟩
      · rcases List.mem_cons.mp hw with rfl | hw_outl
        · exact hmem_pipe ρ (List.contains_iff_mem.mp hni)
        · simp only [List.mem_filterMap] at hw_outl
          obtain ⟨rs, hrs, hlk_s⟩ := hw_outl
          have hrs_reg : rs ∈ regions := by
            simp only [outlivesChildrenFor, List.mem_eraseDups, List.mem_filterMap] at hrs
            obtain ⟨⟨_, _⟩, _, hif⟩ := hrs
            split at hif <;> simp_all
          obtain ⟨B, hB, hBid⟩ := hmem_main rs hrs_reg
          exact ⟨B, hB, by rw [hBid, hlk_s]; rfl⟩
    · simp only [hni, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hmem
      subst hmem; dsimp only at hw
      simp only [List.mem_filterMap] at hw
      obtain ⟨rs, hrs, hlk_s⟩ := hw
      have hrs_reg : rs ∈ regions := by
        simp only [outlivesChildrenFor, List.mem_eraseDups, List.mem_filterMap] at hrs
        obtain ⟨⟨_, _⟩, _, hif⟩ := hrs
        split at hif <;> simp_all
      obtain ⟨B, hB, hBid⟩ := hmem_main rs hrs_reg
      exact ⟨B, hB, by rw [hBid, hlk_s]; rfl⟩
  refine ⟨htargets, ?_⟩
  let absRank : AbsId → Nat := fun id =>
    match regions.find? (fun ρ => lookupDagAbsId? (absIds.zip regions) ρ == some id) with
    | some ρ => nodeRank (ρ, Bool.false)
    | none =>
      match nestedInner.find? (fun ρ => lookupDagAbsId? (pipeIds.zip nestedInner) ρ == some id) with
      | some ρ => nodeRank (ρ, Bool.true)
      | none => 0
  have hinj_m : ∀ {r₁ r₂ aid}, r₁ ∈ regions → r₂ ∈ regions →
      lookupDagAbsId? (absIds.zip regions) r₁ = some aid →
      lookupDagAbsId? (absIds.zip regions) r₂ = some aid → r₁ = r₂ := by
    intro r₁ r₂ aid _ _ h1 h2
    obtain ⟨i₁, hi₁, hri₁, hai₁⟩ := (lookupDagAbsId?_some_iff hlenMain hndReg).mp h1
    obtain ⟨i₂, hi₂, hri₂, hai₂⟩ := (lookupDagAbsId?_some_iff hlenMain hndReg).mp h2
    have hidx : i₁ = i₂ := nodup_getElem_inj_dag hnd_a (hlenMain ▸ hi₁) (hlenMain ▸ hi₂) (hai₁.trans hai₂.symm)
    subst hidx; exact hri₁.symm.trans hri₂
  have hinj_p : ∀ {r₁ r₂ aid}, r₁ ∈ nestedInner → r₂ ∈ nestedInner →
      lookupDagAbsId? (pipeIds.zip nestedInner) r₁ = some aid →
      lookupDagAbsId? (pipeIds.zip nestedInner) r₂ = some aid → r₁ = r₂ := by
    intro r₁ r₂ aid _ _ h1 h2
    obtain ⟨i₁, hi₁, hri₁, hai₁⟩ := (lookupDagAbsId?_some_iff hlenPipe hndNi).mp h1
    obtain ⟨i₂, hi₂, hri₂, hai₂⟩ := (lookupDagAbsId?_some_iff hlenPipe hndNi).mp h2
    have hidx : i₁ = i₂ := nodup_getElem_inj_dag hnd_p (hlenPipe ▸ hi₁) (hlenPipe ▸ hi₂) (hai₁.trans hai₂.symm)
    subst hidx; exact hri₁.symm.trans hri₂
  have hrank_main : ∀ ρ ∈ regions,
      absRank ((lookupDagAbsId? (absIds.zip regions) ρ).getD 0) = nodeRank (ρ, Bool.false) := by
    intro ρ hρ
    obtain ⟨id_m, _, heq_m⟩ := lookupDagAbsId?_of_mem hlenMain hndReg hρ
    have hfind : regions.find? (fun r => lookupDagAbsId? (absIds.zip regions) r == some id_m) = some ρ := by
      cases hf : regions.find? (fun r => lookupDagAbsId? (absIds.zip regions) r == some id_m) with
      | none => exfalso; have := List.find?_eq_none.mp hf ρ hρ; simp [heq_m] at this
      | some ρ₀ =>
        have hpred : lookupDagAbsId? (absIds.zip regions) ρ₀ = some id_m := by
          have hfs := List.find?_some hf; simp only [beq_iff_eq] at hfs; exact hfs
        have hreq := hinj_m (List.mem_of_find?_eq_some hf) hρ hpred heq_m
        subst hreq; rfl
    dsimp only [absRank]; rw [heq_m]; dsimp only [Option.getD]; rw [hfind]
  have hrank_pipe : ∀ ρ ∈ nestedInner,
      absRank ((lookupDagAbsId? (pipeIds.zip nestedInner) ρ).getD 0) = nodeRank (ρ, Bool.true) := by
    intro ρ hρ
    obtain ⟨id_p, hid_p, heq_p⟩ := lookupDagAbsId?_of_mem hlenPipe hndNi hρ
    have hnone : regions.find? (fun r => lookupDagAbsId? (absIds.zip regions) r == some id_p) = none := by
      apply List.find?_eq_none.mpr; intro r hr
      simp only [beq_iff_eq]; intro hcon
      obtain ⟨id_m, hid_m, heq_m⟩ := lookupDagAbsId?_of_mem hlenMain hndReg hr
      rw [heq_m] at hcon
      exact hdisj_ap id_m hid_m ((Option.some.inj hcon).symm ▸ hid_p)
    have hfind : nestedInner.find? (fun r => lookupDagAbsId? (pipeIds.zip nestedInner) r == some id_p) = some ρ := by
      cases hf : nestedInner.find? (fun r => lookupDagAbsId? (pipeIds.zip nestedInner) r == some id_p) with
      | none => exfalso; have := List.find?_eq_none.mp hf ρ hρ; simp [heq_p] at this
      | some ρ₀ =>
        have hpred : lookupDagAbsId? (pipeIds.zip nestedInner) ρ₀ = some id_p := by
          have hfs := List.find?_some hf; simp only [beq_iff_eq] at hfs; exact hfs
        have hreq := hinj_p (List.mem_of_find?_eq_some hf) hρ hpred heq_p
        subst hreq; rfl
    dsimp only [absRank]; rw [heq_p]; dsimp only [Option.getD]; rw [hnone, hfind]
  have hmem_dag_main : ∀ ρ ∈ regions, (ρ, Bool.false) ∈ dagNodeList regions nestedInner := fun ρ hρ => by
    dsimp only [dagNodeList]; refine List.mem_flatMap.mpr ⟨ρ, hρ, ?_⟩
    by_cases h : nestedInner.contains ρ = Bool.true
    · simp only [h, ↓reduceIte]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · have hf : nestedInner.contains ρ = Bool.false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_self
  have hmem_dag_pipe : ∀ ρ ∈ nestedInner, (ρ, Bool.true) ∈ dagNodeList regions nestedInner := fun ρ hρ => by
    dsimp only [dagNodeList]; refine List.mem_flatMap.mpr ⟨ρ, hsub ρ hρ, ?_⟩
    have ht : nestedInner.contains ρ = Bool.true := List.contains_iff_mem.mpr hρ
    simp only [ht, ↓reduceIte]; exact List.mem_cons_self
  refine ⟨absRank, fun A hA w hw => ?_⟩
  dsimp only [As, buildDagAbsList] at hA
  obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hA
  by_cases hni : nestedInner.contains ρ = Bool.true
  · have hρ_ni := List.contains_iff_mem.mp hni
    simp only [hni, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simp only [List.mem_filterMap] at hw
      obtain ⟨ρ', hρ', hlk'⟩ := hw
      have hρ'_reg : ρ' ∈ regions := List.contains_iff_mem.mp (List.mem_filter.mp hρ').2
      obtain ⟨i, hi, rfl, hxi⟩ := (lookupDagAbsId?_some_iff hlenMain hndReg).mp hlk'
      have hpred : (regions[i], Bool.false) ∈ dagPredsOfNode regions nestedInner outerOf outlives (ρ, Bool.true) := by
        dsimp only [dagPredsOfNode]
        simp only [↓reduceIte, List.mem_map]
        exact ⟨regions[i], hρ', rfl⟩
      have hlt := hnodeRank (ρ, Bool.true) (hmem_dag_pipe ρ hρ_ni) (regions[i], Bool.false)
        hpred (hmem_dag_main _ hρ'_reg)
      rw [hrank_pipe ρ hρ_ni]
      have hrm := hrank_main regions[i] hρ'_reg
      rw [hlk'] at hrm; dsimp only [Option.getD] at hrm ⊢; omega
    · rcases List.mem_cons.mp hw with rfl | hw_outl
      · have hpred : (ρ, Bool.true) ∈ dagPredsOfNode regions nestedInner outerOf outlives (ρ, Bool.false) := by
          dsimp only [dagPredsOfNode]
          simp only [Bool.false_eq_true, ↓reduceIte, hni, List.mem_append, List.mem_singleton, true_or]
        have hlt := hnodeRank (ρ, Bool.false) (hmem_dag_main ρ hρ) (ρ, Bool.true)
          hpred (hmem_dag_pipe ρ hρ_ni)
        rw [hrank_main ρ hρ, hrank_pipe ρ hρ_ni]; exact hlt
      · simp only [List.mem_filterMap] at hw_outl
        obtain ⟨rs, hrs, hlk_s⟩ := hw_outl
        have hrs_reg : rs ∈ regions := by
          simp only [outlivesChildrenFor, List.mem_eraseDups, List.mem_filterMap] at hrs
          obtain ⟨⟨rl, rs'⟩, _, hif⟩ := hrs
          by_cases hc : (rl == ρ && regions.contains rs' && rs' != ρ &&
              !(nestedInner.contains ρ && (outerOf ρ).contains rs')) = Bool.true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at hif
            subst hif
            simp only [Bool.and_eq_true] at hc
            exact List.contains_iff_mem.mp hc.1.1.2
          · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at hif
            cases hif
        obtain ⟨i, hi, rfl, hxi⟩ := (lookupDagAbsId?_some_iff hlenMain hndReg).mp hlk_s
        have hpred : (regions[i], Bool.false) ∈ dagPredsOfNode regions nestedInner outerOf outlives (ρ, Bool.false) := by
          dsimp only [dagPredsOfNode]
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map]
          exact .inr ⟨regions[i], hrs, rfl⟩
        have hlt := hnodeRank (ρ, Bool.false) (hmem_dag_main ρ hρ) (regions[i], Bool.false)
          hpred (hmem_dag_main _ hrs_reg)
        rw [hrank_main ρ hρ]
        have hrm := hrank_main regions[i] hrs_reg
        rw [hlk_s] at hrm; dsimp only [Option.getD] at hrm ⊢; omega
  · have hnf : nestedInner.contains ρ = Bool.false := Bool.eq_false_iff.mpr hni
    simp only [hnf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hmem
    subst hmem; dsimp only at hw
    simp only [List.mem_filterMap] at hw
    obtain ⟨rs, hrs, hlk_s⟩ := hw
    have hrs_reg : rs ∈ regions := by
      simp only [outlivesChildrenFor, List.mem_eraseDups, List.mem_filterMap] at hrs
      obtain ⟨⟨rl, rs'⟩, _, hif⟩ := hrs
      by_cases hc : (rl == ρ && regions.contains rs' && rs' != ρ &&
          !(nestedInner.contains ρ && (outerOf ρ).contains rs')) = Bool.true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hif
        subst hif
        simp only [Bool.and_eq_true] at hc
        exact List.contains_iff_mem.mp hc.1.1.2
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at hif
        cases hif
    obtain ⟨i, hi, rfl, hxi⟩ := (lookupDagAbsId?_some_iff hlenMain hndReg).mp hlk_s
    have hpred : (regions[i], Bool.false) ∈ dagPredsOfNode regions nestedInner outerOf outlives (ρ, Bool.false) := by
      dsimp only [dagPredsOfNode]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map]
      exact .inr ⟨regions[i], hrs, rfl⟩
    have hlt := hnodeRank (ρ, Bool.false) (hmem_dag_main ρ hρ) (regions[i], Bool.false)
      hpred (hmem_dag_main _ hrs_reg)
    rw [hrank_main ρ hρ]
    have hrm := hrank_main regions[i] hrs_reg
    rw [hlk_s] at hrm; dsimp only [Option.getD] at hrm ⊢; omega

/-! ## 4. General-DAG Projection & Argument-Typing Judgments (`nestedMutShapeOk`) -/

/-- Whether loan identifier `ℓ` appears in `A ρ` for any `ρ`. -/
def AbsMapDag.containsLoan (A : RegionVar → List Val × List AbsProj) (ℓ : Loan) : Prop :=
  ∃ ρ, (∃ w ∈ (A ρ).1, w.containsLoan ℓ = Bool.true) ∨
       (∃ p ∈ (A ρ).2, p.containsLoan ℓ = Bool.true)

/-- Whether symbolic value `σ` appears in `A ρ` for any `ρ`. -/
def AbsMapDag.containsSym (A : RegionVar → List Val × List AbsProj) (σ : SymId) : Prop :=
  ∃ ρ, (∃ w ∈ (A ρ).1, w.containsSym σ = Bool.true) ∨
       (∃ p ∈ (A ρ).2, p.containsSym σ = Bool.true)

/-- Whether loan `ℓ` appears in a pipe projector map `P`. -/
def PipeProjMapDag.containsLoan (P : RegionVar → List AbsProj) (ℓ : Loan) : Prop :=
  ∃ ρ, ∃ p ∈ P ρ, p.containsLoan ℓ = Bool.true

/-- Whether symbolic ID `σ` appears in a pipe projector map `P`. -/
def PipeProjMapDag.containsSym (P : RegionVar → List AbsProj) (σ : SymId) : Prop :=
  ∃ ρ, ∃ p ∈ P ρ, p.containsSym σ = Bool.true

/-- Disjointness of generated symbolic and loan IDs between two `ProjOutputDag` derivations. -/
def DisjProjOutputDag (v₀ : Val) (A₀ : RegionVar → List Val × List AbsProj) (P₀ : RegionVar → List AbsProj)
    (v₁ : Val) (A₁ : RegionVar → List Val × List AbsProj) (P₁ : RegionVar → List AbsProj) : Prop :=
  (∀ σ, (v₀.containsSym σ = Bool.true ∨ AbsMapDag.containsSym A₀ σ ∨ PipeProjMapDag.containsSym P₀ σ) →
    v₁.containsSym σ = Bool.false ∧ ¬ AbsMapDag.containsSym A₁ σ ∧ ¬ PipeProjMapDag.containsSym P₁ σ) ∧
  (∀ ℓ, (v₀.containsLoan ℓ = Bool.true ∨ AbsMapDag.containsLoan A₀ ℓ ∨ PipeProjMapDag.containsLoan P₀ ℓ) →
    v₁.containsLoan ℓ = Bool.false ∧ ¬ AbsMapDag.containsLoan A₁ ℓ ∧ ¬ PipeProjMapDag.containsLoan P₁ ℓ)

/-- Disjointness between a head `ProjOutputDag` and tail `ProjOutputDagList`. -/
def DisjProjOutputDagList (v₀ : Val) (A₀ : RegionVar → List Val × List AbsProj) (P₀ : RegionVar → List AbsProj)
    (vs₁ : List Val) (A₁ : RegionVar → List Val × List AbsProj) (P₁ : RegionVar → List AbsProj) : Prop :=
  (∀ σ, (v₀.containsSym σ = Bool.true ∨ AbsMapDag.containsSym A₀ σ ∨ PipeProjMapDag.containsSym P₀ σ) →
    (vs₁.any (fun v => v.containsSym σ)) = Bool.false ∧ ¬ AbsMapDag.containsSym A₁ σ ∧ ¬ PipeProjMapDag.containsSym P₁ σ) ∧
  (∀ ℓ, (v₀.containsLoan ℓ = Bool.true ∨ AbsMapDag.containsLoan A₀ ℓ ∨ PipeProjMapDag.containsLoan P₀ ℓ) →
    (vs₁.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMapDag.containsLoan A₁ ℓ ∧ ¬ PipeProjMapDag.containsLoan P₁ ℓ)

/-- Disjointness of loan IDs across DAG main and pipe maps. -/
def DisjAbsDagLoan (A₀ : RegionVar → List Val × List AbsProj) (P₀ : RegionVar → List AbsProj)
    (A₁ : RegionVar → List Val × List AbsProj) (P₁ : RegionVar → List AbsProj) : Prop :=
  ∀ ℓ, (AbsMapDag.containsLoan A₀ ℓ ∨ PipeProjMapDag.containsLoan P₀ ℓ) →
    ¬ AbsMapDag.containsLoan A₁ ℓ ∧ ¬ PipeProjMapDag.containsLoan P₁ ℓ

/-- Disjointness of symbolic IDs across DAG main and pipe maps. -/
def DisjAbsDagSym (A₀ : RegionVar → List Val × List AbsProj) (P₀ : RegionVar → List AbsProj)
    (A₁ : RegionVar → List Val × List AbsProj) (P₁ : RegionVar → List AbsProj) : Prop :=
  ∀ σ, (AbsMapDag.containsSym A₀ σ ∨ PipeProjMapDag.containsSym P₀ σ) →
    ¬ AbsMapDag.containsSym A₁ σ ∧ ¬ PipeProjMapDag.containsSym P₁ σ

/-- Stage 2b DAG argument well-typedness: permits arbitrary `.refMut` depth under
    `τ_in.nestedMutShapeOk` (in addition to all flat/shared/ADT Stage 1a/1b shapes). -/
inductive WellTypedArgDag (Ω : State) (regions : List RegionVar) :
    Bool → Val → Ty → Prop where
  | symbolic {allowAny : Bool} {v : Val} {τ : Ty}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hplain : v.isPlainVal = Bool.true)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption) :
      WellTypedArgDag Ω regions allowAny v τ
  | pair {allowAny : Bool} {v₀ v₁ : Val} {τ₀ τ₁ : Ty}
      (h₀ : WellTypedArgDag Ω regions allowAny v₀ τ₀)
      (h₁ : WellTypedArgDag Ω regions allowAny v₁ τ₁) :
      WellTypedArgDag Ω regions allowAny (.pair v₀ v₁) (.pair τ₀ τ₁)
  | sumLeft {allowAny : Bool} {v : Val} {τ₁' τ₀ τ₁ : Ty}
      (hinner : WellTypedArgDag Ω regions allowAny v τ₀)
      (heq₁ : EqUpToRegions τ₁' τ₁) :
      WellTypedArgDag Ω regions allowAny (.left v τ₁') (.sum τ₀ τ₁)
  | sumRight {allowAny : Bool} {v : Val} {τ₀' τ₀ τ₁ : Ty}
      (hinner : WellTypedArgDag Ω regions allowAny v τ₁)
      (heq₀ : EqUpToRegions τ₀' τ₀) :
      WellTypedArgDag Ω regions allowAny (.right v τ₀') (.sum τ₀ τ₁)
  | shared {allowAny : Bool} {ℓ : Loan} {ρ : RegionVar} {τ : Ty} {h_loan : Hole} {v_shr : Val}
      (hmem : ρ ∈ regions)
      (hnoBor : τ.hasBorrows = Bool.false)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v_shr))
      (hplain : v_shr.isPlainVal = Bool.true)
      (hsize : v_shr.sizeof = τ.sizeof := by rfl)
      (hty : v_shr.ty = τ := by first | rfl | assumption) :
      WellTypedArgDag Ω regions allowAny (.borrowShr ℓ τ) (.ref ρ τ)
  | sharedOpaque {allowAny : Bool} {ℓ : Loan} {ρ_b : RegionVar} {τ_b τ_in τ_sv : Ty}
      {h_loan : Hole} {σ : SymId}
      (hmem : ρ_b ∈ regions)
      (hbor : τ_in.hasBorrows = Bool.true)
      (hflat : τ_in.flatMut = Bool.true)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ (.symB σ τ_sv)))
      (heq_b : EqUpToRegions τ_b τ_in)
      (heq_sv : EqUpToRegions τ_sv τ_in)
      (hnoRawPtr : τ_in.noRawPtrRegions = Bool.true := by decide)
      (hnoTopRef : τ_in.hasTopRef = Bool.false := by decide) :
      WellTypedArgDag Ω regions allowAny (.borrowShr ℓ τ_b) (.ref ρ_b τ_in)
  | sharedNested {allowAny : Bool} {ℓ : Loan} {ρ_b : RegionVar} {τ_b τ_in : Ty}
      {h_loan : Hole} {v_shr : Val}
      (hmem : ρ_b ∈ regions)
      (hbor : τ_in.hasBorrows = Bool.true)
      (hunf : τ_in.canUnfoldShared = Bool.true)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v_shr))
      (hinner : WellTypedArgDag Ω regions Bool.false v_shr τ_in)
      (heq_b : EqUpToRegions τ_b τ_in) :
      WellTypedArgDag Ω regions allowAny (.borrowShr ℓ τ_b) (.ref ρ_b τ_in)
  | mut {allowAny : Bool} {ℓ : Loan} {v₀ : Val} {ρ : RegionVar} {τ : Ty}
      (hmem : ρ ∈ regions)
      (hnoBor : τ.hasBorrows = Bool.false)
      (hplain : v₀.isPlainVal = Bool.true)
      (hsize : v₀.sizeof = τ.sizeof := by rfl)
      (hty : v₀.ty = τ := by first | rfl | assumption) :
      WellTypedArgDag Ω regions allowAny (.borrowMut ℓ v₀) (.refMut ρ τ)
  | mutNested {allowAny : Bool} {ℓ : Loan} {v_in : Val} {ρ' : RegionVar} {τ_in : Ty}
      (hmem : ρ' ∈ regions)
      (hbor : τ_in.hasBorrows = Bool.true)
      (hshape : τ_in.nestedMutShapeOk = Bool.true)
      (hnoSelf : τ_in.containsRegion ρ' = Bool.false)
      (hinner : WellTypedArgDag Ω regions Bool.true v_in τ_in) :
      WellTypedArgDag Ω regions allowAny (.borrowMut ℓ v_in) (.refMut ρ' τ_in)
  | symProj {allowAny : Bool} {σ : SymId} {τ_sv τ : Ty}
      (hbor : τ.hasBorrows = Bool.true)
      (hflat : τ.flatMut = Bool.true)
      (hregs : ∀ r, τ.containsRegion r = Bool.true → r ∈ regions)
      (heq : EqUpToRegions τ_sv τ)
      (hhead : τ.isSymProjHeadDag = Bool.true := by rfl)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide)
      (hnoRawPtr : τ.noRawPtrRegions = Bool.true := by decide) :
      WellTypedArgDag Ω regions allowAny (.symB σ τ_sv) τ
  | symProjInner {σ : SymId} {τ_sv τ : Ty}
      (hbor : τ.hasBorrows = Bool.true)
      (hshape : τ.nestedMutShapeOk = Bool.true)
      (hregs : ∀ r, τ.containsRegion r = Bool.true → r ∈ regions)
      (heq : EqUpToRegions τ_sv τ)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide)
      (hnoRawPtr : τ.noRawPtrRegions = Bool.true := by decide) :
      WellTypedArgDag Ω regions Bool.true (.symB σ τ_sv) τ
  | staticShared {ℓ : Loan} {τ : Ty} {h_loan : Hole} {v_shr : Val}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hinStatic : h_loan.insideStaticAbs Ω = Bool.true)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v_shr))
      (hplain : v_shr.isPlainVal = Bool.true)
      (hsize : v_shr.sizeof = τ.sizeof := by rfl)
      (hty : v_shr.ty = τ := by first | rfl | assumption)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide) :
      WellTypedArgDag Ω regions Bool.false (.borrowShr ℓ τ) (.ref staticRegion τ)
  | staticMut {ℓ : Loan} {v₀ : Val} {τ : Ty} {A : RegionAbs}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hA : A ∈ Ω.abs)
      (hstatic : A.isStatic = Bool.true)
      (hloan : .loanMut ℓ τ ∈ A.vals)
      (hplain : v₀.isPlainVal = Bool.true)
      (hsize : v₀.sizeof = τ.sizeof := by rfl)
      (hty : v₀.ty = τ := by first | rfl | assumption)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide) :
      WellTypedArgDag Ω regions Bool.false (.borrowMut ℓ v₀) (.refMut staticRegion τ)

/-- List-level `WellTypedArgDag` across `(argVals, paramTys)`. -/
inductive WellTypedArgsDag (Ω : State) (regions : List RegionVar) :
    List Val → List Ty → Prop where
  | nil : WellTypedArgsDag Ω regions [] []
  | cons {v : Val} {vs : List Val} {τ : Ty} {τs : List Ty}
      (hhead : WellTypedArgDag Ω regions Bool.false v τ)
      (htail : WellTypedArgsDag Ω regions vs τs) :
      WellTypedArgsDag Ω regions (v :: vs) (τ :: τs)

/-- Stage 2b DAG call-site input projection returning `(directVals, nestedVals, mainProjs, pipeProjs)`
    for region `ρ`, supporting depth ≥ 3 `.refMut` chains via `nestedMutShapeOk`. -/
inductive ProjInputDag (Ω : State) (ρ : RegionVar) :
    Bool → Val → Ty → List Val → List Val → List AbsProj → List AbsProj → Prop where
  | ignore {allowAny : Bool} {v : Val} {τ : Ty}
      (hnoReg : τ.containsRegion ρ = Bool.false) :
      ProjInputDag Ω ρ allowAny v τ [] [] [] []
  | pair {allowAny : Bool} {v₀ v₁ : Val} {τ₀ τ₁ : Ty}
      {dir₀ dir₁ nest₀ nest₁ : List Val} {projs₀ projs₁ pipe₀ pipe₁ : List AbsProj}
      (h₀ : ProjInputDag Ω ρ allowAny v₀ τ₀ dir₀ nest₀ projs₀ pipe₀)
      (h₁ : ProjInputDag Ω ρ allowAny v₁ τ₁ dir₁ nest₁ projs₁ pipe₁) :
      ProjInputDag Ω ρ allowAny (.pair v₀ v₁) (.pair τ₀ τ₁)
        (dir₀ ++ dir₁) (nest₀ ++ nest₁) (projs₀ ++ projs₁) (pipe₀ ++ pipe₁)
  | sumLeft {allowAny : Bool} {v : Val} {τ₁' τ₀ τ₁ : Ty}
      {dir nest : List Val} {projs pipe : List AbsProj}
      (hinner : ProjInputDag Ω ρ allowAny v τ₀ dir nest projs pipe)
      (heq₁ : EqUpToRegions τ₁' τ₁)
      (hnoMut : giveBackDataTyDag? [ρ] (.sum τ₀ τ₁) = none := by rfl) :
      ProjInputDag Ω ρ allowAny (.left v τ₁') (.sum τ₀ τ₁) dir nest projs pipe
  | sumRight {allowAny : Bool} {v : Val} {τ₀' τ₀ τ₁ : Ty}
      {dir nest : List Val} {projs pipe : List AbsProj}
      (hinner : ProjInputDag Ω ρ allowAny v τ₁ dir nest projs pipe)
      (heq₀ : EqUpToRegions τ₀' τ₀)
      (hnoMut : giveBackDataTyDag? [ρ] (.sum τ₀ τ₁) = none := by rfl) :
      ProjInputDag Ω ρ allowAny (.right v τ₀') (.sum τ₀ τ₁) dir nest projs pipe
  | shared {allowAny : Bool} {ℓ : Loan} {τ : Ty}
      (hnoBor : τ.hasBorrows = Bool.false) :
      ProjInputDag Ω ρ allowAny (.borrowShr ℓ τ) (.ref ρ τ) [.borrowShr ℓ τ] [] [] []
  | sharedOpaque {allowAny : Bool} {ℓ : Loan} {ρ_b : RegionVar} {τ_b τ_in : Ty}
      (hmem : ρ = ρ_b ∨ τ_in.containsRegion ρ = Bool.true)
      (hflat : τ_in.flatMut = Bool.true)
      (hbor : τ_in.hasBorrows = Bool.true)
      (heq : EqUpToRegions τ_b τ_in)
      (hnoTopRef : τ_in.hasTopRef = Bool.false := by decide) :
      ProjInputDag Ω ρ allowAny (.borrowShr ℓ τ_b) (.ref ρ_b τ_in)
        (if ρ == ρ_b then [.borrowShr ℓ τ_in] else []) [] [] []
  | sharedNested {allowAny : Bool} {ℓ : Loan} {ρ_b : RegionVar} {τ_b τ_in : Ty} {v_shr : Val}
      {dir_in nest_in : List Val} {projs_in pipe_in : List AbsProj}
      (hbor : τ_in.hasBorrows = Bool.true)
      (hunf : τ_in.canUnfoldShared = Bool.true)
      (heq : EqUpToRegions τ_b τ_in)
      (hfind : Ω.findSharedLoanVal? ℓ = some v_shr)
      (hinner : ProjInputDag Ω ρ Bool.false v_shr τ_in dir_in nest_in projs_in pipe_in) :
      ProjInputDag Ω ρ allowAny (.borrowShr ℓ τ_b) (.ref ρ_b τ_in)
        ((if ρ == ρ_b then [.borrowShr ℓ τ_in] else []) ++ dir_in) nest_in projs_in pipe_in
  | mut {allowAny : Bool} {ℓ : Loan} {v : Val} {τ : Ty}
      (hnoBor : v.hasNoBorrows = Bool.true) :
      ProjInputDag Ω ρ allowAny (.borrowMut ℓ v) (.refMut ρ τ)
        (if allowAny then [] else [.borrowMut ℓ (.ignored τ)])
        (if allowAny then [.borrowMut ℓ (.ignored τ)] else []) [] []
  | mutNested {allowAny : Bool} {ℓ : Loan} {v_in : Val} {ρ' : RegionVar} {τ_in : Ty}
      {innerDir innerNest : List Val} {innerProjs _pipeInnerProjs : List AbsProj}
      (hbor : τ_in.hasBorrows = Bool.true)
      (hshape : τ_in.nestedMutShapeOk = Bool.true)
      (hnoSelf : τ_in.containsRegion ρ' = Bool.false)
      (hinner : ProjInputDag Ω ρ Bool.true v_in τ_in innerDir innerNest innerProjs _pipeInnerProjs) :
      ProjInputDag Ω ρ allowAny (.borrowMut ℓ v_in) (.refMut ρ' τ_in)
        (if ρ == ρ' && !allowAny then [.borrowMut ℓ (.ignored τ_in)] else [])
        (if ρ == ρ' then (if allowAny then [.borrowMut ℓ (.ignored τ_in)] else []) else innerDir ++ innerNest)
        (if ρ == ρ' then [] else innerProjs)
        (if ρ != ρ' && τ_in.containsRegion ρ then [.pendingProjLoans ℓ τ_in [ρ]] else [])
  | symProj {allowAny : Bool} {σ : SymId} {τ_sv τ : Ty}
      (hreg : τ.containsRegion ρ = Bool.true)
      (hflat : τ.flatMut = Bool.true)
      (heq : EqUpToRegions τ_sv τ)
      (hhead : τ.isSymProjHeadDag = Bool.true := by rfl)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide) :
      ProjInputDag Ω ρ allowAny (.symB σ τ_sv) τ [] [] [.projBorrows σ τ [ρ]] []
  | symProjInner {σ : SymId} {τ_sv τ : Ty}
      (hreg : τ.containsRegion ρ = Bool.true)
      (hshape : τ.nestedMutShapeOk = Bool.true)
      (heq : EqUpToRegions τ_sv τ)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide) :
      ProjInputDag Ω ρ Bool.true (.symB σ τ_sv) τ [] [] [.projBorrows σ τ [ρ]] []

/-- List-level `ProjInputDag` across `(vs, τs)`. -/
inductive ProjInputsDag (Ω : State) (ρ : RegionVar) :
    List Val → List Ty → List Val → List Val → List AbsProj → List AbsProj → Prop where
  | nil : ProjInputsDag Ω ρ [] [] [] [] [] []
  | cons {v : Val} {vs : List Val} {τ : Ty} {τs : List Ty}
      {dir₁ dir₂ nest₁ nest₂ : List Val} {projs₁ projs₂ pipe₁ pipe₂ : List AbsProj}
      (hhead : ProjInputDag Ω ρ Bool.false v τ dir₁ nest₁ projs₁ pipe₁)
      (htail : ProjInputsDag Ω ρ vs τs dir₂ nest₂ projs₂ pipe₂) :
      ProjInputsDag Ω ρ (v :: vs) (τ :: τs)
        (dir₁ ++ dir₂) (nest₁ ++ nest₂) (projs₁ ++ projs₂) (pipe₁ ++ pipe₂)

/-- Stage 2b DAG `ProjOutputDag`: generalizes `ProjOutputNested` to arbitrary `.refMut` depth
    satisfying `τ_in.nestedMutShapeOk = Bool.true`. -/
inductive ProjOutputDag (Ω : State) :
    Ty → Val → (RegionVar → List Val × List AbsProj) → (RegionVar → List AbsProj) → Prop where
  | symbolic {τ : Ty} {σ : SymId}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfresh : Ω.FreshSym σ) :
      ProjOutputDag Ω τ (.sym σ τ) (fun _ => ([], [])) (fun _ => [])
  | pair {τ₀ τ₁ : Ty} {v₀ v₁ : Val}
      {A₀ A₁ : RegionVar → List Val × List AbsProj} {P₀ P₁ : RegionVar → List AbsProj}
      (h₀ : ProjOutputDag Ω τ₀ v₀ A₀ P₀)
      (h₁ : ProjOutputDag Ω τ₁ v₁ A₁ P₁)
      (hdisj : DisjProjOutputDag v₀ A₀ P₀ v₁ A₁ P₁) :
      ProjOutputDag Ω (.pair τ₀ τ₁) (.pair v₀ v₁)
        (fun ρ => ((A₀ ρ).1 ++ (A₁ ρ).1, (A₀ ρ).2 ++ (A₁ ρ).2))
        (fun ρ => P₀ ρ ++ P₁ ρ)
  | shared {ρ : RegionVar} {τ : Ty} {σ : SymId} {ℓ : Loan}
      (hflat : τ.flatMut = Bool.true)
      (hfreshSym : Ω.FreshSym σ)
      (hfreshLoan : Ω.FreshLoan ℓ)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide)
      (hnoTopRef : τ.hasTopRef = Bool.false := by decide) :
      ProjOutputDag Ω (.ref ρ τ) (.borrowShr ℓ τ)
        (fun ρ' => (if ρ' == ρ then [.loanShr ℓ (Val.mkSym σ τ)] else [], []))
        (fun _ => [])
  | sharedUnfold {ρ : RegionVar} {τ : Ty} {ℓ : Loan} {v_in : Val}
      {A_in : RegionVar → List Val × List AbsProj} {P_in : RegionVar → List AbsProj}
      (hbor : τ.hasBorrows = Bool.true)
      (hunf : τ.canUnfoldShared = Bool.true)
      (hfreshLoan : Ω.FreshLoan ℓ)
      (hinner : ProjOutputDag Ω τ v_in A_in P_in)
      (hdisjLoan : v_in.containsLoan ℓ = Bool.false ∧ ¬ AbsMapDag.containsLoan A_in ℓ ∧
        ¬ PipeProjMapDag.containsLoan P_in ℓ) :
      ProjOutputDag Ω (.ref ρ τ) (.borrowShr ℓ τ)
        (fun ρ' => ((if ρ' == ρ then [.loanShr ℓ v_in] else []) ++ (A_in ρ').1, (A_in ρ').2))
        P_in
  | mut {ρ : RegionVar} {τ : Ty} {σ : SymId} {ℓ : Loan}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfreshSym : Ω.FreshSym σ)
      (hfreshLoan : Ω.FreshLoan ℓ) :
      ProjOutputDag Ω (.refMut ρ τ) (.borrowMut ℓ (.sym σ τ))
        (fun ρ' => (if ρ' == ρ then [.loanMut ℓ τ] else [], []))
        (fun _ => [])
  | refMutNested {ρ' : RegionVar} {τ_in : Ty} {ℓ : Loan} {σ : SymId}
      (hbor : τ_in.hasBorrows = Bool.true)
      (hshape : τ_in.nestedMutShapeOk = Bool.true)
      (hnoSelf : τ_in.containsRegion ρ' = Bool.false)
      (hfreshLoan : Ω.FreshLoan ℓ)
      (hfreshSym : Ω.FreshSym σ)
      (hnoRefInRef : τ_in.noRefInRef = Bool.true := by decide) :
      ProjOutputDag Ω (.refMut ρ' τ_in) (.borrowMut ℓ (.symB σ τ_in))
        (fun ρ => (if ρ == ρ' then [.loanMut ℓ τ_in] else [],
                   if τ_in.containsRegion ρ then [.projLoans σ τ_in [ρ]] else []))
        (fun ρ => if τ_in.containsRegion ρ then [.pendingProjBorrows ℓ τ_in [ρ]] else [])
  | symProj {τ : Ty} {σ : SymId}
      (hbor : τ.hasBorrows = Bool.true)
      (hflat : τ.flatMut = Bool.true)
      (hfresh : Ω.FreshSym σ)
      (hhead : τ.isSymProjHeadDag = Bool.true := by rfl)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide) :
      ProjOutputDag Ω τ (.symB σ τ)
        (fun ρ => if τ.containsRegion ρ then ([], [.projLoans σ τ [ρ]]) else ([], []))
        (fun _ => [])

/-- List-level `ProjOutputDag` across parameter types. -/
inductive ProjOutputDagList (Ω : State) :
    List Ty → List Val → (RegionVar → List Val × List AbsProj) → (RegionVar → List AbsProj) → Prop where
  | nil : ProjOutputDagList Ω [] [] (fun _ => ([], [])) (fun _ => [])
  | cons {τ : Ty} {τs : List Ty} {v : Val} {vs : List Val}
      {A_head A_tail : RegionVar → List Val × List AbsProj}
      {P_head P_tail : RegionVar → List AbsProj}
      (hhead : ProjOutputDag Ω τ v A_head P_head)
      (htail : ProjOutputDagList Ω τs vs A_tail P_tail)
      (hdisj : DisjProjOutputDagList v A_head P_head vs A_tail P_tail) :
      ProjOutputDagList Ω (τ :: τs) (v :: vs)
        (fun ρ => ((A_head ρ).1 ++ (A_tail ρ).1, (A_head ρ).2 ++ (A_tail ρ).2))
        (fun ρ => P_head ρ ++ P_tail ρ)

/-- Stage 2b DAG `InitExternDag`: generalizes `InitExternNested` to arbitrary `.refMut` depth
    satisfying `τ_in.nestedMutShapeOk = Bool.true`. -/
inductive InitExternDag (Ω : State) :
    Ty → (RegionVar → List Val × List AbsProj) → (RegionVar → List AbsProj) → Prop where
  | symbolic {τ : Ty}
      (hnoBor : τ.hasBorrows = Bool.false) :
      InitExternDag Ω τ (fun _ => ([], [])) (fun _ => [])
  | pair {τ₀ τ₁ : Ty}
      {A₀ A₁ : RegionVar → List Val × List AbsProj} {P₀ P₁ : RegionVar → List AbsProj}
      (h₀ : InitExternDag Ω τ₀ A₀ P₀)
      (h₁ : InitExternDag Ω τ₁ A₁ P₁)
      (hdisjLoan : DisjAbsDagLoan A₀ P₀ A₁ P₁)
      (hdisjSym : DisjAbsDagSym A₀ P₀ A₁ P₁) :
      InitExternDag Ω (.pair τ₀ τ₁)
        (fun ρ => ((A₀ ρ).1 ++ (A₁ ρ).1, (A₀ ρ).2 ++ (A₁ ρ).2))
        (fun ρ => P₀ ρ ++ P₁ ρ)
  | shared {ρ : RegionVar} {τ : Ty} {ℓ : Loan}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfreshLoan : Ω.FreshLoan ℓ) :
      InitExternDag Ω (.ref ρ τ)
        (fun ρ' => if ρ' == ρ then ([.borrowShr ℓ τ], []) else ([], []))
        (fun _ => [])
  | sharedOpaque {ρ : RegionVar} {τ : Ty} {ℓ : Loan}
      (hbor : τ.hasBorrows = Bool.true)
      (hflat : τ.flatMut = Bool.true)
      (hfreshLoan : Ω.FreshLoan ℓ)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide)
      (hnoTopRef : τ.hasTopRef = Bool.false := by decide) :
      InitExternDag Ω (.ref ρ τ)
        (fun ρ' => if ρ' == ρ then ([.borrowShr ℓ τ], []) else ([], []))
        (fun _ => [])
  | sharedUnfold {ρ : RegionVar} {τ : Ty} {ℓ : Loan}
      {A_in : RegionVar → List Val × List AbsProj} {P_in : RegionVar → List AbsProj}
      (hbor : τ.hasBorrows = Bool.true)
      (hunf : τ.canUnfoldShared = Bool.true)
      (hfreshLoan : Ω.FreshLoan ℓ)
      (hinner : InitExternDag Ω τ A_in P_in)
      (hdisjLoan : ¬ AbsMapDag.containsLoan A_in ℓ ∧ ¬ PipeProjMapDag.containsLoan P_in ℓ) :
      InitExternDag Ω (.ref ρ τ)
        (fun ρ' => ((if ρ' == ρ then [.borrowShr ℓ τ] else []) ++ (A_in ρ').1, (A_in ρ').2))
        P_in
  | mut {ρ : RegionVar} {τ : Ty} {ℓ : Loan}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfreshLoan : Ω.FreshLoan ℓ) :
      InitExternDag Ω (.refMut ρ τ)
        (fun ρ' => if ρ' == ρ then ([.borrowMut ℓ (.ignored τ)], []) else ([], []))
        (fun _ => [])
  | refMutNested {ρ' : RegionVar} {τ_in : Ty} {ℓ_ext : Loan} {σ_ext : SymId}
      (hbor : τ_in.hasBorrows = Bool.true)
      (hshape : τ_in.nestedMutShapeOk = Bool.true)
      (hnoSelf : τ_in.containsRegion ρ' = Bool.false)
      (hfreshLoan : Ω.FreshLoan ℓ_ext)
      (hfreshSym : Ω.FreshSym σ_ext)
      (hnoRefInRef : τ_in.noRefInRef = Bool.true := by decide) :
      InitExternDag Ω (.refMut ρ' τ_in)
        (fun ρ => (if ρ == ρ' then [.borrowMut ℓ_ext (.ignored τ_in)] else [],
                   if τ_in.containsRegion ρ then [.projBorrows σ_ext τ_in [ρ]] else []))
        (fun ρ => if τ_in.containsRegion ρ then [.pendingProjLoans ℓ_ext τ_in [ρ]] else [])
  | symProj {τ : Ty} {σ_ext : SymId}
      (hbor : τ.hasBorrows = Bool.true)
      (hflat : τ.flatMut = Bool.true)
      (hfresh : Ω.FreshSym σ_ext)
      (hhead : τ.isSymProjHeadDag = Bool.true := by rfl)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide) :
      InitExternDag Ω τ
        (fun ρ => if τ.containsRegion ρ then ([], [.projBorrows σ_ext τ [ρ]]) else ([], []))
        (fun _ => [])

/-- List-level `InitExternDag` across parameter types. -/
inductive InitExternDagList (Ω : State) :
    List Ty → (RegionVar → List Val × List AbsProj) → (RegionVar → List AbsProj) → Prop where
  | nil : InitExternDagList Ω [] (fun _ => ([], [])) (fun _ => [])
  | cons {τ : Ty} {τs : List Ty}
      {A_head A_tail : RegionVar → List Val × List AbsProj}
      {P_head P_tail : RegionVar → List AbsProj}
      (hhead : InitExternDag Ω τ A_head P_head)
      (htail : InitExternDagList Ω τs A_tail P_tail)
      (hdisjLoan : DisjAbsDagLoan A_head P_head A_tail P_tail)
      (hdisjSym : DisjAbsDagSym A_head P_head A_tail P_tail) :
      InitExternDagList Ω (τ :: τs)
        (fun ρ => ((A_head ρ).1 ++ (A_tail ρ).1, (A_head ρ).2 ++ (A_tail ρ).2))
        (fun ρ => P_head ρ ++ P_tail ρ)

/-! ## 5. Singleton `'static` Region Abstraction Helper (`mkStaticOutAbs`) -/

/-- Construct the singleton `'static` region abstraction `[A_static]` when `vals` is non-empty,
    or `[]` when `vals = []` (zero overhead for `'static`-free signatures). -/
def mkStaticOutAbs (id : AbsId) (vals : List Val) : List RegionAbs :=
  if vals.isEmpty then []
  else [{ absId := id, regions := [staticRegion], vals := vals, projs := [] }]

@[simp]
theorem mkStaticOutAbs_nil (id : AbsId) : mkStaticOutAbs id [] = [] := rfl

theorem mkStaticOutAbs_cons (id : AbsId) (v : Val) (vs : List Val) :
    mkStaticOutAbs id (v :: vs) =
      [{ absId := id, regions := [staticRegion], vals := v :: vs, projs := [] }] := rfl

theorem mem_mkStaticOutAbs {id : AbsId} {vals : List Val} {A : RegionAbs}
    (h : A ∈ mkStaticOutAbs id vals) :
    vals ≠ [] ∧ A = { absId := id, regions := [staticRegion], vals := vals, projs := [] } := by
  cases vals with
  | nil => simp [mkStaticOutAbs] at h
  | cons v vs =>
    simp only [mkStaticOutAbs_cons, List.mem_singleton] at h
    exact ⟨List.cons_ne_nil v vs, h⟩

theorem isStatic_of_mem_mkStaticOutAbs {id : AbsId} {vals : List Val} {A : RegionAbs}
    (h : A ∈ mkStaticOutAbs id vals) : A.isStatic = Bool.true := by
  obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs h
  simp [RegionAbs.isStatic]

@[simp]
theorem filter_not_isStatic_mkStaticOutAbs (id : AbsId) (vals : List Val) :
    (mkStaticOutAbs id vals).filter (!·.isStatic) = [] := by
  cases vals with
  | nil => rfl
  | cons v vs => simp [mkStaticOutAbs_cons, RegionAbs.isStatic]

theorem not_isStatic_of_mem_buildDagAbsList
    {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hnoStatic : regions.contains staticRegion = Bool.false)
    {A : RegionAbs}
    (hA : A ∈ buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr) :
    A.isStatic = Bool.false := by
  dsimp only [buildDagAbsList] at hA
  obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hA
  have hne : ρ ≠ staticRegion := fun heq => by
    subst heq
    rw [List.contains_iff_mem.mpr hρ] at hnoStatic
    cases hnoStatic
  have hrf : ([ρ] == [staticRegion]) = Bool.false := by
    simp [hne]
  split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  · rcases hmem with rfl | rfl <;> exact hrf
  · subst hmem; exact hrf

theorem filter_not_isStatic_buildDagAbsList
    (regions nestedInner : List RegionVar)
    (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar)
    (outlives : List (RegionVar × RegionVar))
    (pipeVals : RegionVar → List Val) (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy)
    (outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool)
    (hnoStatic : regions.contains staticRegion = Bool.false) :
    (buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr).filter
      (!·.isStatic) =
    buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr := by
  rw [List.filter_eq_self]
  intro A hA
  simp [not_isStatic_of_mem_buildDagAbsList hnoStatic hA]

/-! ## 6. Pure `DataTy` Slot-Subtraction, Outlives Peeling, & Panic-Edge Residual Slot Accessors -/

def eraseFirstDataTyOpt (d : DataTy) : List DataTy → Option (List DataTy)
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

def eraseFirstDataTy (d : DataTy) : List DataTy → List DataTy
  | [] => []
  | x :: xs => if x == d then xs else x :: eraseFirstDataTy d xs

/-- Whole-slot-first multiset subtraction `paramSlots \ retSlots`, falling back to `.pair`
    leaf decomposition only when `eraseAllExact? paramSlots retSlots = none`.
    Note: whole-slot-first preservation is required for generic `T = (&'a mut U, &'a mut V)`
    lowering (`SubstInitFinalDag`); concrete field-splitting bodies with `retSlots = []`
    are documented in `Examples/LIMITATIONS.md` §3.2. -/
def subtractSlotDataTys (paramSlots retSlots : List DataTy) : List DataTy :=
  match eraseAllExact? paramSlots retSlots with
  | some rem => rem
  | none =>
    let paramLeaves := paramSlots.flatMap flattenPairDataTy
    let retLeaves := retSlots.flatMap flattenPairDataTy
    retLeaves.foldl (fun acc d => eraseFirstDataTy d acc) paramLeaves

@[simp]
theorem subtractSlotDataTys_nil_right (paramSlots : List DataTy) :
    subtractSlotDataTys paramSlots [] = paramSlots := rfl

/-- Flat/moveable direct mutable borrow pointee `DataTy`s at region `r` (excluding nested
    `&^r mut τ_in` layers and symbolic-projector heads). -/
def Ty.flatDirectMutDataTysAt (r : RegionVar) : Ty → List DataTy
  | .pair τ₀ τ₁ => τ₀.flatDirectMutDataTysAt r ++ τ₁.flatDirectMutDataTysAt r
  | .refMut ρ' τ_in =>
    if ρ' == r && !(τ_in.hasBorrows && τ_in.nestedMutShapeOk) then [eraseTyData τ_in]
    else []
  | _ => []

def outlReachableBfs (outlChildren : RegionVar → List RegionVar) (r_to : RegionVar) :
    Nat → List RegionVar → List RegionVar → Bool
  | 0, frontier, _ => frontier.contains r_to
  | n + 1, frontier, visited =>
    if frontier.contains r_to then Bool.true
    else
      let visited' := visited ++ frontier
      let next := (frontier.flatMap outlChildren).eraseDups.filter (!visited'.contains ·)
      if next.isEmpty then Bool.false
      else outlReachableBfs outlChildren r_to n next visited'

def outlReachableAux (outlChildren : RegionVar → List RegionVar) (r_to : RegionVar)
    (fuel : Nat) (r_from : RegionVar) : Bool :=
  outlReachableBfs outlChildren r_to fuel [r_from] []

def lookupEdgeSlots (acc : List ((RegionVar × RegionVar) × List DataTy))
    (rs rl : RegionVar) : List DataTy :=
  ((acc.find? (fun p => p.1 == (rs, rl))).map Prod.snd).getD []

def setEdgeSlots (acc : List ((RegionVar × RegionVar) × List DataTy))
    (rs rl : RegionVar) (slots : List DataTy) : List ((RegionVar × RegionVar) × List DataTy) :=
  if slots.isEmpty then acc else ((rs, rl), slots) :: acc

def peelOutlOne (outlChildren : RegionVar → List RegionVar)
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

def peelOutlEdges (outlChildren : RegionVar → List RegionVar)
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

/-- Per-edge `(ρ_out, ρ_in)` child-out `DataTy`s exported by `main_{ρ_out}` to `pipe_{ρ_in}`
    on `.panic` (always `[]`, since no `&'outer mut ...` value is returned on `.panic`). -/
def FunDecl.outerEdgeDataTysPanicAt (_fd : FunDecl) (_ρ_out _ρ_in : RegionVar) : List DataTy :=
  []

@[simp]
theorem FunDecl.outerEdgeDataTysPanicAt_eq (fd : FunDecl) (ρ_out ρ_in : RegionVar) :
    fd.outerEdgeDataTysPanicAt ρ_out ρ_in = [] := rfl

/-- Residual `pipe_ρ → main_ρ` nested-inner `DataTy` slots on `.panic`:
    all parameter-nested inner borrows at `ρ` return along `pipe_ρ → main_ρ` once outer
    lifetimes end (zeroing out `fd.retTy`'s nested slots while preserving `fd`'s topology). -/
def FunDecl.remSlotTysPanicFor (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  if fd.nestedInnerRegionsDag.contains ρ then
    (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag ρ)
  else []

@[simp]
theorem FunDecl.remSlotTysPanicFor_of_nestedInnerDag_nil (fd : FunDecl)
    (h : fd.nestedInnerRegionsDag = []) (ρ : RegionVar) :
    fd.remSlotTysPanicFor ρ = [] := by
  simp [FunDecl.remSlotTysPanicFor, h]

theorem FunDecl.remSlotTysPanicFor_of_not_mem (fd : FunDecl) {ρ : RegionVar}
    (h : ρ ∉ fd.nestedInnerRegionsDag) : fd.remSlotTysPanicFor ρ = [] := by
  simp [FunDecl.remSlotTysPanicFor, h]

theorem FunDecl.remSlotTysPanicFor_of_mem (fd : FunDecl) {ρ : RegionVar}
    (h : ρ ∈ fd.nestedInnerRegionsDag) :
    fd.remSlotTysPanicFor ρ = (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag ρ) := by
  simp [FunDecl.remSlotTysPanicFor, h]

/-- Infer sibling `outlives` edge residual `DataTy` slots on `.panic` for `(ρ_child, ρ_parent)`,
    preserving `(regions, paramTys, retTy, outlives)`'s exact DAG topology (`nestedInner`,
    `outerOf`, `outlChildren`) while zeroing out `retTy` contributions (`retTy := .unit`,
    `hasLocalMutSinkPanic`) and omitting any single-parent fallback to `remSlotTysPanicFor`. -/
def inferRemEdgeSlotDataTysPanicSig (regions : List RegionVar) (paramTys : List Ty) (retTy : Ty)
    (outlives : List (RegionVar × RegionVar)) (ρ_child ρ_parent : RegionVar) : List DataTy :=
  if outlives.isEmpty then []
  else
    let regs := regions.eraseDups
    let fuel := regs.length
    let nestedInner := nestedInnerRegionsDagOf regions paramTys retTy
    let outerOf := outerRegionsOfInnerDagTys paramTys retTy
    let outlChildren := outlivesChildrenFor regions nestedInner outerOf outlives
    let hasLocalMutSinkPanic (r : RegionVar) : Bool :=
      !(paramTys.flatMap (Ty.nestedMutInnerDataTysAtDag r)).isEmpty
    let reachesLocalMutSinkPanic (r : RegionVar) : Bool :=
      regs.any fun r' => hasLocalMutSinkPanic r' && outlReachableAux outlChildren r' fuel r
    let edgeAcc :=
      peelOutlEdges outlChildren reachesLocalMutSinkPanic paramTys .unit regs fuel fuel regs []
    lookupEdgeSlots edgeAcc ρ_child ρ_parent

/-- Look up sibling `outlives` edge residual `DataTy` slots on `.panic` for `(ρ_child, ρ_parent)`. -/
def FunDecl.remEdgeSlotTysPanicFor (fd : FunDecl) (ρ_child ρ_parent : RegionVar) : List DataTy :=
  inferRemEdgeSlotDataTysPanicSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives
    ρ_child ρ_parent

@[simp]
theorem FunDecl.remEdgeSlotTysPanicFor_nil (fd : FunDecl) (h : fd.outlives = [])
    (r₁ r₂ : RegionVar) : fd.remEdgeSlotTysPanicFor r₁ r₂ = [] := by
  simp [FunDecl.remEdgeSlotTysPanicFor, inferRemEdgeSlotDataTysPanicSig, h]

end LeanDev.LLBCSharp
