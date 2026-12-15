import LeanDev.LLBCSharp.Generic.SubstInitFinal
import LeanDev.LLBCSharp.Generic.TaintFloor
import LeanDev.LLBCSharp.Generic.SubstPanicFanout

/-!
# Stage 2b General-DAG Substitution Preservation (`Generic/SubstInitFinalDag.lean`)

Companion module to `Generic/SubstInitFinal.lean` proving Stage 2b general-DAG substitution
preservation from `InitSymGen` and `FinalSymGen` (in `Generic/BorrowCheck.lean`) under
`ValidTySubst` into concrete `LLBCSharp.InitSymDag.mk` and `LLBCSharp.FinalSymDag.mk`,
together with the `absIds` / `remSlotTysForSubst` / `BorrowChecksSafeNested` assembly helpers
needed by `SubstTop.lean`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp

namespace SubstInitFinalDag

/-! ## Section 1: DAG-Specific Guards, Lowering Maps, & Pure Type/Link/Disjointness Helpers -/

/-- Check that every bare `.tvar α` outside `&mut (.tvar α)` instantiates to a type whose
    borrows (if any) have `isSymProjHeadDag = true` (vacuously `true` for `&mut T` shapes like
    `swap`/`choose`/`f_mut2`, and true for `MutexGuard<'c, Int>` or borrow-free `T`). -/
def tvarSymProjOk (tps : List TyParamDecl) (θ : TySubst) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ | .adt _ => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => tvarSymProjOk tps θ τ₀ && tvarSymProjOk tps θ τ₁
  | .ref _ τ | .unsafeCell τ => tvarSymProjOk tps θ τ
  | .refMut _ (.tvar _) => true
  | .refMut _ τ => tvarSymProjOk tps θ τ
  | .tvar α =>
    match tps.find? (fun tp => tp.id == α) with
    | some tp =>
      tp.noBorrows ||
      let τs := LLBCSharp.toSymbolicTy (θ tp.id)
      !τs.hasBorrows || τs.isSymProjHeadDag
    | none => true

/-- Check that `τ` avoids nested mutable references inside `.sum`, `.ref`, or `.unsafeCell`
    while permitting arbitrary `.pair`/`.refMut` combinations (including `&'a mut T`). -/
def gtyDagShapeOk (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ | .tvar _ | .adt _ => true
  | .pair τ₀ τ₁ => gtyDagShapeOk tps τ₀ && gtyDagShapeOk tps τ₁
  | .sum τ₀ τ₁ => !τ₀.hasBorrowsOf tps && !τ₁.hasBorrowsOf tps
  | .ref _ τ | .unsafeCell τ => !τ.hasBorrowsOf tps
  | .refMut ρ τ_in => (ρ != LLBCSharp.staticRegion || !τ_in.hasBorrowsOf tps) && gtyDagShapeOk tps τ_in

/-- Check that no explicit region `ρ ∈ gfd.regions` appears nested inside `&^ρ' mut ...`
    in `gfd.params` or `gfd.retTy`. -/
def explicitNotNestedInMut (gfd : GFunDecl) : Bool :=
  gfd.regions.all fun ρ =>
    gfd.params.all (fun (_, τ) => (τ.collectOuterOf ρ gfd.tyParams).isEmpty) &&
    (gfd.retTy.collectOuterOf ρ gfd.tyParams).isEmpty

/-- Keep `pipeIds` entries corresponding to borrow-bearing instantiated implicit parameters
    that have at least one outer explicit region wrapping them (`gfd.outerRegionsOfImplicit r ≠ []`). -/
def keptPipeIds (gfd : GFunDecl) (θ : TySubst)
    (pipeIds : List LLBCSharp.AbsId) : List LLBCSharp.AbsId :=
  ((pipeIds.zip gfd.implicitRegions).filter (fun (_, (tp, r_tp)) =>
    (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows &&
    !(gfd.outerRegionsOfImplicit r_tp).isEmpty)).map Prod.fst

/-- Concrete DAG `allAbsIds` list on `substGState gfd.tyParams θ Ω₀`:
    all explicit `absIds`, followed for each non-erased `(tp, r_tp)` by `[id_pipe, id_main]`
    if `gfd.outerRegionsOfImplicit r_tp ≠ []` else `[id_main]`. -/
def dagAllAbsIds (gfd : GFunDecl) (θ : TySubst)
    (absIds pipeIds mainImpIds : List LLBCSharp.AbsId) : List LLBCSharp.AbsId :=
  absIds ++
    (((pipeIds.zip mainImpIds).zip gfd.implicitRegions).flatMap fun ((id_p, id_m), (tp, r_tp)) =>
      if (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows then
        if (gfd.outerRegionsOfImplicit r_tp).isEmpty then [id_m] else [id_p, id_m]
      else [])

/-- Lower an implicit pipe-projector map `P : RegionVar → List GAbsProj` into concrete
    `RegionVar → List AbsProj` indexed by the instantiated implicit region `c`. -/
def lowerDagPipeMap (tps : List TyParamDecl) (θ : TySubst)
    (P : LLBC.RegionVar → List GAbsProj) : LLBC.RegionVar → List LLBCSharp.AbsProj :=
  fun r =>
    match tps.find? (fun tp =>
        !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
    | some tp =>
      match tp.implicitRegion with
      | some r_tp => (P r_tp).filterMap (substGAbsProj? tps θ)
      | none => []
    | none => []

end SubstInitFinalDag

section PureDagHelpers

private theorem toSymbolicTy_hasShrBorrows (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).hasShrBorrows = τ.hasShrBorrows := by
  induction τ <;> simp [LLBCSharp.toSymbolicTy, Ty.hasShrBorrows, LLBC.Ty.hasShrBorrows, *]

private theorem toSymbolicTy_allRegions (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).allRegions = τ.allRegions := by
  induction τ <;> simp [LLBCSharp.toSymbolicTy, Ty.allRegions, LLBC.Ty.allRegions, *]

private theorem toSymbolicTy_containsRegion (ρ : LLBC.RegionVar) (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).containsRegion ρ = τ.containsRegion ρ := by
  induction τ <;> simp [LLBCSharp.toSymbolicTy, Ty.containsRegion, LLBC.Ty.containsRegion, *]

mutual
private theorem containsRegion_llbcTyList_iff_mem_allRegions (ρ : LLBC.RegionVar) :
    ∀ (τs : LLBC.TyList), τs.containsRegion ρ = true ↔ ρ ∈ τs.allRegions
  | .nil => by simp [LLBC.TyList.containsRegion, LLBC.TyList.allRegions]
  | .cons t ts => by
    simp only [LLBC.TyList.containsRegion, LLBC.TyList.allRegions, Bool.or_eq_true, List.mem_append,
      containsRegion_llbcTy_iff_mem_allRegions ρ t, containsRegion_llbcTyList_iff_mem_allRegions ρ ts]

private theorem containsRegion_llbcTy_iff_mem_allRegions (ρ : LLBC.RegionVar) :
    ∀ (τ : LLBC.Ty), τ.containsRegion ρ = true ↔ ρ ∈ τ.allRegions
  | .bool | .int | .unit | .rawPtr _ => by simp [LLBC.Ty.containsRegion, LLBC.Ty.allRegions]
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
    simp only [LLBC.Ty.containsRegion, LLBC.Ty.allRegions, Bool.or_eq_true, List.mem_append,
      containsRegion_llbcTy_iff_mem_allRegions ρ τ₀, containsRegion_llbcTy_iff_mem_allRegions ρ τ₁]
  | .ref ρ' τ | .refMut ρ' τ => by
    simp only [LLBC.Ty.containsRegion, LLBC.Ty.allRegions, Bool.or_eq_true, List.mem_cons,
      beq_iff_eq, containsRegion_llbcTy_iff_mem_allRegions ρ τ]
  | .unsafeCell τ => containsRegion_llbcTy_iff_mem_allRegions ρ τ
  | .adt s => by
    cases s with
    | mk _ args _ _ _ _ _ =>
      simp only [LLBC.Ty.containsRegion, LLBC.Ty.allRegions, LLBC.AdtSpec.containsRegion_eq,
        LLBC.AdtSpec.allRegions_eq, Bool.or_eq_true, List.contains_iff_mem, List.mem_append,
        LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs]
      rw [containsRegion_llbcTyList_iff_mem_allRegions ρ args]
end

private theorem nodup_id_eq : ∀ {tps : List TyParamDecl}, (tps.map TyParamDecl.id).Nodup →
    ∀ {tp₁ tp₂ : TyParamDecl}, tp₁ ∈ tps → tp₂ ∈ tps → tp₁.id = tp₂.id → tp₁ = tp₂
  | [], _, _, _, h1, _, _ => by cases h1
  | tp :: rest, hnd, tp₁, tp₂, h1, h2, hid => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1r <;> rcases List.mem_cons.mp h2 with rfl | h2r
    · rfl
    · exact False.elim (hnd.1 ⟨tp₂, h2r, hid.symm⟩)
    · exact False.elim (hnd.1 ⟨tp₁, h1r, hid⟩)
    · exact nodup_id_eq hnd.2 h1r h2r hid

private theorem allRegions_llbcTyList_eq_nil_of_hasBorrows_false :
    ∀ (l : LLBC.TyList), l.hasBorrows = false → l.allRegions = []
  | .nil, _ => rfl
  | .cons t ts, hl => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hl
    have h0 : (LLBCSharp.toSymbolicTy t).hasBorrows = false := by
      rw [LLBCSharp.toSymbolicTy_hasBorrows]; exact hl.1
    have ht := SubstInitFinal.allRegions_ty_eq_nil_of_hasBorrows_false h0
    rw [toSymbolicTy_allRegions] at ht
    simp [LLBC.TyList.allRegions, ht, allRegions_llbcTyList_eq_nil_of_hasBorrows_false ts hl.2]

private theorem containsRegion_iff_mem_allRegions (ρ : LLBC.RegionVar) (τ : LLBCSharp.Ty) :
    τ.containsRegion ρ = true ↔ ρ ∈ τ.allRegions := by
  have h := containsRegion_llbcTy_iff_mem_allRegions ρ (LLBCSharp.ofSymbolicTy τ)
  rw [← toSymbolicTy_containsRegion ρ (LLBCSharp.ofSymbolicTy τ),
    ← toSymbolicTy_allRegions (LLBCSharp.ofSymbolicTy τ),
    LLBCSharp.toSymbolicTy_ofSymbolicTy] at h
  exact h

private theorem containsRegion_false_of_hasBorrows_false {τ : LLBCSharp.Ty} {ρ : LLBC.RegionVar}
    (hb : τ.hasBorrows = false) : τ.containsRegion ρ = false := by
  cases hc : τ.containsRegion ρ
  · rfl
  · have hm := (containsRegion_iff_mem_allRegions ρ τ).mp hc
    rw [SubstInitFinal.allRegions_ty_eq_nil_of_hasBorrows_false hb] at hm
    cases hm

private theorem hasBorrows_true_of_containsRegion {ρ : LLBC.RegionVar} :
    ∀ {τ : LLBCSharp.Ty}, τ.containsRegion ρ = true → τ.hasBorrows = true
  | τ, hc => by
    cases hb : τ.hasBorrows
    · rw [containsRegion_false_of_hasBorrows_false hb] at hc; cases hc
    · rfl

private theorem flatMut_of_hasBorrows_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.flatMut = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.flatMut, flatMut_of_hasBorrows_false h.1, flatMut_of_hasBorrows_false h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h
  | .unsafeCell _, h => by simp [Ty.hasBorrows] at h; simp [Ty.flatMut, h]
  | .adt _, h => by
    simp only [Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    simp [Ty.flatMut, LLBC.AdtSpec.flatMut_eq, h.2]

private theorem noRefInRef_of_hasBorrows_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.noRefInRef = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.noRefInRef, noRefInRef_of_hasBorrows_false h.1, noRefInRef_of_hasBorrows_false h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h
  | .unsafeCell _, h => by
    simp only [Ty.hasBorrows] at h
    simp [Ty.noRefInRef, noRefInRef_of_hasBorrows_false h]

private theorem hasTopRef_false_of_hasBorrows_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.hasTopRef = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.hasTopRef, hasTopRef_false_of_hasBorrows_false h.1,
      hasTopRef_false_of_hasBorrows_false h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h
  | .unsafeCell _, h => by simp [Ty.hasBorrows] at h; rfl

mutual
private theorem hasShrBorrows_substGTyList_false {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (hnoBorShr : ∀ tp ∈ tps, tp.noBorrows = true → (LLBCSharp.toSymbolicTy (θ tp.id)).hasShrBorrows = false) :
    ∀ {τs : GTyList}, tvarInList tps τs = true → τs.hasShrBorrowsOf tps = false →
      (substGTyList θ τs).hasShrBorrows = false
  | .nil, _, _ => rfl
  | .cons τ τs, htv, hns => by
    simp only [tvarInList, Bool.and_eq_true] at htv
    simp only [GTyList.hasShrBorrowsOf, Bool.or_eq_false_iff] at hns
    simp only [substGTyList, LLBC.TyList.hasShrBorrows, Bool.or_eq_false_iff]
    have h1 : (substGTy θ τ).hasShrBorrows = false := by
      rw [← toSymbolicTy_hasShrBorrows]
      exact hasShrBorrows_substGTySym_false hval hnoBorShr htv.1 hns.1
    exact ⟨h1, hasShrBorrows_substGTyList_false hval hnoBorShr htv.2 hns.2⟩

private theorem hasShrBorrows_substGAdtSpec_false {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (hnoBorShr : ∀ tp ∈ tps, tp.noBorrows = true → (LLBCSharp.toSymbolicTy (θ tp.id)).hasShrBorrows = false) :
    ∀ {s : GAdtSpec}, tvarInAdt tps s = true → s.hasShrBorrowsOf tps = false →
      (substGAdtSpec θ s).hasShrBorrows = false
  | .mk _ args _ _ _ _ _ _ _ bms, htv, hns => by
    simp only [tvarInAdt] at htv
    simp only [GAdtSpec.hasShrBorrowsOf, Bool.or_eq_false_iff] at hns
    simp only [substGAdtSpec, LLBC.AdtSpec.hasShrBorrows_eq,
      LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.typeArgs, Bool.or_eq_false_iff]
    exact ⟨hns.1, hasShrBorrows_substGTyList_false hval hnoBorShr htv hns.2⟩

private theorem hasShrBorrows_substGTySym_false {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (hnoBorShr : ∀ tp ∈ tps, tp.noBorrows = true → (LLBCSharp.toSymbolicTy (θ tp.id)).hasShrBorrows = false) :
    ∀ {τ : GTy}, tvarIn tps τ = true → τ.hasShrBorrowsOf tps = false →
      (substGTySym θ τ).hasShrBorrows = false
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ => rfl
  | .pair τ₀ τ₁, htv, hns | .sum τ₀ τ₁, htv, hns => by
    simp only [tvarIn, Bool.and_eq_true] at htv
    simp only [GTy.hasShrBorrowsOf, Bool.or_eq_false_iff] at hns
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.hasShrBorrows, Bool.or_eq_false_iff]
    exact ⟨hasShrBorrows_substGTySym_false hval hnoBorShr htv.1 hns.1,
      hasShrBorrows_substGTySym_false hval hnoBorShr htv.2 hns.2⟩
  | .ref _ _, _, hns => by simp [GTy.hasShrBorrowsOf] at hns
  | .refMut _ τ, htv, hns | .unsafeCell τ, htv, hns => by
    simp only [tvarIn] at htv
    simp only [GTy.hasShrBorrowsOf] at hns
    simpa [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.hasShrBorrows] using
      hasShrBorrows_substGTySym_false hval hnoBorShr htv hns
  | .adt s, htv, hns => by
    simp only [tvarIn] at htv
    simp only [GTy.hasShrBorrowsOf] at hns
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.hasShrBorrows]
    exact hasShrBorrows_substGAdtSpec_false hval hnoBorShr htv hns
  | .tvar α, htv, hns => by
    simp only [tvarIn, List.any_eq_true, beq_iff_eq] at htv
    obtain ⟨tp, htp, rfl⟩ := htv
    simp only [GTy.hasShrBorrowsOf] at hns
    cases hf : tps.find? (·.id == tp.id) with
    | none =>
      exfalso
      exact (by simpa using List.find?_eq_none.mp hf tp htp : tp.id ≠ tp.id) rfl
    | some tp' =>
      have hsat := SubstInitFinal.find?_sat hf
      rw [hf] at hns
      simp only [beq_iff_eq, Bool.not_eq_false'] at hsat hns
      have hτ : substGTySym θ (.tvar tp.id) = LLBCSharp.toSymbolicTy (θ tp'.id) := by
        dsimp only [substGTySym, substGTy]
        rw [hsat.2]
      rw [hτ]
      exact hnoBorShr tp' hsat.1 hns
end

private theorem containsLoan_substGVal_eq (θ : TySubst) (ℓ : LLBC.Loan) :
    ∀ v : GVal, (substGVal θ v).containsLoan ℓ = v.containsLoan ℓ
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .sym _ _ => rfl
  | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .symB _ τ => by
    dsimp only [substGVal, substGValWith, GVal.containsLoan]
    cases (substGTySym θ τ).hasBorrows <;> rfl
  | .pair v₀ v₁ => by
    simp only [substGVal, substGValWith, Val.containsLoan, GVal.containsLoan]
    change ((substGVal θ v₀).containsLoan ℓ || (substGVal θ v₁).containsLoan ℓ) =
      (v₀.containsLoan ℓ || v₁.containsLoan ℓ)
    rw [containsLoan_substGVal_eq θ ℓ v₀, containsLoan_substGVal_eq θ ℓ v₁]
  | .left v _ | .right _ v => by
    simp only [substGVal, substGValWith, Val.containsLoan, GVal.containsLoan]
    exact containsLoan_substGVal_eq θ ℓ v
  | .borrowMut ℓ' v | .loanShr ℓ' v => by
    simp only [substGVal, substGValWith, Val.containsLoan, GVal.containsLoan]
    change (ℓ == ℓ' || (substGVal θ v).containsLoan ℓ) = (ℓ == ℓ' || v.containsLoan ℓ)
    rw [containsLoan_substGVal_eq θ ℓ v]

private theorem lowerFlatAbsMap_append (tps : List TyParamDecl) (θ : TySubst)
    (A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj)
    (M₀ M₁ : LLBC.RegionVar → List GAbsProj) :
    lowerFlatAbsMap false (fun _ => 0) tps θ
      (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2)) (fun r => M₀ r ++ M₁ r) =
    fun r =>
      ((lowerFlatAbsMap false (fun _ => 0) tps θ A₀ M₀ r).1 ++
         (lowerFlatAbsMap false (fun _ => 0) tps θ A₁ M₁ r).1,
       (lowerFlatAbsMap false (fun _ => 0) tps θ A₀ M₀ r).2 ++
         (lowerFlatAbsMap false (fun _ => 0) tps θ A₁ M₁ r).2) := by
  funext r
  dsimp only [lowerFlatAbsMap]
  cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r])
  · simp [List.map_append, List.filterMap_append]
  · rename_i tp
    cases hreg : tp.implicitRegion <;> simp [hreg, List.filterMap_append]

private theorem lowerDagPipeMap_append (tps : List TyParamDecl) (θ : TySubst)
    (P₀ P₁ : LLBC.RegionVar → List GAbsProj) :
    SubstInitFinalDag.lowerDagPipeMap tps θ (fun r => P₀ r ++ P₁ r) =
    fun r => SubstInitFinalDag.lowerDagPipeMap tps θ P₀ r ++
             SubstInitFinalDag.lowerDagPipeMap tps θ P₁ r := by
  funext r
  dsimp only [SubstInitFinalDag.lowerDagPipeMap]
  cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r])
  · simp
  · rename_i tp
    cases hreg : tp.implicitRegion <;> simp [hreg, List.filterMap_append]

private theorem absMapDag_containsSym_lowerFlat (tps : List TyParamDecl) (θ : TySubst)
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    {σ : LLBCSharp.SymId}
    (h : AbsMapDag.containsSym (lowerFlatAbsMap false (fun _ => 0) tps θ A M) σ) :
    GAbsMap.containsSym A P M σ := by
  rcases h with ⟨r, ⟨w, hw, hs⟩ | ⟨p, hp, hs⟩⟩
  · dsimp only [lowerFlatAbsMap] at hw
    cases hf : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
    | none =>
      rw [hf] at hw
      obtain ⟨gv, hgv, rfl⟩ := List.mem_map.mp hw
      exact ⟨r, .inl (List.any_eq_true.mpr ⟨gv, hgv, by
        rwa [← SubstInitFinal.containsSym_substGValWith false (fun _ => 0) θ σ gv]⟩)⟩
    | some tp =>
      rw [hf] at hw
      cases hr : tp.implicitRegion <;> simp [hr] at hw
  · dsimp only [lowerFlatAbsMap] at hp
    cases hf : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
    | none =>
      rw [hf] at hp
      obtain ⟨gp, hgp, hopt⟩ := List.mem_filterMap.mp hp
      rw [SubstInitFinal.containsSym_substGAbsProj? hopt] at hs
      exact ⟨r, .inr (.inl (List.any_eq_true.mpr ⟨gp, hgp, hs⟩))⟩
    | some tp =>
      cases hr : tp.implicitRegion with
      | none => simp [hf, hr] at hp
      | some r_tp =>
        simp only [hf, hr, Bool.false_eq_true, ↓reduceIte] at hp
        obtain ⟨gp, hgp, hopt⟩ := List.mem_filterMap.mp hp
        rw [SubstInitFinal.containsSym_substGAbsProj? hopt] at hs
        exact ⟨r_tp, .inr (.inr (.inr (List.any_eq_true.mpr ⟨gp, hgp, hs⟩)))⟩

private theorem pipeProjMapDag_containsSym_lowerPipe (tps : List TyParamDecl) (θ : TySubst)
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    {σ : LLBCSharp.SymId}
    (h : PipeProjMapDag.containsSym (SubstInitFinalDag.lowerDagPipeMap tps θ P) σ) :
    GAbsMap.containsSym A P M σ := by
  rcases h with ⟨r, p, hp, hs⟩
  dsimp only [SubstInitFinalDag.lowerDagPipeMap] at hp
  cases hf : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
  | none => rw [hf] at hp; cases hp
  | some tp =>
    cases hr : tp.implicitRegion with
    | none => simp [hf, hr] at hp
    | some r_tp =>
      simp only [hf, hr] at hp
      obtain ⟨gp, hgp, hopt⟩ := List.mem_filterMap.mp hp
      rw [SubstInitFinal.containsSym_substGAbsProj? hopt] at hs
      exact ⟨r_tp, .inr (.inr (.inl (List.any_eq_true.mpr ⟨gp, hgp, hs⟩)))⟩

private theorem absMapDag_containsLoan_lowerFlat (tps : List TyParamDecl) (θ : TySubst)
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    {ℓ : LLBC.Loan}
    (h : AbsMapDag.containsLoan (lowerFlatAbsMap false (fun _ => 0) tps θ A M) ℓ) :
    GAbsMap.containsLoan A P M ℓ := by
  rcases h with ⟨r, ⟨w, hw, hl⟩ | ⟨p, hp, hl⟩⟩
  · dsimp only [lowerFlatAbsMap] at hw
    cases hf : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
    | none =>
      rw [hf] at hw
      obtain ⟨gv, hgv, rfl⟩ := List.mem_map.mp hw
      exact ⟨r, .inl (List.any_eq_true.mpr ⟨gv, hgv, by rwa [← containsLoan_substGVal_eq θ ℓ gv]⟩)⟩
    | some tp =>
      rw [hf] at hw
      cases hr : tp.implicitRegion <;> simp [hr] at hw
  · dsimp only [lowerFlatAbsMap] at hp
    cases hf : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
    | none =>
      rw [hf] at hp
      obtain ⟨gp, hgp, hopt⟩ := List.mem_filterMap.mp hp
      rw [SubstInitFinal.containsLoan_substGAbsProj? hopt] at hl
      exact ⟨r, .inr (.inl (List.any_eq_true.mpr ⟨gp, hgp, hl⟩))⟩
    | some tp =>
      cases hr : tp.implicitRegion with
      | none => simp [hf, hr] at hp
      | some r_tp =>
        simp only [hf, hr, Bool.false_eq_true, ↓reduceIte] at hp
        obtain ⟨gp, hgp, hopt⟩ := List.mem_filterMap.mp hp
        rw [SubstInitFinal.containsLoan_substGAbsProj? hopt] at hl
        exact ⟨r_tp, .inr (.inr (.inr (List.any_eq_true.mpr ⟨gp, hgp, hl⟩)))⟩

private theorem pipeProjMapDag_containsLoan_lowerPipe (tps : List TyParamDecl) (θ : TySubst)
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    {ℓ : LLBC.Loan}
    (h : PipeProjMapDag.containsLoan (SubstInitFinalDag.lowerDagPipeMap tps θ P) ℓ) :
    GAbsMap.containsLoan A P M ℓ := by
  rcases h with ⟨r, p, hp, hl⟩
  dsimp only [SubstInitFinalDag.lowerDagPipeMap] at hp
  cases hf : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
  | none => rw [hf] at hp; cases hp
  | some tp =>
    cases hr : tp.implicitRegion with
    | none => simp [hf, hr] at hp
    | some r_tp =>
      simp only [hf, hr] at hp
      obtain ⟨gp, hgp, hopt⟩ := List.mem_filterMap.mp hp
      rw [SubstInitFinal.containsLoan_substGAbsProj? hopt] at hl
      exact ⟨r_tp, .inr (.inr (.inl (List.any_eq_true.mpr ⟨gp, hgp, hl⟩)))⟩

private theorem disjAbsDagLoan_lowerDag (tps : List TyParamDecl) (θ : TySubst)
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hdisj : DisjGAbsLoan A₀ P₀ M₀ A₁ P₁ M₁) :
    DisjAbsDagLoan (lowerFlatAbsMap false (fun _ => 0) tps θ A₀ M₀)
      (SubstInitFinalDag.lowerDagPipeMap tps θ P₀)
      (lowerFlatAbsMap false (fun _ => 0) tps θ A₁ M₁)
      (SubstInitFinalDag.lowerDagPipeMap tps θ P₁) := by
  intro ℓ h0
  have hg0 : GAbsMap.containsLoan A₀ P₀ M₀ ℓ :=
    h0.elim (absMapDag_containsLoan_lowerFlat tps θ) (pipeProjMapDag_containsLoan_lowerPipe tps θ)
  have hg1 := hdisj ℓ hg0
  exact ⟨fun h => hg1 (absMapDag_containsLoan_lowerFlat tps θ h),
    fun h => hg1 (pipeProjMapDag_containsLoan_lowerPipe tps θ h)⟩

private theorem disjAbsDagSym_lowerDag (tps : List TyParamDecl) (θ : TySubst)
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hdisj : DisjGAbsSym A₀ P₀ M₀ A₁ P₁ M₁) :
    DisjAbsDagSym (lowerFlatAbsMap false (fun _ => 0) tps θ A₀ M₀)
      (SubstInitFinalDag.lowerDagPipeMap tps θ P₀)
      (lowerFlatAbsMap false (fun _ => 0) tps θ A₁ M₁)
      (SubstInitFinalDag.lowerDagPipeMap tps θ P₁) := by
  intro σ h0
  have hg0 : GAbsMap.containsSym A₀ P₀ M₀ σ :=
    h0.elim (absMapDag_containsSym_lowerFlat tps θ) (pipeProjMapDag_containsSym_lowerPipe tps θ)
  have hg1 := hdisj σ hg0
  exact ⟨fun h => hg1 (absMapDag_containsSym_lowerFlat tps θ h),
    fun h => hg1 (pipeProjMapDag_containsSym_lowerPipe tps θ h)⟩

private theorem disjProjOutputDag_lowerDag (tps : List TyParamDecl) (θ : TySubst)
    {v₀ v₁ : GVal} {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hdisj : DisjProjOutputGen v₀ A₀ P₀ M₀ v₁ A₁ P₁ M₁) :
    DisjProjOutputDag (substGVal θ v₀) (lowerFlatAbsMap false (fun _ => 0) tps θ A₀ M₀)
      (SubstInitFinalDag.lowerDagPipeMap tps θ P₀)
      (substGVal θ v₁) (lowerFlatAbsMap false (fun _ => 0) tps θ A₁ M₁)
      (SubstInitFinalDag.lowerDagPipeMap tps θ P₁) := by
  refine ⟨fun σ h0 => ?_, fun ℓ h0 => ?_⟩
  · have hg0 : v₀.containsSym σ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ := by
      rcases h0 with hv | ha | hp
      · exact .inl (by rwa [← SubstInitFinal.containsSym_substGValWith false (fun _ => 0) θ σ v₀])
      · exact .inr (absMapDag_containsSym_lowerFlat tps θ ha)
      · exact .inr (pipeProjMapDag_containsSym_lowerPipe tps θ hp)
    have hg1 := hdisj.2 σ hg0
    refine ⟨?_, fun h => hg1.2 (absMapDag_containsSym_lowerFlat tps θ h),
      fun h => hg1.2 (pipeProjMapDag_containsSym_lowerPipe tps θ h)⟩
    dsimp only [substGVal]
    rw [SubstInitFinal.containsSym_substGValWith false (fun _ => 0) θ σ v₁]
    exact hg1.1
  · have hg0 : v₀.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₀ P₀ M₀ ℓ := by
      rcases h0 with hv | ha | hp
      · exact .inl (by rwa [← containsLoan_substGVal_eq θ ℓ v₀])
      · exact .inr (absMapDag_containsLoan_lowerFlat tps θ ha)
      · exact .inr (pipeProjMapDag_containsLoan_lowerPipe tps θ hp)
    have hg1 := hdisj.1 ℓ hg0
    refine ⟨?_, fun h => hg1.2 (absMapDag_containsLoan_lowerFlat tps θ h),
      fun h => hg1.2 (pipeProjMapDag_containsLoan_lowerPipe tps θ h)⟩
    rw [containsLoan_substGVal_eq θ ℓ v₁]
    exact hg1.1

private theorem mutBeforeSymProjDag_substGInternalLink {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (hnoBorShr : ∀ tp ∈ tps, tp.noBorrows = true → (LLBCSharp.toSymbolicTy (θ tp.id)).hasShrBorrows = false) :
    ∀ {ls : List GInternalLink},
      (∀ l ∈ ls, match l with | .mutLoan _ τ | .symProj _ τ => tvarIn tps τ = true) →
      GInternalLink.mutBeforeSymProjGen tps ls = true →
      LLBCSharp.InternalLink.mutBeforeSymProjDag
        (ls.map (SubstInitFinal.substGInternalLink θ)) = true
  | [], _, _ => rfl
  | .mutLoan ℓ τ :: rest, htv, hord => by
    simp only [GInternalLink.mutBeforeSymProjGen, Bool.and_eq_true, Bool.not_eq_true'] at hord
    have hb : (substGTySym θ τ).hasBorrows = false :=
      SubstInitFinal.hasBorrows_substGTySym_false hval (htv _ List.mem_cons_self) hord.1
    have ih := mutBeforeSymProjDag_substGInternalLink hval hnoBorShr
      (fun l hl => htv l (List.mem_cons_of_mem _ hl)) hord.2
    simp only [List.map_cons, SubstInitFinal.substGInternalLink,
      LLBCSharp.InternalLink.mutBeforeSymProjDag, hb, Bool.not_false, Bool.true_or,
      Bool.true_and]
    exact ih
  | .symProj σ τ :: rest, _, hord => by
    simp only [GInternalLink.mutBeforeSymProjGen, List.all_eq_true] at hord
    simp only [List.map_cons, SubstInitFinal.substGInternalLink,
      LLBCSharp.InternalLink.mutBeforeSymProjDag, List.all_eq_true, List.mem_map]
    rintro l' ⟨l, hl, rfl⟩
    have hlo := hord l hl
    cases l with
    | mutLoan _ _ => cases hlo
    | symProj _ _ => rfl

private theorem lowerFlatAbsMap_empty (tps : List TyParamDecl) (θ : TySubst) :
    lowerFlatAbsMap false (fun _ => 0) tps θ (fun _ => ([], [])) (fun _ => []) =
      fun _ => ([], []) := by
  funext r
  dsimp only [lowerFlatAbsMap]
  cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r])
  · rfl
  · rename_i tp; cases hreg : tp.implicitRegion <;> simp [hreg]

private theorem lowerDagPipeMap_empty (tps : List TyParamDecl) (θ : TySubst) :
    SubstInitFinalDag.lowerDagPipeMap tps θ (fun _ => []) = fun _ => [] := by
  funext r
  dsimp only [SubstInitFinalDag.lowerDagPipeMap]
  cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r])
  · rfl
  · rename_i tp; cases hreg : tp.implicitRegion <;> simp [hreg]

private theorem map_substGVal_any_containsSym (θ : TySubst) (σ : LLBCSharp.SymId) (vs : List GVal) :
    ((vs.map (substGVal θ)).any (Val.containsSym σ)) = vs.any (GVal.containsSym σ) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.any_cons, ih]
    dsimp only [substGVal]
    rw [SubstInitFinal.containsSym_substGValWith false (fun _ => 0) θ σ v]

private theorem map_substGVal_any_containsLoan (θ : TySubst) (ℓ : LLBC.Loan) (vs : List GVal) :
    ((vs.map (substGVal θ)).any (Val.containsLoan ℓ)) = vs.any (GVal.containsLoan ℓ) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.any_cons, ih, containsLoan_substGVal_eq]

private theorem disjProjOutputDagList_lowerDag (tps : List TyParamDecl) (θ : TySubst)
    {v₀ : GVal} {vs : List GVal} {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hdisj : DisjProjOutputGenList v₀ A₀ P₀ M₀ vs A₁ P₁ M₁) :
    DisjProjOutputDagList (substGVal θ v₀) (lowerFlatAbsMap false (fun _ => 0) tps θ A₀ M₀)
      (SubstInitFinalDag.lowerDagPipeMap tps θ P₀)
      (vs.map (substGVal θ)) (lowerFlatAbsMap false (fun _ => 0) tps θ A₁ M₁)
      (SubstInitFinalDag.lowerDagPipeMap tps θ P₁) := by
  refine ⟨fun σ h0 => ?_, fun ℓ h0 => ?_⟩
  · have hg0 : v₀.containsSym σ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ := by
      rcases h0 with hv | ha | hp
      · exact .inl (by
          dsimp only [substGVal] at hv
          rwa [← SubstInitFinal.containsSym_substGValWith false (fun _ => 0) θ σ v₀])
      · exact .inr (absMapDag_containsSym_lowerFlat tps θ ha)
      · exact .inr (pipeProjMapDag_containsSym_lowerPipe tps θ hp)
    have hg1 := hdisj.2 σ hg0
    refine ⟨?_, fun h => hg1.2 (absMapDag_containsSym_lowerFlat tps θ h),
      fun h => hg1.2 (pipeProjMapDag_containsSym_lowerPipe tps θ h)⟩
    rw [map_substGVal_any_containsSym]
    exact hg1.1
  · have hg0 : v₀.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₀ P₀ M₀ ℓ := by
      rcases h0 with hv | ha | hp
      · exact .inl (by rwa [← containsLoan_substGVal_eq θ ℓ v₀])
      · exact .inr (absMapDag_containsLoan_lowerFlat tps θ ha)
      · exact .inr (pipeProjMapDag_containsLoan_lowerPipe tps θ hp)
    have hg1 := hdisj.1 ℓ hg0
    refine ⟨?_, fun h => hg1.2 (absMapDag_containsLoan_lowerFlat tps θ h),
      fun h => hg1.2 (pipeProjMapDag_containsLoan_lowerPipe tps θ h)⟩
    rw [map_substGVal_any_containsLoan]
    exact hg1.1

end PureDagHelpers

/-! ## Section 2: `ProjOutputGen` & `InitExternGen` -> Stage 2b DAG Judgments -/

section ProjAndExternDag

private theorem not_mem_allRegions_of_explicit {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {tp : TyParamDecl} (htp : tp ∈ tps) {ρ : LLBC.RegionVar}
    (hexp : (ρ == LLBCSharp.staticRegion || fnRegs.contains ρ) = true) :
    ρ ∉ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
  intro hmem
  rcases Bool.or_eq_true_iff.mp hexp with hst | hfn
  · rw [beq_iff_eq.mp hst] at hmem
    have hcr := (containsRegion_iff_mem_allRegions LLBCSharp.staticRegion _).mpr hmem
    rw [hval.not_containsStatic htp] at hcr; cases hcr
  · exact (hval tp htp).2.2.2.2.2.2.2.2.2.2.1 ρ hmem (List.contains_iff_mem.mp hfn)

private theorem noMutStaticBorrows_of_hasBorrowsOf_false_dag {tps : List TyParamDecl} :
    ∀ {τ : GTy}, τ.hasBorrowsOf tps = false → noMutStaticBorrows tps τ = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .tvar _, _ | .adt _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [noMutStaticBorrows, noMutStaticBorrows_of_hasBorrowsOf_false_dag h.1,
      noMutStaticBorrows_of_hasBorrowsOf_false_dag h.2]
  | .unsafeCell τ, h => noMutStaticBorrows_of_hasBorrowsOf_false_dag (τ := τ) h
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h

private theorem noMutStaticBorrows_of_gtyDagShapeOk {tps : List TyParamDecl} :
    ∀ {τ : GTy}, SubstInitFinalDag.gtyDagShapeOk tps τ = true → noMutStaticBorrows tps τ = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .tvar _, _ | .adt _, _ => rfl
  | .pair _ _, h => by
    simp only [SubstInitFinalDag.gtyDagShapeOk, Bool.and_eq_true] at h
    simp [noMutStaticBorrows, noMutStaticBorrows_of_gtyDagShapeOk h.1,
      noMutStaticBorrows_of_gtyDagShapeOk h.2]
  | .sum _ _, h => by
    simp only [SubstInitFinalDag.gtyDagShapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [noMutStaticBorrows, noMutStaticBorrows_of_hasBorrowsOf_false_dag h.1,
      noMutStaticBorrows_of_hasBorrowsOf_false_dag h.2]
  | .ref _ τ, h | .unsafeCell τ, h => by
    simp only [SubstInitFinalDag.gtyDagShapeOk, Bool.not_eq_true'] at h
    exact noMutStaticBorrows_of_hasBorrowsOf_false_dag (τ := τ) h
  | .refMut _ _, h => by
    simp only [SubstInitFinalDag.gtyDagShapeOk, Bool.and_eq_true] at h
    simp [noMutStaticBorrows, h.1, noMutStaticBorrows_of_gtyDagShapeOk h.2]

private theorem projOutputGen_subst_dag
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodupRegs : (fnRegs ++ (tps.filterMap fun tp =>
      if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd).Nodup) :
    ∀ {Ω : GState} {τ : GTy} {v : GVal}
      {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGen tps Ω τ v A P M →
      tvarIn tps τ = true →
      explicitRegsIn fnRegs τ = true →
      SubstInitFinalDag.tvarSymProjOk tps θ τ = true →
      adtTyArgsNoBorrows tps τ = true →
      ProjOutputDag (substGState tps θ Ω) (substGTySym θ τ) (substGVal θ v)
        (lowerFlatAbsMap false (fun _ => 0) tps θ A M)
        (SubstInitFinalDag.lowerDagPipeMap tps θ P)
  | Ω, _, _, _, _, _, .symbolic (τ := τ) (σ := σ) hnoBor hfreshSym, htv, _, _, _ => by
    have hb : (substGTySym θ τ).hasBorrows = false :=
      SubstInitFinal.hasBorrows_substGTySym_false hval htv hnoBor
    have hfs : (substGState tps θ Ω).FreshSym σ :=
      SubstInitFinal.freshSym_substGStateWith false (fun _ => 0) tps θ hfreshSym
    rw [lowerFlatAbsMap_empty, lowerDagPipeMap_empty]
    exact .symbolic hb hfs
  | Ω, _, _, _, _, _, .pair (τ₀ := τ₀) (τ₁ := τ₁) (v₀ := v₀) (v₁ := v₁) h₀ h₁ hdisj,
      htv, hexp, hsym, hadt => by
    simp only [tvarIn, explicitRegsIn, SubstInitFinalDag.tvarSymProjOk, adtTyArgsNoBorrows,
      Bool.and_eq_true] at htv hexp hsym hadt
    have ih₀ := projOutputGen_subst_dag tps fnRegs θ hval hnd_id hnone hnodupRegs
      h₀ htv.1 hexp.1 hsym.1 hadt.1
    have ih₁ := projOutputGen_subst_dag tps fnRegs θ hval hnd_id hnone hnodupRegs
      h₁ htv.2 hexp.2 hsym.2 hadt.2
    rw [lowerFlatAbsMap_append, lowerDagPipeMap_append]
    exact .pair ih₀ ih₁ (disjProjOutputDag_lowerDag tps θ hdisj)
  | Ω, _, _, _, _, _, .shared (ρ := ρ) (τ := τ) (σ := σ) (ℓ := ℓ) hnoBor hfreshSym hfreshLoan,
      htv, hexp, _, _ => by
    simp only [tvarIn, explicitRegsIn, Bool.and_eq_true] at htv hexp
    have hb : (substGTySym θ τ).hasBorrows = false :=
      SubstInitFinal.hasBorrows_substGTySym_false hval htv hnoBor
    have hfl : (substGTySym θ τ).flatMut = true := flatMut_of_hasBorrows_false hb
    have hnr : (substGTySym θ τ).noRefInRef = true := noRefInRef_of_hasBorrows_false hb
    have hnt : (substGTySym θ τ).hasTopRef = false := hasTopRef_false_of_hasBorrows_false hb
    have hfs : (substGState tps θ Ω).FreshSym σ :=
      SubstInitFinal.freshSym_substGStateWith false (fun _ => 0) tps θ hfreshSym
    have hfln : (substGState tps θ Ω).FreshLoan ℓ :=
      SubstInitFinal.freshLoan_substGStateWith false (fun _ => 0) tps θ hfreshLoan (fun h => by cases h)
    have hm_sym : Val.mkSym σ (substGTySym θ τ) = .sym σ (substGTySym θ τ) := by
      simp [Val.mkSym, hb]
    have hA : lowerFlatAbsMap false (fun _ => 0) tps θ
        (fun r => (if r == ρ then [.loanShr ℓ (.sym σ τ)] else [], [])) (fun _ => []) =
        fun ρ' => (if ρ' == ρ then [.loanShr ℓ (Val.mkSym σ (substGTySym θ τ))] else [], []) := by
      funext r
      dsimp only [lowerFlatAbsMap]
      cases hfind : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
      | none =>
        by_cases hr : (r == ρ) = true
        · simp [hr, substGValWith, hm_sym]
        · simp [hr]
      | some tp =>
        have hsat := SubstInitFinal.find?_sat hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hne : (r == ρ) = false := beq_false_of_ne (fun h =>
          not_mem_allRegions_of_explicit hval hsat.1 hexp.1 (by rw [← h, hsat.2.2]; exact List.mem_cons_self))
        cases hreg : tp.implicitRegion <;> simp [hreg, hne]
    rw [hA, lowerDagPipeMap_empty]
    exact .shared hfl hfs hfln hnr hnt
  | Ω, _, _, _, _, _, .mutPlain (ρ := ρ) (τ := τ) (σ := σ) (ℓ := ℓ) hnoBor hfreshSym hfreshLoan,
      htv, hexp, _, _ => by
    simp only [tvarIn, explicitRegsIn, Bool.and_eq_true] at htv hexp
    have hb : (substGTySym θ τ).hasBorrows = false :=
      SubstInitFinal.hasBorrows_substGTySym_false hval htv hnoBor
    have hfs : (substGState tps θ Ω).FreshSym σ :=
      SubstInitFinal.freshSym_substGStateWith false (fun _ => 0) tps θ hfreshSym
    have hfln : (substGState tps θ Ω).FreshLoan ℓ :=
      SubstInitFinal.freshLoan_substGStateWith false (fun _ => 0) tps θ hfreshLoan (fun h => by cases h)
    have hA : lowerFlatAbsMap false (fun _ => 0) tps θ
        (fun r => (if r == ρ then [.loanMut ℓ τ] else [], [])) (fun _ => []) =
        fun ρ' => (if ρ' == ρ then [.loanMut ℓ (substGTySym θ τ)] else [], []) := by
      funext r
      dsimp only [lowerFlatAbsMap]
      cases hfind : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
      | none =>
        by_cases hr : (r == ρ) = true
        · simp [hr, substGValWith]
        · simp [hr]
      | some tp =>
        have hsat := SubstInitFinal.find?_sat hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hne : (r == ρ) = false := beq_false_of_ne (fun h =>
          not_mem_allRegions_of_explicit hval hsat.1 hexp.1 (by rw [← h, hsat.2.2]; exact List.mem_cons_self))
        cases hreg : tp.implicitRegion <;> simp [hreg, hne]
    rw [hA, lowerDagPipeMap_empty]
    exact .mut hb hfs hfln
  | Ω, _, _, _, _, _,
      .mutNestedTvar (ρ := ρ) (tp := tp) (r_tp := r_tp) (ℓ := ℓ) (σ := σ)
        htp hnb hreg hnoSelf hfreshSym hfreshLoan,
      _, hexp, _, _ => by
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    have himp_uniq := SubstInitFinal.imp_uniq_of_nodup_regs hnd_id hnone (List.nodup_append.mp hnodupRegs).2.1
    have hval_tp := hval tp htp
    have hfs : (substGState tps θ Ω).FreshSym σ :=
      SubstInitFinal.freshSym_substGStateWith false (fun _ => 0) tps θ hfreshSym
    have hfln : (substGState tps θ Ω).FreshLoan ℓ :=
      SubstInitFinal.freshLoan_substGStateWith false (fun _ => 0) tps θ hfreshLoan (fun h => by cases h)
    let τ' := LLBCSharp.toSymbolicTy (θ tp.id)
    have hτ'_eq : substGTySym θ (.tvar tp.id) = τ' := rfl
    rcases SubstInitFinal.allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
        hval_tp.2.2.1 with ⟨hb, hregs_nil⟩ | ⟨c, hb, hregs_c⟩
    · have hv : substGVal θ (.borrowMut ℓ (.symB σ (.tvar tp.id))) = .borrowMut ℓ (.sym σ τ') := by
        dsimp only [substGVal, substGValWith]
        have hb' : (substGTySym θ (.tvar tp.id)).hasBorrows = false := hb
        rw [hb']
        rfl
      have hA : lowerFlatAbsMap false (fun _ => 0) tps θ
          (fun r => (if r == ρ then [.loanMut ℓ (.tvar tp.id)] else [], []))
          (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
          fun ρ' => (if ρ' == ρ then [.loanMut ℓ τ'] else [], []) := by
        funext r
        dsimp only [lowerFlatAbsMap]
        cases hfind : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
        | none =>
          by_cases hr : (r == ρ) = true
          · simp [hr, substGValWith, hτ'_eq]
          · simp [hr]
        | some tp' =>
          have hsat := SubstInitFinal.find?_sat hfind
          simp only [Bool.and_eq_true, beq_iff_eq] at hsat
          have hne_ρ : (r == ρ) = false := beq_false_of_ne (fun h =>
            not_mem_allRegions_of_explicit hval hsat.1 hexp.1 (by rw [← h, hsat.2.2]; exact List.mem_cons_self))
          have hne_id : tp'.id ≠ tp.id := fun h => by
            rw [h, hregs_nil] at hsat; cases hsat.2.2
          cases hreg' : tp'.implicitRegion with
          | none => simp [hreg', hne_ρ]
          | some r_tp' =>
            have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
              hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
            simp [hreg', hne_ρ, hne_r]
      have hP : SubstInitFinalDag.lowerDagPipeMap tps θ
          (fun r => if r == r_tp then [.pendingProjBorrows ℓ (.tvar tp.id) [r_tp]] else []) =
          fun _ => [] := by
        funext r
        dsimp only [SubstInitFinalDag.lowerDagPipeMap]
        cases hfind : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
        | none => rfl
        | some tp' =>
          have hsat := SubstInitFinal.find?_sat hfind
          simp only [Bool.and_eq_true, beq_iff_eq] at hsat
          have hne_id : tp'.id ≠ tp.id := fun h => by
            rw [h, hregs_nil] at hsat; cases hsat.2.2
          cases hreg' : tp'.implicitRegion with
          | none => simp [hreg']
          | some r_tp' =>
            have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
              hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
            simp [hreg', hne_r]
      change ProjOutputDag (substGState tps θ Ω) (.refMut ρ τ')
        (substGVal θ (.borrowMut ℓ (.symB σ (.tvar tp.id))))
        (lowerFlatAbsMap false (fun _ => 0) tps θ
          (fun r => (if r == ρ then [.loanMut ℓ (.tvar tp.id)] else [], []))
          (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []))
        (SubstInitFinalDag.lowerDagPipeMap tps θ
          (fun r => if r == r_tp then [.pendingProjBorrows ℓ (.tvar tp.id) [r_tp]] else []))
      rw [hv, hA, hP]
      exact .mut hb hfs hfln
    · have hv : substGVal θ (.borrowMut ℓ (.symB σ (.tvar tp.id))) = .borrowMut ℓ (.symB σ τ') := by
        dsimp only [substGVal, substGValWith]
        have hb' : (substGTySym θ (.tvar tp.id)).hasBorrows = true := hb
        rw [hb']
        rfl
      have hshape : τ'.nestedMutShapeOk = true := Ty.flatMut_imp_nestedMutShapeOk hval_tp.2.1
      have hnoSelf_c : τ'.containsRegion ρ = false := by
        cases hc : τ'.containsRegion ρ
        · rfl
        · exact absurd ((containsRegion_iff_mem_allRegions ρ τ').mp hc)
            (not_mem_allRegions_of_explicit hval htp hexp.1)
      have hmap_r : mapRegion tps θ r_tp = [c] := by
        rw [SubstInitFinal.mapRegion_implicit θ hnd_id himp_uniq htp hreg, hregs_c]
      have hcr : ∀ r, τ'.containsRegion r = (r == c) := fun r => by
        cases hc : τ'.containsRegion r
        · symm; rw [beq_eq_false_iff_ne]; intro he
          have ht : c ∈ τ'.allRegions := by rw [hregs_c]; exact List.mem_cons_self
          have hc' := (containsRegion_iff_mem_allRegions c τ').mpr ht
          rw [← he] at hc'; exact Bool.noConfusion (hc'.symm.trans hc)
        · have ht := (containsRegion_iff_mem_allRegions r τ').mp hc
          rw [hregs_c, List.mem_singleton] at ht; simp [ht]
      have hA : lowerFlatAbsMap false (fun _ => 0) tps θ
          (fun r => (if r == ρ then [.loanMut ℓ (.tvar tp.id)] else [], []))
          (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
          fun r => (if r == ρ then [.loanMut ℓ τ'] else [],
            if τ'.containsRegion r then [.projLoans σ τ' [r]] else []) := by
        funext r
        rw [hcr r]
        dsimp only [lowerFlatAbsMap]
        by_cases hrc : r = c
        · rw [hrc]
          have hfind_c := SubstInitFinal.find?_allRegions_eq hval hnd_id htp hnb hregs_c
          have hne_ρ : (c == ρ) = false := beq_false_of_ne (fun h =>
            not_mem_allRegions_of_explicit hval htp hexp.1 (by rw [← h, hregs_c]; exact List.mem_cons_self))
          simp [hfind_c, hreg, hne_ρ, substGAbsProj?, hmap_r, hτ'_eq]
        · have hrc_b : (r == c) = false := beq_false_of_ne hrc
          simp only [hrc_b, Bool.false_eq_true, ↓reduceIte]
          cases hfind : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
          | none =>
            by_cases hr : (r == ρ) = true
            · simp [hr, substGValWith, hτ'_eq]
            · simp [hr]
          | some tp' =>
            have hsat := SubstInitFinal.find?_sat hfind
            simp only [Bool.and_eq_true, beq_iff_eq] at hsat
            have hne_ρ : (r == ρ) = false := beq_false_of_ne (fun h =>
              not_mem_allRegions_of_explicit hval hsat.1 hexp.1 (by rw [← h, hsat.2.2]; exact List.mem_cons_self))
            have hne_id : tp'.id ≠ tp.id := fun h => by
              rw [h, hregs_c, List.singleton_inj] at hsat; exact hrc hsat.2.2.symm
            cases hreg' : tp'.implicitRegion with
            | none => simp [hreg', hne_ρ]
            | some r_tp' =>
              have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
                hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
              simp [hreg', hne_ρ, hne_r]
      have hP : SubstInitFinalDag.lowerDagPipeMap tps θ
          (fun r => if r == r_tp then [.pendingProjBorrows ℓ (.tvar tp.id) [r_tp]] else []) =
          fun r => if τ'.containsRegion r then [.pendingProjBorrows ℓ τ' [r]] else [] := by
        funext r
        rw [hcr r]
        dsimp only [SubstInitFinalDag.lowerDagPipeMap]
        by_cases hrc : r = c
        · rw [hrc]
          have hfind_c := SubstInitFinal.find?_allRegions_eq hval hnd_id htp hnb hregs_c
          simp [hfind_c, hreg, substGAbsProj?, hmap_r, hτ'_eq]
        · have hrc_b : (r == c) = false := beq_false_of_ne hrc
          simp only [hrc_b, Bool.false_eq_true, ↓reduceIte]
          cases hfind : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
          | none => rfl
          | some tp' =>
            have hsat := SubstInitFinal.find?_sat hfind
            simp only [Bool.and_eq_true, beq_iff_eq] at hsat
            have hne_id : tp'.id ≠ tp.id := fun h => by
              rw [h, hregs_c, List.singleton_inj] at hsat; exact hrc hsat.2.2.symm
            cases hreg' : tp'.implicitRegion with
            | none => simp [hreg']
            | some r_tp' =>
              have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
                hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
              simp [hreg', hne_r]
      change ProjOutputDag (substGState tps θ Ω) (.refMut ρ τ')
        (substGVal θ (.borrowMut ℓ (.symB σ (.tvar tp.id))))
        (lowerFlatAbsMap false (fun _ => 0) tps θ
          (fun r => (if r == ρ then [.loanMut ℓ (.tvar tp.id)] else [], []))
          (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []))
        (SubstInitFinalDag.lowerDagPipeMap tps θ
          (fun r => if r == r_tp then [.pendingProjBorrows ℓ (.tvar tp.id) [r_tp]] else []))
      rw [hv, hA, hP]
      exact .refMutNested hb hshape hnoSelf_c hfln hfs hval_tp.1
  | Ω, _, _, _, _, _,
      .symProjTvar (tp := tp) (r_tp := r_tp) (σ := σ) htp hnb hreg hfreshSym, _, _, hsym, _ => by
    have himp_uniq := SubstInitFinal.imp_uniq_of_nodup_regs hnd_id hnone (List.nodup_append.mp hnodupRegs).2.1
    have hval_tp := hval tp htp
    have hfs : (substGState tps θ Ω).FreshSym σ :=
      SubstInitFinal.freshSym_substGStateWith false (fun _ => 0) tps θ hfreshSym
    let τ' := LLBCSharp.toSymbolicTy (θ tp.id)
    have hτ'_eq : substGTySym θ (.tvar tp.id) = τ' := rfl
    rcases SubstInitFinal.allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
        hval_tp.2.2.1 with ⟨hb, hregs_nil⟩ | ⟨c, hb, hregs_c⟩
    · have hv : substGVal θ (.symB σ (.tvar tp.id)) = .sym σ τ' := by
        dsimp only [substGVal, substGValWith]
        have hb' : (substGTySym θ (.tvar tp.id)).hasBorrows = false := hb
        rw [hb']
        rfl
      have hA : lowerFlatAbsMap false (fun _ => 0) tps θ (fun _ => ([], []))
          (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
          fun _ => ([], []) := by
        funext r
        dsimp only [lowerFlatAbsMap]
        cases hfind : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
        | none => rfl
        | some tp' =>
          have hsat := SubstInitFinal.find?_sat hfind
          simp only [Bool.and_eq_true, beq_iff_eq] at hsat
          have hne_id : tp'.id ≠ tp.id := fun h => by
            rw [h, hregs_nil] at hsat; cases hsat.2.2
          cases hreg' : tp'.implicitRegion with
          | none => simp [hreg']
          | some r_tp' =>
            have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
              hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
            simp [hreg', hne_r]
      change ProjOutputDag (substGState tps θ Ω) τ'
        (substGVal θ (.symB σ (.tvar tp.id)))
        (lowerFlatAbsMap false (fun _ => 0) tps θ (fun _ => ([], []))
          (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []))
        (SubstInitFinalDag.lowerDagPipeMap tps θ (fun _ => []))
      rw [hv, hA, lowerDagPipeMap_empty]
      exact .symbolic hb hfs
    · have hhead : τ'.isSymProjHeadDag = true := by
        dsimp only [SubstInitFinalDag.tvarSymProjOk] at hsym
        cases hft : tps.find? (fun tp' => tp'.id == tp.id) with
        | none =>
          exfalso
          exact (by simpa using List.find?_eq_none.mp hft tp htp : tp.id ≠ tp.id) rfl
        | some tp' =>
          have hsat := SubstInitFinal.find?_sat hft
          have htp_eq : tp' = tp := nodup_id_eq hnd_id hsat.1 htp (beq_iff_eq.mp hsat.2)
          subst htp_eq
          rw [hft] at hsym
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at hsym
          rcases hsym with hnb' | hb' | hsh
          · rw [hnb] at hnb'; cases hnb'
          · rw [hb] at hb'; cases hb'
          · exact hsh
      have hmap_r : mapRegion tps θ r_tp = [c] := by
        rw [SubstInitFinal.mapRegion_implicit θ hnd_id himp_uniq htp hreg, hregs_c]
      have hcr : ∀ r, τ'.containsRegion r = (r == c) := fun r => by
        cases hc : τ'.containsRegion r
        · symm; rw [beq_eq_false_iff_ne]; intro he
          have ht : c ∈ τ'.allRegions := by rw [hregs_c]; exact List.mem_cons_self
          have hc' := (containsRegion_iff_mem_allRegions c τ').mpr ht
          rw [← he] at hc'; exact Bool.noConfusion (hc'.symm.trans hc)
        · have ht := (containsRegion_iff_mem_allRegions r τ').mp hc
          rw [hregs_c, List.mem_singleton] at ht; simp [ht]
      have hv : substGVal θ (.symB σ (.tvar tp.id)) = .symB σ τ' := by
        dsimp only [substGVal, substGValWith]
        have hb' : (substGTySym θ (.tvar tp.id)).hasBorrows = true := hb
        rw [hb']
        rfl
      have hA : lowerFlatAbsMap false (fun _ => 0) tps θ (fun _ => ([], []))
          (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
          fun r => if τ'.containsRegion r then ([], [.projLoans σ τ' [r]]) else ([], []) := by
        funext r
        rw [hcr r]
        dsimp only [lowerFlatAbsMap]
        by_cases hrc : r = c
        · rw [hrc]
          have hfind_c := SubstInitFinal.find?_allRegions_eq hval hnd_id htp hnb hregs_c
          simp [hfind_c, hreg, substGAbsProj?, hmap_r, hτ'_eq]
        · have hrc_b : (r == c) = false := beq_false_of_ne hrc
          simp only [hrc_b, Bool.false_eq_true, ↓reduceIte]
          cases hfind : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
          | none => rfl
          | some tp' =>
            have hsat := SubstInitFinal.find?_sat hfind
            simp only [Bool.and_eq_true, beq_iff_eq] at hsat
            have hne_id : tp'.id ≠ tp.id := fun h => by
              rw [h, hregs_c, List.singleton_inj] at hsat; exact hrc hsat.2.2.symm
            cases hreg' : tp'.implicitRegion with
            | none => simp [hreg']
            | some r_tp' =>
              have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
                hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
              simp [hreg', hne_r]
      change ProjOutputDag (substGState tps θ Ω) τ'
        (substGVal θ (.symB σ (.tvar tp.id)))
        (lowerFlatAbsMap false (fun _ => 0) tps θ (fun _ => ([], []))
          (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []))
        (SubstInitFinalDag.lowerDagPipeMap tps θ (fun _ => []))
      rw [hv, hA, lowerDagPipeMap_empty]
      exact .symProj hb hval_tp.2.1 hfs hhead hval_tp.1
  | Ω, .adt s, .symB σ _, _, _, _, .symProjAdt hbor hregs hfreshSym, htv, hexp, _, hadt => by
    have htv_args : tvarInList tps s.typeArgs = true := by cases s; exact htv
    have hexp_rs : ∀ r ∈ s.regionArgs, r ∈ fnRegs :=
      SubstInitFinal.explicitRegsInAdt_regionArgs hexp
    have hadt_args : GTyList.hasBorrowsOf tps s.typeArgs = false := by
      cases s
      simp only [adtTyArgsNoBorrows, adtTyArgsNoBorrowsAdt, Bool.and_eq_true, Bool.not_eq_true'] at hadt
      exact hadt.1
    have hargs_nb : (substGTyList θ s.typeArgs).hasBorrows = false :=
      SubstInitFinal.hasBorrows_substGTyList_false hval htv_args hadt_args
    let s' := substGAdtSpec θ s
    have hs'_rs : s'.regionArgs = s.regionArgs := by cases s; rfl
    have hs'_args : s'.typeArgs = substGTyList θ s.typeArgs := by cases s; rfl
    have hb : (LLBCSharp.Ty.adt s').hasBorrows = true := by
      simp [Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, hs'_rs]; exact .inl hregs
    have hfl : (LLBCSharp.Ty.adt s').flatMut = true := by
      simp [Ty.flatMut, LLBC.AdtSpec.flatMut_eq, hs'_args, hargs_nb]
    have hcr : ∀ r, (LLBCSharp.Ty.adt s').containsRegion r = s.regionArgs.contains r := by
      intro r
      have harg_cr : (substGTyList θ s.typeArgs).containsRegion r = false := by
        cases hc : (substGTyList θ s.typeArgs).containsRegion r
        · rfl
        · exfalso
          have hm := (containsRegion_llbcTyList_iff_mem_allRegions r _).mp hc
          rw [allRegions_llbcTyList_eq_nil_of_hasBorrows_false _ hargs_nb] at hm
          cases hm
      simp [Ty.containsRegion, LLBC.AdtSpec.containsRegion_eq, hs'_rs, hs'_args, harg_cr]
    have hfs : (substGState tps θ Ω).FreshSym σ :=
      SubstInitFinal.freshSym_substGStateWith false (fun _ => 0) tps θ hfreshSym
    have hv : substGVal θ (.symB σ (.adt s)) = .symB σ (.adt s') := by
      have hb' : (substGTySym θ (.adt s)).hasBorrows = true := hb
      dsimp only [substGVal, substGValWith]
      simp [hb']; rfl
    have hA : lowerFlatAbsMap false (fun _ => 0) tps θ
        (fun r => ([], if s.regionArgs.contains r then [.projLoans σ (.adt s) [r]] else []))
        (fun _ => []) =
        fun r => if (LLBCSharp.Ty.adt s').containsRegion r then ([], [.projLoans σ (.adt s') [r]]) else ([], []) := by
      funext r
      rw [hcr r]
      dsimp only [lowerFlatAbsMap]
      cases hfind : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
      | none =>
        by_cases hc : s.regionArgs.contains r = true
        · have hm : r ∈ s.regionArgs := List.contains_iff_mem.mp hc
          have hr_fn : r ∈ fnRegs := hexp_rs r hm
          have hmap := SubstInitFinal.mapRegion_explicit θ hnone hnodupRegs hr_fn
          simp [hm, substGAbsProj?, hmap, substGTySym, substGTy, LLBCSharp.toSymbolicTy, s']
        · have hm : r ∉ s.regionArgs := fun h => hc (List.contains_iff_mem.mpr h)
          simp [hm]
      | some tp =>
        have hsat := SubstInitFinal.find?_sat hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hc_f : s.regionArgs.contains r = false := by
          cases hc : s.regionArgs.contains r
          · rfl
          · exfalso
            have hr_fn : r ∈ fnRegs := hexp_rs r (List.contains_iff_mem.mp hc)
            exact (hval tp hsat.1).2.2.2.2.2.2.2.2.2.2.1 r (by rw [hsat.2.2]; exact List.mem_cons_self) hr_fn
        simp only [hc_f, ↓reduceIte, Bool.false_eq_true]
        cases hreg : tp.implicitRegion <;> simp
    change ProjOutputDag (substGState tps θ Ω) (.adt s')
      (substGVal θ (.symB σ (.adt s))) _ _
    rw [hv, hA, lowerDagPipeMap_empty]
    exact .symProj hb hfl hfs rfl rfl

private theorem projOutputGenList_subst_dag
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodupRegs : (fnRegs ++ (tps.filterMap fun tp =>
      if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd).Nodup) :
    ∀ {Ω : GState} {τs : List GTy} {vs : List GVal}
      {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGenList tps Ω τs vs A P M →
      (∀ τ ∈ τs, tvarIn tps τ = true) →
      (∀ τ ∈ τs, explicitRegsIn fnRegs τ = true) →
      (∀ τ ∈ τs, SubstInitFinalDag.tvarSymProjOk tps θ τ = true) →
      (∀ τ ∈ τs, adtTyArgsNoBorrows tps τ = true) →
      ProjOutputDagList (substGState tps θ Ω) (τs.map (substGTySym θ)) (vs.map (substGVal θ))
        (lowerFlatAbsMap false (fun _ => 0) tps θ A M)
        (SubstInitFinalDag.lowerDagPipeMap tps θ P)
  | _, _, _, _, _, _, .nil, _, _, _, _ => by
    simp only [List.map_nil]
    rw [lowerFlatAbsMap_empty, lowerDagPipeMap_empty]
    exact .nil
  | _, _, _, _, _, _, .cons hh ht hdisj, htv, hexp, hsym, hadt => by
    simp only [List.map_cons]
    have ihh := projOutputGen_subst_dag tps fnRegs θ hval hnd_id hnone hnodupRegs hh
      (htv _ List.mem_cons_self) (hexp _ List.mem_cons_self)
      (hsym _ List.mem_cons_self) (hadt _ List.mem_cons_self)
    have iht := projOutputGenList_subst_dag tps fnRegs θ hval hnd_id hnone hnodupRegs ht
      (fun t ht' => htv t (List.mem_cons_of_mem _ ht'))
      (fun t ht' => hexp t (List.mem_cons_of_mem _ ht'))
      (fun t ht' => hsym t (List.mem_cons_of_mem _ ht'))
      (fun t ht' => hadt t (List.mem_cons_of_mem _ ht'))
    rw [lowerFlatAbsMap_append, lowerDagPipeMap_append]
    exact .cons ihh iht (disjProjOutputDagList_lowerDag tps θ hdisj)

private theorem initExternGen_subst_dag
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodupRegs : (fnRegs ++ (tps.filterMap fun tp =>
      if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd).Nodup) :
    ∀ {Ω : GState} {τ : GTy}
      {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      InitExternGen tps Ω τ A P M →
      tvarIn tps τ = true →
      explicitRegsIn fnRegs τ = true →
      SubstInitFinalDag.tvarSymProjOk tps θ τ = true →
      adtTyArgsNoBorrows tps τ = true →
      InitExternDag (substGState tps θ Ω) (substGTySym θ τ)
        (lowerFlatAbsMap false (fun _ => 0) tps θ A M)
        (SubstInitFinalDag.lowerDagPipeMap tps θ P)
  | _, τ, _, _, _, .symbolic hnoBor, htv, _, _, _ => by
    have hb : (substGTySym θ τ).hasBorrows = false :=
      SubstInitFinal.hasBorrows_substGTySym_false hval htv hnoBor
    rw [lowerFlatAbsMap_empty, lowerDagPipeMap_empty]
    exact .symbolic hb
  | _, .pair τ₀ τ₁, _, _, _, .pair h₀ h₁ hdisjLoan hdisjSym, htv, hexp, hsym, hadt => by
    simp only [tvarIn, explicitRegsIn, SubstInitFinalDag.tvarSymProjOk, adtTyArgsNoBorrows,
      Bool.and_eq_true] at htv hexp hsym hadt
    have ih₀ := initExternGen_subst_dag tps fnRegs θ hval hnd_id hnone hnodupRegs
      h₀ htv.1 hexp.1 hsym.1 hadt.1
    have ih₁ := initExternGen_subst_dag tps fnRegs θ hval hnd_id hnone hnodupRegs
      h₁ htv.2 hexp.2 hsym.2 hadt.2
    rw [lowerFlatAbsMap_append, lowerDagPipeMap_append]
    exact .pair ih₀ ih₁ (disjAbsDagLoan_lowerDag tps θ hdisjLoan) (disjAbsDagSym_lowerDag tps θ hdisjSym)
  | Ω, .ref ρ τ, _, _, _, .shared (ℓ := ℓ) hnoBor hfreshLoan, htv, hexp, _, _ => by
    simp only [tvarIn, explicitRegsIn, Bool.and_eq_true] at htv hexp
    have hb : (substGTySym θ τ).hasBorrows = false :=
      SubstInitFinal.hasBorrows_substGTySym_false hval htv hnoBor
    have hfln : (substGState tps θ Ω).FreshLoan ℓ :=
      SubstInitFinal.freshLoan_substGStateWith false (fun _ => 0) tps θ hfreshLoan (fun h => by cases h)
    have hA : lowerFlatAbsMap false (fun _ => 0) tps θ
        (fun r => (if r == ρ then [.borrowShr ℓ τ] else [], [])) (fun _ => []) =
        fun ρ' => if ρ' == ρ then ([.borrowShr ℓ (substGTySym θ τ)], []) else ([], []) := by
      funext r
      dsimp only [lowerFlatAbsMap]
      cases hfind : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
      | none =>
        by_cases hr : (r == ρ) = true
        · simp [hr, substGValWith]
        · simp [hr]
      | some tp =>
        have hsat := SubstInitFinal.find?_sat hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hne : (r == ρ) = false := beq_false_of_ne (fun h =>
          not_mem_allRegions_of_explicit hval hsat.1 hexp.1 (by rw [← h, hsat.2.2]; exact List.mem_cons_self))
        cases hreg : tp.implicitRegion <;> simp [hreg, hne]
    rw [hA, lowerDagPipeMap_empty]
    exact .shared hb hfln
  | Ω, .refMut ρ τ, _, _, _, .mutPlain (ℓ := ℓ) hnoBor hfreshLoan, htv, hexp, _, _ => by
    simp only [tvarIn, explicitRegsIn, Bool.and_eq_true] at htv hexp
    have hb : (substGTySym θ τ).hasBorrows = false :=
      SubstInitFinal.hasBorrows_substGTySym_false hval htv hnoBor
    have hfln : (substGState tps θ Ω).FreshLoan ℓ :=
      SubstInitFinal.freshLoan_substGStateWith false (fun _ => 0) tps θ hfreshLoan (fun h => by cases h)
    have hA : lowerFlatAbsMap false (fun _ => 0) tps θ
        (fun r => (if r == ρ then [.borrowMut ℓ (.ignored τ)] else [], [])) (fun _ => []) =
        fun ρ' => if ρ' == ρ then ([.borrowMut ℓ (.ignored (substGTySym θ τ))], []) else ([], []) := by
      funext r
      dsimp only [lowerFlatAbsMap]
      cases hfind : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
      | none =>
        by_cases hr : (r == ρ) = true
        · simp [hr, substGValWith]
        · simp [hr]
      | some tp =>
        have hsat := SubstInitFinal.find?_sat hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hne : (r == ρ) = false := beq_false_of_ne (fun h =>
          not_mem_allRegions_of_explicit hval hsat.1 hexp.1 (by rw [← h, hsat.2.2]; exact List.mem_cons_self))
        cases hreg : tp.implicitRegion <;> simp [hreg, hne]
    rw [hA, lowerDagPipeMap_empty]
    exact .mut hb hfln
  | Ω, _, _, _, _,
      .mutNestedTvar (ρ := ρ) (tp := tp) (r_tp := r_tp) (ℓ_ext := ℓ_ext) (σ_ext := σ_ext)
        htp hnb hreg hnoSelf hfreshLoan hfreshSym, _, hexp, _, _ => by
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    have himp_uniq := SubstInitFinal.imp_uniq_of_nodup_regs hnd_id hnone (List.nodup_append.mp hnodupRegs).2.1
    have hval_tp := hval tp htp
    have hfln : (substGState tps θ Ω).FreshLoan ℓ_ext :=
      SubstInitFinal.freshLoan_substGStateWith false (fun _ => 0) tps θ hfreshLoan (fun h => by cases h)
    have hfs : (substGState tps θ Ω).FreshSym σ_ext :=
      SubstInitFinal.freshSym_substGStateWith false (fun _ => 0) tps θ hfreshSym
    let τ' := LLBCSharp.toSymbolicTy (θ tp.id)
    have hτ'_eq : substGTySym θ (.tvar tp.id) = τ' := rfl
    rcases SubstInitFinal.allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
        hval_tp.2.2.1 with ⟨hb, hregs_nil⟩ | ⟨c, hb, hregs_c⟩
    · have hA : lowerFlatAbsMap false (fun _ => 0) tps θ
          (fun r => (if r == ρ then [.borrowMut ℓ_ext (.ignored (.tvar tp.id))] else [], []))
          (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
          fun ρ' => if ρ' == ρ then ([.borrowMut ℓ_ext (.ignored τ')], []) else ([], []) := by
        funext r
        dsimp only [lowerFlatAbsMap]
        cases hfind : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
        | none =>
          by_cases hr : (r == ρ) = true
          · simp [hr, substGValWith, hτ'_eq]
          · simp [hr]
        | some tp' =>
          have hsat := SubstInitFinal.find?_sat hfind
          simp only [Bool.and_eq_true, beq_iff_eq] at hsat
          have hne_ρ : (r == ρ) = false := beq_false_of_ne (fun h =>
            not_mem_allRegions_of_explicit hval hsat.1 hexp.1 (by rw [← h, hsat.2.2]; exact List.mem_cons_self))
          have hne_id : tp'.id ≠ tp.id := fun h => by
            rw [h, hregs_nil] at hsat; cases hsat.2.2
          cases hreg' : tp'.implicitRegion with
          | none => simp [hreg', hne_ρ]
          | some r_tp' =>
            have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
              hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
            simp [hreg', hne_ρ, hne_r]
      have hP : SubstInitFinalDag.lowerDagPipeMap tps θ
          (fun r => if r == r_tp then [.pendingProjLoans ℓ_ext (.tvar tp.id) [r_tp]] else []) =
          fun _ => [] := by
        funext r
        dsimp only [SubstInitFinalDag.lowerDagPipeMap]
        cases hfind : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
        | none => rfl
        | some tp' =>
          have hsat := SubstInitFinal.find?_sat hfind
          simp only [Bool.and_eq_true, beq_iff_eq] at hsat
          have hne_id : tp'.id ≠ tp.id := fun h => by
            rw [h, hregs_nil] at hsat; cases hsat.2.2
          cases hreg' : tp'.implicitRegion with
          | none => simp [hreg']
          | some r_tp' =>
            have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
              hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
            simp [hreg', hne_r]
      change InitExternDag (substGState tps θ Ω) (.refMut ρ τ') _ _
      rw [hA, hP]
      exact .mut hb hfln
    · have hshape : τ'.nestedMutShapeOk = true := Ty.flatMut_imp_nestedMutShapeOk hval_tp.2.1
      have hnoSelf_c : τ'.containsRegion ρ = false := by
        cases hc : τ'.containsRegion ρ
        · rfl
        · exact absurd ((containsRegion_iff_mem_allRegions ρ τ').mp hc)
            (not_mem_allRegions_of_explicit hval htp hexp.1)
      have hmap_r : mapRegion tps θ r_tp = [c] := by
        rw [SubstInitFinal.mapRegion_implicit θ hnd_id himp_uniq htp hreg, hregs_c]
      have hcr : ∀ r, τ'.containsRegion r = (r == c) := fun r => by
        cases hc : τ'.containsRegion r
        · symm; rw [beq_eq_false_iff_ne]; intro he
          have ht : c ∈ τ'.allRegions := by rw [hregs_c]; exact List.mem_cons_self
          have hc' := (containsRegion_iff_mem_allRegions c τ').mpr ht
          rw [← he] at hc'; exact Bool.noConfusion (hc'.symm.trans hc)
        · have ht := (containsRegion_iff_mem_allRegions r τ').mp hc
          rw [hregs_c, List.mem_singleton] at ht; simp [ht]
      have hA : lowerFlatAbsMap false (fun _ => 0) tps θ
          (fun r => (if r == ρ then [.borrowMut ℓ_ext (.ignored (.tvar tp.id))] else [], []))
          (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
          fun r => (if r == ρ then [.borrowMut ℓ_ext (.ignored τ')] else [],
            if τ'.containsRegion r then [.projBorrows σ_ext τ' [r]] else []) := by
        funext r
        rw [hcr r]
        dsimp only [lowerFlatAbsMap]
        by_cases hrc : r = c
        · rw [hrc]
          have hfind_c := SubstInitFinal.find?_allRegions_eq hval hnd_id htp hnb hregs_c
          have hne_ρ : (c == ρ) = false := beq_false_of_ne (fun h =>
            not_mem_allRegions_of_explicit hval htp hexp.1 (by rw [← h, hregs_c]; exact List.mem_cons_self))
          simp [hfind_c, hreg, hne_ρ, substGAbsProj?, hmap_r, hτ'_eq]
        · have hrc_b : (r == c) = false := beq_false_of_ne hrc
          simp only [hrc_b, Bool.false_eq_true, ↓reduceIte]
          cases hfind : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
          | none =>
            by_cases hr : (r == ρ) = true
            · simp [hr, substGValWith, hτ'_eq]
            · simp [hr]
          | some tp' =>
            have hsat := SubstInitFinal.find?_sat hfind
            simp only [Bool.and_eq_true, beq_iff_eq] at hsat
            have hne_ρ : (r == ρ) = false := beq_false_of_ne (fun h =>
              not_mem_allRegions_of_explicit hval hsat.1 hexp.1 (by rw [← h, hsat.2.2]; exact List.mem_cons_self))
            have hne_id : tp'.id ≠ tp.id := fun h => by
              rw [h, hregs_c, List.singleton_inj] at hsat; exact hrc hsat.2.2.symm
            cases hreg' : tp'.implicitRegion with
            | none => simp [hreg', hne_ρ]
            | some r_tp' =>
              have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
                hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
              simp [hreg', hne_ρ, hne_r]
      have hP : SubstInitFinalDag.lowerDagPipeMap tps θ
          (fun r => if r == r_tp then [.pendingProjLoans ℓ_ext (.tvar tp.id) [r_tp]] else []) =
          fun r => if τ'.containsRegion r then [.pendingProjLoans ℓ_ext τ' [r]] else [] := by
        funext r
        rw [hcr r]
        dsimp only [SubstInitFinalDag.lowerDagPipeMap]
        by_cases hrc : r = c
        · rw [hrc]
          have hfind_c := SubstInitFinal.find?_allRegions_eq hval hnd_id htp hnb hregs_c
          simp [hfind_c, hreg, substGAbsProj?, hmap_r, hτ'_eq]
        · have hrc_b : (r == c) = false := beq_false_of_ne hrc
          simp only [hrc_b, Bool.false_eq_true, ↓reduceIte]
          cases hfind : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
          | none => rfl
          | some tp' =>
            have hsat := SubstInitFinal.find?_sat hfind
            simp only [Bool.and_eq_true, beq_iff_eq] at hsat
            have hne_id : tp'.id ≠ tp.id := fun h => by
              rw [h, hregs_c, List.singleton_inj] at hsat; exact hrc hsat.2.2.symm
            cases hreg' : tp'.implicitRegion with
            | none => simp [hreg']
            | some r_tp' =>
              have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
                hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
              simp [hreg', hne_r]
      change InitExternDag (substGState tps θ Ω) (.refMut ρ τ') _ _
      rw [hA, hP]
      exact .refMutNested hb hshape hnoSelf_c hfln hfs hval_tp.1
  | Ω, _, _, _, _, .symProjTvar (tp := tp) (r_tp := r_tp) (σ_ext := σ_ext) htp hnb hreg hfreshSym,
      _, _, hsym, _ => by
    have himp_uniq := SubstInitFinal.imp_uniq_of_nodup_regs hnd_id hnone (List.nodup_append.mp hnodupRegs).2.1
    have hval_tp := hval tp htp
    have hfs : (substGState tps θ Ω).FreshSym σ_ext :=
      SubstInitFinal.freshSym_substGStateWith false (fun _ => 0) tps θ hfreshSym
    let τ' := LLBCSharp.toSymbolicTy (θ tp.id)
    have hτ'_eq : substGTySym θ (.tvar tp.id) = τ' := rfl
    rcases SubstInitFinal.allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
        hval_tp.2.2.1 with ⟨hb, hregs_nil⟩ | ⟨c, hb, hregs_c⟩
    · have hA : lowerFlatAbsMap false (fun _ => 0) tps θ (fun _ => ([], []))
          (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
          fun _ => ([], []) := by
        funext r
        dsimp only [lowerFlatAbsMap]
        cases hfind : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
        | none => rfl
        | some tp' =>
          have hsat := SubstInitFinal.find?_sat hfind
          simp only [Bool.and_eq_true, beq_iff_eq] at hsat
          have hne_id : tp'.id ≠ tp.id := fun h => by
            rw [h, hregs_nil] at hsat; cases hsat.2.2
          cases hreg' : tp'.implicitRegion with
          | none => simp [hreg']
          | some r_tp' =>
            have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
              hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
            simp [hreg', hne_r]
      change InitExternDag (substGState tps θ Ω) τ' _ _
      rw [hA, lowerDagPipeMap_empty]
      exact .symbolic hb
    · have hhead : τ'.isSymProjHeadDag = true := by
        dsimp only [SubstInitFinalDag.tvarSymProjOk] at hsym
        cases hft : tps.find? (fun tp' => tp'.id == tp.id) with
        | none =>
          exfalso
          exact (by simpa using List.find?_eq_none.mp hft tp htp : tp.id ≠ tp.id) rfl
        | some tp' =>
          have hsat := SubstInitFinal.find?_sat hft
          have htp_eq : tp' = tp := nodup_id_eq hnd_id hsat.1 htp (beq_iff_eq.mp hsat.2)
          subst htp_eq
          rw [hft] at hsym
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at hsym
          rcases hsym with hnb' | hb' | hsh
          · rw [hnb] at hnb'; cases hnb'
          · rw [hb] at hb'; cases hb'
          · exact hsh
      have hmap_r : mapRegion tps θ r_tp = [c] := by
        rw [SubstInitFinal.mapRegion_implicit θ hnd_id himp_uniq htp hreg, hregs_c]
      have hcr : ∀ r, τ'.containsRegion r = (r == c) := fun r => by
        cases hc : τ'.containsRegion r
        · symm; rw [beq_eq_false_iff_ne]; intro he
          have ht : c ∈ τ'.allRegions := by rw [hregs_c]; exact List.mem_cons_self
          have hc' := (containsRegion_iff_mem_allRegions c τ').mpr ht
          rw [← he] at hc'; exact Bool.noConfusion (hc'.symm.trans hc)
        · have ht := (containsRegion_iff_mem_allRegions r τ').mp hc
          rw [hregs_c, List.mem_singleton] at ht; simp [ht]
      have hA : lowerFlatAbsMap false (fun _ => 0) tps θ (fun _ => ([], []))
          (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
          fun r => if τ'.containsRegion r then ([], [.projBorrows σ_ext τ' [r]]) else ([], []) := by
        funext r
        rw [hcr r]
        dsimp only [lowerFlatAbsMap]
        by_cases hrc : r = c
        · rw [hrc]
          have hfind_c := SubstInitFinal.find?_allRegions_eq hval hnd_id htp hnb hregs_c
          simp [hfind_c, hreg, substGAbsProj?, hmap_r, hτ'_eq]
        · have hrc_b : (r == c) = false := beq_false_of_ne hrc
          simp only [hrc_b, Bool.false_eq_true, ↓reduceIte]
          cases hfind : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
          | none => rfl
          | some tp' =>
            have hsat := SubstInitFinal.find?_sat hfind
            simp only [Bool.and_eq_true, beq_iff_eq] at hsat
            have hne_id : tp'.id ≠ tp.id := fun h => by
              rw [h, hregs_c, List.singleton_inj] at hsat; exact hrc hsat.2.2.symm
            cases hreg' : tp'.implicitRegion with
            | none => simp [hreg']
            | some r_tp' =>
              have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
                hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
              simp [hreg', hne_r]
      change InitExternDag (substGState tps θ Ω) τ' _ _
      rw [hA, lowerDagPipeMap_empty]
      exact .symProj hb hval_tp.2.1 hfs hhead hval_tp.1
  | Ω, .adt s, _, _, _, .symProjAdt (σ_ext := σ_ext) hbor hregs hfreshSym, htv, hexp, _, hadt => by
    have htv_args : tvarInList tps s.typeArgs = true := by cases s; exact htv
    have hexp_rs : ∀ r ∈ s.regionArgs, r ∈ fnRegs :=
      SubstInitFinal.explicitRegsInAdt_regionArgs hexp
    have hadt_args : GTyList.hasBorrowsOf tps s.typeArgs = false := by
      cases s
      simp only [adtTyArgsNoBorrows, adtTyArgsNoBorrowsAdt, Bool.and_eq_true, Bool.not_eq_true'] at hadt
      exact hadt.1
    have hargs_nb : (substGTyList θ s.typeArgs).hasBorrows = false :=
      SubstInitFinal.hasBorrows_substGTyList_false hval htv_args hadt_args
    let s' := substGAdtSpec θ s
    have hs'_rs : s'.regionArgs = s.regionArgs := by cases s; rfl
    have hs'_args : s'.typeArgs = substGTyList θ s.typeArgs := by cases s; rfl
    have hb : (LLBCSharp.Ty.adt s').hasBorrows = true := by
      simp [Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, hs'_rs]; exact .inl hregs
    have hfl : (LLBCSharp.Ty.adt s').flatMut = true := by
      simp [Ty.flatMut, LLBC.AdtSpec.flatMut_eq, hs'_args, hargs_nb]
    have hcr : ∀ r, (LLBCSharp.Ty.adt s').containsRegion r = s.regionArgs.contains r := by
      intro r
      have harg_cr : (substGTyList θ s.typeArgs).containsRegion r = false := by
        cases hc : (substGTyList θ s.typeArgs).containsRegion r
        · rfl
        · exfalso
          have hm := (containsRegion_llbcTyList_iff_mem_allRegions r _).mp hc
          rw [allRegions_llbcTyList_eq_nil_of_hasBorrows_false _ hargs_nb] at hm
          cases hm
      simp [Ty.containsRegion, LLBC.AdtSpec.containsRegion_eq, hs'_rs, hs'_args, harg_cr]
    have hfs : (substGState tps θ Ω).FreshSym σ_ext :=
      SubstInitFinal.freshSym_substGStateWith false (fun _ => 0) tps θ hfreshSym
    have hA : lowerFlatAbsMap false (fun _ => 0) tps θ
        (fun r => ([], if s.regionArgs.contains r then [.projBorrows σ_ext (.adt s) [r]] else []))
        (fun _ => []) =
        fun r => if (LLBCSharp.Ty.adt s').containsRegion r then ([], [.projBorrows σ_ext (.adt s') [r]]) else ([], []) := by
      funext r
      rw [hcr r]
      dsimp only [lowerFlatAbsMap]
      cases hfind : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
      | none =>
        by_cases hc : s.regionArgs.contains r = true
        · have hm : r ∈ s.regionArgs := List.contains_iff_mem.mp hc
          have hr_fn : r ∈ fnRegs := hexp_rs r hm
          have hmap := SubstInitFinal.mapRegion_explicit θ hnone hnodupRegs hr_fn
          simp [hm, substGAbsProj?, hmap, substGTySym, substGTy, LLBCSharp.toSymbolicTy, s']
        · have hm : r ∉ s.regionArgs := fun h => hc (List.contains_iff_mem.mpr h)
          simp [hm]
      | some tp =>
        have hsat := SubstInitFinal.find?_sat hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hc_f : s.regionArgs.contains r = false := by
          cases hc : s.regionArgs.contains r
          · rfl
          · exfalso
            have hr_fn : r ∈ fnRegs := hexp_rs r (List.contains_iff_mem.mp hc)
            exact (hval tp hsat.1).2.2.2.2.2.2.2.2.2.2.1 r (by rw [hsat.2.2]; exact List.mem_cons_self) hr_fn
        simp only [hc_f, ↓reduceIte, Bool.false_eq_true]
        cases hreg : tp.implicitRegion <;> simp
    change InitExternDag (substGState tps θ Ω) (.adt s') _ _
    rw [hA, lowerDagPipeMap_empty]
    exact .symProj hb hfl hfs rfl rfl

private theorem initExternGenList_subst_dag
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodupRegs : (fnRegs ++ (tps.filterMap fun tp =>
      if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd).Nodup) :
    ∀ {Ω : GState} {τs : List GTy}
      {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      InitExternGenList tps Ω τs A P M →
      (∀ τ ∈ τs, tvarIn tps τ = true) →
      (∀ τ ∈ τs, explicitRegsIn fnRegs τ = true) →
      (∀ τ ∈ τs, SubstInitFinalDag.tvarSymProjOk tps θ τ = true) →
      (∀ τ ∈ τs, adtTyArgsNoBorrows tps τ = true) →
      InitExternDagList (substGState tps θ Ω) (τs.map (substGTySym θ))
        (lowerFlatAbsMap false (fun _ => 0) tps θ A M)
        (SubstInitFinalDag.lowerDagPipeMap tps θ P)
  | _, _, _, _, _, .nil, _, _, _, _ => by
    simp only [List.map_nil]
    rw [lowerFlatAbsMap_empty, lowerDagPipeMap_empty]
    exact .nil
  | _, _, _, _, _, .cons hh ht hdisjLoan hdisjSym, htv, hexp, hsym, hadt => by
    simp only [List.map_cons]
    have ihh := initExternGen_subst_dag tps fnRegs θ hval hnd_id hnone hnodupRegs hh
      (htv _ List.mem_cons_self) (hexp _ List.mem_cons_self)
      (hsym _ List.mem_cons_self) (hadt _ List.mem_cons_self)
    have iht := initExternGenList_subst_dag tps fnRegs θ hval hnd_id hnone hnodupRegs ht
      (fun t ht' => htv t (List.mem_cons_of_mem _ ht'))
      (fun t ht' => hexp t (List.mem_cons_of_mem _ ht'))
      (fun t ht' => hsym t (List.mem_cons_of_mem _ ht'))
      (fun t ht' => hadt t (List.mem_cons_of_mem _ ht'))
    rw [lowerFlatAbsMap_append, lowerDagPipeMap_append]
    exact .cons ihh iht (disjAbsDagLoan_lowerDag tps θ hdisjLoan) (disjAbsDagSym_lowerDag tps θ hdisjSym)

end ProjAndExternDag

/-! ## Section 3: Concrete DAG Signature, Nested Inner Regions, & `buildGenAbsList` Lowering -/

section DagAbsListLowering

private theorem nestedMutShapeOk_substGTySym_of_gtyDagShapeOk
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) :
    ∀ {τ : GTy}, tvarIn tps τ = true →
      SubstInitFinalDag.gtyDagShapeOk tps τ = true →
      adtTyArgsNoBorrows tps τ = true →
      (substGTySym θ τ).nestedMutShapeOk = true := by
  intro τ htv hdg hadt
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | tvar α =>
    simp only [tvarIn, List.any_eq_true, beq_iff_eq] at htv
    obtain ⟨tp, htp, rfl⟩ := htv
    exact Ty.flatMut_imp_nestedMutShapeOk (hval tp htp).2.1
  | adt s =>
    cases s
    simp only [adtTyArgsNoBorrows, adtTyArgsNoBorrowsAdt, Bool.and_eq_true, Bool.not_eq_true'] at hadt
    have hargs_nb := SubstInitFinal.hasBorrows_substGTyList_false hval htv hadt.1
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.nestedMutShapeOk,
      LLBC.AdtSpec.flatMut_eq]
    exact Bool.or_eq_true_iff.mpr (.inl (by
      change !(substGTyList θ _).hasBorrows = true; rw [hargs_nb]; rfl))
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [tvarIn, SubstInitFinalDag.gtyDagShapeOk, adtTyArgsNoBorrows, Bool.and_eq_true] at htv hdg hadt
    dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.nestedMutShapeOk]
    rw [Bool.and_eq_true]
    exact ⟨ih₀ htv.1 hdg.1 hadt.1, ih₁ htv.2 hdg.2 hadt.2⟩
  | sum τ₀ τ₁ _ _ =>
    simp only [tvarIn, Bool.and_eq_true] at htv
    simp only [SubstInitFinalDag.gtyDagShapeOk, Bool.and_eq_true, Bool.not_eq_true'] at hdg
    have h0 := SubstInitFinal.hasBorrows_substGTySym_false hval htv.1 hdg.1
    have h1 := SubstInitFinal.hasBorrows_substGTySym_false hval htv.2 hdg.2
    dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.nestedMutShapeOk]
    rw [Bool.and_eq_true]
    exact ⟨Ty.hasBorrows_false_imp_nestedMutShapeOk h0, Ty.hasBorrows_false_imp_nestedMutShapeOk h1⟩
  | ref _ τ _ =>
    simp only [tvarIn] at htv
    simp only [SubstInitFinalDag.gtyDagShapeOk, Bool.not_eq_true'] at hdg
    exact flatMut_of_hasBorrows_false (SubstInitFinal.hasBorrows_substGTySym_false hval htv hdg)
  | unsafeCell τ _ =>
    simp only [tvarIn] at htv
    simp only [SubstInitFinalDag.gtyDagShapeOk, Bool.not_eq_true'] at hdg
    have h0 := SubstInitFinal.hasBorrows_substGTySym_false hval htv hdg
    change !(substGTySym θ τ).hasBorrows = true
    rw [h0]; rfl
  | refMut _ τ_in ih =>
    simp only [tvarIn, SubstInitFinalDag.gtyDagShapeOk, adtTyArgsNoBorrows, Bool.and_eq_true] at htv hdg hadt
    exact ih htv hdg.2 hadt

private theorem collectNestedOuterRegionsDag_eq_nil_of_flatMut (c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.flatMut = true → τ.collectNestedOuterRegionsDag c = [] := by
  intro τ hf
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hf
    simp [Ty.collectNestedOuterRegionsDag, ih₀ hf.1, ih₁ hf.2]
  | ref _ τ ih =>
    exact ih hf
  | unsafeCell τ ih =>
    simp only [Ty.flatMut, Bool.not_eq_true'] at hf
    exact ih (flatMut_of_hasBorrows_false hf)
  | refMut _ τ_in ih =>
    simp only [Ty.flatMut, Bool.not_eq_true'] at hf
    simp [Ty.collectNestedOuterRegionsDag, hf, ih (flatMut_of_hasBorrows_false hf)]

private theorem collectNestedOuterRegionsDag_eq_nil_of_containsRegion_false (c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.containsRegion c = false → τ.collectNestedOuterRegionsDag c = [] := by
  intro τ hc
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
    simp [Ty.collectNestedOuterRegionsDag, ih₀ hc.1, ih₁ hc.2]
  | ref _ τ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
    exact ih hc.2
  | unsafeCell τ ih =>
    exact ih hc
  | refMut _ τ_in ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
    simp [Ty.collectNestedOuterRegionsDag, hc.2, ih hc.2]

private theorem collectOuterOfImplicit_eq_nil_of_hasBorrowsOf_false
    (r_tp : LLBC.RegionVar) (tps : List TyParamDecl) :
    ∀ {τ : GTy}, τ.hasBorrowsOf tps = false → τ.collectOuterOfImplicit r_tp tps = [] := by
  intro τ h
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ | tvar _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTy.collectOuterOfImplicit, ih₀ h.1, ih₁ h.2]
  | ref _ _ | refMut _ _ => simp [GTy.hasBorrowsOf] at h
  | unsafeCell τ ih => exact ih h

private theorem collectOuterOf_eq_nil_of_hasBorrowsOf_false
    (ρ : LLBC.RegionVar) (tps : List TyParamDecl) :
    ∀ {τ : GTy}, τ.hasBorrowsOf tps = false → τ.collectOuterOf ρ tps = [] := by
  intro τ h
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ | tvar _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTy.collectOuterOf, ih₀ h.1, ih₁ h.2]
  | ref _ _ | refMut _ _ => simp [GTy.hasBorrowsOf] at h
  | unsafeCell τ ih => exact ih h

private theorem collectNestedOuterRegionsDag_substGTySym_implicit
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id)
    {tp : TyParamDecl} (htp : tp ∈ tps) {r_tp c : LLBC.RegionVar}
    (hreg : tp.implicitRegion = some r_tp)
    (hc : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions)
    (hr_disj : r_tp ∉ fnRegs) (hr_ne_st : r_tp ≠ LLBCSharp.staticRegion) :
    ∀ (τ : GTy), tvarIn tps τ = true →
      explicitRegsIn fnRegs τ = true →
      SubstInitFinalDag.gtyDagShapeOk tps τ = true →
      adtTyArgsNoBorrows tps τ = true →
      (substGTySym θ τ).collectNestedOuterRegionsDag c = τ.collectOuterOfImplicit r_tp tps
  | .bool, _, _, _, _ | .int, _, _, _, _ | .unit, _, _, _, _
  | .rawPtr _, _, _, _, _ | .adt _, _, _, _, _ => rfl
  | .tvar α, htv, _, _, _ => by
    simp only [tvarIn, List.any_eq_true, beq_iff_eq] at htv
    obtain ⟨tp', htp', rfl⟩ := htv
    exact collectNestedOuterRegionsDag_eq_nil_of_flatMut c (hval tp' htp').2.1
  | .pair τ₀ τ₁, htv, hexp, hdg, hadt => by
    simp only [tvarIn, explicitRegsIn, SubstInitFinalDag.gtyDagShapeOk, adtTyArgsNoBorrows,
      Bool.and_eq_true] at htv hexp hdg hadt
    have ih₀ := collectNestedOuterRegionsDag_substGTySym_implicit hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st
      τ₀ htv.1 hexp.1 hdg.1 hadt.1
    have ih₁ := collectNestedOuterRegionsDag_substGTySym_implicit hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st
      τ₁ htv.2 hexp.2 hdg.2 hadt.2
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.collectNestedOuterRegionsDag,
      GTy.collectOuterOfImplicit] at ih₀ ih₁ ⊢
    rw [ih₀, ih₁]
  | .sum τ₀ τ₁, htv, _, hdg, _ => by
    simp only [tvarIn, Bool.and_eq_true] at htv
    simp only [SubstInitFinalDag.gtyDagShapeOk, Bool.and_eq_true, Bool.not_eq_true'] at hdg
    have h0 := SubstInitFinal.hasBorrows_substGTySym_false hval htv.1 hdg.1
    have h1 := SubstInitFinal.hasBorrows_substGTySym_false hval htv.2 hdg.2
    change ((substGTySym θ τ₀).collectNestedOuterRegionsDag c ++
        (substGTySym θ τ₁).collectNestedOuterRegionsDag c).eraseDups =
      (τ₀.collectOuterOfImplicit r_tp tps ++ τ₁.collectOuterOfImplicit r_tp tps).eraseDups
    rw [collectNestedOuterRegionsDag_eq_nil_of_flatMut c (flatMut_of_hasBorrows_false h0),
      collectNestedOuterRegionsDag_eq_nil_of_flatMut c (flatMut_of_hasBorrows_false h1),
      collectOuterOfImplicit_eq_nil_of_hasBorrowsOf_false r_tp tps hdg.1,
      collectOuterOfImplicit_eq_nil_of_hasBorrowsOf_false r_tp tps hdg.2]
  | .ref _ τ, htv, _, hdg, _ => by
    simp only [tvarIn] at htv
    simp only [SubstInitFinalDag.gtyDagShapeOk, Bool.not_eq_true'] at hdg
    have h0 := SubstInitFinal.hasBorrows_substGTySym_false hval htv hdg
    change (substGTySym θ τ).collectNestedOuterRegionsDag c = τ.collectOuterOfImplicit r_tp tps
    rw [collectNestedOuterRegionsDag_eq_nil_of_flatMut c (flatMut_of_hasBorrows_false h0),
      collectOuterOfImplicit_eq_nil_of_hasBorrowsOf_false r_tp tps hdg]
  | .unsafeCell τ, htv, _, hdg, _ => by
    simp only [tvarIn] at htv
    simp only [SubstInitFinalDag.gtyDagShapeOk, Bool.not_eq_true'] at hdg
    have h0 := SubstInitFinal.hasBorrows_substGTySym_false hval htv hdg
    change (substGTySym θ τ).collectNestedOuterRegionsDag c = τ.collectOuterOfImplicit r_tp tps
    rw [collectNestedOuterRegionsDag_eq_nil_of_flatMut c (flatMut_of_hasBorrows_false h0),
      collectOuterOfImplicit_eq_nil_of_hasBorrowsOf_false r_tp tps hdg]
  | .refMut ρ₀ τ_in, htv, hexp, hdg, hadt => by
    simp only [tvarIn, SubstInitFinalDag.gtyDagShapeOk, adtTyArgsNoBorrows, Bool.and_eq_true] at htv hdg hadt
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    have ih := collectNestedOuterRegionsDag_substGTySym_implicit hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st
      τ_in htv hexp.2 hdg.2 hadt
    have hshape := nestedMutShapeOk_substGTySym_of_gtyDagShapeOk hval htv hdg.2 hadt
    have hcr := SubstInitFinal.containsRegion_substGTySym_implicit hval hnd_id himp_uniq
      htp hreg hc hr_disj hr_ne_st τ_in htv hexp.2
    have hne_c : (ρ₀ != c) = true := by
      rw [bne_iff_ne]; intro he; subst he; exact not_mem_allRegions_of_explicit hval htp hexp.1 hc
    have hne_r : (ρ₀ != r_tp) = true := by
      rw [bne_iff_ne]; intro he; subst he
      rcases Bool.or_eq_true_iff.mp hexp.1 with hst | hfn
      · exact hr_ne_st (beq_iff_eq.mp hst)
      · exact hr_disj (List.contains_iff_mem.mp hfn)
    change (let rest := (substGTySym θ τ_in).collectNestedOuterRegionsDag c
        if (ρ₀ != c) && (substGTySym θ τ_in).hasBorrows &&
            (substGTySym θ τ_in).nestedMutShapeOk && (substGTySym θ τ_in).containsRegion c then
          (ρ₀ :: rest).eraseDups else rest) =
      (let rest := τ_in.collectOuterOfImplicit r_tp tps
        if (ρ₀ != r_tp) && τ_in.containsRegion tps r_tp then (ρ₀ :: rest).eraseDups else rest)
    rw [ih, hne_c, hne_r, hshape]
    cases hcont : τ_in.containsRegion tps r_tp
    · simp [hcr, hcont]
    · have hcont' : (substGTySym θ τ_in).containsRegion c = true := by
        rw [hcr]; exact hcont
      have hbor' : (substGTySym θ τ_in).hasBorrows = true :=
        hasBorrows_true_of_containsRegion hcont'
      simp [hcont', hbor']

private theorem collectNestedOuterRegionsDag_substGTySym_explicit
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_disj : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    {ρ : LLBC.RegionVar} (hρ : ρ ∈ fnRegs) :
    ∀ (τ : GTy), tvarIn tps τ = true →
      explicitRegsIn fnRegs τ = true →
      SubstInitFinalDag.gtyDagShapeOk tps τ = true →
      adtTyArgsNoBorrows tps τ = true →
      τ.collectOuterOf ρ tps = [] →
      (substGTySym θ τ).collectNestedOuterRegionsDag ρ = []
  | .bool, _, _, _, _, _ | .int, _, _, _, _, _ | .unit, _, _, _, _, _
  | .rawPtr _, _, _, _, _, _ | .adt _, _, _, _, _, _ => rfl
  | .tvar α, htv, _, _, _, _ => by
    simp only [tvarIn, List.any_eq_true, beq_iff_eq] at htv
    obtain ⟨tp, htp, rfl⟩ := htv
    exact collectNestedOuterRegionsDag_eq_nil_of_flatMut ρ (hval tp htp).2.1
  | .pair τ₀ τ₁, htv, hexp, hdg, hadt, hnil => by
    simp only [tvarIn, explicitRegsIn, SubstInitFinalDag.gtyDagShapeOk, adtTyArgsNoBorrows,
      Bool.and_eq_true] at htv hexp hdg hadt
    simp only [GTy.collectOuterOf, SubstInitFinal.eraseDups_eq_nil_iff, List.append_eq_nil_iff] at hnil
    have ih₀ := collectNestedOuterRegionsDag_substGTySym_explicit hval himp_disj hρ
      τ₀ htv.1 hexp.1 hdg.1 hadt.1 hnil.1
    have ih₁ := collectNestedOuterRegionsDag_substGTySym_explicit hval himp_disj hρ
      τ₁ htv.2 hexp.2 hdg.2 hadt.2 hnil.2
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.collectNestedOuterRegionsDag] at ih₀ ih₁ ⊢
    rw [ih₀, ih₁]; rfl
  | .sum τ₀ τ₁, htv, _, hdg, _, _ => by
    simp only [tvarIn, Bool.and_eq_true] at htv
    simp only [SubstInitFinalDag.gtyDagShapeOk, Bool.and_eq_true, Bool.not_eq_true'] at hdg
    have h0 := SubstInitFinal.hasBorrows_substGTySym_false hval htv.1 hdg.1
    have h1 := SubstInitFinal.hasBorrows_substGTySym_false hval htv.2 hdg.2
    change ((substGTySym θ τ₀).collectNestedOuterRegionsDag ρ ++
      (substGTySym θ τ₁).collectNestedOuterRegionsDag ρ).eraseDups = []
    rw [collectNestedOuterRegionsDag_eq_nil_of_flatMut ρ (flatMut_of_hasBorrows_false h0),
      collectNestedOuterRegionsDag_eq_nil_of_flatMut ρ (flatMut_of_hasBorrows_false h1)]; rfl
  | .ref _ τ, htv, _, hdg, _, _ => by
    simp only [tvarIn] at htv
    simp only [SubstInitFinalDag.gtyDagShapeOk, Bool.not_eq_true'] at hdg
    have h0 := SubstInitFinal.hasBorrows_substGTySym_false hval htv hdg
    change (substGTySym θ τ).collectNestedOuterRegionsDag ρ = []
    exact collectNestedOuterRegionsDag_eq_nil_of_flatMut ρ (flatMut_of_hasBorrows_false h0)
  | .unsafeCell τ, htv, _, hdg, _, _ => by
    simp only [tvarIn] at htv
    simp only [SubstInitFinalDag.gtyDagShapeOk, Bool.not_eq_true'] at hdg
    have h0 := SubstInitFinal.hasBorrows_substGTySym_false hval htv hdg
    change (substGTySym θ τ).collectNestedOuterRegionsDag ρ = []
    exact collectNestedOuterRegionsDag_eq_nil_of_flatMut ρ (flatMut_of_hasBorrows_false h0)
  | .refMut ρ₀ τ_in, htv, hexp, hdg, hadt, hnil => by
    simp only [tvarIn, SubstInitFinalDag.gtyDagShapeOk, adtTyArgsNoBorrows, Bool.and_eq_true] at htv hdg hadt
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    have hcond_f : ((ρ₀ != ρ) && τ_in.containsRegion tps ρ) = false := by
      cases hc : (ρ₀ != ρ) && τ_in.containsRegion tps ρ
      · rfl
      · exfalso
        dsimp only [GTy.collectOuterOf] at hnil
        simp only [hc, ↓reduceIte] at hnil
        have hm : ρ₀ ∈ (ρ₀ :: τ_in.collectOuterOf ρ tps).eraseDups :=
          List.mem_eraseDups.mpr List.mem_cons_self
        rw [hnil] at hm; cases hm
    have hrest_nil : τ_in.collectOuterOf ρ tps = [] := by
      dsimp only [GTy.collectOuterOf] at hnil
      simp only [hcond_f, Bool.false_eq_true, ↓reduceIte] at hnil
      exact hnil
    have ih := collectNestedOuterRegionsDag_substGTySym_explicit hval himp_disj hρ
      τ_in htv hexp.2 hdg.2 hadt hrest_nil
    have hcr := SubstInitFinal.containsRegion_substGTySym_explicit hval himp_disj hρ τ_in htv
    change (let rest := (substGTySym θ τ_in).collectNestedOuterRegionsDag ρ
        if (ρ₀ != ρ) && (substGTySym θ τ_in).hasBorrows &&
            (substGTySym θ τ_in).nestedMutShapeOk && (substGTySym θ τ_in).containsRegion ρ then
          (ρ₀ :: rest).eraseDups else rest) = []
    rw [ih]
    by_cases hne : (ρ₀ != ρ) = true
    · simp only [hne, Bool.true_and] at hcond_f
      have hcr' : (substGTySym θ τ_in).containsRegion ρ = false := by
        rw [hcr]; exact hcond_f
      simp [hne, hcr']
    · have hnef : (ρ₀ != ρ) = false := Bool.eq_false_iff.mpr hne
      simp [hnef]

private theorem dagOuterRegionsOfInner_substGFunDecl_eq_implicit
    {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, SubstInitFinalDag.gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : SubstInitFinalDag.gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    {tp : TyParamDecl} (htp : tp ∈ gfd.tyParams) {r_tp c : LLBC.RegionVar}
    (hreg : tp.implicitRegion = some r_tp)
    (hc : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.outerRegionsOfInnerDag c =
      gfd.outerRegionsOfImplicit r_tp := by
  have himp_uniq := SubstInitFinal.imp_uniq_of_nodup_regs hnd_id hnone (List.nodup_append.mp hnodupRegs).2.1
  have hr_disj := SubstInitFinal.explicit_not_implicit hnone hnodupRegs htp hreg
  have hr_ne_st : r_tp ≠ LLBCSharp.staticRegion := fun heq => by
    subst heq; exact (bne_iff_ne.mp (List.all_eq_true.mp hnoImpStatic tp htp)) hreg
  simp only [FunDecl.outerRegionsOfInnerDag, outerRegionsOfInnerDag,
    SubstInitFinal.toSymbolicFunDecl_substGFunDecl_params,
    SubstInitFinal.toSymbolicFunDecl_substGFunDecl_retTy,
    GFunDecl.outerRegionsOfImplicit]
  have hret := collectNestedOuterRegionsDag_substGTySym_implicit hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st
    gfd.retTy hretTvars hretExp hretDag hretAdt
  have hpars_gen : ∀ (ps : List (LLBC.Var × GTy)),
      (∀ p ∈ ps, tvarIn gfd.tyParams p.2 = true) →
      (∀ p ∈ ps, explicitRegsIn gfd.regions p.2 = true) →
      (∀ p ∈ ps, SubstInitFinalDag.gtyDagShapeOk gfd.tyParams p.2 = true) →
      (∀ p ∈ ps, adtTyArgsNoBorrows gfd.tyParams p.2 = true) →
      (ps.map (fun (x, τ) => (x, substGTySym θ τ))).flatMap
        (fun (_, τ) => τ.collectNestedOuterRegionsDag c) =
      ps.flatMap (fun (_, τ) => τ.collectOuterOfImplicit r_tp gfd.tyParams) := by
    intro ps hpt hpe hpd hpa
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      cases p with
      | mk x τ =>
        have h1 := collectNestedOuterRegionsDag_substGTySym_implicit hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st
          τ (hpt (x, τ) List.mem_cons_self) (hpe (x, τ) List.mem_cons_self)
          (hpd (x, τ) List.mem_cons_self) (hpa (x, τ) List.mem_cons_self)
        have ih' := ih
          (fun q hq => hpt q (List.mem_cons_of_mem _ hq))
          (fun q hq => hpe q (List.mem_cons_of_mem _ hq))
          (fun q hq => hpd q (List.mem_cons_of_mem _ hq))
          (fun q hq => hpa q (List.mem_cons_of_mem _ hq))
        simp only [List.map_cons, List.flatMap_cons]
        rw [h1, ih']
  have hpars := hpars_gen gfd.params hparamTvars hparamExp hparamDag hparamAdt
  rw [hpars, hret]

private theorem dagOuterRegionsOfInner_substGFunDecl_eq_explicit
    {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, SubstInitFinalDag.gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : SubstInitFinalDag.gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hexpNoNest : SubstInitFinalDag.explicitNotNestedInMut gfd = true)
    {ρ : LLBC.RegionVar} (hρ : ρ ∈ gfd.regions) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.outerRegionsOfInnerDag ρ = [] := by
  have himp_disj : ∀ tp ∈ gfd.tyParams, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ gfd.regions :=
    fun _ htp _ hreg => SubstInitFinal.explicit_not_implicit hnone hnodupRegs htp hreg
  have hnest : (∀ p ∈ gfd.params, p.2.collectOuterOf ρ gfd.tyParams = []) ∧
      gfd.retTy.collectOuterOf ρ gfd.tyParams = [] := by
    dsimp only [SubstInitFinalDag.explicitNotNestedInMut] at hexpNoNest
    rw [List.all_eq_true] at hexpNoNest
    have h1 := hexpNoNest ρ hρ
    simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h1
    exact ⟨fun p hp => h1.1 p hp, h1.2⟩
  simp only [FunDecl.outerRegionsOfInnerDag, outerRegionsOfInnerDag,
    SubstInitFinal.toSymbolicFunDecl_substGFunDecl_params,
    SubstInitFinal.toSymbolicFunDecl_substGFunDecl_retTy,
    SubstInitFinal.eraseDups_eq_nil_iff, List.append_eq_nil_iff]
  refine ⟨?_, collectNestedOuterRegionsDag_substGTySym_explicit hval himp_disj hρ
    gfd.retTy hretTvars hretExp hretDag hretAdt hnest.2⟩
  rw [List.flatMap_eq_nil_iff]
  intro p hp
  obtain ⟨⟨x, τ⟩, hx, rfl⟩ := List.mem_map.mp hp
  exact collectNestedOuterRegionsDag_substGTySym_explicit hval himp_disj hρ
    τ (hparamTvars _ hx) (hparamExp _ hx) (hparamDag _ hx) (hparamAdt _ hx) (hnest.1 _ hx)

private theorem dagNestedInner_substGFunDecl_eq
    {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, SubstInitFinalDag.gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : SubstInitFinalDag.gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hexpNoNest : SubstInitFinalDag.explicitNotNestedInMut gfd = true) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegionsDag =
      gfd.implicitRegions.flatMap fun (tp, r_tp) =>
        if !(gfd.outerRegionsOfImplicit r_tp).isEmpty then
          (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions
        else [] := by
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  have hregs : fd.regions = gfd.regions ++
      gfd.implicitRegions.flatMap (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions) := by
    rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_regions]
    exact SubstInitFinal.instRegions_eq_append_flat hnd_id hval himp_complete
  have hinner_eq : ∀ r, isNestedInnerRegionDag fd.params fd.retTy r =
      !(fd.outerRegionsOfInnerDag r).isEmpty := fun _ => rfl
  have hmap_par : ∀ r, ((fd.params.map Prod.snd).map (fun τ => ("", τ))).flatMap
      (fun (_, τ) => τ.collectNestedOuterRegionsDag r) =
      fd.params.flatMap (fun (_, τ) => τ.collectNestedOuterRegionsDag r) := by
    intro r
    induction fd.params with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, List.flatMap_cons]
      rw [ih]
  have hfilt_exp : gfd.regions.filter (fun ρ =>
      isNestedInnerRegionDag ((fd.params.map Prod.snd).map (fun τ => ("", τ))) fd.retTy ρ) = [] := by
    rw [List.filter_eq_nil_iff]
    intro ρ hρ
    have h0 := dagOuterRegionsOfInner_substGFunDecl_eq_explicit hval hnone hnodupRegs
      hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt hexpNoNest hρ
    simp only [FunDecl.outerRegionsOfInnerDag, outerRegionsOfInnerDag] at h0
    simp only [isNestedInnerRegionDag, outerRegionsOfInnerDag]
    rw [hmap_par ρ, h0]
    simp
  have himp_mem : ∀ {imps : List (TyParamDecl × LLBC.RegionVar)},
      (∀ p ∈ imps, p ∈ gfd.implicitRegions) →
      (imps.flatMap (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions)).filter (fun ρ =>
        isNestedInnerRegionDag ((fd.params.map Prod.snd).map (fun τ => ("", τ))) fd.retTy ρ) =
      imps.flatMap fun (tp, r_tp) =>
        if !(gfd.outerRegionsOfImplicit r_tp).isEmpty then
          (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions
        else [] := by
    intro imps himps
    induction imps with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨tp, r_tp⟩
      have hm := himps (tp, r_tp) List.mem_cons_self
      have htp_in : tp ∈ gfd.tyParams ∧ tp.noBorrows = false ∧ tp.implicitRegion = some r_tp := by
        simp only [GFunDecl.implicitRegions, List.mem_filterMap] at hm
        rcases hm with ⟨tp', htp', hopt⟩
        cases hnb : tp'.noBorrows
        · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
          rcases hopt with ⟨r', hr', heq⟩; cases heq; exact ⟨htp', hnb, hr'⟩
        · simp [hnb] at hopt
      have ih' := ih (fun q hq => himps q (List.mem_cons_of_mem _ hq))
      rw [List.flatMap_cons, List.filter_append, List.flatMap_cons, ih']
      congr 1
      have hval_tp := hval tp htp_in.1
      rcases SubstInitFinal.allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
          hval_tp.2.2.1 with ⟨_, hnil⟩ | ⟨c, _, hregs_c⟩
      · rw [hnil]
        cases hne : (gfd.outerRegionsOfImplicit r_tp).isEmpty <;> simp [hne, hnil]
      · have houter := dagOuterRegionsOfInner_substGFunDecl_eq_implicit hval hnd_id hnone hnodupRegs hnoImpStatic
          hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt
          htp_in.1 htp_in.2.2 (by rw [hregs_c]; exact List.mem_cons_self)
        simp only [FunDecl.outerRegionsOfInnerDag, outerRegionsOfInnerDag] at houter
        have his : isNestedInnerRegionDag ((fd.params.map Prod.snd).map (fun τ => ("", τ))) fd.retTy c =
            !(gfd.outerRegionsOfImplicit r_tp).isEmpty := by
          simp only [isNestedInnerRegionDag, outerRegionsOfInnerDag]
          rw [hmap_par c, houter]
        rw [hregs_c, List.filter_cons, List.filter_nil, his]
        cases hne : (gfd.outerRegionsOfImplicit r_tp).isEmpty <;> simp [hne, hregs_c]
  simp only [FunDecl.nestedInnerRegionsDag, nestedInnerRegionsDagOf]
  rw [hregs, List.filter_append, hfilt_exp, List.nil_append]
  exact himp_mem (fun _ hp => hp)

private theorem outlivesChildrenFor_substGFunDecl_eq_nil
    {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, SubstInitFinalDag.gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : SubstInitFinalDag.gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hexpNoNest : SubstInitFinalDag.explicitNotNestedInMut gfd = true)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∀ r_tp, tp.implicitRegion = some r_tp →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true →
      ∀ rs ∈ tp.outlivesRegions, rs ∈ gfd.outerRegionsOfImplicit r_tp) :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    ∀ r_long, outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long = [] := by
  intro fd r_long
  have hnest_eq := dagNestedInner_substGFunDecl_eq hval hnd_id hnone himp_complete hnodupRegs hnoImpStatic
    hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt hexpNoNest
  dsimp only [outlivesChildrenFor]
  rw [SubstInitFinal.eraseDups_eq_nil_iff, List.filterMap_eq_nil_iff]
  intro ⟨rl, rs⟩ hrs_mem
  rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_outlives, instOutlives, hout, List.nil_append,
    List.mem_flatMap] at hrs_mem
  rcases hrs_mem with ⟨tp, htp, hpair⟩
  rw [List.mem_flatMap] at hpair
  rcases hpair with ⟨c, hc_er, hrs_tp⟩
  rw [LLBCSharp.Ty.nonStaticRegions_eq_allRegions_of_false (hval.not_containsStatic htp)] at hc_er
  have hc : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := List.mem_eraseDups.mp hc_er
  rw [List.mem_map] at hrs_tp
  rcases hrs_tp with ⟨rs', hrs', heq⟩
  cases heq
  have hbor : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true := by
    cases hb : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows
    · rw [SubstInitFinal.allRegions_ty_eq_nil_of_hasBorrows_false hb] at hc; cases hc
    · rfl
  have hnb : tp.noBorrows = false := by
    cases h : tp.noBorrows
    · rfl
    · rw [(hval tp htp).2.2.2.2.2.2.2.2.2.1 h] at hbor; cases hbor
  have hreg_some := himp_complete tp htp hnb
  rw [Option.isSome_iff_exists] at hreg_some
  rcases hreg_some with ⟨r_tp, hreg⟩
  have hrs_out := htpOut tp htp hnb r_tp hreg hbor rs hrs'
  have houter := dagOuterRegionsOfInner_substGFunDecl_eq_implicit hval hnd_id hnone hnodupRegs hnoImpStatic
    hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt htp hreg hc
  have hrl_nest : rl ∈ fd.nestedInnerRegionsDag := by
    rw [hnest_eq, List.mem_flatMap]
    refine ⟨(tp, r_tp), List.mem_filterMap.mpr ⟨tp, htp, by simp [hnb, hreg]⟩, ?_⟩
    have hne_out : (gfd.outerRegionsOfImplicit r_tp).isEmpty = false := by
      cases h0 : gfd.outerRegionsOfImplicit r_tp with
      | nil => rw [h0] at hrs_out; cases hrs_out
      | cons _ _ => rfl
    simp [hne_out, hc]
  have hnest_rl : fd.nestedInnerRegionsDag.contains rl = true := List.contains_iff_mem.mpr hrl_nest
  have hout_rl : (fd.outerRegionsOfInnerDag rl).contains rs = true :=
    List.contains_iff_mem.mpr (by rw [houter]; exact hrs_out)
  by_cases heq_rl : rl = r_long
  · subst heq_rl
    simp only [hnest_rl, hout_rl, Bool.and_true, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
  · simp [heq_rl]

private theorem filter_isPendingProjLoans_filterMap_substGAbsProj?
    (tps : List TyParamDecl) (θ : TySubst) :
    ∀ (ps : List GAbsProj),
      (ps.filterMap (substGAbsProj? tps θ)).filter LLBCSharp.AbsProj.isPendingProjLoans =
      (ps.filter GAbsProj.isPendingProjLoans).filterMap (substGAbsProj? tps θ)
  | [] => rfl
  | gp :: ps => by
    have ih := filter_isPendingProjLoans_filterMap_substGAbsProj? tps θ ps
    cases gp with
    | projLoans σ τ R =>
      simp only [substGAbsProj?, GAbsProj.isPendingProjLoans, List.filterMap_cons, List.filter_cons]
      cases (R.flatMap (mapRegion tps θ)).isEmpty <;>
        simp [LLBCSharp.AbsProj.isPendingProjLoans, ih]
    | projBorrows σ τ R =>
      simp only [substGAbsProj?, GAbsProj.isPendingProjLoans, List.filterMap_cons, List.filter_cons]
      cases (R.flatMap (mapRegion tps θ)).isEmpty <;>
        simp [LLBCSharp.AbsProj.isPendingProjLoans, ih]
    | pendingProjBorrows ℓ τ R =>
      simp only [substGAbsProj?, GAbsProj.isPendingProjLoans, List.filterMap_cons, List.filter_cons]
      cases (R.flatMap (mapRegion tps θ)).isEmpty <;>
        simp [LLBCSharp.AbsProj.isPendingProjLoans, ih]
    | pendingProjLoans ℓ τ R =>
      have h1 : GAbsProj.isPendingProjLoans (GAbsProj.pendingProjLoans ℓ τ R) = true := rfl
      cases h : (R.flatMap (mapRegion tps θ)).isEmpty
      · have h2 : LLBCSharp.AbsProj.isPendingProjLoans
            (LLBCSharp.AbsProj.pendingProjLoans ℓ (substGTySym θ τ)
              (R.flatMap (mapRegion tps θ))) = true := rfl
        have h3 : substGAbsProj? tps θ (GAbsProj.pendingProjLoans ℓ τ R) =
            some (.pendingProjLoans ℓ (substGTySym θ τ) (R.flatMap (mapRegion tps θ))) := by
          simp [substGAbsProj?, h]
        simp only [List.filterMap_cons, h3, List.filter_cons, h2, h1, ↓reduceIte, ih]
      · have h3 : substGAbsProj? tps θ (GAbsProj.pendingProjLoans ℓ τ R) = none := by
          simp [substGAbsProj?, h]
        simp only [List.filterMap_cons, h3, List.filter_cons, h1, ↓reduceIte, ih]

/-- Lower `impLinks : RegionVar → List GInternalLink` into concrete `pipeLinks` indexed by
    the instantiated implicit region `c`. -/
def SubstInitFinalDag.lowerPipeLinks (tps : List TyParamDecl) (θ : TySubst)
    (impLinks : LLBC.RegionVar → List GInternalLink) :
    LLBC.RegionVar → List LLBCSharp.InternalLink :=
  fun c =>
    match tps.find? (fun tp =>
        !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [c]) with
    | some tp =>
      match tp.implicitRegion with
      | some r_tp => (impLinks r_tp).map (SubstInitFinal.substGInternalLink θ)
      | none => []
    | none => []

private theorem lowerPipeLinks_empty (tps : List TyParamDecl) (θ : TySubst) :
    SubstInitFinalDag.lowerPipeLinks tps θ (fun _ => []) = fun _ => [] := by
  funext c
  dsimp only [SubstInitFinalDag.lowerPipeLinks]
  cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [c])
  · rfl
  · rename_i tp
    dsimp only
    cases tp.implicitRegion <;> simp

private theorem lowerPipeLinks_explicit_eq_nil
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) (impLinks : LLBC.RegionVar → List GInternalLink)
    {ρ : LLBC.RegionVar} (hρ : ρ ∈ fnRegs) :
    SubstInitFinalDag.lowerPipeLinks tps θ impLinks ρ = [] := by
  dsimp only [SubstInitFinalDag.lowerPipeLinks]
  cases hf : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [ρ]) with
  | none => rfl
  | some tp =>
    exfalso
    have hsat := SubstInitFinal.find?_sat hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hsat
    exact (hval tp hsat.1).2.2.2.2.2.2.2.2.2.2.1 ρ (by rw [hsat.2.2]; exact List.mem_cons_self) hρ

private theorem lowerPipeLinks_implicit_eq
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (impLinks : LLBC.RegionVar → List GInternalLink)
    {tp : TyParamDecl} (htp : tp ∈ tps) (hnb : tp.noBorrows = false)
    {r_tp c : LLBC.RegionVar} (hreg : tp.implicitRegion = some r_tp)
    (hc : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [c]) :
    SubstInitFinalDag.lowerPipeLinks tps θ impLinks c =
      (impLinks r_tp).map (SubstInitFinal.substGInternalLink θ) := by
  dsimp only [SubstInitFinalDag.lowerPipeLinks]
  rw [SubstInitFinal.find?_allRegions_eq hval hnd_id htp hnb hc]
  dsimp only
  rw [hreg]

private theorem flatMap_pipeVals_substGVal (θ : TySubst) :
    ∀ (ls : List GInternalLink),
      (ls.flatMap GInternalLink.pipeVals).map (substGVal θ) =
      (ls.map (SubstInitFinal.substGInternalLink θ)).flatMap LLBCSharp.InternalLink.pipeVals
  | [] => rfl
  | .mutLoan _ _ :: ls => by
    simp only [GInternalLink.pipeVals, List.flatMap_cons, List.map_cons, List.map_append,
      SubstInitFinal.substGInternalLink, LLBCSharp.InternalLink.pipeVals,
      flatMap_pipeVals_substGVal θ ls]
    rfl
  | .symProj _ _ :: ls => flatMap_pipeVals_substGVal θ ls

private theorem flatMap_mainVals_substGVal (θ : TySubst) :
    ∀ (ls : List GInternalLink),
      (ls.flatMap GInternalLink.mainVals).map (substGVal θ) =
      (ls.map (SubstInitFinal.substGInternalLink θ)).flatMap LLBCSharp.InternalLink.mainVals
  | [] => rfl
  | .mutLoan ℓ τ :: ls => by
    simp only [GInternalLink.mainVals, List.flatMap_cons, List.map_cons, List.map_append,
      SubstInitFinal.substGInternalLink, LLBCSharp.InternalLink.mainVals,
      flatMap_mainVals_substGVal θ ls]
    rfl
  | .symProj _ _ :: ls => flatMap_mainVals_substGVal θ ls

private theorem flatMap_pipeProjs_substGAbsProj?
    {tps : List TyParamDecl} {θ : TySubst} {r_tp c : LLBC.RegionVar}
    (hmap : mapRegion tps θ r_tp = [c]) :
    ∀ (ls : List GInternalLink),
      (ls.flatMap (GInternalLink.pipeProjs r_tp)).filterMap (substGAbsProj? tps θ) =
      (ls.map (SubstInitFinal.substGInternalLink θ)).flatMap (LLBCSharp.InternalLink.pipeProjs c)
  | [] => rfl
  | .mutLoan ℓ τ :: ls => flatMap_pipeProjs_substGAbsProj? hmap ls
  | .symProj σ τ :: ls => by
    have ih := flatMap_pipeProjs_substGAbsProj? hmap ls
    simp [GInternalLink.pipeProjs, SubstInitFinal.substGInternalLink,
      LLBCSharp.InternalLink.pipeProjs, substGAbsProj?, hmap, ih]

private theorem flatMap_mainProjs_substGAbsProj?
    {tps : List TyParamDecl} {θ : TySubst} {r_tp c : LLBC.RegionVar}
    (hmap : mapRegion tps θ r_tp = [c]) :
    ∀ (ls : List GInternalLink),
      (ls.flatMap (GInternalLink.mainProjs r_tp)).filterMap (substGAbsProj? tps θ) =
      (ls.map (SubstInitFinal.substGInternalLink θ)).flatMap (LLBCSharp.InternalLink.mainProjs c)
  | [] => rfl
  | .mutLoan ℓ τ :: ls => flatMap_mainProjs_substGAbsProj? hmap ls
  | .symProj σ τ :: ls => by
    have ih := flatMap_mainProjs_substGAbsProj? hmap ls
    simp [GInternalLink.mainProjs, SubstInitFinal.substGInternalLink,
      LLBCSharp.InternalLink.mainProjs, substGAbsProj?, hmap, ih]

private theorem length_keptPipeIds_eq
    {gfd : GFunDecl} {θ : TySubst}
    {pipeIds : List LLBCSharp.AbsId}
    (hlenPipe : pipeIds.length = gfd.implicitRegions.length)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, SubstInitFinalDag.gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : SubstInitFinalDag.gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hexpNoNest : SubstInitFinalDag.explicitNotNestedInMut gfd = true) :
    (SubstInitFinalDag.keptPipeIds gfd θ pipeIds).length =
      (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegionsDag.length := by
  rw [dagNestedInner_substGFunDecl_eq hval hnd_id hnone himp_complete hnodupRegs hnoImpStatic
    hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt hexpNoNest]
  have hgen : ∀ (ps : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
      ps.length = imps.length →
      (∀ p ∈ imps, p ∈ gfd.implicitRegions) →
      (((ps.zip imps).filter (fun (_, (tp, r_tp)) =>
        (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows &&
        !(gfd.outerRegionsOfImplicit r_tp).isEmpty)).map Prod.fst).length =
      (imps.flatMap fun (tp, r_tp) =>
        if !(gfd.outerRegionsOfImplicit r_tp).isEmpty then
          (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions
        else []).length := by
    intro ps imps hlen himps
    induction ps generalizing imps with
    | nil => cases imps with | nil => rfl | cons _ _ => simp at hlen
    | cons id_p ps ih =>
      cases imps with
      | nil => simp at hlen
      | cons p imps =>
        cases p with
        | mk tp r_tp =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have ih' := ih imps hlen (fun q hq => himps q (List.mem_cons_of_mem _ hq))
          have htp_in : tp ∈ gfd.tyParams := by
            have hm := himps (tp, r_tp) List.mem_cons_self
            simp only [GFunDecl.implicitRegions, List.mem_filterMap] at hm
            rcases hm with ⟨tp', htp', hopt⟩
            cases hnb : tp'.noBorrows
            · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
              rcases hopt with ⟨_, _, heq⟩; cases heq; exact htp'
            · simp [hnb] at hopt
          have hval_tp := hval tp htp_in
          rcases SubstInitFinal.allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
              hval_tp.2.2.1 with ⟨hb, hregs⟩ | ⟨c, hb, hregs⟩
          · rw [List.zip_cons_cons, List.filter_cons, List.flatMap_cons, List.length_append]
            simp only [hb, hregs, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            cases (gfd.outerRegionsOfImplicit r_tp).isEmpty <;> simp [ih']
          · rw [List.zip_cons_cons, List.filter_cons, List.flatMap_cons, List.length_append]
            simp only [hb, hregs, Bool.true_and]
            cases hne : (gfd.outerRegionsOfImplicit r_tp).isEmpty
            · simp only [Bool.not_false, ↓reduceIte, List.map_cons,
                List.length_cons, ih', Nat.add_comm]
              rfl
            · simp [ih']
  exact hgen pipeIds gfd.implicitRegions hlenPipe (fun _ h => h)

private theorem nodup_flatAbsIds_keptPipeIds
    {gfd : GFunDecl} {θ : TySubst}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hnodupAll : (absIds ++ pipeIds ++ mainImpIds).Nodup) :
    (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds ++
      SubstInitFinalDag.keptPipeIds gfd θ pipeIds).Nodup := by
  have hnd1 := (List.nodup_append.mp hnodupAll).1
  have hnd_a := (List.nodup_append.mp hnd1).1
  have hnd_p := (List.nodup_append.mp hnd1).2.1
  have hdisj_ap := (List.nodup_append.mp hnd1).2.2
  have hnd_m := (List.nodup_append.mp hnodupAll).2.1
  have hdisj_am := (List.nodup_append.mp hnodupAll).2.2
  have hnodup_flat : (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).Nodup :=
    SubstInitFinal.nodup_flatAbsIds hnodupAll
  have hnodup_kp : (SubstInitFinalDag.keptPipeIds gfd θ pipeIds).Nodup := by
    have hgen : ∀ {xs : List LLBCSharp.AbsId} {ys : List (TyParamDecl × LLBC.RegionVar)},
        xs.Nodup → (((xs.zip ys).filter (fun (_, (tp, r_tp)) =>
          (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows &&
          !(gfd.outerRegionsOfImplicit r_tp).isEmpty)).map Prod.fst).Nodup := by
      intro xs ys hnd
      induction xs generalizing ys with
      | nil => exact .nil
      | cons a xs ih =>
        cases ys with
        | nil => simp
        | cons b ys =>
          rw [List.nodup_cons] at hnd
          have ih' := ih (ys := ys) hnd.2
          simp only [List.zip_cons_cons, List.filter_cons]
          split
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih'⟩
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
            exact hnd.1 (List.of_mem_zip (List.mem_filter.mp hq).1).1
          · exact ih'
    exact hgen hnd_p
  rw [List.nodup_append]
  refine ⟨hnodup_flat, hnodup_kp, ?_⟩
  intro x hx y hy heq
  subst heq
  simp only [SubstInitFinal.flatAbsIds, SubstInitFinal.keptImpMainIds, List.mem_append,
    List.mem_map, List.mem_filter] at hx
  simp only [SubstInitFinalDag.keptPipeIds, List.mem_map, List.mem_filter] at hy
  rcases hy with ⟨q, hq, rfl⟩
  have hqp : q.1 ∈ pipeIds := (List.of_mem_zip hq.1).1
  rcases hx with ha | ⟨r, hr, heqr⟩
  · exact hdisj_ap q.1 ha q.1 hqp rfl
  · exact hdisj_am q.1 (List.mem_append_right _ hqp) r.1 (List.of_mem_zip hr.1).1 heqr.symm

private theorem mem_dagAllAbsIds_iff
    {gfd : GFunDecl} {θ : TySubst}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId} {x : LLBCSharp.AbsId} :
    x ∈ SubstInitFinalDag.dagAllAbsIds gfd θ absIds pipeIds mainImpIds ↔
      x ∈ absIds ∨
      ∃ id_p id_m tp r_tp,
        ((id_p, id_m), (tp, r_tp)) ∈ (pipeIds.zip mainImpIds).zip gfd.implicitRegions ∧
        (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true ∧
        (x = id_m ∨ (!(gfd.outerRegionsOfImplicit r_tp).isEmpty = true ∧ x = id_p)) := by
  simp only [SubstInitFinalDag.dagAllAbsIds, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (hx | ⟨⟨⟨id_p, id_m⟩, ⟨tp, r_tp⟩⟩, hmem, hsub⟩)
    · exact .inl hx
    · refine .inr ⟨id_p, id_m, tp, r_tp, hmem, ?_⟩
      cases hb : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows
      · simp [hb] at hsub
      · simp only [hb, ↓reduceIte] at hsub
        refine ⟨rfl, ?_⟩
        cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty
        · simp only [he, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hsub
          rcases hsub with rfl | rfl
          · exact .inr ⟨by simp, rfl⟩
          · exact .inl rfl
        · simp only [he, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hsub
          exact .inl hsub
  · rintro (hx | ⟨id_p, id_m, tp, r_tp, hmem, hb, hsub⟩)
    · exact .inl hx
    · refine .inr ⟨((id_p, id_m), (tp, r_tp)), hmem, ?_⟩
      simp only [hb, ↓reduceIte]
      rcases hsub with rfl | ⟨hne, rfl⟩
      · cases (gfd.outerRegionsOfImplicit r_tp).isEmpty <;> simp
      · have he : (gfd.outerRegionsOfImplicit r_tp).isEmpty = false := by simpa using hne
        simp [he]

private theorem mem_flatAbsIds_keptPipeIds_iff_mem_dagAllAbsIds
    {gfd : GFunDecl} {θ : TySubst}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hlenPipe : pipeIds.length = gfd.implicitRegions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    {x : LLBCSharp.AbsId} :
    (x ∈ SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds ∨
      x ∈ SubstInitFinalDag.keptPipeIds gfd θ pipeIds) ↔
      x ∈ SubstInitFinalDag.dagAllAbsIds gfd θ absIds pipeIds mainImpIds := by
  have hzip_mem : ∀ {ps ms : List LLBCSharp.AbsId} {imps : List (TyParamDecl × LLBC.RegionVar)},
      ps.length = imps.length → ms.length = imps.length →
      Iff ((x ∈ ((ms.zip imps).filter (fun (_, (tp, _)) =>
        (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows)).map Prod.fst) ∨
       (x ∈ ((ps.zip imps).filter (fun (_, (tp, r_tp)) =>
        (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows &&
        !(gfd.outerRegionsOfImplicit r_tp).isEmpty)).map Prod.fst))
      (∃ id_p id_m tp r_tp,
        ((id_p, id_m), (tp, r_tp)) ∈ (ps.zip ms).zip imps ∧
        (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true ∧
        (x = id_m ∨ (!(gfd.outerRegionsOfImplicit r_tp).isEmpty = true ∧ x = id_p))) := by
    intro ps ms imps hp hm
    induction ps generalizing ms imps with
    | nil =>
      cases imps with
      | nil => cases ms <;> simp
      | cons _ _ => simp at hp
    | cons id_p ps ih =>
      cases ms with
      | nil => cases imps <;> simp at hm hp ⊢
      | cons id_m ms =>
        cases imps with
        | nil => simp at hp
        | cons p imps =>
          cases p with
          | mk tp r_tp =>
            simp only [List.length_cons, Nat.succ.injEq] at hp hm
            have ih' := ih hp hm
            simp only [List.zip_cons_cons, List.filter_cons, List.mem_cons]
            cases hb : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows
            · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              rw [ih']
              constructor
              · rintro ⟨a, b, t, r, hr, hb', hsub⟩
                exact ⟨a, b, t, r, .inr hr, hb', hsub⟩
              · rintro ⟨a, b, t, r, hr | hr, hb', hsub⟩
                · cases hr; rw [hb] at hb'; cases hb'
                · exact ⟨a, b, t, r, hr, hb', hsub⟩
            · cases hne : (gfd.outerRegionsOfImplicit r_tp).isEmpty
              · simp only [Bool.not_false, Bool.and_true, ↓reduceIte, List.map_cons,
                  List.mem_cons]
                constructor
                · rintro ((rfl | hm1) | (rfl | hp1))
                  · exact ⟨id_p, x, tp, r_tp, .inl rfl, hb, .inl rfl⟩
                  · obtain ⟨a, b, t, r, h, h1, h2⟩ := ih'.mp (.inl hm1)
                    exact ⟨a, b, t, r, .inr h, h1, h2⟩
                  · exact ⟨x, id_m, tp, r_tp, .inl rfl, hb, .inr ⟨by simp [hne], rfl⟩⟩
                  · obtain ⟨a, b, t, r, h, h1, h2⟩ := ih'.mp (.inr hp1)
                    exact ⟨a, b, t, r, .inr h, h1, h2⟩
                · rintro ⟨a, b, t, r, hr | hr, h1, h2⟩
                  · cases hr
                    rcases h2 with rfl | ⟨_, rfl⟩
                    · exact .inl (.inl rfl)
                    · exact .inr (.inl rfl)
                  · rcases ih'.mpr ⟨a, b, t, r, hr, h1, h2⟩ with hm1 | hp1
                    · exact .inl (.inr hm1)
                    · exact .inr (.inr hp1)
              · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                  List.map_cons, List.mem_cons]
                constructor
                · rintro ((rfl | hm1) | hp1)
                  · exact ⟨id_p, x, tp, r_tp, .inl rfl, hb, .inl rfl⟩
                  · obtain ⟨a, b, t, r, h, h1, h2⟩ := ih'.mp (.inl hm1)
                    exact ⟨a, b, t, r, .inr h, h1, h2⟩
                  · obtain ⟨a, b, t, r, h, h1, h2⟩ := ih'.mp (.inr hp1)
                    exact ⟨a, b, t, r, .inr h, h1, h2⟩
                · rintro ⟨a, b, t, r, hr | hr, h1, h2⟩
                  · cases hr
                    rcases h2 with rfl | ⟨hne', _⟩
                    · exact .inl (.inl rfl)
                    · simp [hne] at hne'
                  · rcases ih'.mpr ⟨a, b, t, r, hr, h1, h2⟩ with hm1 | hp1
                    · exact .inl (.inr hm1)
                    · exact .inr hp1
  rw [mem_dagAllAbsIds_iff]
  simp only [SubstInitFinal.flatAbsIds, SubstInitFinal.keptImpMainIds,
    SubstInitFinalDag.keptPipeIds, List.mem_append, or_assoc]
  rw [← hzip_mem hlenPipe hlenImp]

private theorem nodup_dagAllAbsIds
    {gfd : GFunDecl} {θ : TySubst}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hlenPipe : pipeIds.length = gfd.implicitRegions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    (hnodupAll : (absIds ++ pipeIds ++ mainImpIds).Nodup) :
    (SubstInitFinalDag.dagAllAbsIds gfd θ absIds pipeIds mainImpIds).Nodup := by
  have hnd1 := (List.nodup_append.mp hnodupAll).1
  have hnd_a := (List.nodup_append.mp hnd1).1
  have hnd_p := (List.nodup_append.mp hnd1).2.1
  have hdisj_ap := (List.nodup_append.mp hnd1).2.2
  have hnd_m := (List.nodup_append.mp hnodupAll).2.1
  have hdisj_am := (List.nodup_append.mp hnodupAll).2.2
  have hnd_pm : (pipeIds ++ mainImpIds).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd_p, hnd_m, fun x hx y hy heq => ?_⟩
    exact hdisj_am x (List.mem_append_right _ hx) y hy heq
  have himp_nodup :
      ∀ (ps ms : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
        (ps ++ ms).Nodup → ps.length = imps.length → ms.length = imps.length →
        (((ps.zip ms).zip imps).flatMap fun ((id_p, id_m), (tp, r_tp)) =>
          if (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows then
            if (gfd.outerRegionsOfImplicit r_tp).isEmpty then [id_m] else [id_p, id_m]
          else []).Nodup := by
    intro ps ms imps hpm hp hm
    induction ps generalizing ms imps with
    | nil =>
      cases imps with
      | nil => cases ms <;> simp
      | cons _ _ => simp at hp
    | cons id_p ps ih =>
      cases ms with
      | nil => cases imps <;> simp at hp hm
      | cons id_m ms =>
        cases imps with
        | nil => simp at hp
        | cons p imps =>
          cases p with
          | mk tp r_tp =>
            simp only [List.length_cons, Nat.succ.injEq] at hp hm
            have hpm_tl : (ps ++ ms).Nodup := by
              rw [List.cons_append, List.nodup_cons, List.mem_append] at hpm
              have hpm2 := hpm.2
              change (ps ++ id_m :: ms).Nodup at hpm2
              rw [List.nodup_append] at hpm2 ⊢
              rcases hpm2 with ⟨hp', hm', hd'⟩
              rw [List.nodup_cons] at hm'
              refine ⟨hp', hm'.2, fun x hx y hy heq => hd' x hx y (List.mem_cons_of_mem _ hy) heq⟩
            have hid_ne : id_p ≠ id_m := by
              intro heq; subst heq
              rw [List.cons_append, List.nodup_cons, List.mem_append] at hpm
              exact hpm.1 (.inr List.mem_cons_self)
            have hidp_not : id_p ∉ ps ∧ id_p ∉ ms := by
              rw [List.cons_append, List.nodup_cons, List.mem_append] at hpm
              exact ⟨fun h => hpm.1 (.inl h), fun h => hpm.1 (.inr (List.mem_cons_of_mem _ h))⟩
            have hidm_not : id_m ∉ ps ∧ id_m ∉ ms := by
              rw [List.cons_append, List.nodup_cons] at hpm
              have hpm2 := hpm.2
              change (ps ++ id_m :: ms).Nodup at hpm2
              rw [List.nodup_append] at hpm2
              rcases hpm2 with ⟨_, hm', hd'⟩
              rw [List.nodup_cons] at hm'
              exact ⟨fun h => hd' id_m h id_m List.mem_cons_self rfl, hm'.1⟩
            have ih' := ih ms imps hpm_tl hp hm
            have hmem_sub : ∀ x ∈ (((ps.zip ms).zip imps).flatMap fun ((a, b), (t, r)) =>
                if (LLBCSharp.toSymbolicTy (θ t.id)).hasBorrows then
                  if (gfd.outerRegionsOfImplicit r).isEmpty then [b] else [a, b]
                else []), x ∈ ps ∨ x ∈ ms := by
              intro x hx
              simp only [List.mem_flatMap] at hx
              rcases hx with ⟨⟨⟨a, b⟩, ⟨t, r⟩⟩, hzip, hsub⟩
              have ha := (List.of_mem_zip (List.of_mem_zip hzip).1).1
              have hb := (List.of_mem_zip (List.of_mem_zip hzip).1).2
              cases hb' : (LLBCSharp.toSymbolicTy (θ t.id)).hasBorrows
              · simp [hb'] at hsub
              · simp only [hb', ↓reduceIte] at hsub
                cases he' : (gfd.outerRegionsOfImplicit r).isEmpty
                · simp only [he', Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
                    or_false] at hsub
                  rcases hsub with rfl | rfl
                  · exact .inl ha
                  · exact .inr hb
                · simp only [he', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hsub
                  subst hsub; exact .inr hb
            rw [List.zip_cons_cons, List.zip_cons_cons, List.flatMap_cons]
            cases hb : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows
            · simp only [hb, Bool.false_eq_true, ↓reduceIte, List.nil_append]
              exact ih'
            · cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty
              · simp only [hb, he, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
                  List.nodup_cons, List.mem_cons]
                refine ⟨?_, ?_, ih'⟩
                · rintro (rfl | htl)
                  · exact hid_ne rfl
                  · rcases hmem_sub id_p htl with h | h
                    · exact hidp_not.1 h
                    · exact hidp_not.2 h
                · intro htl
                  rcases hmem_sub id_m htl with h | h
                  · exact hidm_not.1 h
                  · exact hidm_not.2 h
              · simp only [hb, he, ↓reduceIte, List.cons_append, List.nil_append, List.nodup_cons]
                refine ⟨fun htl => ?_, ih'⟩
                rcases hmem_sub id_m htl with h | h
                · exact hidm_not.1 h
                · exact hidm_not.2 h
  dsimp only [SubstInitFinalDag.dagAllAbsIds]
  rw [List.nodup_append]
  refine ⟨hnd_a, himp_nodup pipeIds mainImpIds gfd.implicitRegions hnd_pm hlenPipe hlenImp, ?_⟩
  intro x hx y hy heq
  subst heq
  simp only [List.mem_flatMap] at hy
  rcases hy with ⟨⟨⟨a, b⟩, ⟨t, r⟩⟩, hzip, hsub⟩
  have ha := (List.of_mem_zip (List.of_mem_zip hzip).1).1
  have hb := (List.of_mem_zip (List.of_mem_zip hzip).1).2
  cases hb' : (LLBCSharp.toSymbolicTy (θ t.id)).hasBorrows
  · simp [hb'] at hsub
  · simp only [hb', ↓reduceIte] at hsub
    cases he' : (gfd.outerRegionsOfImplicit r).isEmpty
    · simp only [he', Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hsub
      rcases hsub with rfl | rfl
      · exact hdisj_ap x hx x ha rfl
      · exact hdisj_am x (List.mem_append_left _ hx) x hb rfl
    · simp only [he', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hsub
      subst hsub; exact hdisj_am x (List.mem_append_left _ hx) x hb rfl

private theorem lookup_zip_eq_some_of_nodup {α β : Type _} [BEq β] [LawfulBEq β] :
    ∀ {xs : List α} {ys : List β} (hlen : xs.length = ys.length), ys.Nodup →
      ∀ {y : β} {i : Nat} (hi : i < ys.length), ys[i] = y →
      ((xs.zip ys).find? (fun p => p.2 == y)).map Prod.fst = some (xs[i]'(hlen ▸ hi))
  | [], [], _, _, _, i, hi, _ => by cases hi
  | x :: xs, y₀ :: ys, hlen, hnd, y, 0, _, hy => by
    simp only [List.getElem_cons_zero] at hy
    subst hy
    simp [List.zip_cons_cons]
  | x :: xs, y₀ :: ys, hlen, hnd, y, i + 1, hi, hy => by
    simp only [List.getElem_cons_succ] at hy
    rw [List.nodup_cons] at hnd
    have hne : (y₀ == y) = false := beq_eq_false_iff_ne.mpr (fun h => hnd.1 (h ▸ hy ▸ List.getElem_mem _))
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have ih := lookup_zip_eq_some_of_nodup hlen hnd.2 (Nat.lt_of_succ_lt_succ hi) hy
    simpa [List.zip_cons_cons, List.find?_cons, hne] using ih

private theorem mem_zip_imp_of_mem_zip3 {α β γ : Type _} :
    ∀ {xs : List α} {ys : List β} {zs : List γ} {a : α} {b : β} {c : γ},
      ((a, b), c) ∈ (xs.zip ys).zip zs → (a, c) ∈ xs.zip zs ∧ (b, c) ∈ ys.zip zs
  | _ :: xs, _ :: ys, _ :: zs, _, _, _, h => by
    rcases List.mem_cons.mp h with h0 | htl
    · cases h0; exact ⟨List.mem_cons_self, List.mem_cons_self⟩
    · have := mem_zip_imp_of_mem_zip3 htl
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩

private theorem mem_zip_map_snd {α β γ : Type _} {f : β → γ} :
    ∀ {xs : List α} {ys : List β} {a : α} {b : β},
      (a, b) ∈ xs.zip ys → (a, f b) ∈ xs.zip (ys.map f)
  | _ :: xs, _ :: ys, _, _, h => by
    rcases List.mem_cons.mp h with h0 | htl
    · cases h0; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zip_map_snd htl)

private theorem lookupDagAbsId?_eq_find?_map {xs : List LLBCSharp.AbsId} {rs : List LLBC.RegionVar}
    (ρ : LLBC.RegionVar) :
    lookupDagAbsId? (xs.zip rs) ρ = ((xs.zip rs).find? (fun p => p.2 == ρ)).map Prod.fst := by
  induction xs generalizing rs with
  | nil => rfl
  | cons a xs ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      dsimp only [lookupDagAbsId?]
      rw [List.zip_cons_cons, List.findSome?_cons, List.find?_cons]
      by_cases heq : r = ρ
      · subst heq; simp
      · simp only [beq_false_of_ne heq]
        exact ih

private theorem keptIds_buildGenAbsList_eq_dagAllAbsIds
    (gfd : GFunDecl) (θ : TySubst)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hlenAbs : absIds.length = gfd.regions.length)
    (hlenPipe : pipeIds.length = gfd.implicitRegions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, SubstInitFinalDag.gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : SubstInitFinalDag.gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (A_main : LLBC.RegionVar → List GVal × List GAbsProj)
    (P_pipe M_imp : LLBC.RegionVar → List GAbsProj)
    (pipeVals : LLBC.RegionVar → List GVal)
    (impLinks : LLBC.RegionVar → List GInternalLink) :
    ((buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp pipeVals impLinks).filter
      (fun A => !A.isErased gfd.tyParams θ)).map GRegionAbs.absId =
    SubstInitFinalDag.dagAllAbsIds gfd θ absIds pipeIds mainImpIds := by
  have hnd_regs := (List.nodup_append.mp hnodupRegs).1
  have hnd_imps := (List.nodup_append.mp hnodupRegs).2.1
  have himp_uniq := SubstInitFinal.imp_uniq_of_nodup_regs hnd_id hnone hnd_imps
  have hparamNst : ∀ p ∈ gfd.params, noMutStaticBorrows gfd.tyParams p.2 = true :=
    fun p hp => noMutStaticBorrows_of_gtyDagShapeOk (hparamDag p hp)
  have hretNst : noMutStaticBorrows gfd.tyParams gfd.retTy = true :=
    noMutStaticBorrows_of_gtyDagShapeOk hretDag
  have hexp_eq :
      ((((absIds.zip gfd.regions).map fun (aid, ρ) =>
        ({ absId := aid, regions := [ρ], vals := (A_main ρ).1, projs := (A_main ρ).2,
           waitsOn := [],
           edgeOutIds := ((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
             (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
             ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_in)).map Prod.fst,
           isImplicit := false, isPipe := false : GRegionAbs })).filter
        (fun A => !A.isErased gfd.tyParams θ)).map GRegionAbs.absId) = absIds := by
    have hfl : ∀ xs : List (LLBCSharp.AbsId × LLBC.RegionVar),
        ((xs.map fun (aid, ρ) =>
          ({ absId := aid, regions := [ρ], vals := (A_main ρ).1, projs := (A_main ρ).2,
             waitsOn := [],
             edgeOutIds := ((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
               (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
               ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_in)).map Prod.fst,
             isImplicit := false, isPipe := false : GRegionAbs })).filter
          (fun A => !A.isErased gfd.tyParams θ)).map GRegionAbs.absId = xs.map Prod.fst := by
      intro xs
      induction xs with
      | nil => rfl
      | cons p rest ih =>
        cases p with
        | mk aid ρ =>
          rw [List.map_cons, List.filter_cons]
          have her : GRegionAbs.isErased gfd.tyParams θ
              { absId := aid, regions := [ρ], vals := (A_main ρ).1, projs := (A_main ρ).2,
                waitsOn := [],
                edgeOutIds := ((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
                  (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
                  ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_in)).map Prod.fst,
                isImplicit := false, isPipe := false } = false := rfl
          simp only [her, Bool.not_false, ↓reduceIte, List.map_cons, ih]
    rw [hfl, List.map_fst_zip (by omega)]
  have houters_empty : ∀ r_tp, (∃ tp ∈ gfd.tyParams, tp.implicitRegion = some r_tp) →
      ((gfd.outerRegionsOfImplicit r_tp).filterMap fun ρ =>
        ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst).isEmpty =
      (gfd.outerRegionsOfImplicit r_tp).isEmpty := by
    intro r_tp hex_imp
    cases h0 : gfd.outerRegionsOfImplicit r_tp with
    | nil => rfl
    | cons ρ rest =>
      have hρ : ρ ∈ gfd.regions :=
        SubstInitFinal.outerRegionsOfImplicit_subset_regions gfd r_tp hnone hex_imp hparamExp hretExp
          hparamNst hretNst ρ (by rw [h0]; exact List.mem_cons_self)
      obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.mp hρ
      have hlk := lookup_zip_eq_some_of_nodup hlenAbs hnd_regs hi hri
      simp [hlk]
  have himp_gen : ∀ (ps ms : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
      ps.length = imps.length → ms.length = imps.length →
      (∀ z ∈ (ps.zip ms).zip imps, z ∈ (pipeIds.zip mainImpIds).zip gfd.implicitRegions) →
      ((((imps.map Prod.snd).flatMap fun r_tp =>
        let outers := (gfd.outerRegionsOfImplicit r_tp).filterMap fun ρ =>
          ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst
        let id_main := (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
        if outers.isEmpty then
          [({ absId := id_main, regions := [r_tp],
              vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
              projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
              waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false : GRegionAbs })]
        else
          let id_pipe := (((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
          [({ absId := id_pipe, regions := [r_tp],
              vals := pipeVals r_tp ++ (impLinks r_tp).flatMap GInternalLink.pipeVals,
              projs := P_pipe r_tp ++ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp),
              waitsOn := outers, edgeOutIds := [id_main], isImplicit := true, isPipe := true : GRegionAbs }),
           ({ absId := id_main, regions := [r_tp],
              vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
              projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
              waitsOn := [id_pipe], edgeOutIds := [], isImplicit := true, isPipe := false : GRegionAbs })]).filter
        (fun A => !A.isErased gfd.tyParams θ)).map GRegionAbs.absId) =
      ((ps.zip ms).zip imps).flatMap fun ((id_p, id_m), (tp, r_tp)) =>
        if (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows then
          if (gfd.outerRegionsOfImplicit r_tp).isEmpty then [id_m] else [id_p, id_m]
        else [] := by
    intro ps ms imps hp hm hsub_zip
    induction ps generalizing ms imps with
    | nil => cases imps with | nil => rfl | cons _ _ => simp at hp
    | cons id_p ps ih =>
      cases ms with
      | nil => cases imps <;> simp at hp hm
      | cons id_m ms =>
        cases imps with
        | nil => simp at hp
        | cons p imps =>
          cases p with
          | mk tp r_tp =>
            simp only [List.length_cons, Nat.succ.injEq] at hp hm
            have ih' := ih ms imps hp hm (fun q hq => hsub_zip q (List.mem_cons_of_mem _ hq))
            have hmem_zip := hsub_zip ((id_p, id_m), (tp, r_tp)) List.mem_cons_self
            have himp_mem : (tp, r_tp) ∈ gfd.implicitRegions := (List.of_mem_zip hmem_zip).2
            have htp_in : tp ∈ gfd.tyParams ∧ tp.noBorrows = false ∧ tp.implicitRegion = some r_tp := by
              simp only [GFunDecl.implicitRegions, List.mem_filterMap] at himp_mem
              rcases himp_mem with ⟨tp', htp', hopt⟩
              cases hnb : tp'.noBorrows
              · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
                rcases hopt with ⟨r', hr', heq⟩; cases heq; exact ⟨htp', hnb, hr'⟩
              · simp [hnb] at hopt
            have hmap_r : mapRegion gfd.tyParams θ r_tp = (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions :=
              SubstInitFinal.mapRegion_implicit θ hnd_id himp_uniq htp_in.1 htp_in.2.2
            have hboth := mem_zip_imp_of_mem_zip3 hmem_zip
            have hlk_main : (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0 = id_m := by
              rw [SubstInitFinal.find?_impPair_eq_of_nodup (by simp [hlenImp]) hnd_imps (mem_zip_map_snd hboth.2)]; rfl
            have hlk_pipe : (((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0 = id_p := by
              rw [SubstInitFinal.find?_impPair_eq_of_nodup (by simp [hlenPipe]) hnd_imps (mem_zip_map_snd hboth.1)]; rfl
            simp only [List.map_cons, List.flatMap_cons, List.filter_append, List.map_append,
              List.zip_cons_cons]
            rw [ih']
            simp only [houters_empty r_tp ⟨tp, htp_in.1, htp_in.2.2⟩, hlk_main, hlk_pipe]
            congr 1
            have hval_tp := hval tp htp_in.1
            rcases SubstInitFinal.allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
                hval_tp.2.2.1 with ⟨hb, hnil⟩ | ⟨c, hb, hregs_c⟩
            · cases (gfd.outerRegionsOfImplicit r_tp).isEmpty <;>
                simp [GRegionAbs.isErased, hmap_r, hb, hnil]
            · cases (gfd.outerRegionsOfImplicit r_tp).isEmpty <;>
                simp [GRegionAbs.isErased, hmap_r, hb, hregs_c]
  dsimp only [buildGenAbsList, SubstInitFinalDag.dagAllAbsIds]
  rw [List.filter_append, List.map_append, hexp_eq,
    himp_gen pipeIds mainImpIds gfd.implicitRegions hlenPipe hlenImp (fun _ h => h)]

private theorem lookupDagAbsId?_append_left {xs ys : List (LLBCSharp.AbsId × LLBC.RegionVar)}
    {ρ : LLBC.RegionVar} {a : LLBCSharp.AbsId}
    (h : lookupDagAbsId? xs ρ = some a) :
    lookupDagAbsId? (xs ++ ys) ρ = some a := by
  dsimp only [lookupDagAbsId?] at h ⊢
  induction xs with
  | nil => simp at h
  | cons p xs ih =>
    rw [List.cons_append, List.findSome?_cons]
    rw [List.findSome?_cons] at h
    cases hopt : (if p.2 == ρ then some p.1 else none)
    · rw [hopt] at h; exact ih h
    · rw [hopt] at h; exact h

private theorem lookupDagAbsId?_append_right {xs ys : List (LLBCSharp.AbsId × LLBC.RegionVar)}
    {ρ : LLBC.RegionVar} (hnone : ∀ p ∈ xs, p.2 ≠ ρ) :
    lookupDagAbsId? (xs ++ ys) ρ = lookupDagAbsId? ys ρ := by
  dsimp only [lookupDagAbsId?]
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have hne : p.2 ≠ ρ := hnone p List.mem_cons_self
    rw [List.cons_append, List.findSome?_cons]
    simp only [beq_false_of_ne hne]
    exact ih (fun q hq => hnone q (List.mem_cons_of_mem _ hq))

private theorem mem_implicitRegions_unpack {gfd : GFunDecl} {tp : TyParamDecl} {r_tp : LLBC.RegionVar}
    (hm : (tp, r_tp) ∈ gfd.implicitRegions) :
    tp ∈ gfd.tyParams ∧ tp.noBorrows = false ∧ tp.implicitRegion = some r_tp := by
  simp only [GFunDecl.implicitRegions, List.mem_filterMap] at hm
  rcases hm with ⟨tp', htp', hopt⟩
  cases hnb : tp'.noBorrows
  · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
    rcases hopt with ⟨r', hr', heq⟩; cases heq; exact ⟨htp', hnb, hr'⟩
  · simp [hnb] at hopt

private theorem explicitAbs_edgeOutTys_eq
    (gfd : GFunDecl) (θ : TySubst)
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hlenPipe : pipeIds.length = gfd.implicitRegions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    (hnodupAll : (absIds ++ pipeIds ++ mainImpIds).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, SubstInitFinalDag.gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : SubstInitFinalDag.gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hexpNoNest : SubstInitFinalDag.explicitNotNestedInMut gfd = true)
    {ρ : LLBC.RegionVar} :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    (((((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
        (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
        ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_in)).map Prod.fst).filter
      (SubstInitFinalDag.dagAllAbsIds gfd θ absIds pipeIds mainImpIds |>.contains)).map (·, ([] : List DataTy))) =
    (fd.nestedInnerRegionsDag.filter (fun r_in => (fd.outerRegionsOfInnerDag r_in).contains ρ)).filterMap fun r_in =>
      (lookupDagAbsId? ((SubstInitFinalDag.keptPipeIds gfd θ pipeIds).zip fd.nestedInnerRegionsDag) r_in).map (fun id_pipe =>
        (id_pipe, ([] : List DataTy))) := by
  intro fd
  have hnd1 := (List.nodup_append.mp hnodupAll).1
  have hnd_p := (List.nodup_append.mp hnd1).2.1
  have hdisj_ap := (List.nodup_append.mp hnd1).2.2
  have hdisj_am := (List.nodup_append.mp hnodupAll).2.2
  have hnd_imps := (List.nodup_append.mp hnodupRegs).2.1
  have hnest_eq := dagNestedInner_substGFunDecl_eq hval hnd_id hnone himp_complete hnodupRegs hnoImpStatic
    hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt hexpNoNest
  have houter_imp : ∀ {tp r_tp c}, (tp, r_tp) ∈ gfd.implicitRegions →
      c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions →
      fd.outerRegionsOfInnerDag c = gfd.outerRegionsOfImplicit r_tp := by
    intro tp r_tp c hm hc
    have htp := mem_implicitRegions_unpack hm
    exact dagOuterRegionsOfInner_substGFunDecl_eq_implicit hval hnd_id hnone hnodupRegs hnoImpStatic
      hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt htp.1 htp.2.2 hc
  have hzip_fst_inj : ∀ {xs : List LLBCSharp.AbsId} {ys : List (TyParamDecl × LLBC.RegionVar)}
      {a : LLBCSharp.AbsId} {b₁ b₂ : TyParamDecl × LLBC.RegionVar},
      xs.Nodup → (a, b₁) ∈ xs.zip ys → (a, b₂) ∈ xs.zip ys → b₁ = b₂ := by
    intro xs ys a b₁ b₂ hnd h1 h2
    induction xs generalizing ys with
    | nil => simp at h1
    | cons x xs ih =>
      cases ys with
      | nil => simp at h1
      | cons y ys =>
        rw [List.nodup_cons] at hnd
        rw [List.zip_cons_cons] at h1 h2
        rcases List.mem_cons.mp h1 with h10 | h1t <;> rcases List.mem_cons.mp h2 with h20 | h2t
        · cases h10; cases h20; rfl
        · cases h10; exact False.elim (hnd.1 (List.of_mem_zip h2t).1)
        · cases h20; exact False.elim (hnd.1 (List.of_mem_zip h1t).1)
        · exact ih hnd.2 h1t h2t
  have hmem_zip3 : ∀ {xs ms : List LLBCSharp.AbsId} {ys : List (TyParamDecl × LLBC.RegionVar)}
      {a : LLBCSharp.AbsId} {b : TyParamDecl × LLBC.RegionVar},
      xs.length = ms.length → (a, b) ∈ xs.zip ys →
      ∃ m, ((a, m), b) ∈ (xs.zip ms).zip ys := by
    intro xs ms ys a b hlen hmem
    induction xs generalizing ms ys with
    | nil => simp at hmem
    | cons x xs ih =>
      cases ms with
      | nil => simp at hlen
      | cons m ms =>
        cases ys with
        | nil => simp at hmem
        | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          rw [List.zip_cons_cons] at hmem
          rcases List.mem_cons.mp hmem with h0 | ht
          · cases h0; exact ⟨m, List.mem_cons_self⟩
          · obtain ⟨m', hm'⟩ := ih hlen ht
            exact ⟨m', List.mem_cons_of_mem _ hm'⟩
  have hpipe_mem_dag : ∀ {id_p tp r_tp},
      (id_p, (tp, r_tp)) ∈ pipeIds.zip gfd.implicitRegions →
      (gfd.outerRegionsOfImplicit r_tp).isEmpty = false →
      (id_p ∈ SubstInitFinalDag.dagAllAbsIds gfd θ absIds pipeIds mainImpIds ↔
        (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true) := by
    intro id_p tp r_tp hmem hne
    rw [mem_dagAllAbsIds_iff]
    have hp_mem : id_p ∈ pipeIds := (List.of_mem_zip hmem).1
    constructor
    · rintro (ha | ⟨a, b, t, r, hz, hb, hsub⟩)
      · exact False.elim (hdisj_ap id_p ha id_p hp_mem rfl)
      · rcases hsub with rfl | ⟨_, rfl⟩
        · exact False.elim (hdisj_am id_p (List.mem_append_right _ hp_mem) id_p
            (List.of_mem_zip (List.of_mem_zip hz).1).2 rfl)
        · have hz_p := mem_zip_imp_of_mem_zip3 hz |>.1
          have heq_tr := hzip_fst_inj hnd_p hmem hz_p
          cases heq_tr
          exact hb
    · intro hb
      obtain ⟨id_m, hm3⟩ := hmem_zip3 (hlenPipe.trans hlenImp.symm) hmem
      exact .inr ⟨id_p, id_m, tp, r_tp, hm3, hb, .inr ⟨by simp [hne], rfl⟩⟩
  have hgen : ∀ (ps : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
      ps.length = imps.length →
      (∀ z ∈ ps.zip imps, z ∈ pipeIds.zip gfd.implicitRegions) →
      (∀ q ∈ imps, q ∈ gfd.implicitRegions) →
      imps.Nodup →
      (((((imps.map Prod.snd).filter (fun r_in =>
          (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
          ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_in)).map Prod.fst).filter
        (SubstInitFinalDag.dagAllAbsIds gfd θ absIds pipeIds mainImpIds |>.contains)).map (·, ([] : List DataTy))) =
      ((imps.flatMap fun (tp, r_tp) =>
          if !(gfd.outerRegionsOfImplicit r_tp).isEmpty then (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions else []).filter
        (fun r_in => (fd.outerRegionsOfInnerDag r_in).contains ρ)).filterMap fun r_in =>
        (lookupDagAbsId?
          ((((ps.zip imps).filter (fun (_, (tp, r_tp)) =>
            (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows && !(gfd.outerRegionsOfImplicit r_tp).isEmpty)).map Prod.fst).zip
            (imps.flatMap fun (tp, r_tp) =>
              if !(gfd.outerRegionsOfImplicit r_tp).isEmpty then (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions else []))
          r_in).map (fun id_pipe => (id_pipe, ([] : List DataTy))) := by
    intro ps imps hp hsub himps hnd_i
    induction ps generalizing imps with
    | nil => cases imps with | nil => rfl | cons _ _ => simp at hp
    | cons id_p ps ih =>
      cases imps with
      | nil => simp at hp
      | cons p imps =>
        cases p with
        | mk tp r_tp =>
          simp only [List.length_cons, Nat.succ.injEq] at hp
          rw [List.nodup_cons] at hnd_i
          have hsub_tl : ∀ z ∈ ps.zip imps, z ∈ pipeIds.zip gfd.implicitRegions :=
            fun z hz => hsub z (List.mem_cons_of_mem _ hz)
          have himps_tl : ∀ q ∈ imps, q ∈ gfd.implicitRegions :=
            fun q hq => himps q (List.mem_cons_of_mem _ hq)
          have ih' := ih imps hp hsub_tl himps_tl hnd_i.2
          have hmem_head := hsub (id_p, (tp, r_tp)) List.mem_cons_self
          have himp_mem : (tp, r_tp) ∈ gfd.implicitRegions := himps (tp, r_tp) List.mem_cons_self
          have htp := mem_implicitRegions_unpack himp_mem
          have hlk_head : ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_tp)).map Prod.fst = some id_p :=
            SubstInitFinal.find?_impPair_eq_of_nodup (by simp [hlenPipe]) hnd_imps (mem_zip_map_snd hmem_head)
          have hval_tp := hval tp htp.1
          rcases SubstInitFinal.allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
              hval_tp.2.2.1 with ⟨hb, hnil⟩ | ⟨c, hb, hregs_c⟩
          · rw [List.map_cons, List.filter_cons, List.flatMap_cons, List.zip_cons_cons,
              List.filter_cons]
            simp only [hb, hnil, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            cases hcont : (gfd.outerRegionsOfImplicit r_tp).contains ρ
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases (gfd.outerRegionsOfImplicit r_tp).isEmpty
              · simp only [Bool.not_false, ↓reduceIte, List.nil_append]; exact ih'
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.nil_append]; exact ih'
            · have hne : (gfd.outerRegionsOfImplicit r_tp).isEmpty = false := by
                cases h0 : gfd.outerRegionsOfImplicit r_tp with
                | nil => rw [h0] at hcont; cases hcont
                | cons _ _ => rfl
              have hid_not : (SubstInitFinalDag.dagAllAbsIds gfd θ absIds pipeIds mainImpIds).contains id_p = false := by
                rw [Bool.eq_false_iff]
                intro hc
                rw [List.contains_iff_mem, hpipe_mem_dag hmem_head hne, hb] at hc
                cases hc
              simp only [↓reduceIte, List.filterMap_cons, hlk_head,
                List.filter_cons, hid_not, Bool.false_eq_true, hne]
              exact ih'
          · have hnot_in_rest : ∀ r_in ∈ (imps.flatMap fun (tp', r_tp') =>
                if !(gfd.outerRegionsOfImplicit r_tp').isEmpty then
                  (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions else []), r_in ≠ c := by
              intro r_in hr_in heq
              rw [heq] at hr_in
              rw [List.mem_flatMap] at hr_in
              rcases hr_in with ⟨⟨tp', r_tp'⟩, hmem', hsub'⟩
              have htp' := mem_implicitRegions_unpack (himps_tl (tp', r_tp') hmem')
              have hid_ne : tp.id ≠ tp'.id := by
                intro heqid
                have heq_tp : tp = tp' := nodup_id_eq hnd_id htp.1 htp'.1 heqid
                subst heq_tp
                have heq_r : r_tp = r_tp' := Option.some.inj (htp.2.2.symm.trans htp'.2.2)
                subst heq_r
                exact hnd_i.1 hmem'
              cases he' : (gfd.outerRegionsOfImplicit r_tp').isEmpty
              · simp only [he', Bool.not_false, ↓reduceIte] at hsub'
                exact hval_tp.2.2.2.2.2.2.2.2.2.2.2.1 tp' htp'.1 hid_ne.symm c
                  (by rw [hregs_c]; exact List.mem_cons_self) hsub'
              · simp [he'] at hsub'
            have hcongr_tl : ∀ (pipePairs : List (LLBCSharp.AbsId × LLBC.RegionVar)) (xs : List LLBC.RegionVar),
                (∀ r_in ∈ xs, r_in ≠ c) →
                (xs.filterMap fun r_in =>
                  (lookupDagAbsId? ((id_p, c) :: pipePairs) r_in).map fun id_pipe =>
                    (id_pipe, ([] : List DataTy))) =
                xs.filterMap fun r_in =>
                  (lookupDagAbsId? pipePairs r_in).map fun id_pipe =>
                    (id_pipe, ([] : List DataTy)) := by
              intro pipePairs xs hne_xs
              induction xs with
              | nil => rfl
              | cons x xs ihxs =>
                have hne_x : c ≠ x := (hne_xs x List.mem_cons_self).symm
                have ihxs' := ihxs (fun y hy => hne_xs y (List.mem_cons_of_mem _ hy))
                have hlk_x : lookupDagAbsId? ((id_p, c) :: pipePairs) x = lookupDagAbsId? pipePairs x := by
                  dsimp only [lookupDagAbsId?]
                  rw [List.findSome?_cons]
                  simp only [beq_false_of_ne hne_x, Bool.false_eq_true, ↓reduceIte]
                rw [List.filterMap_cons, List.filterMap_cons, hlk_x, ihxs']
            have houter_c := houter_imp himp_mem (by rw [hregs_c]; exact List.mem_cons_self)
            cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty
            · have hne : (gfd.outerRegionsOfImplicit r_tp).isEmpty = false := he
              have hid_in : (SubstInitFinalDag.dagAllAbsIds gfd θ absIds pipeIds mainImpIds).contains id_p = true := by
                rw [List.contains_iff_mem, hpipe_mem_dag hmem_head hne]; exact hb
              simp only [List.map_cons, List.flatMap_cons, List.zip_cons_cons, List.filter_cons,
                hb, he, Bool.not_false, Bool.and_true, ↓reduceIte, hregs_c, List.cons_append,
                List.nil_append]
              cases hcont : (gfd.outerRegionsOfImplicit r_tp).contains ρ
              · simp only [hcont, houter_c, Bool.false_eq_true, ↓reduceIte]
                rw [hcongr_tl _ _ (fun r_in hr_in => hnot_in_rest r_in (List.mem_filter.mp hr_in).1)]
                exact ih'
              · simp only [hcont, houter_c, ↓reduceIte, List.filterMap_cons, hlk_head,
                  List.filter_cons, hid_in, List.map_cons]
                rw [hcongr_tl _ _ (fun r_in hr_in => hnot_in_rest r_in (List.mem_filter.mp hr_in).1), ih']
                simp [lookupDagAbsId?]
            · have hcont_f : (gfd.outerRegionsOfImplicit r_tp).contains ρ = false := by
                cases h0 : gfd.outerRegionsOfImplicit r_tp with
                | nil => rfl
                | cons _ _ => rw [h0] at he; cases he
              rw [List.map_cons, List.filter_cons, List.flatMap_cons, List.zip_cons_cons,
                List.filter_cons]
              simp only [hcont_f, hb, he, Bool.not_true, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, List.nil_append]
              exact ih'
  have nodup_of_map_snd : ∀ {l : List (TyParamDecl × LLBC.RegionVar)},
      (l.map Prod.snd).Nodup → l.Nodup := by
    intro l h
    induction l with
    | nil => exact .nil
    | cons p ps ih =>
      rw [List.map_cons, List.nodup_cons] at h
      rw [List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_map.mpr ⟨p, hm, rfl⟩), ih h.2⟩
  rw [hnest_eq]
  exact hgen pipeIds gfd.implicitRegions hlenPipe (fun _ h => h) (fun _ h => h)
    (nodup_of_map_snd hnd_imps)

private theorem mem_keptImpMainIds_zip_inst
    {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubst gfd.tyParams gfd.regions θ) :
    ∀ (ms : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
      ms.length = imps.length → (∀ q ∈ imps, q ∈ gfd.implicitRegions) →
      ∀ {id_m tp r_tp c},
        (id_m, (tp, r_tp)) ∈ ms.zip imps →
        (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true →
        (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [c] →
        (id_m, c) ∈ (((ms.zip imps).filter (fun (_, (tp, _)) =>
          (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows)).map Prod.fst).zip
          (imps.flatMap (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions))
  | [], [], _, _, _, _, _, _, hmem, _, _ => by cases hmem
  | id_m' :: ms, ⟨tp', r_tp'⟩ :: imps, hlen, himps, id_m, tp, r_tp, c, hmem, hb, hregs => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have htp' := mem_implicitRegions_unpack (himps (tp', r_tp') List.mem_cons_self)
    have hval' := hval tp' htp'.1
    rw [List.zip_cons_cons] at hmem
    rcases SubstInitFinal.allRegions_len_le_one_cases hval'.2.2.2.2.1 hval'.2.1
        hval'.2.2.1 with ⟨hb', hnil'⟩ | ⟨c', hb', hregs'⟩
    · rcases List.mem_cons.mp hmem with h0 | htl
      · cases h0; rw [hb'] at hb; cases hb
      · simp only [List.zip_cons_cons, List.filter_cons, hb', Bool.false_eq_true, ↓reduceIte,
          List.flatMap_cons, hnil', List.nil_append]
        exact mem_keptImpMainIds_zip_inst hval ms imps hlen
          (fun q hq => himps q (List.mem_cons_of_mem _ hq)) htl hb hregs
    · simp only [List.zip_cons_cons, List.filter_cons, hb', ↓reduceIte, List.map_cons,
        List.flatMap_cons, hregs', List.cons_append, List.nil_append]
      rcases List.mem_cons.mp hmem with h0 | htl
      · cases h0; rw [hregs] at hregs'; cases hregs'; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_keptImpMainIds_zip_inst hval ms imps hlen
          (fun q hq => himps q (List.mem_cons_of_mem _ hq)) htl hb hregs)

private theorem mem_keptPipeIds_zip_nested
    {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubst gfd.tyParams gfd.regions θ) :
    ∀ (ps : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
      ps.length = imps.length → (∀ q ∈ imps, q ∈ gfd.implicitRegions) →
      ∀ {id_p tp r_tp c},
        (id_p, (tp, r_tp)) ∈ ps.zip imps →
        (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true →
        (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [c] →
        (gfd.outerRegionsOfImplicit r_tp).isEmpty = false →
        (id_p, c) ∈ (((ps.zip imps).filter (fun (_, (tp, r_tp)) =>
          (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows &&
          !(gfd.outerRegionsOfImplicit r_tp).isEmpty)).map Prod.fst).zip
          (imps.flatMap fun (tp, r_tp) =>
            if !(gfd.outerRegionsOfImplicit r_tp).isEmpty then
              (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions else [])
  | [], [], _, _, _, _, _, _, hmem, _, _, _ => by cases hmem
  | id_p' :: ps, ⟨tp', r_tp'⟩ :: imps, hlen, himps, id_p, tp, r_tp, c, hmem, hb, hregs, hne => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have htp' := mem_implicitRegions_unpack (himps (tp', r_tp') List.mem_cons_self)
    have hval' := hval tp' htp'.1
    rw [List.zip_cons_cons] at hmem
    rcases SubstInitFinal.allRegions_len_le_one_cases hval'.2.2.2.2.1 hval'.2.1
        hval'.2.2.1 with ⟨hb', hnil'⟩ | ⟨c', hb', hregs'⟩
    · rcases List.mem_cons.mp hmem with h0 | htl
      · cases h0; rw [hb'] at hb; cases hb
      · simp only [List.zip_cons_cons, List.filter_cons, hb', Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, List.flatMap_cons, hnil']
        cases (gfd.outerRegionsOfImplicit r_tp').isEmpty <;>
          exact mem_keptPipeIds_zip_nested hval ps imps hlen
            (fun q hq => himps q (List.mem_cons_of_mem _ hq)) htl hb hregs hne
    · cases he' : (gfd.outerRegionsOfImplicit r_tp').isEmpty
      · simp only [List.zip_cons_cons, List.filter_cons, hb', he', Bool.not_false, Bool.and_true,
          ↓reduceIte, List.map_cons, List.flatMap_cons, hregs', List.cons_append, List.nil_append]
        rcases List.mem_cons.mp hmem with h0 | htl
        · cases h0; rw [hregs] at hregs'; cases hregs'; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_keptPipeIds_zip_nested hval ps imps hlen
            (fun q hq => himps q (List.mem_cons_of_mem _ hq)) htl hb hregs hne)
      · simp only [List.zip_cons_cons, List.filter_cons, hb', he', Bool.not_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.nil_append]
        rcases List.mem_cons.mp hmem with h0 | htl
        · cases h0; rw [hne] at he'; cases he'
        · exact mem_keptPipeIds_zip_nested hval ps imps hlen
            (fun q hq => himps q (List.mem_cons_of_mem _ hq)) htl hb hregs hne

private theorem buildGenAbsList_subst_dag
    (gfd : GFunDecl) (θ : TySubst)
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hlenAbs : absIds.length = gfd.regions.length)
    (hlenPipe : pipeIds.length = gfd.implicitRegions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    (hnodupAll : (absIds ++ pipeIds ++ mainImpIds).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hnd_fdRegs : (substGFunDecl θ gfd).toSymbolicFunDecl.regions.Nodup)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, SubstInitFinalDag.gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : SubstInitFinalDag.gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hexpNoNest : SubstInitFinalDag.explicitNotNestedInMut gfd = true)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∀ r_tp, tp.implicitRegion = some r_tp →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true →
      ∀ rs ∈ tp.outlivesRegions, rs ∈ gfd.outerRegionsOfImplicit r_tp)
    {A_main : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_pipe M_imp : LLBC.RegionVar → List GAbsProj}
    {impLinks : LLBC.RegionVar → List GInternalLink}
    (houter_links : ∀ r, ((∀ p ∈ gfd.implicitRegions, p.2 ≠ r) ∨ gfd.outerRegionsOfImplicit r = []) → impLinks r = []) :
    let A_in := buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp (fun _ => []) impLinks
    let keptIds := (A_in.filter (fun A => !A.isErased gfd.tyParams θ)).map GRegionAbs.absId
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    let pipeLinks := SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks
    A_in.filterMap (substGRegionAbs? gfd.tyParams θ keptIds) =
      buildDagAbsList fd.regions fd.nestedInnerRegionsDag
        (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds)
        (SubstInitFinalDag.keptPipeIds gfd θ pipeIds)
        fd.outerRegionsOfInnerDag fd.outlives
        (fun ρ => (pipeLinks ρ).flatMap LLBCSharp.InternalLink.pipeVals)
        (fun ρ => SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_pipe ρ ++
          (pipeLinks ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ))
        (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_main M_imp ρ).1 ++
          (pipeLinks ρ).flatMap LLBCSharp.InternalLink.mainVals)
        (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_main M_imp ρ).2 ++
          (pipeLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) (!fd.isPureShrCallee) := by
  intro A_in keptIds fd pipeLinks
  have hnd_regs := (List.nodup_append.mp hnodupRegs).1
  have hnd_imps := (List.nodup_append.mp hnodupRegs).2.1
  have himp_uniq := SubstInitFinal.imp_uniq_of_nodup_regs hnd_id hnone hnd_imps
  have hparamNst : ∀ p ∈ gfd.params, noMutStaticBorrows gfd.tyParams p.2 = true :=
    fun p hp => noMutStaticBorrows_of_gtyDagShapeOk (hparamDag p hp)
  have hretNst : noMutStaticBorrows gfd.tyParams gfd.retTy = true :=
    noMutStaticBorrows_of_gtyDagShapeOk hretDag
  have hkept : keptIds = SubstInitFinalDag.dagAllAbsIds gfd θ absIds pipeIds mainImpIds :=
    keptIds_buildGenAbsList_eq_dagAllAbsIds gfd θ hval hlenAbs hlenPipe hlenImp hnodupRegs
      hnd_id hnone hparamExp hretExp hparamDag hretDag A_main P_pipe M_imp (fun _ => []) impLinks
  have hfd_regs : fd.regions =
      gfd.regions ++ gfd.implicitRegions.flatMap (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions) := by
    rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_regions]
    exact SubstInitFinal.instRegions_eq_append_flat hnd_id hval himp_complete
  have hpure : (!fd.isPureShrCallee) = false := by
    dsimp only [fd]
    rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_isPureShrCallee]; rfl
  have houtl_nil := outlivesChildrenFor_substGFunDecl_eq_nil hval hnd_id hnone himp_complete
    hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt
    hexpNoNest hout htpOut
  have hnest_eq := dagNestedInner_substGFunDecl_eq hval hnd_id hnone himp_complete hnodupRegs hnoImpStatic
    hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt hexpNoNest
  have hnest_not_exp : ∀ ρ ∈ gfd.regions, fd.nestedInnerRegionsDag.contains ρ = false := by
    intro ρ hρ
    rw [Bool.eq_false_iff]
    intro hm
    rw [List.contains_iff_mem, hnest_eq, List.mem_flatMap] at hm
    rcases hm with ⟨⟨tp, r_tp⟩, hm, hsub⟩
    have htp := mem_implicitRegions_unpack hm
    cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty
    · simp only [he, Bool.not_false, ↓reduceIte] at hsub
      exact (hval tp htp.1).2.2.2.2.2.2.2.2.2.2.1 ρ hsub hρ
    · simp [he] at hsub
  have hnest_edges_imp_nil : ∀ {tp r_tp c}, (tp, r_tp) ∈ gfd.implicitRegions →
      c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions →
      fd.nestedInnerRegionsDag.filter (fun r_in => (fd.outerRegionsOfInnerDag r_in).contains c) = [] := by
    intro tp r_tp c hm hc
    have htp := mem_implicitRegions_unpack hm
    have hc_not : c ∉ gfd.regions := (hval tp htp.1).2.2.2.2.2.2.2.2.2.2.1 c hc
    rw [List.filter_eq_nil_iff]
    intro r_in hr_in
    rw [hnest_eq, List.mem_flatMap] at hr_in
    rcases hr_in with ⟨⟨tp', r_tp'⟩, hm', hsub'⟩
    cases he' : (gfd.outerRegionsOfImplicit r_tp').isEmpty
    · simp only [he', Bool.not_false, ↓reduceIte] at hsub'
      have htp' := mem_implicitRegions_unpack hm'
      have hout' := dagOuterRegionsOfInner_substGFunDecl_eq_implicit hval hnd_id hnone hnodupRegs hnoImpStatic
        hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt htp'.1 htp'.2.2 hsub'
      intro hc_in
      rw [List.contains_iff_mem, hout'] at hc_in
      exact hc_not (SubstInitFinal.outerRegionsOfImplicit_subset_regions gfd r_tp' hnone
        ⟨tp', htp'.1, htp'.2.2⟩ hparamExp hretExp hparamNst hretNst c hc_in)
    · simp [he'] at hsub'
  have hlen_kept_imp : (SubstInitFinal.keptImpMainIds gfd θ mainImpIds).length =
      (gfd.implicitRegions.flatMap (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions)).length :=
    SubstInitFinal.length_keptImpMainIds_eq hval (fun tp r hr => by
      simp only [List.mem_filterMap] at hr
      rcases hr with ⟨tp', htp', hopt⟩
      cases hnb : tp'.noBorrows
      · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
        rcases hopt with ⟨_, _, heq⟩; cases heq; exact htp'
      · simp [hnb] at hopt) (by simpa using hlenImp) (fun p hp => (mem_implicitRegions_unpack hp).1)
  have hlen_kept_pipe := length_keptPipeIds_eq hlenPipe hval hnd_id hnone himp_complete
    hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt hexpNoNest
  have hnd_fd_nest : fd.nestedInnerRegionsDag.Nodup :=
    List.Pairwise.filter _ hnd_fdRegs
  have hmain_pairs_exp_lk : ∀ {ρ : LLBC.RegionVar}, ρ ∈ gfd.regions →
      lookupDagAbsId? ((SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).zip fd.regions) ρ =
        ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst := by
    intro ρ hρ
    obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.mp hρ
    rw [SubstInitFinal.flatAbsIds, hfd_regs, List.zip_append hlenAbs]
    have hlk := lookup_zip_eq_some_of_nodup hlenAbs hnd_regs hi hri
    rw [hlk]
    exact lookupDagAbsId?_append_left (by rw [lookupDagAbsId?_eq_find?_map]; exact hlk)
  have hmain_pairs_imp : ∀ {c : LLBC.RegionVar} {id_m : LLBCSharp.AbsId},
      (id_m, c) ∈ (SubstInitFinal.keptImpMainIds gfd θ mainImpIds).zip
        (gfd.implicitRegions.flatMap (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions)) →
      lookupDagAbsId? ((SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).zip fd.regions) c = some id_m := by
    intro c id_m hmem
    rw [SubstInitFinal.flatAbsIds, hfd_regs, List.zip_append hlenAbs]
    have hnd_inst_imp : (gfd.implicitRegions.flatMap (fun p =>
        (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions)).Nodup := by
      have hnd_fd := hnd_fdRegs
      rw [hfd_regs, List.nodup_append] at hnd_fd
      exact hnd_fd.2.1
    have hnone_exp : ∀ p ∈ absIds.zip gfd.regions, p.2 ≠ c := by
      intro p hp heq
      have hp2 : c ∈ gfd.regions := heq ▸ (List.of_mem_zip hp).2
      have hnd_fd := hnd_fdRegs
      rw [hfd_regs, List.nodup_append] at hnd_fd
      exact hnd_fd.2.2 c hp2 c (List.of_mem_zip hmem).2 rfl
    rw [lookupDagAbsId?_append_right hnone_exp, lookupDagAbsId?_eq_find?_map]
    exact SubstInitFinal.find?_impPair_eq_of_nodup hlen_kept_imp hnd_inst_imp hmem
  have hexp_abs :
      ((absIds.zip gfd.regions).map fun (aid, ρ) =>
        ({ absId := aid, regions := [ρ], vals := (A_main ρ).1, projs := (A_main ρ).2,
           waitsOn := [],
           edgeOutIds := ((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
             (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
             ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_in)).map Prod.fst,
           isImplicit := false, isPipe := false : GRegionAbs })).filterMap
        (substGRegionAbs? gfd.tyParams θ (SubstInitFinalDag.dagAllAbsIds gfd θ absIds pipeIds mainImpIds)) =
      gfd.regions.flatMap fun ρ =>
        let mainPairs := (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).zip fd.regions
        let pipePairs := (SubstInitFinalDag.keptPipeIds gfd θ pipeIds).zip fd.nestedInnerRegionsDag
        let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
        let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in =>
          (fd.outerRegionsOfInnerDag r_in).contains ρ)).filterMap fun r_in =>
          (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, ([] : List DataTy))
        let outlEdgesOut := (fd.regions.filter (fun r_long =>
          (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long).contains ρ)).filterMap
          fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, ([] : List DataTy))
        let mainWaitsOutl := (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives ρ).filterMap
          (lookupDagAbsId? mainPairs)
        if fd.nestedInnerRegionsDag.contains ρ then []
        else
          [{ absId := id_main, regions := [ρ],
             vals := (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_main M_imp ρ).1 ++
               (pipeLinks ρ).flatMap LLBCSharp.InternalLink.mainVals,
             projs := (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_main M_imp ρ).2 ++
               (pipeLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ),
             waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
             noPureShr := !fd.isPureShrCallee }] := by
    have hexp_gen : ∀ (xs : List (LLBCSharp.AbsId × LLBC.RegionVar)),
        (∀ p ∈ xs, ∃ i, ∃ hi : i < gfd.regions.length, gfd.regions[i] = p.2 ∧ absIds[i]'(hlenAbs ▸ hi) = p.1) →
        (xs.map fun (aid, ρ) =>
          ({ absId := aid, regions := [ρ], vals := (A_main ρ).1, projs := (A_main ρ).2,
             waitsOn := [],
             edgeOutIds := ((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
               (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
               ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_in)).map Prod.fst,
             isImplicit := false, isPipe := false : GRegionAbs })).filterMap
          (substGRegionAbs? gfd.tyParams θ (SubstInitFinalDag.dagAllAbsIds gfd θ absIds pipeIds mainImpIds)) =
        (xs.map Prod.snd).flatMap fun ρ =>
          let mainPairs := (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).zip fd.regions
          let pipePairs := (SubstInitFinalDag.keptPipeIds gfd θ pipeIds).zip fd.nestedInnerRegionsDag
          let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
          let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in =>
            (fd.outerRegionsOfInnerDag r_in).contains ρ)).filterMap fun r_in =>
            (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, ([] : List DataTy))
          let outlEdgesOut := (fd.regions.filter (fun r_long =>
            (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long).contains ρ)).filterMap
            fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, ([] : List DataTy))
          let mainWaitsOutl := (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives ρ).filterMap
            (lookupDagAbsId? mainPairs)
          if fd.nestedInnerRegionsDag.contains ρ then []
          else
            [{ absId := id_main, regions := [ρ],
               vals := (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_main M_imp ρ).1 ++
                 (pipeLinks ρ).flatMap LLBCSharp.InternalLink.mainVals,
               projs := (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_main M_imp ρ).2 ++
                 (pipeLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ),
               waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
               noPureShr := !fd.isPureShrCallee }] := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons p rest ih =>
        cases p with
        | mk aid ρ =>
          obtain ⟨i, hi, hri, hai⟩ := hxs (aid, ρ) List.mem_cons_self
          have hri' : gfd.regions[i] = ρ := hri
          have hρ : ρ ∈ gfd.regions := hri' ▸ List.getElem_mem hi
          have ih' := ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
          have hmap_r := SubstInitFinal.mapRegion_explicit θ hnone hnodupRegs hρ
          have hfind_none : gfd.tyParams.find? (fun tp =>
              !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [ρ]) = none := by
            cases hf : gfd.tyParams.find? (fun tp =>
                !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [ρ]) with
            | none => rfl
            | some tp =>
              exfalso
              have hsat := SubstInitFinal.find?_sat hf
              simp only [Bool.and_eq_true, beq_iff_eq] at hsat
              exact (hval tp hsat.1).2.2.2.2.2.2.2.2.2.2.1 ρ (by rw [hsat.2.2]; exact List.mem_cons_self) hρ
          have hlk_main : lookupDagAbsId? ((SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).zip fd.regions) ρ = some aid := by
            rw [hmain_pairs_exp_lk hρ, lookup_zip_eq_some_of_nodup hlenAbs hnd_regs hi hri, hai]
          have hedge := explicitAbs_edgeOutTys_eq gfd θ hlenPipe hlenImp hnodupAll hnodupRegs hnoImpStatic
            hval hnd_id hnone himp_complete hparamTvars hretTvars hparamExp hretExp hparamDag hretDag
            hparamAdt hretAdt hexpNoNest (ρ := ρ)
          dsimp only at hedge
          have hpl_nil := lowerPipeLinks_explicit_eq_nil hval impLinks hρ
          have hnest_f := hnest_not_exp ρ hρ
          have hpl_nil' : pipeLinks ρ = [] := hpl_nil
          have houtl_0 : ∀ r_long, outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
              fd.outerRegionsOfInnerDag fd.outlives r_long = [] := houtl_nil
          have hnil_outl : (fd.regions.filter (fun r_long =>
              (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long).contains ρ)) = [] := by
            simp [houtl_0]
          have hwaits_outl_nil : outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
              fd.outerRegionsOfInnerDag fd.outlives ρ = [] := houtl_0 ρ
          simp only [List.map_cons, List.flatMap_cons, List.filterMap_cons, substGRegionAbs?,
            substGRegionAbsWith?, GRegionAbs.isErased, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            hmap_r, List.flatMap_nil, List.append_nil, List.filter_nil, hlk_main, Option.getD_some,
            hnest_f, hwaits_outl_nil, hnil_outl, List.filterMap_nil,
            hpl_nil', hpure, lowerFlatAbsMap, hfind_none]
          rw [ih']
          congr 1
          rw [RegionAbs.mk.injEq]
          refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
          exact hedge
    have hxs_all : ∀ p ∈ absIds.zip gfd.regions,
        ∃ i, ∃ hi : i < gfd.regions.length, gfd.regions[i] = p.2 ∧ absIds[i]'(hlenAbs ▸ hi) = p.1 := by
      intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨i, hi, hzi⟩
      have hi1 : i < absIds.length := (Nat.lt_min.mp (by simpa using hi)).1
      have hi2 : i < gfd.regions.length := (Nat.lt_min.mp (by simpa using hi)).2
      refine ⟨i, hi2, ?_, ?_⟩
      · have := congrArg Prod.snd hzi; simp only [List.getElem_zip] at this; exact this
      · have := congrArg Prod.fst hzi; simp only [List.getElem_zip] at this; exact this
    have hg := hexp_gen (absIds.zip gfd.regions) hxs_all
    rwa [List.map_snd_zip (by omega)] at hg
  have himp_gen : ∀ (ps ms : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
      ps.length = imps.length → ms.length = imps.length →
      (∀ z ∈ (ps.zip ms).zip imps, z ∈ (pipeIds.zip mainImpIds).zip gfd.implicitRegions) →
      (∀ q ∈ imps, q ∈ gfd.implicitRegions) →
      ((imps.map Prod.snd).flatMap fun r_tp =>
        let outers := (gfd.outerRegionsOfImplicit r_tp).filterMap fun ρ =>
          ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst
        let id_main := (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
        if outers.isEmpty then
          [({ absId := id_main, regions := [r_tp],
              vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
              projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
              waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false : GRegionAbs })]
        else
          let id_pipe := (((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
          [({ absId := id_pipe, regions := [r_tp],
              vals := (impLinks r_tp).flatMap GInternalLink.pipeVals,
              projs := P_pipe r_tp ++ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp),
              waitsOn := outers, edgeOutIds := [id_main], isImplicit := true, isPipe := true : GRegionAbs }),
           ({ absId := id_main, regions := [r_tp],
              vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
              projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
              waitsOn := [id_pipe], edgeOutIds := [], isImplicit := true, isPipe := false : GRegionAbs })]).filterMap
        (substGRegionAbs? gfd.tyParams θ (SubstInitFinalDag.dagAllAbsIds gfd θ absIds pipeIds mainImpIds)) =
      (imps.flatMap fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions).flatMap fun ρ =>
        let mainPairs := (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).zip fd.regions
        let pipePairs := (SubstInitFinalDag.keptPipeIds gfd θ pipeIds).zip fd.nestedInnerRegionsDag
        let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
        let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in =>
          (fd.outerRegionsOfInnerDag r_in).contains ρ)).filterMap fun r_in =>
          (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, ([] : List DataTy))
        let outlEdgesOut := (fd.regions.filter (fun r_long =>
          (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long).contains ρ)).filterMap
          fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, ([] : List DataTy))
        let mainWaitsOutl := (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives ρ).filterMap
          (lookupDagAbsId? mainPairs)
        if fd.nestedInnerRegionsDag.contains ρ then
          let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
          let pipeWaits := ((fd.outerRegionsOfInnerDag ρ).filter (fun ρ' => fd.regions.contains ρ')).filterMap
            (lookupDagAbsId? mainPairs)
          [ { absId := id_pipe, regions := [ρ],
              vals := (pipeLinks ρ).flatMap LLBCSharp.InternalLink.pipeVals,
              projs := SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_pipe ρ ++
                (pipeLinks ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ),
              waitsOn := pipeWaits, edgeOutTys := [(id_main, [])],
              noPureShr := !fd.isPureShrCallee },
            { absId := id_main, regions := [ρ],
              vals := (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_main M_imp ρ).1 ++
                (pipeLinks ρ).flatMap LLBCSharp.InternalLink.mainVals,
              projs := (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_main M_imp ρ).2 ++
                (pipeLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ),
              waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
              noPureShr := !fd.isPureShrCallee } ]
        else
          [{ absId := id_main, regions := [ρ],
             vals := (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_main M_imp ρ).1 ++
               (pipeLinks ρ).flatMap LLBCSharp.InternalLink.mainVals,
             projs := (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_main M_imp ρ).2 ++
               (pipeLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ),
             waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
             noPureShr := !fd.isPureShrCallee }] := by
    intro ps ms imps hp hm hsub_zip himps
    induction ps generalizing ms imps with
    | nil => cases imps with | nil => rfl | cons _ _ => simp at hp
    | cons id_p ps ih =>
      cases ms with
      | nil => cases imps <;> simp at hp hm
      | cons id_m ms =>
        cases imps with
        | nil => simp at hp
        | cons p imps =>
          cases p with
          | mk tp r_tp =>
            simp only [List.length_cons, Nat.succ.injEq] at hp hm
            have ih' := ih ms imps hp hm
              (fun q hq => hsub_zip q (List.mem_cons_of_mem _ hq))
              (fun q hq => himps q (List.mem_cons_of_mem _ hq))
            have hmem_zip := hsub_zip ((id_p, id_m), (tp, r_tp)) List.mem_cons_self
            have himp_mem : (tp, r_tp) ∈ gfd.implicitRegions := himps (tp, r_tp) List.mem_cons_self
            have htp := mem_implicitRegions_unpack himp_mem
            have hmap_r : mapRegion gfd.tyParams θ r_tp = (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions :=
              SubstInitFinal.mapRegion_implicit θ hnd_id himp_uniq htp.1 htp.2.2
            have hboth := mem_zip_imp_of_mem_zip3 hmem_zip
            have hlk_main : (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0 = id_m := by
              rw [SubstInitFinal.find?_impPair_eq_of_nodup (by simp [hlenImp]) hnd_imps (mem_zip_map_snd hboth.2)]; rfl
            have hlk_pipe : (((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0 = id_p := by
              rw [SubstInitFinal.find?_impPair_eq_of_nodup (by simp [hlenPipe]) hnd_imps (mem_zip_map_snd hboth.1)]; rfl
            have houters_empty :
                ((gfd.outerRegionsOfImplicit r_tp).filterMap fun ρ =>
                  ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst).isEmpty =
                (gfd.outerRegionsOfImplicit r_tp).isEmpty := by
              cases h0 : gfd.outerRegionsOfImplicit r_tp with
              | nil => rfl
              | cons ρ _ =>
                have hρ := SubstInitFinal.outerRegionsOfImplicit_subset_regions gfd r_tp hnone
                  ⟨tp, htp.1, htp.2.2⟩ hparamExp hretExp hparamNst hretNst ρ
                  (by rw [h0]; exact List.mem_cons_self)
                obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.mp hρ
                simp [lookup_zip_eq_some_of_nodup hlenAbs hnd_regs hi hri]
            have hval_tp := hval tp htp.1
            rcases SubstInitFinal.allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
                hval_tp.2.2.1 with ⟨hb, hnil⟩ | ⟨c, hb, hregs_c⟩
            · simp only [List.map_cons, List.flatMap_cons, List.filterMap_append, houters_empty,
                hlk_main, hlk_pipe, hnil, List.nil_append]
              rw [ih']
              cases (gfd.outerRegionsOfImplicit r_tp).isEmpty <;>
                simp [substGRegionAbs?, substGRegionAbsWith?, GRegionAbs.isErased, hmap_r, hnil]
            · have hc_mem : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
                rw [hregs_c]; exact List.mem_cons_self
              have hlk_m_c : lookupDagAbsId? ((SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).zip fd.regions) c = some id_m :=
                hmain_pairs_imp (mem_keptImpMainIds_zip_inst hval mainImpIds gfd.implicitRegions
                  hlenImp (fun _ h => h) hboth.2 hb hregs_c)
              have hfind_c := SubstInitFinal.find?_allRegions_eq hval hnd_id htp.1 htp.2.1 hregs_c
              have hpl_c := lowerPipeLinks_implicit_eq hval hnd_id impLinks htp.1 htp.2.1 htp.2.2 hregs_c
              have houter_c := dagOuterRegionsOfInner_substGFunDecl_eq_implicit hval hnd_id hnone
                hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt
                htp.1 htp.2.2 hc_mem
              have hnest_c := hnest_edges_imp_nil himp_mem hc_mem
              have hsub_id_m : (SubstInitFinalDag.dagAllAbsIds gfd θ absIds pipeIds mainImpIds).contains id_m = true := by
                rw [List.contains_iff_mem, mem_dagAllAbsIds_iff]
                exact .inr ⟨id_p, id_m, tp, r_tp, hmem_zip, hb, .inl rfl⟩
              have houters_filt :
                  (((gfd.outerRegionsOfImplicit r_tp).filterMap fun ρ =>
                    ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst).filter
                    (SubstInitFinalDag.dagAllAbsIds gfd θ absIds pipeIds mainImpIds |>.contains)) =
                  ((gfd.outerRegionsOfImplicit r_tp).filterMap fun ρ =>
                    ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst) := by
                rw [List.filter_eq_self]
                intro aid haid
                simp only [List.mem_filterMap, Option.map_eq_some_iff] at haid
                rcases haid with ⟨ρ, _, p, hp_f, rfl⟩
                have ha_in : p.1 ∈ absIds := (List.of_mem_zip (SubstInitFinal.find?_sat hp_f).1).1
                rw [List.contains_iff_mem, mem_dagAllAbsIds_iff]; exact .inl ha_in
              have hpipe_waits :
                  ((fd.outerRegionsOfInnerDag c).filter (fun ρ' => fd.regions.contains ρ')).filterMap
                    (lookupDagAbsId? ((SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).zip fd.regions)) =
                  (gfd.outerRegionsOfImplicit r_tp).filterMap fun ρ =>
                    ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst := by
                rw [houter_c]
                have hfilt : (gfd.outerRegionsOfImplicit r_tp).filter (fun ρ' => fd.regions.contains ρ') =
                    gfd.outerRegionsOfImplicit r_tp := by
                  rw [List.filter_eq_self]
                  intro ρ hρ
                  rw [List.contains_iff_mem, hfd_regs]
                  exact List.mem_append_left _ (SubstInitFinal.outerRegionsOfImplicit_subset_regions
                    gfd r_tp hnone ⟨tp, htp.1, htp.2.2⟩ hparamExp hretExp hparamNst hretNst ρ hρ)
                rw [hfilt]
                have hwaits_gen : ∀ xs : List LLBC.RegionVar, (∀ ρ ∈ xs, ρ ∈ gfd.regions) →
                    xs.filterMap (lookupDagAbsId? ((SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).zip fd.regions)) =
                    xs.filterMap (fun ρ => ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst) := by
                  intro xs hxs
                  induction xs with
                  | nil => rfl
                  | cons ρ rest ihr =>
                    have hρ := hxs ρ List.mem_cons_self
                    rw [List.filterMap_cons, List.filterMap_cons, hmain_pairs_exp_lk hρ,
                      ihr (fun q hq => hxs q (List.mem_cons_of_mem _ hq))]
                exact hwaits_gen (gfd.outerRegionsOfImplicit r_tp) (fun ρ hρ =>
                  SubstInitFinal.outerRegionsOfImplicit_subset_regions gfd r_tp hnone
                    ⟨tp, htp.1, htp.2.2⟩ hparamExp hretExp hparamNst hretNst ρ hρ)
              cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty
              · have hne : (gfd.outerRegionsOfImplicit r_tp).isEmpty = false := he
                have hnest_t : fd.nestedInnerRegionsDag.contains c = true := by
                  rw [List.contains_iff_mem, hnest_eq, List.mem_flatMap]
                  exact ⟨(tp, r_tp), himp_mem, by simp [he, hc_mem]⟩
                have hlk_p_c : lookupDagAbsId? ((SubstInitFinalDag.keptPipeIds gfd θ pipeIds).zip
                    fd.nestedInnerRegionsDag) c = some id_p := by
                  rw [lookupDagAbsId?_eq_find?_map]
                  refine SubstInitFinal.find?_impPair_eq_of_nodup hlen_kept_pipe hnd_fd_nest ?_
                  rw [hnest_eq]
                  exact mem_keptPipeIds_zip_nested hval pipeIds gfd.implicitRegions
                    hlenPipe (fun _ h => h) hboth.1 hb hregs_c hne
                have hsub_id_p : (SubstInitFinalDag.dagAllAbsIds gfd θ absIds pipeIds mainImpIds).contains id_p = true := by
                  rw [List.contains_iff_mem, mem_dagAllAbsIds_iff]
                  exact .inr ⟨id_p, id_m, tp, r_tp, hmem_zip, hb, .inr ⟨by simp [hne], rfl⟩⟩
                have houters_ne : ((gfd.outerRegionsOfImplicit r_tp).filterMap fun ρ =>
                    ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst).isEmpty = false := by
                  rw [houters_empty]; exact he
                have houtl_0 : ∀ r_long, outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
                    fd.outerRegionsOfInnerDag fd.outlives r_long = [] := houtl_nil
                have hnil_outl : (fd.regions.filter (fun r_long =>
                    (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long).contains c)) = [] := by
                  simp [houtl_0]
                have hwaits_outl_nil : outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
                    fd.outerRegionsOfInnerDag fd.outlives c = [] := houtl_0 c
                have hpv := flatMap_pipeVals_substGVal θ (impLinks r_tp)
                have hmv := flatMap_mainVals_substGVal θ (impLinks r_tp)
                dsimp only [substGVal] at hpv hmv
                simp only [List.map_cons, List.flatMap_cons, houters_ne, Bool.false_eq_true, ↓reduceIte,
                  hlk_main, hlk_pipe]
                rw [List.filterMap_append, ih']
                simp only [List.filterMap_cons, List.filterMap_nil, List.flatMap_cons, List.flatMap_nil,
                  substGRegionAbs?, substGRegionAbsWith?,
                  GRegionAbs.isErased, hmap_r, hregs_c, List.isEmpty_cons, Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte, List.filter_cons,
                  hsub_id_m, hsub_id_p, List.filter_nil, List.map_nil, houters_filt, hnest_t,
                  hlk_p_c, hlk_m_c, Option.getD_some, hpipe_waits, hwaits_outl_nil, hnil_outl,
                  hnest_c, hpure, hpl_c, lowerFlatAbsMap, hfind_c, htp.2.2,
                  SubstInitFinalDag.lowerDagPipeMap, List.append_nil, pipeLinks,
                  hpv, hmv,
                  flatMap_pipeProjs_substGAbsProj? (hmap_r.trans hregs_c),
                  flatMap_mainProjs_substGAbsProj? (hmap_r.trans hregs_c),
                  List.filterMap_append, List.nil_append, List.cons_append]
                rfl
              · have hnest_f : fd.nestedInnerRegionsDag.contains c = false := by
                  rw [Bool.eq_false_iff]; intro hm
                  rw [List.contains_iff_mem, hnest_eq, List.mem_flatMap] at hm
                  rcases hm with ⟨⟨tp', r_tp'⟩, hm', hsub'⟩
                  have htp' := mem_implicitRegions_unpack hm'
                  by_cases hid : tp'.id = tp.id
                  · have heq_tp : tp' = tp := nodup_id_eq hnd_id htp'.1 htp.1 hid
                    subst heq_tp
                    have heq_r : r_tp' = r_tp := Option.some.inj (htp'.2.2.symm.trans htp.2.2)
                    subst heq_r
                    simp [he] at hsub'
                  · cases he' : (gfd.outerRegionsOfImplicit r_tp').isEmpty
                    · simp only [he', Bool.not_false, ↓reduceIte] at hsub'
                      exact hval_tp.2.2.2.2.2.2.2.2.2.2.2.1 tp' htp'.1 hid c hc_mem hsub'
                    · simp [he'] at hsub'
                have hlinks_nil : impLinks r_tp = [] := houter_links r_tp (.inr (List.isEmpty_iff.mp he))
                have houters_nil : (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
                    ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst) = [] := by
                  rw [← List.isEmpty_iff, houters_empty]; exact he
                have houtl_0 : ∀ r_long, outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
                    fd.outerRegionsOfInnerDag fd.outlives r_long = [] := houtl_nil
                have hnil_outl : (fd.regions.filter (fun r_long =>
                    (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long).contains c)) = [] := by
                  simp [houtl_0]
                have hwaits_outl_nil : outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
                    fd.outerRegionsOfInnerDag fd.outlives c = [] := houtl_0 c
                simp only [List.map_cons, List.flatMap_cons, houters_nil, List.isEmpty_nil, ↓reduceIte,
                  hlk_main]
                rw [List.filterMap_append, ih']
                simp only [List.filterMap_cons, List.filterMap_nil, List.flatMap_cons,
                  substGRegionAbs?, substGRegionAbsWith?,
                  GRegionAbs.isErased, hmap_r, hregs_c, List.isEmpty_cons, Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil,
                  hnest_f, hlk_m_c, Option.getD_some, hwaits_outl_nil, hnil_outl,
                  hnest_c, hpure, hpl_c, hlinks_nil, lowerFlatAbsMap, hfind_c, htp.2.2, List.flatMap_nil,
                  List.append_nil, pipeLinks, List.nil_append, List.cons_append]
  rw [hkept]
  have himp_abs := himp_gen pipeIds mainImpIds gfd.implicitRegions hlenPipe hlenImp (fun _ h => h) (fun _ h => h)
  dsimp only [A_in, buildGenAbsList, buildDagAbsList] at hexp_abs himp_abs ⊢
  rw [List.filterMap_append, hexp_abs]
  simp only [List.nil_append]
  rw [himp_abs, hfd_regs, List.flatMap_append, List.flatMap_assoc]
  congr 1
  have hcongr : ∀ (xs : List LLBC.RegionVar), (∀ ρ ∈ xs, fd.nestedInnerRegionsDag.contains ρ = false) →
      (xs.flatMap fun ρ =>
        let mainPairs := (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).zip
          (gfd.regions ++ gfd.implicitRegions.flatMap fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions)
        let pipePairs := (SubstInitFinalDag.keptPipeIds gfd θ pipeIds).zip fd.nestedInnerRegionsDag
        let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
        let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in =>
          (fd.outerRegionsOfInnerDag r_in).contains ρ)).filterMap fun r_in =>
          (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, ([] : List DataTy))
        let outlEdgesOut := ((gfd.regions ++ gfd.implicitRegions.flatMap fun p =>
            (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions).filter (fun r_long =>
          (outlivesChildrenFor (gfd.regions ++ gfd.implicitRegions.flatMap fun p =>
              (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions)
            fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long).contains ρ)).filterMap
          fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, ([] : List DataTy))
        let mainWaitsOutl := (outlivesChildrenFor (gfd.regions ++ gfd.implicitRegions.flatMap fun p =>
            (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions)
          fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives ρ).filterMap (lookupDagAbsId? mainPairs)
        if fd.nestedInnerRegionsDag.contains ρ then ([] : List LLBCSharp.RegionAbs)
        else
          [{ absId := id_main, regions := [ρ],
             vals := (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_main M_imp ρ).1 ++
               (pipeLinks ρ).flatMap LLBCSharp.InternalLink.mainVals,
             projs := (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_main M_imp ρ).2 ++
               (pipeLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ),
             waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
             noPureShr := !fd.isPureShrCallee : LLBCSharp.RegionAbs }]) =
      (xs.flatMap fun ρ =>
        let mainPairs := (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).zip
          (gfd.regions ++ gfd.implicitRegions.flatMap fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions)
        let pipePairs := (SubstInitFinalDag.keptPipeIds gfd θ pipeIds).zip fd.nestedInnerRegionsDag
        let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
        let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in =>
          (fd.outerRegionsOfInnerDag r_in).contains ρ)).filterMap fun r_in =>
          (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, ([] : List DataTy))
        let outlEdgesOut := ((gfd.regions ++ gfd.implicitRegions.flatMap fun p =>
            (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions).filter (fun r_long =>
          (outlivesChildrenFor (gfd.regions ++ gfd.implicitRegions.flatMap fun p =>
              (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions)
            fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long).contains ρ)).filterMap
          fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, ([] : List DataTy))
        let mainWaitsOutl := (outlivesChildrenFor (gfd.regions ++ gfd.implicitRegions.flatMap fun p =>
            (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions)
          fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives ρ).filterMap (lookupDagAbsId? mainPairs)
        if fd.nestedInnerRegionsDag.contains ρ then
          let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
          let pipeWaits := ((fd.outerRegionsOfInnerDag ρ).filter (fun ρ' =>
            (gfd.regions ++ gfd.implicitRegions.flatMap fun p =>
              (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions).contains ρ')).filterMap (lookupDagAbsId? mainPairs)
          [ { absId := id_pipe, regions := [ρ],
              vals := (pipeLinks ρ).flatMap LLBCSharp.InternalLink.pipeVals,
              projs := SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_pipe ρ ++
                (pipeLinks ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ),
              waitsOn := pipeWaits, edgeOutTys := [(id_main, [])], noPureShr := !fd.isPureShrCallee },
            { absId := id_main, regions := [ρ],
              vals := (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_main M_imp ρ).1 ++
                (pipeLinks ρ).flatMap LLBCSharp.InternalLink.mainVals,
              projs := (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_main M_imp ρ).2 ++
                (pipeLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ),
              waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
              noPureShr := !fd.isPureShrCallee } ]
        else
          [{ absId := id_main, regions := [ρ],
             vals := (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_main M_imp ρ).1 ++
               (pipeLinks ρ).flatMap LLBCSharp.InternalLink.mainVals,
             projs := (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_main M_imp ρ).2 ++
               (pipeLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ),
             waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
             noPureShr := !fd.isPureShrCallee : LLBCSharp.RegionAbs }]) := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons ρ rest ih =>
      simp only [List.flatMap_cons, hxs ρ List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
        ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq))]
  exact hcongr gfd.regions hnest_not_exp

end DagAbsListLowering

/-! ## Section 4: Top-Level Stage 2b DAG Substitution (`initSymGen_subst_dag`, `finalSymGen_subst_dag`) & `SubstTop` Helpers -/

section DagTopLowering

/-- Extract `pipeIds` from an `InitSymGen` derivation. -/
def SubstInitFinalDag.initPipeIdsOf {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {paramVals : List GVal} {Ω₀ : GState} :
    InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀ → List LLBCSharp.AbsId
  | .mk (pipeIds := pids) .. => pids

/-- Extract `pipeIds` from a `FinalSymGen` derivation. -/
def SubstInitFinalDag.finalPipeIdsOf {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ Ω' Ω₁ : GState} :
    FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ → List LLBCSharp.AbsId
  | .mk (pipeIds := pids) .. => pids

/-- Extract `impLinks` from a `FinalSymGen` derivation. -/
def SubstInitFinalDag.finalImpLinksOf {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ Ω' Ω₁ : GState} :
    FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ →
      (LLBC.RegionVar → List GInternalLink)
  | .mk (impLinks := ls) .. => ls

private theorem hasSelfNestedMutDagTys_eq_hasSelfNestedMut (fd : LLBCSharp.FunDecl) :
    LLBCSharp.hasSelfNestedMutDagTys (fd.params.map Prod.snd) fd.retTy =
      LLBCSharp.hasSelfNestedMut fd.params fd.retTy := by
  simp only [LLBCSharp.hasSelfNestedMutDagTys, LLBCSharp.hasSelfNestedMut, List.any_map]
  rfl

private theorem absId_map_filterMap_substGRegionAbs?
    (tps : List TyParamDecl) (θ : TySubst) (keptIds : List LLBCSharp.AbsId) :
    ∀ (xs : List GRegionAbs),
      (xs.filterMap (substGRegionAbs? tps θ keptIds)).map LLBCSharp.RegionAbs.absId =
        (xs.filter (fun A => !A.isErased tps θ)).map GRegionAbs.absId
  | [] => rfl
  | A :: xs => by
    have ih := absId_map_filterMap_substGRegionAbs? tps θ keptIds xs
    cases he : A.isErased tps θ
    · have hs : substGRegionAbs? tps θ keptIds A = some
          { absId := A.absId
            regions := A.regions.flatMap (mapRegion tps θ)
            vals := A.vals.map (substGValWith false (fun _ => 0) θ)
            projs := A.projs.filterMap (substGAbsProj? tps θ)
            waitsOn := A.waitsOn.filter (keptIds.contains ·)
            edgeOutTys := (A.edgeOutIds.filter (keptIds.contains ·)).map (·, [])
            noPureShr := A.noPureShr } := by
        simp [substGRegionAbs?, substGRegionAbsWith?, he]
      simp [hs, he, ih]
    · simp [substGRegionAbs?, substGRegionAbsWith?, he, ih]

private theorem mem_keptPipeIds_zip_nested_inv
    {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubst gfd.tyParams gfd.regions θ) :
    ∀ (ps : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
      ps.length = imps.length → (∀ q ∈ imps, q ∈ gfd.implicitRegions) →
      ∀ {id_p c},
        (id_p, c) ∈ (((ps.zip imps).filter (fun (_, (tp, r_tp)) =>
          (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows &&
          !(gfd.outerRegionsOfImplicit r_tp).isEmpty)).map Prod.fst).zip
          (imps.flatMap fun (tp, r_tp) =>
            if !(gfd.outerRegionsOfImplicit r_tp).isEmpty then
              (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions else []) →
        ∃ tp r_tp, (id_p, (tp, r_tp)) ∈ ps.zip imps ∧
          (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true ∧
          (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [c] ∧
          (gfd.outerRegionsOfImplicit r_tp).isEmpty = false
  | [], [], _, _, _, _, hmem => by cases hmem
  | id_p' :: ps, ⟨tp', r_tp'⟩ :: imps, hlen, himps, id_p, c, hmem => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have htp' := mem_implicitRegions_unpack (himps (tp', r_tp') List.mem_cons_self)
    have hval' := hval tp' htp'.1
    rcases SubstInitFinal.allRegions_len_le_one_cases hval'.2.2.2.2.1 hval'.2.1
        hval'.2.2.1 with ⟨hb', hnil'⟩ | ⟨c', hb', hregs'⟩
    · simp only [List.zip_cons_cons, List.filter_cons, hb', Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, List.flatMap_cons, hnil'] at hmem
      have hmem' : (id_p, c) ∈ (((ps.zip imps).filter (fun (_, (tp, r_tp)) =>
          (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows &&
          !(gfd.outerRegionsOfImplicit r_tp).isEmpty)).map Prod.fst).zip
          (imps.flatMap fun (tp, r_tp) =>
            if !(gfd.outerRegionsOfImplicit r_tp).isEmpty then
              (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions else []) := by
        cases hne' : (gfd.outerRegionsOfImplicit r_tp').isEmpty <;>
          simp only [hne', Bool.not_false, Bool.not_true, ↓reduceIte, List.nil_append] at hmem
        · exact hmem
        · exact hmem
      obtain ⟨tp, r_tp, hz, hb, hr, hne⟩ := mem_keptPipeIds_zip_nested_inv hval ps imps hlen
        (fun q hq => himps q (List.mem_cons_of_mem _ hq)) hmem'
      exact ⟨tp, r_tp, List.mem_cons_of_mem _ hz, hb, hr, hne⟩
    · cases he' : (gfd.outerRegionsOfImplicit r_tp').isEmpty
      · simp only [List.zip_cons_cons, List.filter_cons, hb', he', Bool.not_false, Bool.and_true,
          ↓reduceIte, List.map_cons, List.flatMap_cons, hregs', List.cons_append, List.nil_append,
          List.mem_cons] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | htl
        · exact ⟨tp', r_tp', List.mem_cons_self, hb', hregs', he'⟩
        · obtain ⟨tp, r_tp, hz, hb, hr, hne⟩ := mem_keptPipeIds_zip_nested_inv hval ps imps hlen
            (fun q hq => himps q (List.mem_cons_of_mem _ hq)) htl
          exact ⟨tp, r_tp, List.mem_cons_of_mem _ hz, hb, hr, hne⟩
      · simp only [List.zip_cons_cons, List.filter_cons, hb', he', Bool.not_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.nil_append] at hmem
        obtain ⟨tp, r_tp, hz, hb, hr, hne⟩ := mem_keptPipeIds_zip_nested_inv hval ps imps hlen
          (fun q hq => himps q (List.mem_cons_of_mem _ hq)) hmem
        exact ⟨tp, r_tp, List.mem_cons_of_mem _ hz, hb, hr, hne⟩

private theorem eraseTyData_giveBackLLBCTy?_eq (R : List LLBC.RegionVar) :
    ∀ {τ : LLBC.Ty} {t : LLBC.Ty},
      SubstInitFinal.giveBackLLBCTy? R τ = some t →
      LLBCSharp.giveBackDataTy? R (LLBCSharp.toSymbolicTy τ) =
        some (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy t))
  | .bool, _, h | .int, _, h | .unit, _, h | .rawPtr _, _, h
  | .unsafeCell _, _, h | .ref _ _, _, h | .sum _ _, _, h | .adt _, _, h => by
    simp [SubstInitFinal.giveBackLLBCTy?] at h
  | .refMut ρ τ_in, t, h => by
    dsimp only [SubstInitFinal.giveBackLLBCTy?] at h
    by_cases hR : R.contains ρ = true
    · simp only [hR, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, List.contains_iff_mem.mp hR]
    · have hRf : R.contains ρ = false := Bool.eq_false_iff.mpr hR
      have hnmem : ρ ∉ R := fun hm => hR (List.contains_iff_mem.mpr hm)
      simp only [hRf, Bool.false_eq_true, ↓reduceIte] at h
      simpa [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, hnmem] using
        eraseTyData_giveBackLLBCTy?_eq R h
  | .pair τ₀ τ₁, t, h => by
    dsimp only [SubstInitFinal.giveBackLLBCTy?] at h
    by_cases h₀ : τ₀.hasBorrows = false <;> by_cases h₁ : τ₁.hasBorrows = false
    · simp [h₀, h₁] at h
    · have hgb₀ : LLBCSharp.giveBackDataTy? R (LLBCSharp.toSymbolicTy τ₀) = none :=
        LLBCSharp.giveBackDataTy?_eq_none_of_hasBorrows_false R
          (by rw [toSymbolicTy_hasBorrows]; exact h₀)
      simp only [h₀, h₁, Bool.not_false, Bool.not_true, ↓reduceIte] at h
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, hgb₀,
        LLBCSharp.combinePairBackTy]
      rw [eraseTyData_giveBackLLBCTy?_eq R h]
    · have hgb₁ : LLBCSharp.giveBackDataTy? R (LLBCSharp.toSymbolicTy τ₁) = none :=
        LLBCSharp.giveBackDataTy?_eq_none_of_hasBorrows_false R
          (by rw [toSymbolicTy_hasBorrows]; exact h₁)
      simp only [h₀, h₁, Bool.not_false, Bool.not_true, ↓reduceIte] at h
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, hgb₁,
        LLBCSharp.combinePairBackTy]
      rw [eraseTyData_giveBackLLBCTy?_eq R h]
    · simp only [h₀, h₁, Bool.and_self] at h
      cases hs₀ : SubstInitFinal.giveBackLLBCTy? R τ₀ <;>
        cases hs₁ : SubstInitFinal.giveBackLLBCTy? R τ₁ <;>
        simp only [hs₀, hs₁] at h
      · cases h
      · cases h
      · cases h
      · cases h
        simp [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, LLBCSharp.combinePairBackTy,
          eraseTyData_giveBackLLBCTy?_eq R hs₀, eraseTyData_giveBackLLBCTy?_eq R hs₁]

theorem SubstInitFinalDag.dataTy_substGInternalLink_of_gLinkLLBCTy?
    {θ : TySubst} {c : LLBC.RegionVar} {l : GInternalLink} {t : LLBC.Ty}
    (h : SubstInitFinal.gLinkLLBCTy? θ c l = some t) :
    (SubstInitFinal.substGInternalLink θ l).dataTy c =
      some (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy t)) := by
  cases l with
  | mutLoan ℓ τ =>
    simp only [SubstInitFinal.gLinkLLBCTy?, Option.some.injEq] at h
    subst h; rfl
  | symProj σ τ =>
    simp only [SubstInitFinal.gLinkLLBCTy?] at h
    exact eraseTyData_giveBackLLBCTy?_eq [c] h

private theorem hasMutBorrows_true_of_collectNestedOuterRegionsDag_ne_nil (c : LLBC.RegionVar)
    {τ : LLBCSharp.Ty} (h : τ.collectNestedOuterRegionsDag c ≠ []) :
    τ.hasMutBorrows = true := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ =>
    simp [LLBCSharp.Ty.collectNestedOuterRegionsDag] at h
  | refMut _ _ => rfl
  | ref _ τ ih | unsafeCell τ ih =>
    exact ih h
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.collectNestedOuterRegionsDag, ne_eq,
      SubstInitFinal.eraseDups_eq_nil_iff, List.append_eq_nil_iff, not_and] at h
    by_cases h0 : τ₀.collectNestedOuterRegionsDag c = []
    · dsimp only [LLBCSharp.Ty.hasMutBorrows]
      rw [Bool.or_eq_true]; exact .inr (ih₁ (h h0))
    · dsimp only [LLBCSharp.Ty.hasMutBorrows]
      rw [Bool.or_eq_true]; exact .inl (ih₀ h0)

private theorem state_abs_bindVars_nil (ps : List (LLBC.Var × LLBCSharp.Val))
    (Ω : LLBCSharp.State) (h : Ω.abs = []) : (Ω.bindVars ps).abs = [] := by
  induction ps generalizing Ω with
  | nil => exact h
  | cons _ _ ih => exact ih _ h

private theorem taintAllNoPureShr_initSymState
    (fd : LLBCSharp.FunDecl) (pvs : List LLBCSharp.Val)
    (A_in : List LLBCSharp.RegionAbs) (b : Bool) :
    taintAllNoPureShr b (fd.initSymState pvs A_in) =
      fd.initSymState pvs (A_in.map (taintAbsNoPureShr b)) := by
  cases b
  · have hm : taintAbsNoPureShr false = id := funext fun A => by cases A; simp [taintAbsNoPureShr]
    rw [hm, List.map_id]; rfl
  · simp only [LLBCSharp.FunDecl.initSymState, LLBCSharp.State.pushAbsList,
      taintAllNoPureShr_true]
    have hbase : ((((LLBCSharp.State.empty.bindVars ((fd.params.map Prod.fst).zip pvs)).bindBotVars
        fd.locals).set (.var fd.retVar) (.bot fd.retTy))).abs = [] :=
      LLBCSharp.State.abs_bindBotVars _ _ |>.trans (state_abs_bindVars_nil _ _ rfl)
    congr 1
    simp only [hbase, List.nil_append]

private theorem staticId_not_mem_flatAbsIds_keptPipeIds {gfd : GFunDecl} {θ : TySubst}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId} {staticId : LLBCSharp.AbsId}
    (hdisj : staticId ∉ absIds ++ pipeIds ++ mainImpIds) :
    staticId ∉ SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds ++
      SubstInitFinalDag.keptPipeIds gfd θ pipeIds := by
  intro hm
  rcases List.mem_append.mp hm with hf | hp
  · exact SubstInitFinal.staticId_not_mem_flatAbsIds hdisj hf
  · simp only [SubstInitFinalDag.keptPipeIds, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨⟨a, _⟩, ⟨hz, _⟩, rfl⟩
    exact hdisj (List.mem_append_left _ (List.mem_append_right _ (List.of_mem_zip hz).1))

/-- Lower an `InitSymGen` derivation under `ValidTySubst` into concrete Stage 2b DAG `LLBCSharp.InitSymDag.mk`. -/
theorem initSymGen_subst_dag
    (gfd : GFunDecl) (θ : TySubst)
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, SubstInitFinalDag.gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : SubstInitFinalDag.gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hexpNoNest : SubstInitFinalDag.explicitNotNestedInMut gfd = true)
    (htvarSym : ∀ p ∈ gfd.params, SubstInitFinalDag.tvarSymProjOk gfd.tyParams θ p.2 = true)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∀ r_tp, tp.implicitRegion = some r_tp →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true →
      ∀ rs ∈ tp.outlivesRegions, rs ∈ gfd.outerRegionsOfImplicit r_tp)
    (hdag : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
      ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hwsDag : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
      LLBCSharp.wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = true) :
    LLBCSharp.InitSymDag (substGFunDecl θ gfd).toSymbolicFunDecl
      (SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit))
      (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext)
      (paramVals.map (substGVal θ))
      (taintAllNoPureShr
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
        (substGState gfd.tyParams θ Ω₀)) := by
  cases hinit with
  | @mk pipeIds mainImpIds A_out P_out M_out A_in staticId
      hlenAbs hlenPipe hlenImp hnodupAll hnodupVars hnodupRegs
      hext hparams hdisjExtParams hdisjExtParamsSym hA_in hΩ
      hstaticDisj hnoStaticReg hnoImpStatic _ hparamShape =>
  change LLBCSharp.InitSymDag _ (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds) _ _ _
  have hnd_regs := (List.nodup_append.mp hnodupRegs).1
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  have hnoStaticReg_c : fd.regions.contains LLBCSharp.staticRegion = false := by
    dsimp only [fd]
    rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_regions]
    exact SubstInitFinal.instRegions_contains_staticRegion_false θ hnoStaticReg
  have hdag_unf : ¬ (LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] ∧
      fd.outlives = []) := hdag
  have hwsUnf := LLBCSharp.wellShapedDagSig_unfold_ne hdag_unf hwsDag
  have hnd_fdRegs : fd.regions.Nodup := hwsUnf.1
  have hself : LLBCSharp.hasSelfNestedMut fd.params fd.retTy = false := by
    rw [← hasSelfNestedMutDagTys_eq_hasSelfNestedMut]; exact hwsUnf.2.1
  have hlenAbs' : (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).length = fd.regions.length := by
    dsimp only [fd]
    rw [SubstInitFinal.flatAbsIds, List.length_append, hlenAbs,
      SubstInitFinal.toSymbolicFunDecl_substGFunDecl_regions,
      SubstInitFinal.instRegions_eq_append_flat hnd_id hval himp_complete, List.length_append]
    congr 1
    exact SubstInitFinal.length_keptImpMainIds_eq hval (fun tp r hr => by
      simp only [List.mem_filterMap] at hr
      rcases hr with ⟨tp', htp', hopt⟩
      cases hnb : tp'.noBorrows
      · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
        rcases hopt with ⟨_, _, heq⟩; cases heq; exact htp'
      · simp [hnb] at hopt) (by simpa using hlenImp) (fun p hp => (mem_implicitRegions_unpack hp).1)
  have hlenPipe' : (SubstInitFinalDag.keptPipeIds gfd θ pipeIds).length = fd.nestedInnerRegionsDag.length :=
    length_keptPipeIds_eq hlenPipe hval hnd_id hnone himp_complete hnodupRegs hnoImpStatic
      hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt hexpNoNest
  have hnodupAbs' : (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds ++
      SubstInitFinalDag.keptPipeIds gfd θ pipeIds).Nodup :=
    nodup_flatAbsIds_keptPipeIds hnodupAll
  have hparam_tv : ∀ τ ∈ gfd.params.map Prod.snd, tvarIn gfd.tyParams τ = true := by
    intro τ hτ; obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamTvars (x, _) hx
  have hparam_exp : ∀ τ ∈ gfd.params.map Prod.snd, explicitRegsIn gfd.regions τ = true := by
    intro τ hτ; obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx
  have hparam_sym : ∀ τ ∈ gfd.params.map Prod.snd, SubstInitFinalDag.tvarSymProjOk gfd.tyParams θ τ = true := by
    intro τ hτ; obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact htvarSym (x, _) hx
  have hparam_adt : ∀ τ ∈ gfd.params.map Prod.snd, adtTyArgsNoBorrows gfd.tyParams τ = true := by
    intro τ hτ; obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamAdt (x, _) hx
  have hext_c := initExternGenList_subst_dag gfd.tyParams gfd.regions θ hval hnd_id hnone hnodupRegs
    hext hparam_tv hparam_exp hparam_sym hparam_adt
  have hparams_c := projOutputGenList_subst_dag gfd.tyParams gfd.regions θ hval hnd_id hnone hnodupRegs
    hparams hparam_tv hparam_exp hparam_sym hparam_adt
  have hst_empty : substGState gfd.tyParams θ { } = LLBCSharp.State.empty := rfl
  have hfd_params : fd.params.map Prod.snd = gfd.params.map (fun p => substGTySym θ p.2) := by
    dsimp only [fd]
    rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_params, List.map_map]
    rfl
  have hext_c' : LLBCSharp.InitExternDagList LLBCSharp.State.empty (fd.params.map Prod.snd)
      (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext)
      (SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_ext) := by
    rw [hfd_params]
    simpa [List.map_map, Function.comp_def, hst_empty] using hext_c
  have hparams_c' : LLBCSharp.ProjOutputDagList LLBCSharp.State.empty (fd.params.map Prod.snd)
      (paramVals.map (substGVal θ))
      (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out)
      (SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_out) := by
    rw [hfd_params]
    simpa [List.map_map, Function.comp_def, hst_empty] using hparams_c
  have hdisj_loan_c : ∀ ℓ,
      (LLBCSharp.AbsMapDag.containsLoan (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext) ℓ ∨
        LLBCSharp.PipeProjMapDag.containsLoan (SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_ext) ℓ) →
      ((paramVals.map (substGVal θ)).any (fun v => v.containsLoan ℓ)) = false ∧
        ¬ LLBCSharp.AbsMapDag.containsLoan (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out) ℓ ∧
        ¬ LLBCSharp.PipeProjMapDag.containsLoan (SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_out) ℓ := by
    intro ℓ ha
    have hg : GAbsMap.containsLoan A_ext P_ext M_ext ℓ := by
      rcases ha with hl | hp
      · exact absMapDag_containsLoan_lowerFlat gfd.tyParams θ hl
      · exact pipeProjMapDag_containsLoan_lowerPipe gfd.tyParams θ hp
    have hd := hdisjExtParams ℓ hg
    refine ⟨?_, fun h1 => hd.2 (absMapDag_containsLoan_lowerFlat gfd.tyParams θ h1),
      fun h2 => hd.2 (pipeProjMapDag_containsLoan_lowerPipe gfd.tyParams θ h2)⟩
    rw [Bool.eq_false_iff]
    intro hany
    obtain ⟨w, hw, hwl⟩ := List.any_eq_true.mp hany
    obtain ⟨gv, hgv, rfl⟩ := List.mem_map.mp hw
    rw [containsLoan_substGVal_eq] at hwl
    have hbt : paramVals.any (fun v => v.containsLoan ℓ) = true := List.any_eq_true.mpr ⟨gv, hgv, hwl⟩
    rw [hd.1] at hbt; cases hbt
  have hdisj_sym_c : ∀ σ,
      (LLBCSharp.AbsMapDag.containsSym (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext) σ ∨
        LLBCSharp.PipeProjMapDag.containsSym (SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_ext) σ) →
      ((paramVals.map (substGVal θ)).any (fun v => v.containsSym σ)) = false ∧
        ¬ LLBCSharp.AbsMapDag.containsSym (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out) σ ∧
        ¬ LLBCSharp.PipeProjMapDag.containsSym (SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_out) σ := by
    intro σ ha
    have hg : GAbsMap.containsSym A_ext P_ext M_ext σ := by
      rcases ha with hs | hp
      · exact absMapDag_containsSym_lowerFlat gfd.tyParams θ hs
      · exact pipeProjMapDag_containsSym_lowerPipe gfd.tyParams θ hp
    have hd := hdisjExtParamsSym σ hg
    refine ⟨?_, fun h1 => hd.2 (absMapDag_containsSym_lowerFlat gfd.tyParams θ h1),
      fun h2 => hd.2 (pipeProjMapDag_containsSym_lowerPipe gfd.tyParams θ h2)⟩
    rw [Bool.eq_false_iff]
    intro hany
    obtain ⟨w, hw, hws⟩ := List.any_eq_true.mp hany
    obtain ⟨gv, hgv, rfl⟩ := List.mem_map.mp hw
    dsimp only [substGVal] at hws
    rw [SubstInitFinal.containsSym_substGValWith] at hws
    have hbt : paramVals.any (fun v => v.containsSym σ) = true := List.any_eq_true.mpr ⟨gv, hgv, hws⟩
    rw [hd.1] at hbt; cases hbt
  have hA_base := buildGenAbsList_subst_dag gfd θ hlenAbs hlenPipe hlenImp hnodupAll hnodupRegs hnoImpStatic
    hnd_fdRegs hval hnd_id hnone himp_complete hparamTvars hretTvars hparamExp hretExp
    hparamDag hretDag hparamAdt hretAdt hexpNoNest hout htpOut
    (A_main := fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
    (P_pipe := fun r => P_ext r ++ P_out r) (M_imp := fun r => M_ext r ++ M_out r)
    (impLinks := fun _ => []) (fun _ _ => rfl)
  dsimp only at hA_base
  unfold substGRegionAbs? at hA_base
  have ⟨hnoW, hnoE⟩ := SubstInitFinal.buildGenAbsList_noWait_noEdge
    (gfd := gfd) (absIds := absIds) (pipeIds := pipeIds) (mainImpIds := mainImpIds)
    (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
    (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r) (fun _ => []) (fun _ => [])
    hlenPipe hlenImp hnodupRegs hstaticDisj
  have hA_in_c := SubstInitFinal.filterMap_substGRegionAbsWith?_append_mkStaticOutGAbs
    false (fun _ => 0) θ hnoImpStatic
    (buildGenAbsList gfd absIds pipeIds mainImpIds
      (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
      (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r))
    staticId (A_out LLBCSharp.staticRegion).1 hnoW hnoE
  dsimp only at hA_in_c
  rw [hA_base, ← SubstInitFinal.lowerFlatAbsMap_staticRegion false (fun _ => 0) hval A_out M_out] at hA_in_c
  rw [← hA_in] at hA_in_c
  have hΩ_eq := SubstInitFinal.substGStateWith_initSymState false (fun _ => 0) gfd θ
    paramVals A_in _ hA_in_c
  change substGState gfd.tyParams θ _ = _ at hΩ_eq
  rw [← hΩ] at hΩ_eq
  rw [hΩ_eq, taintAllNoPureShr_initSymState]
  have hndVars_c : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup := by
    simp only [fd, SubstInitFinal.toSymbolicFunDecl_substGFunDecl_params,
      SubstInitFinal.toSymbolicFunDecl_substGFunDecl_locals,
      SubstInitFinal.toSymbolicFunDecl_substGFunDecl_retVar, List.map_map, Function.comp_def]
    exact hnodupVars
  have hA_in_dag :
      buildDagAbsList fd.regions fd.nestedInnerRegionsDag
        (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds)
        (SubstInitFinalDag.keptPipeIds gfd θ pipeIds)
        fd.outerRegionsOfInnerDag fd.outlives
        (fun ρ => (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ).flatMap LLBCSharp.InternalLink.pipeVals)
        (fun ρ => SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ (fun r => P_ext r ++ P_out r) ρ ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ))
        (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ
            (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2)) (fun r => M_ext r ++ M_out r) ρ).1 ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ).flatMap LLBCSharp.InternalLink.mainVals)
        (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ
            (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2)) (fun r => M_ext r ++ M_out r) ρ).2 ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) (!fd.isPureShrCallee) =
      buildDagAbsList fd.regions fd.nestedInnerRegionsDag
        (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds)
        (SubstInitFinalDag.keptPipeIds gfd θ pipeIds)
        fd.outerRegionsOfInnerDag fd.outlives
        (fun _ => [])
        (fun ρ => SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_ext ρ ++
          SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_out ρ)
        (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).1 ++
          (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out ρ).1)
        (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).2 ++
          (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out ρ).2)
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) (!fd.isPureShrCallee) := by
    simp only [lowerPipeLinks_empty, List.flatMap_nil, List.append_nil,
      lowerDagPipeMap_append, lowerFlatAbsMap_append]
  dsimp only [fd] at hA_in_dag
  have hA_in_dag' :
      List.map (taintAbsNoPureShr (fd.hasNonStaticMutSignature || !fd.isPureShrCallee))
        (buildDagAbsList fd.regions fd.nestedInnerRegionsDag
          (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds)
          (SubstInitFinalDag.keptPipeIds gfd θ pipeIds)
          fd.outerRegionsOfInnerDag fd.outlives
          (fun ρ => (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ).flatMap LLBCSharp.InternalLink.pipeVals)
          (fun ρ => SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ (fun r => P_ext r ++ P_out r) ρ ++
            (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ))
          (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ
              (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2)) (fun r => M_ext r ++ M_out r) ρ).1 ++
            (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ).flatMap LLBCSharp.InternalLink.mainVals)
          (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ
              (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2)) (fun r => M_ext r ++ M_out r) ρ).2 ++
            (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ))
          (fun _ => []) (fun _ _ => []) (fun _ _ => []) (!fd.isPureShrCallee) ++
        LLBCSharp.mkStaticOutAbs staticId
          (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out LLBCSharp.staticRegion).1) =
      buildDagAbsList fd.regions fd.nestedInnerRegionsDag
        (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds)
        (SubstInitFinalDag.keptPipeIds gfd θ pipeIds)
        fd.outerRegionsOfInnerDag fd.outlives
        (fun _ => [])
        (fun ρ => SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_ext ρ ++
          SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_out ρ)
        (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).1 ++
          (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out ρ).1)
        (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).2 ++
          (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out ρ).2)
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
      LLBCSharp.mkStaticOutAbs staticId
        (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out LLBCSharp.staticRegion).1 := by
    rw [List.map_append, map_taintAbsNoPureShr_mkStaticOutAbs]
    congr 1
    rw [hA_in_dag, buildDagAbsList_map_taintAbsNoPureShr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnoStaticReg_c]
    have hb : (!fd.isPureShrCallee || (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) =
        (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) := by
      cases fd.hasNonStaticMutSignature <;> cases fd.isPureShrCallee <;> rfl
    rw [hb]
  have hstaticDisj_c := staticId_not_mem_flatAbsIds_keptPipeIds (gfd := gfd) (θ := θ) hstaticDisj
  have hparamShape_c : (fd.params.map Prod.snd).all LLBCSharp.Ty.staticShapeOk = true := by
    rw [List.all_eq_true]
    intro τ hτ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_params] at hp
    obtain ⟨⟨x, gτ⟩, hg, rfl⟩ := List.mem_map.mp hp
    exact substGTySym_staticShapeOk_of_validTySubst hval
      (List.all_eq_true.mp hparamShape gτ (List.mem_map.mpr ⟨(x, gτ), hg, rfl⟩))
  exact LLBCSharp.InitSymDag.mk (staticId := staticId) hdag hself hlenAbs' hlenPipe' hnodupAbs'
    hext_c' hparams_c' hdisj_loan_c hdisj_sym_c hA_in_dag' hndVars_c hnd_fdRegs hwsDag
    hstaticDisj_c hnoStaticReg_c hparamShape_c

/-- Exact non-static `allAbsIds` list on `substGState gfd.tyParams θ Ω₀` in DAG mode. -/
theorem initSymGen_absIds_dag
    (gfd : GFunDecl) (θ : TySubst)
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, SubstInitFinalDag.gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : SubstInitFinalDag.gtyDagShapeOk gfd.tyParams gfd.retTy = true) :
    ((substGState gfd.tyParams θ Ω₀).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId =
      SubstInitFinalDag.dagAllAbsIds gfd θ absIds
        (SubstInitFinalDag.initPipeIdsOf hinit) (SubstInitFinal.initMainImpIdsOf hinit) := by
  cases hinit with
  | @mk pipeIds mainImpIds A_out P_out M_out A_in staticId hlenAbs hlenPipe hlenImp hnodupAll _
      _ _ _ _ _ hA_in hΩ hstaticDisj hnoStaticReg hnoImpStatic _ _ =>
  change ((substGState gfd.tyParams θ Ω₀).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId =
    SubstInitFinalDag.dagAllAbsIds gfd θ absIds pipeIds mainImpIds
  rw [hΩ]
  dsimp only [substGState, substGStateWith, GState.pushAbsList, GState.setIdent, GState.bindBotVars, GState.bindVars]
  have habs_nil : ∀ {ps : List (LLBC.Var × GVal)} {Ω : GState},
      Ω.abs = [] → (Ω.bindVars ps).abs = [] := by
    intro ps; induction ps with
    | nil => exact fun h => h
    | cons _ _ ih => intro Ω h; exact ih h
  have hbot_nil : ∀ {ps : List (LLBC.Var × GTy)} {Ω : GState},
      Ω.abs = [] → (Ω.bindBotVars ps).abs = [] := by
    intro ps; induction ps with
    | nil => exact fun h => h
    | cons _ _ ih => intro Ω h; exact ih h
  have hbase : ((({ } : GState).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars gfd.locals).abs = [] :=
    hbot_nil (habs_nil rfl)
  rw [hbase, List.nil_append]
  have ⟨hnoW, hnoE⟩ := SubstInitFinal.buildGenAbsList_noWait_noEdge
    (gfd := gfd) (absIds := absIds) (pipeIds := pipeIds) (mainImpIds := mainImpIds)
    (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
    (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r) (fun _ => []) (fun _ => [])
    hlenPipe hlenImp hnodupRegs hstaticDisj
  have hA_in_c := SubstInitFinal.filterMap_substGRegionAbsWith?_append_mkStaticOutGAbs
    false (fun _ => 0) θ hnoImpStatic
    (buildGenAbsList gfd absIds pipeIds mainImpIds
      (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
      (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r))
    staticId (A_out LLBCSharp.staticRegion).1 hnoW hnoE
  dsimp only at hA_in_c
  rw [← hA_in] at hA_in_c
  rw [hA_in_c, List.filter_append, LLBCSharp.filter_not_isStatic_mkStaticOutAbs, List.append_nil]
  let As := buildGenAbsList gfd absIds pipeIds mainImpIds
    (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
    (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r)
  have hfilt_self :
      (As.filterMap (substGRegionAbsWith? false (fun _ => 0) gfd.tyParams θ
        ((As.filter (fun A => !A.isErased gfd.tyParams θ)).map GRegionAbs.absId))).filter (!·.isStatic) =
      As.filterMap (substGRegionAbsWith? false (fun _ => 0) gfd.tyParams θ
        ((As.filter (fun A => !A.isErased gfd.tyParams θ)).map GRegionAbs.absId)) := by
    rw [List.filter_eq_self]
    intro C hC
    obtain ⟨B, hB, hsub⟩ := List.mem_filterMap.mp hC
    dsimp only [substGRegionAbsWith?] at hsub
    by_cases her : B.isErased gfd.tyParams θ
    · simp [her] at hsub
    · simp only [her, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      subst hsub
      have hB_ns : LLBCSharp.staticRegion ∉ B.regions.flatMap (mapRegion gfd.tyParams θ) := by
        intro hm
        obtain ⟨r0, hr0, hmr⟩ := List.mem_flatMap.mp hm
        dsimp only [As, buildGenAbsList] at hB
        rcases List.mem_append.mp hB with hexp | himp
        · obtain ⟨⟨_, ρ⟩, hz, rfl⟩ := List.mem_map.mp hexp
          simp only [List.mem_singleton] at hr0; subst hr0
          rw [SubstInitFinal.mapRegion_explicit θ hnone hnodupRegs (List.of_mem_zip hz).2,
            List.mem_singleton] at hmr
          subst hmr
          rw [List.contains_iff_mem.mpr (List.of_mem_zip hz).2] at hnoStaticReg; cases hnoStaticReg
        · obtain ⟨r_tp, hr_mem, hmem⟩ := List.mem_flatMap.mp himp
          obtain ⟨⟨tp, r_tp⟩, htp_mem, rfl⟩ := List.mem_map.mp hr_mem
          have htp := mem_implicitRegions_unpack htp_mem
          have himp_uniq := SubstInitFinal.imp_uniq_of_nodup_regs hnd_id hnone (List.nodup_append.mp hnodupRegs).2.1
          have hr_eq : r0 = r_tp := by
            split at hmem
            · simp only [List.mem_singleton] at hmem; subst hmem; simpa using hr0
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl <;> simpa using hr0
          subst hr_eq
          rw [SubstInitFinal.mapRegion_implicit θ hnd_id himp_uniq htp.1 htp.2.2] at hmr
          have hcr := (containsRegion_iff_mem_allRegions LLBCSharp.staticRegion _).mpr hmr
          rw [hval.not_containsStatic htp.1] at hcr; cases hcr
      have his : ((B.regions.flatMap (mapRegion gfd.tyParams θ)) == [LLBCSharp.staticRegion]) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        exact hB_ns (by rw [heq]; exact List.mem_cons_self)
      simp [LLBCSharp.RegionAbs.isStatic, his]
  rw [hfilt_self]
  change (As.filterMap (substGRegionAbs? gfd.tyParams θ
    ((As.filter (fun A => !A.isErased gfd.tyParams θ)).map GRegionAbs.absId))).map
      LLBCSharp.RegionAbs.absId = _
  rw [absId_map_filterMap_substGRegionAbs?]
  exact keptIds_buildGenAbsList_eq_dagAllAbsIds gfd θ hval hlenAbs hlenPipe hlenImp hnodupRegs
    hnd_id hnone hparamExp hretExp hparamDag hretDag _ _ _ (fun _ => []) (fun _ => [])

/-- Lower a `FinalSymGen` derivation under `ValidTySubst` into concrete Stage 2b DAG `LLBCSharp.FinalSymDag.mk`. -/
theorem finalSymGen_subst_dag
    (gfd : GFunDecl) (θ : TySubst)
    (ids : List LLBCSharp.AbsId)
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ Ω' Ω₁ : GState}
    (hfin : FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁)
    (hlenAbs : absIds.length = gfd.regions.length)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, SubstInitFinalDag.gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : SubstInitFinalDag.gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hexpNoNest : SubstInitFinalDag.explicitNotNestedInMut gfd = true)
    (htvarSymRet : SubstInitFinalDag.tvarSymProjOk gfd.tyParams θ gfd.retTy = true)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∀ r_tp, tp.implicitRegion = some r_tp →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true →
      ∀ rs ∈ tp.outlivesRegions, rs ∈ gfd.outerRegionsOfImplicit r_tp)
    (hdag : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
      ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hwsDag : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
      LLBCSharp.wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = true)
    (himpLinksValid : ∀ p ∈ gfd.implicitRegions, ∀ c,
      (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions = [c] →
      gfd.outerRegionsOfImplicit p.2 ≠ [] →
      ∀ l ∈ SubstInitFinalDag.finalImpLinksOf hfin p.2,
        (substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature = true ∨
        (SubstInitFinal.gLinkLLBCTy? θ c l).isSome = true)
    (himpLinksTvar : ∀ p ∈ gfd.implicitRegions,
      ∀ l ∈ SubstInitFinalDag.finalImpLinksOf hfin p.2,
        match l with | .mutLoan _ τ | .symProj _ τ => tvarIn gfd.tyParams τ = true)
    (hnoBorShr : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasShrBorrows = false)
    (hremMatch : ∀ c ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegionsDag,
      (substGFunDecl θ gfd).toSymbolicFunDecl.remSlotTysFor c =
        ((SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ
          (SubstInitFinalDag.finalImpLinksOf hfin) c).filterMap (LLBCSharp.InternalLink.dataTy c)))
    (hnoMutRem : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
      fd.hasNonStaticMutSignature = false → fd.remSlotTys = [] ∧ fd.remEdgeSlotTys = []) :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    let b := fd.hasNonStaticMutSignature || !fd.isPureShrCallee
    LLBCSharp.FinalSymDag fd
      (SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.finalMainImpIdsOf hfin))
      (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext)
      (taintAbsIds ids b (substGState gfd.tyParams θ Ω₀))
      (taintAbsIds ids b (substGState gfd.tyParams θ Ω'))
      (taintAllNoPureShr b (substGState gfd.tyParams θ Ω₁)) := by
  cases hfin with
  | @mk pipeIds mainImpIds A_out P_out M_out impLinks v_out A_sig staticId
      hlenPipe hlenImp hnodupAll hpipe₀ hret₀ hret' hlinksOrder houter_links hA_sig hΩ₁ _
      hstaticDisj hnoStaticReg hnoImpStatic hretShape =>
  change LLBCSharp.FinalSymDag _ (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds) _ _ _ _
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  have hnoStaticReg_c : fd.regions.contains LLBCSharp.staticRegion = false := by
    dsimp only [fd]
    rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_regions]
    exact SubstInitFinal.instRegions_contains_staticRegion_false θ hnoStaticReg
  have hdag_unf : ¬ (LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] ∧
      fd.outlives = []) := hdag
  have hwsUnf := LLBCSharp.wellShapedDagSig_unfold_ne hdag_unf hwsDag
  have hnd_fdRegs : fd.regions.Nodup := hwsUnf.1
  have hself : LLBCSharp.hasSelfNestedMut fd.params fd.retTy = false := by
    rw [← hasSelfNestedMutDagTys_eq_hasSelfNestedMut]; exact hwsUnf.2.1
  have hnd_imps := (List.nodup_append.mp hnodupRegs).2.1
  have himp_uniq := SubstInitFinal.imp_uniq_of_nodup_regs hnd_id hnone hnd_imps
  have hnest_eq := dagNestedInner_substGFunDecl_eq hval hnd_id hnone himp_complete hnodupRegs hnoImpStatic
    hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt hexpNoNest
  have hlenPipe' : (SubstInitFinalDag.keptPipeIds gfd θ pipeIds).length = fd.nestedInnerRegionsDag.length :=
    length_keptPipeIds_eq hlenPipe hval hnd_id hnone himp_complete hnodupRegs hnoImpStatic
      hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt hexpNoNest
  have hnodupAll' : (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds ++
      SubstInitFinalDag.keptPipeIds gfd θ pipeIds).Nodup :=
    nodup_flatAbsIds_keptPipeIds hnodupAll
  have hpipe₀_c : ∀ p ∈ (SubstInitFinalDag.keptPipeIds gfd θ pipeIds).zip fd.nestedInnerRegionsDag,
      ∃ A ∈ (substGState gfd.tyParams θ Ω₀).abs, A.absId = p.1 ∧ A.regions = [p.2] ∧
        A.projs.filter LLBCSharp.AbsProj.isPendingProjLoans =
          SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_ext p.2 := by
    intro ⟨id_p, c⟩ hp
    rw [hnest_eq] at hp
    obtain ⟨tp, r_tp, hmem_zip, hb, hregs_c, hne⟩ :=
      mem_keptPipeIds_zip_nested_inv hval pipeIds gfd.implicitRegions hlenPipe (fun _ h => h) hp
    have himp_mem := (List.of_mem_zip hmem_zip).2
    have htp := mem_implicitRegions_unpack himp_mem
    have hp_zip_snd : (id_p, r_tp) ∈ pipeIds.zip (gfd.implicitRegions.map Prod.snd) := by
      have h := mem_zip_map_snd (f := Prod.snd) hmem_zip
      simpa [List.map_id] using h
    have hne_list : gfd.outerRegionsOfImplicit r_tp ≠ [] := by
      intro h0; simp [h0] at hne
    obtain ⟨A, hA_mem, hAid, hAregs, hAprojs⟩ := hpipe₀ (id_p, r_tp) hp_zip_snd hne_list
    have hmap_r : mapRegion gfd.tyParams θ r_tp = [c] :=
      (SubstInitFinal.mapRegion_implicit θ hnd_id himp_uniq htp.1 htp.2.2).trans hregs_c
    have her : A.isErased gfd.tyParams θ = false := by
      simp [GRegionAbs.isErased, hAregs, hmap_r]
    let kept₀ := (Ω₀.abs.filter (fun B => !B.isErased gfd.tyParams θ)).map GRegionAbs.absId
    let A_c : LLBCSharp.RegionAbs :=
      { absId := A.absId, regions := A.regions.flatMap (mapRegion gfd.tyParams θ),
        vals := A.vals.map (substGValWith false (fun _ => 0) θ),
        projs := A.projs.filterMap (substGAbsProj? gfd.tyParams θ),
        waitsOn := A.waitsOn.filter (kept₀.contains ·),
        edgeOutTys := (A.edgeOutIds.filter (kept₀.contains ·)).map (fun eid => (eid, [])),
        noPureShr := A.noPureShr }
    refine ⟨A_c, ?_, hAid, ?_, ?_⟩
    · dsimp only [substGState, substGStateWith]
      rw [List.mem_filterMap]
      exact ⟨A, hA_mem, by simp [A_c, substGRegionAbsWith?, her, kept₀]⟩
    · simp [A_c, hAregs, hmap_r]
    · dsimp only [A_c]
      rw [filter_isPendingProjLoans_filterMap_substGAbsProj?, hAprojs]
      have hf := SubstInitFinal.find?_allRegions_eq hval hnd_id htp.1 htp.2.1 hregs_c
      simp [SubstInitFinalDag.lowerDagPipeMap, hf, htp.2.2]
  have hpipe₀_c' : ∀ p ∈ (SubstInitFinalDag.keptPipeIds gfd θ pipeIds).zip fd.nestedInnerRegionsDag,
      ∃ A ∈ (taintAbsIds ids (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) (substGState gfd.tyParams θ Ω₀)).abs,
        A.absId = p.1 ∧ A.regions = [p.2] ∧
        A.projs.filter LLBCSharp.AbsProj.isPendingProjLoans =
          SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_ext p.2 := by
    intro p hp
    obtain ⟨A, hA, hAid, hAregs, hAprojs⟩ := hpipe₀_c p hp
    refine ⟨taintAbsOf ids (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) A, ?_, ?_, ?_, ?_⟩
    · rw [taintAbsIds_abs]
      exact List.mem_map_of_mem hA
    · simp only [taintAbsOf, taintAbsNoPureShr]; split <;> exact hAid
    · simp only [taintAbsOf, taintAbsNoPureShr]; split <;> exact hAregs
    · simp only [taintAbsOf, taintAbsNoPureShr]; split <;> exact hAprojs
  have hret₀_c := projOutputGen_subst_dag gfd.tyParams gfd.regions θ hval hnd_id hnone hnodupRegs
    hret₀ hretTvars hretExp htvarSymRet hretAdt
  have hret₀_c' := taintAbsIds_projOutputDag ids (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) hret₀_c
  have hret'_c := projOutputGen_subst_dag gfd.tyParams gfd.regions θ hval hnd_id hnone hnodupRegs
    hret' hretTvars hretExp htvarSymRet hretAdt
  have hret'_c' := taintAbsIds_projOutputDag ids (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) hret'_c
  have hnested_unfold : ∀ ρ ∈ fd.nestedInnerRegionsDag,
      ∃ tp r_tp, (tp, r_tp) ∈ gfd.implicitRegions ∧ tp ∈ gfd.tyParams ∧ tp.noBorrows = false ∧
        tp.implicitRegion = some r_tp ∧ gfd.outerRegionsOfImplicit r_tp ≠ [] ∧
        (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [ρ] := by
    intro ρ hρ
    rw [hnest_eq, List.mem_flatMap] at hρ
    rcases hρ with ⟨⟨tp, r_tp⟩, hm, hsub⟩
    have htp := mem_implicitRegions_unpack hm
    have hval_tp := hval tp htp.1
    rcases SubstInitFinal.allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
        hval_tp.2.2.1 with ⟨_, hnil⟩ | ⟨c, _, hregs_c⟩
    · by_cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty <;> simp [he, hnil] at hsub
    · have hne : (gfd.outerRegionsOfImplicit r_tp).isEmpty = false := by
        cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty
        · rfl
        · simp [he] at hsub
      have hne_l : gfd.outerRegionsOfImplicit r_tp ≠ [] := fun h0 => by simp [h0] at hne
      simp only [hne, Bool.not_false, ↓reduceIte, hregs_c, List.mem_singleton] at hsub
      subst hsub
      exact ⟨tp, r_tp, hm, htp.1, htp.2.1, htp.2.2, hne_l, hregs_c⟩
  have hlinksValid : ∀ ρ ∈ fd.nestedInnerRegionsDag,
      ∀ l ∈ SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ,
        fd.hasNonStaticMutSignature = true ∨ (l.dataTy ρ).isSome = true := by
    intro ρ hρ l hl
    obtain ⟨tp, r_tp, hm, htp, hnb, hreg, hne, hregs_c⟩ := hnested_unfold ρ hρ
    rw [lowerPipeLinks_implicit_eq hval hnd_id impLinks htp hnb hreg hregs_c, List.mem_map] at hl
    rcases hl with ⟨gl, hgl, rfl⟩
    rcases himpLinksValid (tp, r_tp) hm ρ hregs_c hne gl hgl with hmut | hopt
    · exact .inl hmut
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hopt
      exact .inr (by rw [SubstInitFinalDag.dataTy_substGInternalLink_of_gLinkLLBCTy? ht]; rfl)
  have hlinkTys : ∀ ρ ∈ fd.nestedInnerRegionsDag,
      ((SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).filterMap
        (LLBCSharp.InternalLink.dataTy ρ)) = fd.remSlotTysFor ρ :=
    fun c hc => (hremMatch c hc).symm
  have houter_links_c : ∀ ρ, ρ ∉ fd.nestedInnerRegionsDag →
      SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ = [] := by
    intro ρ hnot
    dsimp only [SubstInitFinalDag.lowerPipeLinks]
    cases hf : gfd.tyParams.find? (fun tp =>
        !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [ρ]) with
    | none => rfl
    | some tp =>
      have hsat := SubstInitFinal.find?_sat hf
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hsat
      cases hreg : tp.implicitRegion with
      | none => simp [hreg]
      | some r_tp =>
        have himp : (tp, r_tp) ∈ gfd.implicitRegions := by
          simp only [GFunDecl.implicitRegions, List.mem_filterMap]
          exact ⟨tp, hsat.1, by simp [hsat.2.1, hreg]⟩
        by_cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty
        · have hnil := houter_links r_tp (.inr (List.isEmpty_iff.mp he))
          simp [hreg, hnil]
        · exfalso; apply hnot
          rw [hnest_eq, List.mem_flatMap]
          exact ⟨(tp, r_tp), himp, by simp [he, hsat.2.2]⟩
  have hlinksOrder_c : ∀ ρ ∈ fd.nestedInnerRegionsDag,
      LLBCSharp.InternalLink.mutBeforeSymProjDag
        (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ) = true := by
    intro ρ hρ
    obtain ⟨tp, r_tp, hm, htp, hnb, hreg, _, hregs_c⟩ := hnested_unfold ρ hρ
    rw [lowerPipeLinks_implicit_eq hval hnd_id impLinks htp hnb hreg hregs_c]
    exact mutBeforeSymProjDag_substGInternalLink hval hnoBorShr
      (himpLinksTvar (tp, r_tp) hm) (hlinksOrder (tp, r_tp) hm)
  have houtl_nil := outlivesChildrenFor_substGFunDecl_eq_nil hval hnd_id hnone himp_complete
    hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt
    hexpNoNest hout htpOut
  have houtlLinksValid : ∀ r_long ∈ fd.regions,
      ∀ r_short ∈ LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives r_long,
      ∀ l ∈ ([] : List LLBCSharp.InternalLink), (l.dataTy r_short).isSome = true := by
    intro r_long _ r_short hrs; rw [houtl_nil] at hrs; cases hrs
  have houtlLinkTys : ∀ r_long ∈ fd.regions,
      ∀ r_short ∈ LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives r_long,
      (([] : List LLBCSharp.InternalLink).filterMap (LLBCSharp.InternalLink.dataTy r_short)) =
        fd.remEdgeSlotTysFor r_short r_long := by
    intro r_long _ r_short hrs; rw [houtl_nil] at hrs; cases hrs
  have houtlLinksOther : ∀ r_short r_long,
      ¬ (r_long ∈ fd.regions ∧
        r_short ∈ LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
          fd.outerRegionsOfInnerDag fd.outlives r_long) →
      ([] : List LLBCSharp.InternalLink) = [] := fun _ _ _ => rfl
  have houtlLinksOrder : ∀ r_long ∈ fd.regions,
      ∀ r_short ∈ LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives r_long,
      LLBCSharp.InternalLink.mutBeforeSymProjDag ([] : List LLBCSharp.InternalLink) = true := by
    intro r_long _ r_short hrs; rw [houtl_nil] at hrs; cases hrs
  have houtlOutLinksOrder : ∀ r_short ∈ fd.regions,
      let outlChildren := LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives
      LLBCSharp.InternalLink.mutBeforeSymProjDag
        ((fd.regions.filter (fun rl => (outlChildren rl).contains r_short)).flatMap
          (fun _ => ([] : List LLBCSharp.InternalLink))) = true := by
    intro r_short _
    have hfl : ((fd.regions.filter (fun rl => (LLBCSharp.outlivesChildrenFor fd.regions
        fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives rl).contains r_short)).flatMap
        (fun _ => ([] : List LLBCSharp.InternalLink))) = [] :=
      List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    dsimp only
    rw [hfl]
    rfl
  have houtlInLinksOrder : ∀ r_long ∈ fd.regions,
      let outlChildren := LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives
      LLBCSharp.InternalLink.mutBeforeSymProjDag
        ((outlChildren r_long).flatMap (fun _ => ([] : List LLBCSharp.InternalLink))) = true := by
    intro r_long _
    have hfl : ((LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives r_long).flatMap
        (fun _ => ([] : List LLBCSharp.InternalLink))) = [] :=
      List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    dsimp only
    rw [hfl]
    rfl
  have hA_base := buildGenAbsList_subst_dag gfd θ hlenAbs hlenPipe hlenImp hnodupAll hnodupRegs hnoImpStatic
    hnd_fdRegs hval hnd_id hnone himp_complete hparamTvars hretTvars hparamExp hretExp
    hparamDag hretDag hparamAdt hretAdt hexpNoNest hout htpOut
    (A_main := fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2))
    (P_pipe := fun r => P_out r ++ P_ext r) (M_imp := fun r => M_out r ++ M_ext r)
    (impLinks := impLinks) houter_links
  dsimp only at hA_base
  unfold substGRegionAbs? at hA_base
  have ⟨hnoW, hnoE⟩ := SubstInitFinal.buildGenAbsList_noWait_noEdge
    (gfd := gfd) (absIds := absIds) (pipeIds := pipeIds) (mainImpIds := mainImpIds)
    (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2))
    (fun r => P_out r ++ P_ext r) (fun r => M_out r ++ M_ext r) (fun _ => []) impLinks
    hlenPipe hlenImp hnodupRegs hstaticDisj
  have hA_sig_c := SubstInitFinal.filterMap_substGRegionAbsWith?_append_mkStaticOutGAbs
    false (fun _ => 0) θ hnoImpStatic
    (buildGenAbsList gfd absIds pipeIds mainImpIds
      (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2))
      (fun r => P_out r ++ P_ext r) (fun r => M_out r ++ M_ext r) (fun _ => []) impLinks)
    staticId (A_out LLBCSharp.staticRegion).1 hnoW hnoE
  dsimp only at hA_sig_c
  rw [hA_base, ← SubstInitFinal.lowerFlatAbsMap_staticRegion false (fun _ => 0) hval A_out M_out] at hA_sig_c
  rw [← hA_sig] at hA_sig_c
  have hΩ₁_eq := SubstInitFinal.substGStateWith_finalSymState false (fun _ => 0) gfd θ
    v_out A_sig _ hA_sig_c
  change substGState gfd.tyParams θ _ = _ at hΩ₁_eq
  rw [← hΩ₁] at hΩ₁_eq
  rw [hΩ₁_eq, taintAllNoPureShr_finalSymState]
  have hA_sig_dag :
      buildDagAbsList fd.regions fd.nestedInnerRegionsDag
        (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds)
        (SubstInitFinalDag.keptPipeIds gfd θ pipeIds)
        fd.outerRegionsOfInnerDag fd.outlives
        (fun ρ => (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.pipeVals)
        (fun ρ => SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ (fun r => P_out r ++ P_ext r) ρ ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ))
        (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ
            (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2)) (fun r => M_out r ++ M_ext r) ρ).1 ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals)
        (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ
            (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2)) (fun r => M_out r ++ M_ext r) ρ).2 ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) (!fd.isPureShrCallee) =
      let outlChildren := LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives
      buildDagAbsList fd.regions fd.nestedInnerRegionsDag
        (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds)
        (SubstInitFinalDag.keptPipeIds gfd θ pipeIds)
        fd.outerRegionsOfInnerDag fd.outlives
        (fun ρ => (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.pipeVals)
        (fun ρ => SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_out ρ ++
          SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_ext ρ ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ))
        (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out ρ).1 ++
          (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).1 ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals ++
          (outlChildren ρ).flatMap (fun _ => ([] : List LLBCSharp.InternalLink).flatMap LLBCSharp.InternalLink.mainVals) ++
          (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun _ => ([] : List LLBCSharp.InternalLink).flatMap LLBCSharp.InternalLink.pipeVals))
        (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out ρ).2 ++
          (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).2 ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ) ++
          (outlChildren ρ).flatMap (fun rs => ([] : List LLBCSharp.InternalLink).flatMap (LLBCSharp.InternalLink.mainProjs rs)) ++
          (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun _ => ([] : List LLBCSharp.InternalLink).flatMap (LLBCSharp.InternalLink.pipeProjs ρ)))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) (!fd.isPureShrCallee) := by
    have hnil_fl : ∀ {α β : Type _} (l : List α), l.flatMap (fun _ => ([] : List β)) = [] :=
      fun l => List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp only [lowerDagPipeMap_append, lowerFlatAbsMap_append, List.flatMap_nil]
    have hfn1 : (fun ρ =>
        (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out ρ).1 ++
          (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).1 ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals) =
      (fun ρ =>
        (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out ρ).1 ++
          (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).1 ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals ++
          (LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
            fd.outerRegionsOfInnerDag fd.outlives ρ).flatMap (fun _ => ([] : List LLBCSharp.Val)) ++
          (fd.regions.filter (fun rl => (LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
            fd.outerRegionsOfInnerDag fd.outlives rl).contains ρ)).flatMap (fun _ => ([] : List LLBCSharp.Val))) := by
      funext ρ
      rw [hnil_fl, hnil_fl]
      simp only [List.append_nil]
    have hfn2 : (fun ρ =>
        (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out ρ).2 ++
          (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).2 ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ)) =
      (fun ρ =>
        (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out ρ).2 ++
          (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).2 ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ) ++
          (LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
            fd.outerRegionsOfInnerDag fd.outlives ρ).flatMap (fun _ => ([] : List LLBCSharp.AbsProj)) ++
          (fd.regions.filter (fun rl => (LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
            fd.outerRegionsOfInnerDag fd.outlives rl).contains ρ)).flatMap (fun _ => ([] : List LLBCSharp.AbsProj))) := by
      funext ρ
      rw [hnil_fl, hnil_fl]
      simp only [List.append_nil]
    rw [hfn1, hfn2]
  dsimp only [fd] at hA_sig_dag
  have hA_sig_dag' :
      List.map (taintAbsNoPureShr (fd.hasNonStaticMutSignature || !fd.isPureShrCallee))
        (buildDagAbsList fd.regions fd.nestedInnerRegionsDag
          (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds)
          (SubstInitFinalDag.keptPipeIds gfd θ pipeIds)
          fd.outerRegionsOfInnerDag fd.outlives
          (fun ρ => (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.pipeVals)
          (fun ρ => SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ (fun r => P_out r ++ P_ext r) ρ ++
            (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ))
          (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ
              (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2)) (fun r => M_out r ++ M_ext r) ρ).1 ++
            (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals)
          (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ
              (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2)) (fun r => M_out r ++ M_ext r) ρ).2 ++
            (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ))
          (fun _ => []) (fun _ _ => []) (fun _ _ => []) (!fd.isPureShrCallee) ++
        LLBCSharp.mkStaticOutAbs staticId
          (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out LLBCSharp.staticRegion).1) =
      let outlChildren := LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives
      buildDagAbsList fd.regions fd.nestedInnerRegionsDag
        (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds)
        (SubstInitFinalDag.keptPipeIds gfd θ pipeIds)
        fd.outerRegionsOfInnerDag fd.outlives
        (fun ρ => (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.pipeVals)
        (fun ρ => SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_out ρ ++
          SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_ext ρ ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ))
        (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out ρ).1 ++
          (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).1 ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals ++
          (outlChildren ρ).flatMap (fun _ => ([] : List LLBCSharp.InternalLink).flatMap LLBCSharp.InternalLink.mainVals) ++
          (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun _ => ([] : List LLBCSharp.InternalLink).flatMap LLBCSharp.InternalLink.pipeVals))
        (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out ρ).2 ++
          (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).2 ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ) ++
          (outlChildren ρ).flatMap (fun rs => ([] : List LLBCSharp.InternalLink).flatMap (LLBCSharp.InternalLink.mainProjs rs)) ++
          (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun _ => ([] : List LLBCSharp.InternalLink).flatMap (LLBCSharp.InternalLink.pipeProjs ρ)))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
      LLBCSharp.mkStaticOutAbs staticId
        (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_out M_out LLBCSharp.staticRegion).1 := by
    rw [List.map_append, map_taintAbsNoPureShr_mkStaticOutAbs]
    congr 1
    rw [hA_sig_dag, buildDagAbsList_map_taintAbsNoPureShr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnoStaticReg_c]
    have hb : (!fd.isPureShrCallee || (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) =
        (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) := by
      cases fd.hasNonStaticMutSignature <;> cases fd.isPureShrCallee <;> rfl
    rw [hb]
  have hstaticDisj_c := staticId_not_mem_flatAbsIds_keptPipeIds (gfd := gfd) (θ := θ) hstaticDisj
  have hretShape_c : fd.retTy.staticShapeOk = true := by
    dsimp only [fd]
    rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_retTy]
    exact substGTySym_staticShapeOk_of_validTySubst hval hretShape
  exact LLBCSharp.FinalSymDag.mk (outlLinks := fun _ => []) (staticId := staticId)
    hdag hself hlenPipe' hnodupAll'
    hpipe₀_c' hret₀_c' hret'_c' hlinksValid hlinkTys houter_links_c hlinksOrder_c
    houtlLinksValid houtlLinkTys houtlLinksOther houtlLinksOrder
    houtlOutLinksOrder houtlInLinksOrder hnoMutRem hA_sig_dag'
    hstaticDisj_c hnoStaticReg_c hretShape_c

theorem finalSymGenPanic_subst_dag
    (gfd : GFunDecl) (θ : TySubst)
    (ids : List LLBCSharp.AbsId)
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ Ω' Ω₁ : GState}
    (hfin : FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁)
    (hlenAbs : absIds.length = gfd.regions.length)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, SubstInitFinalDag.gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : SubstInitFinalDag.gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hexpNoNest : SubstInitFinalDag.explicitNotNestedInMut gfd = true)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∀ r_tp, tp.implicitRegion = some r_tp →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true →
      ∀ rs ∈ tp.outlivesRegions, rs ∈ gfd.outerRegionsOfImplicit r_tp)
    (hparamShape : ∀ p ∈ gfd.params, p.2.staticShapeOkOf gfd.tyParams = true)
    (hdag : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
      ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hwsDag : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
      LLBCSharp.wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = true)
    (himpLinksValid : ∀ p ∈ gfd.implicitRegions, ∀ c,
      (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions = [c] →
      gfd.outerRegionsOfImplicit p.2 ≠ [] →
      ∀ l ∈ SubstPanicFanout.finalPanicImpLinksOf hfin p.2,
        (substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature = true ∨
        (SubstInitFinal.gLinkLLBCTy? θ c l).isSome = true)
    (himpLinksTvar : ∀ p ∈ gfd.implicitRegions,
      ∀ l ∈ SubstPanicFanout.finalPanicImpLinksOf hfin p.2,
        match l with | .mutLoan _ τ | .symProj _ τ => tvarIn gfd.tyParams τ = true)
    (hnoBorShr : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasShrBorrows = false)
    (hremMatch : ∀ c ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegionsDag,
      (substGFunDecl θ gfd).toSymbolicFunDecl.remSlotTysPanicFor c =
        ((SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ
          (SubstPanicFanout.finalPanicImpLinksOf hfin) c).filterMap (LLBCSharp.InternalLink.dataTy c))) :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    let b := fd.hasNonStaticMutSignature || !fd.isPureShrCallee
    LLBCSharp.FinalSymDagPanic fd
      (SubstInitFinal.flatAbsIds gfd θ absIds (SubstPanicFanout.finalPanicMainImpIdsOf hfin))
      (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext)
      (taintAbsIds ids b (substGState gfd.tyParams θ Ω₀))
      (taintAbsIds ids b (substGState gfd.tyParams θ Ω'))
      (taintAllNoPureShr b (substGState gfd.tyParams θ Ω₁)) := by
  cases hfin with
  | @mk pipeIds mainImpIds impLinks A_sig
      hlenPipe hlenImp hnodupAll hpipe₀ hlinksOrder houter_links hA_sig hΩ₁ _
      hnoStaticReg hnoImpStatic hretShape =>
  change LLBCSharp.FinalSymDagPanic _ (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds) _ _ _ _
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  have hnoStaticReg_c : fd.regions.contains LLBCSharp.staticRegion = false := by
    dsimp only [fd]
    rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_regions]
    exact SubstInitFinal.instRegions_contains_staticRegion_false θ hnoStaticReg
  have hdag_unf : ¬ (LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] ∧
      fd.outlives = []) := hdag
  have hwsUnf := LLBCSharp.wellShapedDagSig_unfold_ne hdag_unf hwsDag
  have hnd_fdRegs : fd.regions.Nodup := hwsUnf.1
  have hself : LLBCSharp.hasSelfNestedMut fd.params fd.retTy = false := by
    rw [← hasSelfNestedMutDagTys_eq_hasSelfNestedMut]; exact hwsUnf.2.1
  have hnd_imps := (List.nodup_append.mp hnodupRegs).2.1
  have himp_uniq := SubstInitFinal.imp_uniq_of_nodup_regs hnd_id hnone hnd_imps
  have hnest_eq := dagNestedInner_substGFunDecl_eq hval hnd_id hnone himp_complete hnodupRegs hnoImpStatic
    hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt hexpNoNest
  have hlenPipe' : (SubstInitFinalDag.keptPipeIds gfd θ pipeIds).length = fd.nestedInnerRegionsDag.length :=
    length_keptPipeIds_eq hlenPipe hval hnd_id hnone himp_complete hnodupRegs hnoImpStatic
      hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt hexpNoNest
  have hnodupAll' : (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds ++
      SubstInitFinalDag.keptPipeIds gfd θ pipeIds).Nodup :=
    nodup_flatAbsIds_keptPipeIds hnodupAll
  have hpipe₀_c : ∀ p ∈ (SubstInitFinalDag.keptPipeIds gfd θ pipeIds).zip fd.nestedInnerRegionsDag,
      ∃ A ∈ (substGState gfd.tyParams θ Ω₀).abs, A.absId = p.1 ∧ A.regions = [p.2] ∧
        A.projs.filter LLBCSharp.AbsProj.isPendingProjLoans =
          SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_ext p.2 := by
    intro ⟨id_p, c⟩ hp
    rw [hnest_eq] at hp
    obtain ⟨tp, r_tp, hmem_zip, hb, hregs_c, hne⟩ :=
      mem_keptPipeIds_zip_nested_inv hval pipeIds gfd.implicitRegions hlenPipe (fun _ h => h) hp
    have himp_mem := (List.of_mem_zip hmem_zip).2
    have htp := mem_implicitRegions_unpack himp_mem
    have hp_zip_snd : (id_p, r_tp) ∈ pipeIds.zip (gfd.implicitRegions.map Prod.snd) := by
      have h := mem_zip_map_snd (f := Prod.snd) hmem_zip
      simpa [List.map_id] using h
    have hne_list : gfd.outerRegionsOfImplicit r_tp ≠ [] := fun h0 => by simp [h0] at hne
    obtain ⟨A, hA_mem, hAid, hAregs, hAprojs⟩ := hpipe₀ (id_p, r_tp) hp_zip_snd hne_list
    have hmap_r : mapRegion gfd.tyParams θ r_tp = [c] :=
      (SubstInitFinal.mapRegion_implicit θ hnd_id himp_uniq htp.1 htp.2.2).trans hregs_c
    have her : A.isErased gfd.tyParams θ = false := by
      simp [GRegionAbs.isErased, hAregs, hmap_r]
    let kept₀ := (Ω₀.abs.filter (fun B => !B.isErased gfd.tyParams θ)).map GRegionAbs.absId
    let A_c : LLBCSharp.RegionAbs :=
      { absId := A.absId, regions := A.regions.flatMap (mapRegion gfd.tyParams θ),
        vals := A.vals.map (substGValWith false (fun _ => 0) θ),
        projs := A.projs.filterMap (substGAbsProj? gfd.tyParams θ),
        waitsOn := A.waitsOn.filter (kept₀.contains ·),
        edgeOutTys := (A.edgeOutIds.filter (kept₀.contains ·)).map (fun eid => (eid, [])),
        noPureShr := A.noPureShr }
    refine ⟨A_c, ?_, hAid, ?_, ?_⟩
    · dsimp only [substGState, substGStateWith]
      rw [List.mem_filterMap]
      exact ⟨A, hA_mem, by simp [A_c, substGRegionAbsWith?, her, kept₀]⟩
    · simp [A_c, hAregs, hmap_r]
    · dsimp only [A_c]
      rw [filter_isPendingProjLoans_filterMap_substGAbsProj?, hAprojs]
      have hf := SubstInitFinal.find?_allRegions_eq hval hnd_id htp.1 htp.2.1 hregs_c
      simp [SubstInitFinalDag.lowerDagPipeMap, hf, htp.2.2]
  have hpipe₀_c' : ∀ p ∈ (SubstInitFinalDag.keptPipeIds gfd θ pipeIds).zip fd.nestedInnerRegionsDag,
      ∃ A ∈ (taintAbsIds ids (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) (substGState gfd.tyParams θ Ω₀)).abs,
        A.absId = p.1 ∧ A.regions = [p.2] ∧
        A.projs.filter LLBCSharp.AbsProj.isPendingProjLoans =
          SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_ext p.2 := by
    intro p hp
    obtain ⟨A, hA, hAid, hAregs, hAprojs⟩ := hpipe₀_c p hp
    refine ⟨taintAbsOf ids (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) A, ?_, ?_, ?_, ?_⟩
    · rw [taintAbsIds_abs]; exact List.mem_map_of_mem hA
    · simp only [taintAbsOf, taintAbsNoPureShr]; split <;> exact hAid
    · simp only [taintAbsOf, taintAbsNoPureShr]; split <;> exact hAregs
    · simp only [taintAbsOf, taintAbsNoPureShr]; split <;> exact hAprojs
  have hnested_unfold : ∀ ρ ∈ fd.nestedInnerRegionsDag,
      ∃ tp r_tp, (tp, r_tp) ∈ gfd.implicitRegions ∧ tp ∈ gfd.tyParams ∧ tp.noBorrows = false ∧
        tp.implicitRegion = some r_tp ∧ gfd.outerRegionsOfImplicit r_tp ≠ [] ∧
        (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [ρ] := by
    intro ρ hρ
    rw [hnest_eq, List.mem_flatMap] at hρ
    rcases hρ with ⟨⟨tp, r_tp⟩, hm, hsub⟩
    have htp := mem_implicitRegions_unpack hm
    have hval_tp := hval tp htp.1
    rcases SubstInitFinal.allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
        hval_tp.2.2.1 with ⟨_, hnil⟩ | ⟨c, _, hregs_c⟩
    · by_cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty <;> simp [he, hnil] at hsub
    · have hne : (gfd.outerRegionsOfImplicit r_tp).isEmpty = false := by
        cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty
        · rfl
        · simp [he] at hsub
      have hne_l : gfd.outerRegionsOfImplicit r_tp ≠ [] := fun h0 => by simp [h0] at hne
      simp only [hne, Bool.not_false, ↓reduceIte, hregs_c, List.mem_singleton] at hsub
      subst hsub
      exact ⟨tp, r_tp, hm, htp.1, htp.2.1, htp.2.2, hne_l, hregs_c⟩
  have hlinksValid : ∀ ρ ∈ fd.nestedInnerRegionsDag,
      ∀ l ∈ SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ,
        fd.hasNonStaticMutSignature = true ∨ (l.dataTy ρ).isSome = true := by
    intro ρ hρ l hl
    obtain ⟨tp, r_tp, hm, htp, hnb, hreg, hne, hregs_c⟩ := hnested_unfold ρ hρ
    rw [lowerPipeLinks_implicit_eq hval hnd_id impLinks htp hnb hreg hregs_c, List.mem_map] at hl
    rcases hl with ⟨gl, hgl, rfl⟩
    rcases himpLinksValid (tp, r_tp) hm ρ hregs_c hne gl hgl with hmut | hopt
    · exact .inl hmut
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hopt
      exact .inr (by rw [SubstInitFinalDag.dataTy_substGInternalLink_of_gLinkLLBCTy? ht]; rfl)
  have houter_links_c : ∀ ρ, ρ ∉ fd.nestedInnerRegionsDag →
      SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ = [] := by
    intro ρ hnot
    dsimp only [SubstInitFinalDag.lowerPipeLinks]
    cases hf : gfd.tyParams.find? (fun tp =>
        !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [ρ]) with
    | none => rfl
    | some tp =>
      have hsat := SubstInitFinal.find?_sat hf
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hsat
      cases hreg : tp.implicitRegion with
      | none => simp [hreg]
      | some r_tp =>
        have himp : (tp, r_tp) ∈ gfd.implicitRegions := by
          simp only [GFunDecl.implicitRegions, List.mem_filterMap]
          exact ⟨tp, hsat.1, by simp [hsat.2.1, hreg]⟩
        by_cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty
        · have hnil := houter_links r_tp (.inr (List.isEmpty_iff.mp he))
          simp [hreg, hnil]
        · exfalso; apply hnot
          rw [hnest_eq, List.mem_flatMap]
          exact ⟨(tp, r_tp), himp, by simp [he, hsat.2.2]⟩
  have hlinksOrder_c : ∀ ρ ∈ fd.nestedInnerRegionsDag,
      LLBCSharp.InternalLink.mutBeforeSymProjDag
        (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ) = true := by
    intro ρ hρ
    obtain ⟨tp, r_tp, hm, htp, hnb, hreg, _, hregs_c⟩ := hnested_unfold ρ hρ
    rw [lowerPipeLinks_implicit_eq hval hnd_id impLinks htp hnb hreg hregs_c]
    exact mutBeforeSymProjDag_substGInternalLink hval hnoBorShr
      (himpLinksTvar (tp, r_tp) hm) (hlinksOrder (tp, r_tp) hm)
  have houtl_nil := outlivesChildrenFor_substGFunDecl_eq_nil hval hnd_id hnone himp_complete
    hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt
    hexpNoNest hout htpOut
  have hA_base := buildGenAbsList_subst_dag gfd θ hlenAbs hlenPipe hlenImp hnodupAll hnodupRegs hnoImpStatic
    hnd_fdRegs hval hnd_id hnone himp_complete hparamTvars hretTvars hparamExp hretExp
    hparamDag hretDag hparamAdt hretAdt hexpNoNest hout htpOut
    (A_main := A_ext) (P_pipe := P_ext) (M_imp := M_ext) (impLinks := impLinks) houter_links
  dsimp only at hA_base
  unfold substGRegionAbs? at hA_base
  rw [← hA_sig] at hA_base
  have hΩ₁_eq := SubstInitFinal.substGStateWith_finalSymState false (fun _ => 0) gfd θ
    (.bot gfd.retTy) A_sig _ hA_base
  change substGState gfd.tyParams θ _ = _ at hΩ₁_eq
  rw [← hΩ₁] at hΩ₁_eq
  have hbot_eq : substGValWith false (fun _ => 0) θ (.bot gfd.retTy) = .bot fd.retTy := rfl
  rw [hΩ₁_eq, hbot_eq, taintAllNoPureShr_finalSymState]
  have hnil_fl : ∀ {α β : Type _} (l : List α), l.flatMap (fun _ => ([] : List β)) = [] :=
    fun _ => List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  have hA_sig_dag' :
      List.map (taintAbsNoPureShr (fd.hasNonStaticMutSignature || !fd.isPureShrCallee))
        (buildDagAbsList fd.regions fd.nestedInnerRegionsDag
          (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds)
          (SubstInitFinalDag.keptPipeIds gfd θ pipeIds)
          fd.outerRegionsOfInnerDag fd.outlives
          (fun ρ => (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.pipeVals)
          (fun ρ => SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_ext ρ ++
            (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ))
          (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).1 ++
            (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals)
          (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).2 ++
            (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ))
          (fun _ => []) (fun _ _ => []) (fun _ _ => []) (!fd.isPureShrCallee)) =
      let outlChildren := LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives
      buildDagAbsList fd.regions fd.nestedInnerRegionsDag
        (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds)
        (SubstInitFinalDag.keptPipeIds gfd θ pipeIds)
        fd.outerRegionsOfInnerDag fd.outlives
        (fun ρ => (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.pipeVals)
        (fun ρ => SubstInitFinalDag.lowerDagPipeMap gfd.tyParams θ P_ext ρ ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ))
        (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).1 ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals ++
          (outlChildren ρ).flatMap (fun _ => ([] : List LLBCSharp.InternalLink).flatMap LLBCSharp.InternalLink.mainVals) ++
          (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun _ => ([] : List LLBCSharp.InternalLink).flatMap LLBCSharp.InternalLink.pipeVals))
        (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).2 ++
          (SubstInitFinalDag.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ) ++
          (outlChildren ρ).flatMap (fun rs => ([] : List LLBCSharp.InternalLink).flatMap (LLBCSharp.InternalLink.mainProjs rs)) ++
          (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun _ => ([] : List LLBCSharp.InternalLink).flatMap (LLBCSharp.InternalLink.pipeProjs ρ)))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) := by
    rw [buildDagAbsList_map_taintAbsNoPureShr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnoStaticReg_c]
    have hb : (!fd.isPureShrCallee || (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) =
        (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) := by
      cases fd.hasNonStaticMutSignature <;> cases fd.isPureShrCallee <;> rfl
    rw [hb]
    dsimp only; simp only [List.flatMap_nil]
    congr 1 <;> (funext ρ; rw [hnil_fl, hnil_fl]; simp only [List.append_nil])
  have hretShape_c : fd.retTy.staticShapeOk = true := by
    dsimp only [fd]
    rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_retTy]
    exact substGTySym_staticShapeOk_of_validTySubst hval hretShape
  have hparamShape_c : ∀ p ∈ fd.params, p.2.staticShapeOk = true := fun p hp => by
    dsimp only [fd] at hp
    rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_params] at hp
    obtain ⟨gp, hg, rfl⟩ := List.mem_map.mp hp
    exact substGTySym_staticShapeOk_of_validTySubst hval (hparamShape gp hg)
  exact LLBCSharp.FinalSymDagPanic.mk (outlLinks := fun _ => [])
    hdag hself hlenPipe' hnodupAll'
    hpipe₀_c' hlinksValid (fun c hc => (hremMatch c hc).symm) houter_links_c hlinksOrder_c
    (fun _ _ _ hrs => by rw [houtl_nil] at hrs; cases hrs)
    (fun _ _ _ hrs => by rw [houtl_nil] at hrs; cases hrs)
    (fun _ _ _ => rfl)
    (fun _ _ _ hrs => by rw [houtl_nil] at hrs; cases hrs)
    (fun _ _ => by dsimp only; rw [hnil_fl]; rfl)
    (fun _ _ => by dsimp only; rw [hnil_fl]; rfl)
    (SubstPanicFanout.noMutRemEmpty_panic_of_outlivesChildren_nil hparamShape_c hretShape_c houtl_nil)
    hA_sig_dag' hnoStaticReg_c hretShape_c

/-- Every non-`'static` abstraction id in a DAG final state `Ω₁` already belongs to `Ω₀.abs.map RegionAbs.absId`. -/
theorem finalSymDag_absIds_subset_init {fd : LLBCSharp.FunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext₀ A_ext₁ : LLBCSharp.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    {paramVals : List LLBCSharp.Val} {Ω₀ Ω' Ω₁ : LLBCSharp.State}
    (hinit : LLBCSharp.InitSymDag fd absIds A_ext₀ paramVals Ω₀)
    (hfin : LLBCSharp.FinalSymDag fd absIds A_ext₁ Ω₀ Ω' Ω₁) :
    ∀ A ∈ Ω₁.abs, A.isStatic = false → A.absId ∈ Ω₀.abs.map LLBCSharp.RegionAbs.absId := by
  cases hinit with
  | @mk pipeIds₀ A_out₀ P_ext₀ P_out₀ _ A_in₀ _ _ _ _ _ _ _ _ _ _ hA_in _ hndReg _ _ _ _ =>
  cases hfin with
  | @mk pipeIds₁ _ _ _ _ _ _ _ _ _ _ hlenPipe₁ _ hpipe₀ _ _ _ _ _ _ _ _ _ _ _ _ _ hA_sig _ _ _ =>
  intro A hA hnotSt
  rw [LLBCSharp.FunDecl.finalSymState_abs, hA_sig] at hA
  rcases List.mem_append.mp hA with hA_dag | hA_st
  · rcases LLBCSharp.buildDagAbsList_mem_cases hA_dag with ⟨ρ, _, hρ_ni, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · have hndNi : fd.nestedInnerRegionsDag.Nodup := hndReg.filter _
      obtain ⟨id_p, _, hlk⟩ := LLBCSharp.lookupDagAbsId?_mem hlenPipe₁ hndNi hρ_ni
      obtain ⟨i, hi, hρ_eq, hid_eq⟩ := (LLBCSharp.lookupDagAbsId?_some_iff hlenPipe₁ hndNi).mp hlk
      have hzip : (id_p, ρ) ∈ pipeIds₁.zip fd.nestedInnerRegionsDag :=
        List.mem_iff_getElem.mpr ⟨i, by simp [hlenPipe₁, hi], by simp [List.getElem_zip, hid_eq, hρ_eq]⟩
      obtain ⟨B, hB_mem, hB_id, _⟩ := hpipe₀ (id_p, ρ) hzip
      refine List.mem_map.mpr ⟨B, hB_mem, ?_⟩
      dsimp only
      rw [hlk, Option.getD_some, hB_id]
    · have hm := LLBCSharp.buildDagAbsList_mem_main (pipeVals := fun _ => [])
        (pipeProjs := fun ρ => P_ext₀ ρ ++ P_out₀ ρ)
        (mainVals := fun ρ => (A_ext₀ ρ).1 ++ (A_out₀ ρ).1)
        (mainProjs := fun ρ => (A_ext₀ ρ).2 ++ (A_out₀ ρ).2)
        (pipeChildTys := fun _ => []) (outerEdgeTys := fun _ _ => []) (outlivesEdgeTys := fun _ _ => [])
        (outerOf := fd.outerRegionsOfInnerDag) (outlives := fd.outlives)
        (nestedInner := fd.nestedInnerRegionsDag) (absIds := absIds) (pipeIds := pipeIds₀)
        (noPureShr := (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) hρ
      have hm' : _ ∈ A_in₀ := hA_in ▸ List.mem_append_left _ hm
      rw [← LLBCSharp.FunDecl.initSymState_abs fd paramVals A_in₀] at hm'
      exact List.mem_map.mpr ⟨_, hm', rfl⟩
  · obtain ⟨_, rfl⟩ := LLBCSharp.mem_mkStaticOutAbs hA_st
    rw [(LLBCSharp.RegionAbs.isStatic_iff _).mpr rfl] at hnotSt
    cases hnotSt

/-- Whenever some borrow-bearing instantiated `tp` has `tp.outlivesRegions ≠ []`,
    the instantiated concrete `fd.outlives` is non-empty. -/
theorem SubstInitFinalDag.outlives_substGFunDecl_ne_nil
    (gfd : GFunDecl) (θ : TySubst)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    {tp : TyParamDecl}
    (htp : tp ∈ gfd.tyParams)
    (hbor : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true)
    (hne : tp.outlivesRegions ≠ []) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.outlives ≠ [] := by
  intro h0
  rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_outlives] at h0
  simp only [instOutlives, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h0
  have hval_tp := hval tp htp
  rcases SubstInitFinal.allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
      hval_tp.2.2.1 with ⟨hb, _⟩ | ⟨ρ_in, _, hregs_in⟩
  · rw [hb] at hbor; cases hbor
  · have hm := h0.2 tp htp ρ_in (by
      rw [LLBCSharp.Ty.nonStaticRegions_eq_allRegions_of_false (hval.not_containsStatic htp)]
      exact List.mem_eraseDups.mpr (by rw [hregs_in]; exact List.mem_cons_self))
    cases ho : tp.outlivesRegions with
    | nil => exact hne ho
    | cons _ _ => simp [ho] at hm

/-- Either non-empty instantiated `fd.outlives` or an active nested implicit pipe makes
    `¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = [])` hold. -/
theorem SubstInitFinalDag.dag_nonempty_of_substGFunDecl
    (gfd : GFunDecl) (θ : TySubst)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, SubstInitFinalDag.gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : SubstInitFinalDag.gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hexpNoNest : SubstInitFinalDag.explicitNotNestedInMut gfd = true)
    (hact : (substGFunDecl θ gfd).toSymbolicFunDecl.outlives ≠ [] ∨
      ∃ p ∈ gfd.implicitRegions, gfd.outerRegionsOfImplicit p.2 ≠ [] ∧
        (LLBCSharp.toSymbolicTy (θ p.1.id)).hasBorrows = true) :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []) := by
  intro fd hboth
  rcases hact with hout | ⟨⟨tp, r_tp⟩, hm, houter, hbor⟩
  · exact hout hboth.2
  · have hnest_eq := dagNestedInner_substGFunDecl_eq hval hnd_id hnone himp_complete hnodupRegs hnoImpStatic
      hparamTvars hretTvars hparamExp hretExp hparamDag hretDag hparamAdt hretAdt hexpNoNest
    have htp := mem_implicitRegions_unpack hm
    have hval_tp := hval tp htp.1
    rcases SubstInitFinal.allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
        hval_tp.2.2.1 with ⟨hb, _⟩ | ⟨c, _, hregs_c⟩
    · rw [hb] at hbor; cases hbor
    · have hc_in : c ∈ fd.nestedInnerRegionsDag := by
        rw [hnest_eq, List.mem_flatMap]
        have hne : (gfd.outerRegionsOfImplicit r_tp).isEmpty = false := by
          cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty
          · rfl
          · exact absurd (List.isEmpty_iff.mp he) houter
        exact ⟨(tp, r_tp), hm, by simp [hne, hregs_c]⟩
      rw [hboth.1] at hc_in
      cases hc_in

/-- Whenever `fd.nestedInnerRegionsDag` is non-empty, `fd.hasMutSignature = true`. -/
theorem SubstInitFinalDag.hasMutSignature_substGFunDecl_true_of_nestedInner
    {fd : LLBCSharp.FunDecl} {c : LLBC.RegionVar}
    (hc : c ∈ fd.nestedInnerRegionsDag) :
    fd.hasMutSignature = true := by
  have hne : LLBCSharp.outerRegionsOfInnerDag ((fd.params.map Prod.snd).map (fun τ => ("", τ))) fd.retTy c ≠ [] := by
    intro h0
    have hf := (List.mem_filter.mp hc).2
    simp only [LLBCSharp.isNestedInnerRegionDag, List.map_map, Function.comp_def] at hf
    simp only [List.map_map, Function.comp_def] at h0
    simp [h0] at hf
  simp only [LLBCSharp.FunDecl.hasMutSignature, Bool.or_eq_true, List.any_eq_true]
  by_cases hret : fd.retTy.collectNestedOuterRegionsDag c = []
  · by_cases hpar : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = true
    · exact .inl (.inr (List.any_eq_true.mp hpar))
    · exfalso; apply hne
      rw [LLBCSharp.outerRegionsOfInnerDag, SubstInitFinal.eraseDups_eq_nil_iff,
        List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
      refine ⟨fun p hp => ?_, hret⟩
      rw [List.mem_map] at hp
      obtain ⟨τ, hτ, rfl⟩ := hp
      rw [List.mem_map] at hτ
      obtain ⟨⟨x, τ'⟩, hmem, rfl⟩ := hτ
      cases hne_τ : τ'.collectNestedOuterRegionsDag c with
      | nil => simp [hne_τ]
      | cons _ _ =>
        exfalso
        exact hpar (List.any_eq_true.mpr ⟨(x, τ'), hmem,
          hasMutBorrows_true_of_collectNestedOuterRegionsDag_ne_nil c (by simp [hne_τ])⟩)
  · exact .inr (hasMutBorrows_true_of_collectNestedOuterRegionsDag_ne_nil c hret)

private theorem collectNestedOuterRegionsDag_nil_of_hasBorrows_false_dag (c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.collectNestedOuterRegionsDag c = [] := by
  intro τ h
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | ref _ _ _ | refMut _ _ _ => simp [LLBCSharp.Ty.hasBorrows] at h
  | unsafeCell _ ih => exact ih h
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, ih₀ h.1, ih₁ h.2]

private theorem hasNonStaticMutBorrows_true_of_collectNestedOuterRegionsDag_ne_nil_dag (c : LLBC.RegionVar)
    {τ : LLBCSharp.Ty} (hshape : τ.staticShapeOk = true)
    (h : τ.collectNestedOuterRegionsDag c ≠ []) :
    τ.hasNonStaticMutBorrows = true := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ =>
    simp [LLBCSharp.Ty.collectNestedOuterRegionsDag] at h
  | ref ρ τ ih =>
    dsimp only [LLBCSharp.Ty.staticShapeOk] at hshape
    dsimp only [LLBCSharp.Ty.collectNestedOuterRegionsDag] at h
    split at hshape
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hshape
      exact False.elim (h (collectNestedOuterRegionsDag_nil_of_hasBorrows_false_dag c hshape.1))
    · simp only [Bool.and_eq_true] at hshape
      exact ih hshape.2 h
  | unsafeCell τ ih =>
    simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at hshape
    exact ih hshape.2 h
  | refMut ρ τ _ =>
    dsimp only [LLBCSharp.Ty.staticShapeOk] at hshape
    by_cases hst : (ρ == LLBCSharp.staticRegion) = true
    · rw [hst] at hshape
      simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hshape
      exfalso
      apply h
      dsimp only [LLBCSharp.Ty.collectNestedOuterRegionsDag]
      rw [hshape.1, collectNestedOuterRegionsDag_nil_of_hasBorrows_false_dag c hshape.1]
      simp
    · have hne : (ρ != LLBCSharp.staticRegion) = true := by
        cases h0 : ρ == LLBCSharp.staticRegion
        · simp [bne, h0]
        · exact absurd h0 hst
      simp [LLBCSharp.Ty.hasNonStaticMutBorrows, hne]
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at hshape
    by_cases h0 : τ₀.collectNestedOuterRegionsDag c = []
    · have h1 : τ₁.collectNestedOuterRegionsDag c ≠ [] := fun h1 => h (by
        simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, h0, h1])
      simp [LLBCSharp.Ty.hasNonStaticMutBorrows, ih₁ hshape.2 h1]
    · simp [LLBCSharp.Ty.hasNonStaticMutBorrows, ih₀ hshape.1 h0]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at hshape
    by_cases h0 : τ₀.collectNestedOuterRegionsDag c = []
    · have h1 : τ₁.collectNestedOuterRegionsDag c ≠ [] := fun h1 => h (by
        simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, h0, h1])
      simp [LLBCSharp.Ty.hasNonStaticMutBorrows, ih₁ hshape.2 h1]
    · simp [LLBCSharp.Ty.hasNonStaticMutBorrows, ih₀ hshape.1.2 h0]

/-- Whenever `fd.nestedInnerRegionsDag` is non-empty and `fd`'s signature types satisfy
    `Ty.staticShapeOk`, `fd.hasNonStaticMutSignature = true`. -/
theorem SubstInitFinalDag.hasNonStaticMutSignature_substGFunDecl_true_of_nestedInner
    {fd : LLBCSharp.FunDecl} {c : LLBC.RegionVar}
    (hc : c ∈ fd.nestedInnerRegionsDag)
    (hparamShape : ∀ p ∈ fd.params, p.2.staticShapeOk = true)
    (hretShape : fd.retTy.staticShapeOk = true) :
    fd.hasNonStaticMutSignature = true := by
  have hne : LLBCSharp.outerRegionsOfInnerDag ((fd.params.map Prod.snd).map (fun τ => ("", τ))) fd.retTy c ≠ [] := by
    intro h0
    have hf := (List.mem_filter.mp hc).2
    simp only [LLBCSharp.isNestedInnerRegionDag, List.map_map, Function.comp_def] at hf
    simp only [List.map_map, Function.comp_def] at h0
    simp [h0] at hf
  simp only [LLBCSharp.FunDecl.hasNonStaticMutSignature, Bool.or_eq_true, List.any_eq_true]
  by_cases hret : fd.retTy.collectNestedOuterRegionsDag c = []
  · by_cases hpar : fd.params.any (fun (_, τ) => τ.hasNonStaticMutBorrows) = true
    · exact .inl (.inr (List.any_eq_true.mp hpar))
    · exfalso; apply hne
      rw [LLBCSharp.outerRegionsOfInnerDag, SubstInitFinal.eraseDups_eq_nil_iff,
        List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
      refine ⟨fun p hp => ?_, hret⟩
      rw [List.mem_map] at hp
      obtain ⟨τ, hτ, rfl⟩ := hp
      rw [List.mem_map] at hτ
      obtain ⟨⟨x, τ'⟩, hmem, rfl⟩ := hτ
      cases hne_τ : τ'.collectNestedOuterRegionsDag c with
      | nil => simp [hne_τ]
      | cons _ _ =>
        exfalso
        exact hpar (List.any_eq_true.mpr ⟨(x, τ'), hmem,
          hasNonStaticMutBorrows_true_of_collectNestedOuterRegionsDag_ne_nil_dag c
            (hparamShape (x, τ') hmem) (by simp [hne_τ])⟩)
  · exact .inr (hasNonStaticMutBorrows_true_of_collectNestedOuterRegionsDag_ne_nil_dag c hretShape hret)

/-- Assemble `BorrowChecksSafeNested` from instantiated Stage 2b `BorrowChecksSemDag`
    whenever `fd.outlives ≠ []` (or `fd.isStage1bNested2Sig = false`). -/
theorem SubstInitFinalDag.borrowChecksSafeNested_of_subst_dag
    {Eff : LeanDev.ITree.Effect} {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv Eff}
    {fSem : LLBCSharp.FnSem Eff}
    (gfd : GFunDecl) (θ : TySubst)
    (hnot1b : (substGFunDecl θ gfd).toSymbolicFunDecl.isStage1bNested2Sig = false)
    (hdag : LLBCSharp.BorrowChecksSemDag prog fnEnv
      (substGFunDecl θ gfd).toSymbolicFunDecl fSem) :
    BorrowChecksSafeNested prog fnEnv
      (substGFunDecl θ gfd).toSymbolicFunDecl fSem :=
  borrowChecksSafeNested_of_dag_compiled hnot1b hdag

end DagTopLowering

end LeanDev.LLBCSharp.Generic

