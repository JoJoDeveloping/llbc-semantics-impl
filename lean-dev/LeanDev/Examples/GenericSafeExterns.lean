import LeanDev.LLBCSharp.Generic.Decls
import LeanDev.LLBCSharp.Generic.GenDerivs
import LeanDev.LLBCSharp.Generic.SubstInitFinal
import LeanDev.Examples.Lib.Cell
import LeanDev.Examples.Lib.MutexGuard
import LeanDev.Examples.Lib.MemSwap
import LeanDev.LinkedProgNested

/-!
# Generic Safe Externs, 20 Monomorphized Declarations, & Concrete Callers (`Examples/GenericSafeExterns.lean`)

Stage 3 concrete extern & caller harness foundation connecting `Generic/Decls.lean` and
`Generic/GenDerivs.lean` to concrete `MutexGuardLib`, `CellLib`, and `MemSwapLib` externs:
1. `substGFunSig_gMemSwapSig_eq` & combined `MgCellS` / `mgCellAdtEnv` / `mgCellMagicSpecs`.
2. Parametric & concrete `ExternFunNested` tables (`mgExternFunsOf`, `swapViaGuardsExternsOf`,
   `cellExternFunsInt`, `swapViaGuardsCellExterns`, `swapViaGuardsMutexExterns`) with
   `WellFormed` and `ExternFnBodySoundNested` proofs.
3. All 20 concrete monomorphized `SafeFunDecl` / `LLBC.FunDecl` definitions computed via
   `substGFunDecl` from the 5 flagship `GFunDecl`s, plus decidable `tvarIn`, `explicitRegsIn`,
   `adtTyArgsNoBorrows`, `noMutAroundBorrows`, `remSlotTysForSubst`, and signature `WellFormed` proofs.
4. Concrete caller `LLBC.FunDecl` definitions and `WellFormed` proofs exercising `id`, `swap`,
   `choose`, `f_mut2`, and `swap_via_guards` across `Int`, `&'2 mut Int`, `Cell<Int>`,
   `Mutex<Int>`, and `MutexGuard<'2, Int>`.
-/

namespace LeanDev.LLBC.GenericSafeExterns

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic
open LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.LLBC.CellLib
open LeanDev.LLBC.MutexGuardLib
open LeanDev.LLBC.MemSwapLib
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Extern Signature Lowering & Combined `MutexGuard + Cell` Ghost/ADT Stack -/

theorem substGFunSig_gMemSwapSig_eq (τ : LLBC.Ty) (hnb : τ.hasBorrows = false) :
    substGFunSig (fun _ => τ) gMemSwapSig = memSwapSigOf τ := by
  have har := allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ hnb
  simp [substGFunSig, gMemSwapSig, instRegions, instOutlives, dedupRegionsAux,
    LLBCSharp.Ty.nonStaticRegions, har, substGTy, memSwapSigOf]

theorem substGFunSigList_gMutexGuardExternSigs_eq (τ : LLBC.Ty) (hnb : τ.hasBorrows = false) :
    gMutexGuardExternSigs.map (substGFunSig (fun _ => τ)) =
      [mutexLockSigOf τ, guardDerefMutSigOf τ, guardDropSigOf τ, memSwapSigOf τ] := by
  simp only [gMutexGuardExternSigs, List.map_cons, List.map_nil,
    substGFunSig_gMutexLockSig_eq τ hnb, substGFunSig_gGuardDerefMutSig_eq τ hnb,
    substGFunSig_gGuardDropSig_eq τ hnb, substGFunSig_gMemSwapSig_eq τ hnb]

/-- Combined `BundledGFunctors` extending `LLBCS` (`0..12`) with `MutexGuard` (`13..17`) and `Cell` (`18`). -/
def MgCellS : BundledGFunctors :=
  extendLLBCS
    [⟨MutexGuardRdF⟩, ⟨MutexParkF⟩, ⟨Mutex3StateF⟩, ⟨MutexGuardStateF⟩, ⟨MutexGuardShrValF⟩,
     ⟨CellModelF⟩]

instance instLLBCBaseGpreS_MgCellS : LLBC.Iris.LLBCBaseGpreS .hasLC MgCellS :=
  instLLBCBaseGpreS_extendLLBCS _

instance instMutexGuardGpreS_MgCellS : MutexGuardGpreS MgCellS where
  mutexGuardRdElem     := ⟨⟨13, rfl⟩⟩
  mutexParkElem        := ⟨14, rfl⟩
  mutex3StateElem      := ⟨15, rfl⟩
  mutexGuardStateElem  := ⟨16, rfl⟩
  mutexGuardShrValElem := ⟨17, rfl⟩

instance instCellGpreS_MgCellS : CellGpreS MgCellS where
  cellElem := ⟨18, rfl⟩

section MgCellAdtAndSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]

/-- Combined open `SemAdtEnv` interpreting `Mutex<T>`, `MutexGuard<'ρ, T>`, and `Cell<T>`. -/
def mgCellAdtEnv [MutexGuardGpreS GF] [CellGpreS GF] : LLBC.Iris.SemAdtEnv hlc GF
  | s, args =>
    match args with
    | [(τ', _I_T)] =>
      match s.typeArgs, s.regionArgs with
      | .cons τ .nil, [] =>
        if hτ : s = mutexSpec τ then
          cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hτ.symm) (mutex3SemAdtEntry τ _I_T)
        else if hτ' : s = cellSpec τ ∧ τ' = τ then
          hτ'.1 ▸ cellSemAdtEntry τ _I_T
        else LLBC.Iris.SemAdtEntry.empty s
      | .cons τ .nil, [ρ] =>
        if hτ : s = mutexGuardSpec ρ τ then
          cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hτ.symm) (mutexGuardSemAdtEntry ρ τ _I_T)
        else LLBC.Iris.SemAdtEntry.empty s
      | _, _ => LLBC.Iris.SemAdtEntry.empty s
    | _ => LLBC.Iris.SemAdtEntry.empty s

theorem mgCellAdtEnv_wf [MutexGuardGpreS GF] [CellGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (mgCellAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries _

theorem mgCellAdtEnv_hasMutexGuardAdtEnv [MutexGuardGpreS GF] [CellGpreS GF] :
    HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) (mgCellAdtEnv (hlc := hlc) (GF := GF)) := by
  constructor
  · intro τ
    rw [LLBC.Iris.evalAdtSpecSem_eq]
    dsimp only [mgCellAdtEnv, LLBC.Iris.evalTyListSem]
    have hta : (mutexSpec τ).typeArgs = .cons τ .nil := rfl
    have hra : (mutexSpec τ).regionArgs = [] := rfl
    rw [hta, hra]
    dsimp only [LLBC.Iris.evalTyListSem]
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
    exact cast_eq _ _
  · intro ρ τ
    rw [LLBC.Iris.evalAdtSpecSem_eq]
    dsimp only [mgCellAdtEnv, LLBC.Iris.evalTyListSem]
    have hta : (mutexGuardSpec ρ τ).typeArgs = .cons τ .nil := rfl
    have hra : (mutexGuardSpec ρ τ).regionArgs = [ρ] := rfl
    rw [hta, hra]
    dsimp only [LLBC.Iris.evalTyListSem]
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
    exact cast_eq _ _

theorem mgCellAdtEnv_hasCellAdtEnv [MutexGuardGpreS GF] [CellGpreS GF] :
    HasCellAdtEnv (mgCellAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [mgCellAdtEnv, LLBC.Iris.evalTyListSem]
  have hta : (cellSpec τ).typeArgs = .cons τ .nil := rfl
  have hra : (cellSpec τ).regionArgs = [] := rfl
  rw [hta, hra]
  dsimp only [LLBC.Iris.evalTyListSem]
  have hne : cellSpec τ ≠ mutexSpec τ := by
    intro h
    have hnm := congrArg LLBC.AdtSpec.name h
    change ("Cell" : String) = "Mutex" at hnm
    exact absurd hnm (by decide)
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  exact dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)

/-- Dynamic `GF`-polymorphic wrapper around `mgCellAdtEnv` for `LinkedProgNested.adtEnv`. -/
noncomputable def dynMgCellAdtEnv : LLBC.Iris.SemAdtEnv hlc GF :=
  @dite _ (Nonempty (MutexGuardGpreS GF × CellGpreS GF)) (Classical.propDecidable _)
    (fun h =>
      let pair := Classical.choice h
      @mgCellAdtEnv hlc GF _ pair.1 pair.2)
    (fun _ => LLBC.Iris.SemAdtEnv.empty)

theorem dynMgCellAdtEnv_wf :
    LLBC.Iris.WellFormedSemAdtEnv (dynMgCellAdtEnv (hlc := hlc) (GF := GF)) := by
  unfold dynMgCellAdtEnv
  by_cases h : Nonempty (MutexGuardGpreS GF × CellGpreS GF)
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact @mgCellAdtEnv_wf hlc GF _ (Classical.choice h).1 (Classical.choice h).2
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem dynMgCellAdtEnv_eq (h : Nonempty (MutexGuardGpreS GF × CellGpreS GF)) :
    let pair := Classical.choice h
    letI : MutexGuardGpreS GF := pair.1
    letI : CellGpreS GF := pair.2
    dynMgCellAdtEnv (hlc := hlc) (GF := GF) = mgCellAdtEnv (hlc := hlc) (GF := GF) := by
  unfold dynMgCellAdtEnv
  rw [dite_eq_left_of_eq_true (eq_true h)]

/-- Combined `SpecE` `MagicSpecs` serving `"mutex3"`, `"mutexguard"`, and `"cell"`. -/
def mgCellMagicSpecs [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [MutexGuardGpreS GF] [CellGpreS GF] (γt : LLBC.ThreadId) : MagicSpecs GF SpecE :=
  MagicSpecs.ofDomains fun dom =>
    if dom = "mutex3" then mutex3MagicSpecs γt
    else if dom = "mutexguard" then MagicSpecs.ofHoare (E := SpecE) (mutexGuardMagicSpec γt)
    else if dom = "cell" then cellMagicSpecs γt
    else MagicSpecs.empty

omit [LLBC.Iris.LLBCBaseGS hlc GF] in
theorem mgCellMagicSpecs_hasMutexGuardMagicSpecs [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] [CellGpreS GF] :
    HasMutexGuardMagicSpecs (mgCellMagicSpecs (hlc := hlc) (GF := GF)) := by
  constructor
  · intro γt c M Ψ hc
    dsimp only [mgCellMagicSpecs, MagicSpecs.ofDomains]
    rw [hc]; simp only [↓reduceIte]
    exact BI.entails_refl
  · intro γt c M Ψ hc
    dsimp only [mgCellMagicSpecs, MagicSpecs.ofDomains]
    rw [hc]
    have hne : (("mutexguard" : String) = "mutex3") = False := by decide
    simp only [hne, ↓reduceIte]
    exact BI.entails_refl

omit [LLBC.Iris.LLBCBaseGS hlc GF] in
theorem mgCellMagicSpecs_hasCellMagicSpecs [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] [CellGpreS GF] :
    HasCellMagicSpecs (mgCellMagicSpecs (hlc := hlc) (GF := GF)) := by
  refine hasCellMagicSpecs_ofDomains (hlc := hlc) (GF := GF)
    (fun γt dom =>
      if dom = "mutex3" then mutex3MagicSpecs γt
      else if dom = "mutexguard" then MagicSpecs.ofHoare (E := SpecE) (mutexGuardMagicSpec γt)
      else if dom = "cell" then cellMagicSpecs γt
      else MagicSpecs.empty) ?_
  intro γt
  have h1 : (("cell" : String) = "mutex3") = False := by decide
  have h2 : (("cell" : String) = "mutexguard") = False := by decide
  simp only [h1, h2, ↓reduceIte]

omit [LLBC.Iris.LLBCBaseGS hlc GF] in
theorem mgCellMagicSpecs_mutexGuardMagicSpecsIn [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] [CellGpreS GF] (γt : LLBC.ThreadId) :
    MutexGuardMagicSpecsIn γt (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) := by
  constructor
  · intro c M Ψ hc
    dsimp only [mgCellMagicSpecs, MagicSpecs.ofDomains]
    rw [hc]; simp only [↓reduceIte]
    exact BI.entails_refl
  · intro c M Ψ hc
    dsimp only [mgCellMagicSpecs, MagicSpecs.ofDomains]
    rw [hc]
    have hne : (("mutexguard" : String) = "mutex3") = False := by decide
    simp only [hne, ↓reduceIte]
    exact BI.entails_refl

omit [LLBC.Iris.LLBCBaseGS hlc GF] in
theorem mgCellMagicSpecs_cellMagicSpecsIn [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] [CellGpreS GF] (γt : LLBC.ThreadId) :
    CellMagicSpecsIn γt (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) := by
  refine cellMagicSpecsIn_ofDomains γt _ ?_
  have h1 : (("cell" : String) = "mutex3") = False := by decide
  have h2 : (("cell" : String) = "mutexguard") = False := by decide
  simp only [h1, h2, ↓reduceIte]

end MgCellAdtAndSpecs

/-! ## Section 2: Parametric & Concrete Extern Packs (`WellFormed` & `ExternFnBodySoundNested`) -/

private theorem hasSelfNestedMut_false_of_hasBorrows_false {τ : LLBCSharp.Ty}
    (h : τ.hasBorrows = false) : τ.hasSelfNestedMut = false := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair _ _ ih0 ih1 | sum _ _ ih0 ih1 =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, ih0 h.1, ih1 h.2]
  | unsafeCell _ ih =>
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact ih h
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at h

private theorem toSymbolicTy_allRegions : ∀ τ : LLBC.Ty, (toSymbolicTy τ).allRegions = τ.allRegions
  | .bool | .int | .unit | .rawPtr _ | .adt _ => rfl
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
    simp [toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions,
      toSymbolicTy_allRegions τ₀, toSymbolicTy_allRegions τ₁]
  | .ref _ τ | .refMut _ τ => by
    simp [toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions, toSymbolicTy_allRegions τ]
  | .unsafeCell τ => by
    simp [toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions, toSymbolicTy_allRegions τ]

private theorem llbcTy_allRegions_eq_nil_of_hasBorrows_false (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false) :
    τ.allRegions = [] :=
  (toSymbolicTy_allRegions τ).symm.trans (allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ ht_hb)

private theorem llbcTy_containsStatic_false_of_hasBorrows_false (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false) :
    τ.containsRegion LLBCSharp.staticRegion = false := by
  rw [LLBCSharp.llbcTyContainsRegion_eq_ofLLBCTy]
  refine LLBCSharp.Ty.containsRegion_false_of_hasBorrows_false LLBCSharp.staticRegion ?_
  rwa [← LLBCSharp.llbcTyHasBorrows_eq_ofLLBCTy]

private theorem mutex3NewExtern_isFlatWF (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false) (name : String) :
    (mutex3NewExternOf τ name).isFlatWF = true := by
  have hnb := (hasBorrows_toSymbolicTy τ).trans ht_hb
  have har := allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ ht_hb
  have har_llbc := llbcTy_allRegions_eq_nil_of_hasBorrows_false τ ht_hb
  have hsnm := hasSelfNestedMut_false_of_hasBorrows_false hnb
  have hsh := LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hnb
  have hcr_l := llbcTy_containsStatic_false_of_hasBorrows_false τ ht_hb
  simp [ExternFun.isFlatWF, mutex3NewExternOf, ExternFun.ofFnLean, mutexNewSigOf,
    LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.regionsStaticWF,
    LLBCSharp.Ty.staticShapeOk, LLBC.AdtSpec.containsRegion,
    LLBC.TyList.containsRegion, LLBCSharp.Ty.nonStaticRegions, LLBCSharp.Stmt.staticShapeOk,
    LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.hasSelfNestedMut, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.allRegions, LLBC.AdtSpec.allRegions, LLBC.TyList.allRegions, mutexSpec,
    har, har_llbc, LLBCSharp.Ty.hasSelfNestedMut, hsnm, hsh, hcr_l]

private theorem mutex3IntoInnerExtern_isFlatWF (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false) (name : String) :
    (mutex3IntoInnerExternOf τ name).isFlatWF = true := by
  have hnb := (hasBorrows_toSymbolicTy τ).trans ht_hb
  have har := allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ ht_hb
  have har_llbc := llbcTy_allRegions_eq_nil_of_hasBorrows_false τ ht_hb
  have hsnm := hasSelfNestedMut_false_of_hasBorrows_false hnb
  have hsh := LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hnb
  have hcr_l := llbcTy_containsStatic_false_of_hasBorrows_false τ ht_hb
  simp [ExternFun.isFlatWF, mutex3IntoInnerExternOf, ExternFun.ofFnLean, mutexIntoInnerSigOf,
    LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.regionsStaticWF,
    LLBCSharp.Ty.staticShapeOk, LLBC.AdtSpec.containsRegion,
    LLBC.TyList.containsRegion, LLBCSharp.Ty.nonStaticRegions, LLBCSharp.Stmt.staticShapeOk,
    LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.hasSelfNestedMut, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.allRegions, LLBC.AdtSpec.allRegions, LLBC.TyList.allRegions, mutexSpec,
    har, har_llbc, LLBCSharp.Ty.hasSelfNestedMut, hsnm, hsh, hcr_l]

private theorem mutex3LockExtern_isFlatWF (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false) (name : String) :
    (mutex3LockExternOf τ hnb name).isFlatWF = true := by
  have har_llbc := llbcTy_allRegions_eq_nil_of_hasBorrows_false τ ht_hb
  have hcr_l := llbcTy_containsStatic_false_of_hasBorrows_false τ ht_hb
  simp [ExternFun.isFlatWF, mutex3LockExternOf, ExternFun.ofFnLean, mutexLockSigOf,
    LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.regionsStaticWF,
    LLBCSharp.Ty.staticShapeOk, LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion,
    LLBC.TyList.containsRegion, LLBCSharp.Ty.nonStaticRegions, LLBCSharp.Stmt.staticShapeOk,
    LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.isNestedInnerRegion,
    LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions,
    LLBCSharp.hasSelfNestedMut, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions,
    LLBC.AdtSpec.allRegions, LLBC.TyList.allRegions, mutexSpec, mutexGuardSpec, har_llbc,
    LLBCSharp.Ty.hasSelfNestedMut, hcr_l]

private theorem guardDerefExtern_isFlatWF (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false) (name : String) :
    (guardDerefExternOf τ hnb name).isFlatWF = true := by
  have har := allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ ht_hb
  have har_llbc := llbcTy_allRegions_eq_nil_of_hasBorrows_false τ ht_hb
  have hcor := (hasBorrows_false_sym_helpers hnb).1
  have hsnm := hasSelfNestedMut_false_of_hasBorrows_false hnb
  have hsh := LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hnb
  have hcr := LLBCSharp.Ty.containsRegion_false_of_hasBorrows_false LLBCSharp.staticRegion hnb
  have hcr_l := llbcTy_containsStatic_false_of_hasBorrows_false τ ht_hb
  have hne1 : LLBCSharp.staticRegion ≠ 1 := by decide
  simp [ExternFun.isFlatWF, guardDerefExternOf, ExternFun.ofFnLean, guardDerefSigOf,
    LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.regionsStaticWF,
    LLBCSharp.Ty.staticShapeOk, LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion,
    LLBC.TyList.containsRegion, LLBCSharp.Ty.nonStaticRegions, LLBCSharp.Stmt.staticShapeOk,
    LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.isNestedInnerRegion,
    LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions, hcor,
    LLBCSharp.hasSelfNestedMut, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions,
    LLBC.AdtSpec.allRegions, LLBC.TyList.allRegions, mutexGuardSpec, har, har_llbc,
    LLBCSharp.Ty.hasSelfNestedMut, hsnm, hsh, hcr, hcr_l, hne1, hne1.symm]

private theorem guardDropExtern_isFlatWF (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false) (name : String) :
    (guardDropExternOf τ hnb name).isFlatWF = true := by
  have har_llbc := llbcTy_allRegions_eq_nil_of_hasBorrows_false τ ht_hb
  have hcr_l := llbcTy_containsStatic_false_of_hasBorrows_false τ ht_hb
  simp [ExternFun.isFlatWF, guardDropExternOf, ExternFun.ofFnLean, guardDropSigOf,
    LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.regionsStaticWF,
    LLBCSharp.Ty.staticShapeOk, LLBC.AdtSpec.containsRegion,
    LLBC.TyList.containsRegion, LLBCSharp.Ty.nonStaticRegions, LLBCSharp.Stmt.staticShapeOk,
    LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.isNestedInnerRegion,
    LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions,
    LLBCSharp.hasSelfNestedMut, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions,
    LLBC.AdtSpec.allRegions, LLBC.TyList.allRegions, mutexGuardSpec, har_llbc,
    LLBCSharp.Ty.hasSelfNestedMut, hcr_l]

private theorem memSwapExtern_isFlatWF (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false) (name : String) :
    (memSwapExternOf (Eff := SpecE) τ name).isFlatWF = true := by
  have hnb := (hasBorrows_toSymbolicTy τ).trans ht_hb
  have har := allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ ht_hb
  have hcor := (hasBorrows_false_sym_helpers hnb).1
  have hsnm := hasSelfNestedMut_false_of_hasBorrows_false hnb
  have hsh := LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hnb
  have hcr := LLBCSharp.Ty.containsRegion_false_of_hasBorrows_false LLBCSharp.staticRegion hnb
  have hne1 : LLBCSharp.staticRegion ≠ 1 := by decide
  simp [ExternFun.isFlatWF, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.regionsStaticWF,
    LLBCSharp.Ty.staticShapeOk, LLBCSharp.Ty.nonStaticRegions, LLBCSharp.Stmt.staticShapeOk,
    LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.isNestedInnerRegion,
    LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions, hcor,
    LLBCSharp.hasSelfNestedMut, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, har,
    LLBCSharp.Ty.hasSelfNestedMut, hnb, hsnm, hsh, hcr, hne1, hne1.symm]

/-- Parametric 6-extern `Mutex<T>` / `MutexGuard<'0, T>` table for any borrow-free `τ`. -/
def mgExternFunsOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false := by rfl)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = false := by intro _; rfl) :
    List (ExternFunNested SpecE) :=
  [ (mutex3NewExternOf τ "mutex_new").toNested,
    (mutex3IntoInnerExternOf τ "mutex_into_inner").toNested,
    (mutex3LockExternOf τ hnb "mutex_lock").toNested,
    guardDerefMutExternOf τ hnb "guard_deref_mut" ht_hb ht_cr,
    (guardDerefExternOf τ hnb "guard_deref").toNested,
    (guardDropExternOf τ hnb "guard_drop").toNested ]

theorem mgExternFunsOf_wf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false := by rfl)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = false := by intro _; rfl)
    (hwf : funDeclNestedSigWF (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub = true := by decide) :
    ∀ ef ∈ mgExternFunsOf τ hnb ht_hb ht_cr, ef.WellFormed := by
  intro ef hef
  simp only [mgExternFunsOf, List.mem_cons, List.not_mem_nil, or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ExternFun.toNested_wellFormed (mutex3NewExtern_wf τ "mutex_new")
      (mutex3NewExtern_isFlatWF τ ht_hb "mutex_new")
  · exact ExternFun.toNested_wellFormed (mutex3IntoInnerExtern_wf τ "mutex_into_inner")
      (mutex3IntoInnerExtern_isFlatWF τ ht_hb "mutex_into_inner")
  · exact ExternFun.toNested_wellFormed (mutex3LockExtern_wf τ hnb "mutex_lock")
      (mutex3LockExtern_isFlatWF τ hnb ht_hb "mutex_lock")
  · exact guardDerefMutExtern_wf τ hnb "guard_deref_mut" ht_hb ht_cr hwf
  · exact ExternFun.toNested_wellFormed (guardDerefExtern_wf τ hnb "guard_deref")
      (guardDerefExtern_isFlatWF τ hnb ht_hb "guard_deref")
  · exact ExternFun.toNested_wellFormed (guardDropExtern_wf τ hnb "guard_drop")
      (guardDropExtern_isFlatWF τ hnb ht_hb "guard_drop")

theorem mgExternFunsOf_sound {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProgNested SpecE} (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (hsend : τ.isSend = true := by rfl)
    (ht_hb : τ.hasBorrows = false := by rfl)
    (ht_nr : llbcTyHasNoRegions τ = true := by rfl)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = false := by intro _; rfl)
    (hsub : ∀ ef ∈ mgExternFunsOf τ hnb ht_hb ht_cr, ef ∈ lp.externFuns)
    (hnd : (lp.allSigs.map (·.name)).Nodup)
    (hadt : HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
      HasMutexGuardMagicSpecs (hlc := hlc) (GF := GF) MSpecs) :
    ∀ ef ∈ mgExternFunsOf τ hnb ht_hb ht_cr,
      let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
      @ExternFnBodySoundNested hlc st GF _ SpecE MSpecs lp ef := by
  intro ef hef
  have hmem_lp : ef ∈ lp.externFuns := hsub ef hef
  have hnd_ext : (lp.externFuns.map (fun e => e.sig.name)).Nodup :=
    (List.nodup_append.mp (by simpa [LinkedProgNested.allSigs, List.map_append,
      List.map_map, Function.comp_def] using hnd)).2.1
  simp only [mgExternFunsOf, List.mem_cons, List.not_mem_nil, or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl | rfl
  · refine externFnBodySound_toNested_leaf_of_mem
      (mutex3NewExtern_isFlatWF τ ht_hb "mutex_new") hnd hmem_lp ?_
    exact mutex3New_externFnBodySound hadt τ hsend hnb rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem
      (mutex3IntoInnerExtern_isFlatWF τ ht_hb "mutex_into_inner") hnd hmem_lp ?_
    exact mutex3IntoInner_externFnBodySound hadt τ hnb rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem
      (mutex3LockExtern_isFlatWF τ hnb ht_hb "mutex_lock") hnd hmem_lp ?_
    exact mutex3Lock_externFnBodySound hadt τ hnb rfl hm
  · exact guardDerefMut_externFnBodySoundNested hadt τ hnb ht_nr ht_hb ht_cr
      (LinkedProgNested.fnEnv_extern lp hnd_ext hmem_lp) hm
  · refine externFnBodySound_toNested_leaf_of_mem
      (guardDerefExtern_isFlatWF τ hnb ht_hb "guard_deref") hnd hmem_lp ?_
    exact guardDeref_externFnBodySound hadt τ hnb ht_nr rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem
      (guardDropExtern_isFlatWF τ hnb ht_hb "guard_drop") hnd hmem_lp ?_
    exact guardDrop_externFnBodySound hadt τ hnb ht_nr rfl hm

/-- Combined `MutexGuard + MemSwap` extern table for `swap_via_guards<'0, T>` callers. -/
def swapViaGuardsExternsOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false := by rfl)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = false := by intro _; rfl) :
    List (ExternFunNested SpecE) :=
  mgExternFunsOf τ hnb ht_hb ht_cr ++ [(memSwapExternOf τ "mem_swap").toNested]

theorem swapViaGuardsExternsOf_wf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false := by rfl)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = false := by intro _; rfl)
    (hwf_dm : funDeclNestedSigWF (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub = true := by decide) :
    ∀ ef ∈ swapViaGuardsExternsOf τ hnb ht_hb ht_cr, ef.WellFormed := by
  intro ef hef
  simp only [swapViaGuardsExternsOf, List.mem_append, List.mem_singleton] at hef
  rcases hef with hmg | rfl
  · exact mgExternFunsOf_wf τ hnb ht_hb ht_cr hwf_dm ef hmg
  · exact ExternFun.toNested_wellFormed (memSwapExternOf_wellFormed τ "mem_swap")
      (memSwapExtern_isFlatWF τ ht_hb "mem_swap")

theorem swapViaGuardsExternsOf_sound {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProgNested SpecE} (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (hsend : τ.isSend = true := by rfl)
    (ht_hb : τ.hasBorrows = false := by rfl)
    (ht_nr : llbcTyHasNoRegions τ = true := by rfl)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = false := by intro _; rfl)
    (hsub : ∀ ef ∈ swapViaGuardsExternsOf τ hnb ht_hb ht_cr, ef ∈ lp.externFuns)
    (hnd : (lp.allSigs.map (·.name)).Nodup)
    (hadt : HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
      HasMutexGuardMagicSpecs (hlc := hlc) (GF := GF) MSpecs) :
    ∀ ef ∈ swapViaGuardsExternsOf τ hnb ht_hb ht_cr,
      let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
      @ExternFnBodySoundNested hlc st GF _ SpecE MSpecs lp ef := by
  intro ef hef
  simp only [swapViaGuardsExternsOf, List.mem_append, List.mem_singleton] at hef
  rcases hef with hmg | rfl
  · exact mgExternFunsOf_sound τ hnb hsend ht_hb ht_nr ht_cr
      (fun e he => hsub e (List.mem_append_left _ he)) hnd hadt hm ef hmg
  · refine externFnBodySound_toNested_leaf_of_mem
      (memSwapExtern_isFlatWF τ ht_hb "mem_swap") hnd
      (hsub _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))) ?_
    exact memSwapExternOf_externFnBodySound MSpecs τ ht_hb rfl

/-- Standard 5-extern `Cell<Int>` table (`cell_new`, `cell_into_inner`, `cell_get`, `cell_set`, `cell_replace`). -/
def cellExternFunsInt : List (ExternFunNested SpecE) :=
  [ (cellNewExternOf .int "cell_new").toNested,
    (cellIntoInnerExternOf .int "cell_into_inner").toNested,
    (cellGetExternOf .int rfl "cell_get").toNested,
    (cellSetExternOf .int rfl "cell_set").toNested,
    (cellReplaceExternOf .int rfl "cell_replace").toNested ]

theorem cellExternFunsInt_wf : ∀ ef ∈ cellExternFunsInt, ef.WellFormed := by
  intro ef hef
  simp only [cellExternFunsInt, List.mem_cons, List.not_mem_nil, or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl
  · exact ExternFun.toNested_wellFormed (cellNew_wellFormed .int "cell_new") (by decide)
  · exact ExternFun.toNested_wellFormed (cellIntoInner_wellFormed .int "cell_into_inner") (by decide)
  · exact ExternFun.toNested_wellFormed (cellGet_wellFormed .int rfl "cell_get") (by decide)
  · exact ExternFun.toNested_wellFormed (cellSet_wellFormed .int rfl "cell_set") (by decide)
  · exact ExternFun.toNested_wellFormed (cellReplace_wellFormed .int rfl "cell_replace") (by decide)

theorem cellExternFunsInt_sound {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF]
    {lp : LinkedProgNested SpecE}
    (hsub : ∀ ef ∈ cellExternFunsInt, ef ∈ lp.externFuns)
    (hnd : (lp.allSigs.map (·.name)).Nodup)
    (hadt : HasCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
      HasCellMagicSpecs (hlc := hlc) (GF := GF) MSpecs) :
    ∀ ef ∈ cellExternFunsInt,
      let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
      @ExternFnBodySoundNested hlc st GF _ SpecE MSpecs lp ef := by
  intro ef hef
  have hmem_lp : ef ∈ lp.externFuns := hsub ef hef
  simp only [cellExternFunsInt, List.mem_cons, List.not_mem_nil, or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd hmem_lp ?_
    exact cellNew_externFnBodySound .int rfl rfl hadt hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd hmem_lp ?_
    exact cellIntoInner_externFnBodySound .int rfl rfl hadt hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd hmem_lp ?_
    exact cellGet_externFnBodySound .int rfl rfl rfl hadt hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd hmem_lp ?_
    exact cellSet_externFnBodySound .int rfl rfl hadt hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd hmem_lp ?_
    exact cellReplace_externFnBodySound .int rfl rfl hadt hm

/-- Combined extern table for `swap_via_guards<'0, Cell<Int>>` + `cell_*<Int>` callers. -/
def swapViaGuardsCellExterns : List (ExternFunNested SpecE) :=
  swapViaGuardsExternsOf (.adt (cellSpec .int)) rfl rfl (fun _ => rfl) ++ cellExternFunsInt

theorem swapViaGuardsCellExterns_wf : ∀ ef ∈ swapViaGuardsCellExterns, ef.WellFormed := by
  intro ef hef
  simp only [swapViaGuardsCellExterns, List.mem_append] at hef
  rcases hef with hmg | hc
  · exact swapViaGuardsExternsOf_wf (.adt (cellSpec .int)) rfl rfl (fun _ => rfl)
      (by decide) ef hmg
  · exact cellExternFunsInt_wf ef hc

theorem swapViaGuardsCellExterns_sound {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF] [CellGpreS GF]
    {lp : LinkedProgNested SpecE}
    (hext : lp.externFuns = swapViaGuardsCellExterns)
    (hnd : (lp.allSigs.map (·.name)).Nodup)
    (hadt_mg : HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (hadt_cell : HasCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm_mg :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
      HasMutexGuardMagicSpecs (hlc := hlc) (GF := GF) MSpecs)
    (hm_cell :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
      HasCellMagicSpecs (hlc := hlc) (GF := GF) MSpecs) :
    ∀ ef ∈ lp.externFuns,
      let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
      @ExternFnBodySoundNested hlc st GF _ SpecE MSpecs lp ef := by
  intro ef hef
  rw [hext] at hef
  simp only [swapViaGuardsCellExterns, List.mem_append] at hef
  rcases hef with hmg | hc
  · exact swapViaGuardsExternsOf_sound (.adt (cellSpec .int)) rfl rfl rfl rfl (fun _ => rfl)
      (fun e he => by rw [hext]; exact List.mem_append_left _ he) hnd hadt_mg hm_mg ef hmg
  · exact cellExternFunsInt_sound
      (fun e he => by rw [hext]; exact List.mem_append_right _ he) hnd hadt_cell hm_cell ef hc

/-- Combined extern table for `swap_via_guards<'0, Mutex<Int>>` + inner `mutex_{new,into_inner}_int` callers. -/
def swapViaGuardsMutexExterns : List (ExternFunNested SpecE) :=
  swapViaGuardsExternsOf (.adt (mutexSpec .int)) rfl rfl (fun _ => rfl) ++
    [ (mutex3NewExternOf .int "mutex_new_int").toNested,
      (mutex3IntoInnerExternOf .int "mutex_into_inner_int").toNested ]

theorem swapViaGuardsMutexExterns_wf : ∀ ef ∈ swapViaGuardsMutexExterns, ef.WellFormed := by
  intro ef hef
  simp only [swapViaGuardsMutexExterns, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hef
  rcases hef with hmg | (rfl | rfl)
  · exact swapViaGuardsExternsOf_wf (.adt (mutexSpec .int)) rfl rfl (fun _ => rfl)
      (by decide) ef hmg
  · exact ExternFun.toNested_wellFormed (mutex3NewExtern_wf .int "mutex_new_int") (by decide)
  · exact ExternFun.toNested_wellFormed (mutex3IntoInnerExtern_wf .int "mutex_into_inner_int") (by decide)

theorem swapViaGuardsMutexExterns_sound {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProgNested SpecE}
    (hext : lp.externFuns = swapViaGuardsMutexExterns)
    (hnd : (lp.allSigs.map (·.name)).Nodup)
    (hadt : HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
      HasMutexGuardMagicSpecs (hlc := hlc) (GF := GF) MSpecs) :
    ∀ ef ∈ lp.externFuns,
      let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
      @ExternFnBodySoundNested hlc st GF _ SpecE MSpecs lp ef := by
  intro ef hef
  rw [hext] at hef
  simp only [swapViaGuardsMutexExterns, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hef
  rcases hef with hmg | (rfl | rfl)
  · exact swapViaGuardsExternsOf_sound (.adt (mutexSpec .int)) rfl rfl rfl rfl (fun _ => rfl)
      (fun e he => by rw [hext]; exact List.mem_append_left _ he) hnd hadt hm ef hmg
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by rw [hext]; simp [swapViaGuardsMutexExterns]) ?_
    exact mutex3New_externFnBodySound hadt .int rfl rfl rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by rw [hext]; simp [swapViaGuardsMutexExterns]) ?_
    exact mutex3IntoInner_externFnBodySound hadt .int rfl rfl hm

/-! ## Section 3: All 20 Concrete Monomorphized Declarations (`substGFunDecl`) & Helpers -/

/-! ### Shared Generic Declaration Side-Condition Witnesses (`tvarIn`, `explicitRegsIn`, `adtTyArgsNoBorrows`, `noMutAroundBorrows`) -/

theorem idGenDecl_tvarIn_params : ∀ p ∈ idGenDecl.params, tvarIn idGenDecl.tyParams p.2 = true := by decide
theorem idGenDecl_tvarIn_ret : tvarIn idGenDecl.tyParams idGenDecl.retTy = true := by decide
theorem idGenDecl_explicitRegsIn_params : ∀ p ∈ idGenDecl.params, explicitRegsIn idGenDecl.regions p.2 = true := by decide
theorem idGenDecl_explicitRegsIn_ret : explicitRegsIn idGenDecl.regions idGenDecl.retTy = true := by decide
theorem idGenDecl_adtTyArgsNoBorrows_params : ∀ p ∈ idGenDecl.params, adtTyArgsNoBorrows idGenDecl.tyParams p.2 = true := by decide
theorem idGenDecl_adtTyArgsNoBorrows_ret : adtTyArgsNoBorrows idGenDecl.tyParams idGenDecl.retTy = true := by decide
theorem idGenDecl_noMutAroundBorrows_params (θ : TySubst) :
    ∀ p ∈ idGenDecl.params, noMutAroundBorrows idGenDecl.tyParams θ p.2 = true := by
  intro p hp; simp only [idGenDecl, List.mem_singleton] at hp; subst hp; rfl
theorem idGenDecl_noMutAroundBorrows_ret (θ : TySubst) :
    noMutAroundBorrows idGenDecl.tyParams θ idGenDecl.retTy = true := rfl

theorem swapGenDecl_tvarIn_params : ∀ p ∈ swapGenDecl.params, tvarIn swapGenDecl.tyParams p.2 = true := by decide
theorem swapGenDecl_tvarIn_ret : tvarIn swapGenDecl.tyParams swapGenDecl.retTy = true := by decide
theorem swapGenDecl_explicitRegsIn_params : ∀ p ∈ swapGenDecl.params, explicitRegsIn swapGenDecl.regions p.2 = true := by decide
theorem swapGenDecl_explicitRegsIn_ret : explicitRegsIn swapGenDecl.regions swapGenDecl.retTy = true := by decide
theorem swapGenDecl_adtTyArgsNoBorrows_params : ∀ p ∈ swapGenDecl.params, adtTyArgsNoBorrows swapGenDecl.tyParams p.2 = true := by decide
theorem swapGenDecl_adtTyArgsNoBorrows_ret : adtTyArgsNoBorrows swapGenDecl.tyParams swapGenDecl.retTy = true := by decide

theorem chooseGenDecl_tvarIn_params : ∀ p ∈ chooseGenDecl.params, tvarIn chooseGenDecl.tyParams p.2 = true := by decide
theorem chooseGenDecl_tvarIn_ret : tvarIn chooseGenDecl.tyParams chooseGenDecl.retTy = true := by decide
theorem chooseGenDecl_explicitRegsIn_params : ∀ p ∈ chooseGenDecl.params, explicitRegsIn chooseGenDecl.regions p.2 = true := by decide
theorem chooseGenDecl_explicitRegsIn_ret : explicitRegsIn chooseGenDecl.regions chooseGenDecl.retTy = true := by decide
theorem chooseGenDecl_adtTyArgsNoBorrows_params : ∀ p ∈ chooseGenDecl.params, adtTyArgsNoBorrows chooseGenDecl.tyParams p.2 = true := by decide
theorem chooseGenDecl_adtTyArgsNoBorrows_ret : adtTyArgsNoBorrows chooseGenDecl.tyParams chooseGenDecl.retTy = true := by decide

theorem fMut2GenDecl_tvarIn_params : ∀ p ∈ fMut2GenDecl.params, tvarIn fMut2GenDecl.tyParams p.2 = true := by decide
theorem fMut2GenDecl_tvarIn_ret : tvarIn fMut2GenDecl.tyParams fMut2GenDecl.retTy = true := by decide
theorem fMut2GenDecl_explicitRegsIn_params : ∀ p ∈ fMut2GenDecl.params, explicitRegsIn fMut2GenDecl.regions p.2 = true := by decide
theorem fMut2GenDecl_explicitRegsIn_ret : explicitRegsIn fMut2GenDecl.regions fMut2GenDecl.retTy = true := by decide
theorem fMut2GenDecl_adtTyArgsNoBorrows_params : ∀ p ∈ fMut2GenDecl.params, adtTyArgsNoBorrows fMut2GenDecl.tyParams p.2 = true := by decide
theorem fMut2GenDecl_adtTyArgsNoBorrows_ret : adtTyArgsNoBorrows fMut2GenDecl.tyParams fMut2GenDecl.retTy = true := by decide

theorem swapViaGuardsGenDecl_tvarIn_params : ∀ p ∈ swapViaGuardsGenDecl.params, tvarIn swapViaGuardsGenDecl.tyParams p.2 = true := by decide
theorem swapViaGuardsGenDecl_tvarIn_ret : tvarIn swapViaGuardsGenDecl.tyParams swapViaGuardsGenDecl.retTy = true := by decide
theorem swapViaGuardsGenDecl_explicitRegsIn_params : ∀ p ∈ swapViaGuardsGenDecl.params, explicitRegsIn swapViaGuardsGenDecl.regions p.2 = true := by decide
theorem swapViaGuardsGenDecl_explicitRegsIn_ret : explicitRegsIn swapViaGuardsGenDecl.regions swapViaGuardsGenDecl.retTy = true := by decide
theorem swapViaGuardsGenDecl_adtTyArgsNoBorrows_params : ∀ p ∈ swapViaGuardsGenDecl.params, adtTyArgsNoBorrows swapViaGuardsGenDecl.tyParams p.2 = true := by decide
theorem swapViaGuardsGenDecl_adtTyArgsNoBorrows_ret : adtTyArgsNoBorrows swapViaGuardsGenDecl.tyParams swapViaGuardsGenDecl.retTy = true := by decide

/-- Residual `GInternalLink` map for `chooseGenDecl` matching `chooseGenDeriv`. -/
def chooseGImpLinks : LLBC.RegionVar → List GInternalLink :=
  fun r => if r == 10 then [.symProj 7 (.tvar 0)] else []

/-! ### 1–5: `id<T>` (`Int`, `&'2 mut Int`, `Cell<Int>`, `Mutex<Int>`, `MutexGuard<'2, Int>`) -/

def idIntSafeDecl : SafeFunDecl := substGFunDecl θ_int idGenDecl
def idMutIntSafeDecl : SafeFunDecl := substGFunDecl (θ_mutInt 2) idGenDecl
def idCellIntSafeDecl : SafeFunDecl := substGFunDecl θ_cellInt idGenDecl
def idMutexIntSafeDecl : SafeFunDecl := substGFunDecl θ_mutexInt idGenDecl
def idMutexGuardIntSafeDecl : SafeFunDecl := substGFunDecl (θ_mutexGuardInt 2) idGenDecl

abbrev idIntDecl : LLBC.FunDecl := idIntSafeDecl.decl
abbrev idMutIntDecl : LLBC.FunDecl := idMutIntSafeDecl.decl
abbrev idCellIntDecl : LLBC.FunDecl := idCellIntSafeDecl.decl
abbrev idMutexIntDecl : LLBC.FunDecl := idMutexIntSafeDecl.decl
abbrev idMutexGuardIntDecl : LLBC.FunDecl := idMutexGuardIntSafeDecl.decl

theorem idIntSafeDecl_wf : funDeclNestedSigWF idIntSafeDecl.toSymbolicFunDecl = true := by decide
theorem idMutIntSafeDecl_wf : funDeclNestedSigWF idMutIntSafeDecl.toSymbolicFunDecl = true := by decide
theorem idCellIntSafeDecl_wf : funDeclNestedSigWF idCellIntSafeDecl.toSymbolicFunDecl = true := by decide
theorem idMutexIntSafeDecl_wf : funDeclNestedSigWF idMutexIntSafeDecl.toSymbolicFunDecl = true := by decide
theorem idMutexGuardIntSafeDecl_wf : funDeclNestedSigWF idMutexGuardIntSafeDecl.toSymbolicFunDecl = true := by decide

/-! ### 6–9: `swap<'0, T>` (`Int`, `&'2 mut Int`, `Cell<Int>`, `Mutex<Int>`) -/

def swapIntSafeDecl : SafeFunDecl := substGFunDecl θ_int swapGenDecl
def swapMutIntSafeDecl : SafeFunDecl := substGFunDecl (θ_mutInt 2) swapGenDecl
def swapCellIntSafeDecl : SafeFunDecl := substGFunDecl θ_cellInt swapGenDecl
def swapMutexIntSafeDecl : SafeFunDecl := substGFunDecl θ_mutexInt swapGenDecl

abbrev swapIntDecl : LLBC.FunDecl := swapIntSafeDecl.decl
abbrev swapMutIntDecl : LLBC.FunDecl := swapMutIntSafeDecl.decl
abbrev swapCellIntDecl : LLBC.FunDecl := swapCellIntSafeDecl.decl
abbrev swapMutexIntDecl : LLBC.FunDecl := swapMutexIntSafeDecl.decl

theorem swapIntSafeDecl_wf : funDeclNestedSigWF swapIntSafeDecl.toSymbolicFunDecl = true := by decide
theorem swapMutIntSafeDecl_wf : funDeclDagSigWF swapMutIntSafeDecl.toSymbolicFunDecl = true := by decide
theorem swapCellIntSafeDecl_wf : funDeclNestedSigWF swapCellIntSafeDecl.toSymbolicFunDecl = true := by decide
theorem swapMutexIntSafeDecl_wf : funDeclNestedSigWF swapMutexIntSafeDecl.toSymbolicFunDecl = true := by decide

theorem swap_noMutAroundBorrows_params {θ : TySubst} (h : (toSymbolicTy (θ 0)).hasBorrows = false) :
    ∀ p ∈ swapGenDecl.params, noMutAroundBorrows swapGenDecl.tyParams θ p.2 = true := by
  rw [hasBorrows_toSymbolicTy] at h
  intro p hp
  simp only [swapGenDecl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> simp [swapGenDecl, noMutAroundBorrows, tvarIn, substGTySym, substGTy, h]
theorem swap_noMutAroundBorrows_ret {θ : TySubst} (h : (toSymbolicTy (θ 0)).hasBorrows = false) :
    noMutAroundBorrows swapGenDecl.tyParams θ swapGenDecl.retTy = true := by
  rw [hasBorrows_toSymbolicTy] at h
  simp [swapGenDecl, noMutAroundBorrows, tvarIn, substGTySym, substGTy, h]

/-! ### 10–13: `choose<'0, T>` (`Int`, `&'2 mut Int`, `Cell<Int>`, `Mutex<Int>`) -/

def chooseIntSafeDecl : SafeFunDecl := substGFunDecl θ_int chooseGenDecl
def chooseMutIntSafeDecl : SafeFunDecl := substGFunDecl (θ_mutInt 2) chooseGenDecl
def chooseCellIntSafeDecl : SafeFunDecl := substGFunDecl θ_cellInt chooseGenDecl
def chooseMutexIntSafeDecl : SafeFunDecl := substGFunDecl θ_mutexInt chooseGenDecl

abbrev chooseIntDecl : LLBC.FunDecl := chooseIntSafeDecl.decl
abbrev chooseMutIntDecl : LLBC.FunDecl := chooseMutIntSafeDecl.decl
abbrev chooseCellIntDecl : LLBC.FunDecl := chooseCellIntSafeDecl.decl
abbrev chooseMutexIntDecl : LLBC.FunDecl := chooseMutexIntSafeDecl.decl

theorem chooseIntSafeDecl_wf : funDeclNestedSigWF chooseIntSafeDecl.toSymbolicFunDecl = true := by decide
theorem chooseMutIntSafeDecl_wf : funDeclDagSigWF chooseMutIntSafeDecl.toSymbolicFunDecl = true := by decide
theorem chooseCellIntSafeDecl_wf : funDeclNestedSigWF chooseCellIntSafeDecl.toSymbolicFunDecl = true := by decide
theorem chooseMutexIntSafeDecl_wf : funDeclNestedSigWF chooseMutexIntSafeDecl.toSymbolicFunDecl = true := by decide

theorem choose_noMutAroundBorrows_params {θ : TySubst} (h : (toSymbolicTy (θ 0)).hasBorrows = false) :
    ∀ p ∈ chooseGenDecl.params, noMutAroundBorrows chooseGenDecl.tyParams θ p.2 = true := by
  rw [hasBorrows_toSymbolicTy] at h
  intro p hp
  simp only [chooseGenDecl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> simp [chooseGenDecl, noMutAroundBorrows, tvarIn, substGTySym, substGTy, h]
theorem choose_noMutAroundBorrows_ret {θ : TySubst} (h : (toSymbolicTy (θ 0)).hasBorrows = false) :
    noMutAroundBorrows chooseGenDecl.tyParams θ chooseGenDecl.retTy = true := by
  rw [hasBorrows_toSymbolicTy] at h
  simp [chooseGenDecl, noMutAroundBorrows, tvarIn, substGTySym, substGTy, h]

/-! ### 14–17: `f_mut2<'0, '1, T>` (`Int`, `&'2 mut Int`, `Cell<Int>`, `Mutex<Int>`) -/

def fMut2IntSafeDecl : SafeFunDecl := substGFunDecl θ_int fMut2GenDecl
def fMut2MutIntSafeDecl : SafeFunDecl := substGFunDecl (θ_mutInt 2) fMut2GenDecl
def fMut2CellIntSafeDecl : SafeFunDecl := substGFunDecl θ_cellInt fMut2GenDecl
def fMut2MutexIntSafeDecl : SafeFunDecl := substGFunDecl θ_mutexInt fMut2GenDecl

abbrev fMut2IntDecl : LLBC.FunDecl := fMut2IntSafeDecl.decl
abbrev fMut2MutIntDecl : LLBC.FunDecl := fMut2MutIntSafeDecl.decl
abbrev fMut2CellIntDecl : LLBC.FunDecl := fMut2CellIntSafeDecl.decl
abbrev fMut2MutexIntDecl : LLBC.FunDecl := fMut2MutexIntSafeDecl.decl

theorem fMut2IntSafeDecl_wf : funDeclNestedSigWF fMut2IntSafeDecl.toSymbolicFunDecl = true := by decide
theorem fMut2MutIntSafeDecl_wf : funDeclDagSigWF fMut2MutIntSafeDecl.toSymbolicFunDecl = true := by decide
theorem fMut2CellIntSafeDecl_wf : funDeclNestedSigWF fMut2CellIntSafeDecl.toSymbolicFunDecl = true := by decide
theorem fMut2MutexIntSafeDecl_wf : funDeclNestedSigWF fMut2MutexIntSafeDecl.toSymbolicFunDecl = true := by decide

theorem fMut2_noMutAroundBorrows_params {θ : TySubst} (h : (toSymbolicTy (θ 0)).hasBorrows = false) :
    ∀ p ∈ fMut2GenDecl.params, noMutAroundBorrows fMut2GenDecl.tyParams θ p.2 = true := by
  rw [hasBorrows_toSymbolicTy] at h
  intro p hp
  simp only [fMut2GenDecl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> simp [fMut2GenDecl, noMutAroundBorrows, tvarIn, substGTySym, substGTy, h]
theorem fMut2_noMutAroundBorrows_ret {θ : TySubst} (h : (toSymbolicTy (θ 0)).hasBorrows = false) :
    noMutAroundBorrows fMut2GenDecl.tyParams θ fMut2GenDecl.retTy = true := by
  rw [hasBorrows_toSymbolicTy] at h
  simp [fMut2GenDecl, noMutAroundBorrows, tvarIn, substGTySym, substGTy, h]

/-! ### 18–20: `swap_via_guards<'0, T>` (`Int`, `Cell<Int>`, `Mutex<Int>`) -/

def swapViaGuardsIntSafeDecl : SafeFunDecl := substGFunDecl θ_int swapViaGuardsGenDecl
def swapViaGuardsCellIntSafeDecl : SafeFunDecl := substGFunDecl θ_cellInt swapViaGuardsGenDecl
def swapViaGuardsMutexIntSafeDecl : SafeFunDecl := substGFunDecl θ_mutexInt swapViaGuardsGenDecl

abbrev swapViaGuardsIntDecl : LLBC.FunDecl := swapViaGuardsIntSafeDecl.decl
abbrev swapViaGuardsCellIntDecl : LLBC.FunDecl := swapViaGuardsCellIntSafeDecl.decl
abbrev swapViaGuardsMutexIntDecl : LLBC.FunDecl := swapViaGuardsMutexIntSafeDecl.decl

theorem swapViaGuardsIntSafeDecl_wf : funDeclNestedSigWF swapViaGuardsIntSafeDecl.toSymbolicFunDecl = true := by decide
theorem swapViaGuardsCellIntSafeDecl_wf : funDeclNestedSigWF swapViaGuardsCellIntSafeDecl.toSymbolicFunDecl = true := by decide
theorem swapViaGuardsMutexIntSafeDecl_wf : funDeclNestedSigWF swapViaGuardsMutexIntSafeDecl.toSymbolicFunDecl = true := by decide

theorem swapViaGuards_noMutAroundBorrows_params (θ : TySubst) :
    ∀ p ∈ swapViaGuardsGenDecl.params, noMutAroundBorrows swapViaGuardsGenDecl.tyParams θ p.2 = true := by
  intro p hp
  simp only [swapViaGuardsGenDecl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> simp [noMutAroundBorrows]
theorem swapViaGuards_noMutAroundBorrows_ret (θ : TySubst) :
    noMutAroundBorrows swapViaGuardsGenDecl.tyParams θ swapViaGuardsGenDecl.retTy = true := rfl

/-! ## Section 4: Concrete Caller `LLBC.FunDecl` Definitions & `WellFormed` Proofs -/

/-! ### 4.1 Pure `Int` & `&'2 mut Int` Callers -/

def mainIdIntDecl : LLBC.FunDecl :=
  let ret := Var.of "ret" .int
  { name := "main_id_int", regions := [], params := [], locals := [], retVar := ret, retTy := .int
    body := seq [call ret "id" [i 42], .ret] }

def mainIdMutIntDecl : LLBC.FunDecl :=
  let (x, r, r2, ret) := (Var.of "x" .int, Var.of "r" (.refMut 2 .int), Var.of "r2" (.refMut 2 .int), Var.of "ret" .int)
  { name := "main_id_mut_int", regions := [2], params := [], locals := [x.decl, r.decl, r2.decl], retVar := ret, retTy := .int
    body := seq [x.assign_to (i 10), r.assign_to (x.borrowed Mut), call r2 "id" [r.moved],
      r2.deref.assign_to (i 42), ret.assign_to x.copied, .ret] }

def mainSwapIntDecl : LLBC.FunDecl :=
  let (x, y) := (Var.of "x" .int, Var.of "y" .int)
  let (rx, ry) := (Var.of "rx" (.refMut 0 .int), Var.of "ry" (.refMut 0 .int))
  let (res, ret) := (Var.of "res" (.pair (.refMut 0 .int) (.refMut 0 .int)), Var.of "ret" .int)
  { name := "main_swap_int", regions := [0], params := [], locals := [x.decl, y.decl, rx.decl, ry.decl, res.decl], retVar := ret, retTy := .int
    body := seq [x.assign_to (i 10), y.assign_to (i 20), rx.assign_to (x.borrowed Mut), ry.assign_to (y.borrowed Mut),
      call res "swap" [rx.moved, ry.moved], (res.toPlace.proj .fst).deref.assign_to (i 100),
      (res.toPlace.proj .snd).deref.assign_to (i 200), ret.assign_to y.copied, .ret] }

def mainSwapMutIntDecl : LLBC.FunDecl :=
  let (a, b) := (Var.of "a" .int, Var.of "b" .int)
  let (ra, rb) := (Var.of "ra" (.refMut 2 .int), Var.of "rb" (.refMut 2 .int))
  let (rra, rrb) := (Var.of "rra" (.refMut 0 (.refMut 2 .int)), Var.of "rrb" (.refMut 0 (.refMut 2 .int)))
  let (res, ret) := (Var.of "res" (.pair (.refMut 0 (.refMut 2 .int)) (.refMut 0 (.refMut 2 .int))), Var.of "ret" .int)
  { name := "main_swap_mut_int", regions := [0, 2], params := []
    locals := [a.decl, b.decl, ra.decl, rb.decl, rra.decl, rrb.decl, res.decl], retVar := ret, retTy := .int
    body := seq [a.assign_to (i 10), b.assign_to (i 20), ra.assign_to (a.borrowed Mut), rb.assign_to (b.borrowed Mut),
      rra.assign_to (ra.borrowed Mut), rrb.assign_to (rb.borrowed Mut), call res "swap" [rra.moved, rrb.moved],
      ((res.toPlace.proj .fst).deref.deref).assign_to (i 100), ((res.toPlace.proj .snd).deref.deref).assign_to (i 200),
      ret.assign_to b.copied, .ret] }

def mainChooseIntDecl : LLBC.FunDecl :=
  let (a, b, ra, rb) := (Var.of "a" .int, Var.of "b" .int, Var.of "ra" (.refMut 0 .int), Var.of "rb" (.refMut 0 .int))
  let (r, ret) := (Var.of "r" (.refMut 0 .int), Var.of "ret" .int)
  { name := "main_choose_int", regions := [0], params := [], locals := [a.decl, b.decl, ra.decl, rb.decl, r.decl], retVar := ret, retTy := .int
    body := seq [a.assign_to (i 10), b.assign_to (i 20), ra.assign_to (a.borrowed Mut), rb.assign_to (b.borrowed Mut),
      call r "choose" [Ergonomics.b true, ra.moved, rb.moved], r.deref.assign_to (i 99), ret.assign_to a.copied, .ret] }

def mainChooseMutIntDecl : LLBC.FunDecl :=
  let (a, b) := (Var.of "a" .int, Var.of "b" .int)
  let (ra, rb) := (Var.of "ra" (.refMut 2 .int), Var.of "rb" (.refMut 2 .int))
  let (rra, rrb) := (Var.of "rra" (.refMut 0 (.refMut 2 .int)), Var.of "rrb" (.refMut 0 (.refMut 2 .int)))
  let (r, ret) := (Var.of "r" (.refMut 0 (.refMut 2 .int)), Var.of "ret" .int)
  { name := "main_choose_mut_int", regions := [0, 2], params := []
    locals := [a.decl, b.decl, ra.decl, rb.decl, rra.decl, rrb.decl, r.decl], retVar := ret, retTy := .int
    body := seq [a.assign_to (i 10), b.assign_to (i 20), ra.assign_to (a.borrowed Mut), rb.assign_to (b.borrowed Mut),
      rra.assign_to (ra.borrowed Mut), rrb.assign_to (rb.borrowed Mut), call r "choose" [Ergonomics.b false, rra.moved, rrb.moved],
      r.deref.deref.assign_to (i 99), ret.assign_to b.copied, .ret] }

def mainFMut2IntDecl : LLBC.FunDecl :=
  let (a, b, ra, rb) := (Var.of "a" .int, Var.of "b" .int, Var.of "ra" (.refMut 0 .int), Var.of "rb" (.refMut 1 .int))
  let (res, ret) := (Var.of "res" (.pair (.refMut 0 .int) (.refMut 1 .int)), Var.of "ret" .int)
  { name := "main_f_mut2_int", regions := [0, 1], params := [], locals := [a.decl, b.decl, ra.decl, rb.decl, res.decl], retVar := ret, retTy := .int
    body := seq [a.assign_to (i 10), b.assign_to (i 20), ra.assign_to (a.borrowed Mut), rb.assign_to (b.borrowed Mut),
      call res "f_mut2" [ra.moved, rb.moved], (res.toPlace.proj .fst).deref.assign_to (i 100),
      (res.toPlace.proj .snd).deref.assign_to (i 200), ret.assign_to b.copied, .ret] }

def mainFMut2MutIntDecl : LLBC.FunDecl :=
  let (a, b) := (Var.of "a" .int, Var.of "b" .int)
  let (ra, rb) := (Var.of "ra" (.refMut 2 .int), Var.of "rb" (.refMut 2 .int))
  let (rra, rrb) := (Var.of "rra" (.refMut 0 (.refMut 2 .int)), Var.of "rrb" (.refMut 1 (.refMut 2 .int)))
  let (res, ret) := (Var.of "res" (.pair (.refMut 0 (.refMut 2 .int)) (.refMut 1 (.refMut 2 .int))), Var.of "ret" .int)
  { name := "main_f_mut2_mut_int", regions := [0, 1, 2], params := []
    locals := [a.decl, b.decl, ra.decl, rb.decl, rra.decl, rrb.decl, res.decl], retVar := ret, retTy := .int
    body := seq [a.assign_to (i 10), b.assign_to (i 20), ra.assign_to (a.borrowed Mut), rb.assign_to (b.borrowed Mut),
      rra.assign_to (ra.borrowed Mut), rrb.assign_to (rb.borrowed Mut), call res "f_mut2" [rra.moved, rrb.moved],
      ((res.toPlace.proj .fst).deref.deref).assign_to (i 100), ((res.toPlace.proj .snd).deref.deref).assign_to (i 200),
      ret.assign_to b.copied, .ret] }

/-! ### 4.2 `Cell<Int>` Callers -/

private abbrev cellIntTy : LLBC.Ty := .adt (cellSpec .int)

def mainIdCellDecl : LLBC.FunDecl :=
  let (c, c2, ret) := (Var.of "c" cellIntTy, Var.of "c2" cellIntTy, Var.of "ret" .int)
  { name := "main_id_cell", regions := [], params := [], locals := [c.decl, c2.decl], retVar := ret, retTy := .int
    body := seq [call c "cell_new" [i 42], call c2 "id" [c.moved], call ret "cell_into_inner" [c2.moved], .ret] }

def mainSwapCellDecl : LLBC.FunDecl :=
  let (c1, c2, r1, r2) := (Var.of "c1" cellIntTy, Var.of "c2" cellIntTy, Var.of "r1" (.refMut 0 cellIntTy), Var.of "r2" (.refMut 0 cellIntTy))
  let (res, rc, u1, ret) := (Var.of "res" (.pair (.refMut 0 cellIntTy) (.refMut 0 cellIntTy)), Var.of "rc" (.ref 1 cellIntTy), Var.of "u1" .unit, Var.of "ret" .int)
  { name := "main_swap_cell", regions := [0, 1], params := []
    locals := [c1.decl, c2.decl, r1.decl, r2.decl, res.decl, rc.decl, u1.decl], retVar := ret, retTy := .int
    body := seq [call c1 "cell_new" [i 10], call c2 "cell_new" [i 20], r1.assign_to (c1.borrowed Mut), r2.assign_to (c2.borrowed Mut),
      call res "swap" [r1.moved, r2.moved], rc.assign_to ((res.toPlace.proj .fst).deref.borrowed Shr),
      call u1 "cell_set" [rc.moved, i 99], call ret "cell_into_inner" [c2.moved], .ret] }

def mainChooseCellDecl : LLBC.FunDecl :=
  let (c1, c2, r1, r2) := (Var.of "c1" cellIntTy, Var.of "c2" cellIntTy, Var.of "r1" (.refMut 0 cellIntTy), Var.of "r2" (.refMut 0 cellIntTy))
  let (r, rc, u1, ret) := (Var.of "r" (.refMut 0 cellIntTy), Var.of "rc" (.ref 1 cellIntTy), Var.of "u1" .unit, Var.of "ret" .int)
  { name := "main_choose_cell", regions := [0, 1], params := []
    locals := [c1.decl, c2.decl, r1.decl, r2.decl, r.decl, rc.decl, u1.decl], retVar := ret, retTy := .int
    body := seq [call c1 "cell_new" [i 10], call c2 "cell_new" [i 20], r1.assign_to (c1.borrowed Mut), r2.assign_to (c2.borrowed Mut),
      call r "choose" [Ergonomics.b true, r1.moved, r2.moved], rc.assign_to (r.deref.borrowed Shr),
      call u1 "cell_set" [rc.moved, i 77], call ret "cell_into_inner" [c1.moved], .ret] }

def mainFMut2CellDecl : LLBC.FunDecl :=
  let (c1, c2, r1, r2) := (Var.of "c1" cellIntTy, Var.of "c2" cellIntTy, Var.of "r1" (.refMut 0 cellIntTy), Var.of "r2" (.refMut 1 cellIntTy))
  let (res, rc, u1, ret) := (Var.of "res" (.pair (.refMut 0 cellIntTy) (.refMut 1 cellIntTy)), Var.of "rc" (.ref 2 cellIntTy), Var.of "u1" .unit, Var.of "ret" .int)
  { name := "main_f_mut2_cell", regions := [0, 1, 2], params := []
    locals := [c1.decl, c2.decl, r1.decl, r2.decl, res.decl, rc.decl, u1.decl], retVar := ret, retTy := .int
    body := seq [call c1 "cell_new" [i 10], call c2 "cell_new" [i 20], r1.assign_to (c1.borrowed Mut), r2.assign_to (c2.borrowed Mut),
      call res "f_mut2" [r1.moved, r2.moved], rc.assign_to ((res.toPlace.proj .fst).deref.borrowed Shr),
      call u1 "cell_set" [rc.moved, i 55], call ret "cell_into_inner" [c2.moved], .ret] }

/-! ### 4.3 `Mutex<Int>` & `MutexGuard<'2, Int>` Callers -/

private abbrev mutexIntTy : LLBC.Ty := .adt (mutexSpec .int)

def mainIdMutexDecl : LLBC.FunDecl :=
  let (m, m2, ret) := (Var.of "m" mutexIntTy, Var.of "m2" mutexIntTy, Var.of "ret" .int)
  { name := "main_id_mutex", regions := [], params := [], locals := [m.decl, m2.decl], retVar := ret, retTy := .int
    body := seq [call m "mutex_new" [i 42], call m2 "id" [m.moved], call ret "mutex_into_inner" [m2.moved], .ret] }

def mainIdMutexGuardDecl : LLBC.FunDecl :=
  let (m, rm) := (Var.of "m" mutexIntTy, Var.of "rm" (.ref 2 mutexIntTy))
  let (g, g2, gm) := (Var.of "g" (.adt (mutexGuardSpec 2 .int)), Var.of "g2" (.adt (mutexGuardSpec 2 .int)), Var.of "gm" (.refMut 3 (.adt (mutexGuardSpec 2 .int))))
  let (p, ug, ret) := (Var.of "p" (.refMut 3 .int), Var.of "ug" .unit, Var.of "ret" .int)
  { name := "main_id_mutex_guard", regions := [2, 3], params := []
    locals := [m.decl, rm.decl, g.decl, g2.decl, gm.decl, p.decl, ug.decl], retVar := ret, retTy := .int
    body := seq [call m "mutex_new" [i 10], rm.assign_to (m.borrowed Shr), call g "mutex_lock" [rm.moved],
      call g2 "id" [g.moved], gm.assign_to (g2.borrowed Mut), call p "guard_deref_mut" [gm.moved],
      p.deref.assign_to (i 42), call ug "guard_drop" [g2.moved], call ret "mutex_into_inner" [m.moved], .ret] }

def mainSwapMutexDecl : LLBC.FunDecl :=
  let (m1, m2, r1, r2) := (Var.of "m1" mutexIntTy, Var.of "m2" mutexIntTy, Var.of "r1" (.refMut 0 mutexIntTy), Var.of "r2" (.refMut 0 mutexIntTy))
  let (res, rm, g) := (Var.of "res" (.pair (.refMut 0 mutexIntTy) (.refMut 0 mutexIntTy)), Var.of "rm" (.ref 1 mutexIntTy), Var.of "g" (.adt (mutexGuardSpec 1 .int)))
  let (gm, p, ug, ret) := (Var.of "gm" (.refMut 2 (.adt (mutexGuardSpec 1 .int))), Var.of "p" (.refMut 2 .int), Var.of "ug" .unit, Var.of "ret" .int)
  { name := "main_swap_mutex", regions := [0, 1, 2], params := []
    locals := [m1.decl, m2.decl, r1.decl, r2.decl, res.decl, rm.decl, g.decl, gm.decl, p.decl, ug.decl], retVar := ret, retTy := .int
    body := seq [call m1 "mutex_new" [i 10], call m2 "mutex_new" [i 20], r1.assign_to (m1.borrowed Mut), r2.assign_to (m2.borrowed Mut),
      call res "swap" [r1.moved, r2.moved], rm.assign_to ((res.toPlace.proj .fst).deref.borrowed Shr),
      call g "mutex_lock" [rm.moved], gm.assign_to (g.borrowed Mut), call p "guard_deref_mut" [gm.moved],
      p.deref.assign_to (i 99), call ug "guard_drop" [g.moved], call ret "mutex_into_inner" [m2.moved], .ret] }

def mainChooseMutexDecl : LLBC.FunDecl :=
  let (m1, m2, r1, r2) := (Var.of "m1" mutexIntTy, Var.of "m2" mutexIntTy, Var.of "r1" (.refMut 0 mutexIntTy), Var.of "r2" (.refMut 0 mutexIntTy))
  let (r, rm, g) := (Var.of "r" (.refMut 0 mutexIntTy), Var.of "rm" (.ref 1 mutexIntTy), Var.of "g" (.adt (mutexGuardSpec 1 .int)))
  let (gm, p, ug, ret) := (Var.of "gm" (.refMut 2 (.adt (mutexGuardSpec 1 .int))), Var.of "p" (.refMut 2 .int), Var.of "ug" .unit, Var.of "ret" .int)
  { name := "main_choose_mutex", regions := [0, 1, 2], params := []
    locals := [m1.decl, m2.decl, r1.decl, r2.decl, r.decl, rm.decl, g.decl, gm.decl, p.decl, ug.decl], retVar := ret, retTy := .int
    body := seq [call m1 "mutex_new" [i 10], call m2 "mutex_new" [i 20], r1.assign_to (m1.borrowed Mut), r2.assign_to (m2.borrowed Mut),
      call r "choose" [Ergonomics.b true, r1.moved, r2.moved], rm.assign_to (r.deref.borrowed Shr),
      call g "mutex_lock" [rm.moved], gm.assign_to (g.borrowed Mut), call p "guard_deref_mut" [gm.moved],
      p.deref.assign_to (i 77), call ug "guard_drop" [g.moved], call ret "mutex_into_inner" [m1.moved], .ret] }

def mainFMut2MutexDecl : LLBC.FunDecl :=
  let (m1, m2, r1, r2) := (Var.of "m1" mutexIntTy, Var.of "m2" mutexIntTy, Var.of "r1" (.refMut 0 mutexIntTy), Var.of "r2" (.refMut 1 mutexIntTy))
  let (res, rm, g) := (Var.of "res" (.pair (.refMut 0 mutexIntTy) (.refMut 1 mutexIntTy)), Var.of "rm" (.ref 2 mutexIntTy), Var.of "g" (.adt (mutexGuardSpec 2 .int)))
  let (gm, p, ug, ret) := (Var.of "gm" (.refMut 3 (.adt (mutexGuardSpec 2 .int))), Var.of "p" (.refMut 3 .int), Var.of "ug" .unit, Var.of "ret" .int)
  { name := "main_f_mut2_mutex", regions := [0, 1, 2, 3], params := []
    locals := [m1.decl, m2.decl, r1.decl, r2.decl, res.decl, rm.decl, g.decl, gm.decl, p.decl, ug.decl], retVar := ret, retTy := .int
    body := seq [call m1 "mutex_new" [i 10], call m2 "mutex_new" [i 20], r1.assign_to (m1.borrowed Mut), r2.assign_to (m2.borrowed Mut),
      call res "f_mut2" [r1.moved, r2.moved], rm.assign_to ((res.toPlace.proj .fst).deref.borrowed Shr),
      call g "mutex_lock" [rm.moved], gm.assign_to (g.borrowed Mut), call p "guard_deref_mut" [gm.moved],
      p.deref.assign_to (i 55), call ug "guard_drop" [g.moved], call ret "mutex_into_inner" [m2.moved], .ret] }

/-! ### 4.4 `swap_via_guards` Callers (`Int`, `Cell<Int>`, `Mutex<Int>`) -/

def mainSwapViaGuardsIntDecl : LLBC.FunDecl :=
  let (m1, m2, r1, r2) := (Var.of "m1" mutexIntTy, Var.of "m2" mutexIntTy, Var.of "r1" (.ref 0 mutexIntTy), Var.of "r2" (.ref 0 mutexIntTy))
  let (u1, v1, v2, ret) := (Var.of "u1" .unit, Var.of "v1" .int, Var.of "v2" .int, Var.of "ret" .int)
  { name := "main_swap_via_guards_int", regions := [0], params := []
    locals := [m1.decl, m2.decl, r1.decl, r2.decl, u1.decl, v1.decl, v2.decl], retVar := ret, retTy := .int
    body := seq [call m1 "mutex_new" [i 10], call m2 "mutex_new" [i 20], r1.assign_to (m1.borrowed Shr), r2.assign_to (m2.borrowed Shr),
      call u1 "swap_via_guards" [r1.moved, r2.moved], call v1 "mutex_into_inner" [m1.moved],
      call v2 "mutex_into_inner" [m2.moved], ret.assign_to (v1.copied.sub v2.copied), .ret] }

def mainSwapViaGuardsCellDecl : LLBC.FunDecl :=
  let mcTy : LLBC.Ty := .adt (mutexSpec cellIntTy)
  let (c1, c2, m1, m2) := (Var.of "c1" cellIntTy, Var.of "c2" cellIntTy, Var.of "m1" mcTy, Var.of "m2" mcTy)
  let (r1, r2, u1) := (Var.of "r1" (.ref 0 mcTy), Var.of "r2" (.ref 0 mcTy), Var.of "u1" .unit)
  let (c1', c2', v1, v2, ret) := (Var.of "c1_out" cellIntTy, Var.of "c2_out" cellIntTy, Var.of "v1" .int, Var.of "v2" .int, Var.of "ret" .int)
  { name := "main_swap_via_guards_cell", regions := [0], params := []
    locals := [c1.decl, c2.decl, m1.decl, m2.decl, r1.decl, r2.decl, u1.decl, c1'.decl, c2'.decl, v1.decl, v2.decl]
    retVar := ret, retTy := .int
    body := seq [call c1 "cell_new" [i 10], call c2 "cell_new" [i 20], call m1 "mutex_new" [c1.moved], call m2 "mutex_new" [c2.moved],
      r1.assign_to (m1.borrowed Shr), r2.assign_to (m2.borrowed Shr), call u1 "swap_via_guards" [r1.moved, r2.moved],
      call c1' "mutex_into_inner" [m1.moved], call c2' "mutex_into_inner" [m2.moved],
      call v1 "cell_into_inner" [c1'.moved], call v2 "cell_into_inner" [c2'.moved],
      ret.assign_to (v1.copied.sub v2.copied), .ret] }

def mainSwapViaGuardsMutexDecl : LLBC.FunDecl :=
  let mmTy : LLBC.Ty := .adt (mutexSpec mutexIntTy)
  let (in1, in2, m1, m2) := (Var.of "in1" mutexIntTy, Var.of "in2" mutexIntTy, Var.of "m1" mmTy, Var.of "m2" mmTy)
  let (r1, r2, u1) := (Var.of "r1" (.ref 0 mmTy), Var.of "r2" (.ref 0 mmTy), Var.of "u1" .unit)
  let (in1', in2', v1, v2, ret) := (Var.of "in1_out" mutexIntTy, Var.of "in2_out" mutexIntTy, Var.of "v1" .int, Var.of "v2" .int, Var.of "ret" .int)
  { name := "main_swap_via_guards_mutex", regions := [0], params := []
    locals := [in1.decl, in2.decl, m1.decl, m2.decl, r1.decl, r2.decl, u1.decl, in1'.decl, in2'.decl, v1.decl, v2.decl]
    retVar := ret, retTy := .int
    body := seq [call in1 "mutex_new_int" [i 10], call in2 "mutex_new_int" [i 20], call m1 "mutex_new" [in1.moved], call m2 "mutex_new" [in2.moved],
      r1.assign_to (m1.borrowed Shr), r2.assign_to (m2.borrowed Shr), call u1 "swap_via_guards" [r1.moved, r2.moved],
      call in1' "mutex_into_inner" [m1.moved], call in2' "mutex_into_inner" [m2.moved],
      call v1 "mutex_into_inner_int" [in1'.moved], call v2 "mutex_into_inner_int" [in2'.moved],
      ret.assign_to (v1.copied.sub v2.copied), .ret] }

/-! ### 4.5 Caller `WellFormed` (`funDeclNestedSigWF` / `funDeclDagSigWF`) Proofs -/

def allConcreteCallers : List LLBC.FunDecl :=
  [ mainIdIntDecl, mainIdMutIntDecl, mainSwapIntDecl, mainSwapMutIntDecl,
    mainChooseIntDecl, mainChooseMutIntDecl, mainFMut2IntDecl, mainFMut2MutIntDecl,
    mainIdCellDecl, mainSwapCellDecl, mainChooseCellDecl, mainFMut2CellDecl,
    mainIdMutexDecl, mainIdMutexGuardDecl, mainSwapMutexDecl, mainChooseMutexDecl, mainFMut2MutexDecl,
    mainSwapViaGuardsIntDecl, mainSwapViaGuardsCellDecl, mainSwapViaGuardsMutexDecl ]

theorem allConcreteCallers_names_nodup : (allConcreteCallers.map (·.name)).Nodup := by decide

theorem allConcreteCallers_wf :
    ∀ fd ∈ allConcreteCallers, funDeclNestedSigWF (SafeFunDecl.ofDecl fd).toSymbolicFunDecl = true := by
  intro fd hfd
  simp only [allConcreteCallers, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### 4.6 Shared `Cell<Int>` `ExternFunNested.fSem` WP Helpers -/

section SharedCellIntFSemWP

theorem wpWith_cellNew_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (n : Int) (name : String)
    (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      (∀ cid : Nat, cellModel cid (.lit (.int n)) -∗ Q (.inl (.adt "Cell" (.nat cid), []))) -∗
      wpWith MSpec M Φ_panic
        ((cellNewExternOf .int name).toNested.fSem [.lit (.int n)]) Q := by
  iintro HQ
  have heq : (cellNewExternOf .int name).toNested.fSem [.lit (.int n)] =
      ITree.bind (SpecE.call "cell" "new" [.lit (.int n)]
        (.data (.adt "Cell" .nat)) (some (1, .bot .int))).catchUnwind
        (fun
          | .inl cid => ITree.ret (.inl (.adt "Cell" (.nat cid), []))
          | .inr ()  => ITree.ret (.inr [])) := by
    dsimp only [cellNewExternOf, ExternFun.toNested, ExternFun.ofFnLean]
    erw [wrapFnToSem_toDataTuple (fd := (cellNewSigOf .int name).toSymbolicStub) (args := n)]
    rw [ite_eq_right_iff.mpr (fun h => Bool.noConfusion h)]
    congr 1; funext x; cases x <;> rfl
  rw [heq, wpWith_bind_eq, wpWith_catchUnwind_eq]
  have h1 := wp_cell_new_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := iprop(False)) .int n
  dsimp only [toSymbolicTy, toDataVal] at h1
  rw [SpecE.call]
  ihave H1 := h1
  iapply (wpWith_wand₂ (MSpecs := MSpec) (M := M)) $$ [] [HQ] H1
  · iintro %hf; exact False.elim hf
  · iintro %cid Hmod
    dsimp only []
    rw [wpWith_ret]; imodintro
    iapply HQ $$ Hmod

theorem wp_cellNew_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset}
    (n : Int) (name : String)
    (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      (∀ cid : Nat, cellModel cid (.lit (.int n)) -∗ Q (.inl (.adt "Cell" (.nat cid), []))) -∗
      ITree.Iris.wp MSpec M
        ((cellNewExternOf .int name).toNested.fSem [.lit (.int n)]) Q := by
  dsimp only [ITree.Iris.wp]
  exact wpWith_cellNew_int_fSem hc n name Q

theorem wpWith_cellSet_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (hnb : (toSymbolicTy .int).hasBorrows = Bool.false)
    (cid : Nat) {hv_old : LLBCSharp.DataVal} (n : Int) (name : String)
    (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      cellModel cid hv_old -∗
      (cellModel cid (.lit (.int n)) -∗ Q (.inl (.lit .unit, []))) -∗
      wpWith MSpec M Φ_panic
        ((cellSetExternOf .int hnb name).toNested.fSem [.adt "Cell" (.nat cid), .lit (.int n)]) Q := by
  iintro Hmod HQ
  have heq : (cellSetExternOf .int hnb name).toNested.fSem [.adt "Cell" (.nat cid), .lit (.int n)] =
      ITree.bind (SpecE.call "cell" "set" [.adt "Cell" (.nat cid), .lit (.int n)]
        (.data .unit) (some (1, .bot .int))).catchUnwind
        (fun
          | .inl _  => ITree.ret (.inl (.lit .unit, []))
          | .inr () => ITree.ret (.inr [])) := by
    dsimp only [cellSetExternOf, ExternFun.toNested, ExternFun.ofFnLean]
    erw [wrapFnToSem_toDataTuple (fd := (cellSetSigOf .int name).toSymbolicStub) (args := (cid, n))]
    rw [ite_eq_right_iff.mpr (fun h => Bool.noConfusion h)]
    congr 1; funext x; cases x <;> rfl
  rw [heq, wpWith_bind_eq, wpWith_catchUnwind_eq]
  have h1 := wp_cell_set_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := iprop(False))
    .int cid (hv_old := hv_old) n
  dsimp only [toSymbolicTy, toDataVal] at h1
  rw [SpecE.call]
  ihave H1 := h1 $$ Hmod
  iapply (wpWith_wand₂ (MSpecs := MSpec) (M := M)) $$ [] [HQ] H1
  · iintro %hf; exact False.elim hf
  · iintro %_ Hmod'
    dsimp only []
    rw [wpWith_ret]; imodintro
    iapply HQ $$ Hmod'

theorem wp_cellSet_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset}
    (hnb : (toSymbolicTy .int).hasBorrows = Bool.false)
    (cid : Nat) {hv_old : LLBCSharp.DataVal} (n : Int) (name : String)
    (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      cellModel cid hv_old -∗
      (cellModel cid (.lit (.int n)) -∗ Q (.inl (.lit .unit, []))) -∗
      ITree.Iris.wp MSpec M
        ((cellSetExternOf .int hnb name).toNested.fSem [.adt "Cell" (.nat cid), .lit (.int n)]) Q := by
  dsimp only [ITree.Iris.wp]
  exact wpWith_cellSet_int_fSem hc hnb cid n name Q

theorem wpWith_cellGet_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (hnb : (toSymbolicTy .int).hasBorrows = Bool.false)
    (cid : Nat) (n : Int) (name : String)
    (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      cellModel cid (.lit (.int n)) -∗
      (cellModel cid (.lit (.int n)) -∗ Q (.inl (.lit (.int n), []))) -∗
      wpWith MSpec M Φ_panic
        ((cellGetExternOf .int hnb name).toNested.fSem [.adt "Cell" (.nat cid)]) Q := by
  iintro Hmod HQ
  have heq : (cellGetExternOf .int hnb name).toNested.fSem [.adt "Cell" (.nat cid)] =
      ITree.bind (ITree.bind (SpecE.call "cell" "get" [.adt "Cell" (.nat cid)]
        (.data .int) (some (1, .bot .int))) (fun z => .ret (dataToEraseTy .int z))).catchUnwind
        (fun
          | .inl res => ITree.ret (.inl (.lit (.int res), []))
          | .inr ()  => ITree.ret (.inr [])) := by
    dsimp only [cellGetExternOf, ExternFun.toNested, ExternFun.ofFnLean]
    erw [wrapFnToSem_toDataTuple (fd := (cellGetSigOf .int name).toSymbolicStub) (args := cid)]
    rw [ite_eq_right_iff.mpr (fun h => Bool.noConfusion h)]
    congr 1; funext x; cases x <;> rfl
  rw [heq, wpWith_bind_eq, wpWith_catchUnwind_eq, wpWith_bind_eq]
  have h1 := wp_cell_get_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := iprop(False))
    .int .int cid n
  dsimp only [toSymbolicTy, eraseTyData, toDataVal, fromDataValD] at h1
  rw [SpecE.call]
  ihave H1 := h1 $$ Hmod
  iapply (wpWith_wand₂ (MSpecs := MSpec) (M := M)) $$ [] [HQ] H1
  · iintro %hf; exact False.elim hf
  · iintro %z ⟨%hz, Hmod'⟩
    rw [hz]
    simp only [dataToEraseTy, ofDataValD, Option.getD]
    rw [wpWith_ret]; imodintro
    rw [wpWith_ret]; imodintro
    iapply HQ $$ Hmod'

theorem wp_cellGet_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset}
    (hnb : (toSymbolicTy .int).hasBorrows = Bool.false)
    (cid : Nat) (n : Int) (name : String)
    (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      cellModel cid (.lit (.int n)) -∗
      (cellModel cid (.lit (.int n)) -∗ Q (.inl (.lit (.int n), []))) -∗
      ITree.Iris.wp MSpec M
        ((cellGetExternOf .int hnb name).toNested.fSem [.adt "Cell" (.nat cid)]) Q := by
  dsimp only [ITree.Iris.wp]
  exact wpWith_cellGet_int_fSem hc hnb cid n name Q

theorem wpWith_cellIntoInner_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (cid : Nat) (n : Int) (name : String)
    (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      cellModel cid (.lit (.int n)) -∗
      Q (.inl (.lit (.int n), [])) -∗
      wpWith MSpec M Φ_panic
        ((cellIntoInnerExternOf .int name).toNested.fSem [.adt "Cell" (.nat cid)]) Q := by
  iintro Hmod HQ
  have heq : (cellIntoInnerExternOf .int name).toNested.fSem [.adt "Cell" (.nat cid)] =
      ITree.bind (ITree.bind (SpecE.call "cell" "into_inner" [.adt "Cell" (.nat cid)]
        (.data .int) (some (1, .bot .int))) (fun z => .ret (dataToEraseTy .int z))).catchUnwind
        (fun
          | .inl res => ITree.ret (.inl (.lit (.int res), []))
          | .inr ()  => ITree.ret (.inr [])) := by
    dsimp only [cellIntoInnerExternOf, ExternFun.toNested, ExternFun.ofFnLean]
    erw [wrapFnToSem_toDataTuple (fd := (cellIntoInnerSigOf .int name).toSymbolicStub) (args := cid)]
    rw [ite_eq_right_iff.mpr (fun h => Bool.noConfusion h)]
    congr 1; funext x; cases x <;> rfl
  rw [heq, wpWith_bind_eq, wpWith_catchUnwind_eq, wpWith_bind_eq]
  have h1 := wp_cell_into_inner_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := iprop(False))
    .int .int cid n
  dsimp only [toSymbolicTy, eraseTyData, toDataVal, fromDataValD] at h1
  rw [SpecE.call]
  ihave H1 := h1 $$ Hmod
  iapply (wpWith_wand₂ (MSpecs := MSpec) (M := M)) $$ [] [HQ] H1
  · iintro %hf; exact False.elim hf
  · iintro %z %hz
    rw [hz]
    simp only [dataToEraseTy, ofDataValD, Option.getD]
    rw [wpWith_ret]; imodintro
    rw [wpWith_ret]; imodintro
    iexact HQ

theorem wp_cellIntoInner_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset}
    (cid : Nat) (n : Int) (name : String)
    (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      cellModel cid (.lit (.int n)) -∗
      Q (.inl (.lit (.int n), [])) -∗
      ITree.Iris.wp MSpec M
        ((cellIntoInnerExternOf .int name).toNested.fSem [.adt "Cell" (.nat cid)]) Q := by
  dsimp only [ITree.Iris.wp]
  exact wpWith_cellIntoInner_int_fSem hc cid n name Q

end SharedCellIntFSemWP

end LeanDev.LLBC.GenericSafeExterns
