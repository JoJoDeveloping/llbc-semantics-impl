import LeanDev.Examples.Lib.MemSwapBorrow

/-!
# `core::mem::swap<&'b T>` DAG Extern Spec & Body Soundness (`Stage 2b`)

Specializes the parameterized `memSwapBorrowExternOf` extern wrapper from
`LeanDev.Examples.Lib.MemSwapBorrow` to shared-borrow payloads `τ = .ref b τ_in`
(with `b ≠ 0`, `b ≠ 1`, `τ_in.hasBorrows = false`), and specifically `.ref b .int`.
-/

namespace LeanDev.LLBC.MemSwapLib

open LLBCSharp LLBCSharp.IrisWP LLBC.Iris PL.Iris
open _root_.Iris _root_.Iris.BI

section SharedBorrowMemSwap

private theorem list_exists_2_of_len_eq_shr {α : Type _} :
    ∀ {xs : List α}, xs.length = 2 → ∃ a b, xs = [a, b]
  | [a, b], _ => ⟨a, b, rfl⟩

private theorem list_exists_1_of_len_eq_shr {α : Type _} :
    ∀ {xs : List α}, xs.length = 1 → ∃ a, xs = [a]
  | [a], _ => ⟨a, rfl⟩

private theorem hasBorrows_toSymbolicTy_shr (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).hasBorrows = τ.hasBorrows := by
  match τ with
  | .bool | .int | .unit | .rawPtr _ => rfl
  | .unsafeCell τ' =>
    simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows]
    exact hasBorrows_toSymbolicTy_shr τ'
  | .pair τ₁ τ₂ | .sum τ₁ τ₂ =>
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows,
      hasBorrows_toSymbolicTy_shr τ₁, hasBorrows_toSymbolicTy_shr τ₂]
  | .ref _ _ | .refMut _ _ => rfl
  | .adt s =>
    simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows]

private theorem hasTopRef_false_of_hasBorrows_false :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = Bool.false → τ.hasTopRef = Bool.false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .adt _, _ => rfl
  | .pair τ₀ τ₁, hnb | .sum τ₀ τ₁, hnb => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [LLBCSharp.Ty.hasTopRef,
      hasTopRef_false_of_hasBorrows_false τ₀ hnb.1,
      hasTopRef_false_of_hasBorrows_false τ₁ hnb.2]
  | .ref _ _, hnb | .refMut _ _, hnb => by simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem flatMut_of_hasBorrows_false :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = Bool.false → τ.flatMut = Bool.true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, hnb | .sum τ₀ τ₁, hnb => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [LLBCSharp.Ty.flatMut,
      flatMut_of_hasBorrows_false τ₀ hnb.1,
      flatMut_of_hasBorrows_false τ₁ hnb.2]
  | .unsafeCell τ₀, hnb => by
    simp only [LLBCSharp.Ty.hasBorrows] at hnb
    simp [LLBCSharp.Ty.flatMut, hnb]
  | .adt s, hnb => by
    simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at hnb
    simp [LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut_eq, hnb.2]
  | .ref _ _, hnb | .refMut _ _, hnb => by simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem collectNestedOuterRegions_nil_of_hasBorrows_false
    (outer : LLBCSharp.RegionVar) :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = Bool.false →
      τ.collectNestedOuterRegions outer = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .unsafeCell τ₀, hnb => collectNestedOuterRegions_nil_of_hasBorrows_false outer τ₀ hnb
  | .pair τ₀ τ₁, hnb | .sum τ₀ τ₁, hnb => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [LLBCSharp.Ty.collectNestedOuterRegions,
      collectNestedOuterRegions_nil_of_hasBorrows_false outer τ₀ hnb.1,
      collectNestedOuterRegions_nil_of_hasBorrows_false outer τ₁ hnb.2]
  | .ref _ _, hnb | .refMut _ _, hnb => by simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem collectNestedOuterRegionsDag_nil_of_hasBorrows_false
    (outer : LLBCSharp.RegionVar) :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = Bool.false →
      τ.collectNestedOuterRegionsDag outer = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .unsafeCell τ₀, hnb => collectNestedOuterRegionsDag_nil_of_hasBorrows_false outer τ₀ hnb
  | .pair τ₀ τ₁, hnb | .sum τ₀ τ₁, hnb => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [LLBCSharp.Ty.collectNestedOuterRegionsDag,
      collectNestedOuterRegionsDag_nil_of_hasBorrows_false outer τ₀ hnb.1,
      collectNestedOuterRegionsDag_nil_of_hasBorrows_false outer τ₁ hnb.2]
  | .ref _ _, hnb | .refMut _ _, hnb => by simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem noRefInRef_of_hasBorrows_false_shr :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = Bool.false → τ.noRefInRef = Bool.true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .unsafeCell τ₀, hnb => noRefInRef_of_hasBorrows_false_shr τ₀ hnb
  | .pair τ₀ τ₁, hnb | .sum τ₀ τ₁, hnb => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [LLBCSharp.Ty.noRefInRef,
      noRefInRef_of_hasBorrows_false_shr τ₀ hnb.1,
      noRefInRef_of_hasBorrows_false_shr τ₁ hnb.2]
  | .ref _ _, hnb | .refMut _ _, hnb => by simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem hasSelfNestedMut_false_of_hasBorrows_false :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = Bool.false → τ.hasSelfNestedMut = Bool.false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .unsafeCell τ₀, hnb => hasSelfNestedMut_false_of_hasBorrows_false τ₀ hnb
  | .pair τ₀ τ₁, hnb | .sum τ₀ τ₁, hnb => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [LLBCSharp.Ty.hasSelfNestedMut,
      hasSelfNestedMut_false_of_hasBorrows_false τ₀ hnb.1,
      hasSelfNestedMut_false_of_hasBorrows_false τ₁ hnb.2]
  | .ref _ _, hnb | .refMut _ _, hnb => by simp [LLBCSharp.Ty.hasBorrows] at hnb

theorem memSwapBorrowInnerRegs_ref (b : LLBC.RegionVar) (τ_in : LLBC.Ty)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hall : (LLBCSharp.toSymbolicTy τ_in).allRegions = []) :
    memSwapBorrowInnerRegs (.ref b τ_in) = [b] := by
  dsimp only [memSwapBorrowInnerRegs, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions]
  rw [hall]
  simp [hb0, hb1]
  rfl

theorem memSwapBorrowInferRemSlotTys_ref_expanded (b : LLBC.RegionVar) (τ_in : LLBC.Ty)
    (name : String) :
    LLBCSharp.inferRemSlotTysFunSig
      { name := name, regions := [0, 1] ++ [b],
        params := [("a", .refMut 0 (.ref b τ_in)), ("b", .refMut 1 (.ref b τ_in))],
        retTy := .unit } = [] := by
  dsimp only [LLBCSharp.inferRemSlotTysFunSig, LLBCSharp.inferRemSlotTysSig,
    List.map, Function.comp_def, LLBCSharp.toSymbolicTy]
  refine List.filterMap_eq_nil_iff.mpr fun ρ _ => ?_
  simp [LLBCSharp.Ty.nestedMutInnerDataTysAtDag, LLBCSharp.giveBackDataTyDag?,
    LLBCSharp.giveBackDataTy?, LLBCSharp.subtractSlotDataTys, LLBCSharp.eraseAllExact?]

theorem memSwapBorrowExternOf_funDeclDagSigWF_ref
    {Eff : LeanDev.ITree.Effect}
    (b : LLBC.RegionVar) (τ_in : LLBC.Ty) (name : String := "mem_swap")
    (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hnb : τ_in.hasBorrows = Bool.false)
    (hall : (LLBCSharp.toSymbolicTy τ_in).allRegions = [])
    (hbs : b ≠ LLBCSharp.staticRegion := by decide) :
    LeanDev.funDeclDagSigWF
        (memSwapBorrowExternOf (Eff := Eff) (.ref b τ_in) name).toSymbolicStub =
      Bool.true := by
  have hinner := memSwapBorrowInnerRegs_ref b τ_in hb0 hb1 hall
  have hrem := memSwapBorrowInferRemSlotTys_ref_expanded b τ_in name
  have hnb_sym : (LLBCSharp.toSymbolicTy τ_in).hasBorrows = Bool.false := by
    rw [hasBorrows_toSymbolicTy_shr τ_in]; exact hnb
  have href_sym : (LLBCSharp.toSymbolicTy τ_in).hasRef = Bool.false :=
    LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb_sym
  have htop_sym : (LLBCSharp.toSymbolicTy τ_in).hasTopRef = Bool.false :=
    hasTopRef_false_of_hasBorrows_false _ hnb_sym
  have hnref_sym : (LLBCSharp.toSymbolicTy τ_in).noRefInRef = Bool.true :=
    noRefInRef_of_hasBorrows_false_shr _ hnb_sym
  have hshape_sym : (LLBCSharp.toSymbolicTy τ_in).nestedMutShapeOk = Bool.true :=
    LLBCSharp.Ty.hasBorrows_false_imp_nestedMutShapeOk hnb_sym
  have hst_shape_sym : (LLBCSharp.toSymbolicTy τ_in).staticShapeOk = Bool.true :=
    LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hnb_sym
  have hcont_st : (LLBCSharp.toSymbolicTy τ_in).containsRegion LLBCSharp.staticRegion = Bool.false :=
    LLBCSharp.Ty.containsRegion_false_of_hasBorrows_false LLBCSharp.staticRegion hnb_sym
  have hflat_sym : (LLBCSharp.toSymbolicTy τ_in).flatMut = Bool.true :=
    flatMut_of_hasBorrows_false _ hnb_sym
  have hself_sym : (LLBCSharp.toSymbolicTy τ_in).hasSelfNestedMut = Bool.false :=
    hasSelfNestedMut_false_of_hasBorrows_false _ hnb_sym
  have hcont_0 : (LLBCSharp.toSymbolicTy τ_in).containsRegion 0 = Bool.false :=
    LLBCSharp.IrisWP.Ty.containsRegion_false_of_hasBorrows_false 0 hnb_sym
  have hcont_1 : (LLBCSharp.toSymbolicTy τ_in).containsRegion 1 = Bool.false :=
    LLBCSharp.IrisWP.Ty.containsRegion_false_of_hasBorrows_false 1 hnb_sym
  have hcont_b : (LLBCSharp.toSymbolicTy τ_in).containsRegion b = Bool.false :=
    LLBCSharp.IrisWP.Ty.containsRegion_false_of_hasBorrows_false b hnb_sym
  have houter0 : (LLBCSharp.toSymbolicTy τ_in).collectNestedOuterRegions 0 = [] :=
    collectNestedOuterRegions_nil_of_hasBorrows_false 0 _ hnb_sym
  have houter1 : (LLBCSharp.toSymbolicTy τ_in).collectNestedOuterRegions 1 = [] :=
    collectNestedOuterRegions_nil_of_hasBorrows_false 1 _ hnb_sym
  have houterb : (LLBCSharp.toSymbolicTy τ_in).collectNestedOuterRegions b = [] :=
    collectNestedOuterRegions_nil_of_hasBorrows_false b _ hnb_sym
  have houterDag0 : (LLBCSharp.toSymbolicTy τ_in).collectNestedOuterRegionsDag 0 = [] :=
    collectNestedOuterRegionsDag_nil_of_hasBorrows_false 0 _ hnb_sym
  have houterDag1 : (LLBCSharp.toSymbolicTy τ_in).collectNestedOuterRegionsDag 1 = [] :=
    collectNestedOuterRegionsDag_nil_of_hasBorrows_false 1 _ hnb_sym
  have houterDagb : (LLBCSharp.toSymbolicTy τ_in).collectNestedOuterRegionsDag b = [] :=
    collectNestedOuterRegionsDag_nil_of_hasBorrows_false b _ hnb_sym
  dsimp only [ExternFunNested.toSymbolicStub, ExternFunNested.stubOfSig, memSwapBorrowExternOf, memSwapBorrowSigOf]
  rw [hinner, hrem]
  simp [LLBC.FunSig.toSymbolicStub, LeanDev.funDeclDagSigWF, LLBCSharp.FunDecl.regionsStaticWF,
    LLBCSharp.Ty.staticShapeOk, LLBCSharp.Ty.nonStaticRegions, LLBCSharp.Stmt.staticShapeOk,
    LLBCSharp.nestedInnerRegionsOf, LLBCSharp.isNestedInnerRegion,
    LLBCSharp.hasSelfNestedMut, LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions,
    LLBCSharp.Ty.allRegions, LLBCSharp.Ty.containsRegion, LLBCSharp.Ty.hasBorrows,
    LLBCSharp.Ty.noRefInRef, LLBCSharp.Ty.flatMut, LLBCSharp.Ty.hasSelfNestedMut,
    LLBCSharp.toSymbolicTy, htop_sym, hnref_sym, hflat_sym, hself_sym,
    hst_shape_sym, hcont_st, hbs, hbs.symm,
    hcont_0, hcont_1, hcont_b, houter0, houter1, houterb, hall, hb0, hb1, hb0.symm, hb1.symm]
  exact ⟨⟨by decide, by decide⟩, .inl (by decide)⟩

theorem memSwapBorrowExternOf_wellFormedDag_ref
    {Eff : LeanDev.ITree.Effect}
    {b : LLBC.RegionVar} {τ_in : LLBC.Ty}
    (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hnb : τ_in.hasBorrows = Bool.false)
    (hall : (LLBCSharp.toSymbolicTy τ_in).allRegions = [])
    (name : String := "mem_swap")
    (hbs : b ≠ LLBCSharp.staticRegion := by decide) :
    (memSwapBorrowExternOf (Eff := Eff) (.ref b τ_in) name).plDecl.MatchesLLBCSig
        (memSwapBorrowExternOf (Eff := Eff) (.ref b τ_in) name).sig ∧
      (memSwapBorrowExternOf (Eff := Eff) (.ref b τ_in) name).sig.regions.Nodup ∧
        LeanDev.funDeclDagSigWF
            (memSwapBorrowExternOf (Eff := Eff) (.ref b τ_in) name).toSymbolicStub =
          Bool.true :=
  ⟨memSwapBorrowExternOf_matchesLLBCSig (.ref b τ_in) name,
   memSwapBorrowExternOf_regions_nodup (.ref b τ_in) name,
   memSwapBorrowExternOf_funDeclDagSigWF_ref b τ_in name hb0 hb1 hnb hall hbs⟩

theorem memSwapBorrowExternOf_wellFormedDag_refInt
    {Eff : LeanDev.ITree.Effect}
    (b : LLBC.RegionVar) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (name : String := "mem_swap")
    (hbs : b ≠ LLBCSharp.staticRegion := by decide) :
    (memSwapBorrowExternOf (Eff := Eff) (.ref b .int) name).plDecl.MatchesLLBCSig
        (memSwapBorrowExternOf (Eff := Eff) (.ref b .int) name).sig ∧
      (memSwapBorrowExternOf (Eff := Eff) (.ref b .int) name).sig.regions.Nodup ∧
        LeanDev.funDeclDagSigWF
            (memSwapBorrowExternOf (Eff := Eff) (.ref b .int) name).toSymbolicStub =
          Bool.true :=
  memSwapBorrowExternOf_wellFormedDag_ref hb0 hb1 rfl rfl name hbs

private theorem tyMatchesDag_refMut_ref_elim
    {ρ_out ρ_in : RegionVar} {τ_in : LLBCSharp.Ty}
    {v : LLBC.Val} {hv : LLBC.DataVal}
    (htm : TyMatchesLLBCDag (.refMut ρ_out (.ref ρ_in τ_in)) v hv) :
    ∃ ℓ_out ℓ_in, v = .borrowMut ℓ_out (.borrowShr ℓ_in) ∧
      DataValHasTy hv (LLBCSharp.eraseTyData τ_in) := by
  suffices h : ∀ (τ' : LLBCSharp.Ty),
      τ' = .refMut ρ_out (.ref ρ_in τ_in) → TyMatchesLLBCDag τ' v hv →
      ∃ ℓ_out ℓ_in, v = .borrowMut ℓ_out (.borrowShr ℓ_in) ∧
        DataValHasTy hv (LLBCSharp.eraseTyData τ_in) from
    h _ rfl htm
  intro τ' heq hm
  cases hm with
  | plain hnb _ => subst heq; simp [LLBCSharp.Ty.hasBorrows] at hnb
  | «mut» hnb _ => cases heq; simp [LLBCSharp.Ty.hasBorrows] at hnb
  | mutProj _ _ hsub =>
    cases heq
    cases hsub with
    | ref ht => exact ⟨_, _, rfl, ht⟩
  | pair _ _ | shr _ | left _ _ | right _ _ | adt _ _ _ _ | shrProj _ _ _ => cases heq

private theorem ownValCells_borrowShr_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (a : PL.Addr) (ℓ : LLBC.Loan) :
    ⊢ (LLBC.Iris.ownValCells (GF := GF) γt a (.borrowShr ℓ) -∗
        ∃ a', (ℓ ↦addr a') ∗ (a ↦cell .ptr a')) := by
  rw [LLBC.Iris.ownValCells_borrowShr]
  iintro ⟨%a', #Haddr, Hcell⟩
  iexists a'
  isplitl []; · iexact Haddr
  · iexact Hcell

private theorem ownValCells_borrowShr_reconstruct {hlc : HasLC} {GF : BundledGFunctors}
    [LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (a : PL.Addr) (ℓ : LLBC.Loan) (a' : PL.Addr) :
    ⊢ ((ℓ ↦addr a') ∗ (a ↦cell .ptr a') -∗
        LLBC.Iris.ownValCells (GF := GF) γt a (.borrowShr ℓ)) := by
  rw [LLBC.Iris.ownValCells_borrowShr]
  iintro ⟨#Haddr, Hcell⟩
  iexists a'
  isplitl []; · iexact Haddr
  · iexact Hcell

private theorem loanAddrTok_slice_ne_shr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBCGS hlc GF]
    (ℓ₁ ℓ₂ : LLBC.Loan) (a₁ a₂ : PL.Addr) (vs₁ vs₂ : List PL.Cell)
    (hne₁ : vs₁ ≠ []) (hne₂ : vs₂ ≠ []) :
    ⊢@{IProp GF} ((ℓ₁ ↦addr a₁) -∗ (ℓ₂ ↦addr a₂) -∗ (a₁ ↦slice vs₁) -∗ (a₂ ↦slice vs₂) -∗
        ⌜ℓ₁ ≠ ℓ₂⌝ ∗ (a₁ ↦slice vs₁) ∗ (a₂ ↦slice vs₂)) := by
  iintro #Haddr₁ #Haddr₂ Hsl₁ Hsl₂
  by_cases hℓ : ℓ₁ = ℓ₂
  · subst hℓ
    ihave %ha : ⌜a₁ = a₂⌝ $$ []
    · iapply (LLBC.Iris.loanAddrTok_agree_wand (ℓ := ℓ₁) (a₁ := a₁) (a₂ := a₂)) $$ Haddr₁ Haddr₂
    subst ha
    cases vs₁ with
    | nil => exact absurd rfl hne₁
    | cons c₁ vs₁' =>
      cases vs₂ with
      | nil => exact absurd rfl hne₂
      | cons c₂ vs₂' =>
        rw [PL.Iris.pointsToSlice_cons, PL.Iris.pointsToSlice_cons]
        istart
        icases Hsl₁ with ⟨Hc₁, _⟩
        icases Hsl₂ with ⟨Hc₂, _⟩
        ihave %hval : ⌜✓ (DFrac.own 1 • DFrac.own 1) ∧ c₁ = c₂⌝ $$ [Hc₁ Hc₂]
        · iapply (PL.Iris.pointsToCell_valid_2 (addr := a₁) (c₁ := c₁) (c₂ := c₂))
          iframe Hc₁ Hc₂
        exfalso
        have hlt : (1 : Qp).val < 1 := DFrac.valid_own_op hval.1
        exact absurd hlt (by simp)
  · isplitl []; · ipureintro; exact hℓ
    iframe Hsl₁ Hsl₂

theorem memSwapBorrowExternOf_externFnBodySound_ref
    {hlc : HasLC} (st : Stuckness) {GF : BundledGFunctors} [LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    {lp : LinkedProgNested Eff}
    {b : LLBC.RegionVar} {τ_in : LLBC.Ty}
    (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hnb : τ_in.hasBorrows = Bool.false)
    (hall : (LLBCSharp.toSymbolicTy τ_in).allRegions = [])
    {name : String}
    (hfind : lp.fnEnv name = some (memSwapBorrowExternOf (Eff := Eff) (.ref b τ_in) name).fSem) :
    ExternFnBodySoundNested st MSpecs lp
      (memSwapBorrowExternOf (Eff := Eff) (.ref b τ_in) name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := _root_.LeanDev.lpNestedGS lp
  have hinner := memSwapBorrowInnerRegs_ref b τ_in hb0 hb1 hall
  have hrem := memSwapBorrowInferRemSlotTys_ref_expanded b τ_in name
  have hnb_sym : (LLBCSharp.toSymbolicTy τ_in).hasBorrows = Bool.false := by
    rw [hasBorrows_toSymbolicTy_shr τ_in]; exact hnb
  have href_sym : (LLBCSharp.toSymbolicTy τ_in).hasRef = Bool.false :=
    LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb_sym
  have hflat_sym : (LLBCSharp.toSymbolicTy τ_in).flatMut = Bool.true :=
    flatMut_of_hasBorrows_false _ hnb_sym
  intro γt E hE i hi_name hi_fd
  iintro #Hprog #Hall Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
  have hi_sig_proj : i.fd.hasProjSig = Bool.true := by
    rw [hi_fd]
    dsimp only [ExternFunNested.toSymbolicStub, ExternFunNested.stubOfSig, memSwapBorrowExternOf, memSwapBorrowSigOf,
      LLBCSharp.FunDecl.hasProjSig]
    rw [hinner]
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy, LLBCSharp.Ty.hasBorrows]
  have hi_stage1a : i.fd.isStage1aFlatSig = Bool.false := by
    rw [hi_fd]
    dsimp only [ExternFunNested.toSymbolicStub, ExternFunNested.stubOfSig, memSwapBorrowExternOf, memSwapBorrowSigOf]
    rw [hinner]
    simp [LLBCSharp.FunDecl.isStage1aFlatSig, LLBCSharp.nestedInnerRegionsDagOf, LLBCSharp.isNestedInnerRegionDag,
      LLBCSharp.outerRegionsOfInnerDag, LLBCSharp.Ty.collectNestedOuterRegionsDag, LLBCSharp.Ty.hasBorrows,
      LLBCSharp.Ty.nestedMutShapeOk, hflat_sym, LLBCSharp.Ty.containsRegion,
      LLBCSharp.IrisWP.Ty.containsRegion_false_of_hasBorrows_false 0 hnb_sym,
      LLBCSharp.IrisWP.Ty.containsRegion_false_of_hasBorrows_false 1 hnb_sym,
      LLBCSharp.IrisWP.Ty.containsRegion_false_of_hasBorrows_false b hnb_sym,
      collectNestedOuterRegionsDag_nil_of_hasBorrows_false 0 _ hnb_sym,
      collectNestedOuterRegionsDag_nil_of_hasBorrows_false 1 _ hnb_sym,
      collectNestedOuterRegionsDag_nil_of_hasBorrows_false b _ hnb_sym, LLBCSharp.toSymbolicTy, hb0.symm, hb1.symm]
    decide
  have hi_stage1b : i.fd.isStage1bNested2Sig = Bool.false := by
    rw [hi_fd]; dsimp only [ExternFunNested.toSymbolicStub, ExternFunNested.stubOfSig, memSwapBorrowExternOf, memSwapBorrowSigOf]; rw [hinner]
    simp [LLBCSharp.FunDecl.isStage1bNested2Sig, LLBCSharp.wellShapedNested2Sig, LLBCSharp.nestedInnerRegionsDagOf,
      LLBCSharp.nestedInnerRegionsOf, LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInnerTys,
      LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions, LLBCSharp.Ty.hasBorrows,
      LLBCSharp.Ty.flatMut, hflat_sym, LLBCSharp.Ty.containsRegion,
      LLBCSharp.IrisWP.Ty.containsRegion_false_of_hasBorrows_false 0 hnb_sym,
      LLBCSharp.IrisWP.Ty.containsRegion_false_of_hasBorrows_false 1 hnb_sym,
      LLBCSharp.IrisWP.Ty.containsRegion_false_of_hasBorrows_false b hnb_sym,
      collectNestedOuterRegions_nil_of_hasBorrows_false 0 _ hnb_sym,
      collectNestedOuterRegions_nil_of_hasBorrows_false 1 _ hnb_sym,
      collectNestedOuterRegions_nil_of_hasBorrows_false b _ hnb_sym, LLBCSharp.toSymbolicTy, hb0.symm, hb1.symm]
    intro _ hbody _
    rcases hbody with hnil | ⟨⟨_, h_b⟩, _⟩
    · exact absurd hnil (by decide)
    · rcases h_b with hnil | ⟨_, hlen⟩
      · exact absurd hnil (by decide)
      · exact absurd hlen (by decide)
  irevert Hpre
  unfold LLBCSharp.IrisWP.funSpecPreBodyNested
  iintro ⟨%f_sem, ⟨%hfn_eq, %hlen_llbc, %hlen_hv, %hwf_cond, %htm, %hshr⟩, Hargs, Htoks, Hwp⟩
  have hlen_arg : i.arg_pls.length = 2 := by
    have h := i.hlen_pls
    rw [hi_fd] at h
    simpa [ExternFunNested.toSymbolicStub, memSwapBorrowExternOf, memSwapBorrowSigOf] using h
  have hlen_v : i.arg_llbcs.length = 2 := by
    rw [hi_fd] at hlen_llbc
    simpa [ExternFunNested.toSymbolicStub, memSwapBorrowExternOf, memSwapBorrowSigOf] using hlen_llbc
  have hlen_hv' : i.arg_hvs.length = 2 := by
    rw [hi_fd] at hlen_hv
    simpa [ExternFunNested.toSymbolicStub, memSwapBorrowExternOf, memSwapBorrowSigOf] using hlen_hv
  obtain ⟨vs_a_ptr, vs_b_ptr, hvs_eq⟩ := list_exists_2_of_len_eq_shr hlen_arg
  obtain ⟨v_a_llbc, v_b_llbc, hv_eq⟩ := list_exists_2_of_len_eq_shr hlen_v
  obtain ⟨hv_a, hv_b, hhvs_eq'⟩ := list_exists_2_of_len_eq_shr hlen_hv'
  rw [hvs_eq] at hlen_pb
  obtain ⟨b_a, b_b, rfl⟩ := list_exists_2_of_len_eq_shr hlen_pb
  have hlen_lb' : localBlocks'.length = 1 := by
    simpa [memSwapBorrowExternOf, memSwapPLDeclOf] using hlen_lb
  obtain ⟨b_tmp, rfl⟩ := list_exists_1_of_len_eq_shr hlen_lb'
  have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
      [("a", b_a), ("b", b_b), ("ret", retBlock), ("tmp", b_tmp)] y := by
    intro y; simpa [memSwapBorrowExternOf, memSwapPLDeclOf] using henv y
  have hf_sem_eq : f_sem = memSwapBorrowSem (.ref b τ_in) := by
    have hname : i.fnName = name := hi_name
    rw [hname, hfind] at hfn_eq
    have h1 := Option.some.inj hfn_eq
    exact h1.symm
  rw [hi_stage1a, hi_stage1b] at htm hshr
  simp only [Bool.false_eq_true, ite_false] at htm hshr
  rw [hi_fd] at htm hshr
  dsimp only [ExternFunNested.toSymbolicStub, ExternFunNested.stubOfSig, LLBC.FunSig.toSymbolicStub,
    memSwapBorrowExternOf, memSwapBorrowSigOf] at htm hshr
  rw [hv_eq, hhvs_eq'] at htm hshr
  simp only [List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm_a htm_rest =>
    cases htm_rest with
    | cons htm_b _ =>
      obtain ⟨ℓ_a, ℓ_a2, rfl, hdat_a⟩ := tyMatchesDag_refMut_ref_elim htm_a
      obtain ⟨ℓ_b, ℓ_b2, rfl, hdat_b⟩ := tyMatchesDag_refMut_ref_elim htm_b
      simp only [LLBCSharp.IrisWP.llbcShrLeavesDag, LLBCSharp.Ty.hasRef,
        LLBCSharp.toSymbolicTy, ↓reduceIte, List.cons_append, List.nil_append] at hshr
      cases hshr_cases : i.shrArgs with
      | nil =>
        rw [hshr_cases, ShrTokMatch_nil_cons] at hshr
        exact False.elim hshr
      | cons pa rest₁ =>
        rcases pa with ⟨r_a, ℓ_a2', q_a, u_a⟩
        rw [hshr_cases, ShrTokMatch_cons_cons] at hshr
        simp only [hnb_sym, href_sym, Bool.false_eq_true, ↓reduceIte] at hshr
        rcases hshr with ⟨hr_a, hℓ_a, hplain_a, hsz_ua, hshr_rest⟩
        cases rest₁ with
        | nil =>
          rw [ShrTokMatch_nil_cons] at hshr_rest
          exact False.elim hshr_rest
        | cons pb rest₂ =>
          rcases pb with ⟨r_b, ℓ_b2', q_b, u_b⟩
          rw [ShrTokMatch_cons_cons] at hshr_rest
          simp only [hnb_sym, href_sym, Bool.false_eq_true, ↓reduceIte] at hshr_rest
          rcases hshr_rest with ⟨hr_b, hℓ_b, hplain_b, hsz_ub, hshr_nil⟩
          rw [hr_a, hℓ_a, hr_b, hℓ_b] at hshr_cases
          have hnil_shr : rest₂ = [] := UnsafeAutomation.shrTokMatch_nil_iff.mp hshr_nil
          subst hnil_shr
          irevert Hargs Htoks Hwp
          rw [hvs_eq, hv_eq, hhvs_eq', hr_a, hℓ_a, hr_b, hℓ_b, hf_sem_eq]
          simp only [List.zip_cons_cons, List.zip_nil_left, List.map]
          iintro Hargs Htoks Hwp
          icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_a⟩, Hargs⟩
          icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_b⟩, _⟩
          icases (UnsafeAutomation.ownVal_borrowMut_elim γt ℓ_a (.borrowShr ℓ_a2) vs_a_ptr) $$ Hown_a
            with ⟨%a_a, #Haddr_a, %hvsa_eq, Hcells_a⟩
          icases (UnsafeAutomation.ownVal_borrowMut_elim γt ℓ_b (.borrowShr ℓ_b2) vs_b_ptr) $$ Hown_b
            with ⟨%a_b, #Haddr_b, %hvsb_eq, Hcells_b⟩
          subst hvsa_eq hvsb_eq
          icases (ownValCells_borrowShr_extract γt a_a ℓ_a2) $$ Hcells_a
            with ⟨%a_a2, #Haddr_a2, Hcell_a⟩
          icases (ownValCells_borrowShr_extract γt a_b ℓ_b2) $$ Hcells_b
            with ⟨%a_b2, #Haddr_b2, Hcell_b⟩
          have hsz_ref : (LLBC.Ty.ref b τ_in).sizeof = 1 := rfl
          irevert Hblocks
          dsimp only [memSwapBorrowExternOf, memSwapPLDeclOf]
          rw [hsz_ref]
          simp only [List.cons_append, List.nil_append, List.map,
            List.zip_cons_cons, List.zip_nil_left, PL.Iris.ownBlocks_cons]
          iintro ⟨Hba_sz, Hba_sl, Hbb_sz, Hbb_sl, Hbt_sz, Hbt_sl, _⟩
          have ha_lu : calleeEnv "a" = some b_a := by
            simpa [PL.Iris.lookupVarBlock] using henv' "a"
          have hb_lu : calleeEnv "b" = some b_b := by
            simpa [PL.Iris.lookupVarBlock] using henv' "b"
          have htmp_lu : calleeEnv "tmp" = some b_tmp := by
            simpa [PL.Iris.lookupVarBlock] using henv' "tmp"
          have hret_lu : calleeEnv "ret" = some retBlock := by
            simpa [PL.Iris.lookupVarBlock] using henv' "ret"
          ihave Hsl_a : a_a ↦slice [.ptr a_a2] $$ [Hcell_a]
          · rw [PL.Iris.pointsToSlice_cons, PL.Iris.pointsToSlice_nil]
            isplitl [Hcell_a]; · iexact Hcell_a
            · ipureintro; trivial
          ihave Hsl_b : a_b ↦slice [.ptr a_b2] $$ [Hcell_b]
          · rw [PL.Iris.pointsToSlice_cons, PL.Iris.pointsToSlice_nil]
            isplitl [Hcell_b]; · iexact Hcell_b
            · ipureintro; trivial
          icases (loanAddrTok_slice_ne_shr ℓ_a ℓ_b a_a a_b [.ptr a_a2] [.ptr a_b2]
              (by simp) (by simp)) $$ Haddr_a Haddr_b Hsl_a Hsl_b
            with ⟨%hℓ_ne, Hsl_a, Hsl_b⟩
          irevert Hwp
          dsimp only [memSwapBorrowSem, LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail, Pure.pure]
          rw [LeanDev.ITree.Iris.wpWithAbort_ret]
          iintro HΨ_fupd
          simp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimePlace, PL.Iris.toRuntimeRval,
            PL.Iris.toRuntimeOperand, ha_lu, hb_lu, htmp_lu, hret_lu]
          pl_steps
          have hbt_len : (List.replicate 1 PL.Cell.bot).length = ([PL.Cell.ptr a_a2] : List PL.Cell).length := rfl
          irevert Hbt_sz
          rw [hbt_len]
          iintro Hbt_sz
          ihave Hbvs : PL.Iris.ownBlocks [(b_a, [.ptr a_a]), (b_b, [.ptr a_b]), (b_tmp, [.ptr a_a2])] $$
              [Hba_sz Hba_sl Hbb_sz Hbb_sl Hbt_sz Hbt_sl]
          · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
            iframe Hba_sz Hba_sl Hbb_sz Hbb_sl Hbt_sz Hbt_sl
          iapply (PL.Iris.wp_callWrap_ret
            [(b_a, [.ptr a_a]), (b_b, [.ptr a_b]), (b_tmp, [.ptr a_a2])]
            (localBlocks := [b_a, b_b, b_tmp])
            (retBlock := retBlock) (retSz := 1) (v_ret := [.lit .unit]) rfl rfl)
            $$ Hbvs Hret_sz Hret_sl
          iapply _root_.Iris.BI.later_intro
          ihave Hcell_a' : a_a ↦cell .ptr a_b2 $$ [Hsl_a]
          · irevert Hsl_a
            rw [PL.Iris.pointsToSlice_cons, PL.Iris.pointsToSlice_nil]
            iintro ⟨Hc, _⟩; iexact Hc
          ihave Hcell_b' : a_b ↦cell .ptr a_a2 $$ [Hsl_b]
          · irevert Hsl_b
            rw [PL.Iris.pointsToSlice_cons, PL.Iris.pointsToSlice_nil]
            iintro ⟨Hc, _⟩; iexact Hc
          ihave Hcells_a_new : LLBC.Iris.ownValCells γt a_a (.borrowShr ℓ_b2) $$ [Hcell_a']
          · iapply (ownValCells_borrowShr_reconstruct γt a_a ℓ_b2 a_b2)
            isplitl []; · iexact Haddr_b2
            · iexact Hcell_a'
          ihave Hcells_b_new : LLBC.Iris.ownValCells γt a_b (.borrowShr ℓ_a2) $$ [Hcell_b']
          · iapply (ownValCells_borrowShr_reconstruct γt a_b ℓ_a2 a_a2)
            isplitl []; · iexact Haddr_a2
            · iexact Hcell_b'
          irevert Htoks
          dsimp only [rawShrTokBag, List.map]
          iintro ⟨Htok_a2, Htok_b2, _⟩
          have hi_mut : i.fd.hasNonStaticMutSignature = Bool.true := by
            rw [hi_fd]
            simp [ExternFunNested.toSymbolicStub, LLBC.FunSig.toSymbolicStub,
              LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
              LLBCSharp.toSymbolicTy]
          irevert HΨ_fupd
          rw [hinner]
          iintro HΨ_fupd
          dsimp only [LLBCSharp.IrisWP.funSpecPostNested]
          rw [hi_stage1a, hi_stage1b, hi_mut]
          simp only [Bool.false_eq_true, eq_self, ite_false, ite_true]
          rw [hi_fd]
          dsimp only [ExternFunNested.toSymbolicStub, ExternFunNested.stubOfSig, LLBC.FunSig.toSymbolicStub,
            memSwapBorrowExternOf, memSwapBorrowSigOf]
          rw [hinner, hrem]
          have hshape_sym : (LLBCSharp.toSymbolicTy τ_in).nestedMutShapeOk = Bool.true :=
            LLBCSharp.Ty.hasBorrows_false_imp_nestedMutShapeOk hnb_sym
          have hcont_0 : (LLBCSharp.toSymbolicTy τ_in).containsRegion 0 = Bool.false :=
            LLBCSharp.IrisWP.Ty.containsRegion_false_of_hasBorrows_false 0 hnb_sym
          have hcont_1 : (LLBCSharp.toSymbolicTy τ_in).containsRegion 1 = Bool.false :=
            LLBCSharp.IrisWP.Ty.containsRegion_false_of_hasBorrows_false 1 hnb_sym
          have hcont_b : (LLBCSharp.toSymbolicTy τ_in).containsRegion b = Bool.false :=
            LLBCSharp.IrisWP.Ty.containsRegion_false_of_hasBorrows_false b hnb_sym
          have houterDag0 : (LLBCSharp.toSymbolicTy τ_in).collectNestedOuterRegionsDag 0 = [] :=
            collectNestedOuterRegionsDag_nil_of_hasBorrows_false 0 _ hnb_sym
          have houterDag1 : (LLBCSharp.toSymbolicTy τ_in).collectNestedOuterRegionsDag 1 = [] :=
            collectNestedOuterRegionsDag_nil_of_hasBorrows_false 1 _ hnb_sym
          have houterDagb : (LLBCSharp.toSymbolicTy τ_in).collectNestedOuterRegionsDag b = [] :=
            collectNestedOuterRegionsDag_nil_of_hasBorrows_false b _ hnb_sym
          have hinner_dag : LLBCSharp.nestedInnerRegionsDagOf ([0, 1] ++ [b])
              (List.map Prod.snd (List.map (fun x => (x.fst, LLBCSharp.toSymbolicTy x.snd))
                [("a", LLBC.Ty.refMut 0 (.ref b τ_in)), ("b", LLBC.Ty.refMut 1 (.ref b τ_in))]))
              (LLBCSharp.toSymbolicTy .unit) = [b] := by
            simp [LLBCSharp.nestedInnerRegionsDagOf, LLBCSharp.isNestedInnerRegionDag,
              LLBCSharp.outerRegionsOfInnerDag, LLBCSharp.Ty.collectNestedOuterRegionsDag,
              LLBCSharp.Ty.containsRegion, LLBCSharp.Ty.hasBorrows,
              LLBCSharp.Ty.nestedMutShapeOk, hflat_sym,
              LLBCSharp.toSymbolicTy, hcont_0, hcont_1, hcont_b,
              houterDag0, houterDag1, houterDagb, hb0.symm, hb1.symm]
            decide
          irevert HΨ_fupd
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          iintro HΨ_fupd
          let backHVs : List (LLBCSharp.BackClosure Eff) :=
            [fun _ => pure [hv_b], fun _ => pure [hv_a],
              fun (ins : List DataVal) => pure ins.reverse,
              fun (ins : List DataVal) => pure ins]
          iexists (.lit .unit), (.lit .unit), backHVs, []
          iexists (fun ℓ v_new shr_new =>
              iprop(⌜(ℓ = ℓ_a → v_new = .borrowShr ℓ_b2 ∧ shr_new = [(ℓ_b2, q_b, u_b)]) ∧
                      (ℓ = ℓ_b → v_new = .borrowShr ℓ_a2 ∧ shr_new = [(ℓ_a2, q_a, u_a)])⌝)),
            (fun _ _ _ _ => iprop(False)),
            (fun _ _ => iprop(emp)),
            (fun _ _ _ => iprop(emp)),
            (fun _ _ _ => iprop(emp)),
            (fun r => if r == b then
                iprop(rawShrTok γt ℓ_a2 q_a.toShrFrac u_a ∗ rawShrTok γt ℓ_b2 q_b.toShrFrac u_b)
              else iprop(emp)),
            (fun _ _ => iprop(emp)),
            (fun _ _ => iprop(emp))
          isplitl []
          · ipureintro
            refine ⟨rfl, rfl, rfl, rfl, .plain rfl .unit, ?_, .nil, ?_, ?_, ?_⟩
            · rw [hinner_dag]; rfl
            · intro ℓ v shr hv₁ hv₂; iintro H; iexact H
            · intro ℓ v shr; iintro #H; isplitl []; iexact H; iexact H
            · intro ℓ v shr hv; iintro H; iexfalso; iexact H
          isplitl []
          · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
            isplitl []; ipureintro; rfl; ipureintro; trivial
          isplitl []
          · dsimp only [rawShrTokBag, List.map]; ipureintro; trivial
          isplitl [HΨ_fupd]
          · iexact HΨ_fupd
          rw [hinner_dag]
          have hpair :
              LLBCSharp.IrisWP.pairRegionsWithDagBacks [0, 1, b] [b] backHVs =
                [(0, Bool.false, [fun _ => pure [hv_b]]),
                 (1, Bool.false, [fun _ => pure [hv_a]]),
                 (b, Bool.true, [fun (ins : List DataVal) => pure ins.reverse,
                   fun (ins : List DataVal) => pure ins])] := by
            simp [backHVs, LLBCSharp.IrisWP.pairRegionsWithDagBacks, hb0.symm, hb1.symm]
          rw [show ([0, 1] ++ [b] : List LLBCSharp.RegionVar) = [0, 1, b] from rfl, hpair]
          rw [hv_eq, hshr_cases]
          have hbeq0 : (b == 0) = Bool.false := beq_false_of_ne hb0
          have hbeq1 : (b == 1) = Bool.false := beq_false_of_ne hb1
          rw [BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_singleton.to_eq]
          isplitl [Hcells_a_new Htok_b2]
          · dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpDagMainG]; simp only [Bool.false_eq_true, ite_false]
            isplit; · iintro %habs; simp at habs
            · simp only [List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, List.flatMap_cons,
                List.flatMap_nil, List.map, List.append_nil, List.filterMap_nil, List.eraseDups_nil,
                LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
                LLBCSharp.IrisWP.shrTokAt, LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.dagOuterEdgeDataTysAt,
                LLBCSharp.FunDecl.remEdgeSlotTysFor, LLBCSharp.outlivesChildrenFor, List.filter, List.contains_nil, hbeq0]
              iintro %loanHVs %projMutHVs %Φ_p %Φ %hpure Hwp Hloans Hmut Hrem Houtl HoutlIn HoutlInShr HshrIn HprojShrIn
              have hbor_0 : LLBCSharp.IrisWP.llbcBorrowsOutListAtNested 0
                  [("a", LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in))),
                   ("b", LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in)))]
                  [Val.borrowMut ℓ_a (Val.borrowShr ℓ_a2), Val.borrowMut ℓ_b (Val.borrowShr ℓ_b2)] =
                  [(ℓ_a, LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in))] := by
                simp [LLBCSharp.IrisWP.llbcBorrowsOutListAtNested, LLBCSharp.IrisWP.llbcBorrowsOutAtNested]
              rw [hbor_0]
              cases projMutHVs with
              | cons _ _ => irevert Hloans; simp [LLBCSharp.IrisWP.absMutLoanInputsNested]; iintro %hfalse; exact False.elim hfalse
              | nil =>
                irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail, Pure.pure]; rw [LeanDev.ITree.Iris.wpWithAbort_ret]; iintro >Hwp
                iexists [hv_b]
                isplitl []; · ipureintro; cases (LLBCSharp.outerRegionsOfInnerDagTys [LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in)), LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in))] LLBCSharp.Ty.unit b).contains 0 <;> simp [LLBCSharp.Ty.nestedMutInnerDataTysForOuterDag]
                isplitl [Hwp]; · iexact Hwp
                isplitl [Hcells_a_new Htok_b2]
                · have hnest_ref : LLBCSharp.IrisWP.isNestedMutSlot (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in)) = Bool.true := by
                    simp [LLBCSharp.IrisWP.isNestedMutSlot, LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.nestedMutShapeOk, hflat_sym]
                  simp only [List.length_singleton, List.take_succ_cons, List.take_zero,
                    LLBCSharp.IrisWP.concreteAbsMutOutputsDag, hnest_ref, ↓reduceIte]
                  imodintro; isplitr []
                  · iexists (.borrowShr ℓ_b2), [(ℓ_b2, q_b, u_b)]
                    isplitl [Hcells_a_new]; · dsimp only [LLBC.Iris.mutLoanTok]; iexists a_a; iframe Haddr_a Hcells_a_new
                    isplitl [Htok_b2]
                    · irevert Htok_b2; dsimp only [LLBCSharp.IrisWP.rawShrTok]; iintro Htok_b2
                      dsimp only [LLBCSharp.IrisWP.symRawShrTokBag, LLBCSharp.IrisWP.symRawShrTok]
                      isplitl [Htok_b2]; · iexact Htok_b2
                      · ipureintro; trivial
                    ipureintro
                    refine ⟨⟨fun _ => ⟨rfl, rfl⟩, fun h => False.elim (hℓ_ne h)⟩, .ref hdat_b, ?_⟩
                    simp [LLBCSharp.IrisWP.symShrLeaves, href_sym, hsz_ub, LLBCSharp.IrisWP.SymTyMatchesShr.of_shrPlainValTy hplain_b]
                  · ipureintro; trivial
                isplitl []; · simp [LLBCSharp.IrisWP.concreteProjMut]; imodintro; ipureintro; trivial
                isplitl []; · simp [LLBCSharp.IrisWP.absNestedLoanResiduals]; imodintro; ipureintro; trivial
                isplitl []; · cases (LLBCSharp.outerRegionsOfInnerDagTys [LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in)), LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in))] LLBCSharp.Ty.unit b).contains 0 <;> simp [LLBCSharp.Ty.nestedMutInnerDataTysForOuterDag, LLBCSharp.IrisWP.concreteChildEdgesOut] <;> imodintro <;> ipureintro <;> trivial
                isplitl []; · cases (LLBCSharp.outerRegionsOfInnerDagTys [LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in)), LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in))] LLBCSharp.Ty.unit b).contains 0 <;> simp [BI.BigSepL.bigSepL_singleton.to_eq, BI.BigSepL.bigSepL_nil.to_eq] <;> ipureintro <;> trivial
                isplitl []; · cases (LLBCSharp.outerRegionsOfInnerDagTys [LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in)), LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in))] LLBCSharp.Ty.unit b).contains 0 <;> simp [LLBCSharp.Ty.nestedMutInnerDataTysForOuterDag, LLBCSharp.IrisWP.concreteChildEdgesOut] <;> imodintro <;> ipureintro <;> trivial
                isplitl []; · simp [BI.BigSepL.bigSepL_nil.to_eq]; ipureintro; trivial
                isplitl []; · simp [LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
                · simp [LLBCSharp.IrisWP.concreteProjShr]; ipureintro; trivial
          isplitl [Hcells_b_new Htok_a2]
          · dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpDagMainG]; simp only [Bool.false_eq_true, ite_false]
            isplit; · iintro %habs; simp at habs
            · simp only [List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, List.flatMap_cons,
                List.flatMap_nil, List.map, List.append_nil, List.filterMap_nil, List.eraseDups_nil,
                LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
                LLBCSharp.IrisWP.shrTokAt, LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.dagOuterEdgeDataTysAt,
                LLBCSharp.FunDecl.remEdgeSlotTysFor, LLBCSharp.outlivesChildrenFor, List.filter, List.contains_nil, hbeq1]
              iintro %loanHVs %projMutHVs %Φ_p %Φ %hpure Hwp Hloans Hmut Hrem Houtl HoutlIn HoutlInShr HshrIn HprojShrIn
              have hbor_1 : LLBCSharp.IrisWP.llbcBorrowsOutListAtNested 1
                  [("a", LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in))),
                   ("b", LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in)))]
                  [Val.borrowMut ℓ_a (Val.borrowShr ℓ_a2), Val.borrowMut ℓ_b (Val.borrowShr ℓ_b2)] =
                  [(ℓ_b, LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in))] := by
                simp [LLBCSharp.IrisWP.llbcBorrowsOutListAtNested, LLBCSharp.IrisWP.llbcBorrowsOutAtNested]
              rw [hbor_1]
              cases projMutHVs with
              | cons _ _ => irevert Hloans; simp [LLBCSharp.IrisWP.absMutLoanInputsNested]; iintro %hfalse; exact False.elim hfalse
              | nil =>
                irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail, Pure.pure]; rw [LeanDev.ITree.Iris.wpWithAbort_ret]; iintro >Hwp
                iexists [hv_a]
                isplitl []; · ipureintro; cases (LLBCSharp.outerRegionsOfInnerDagTys [LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in)), LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in))] LLBCSharp.Ty.unit b).contains 1 <;> simp [LLBCSharp.Ty.nestedMutInnerDataTysForOuterDag]
                isplitl [Hwp]; · iexact Hwp
                isplitl [Hcells_b_new Htok_a2]
                · have hnest_ref : LLBCSharp.IrisWP.isNestedMutSlot (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in)) = Bool.true := by
                    simp [LLBCSharp.IrisWP.isNestedMutSlot, LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.nestedMutShapeOk, hflat_sym]
                  simp only [List.length_singleton, List.take_succ_cons, List.take_zero,
                    LLBCSharp.IrisWP.concreteAbsMutOutputsDag, hnest_ref, ↓reduceIte]
                  imodintro; isplitr []
                  · iexists (.borrowShr ℓ_a2), [(ℓ_a2, q_a, u_a)]
                    isplitl [Hcells_b_new]; · dsimp only [LLBC.Iris.mutLoanTok]; iexists a_b; iframe Haddr_b Hcells_b_new
                    isplitl [Htok_a2]
                    · irevert Htok_a2; dsimp only [LLBCSharp.IrisWP.rawShrTok]; iintro Htok_a2
                      dsimp only [LLBCSharp.IrisWP.symRawShrTokBag, LLBCSharp.IrisWP.symRawShrTok]
                      isplitl [Htok_a2]; · iexact Htok_a2
                      · ipureintro; trivial
                    ipureintro
                    refine ⟨⟨fun h => False.elim (hℓ_ne.symm h), fun _ => ⟨rfl, rfl⟩⟩, .ref hdat_a, ?_⟩
                    simp [LLBCSharp.IrisWP.symShrLeaves, href_sym, hsz_ua, LLBCSharp.IrisWP.SymTyMatchesShr.of_shrPlainValTy hplain_a]
                  · ipureintro; trivial
                isplitl []; · simp [LLBCSharp.IrisWP.concreteProjMut]; imodintro; ipureintro; trivial
                isplitl []; · simp [LLBCSharp.IrisWP.absNestedLoanResiduals]; imodintro; ipureintro; trivial
                isplitl []; · cases (LLBCSharp.outerRegionsOfInnerDagTys [LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in)), LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in))] LLBCSharp.Ty.unit b).contains 1 <;> simp [LLBCSharp.Ty.nestedMutInnerDataTysForOuterDag, LLBCSharp.IrisWP.concreteChildEdgesOut] <;> imodintro <;> ipureintro <;> trivial
                isplitl []; · cases (LLBCSharp.outerRegionsOfInnerDagTys [LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in)), LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in))] LLBCSharp.Ty.unit b).contains 1 <;> simp [BI.BigSepL.bigSepL_singleton.to_eq, BI.BigSepL.bigSepL_nil.to_eq] <;> ipureintro <;> trivial
                isplitl []; · cases (LLBCSharp.outerRegionsOfInnerDagTys [LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in)), LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in))] LLBCSharp.Ty.unit b).contains 1 <;> simp [LLBCSharp.Ty.nestedMutInnerDataTysForOuterDag, LLBCSharp.IrisWP.concreteChildEdgesOut] <;> imodintro <;> ipureintro <;> trivial
                isplitl []; · simp [BI.BigSepL.bigSepL_nil.to_eq]; ipureintro; trivial
                isplitl []; · simp [LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
                · simp [LLBCSharp.IrisWP.concreteProjShr]; ipureintro; trivial
          · dsimp only
            simp only [ite_true]
            isplitl []
            · dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpDagPipeG]
              isplit
              · iintro %habs; simp at habs
              · have hbne0 : (0 != b) = Bool.true := bne_iff_ne.mpr hb0.symm
                have hbne1 : (1 != b) = Bool.true := bne_iff_ne.mpr hb1.symm
                have hdag_edge_0 : ∀ ρ' rst rest,
                    ({ name := name, regions := [0, 1, b],
                       params := [("a", LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in))),
                                  ("b", LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.ref b (LLBCSharp.toSymbolicTy τ_in)))],
                       locals := [], retVar := "_extern_ret", retTy := LLBCSharp.Ty.unit,
                       body := LLBCSharp.Stmt.panic, remSlotTys := rst, remEdgeSlotTys := rest } : LLBCSharp.FunDecl).dagOuterEdgeDataTysAt
                        ρ' b = [] := fun ρ' _ _ => by
                  simp [LLBCSharp.FunDecl.dagOuterEdgeDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysForOuterDag]
                simp only [List.map, List.append_nil, List.filterMap_nil, LLBCSharp.toSymbolicTy,
                  LLBCSharp.FunDecl.remSlotTysFor, LLBCSharp.IrisWP.llbcDagPendingLoansListAt,
                  LLBCSharp.IrisWP.llbcDagPendingBorrowsAt, LLBCSharp.IrisWP.llbcDagPendingLoansAt,
                  LLBCSharp.giveBackDataTyDag?, LLBCSharp.Ty.containsRegion, LLBCSharp.Ty.hasBorrows,
                  LLBCSharp.Ty.nestedMutShapeOk, hflat_sym, hcont_b, hdag_edge_0, beq_self_eq_true,
                  hbne0, hbne1, Bool.and_self, Bool.true_or, ↓reduceIte, List.length_nil]
                have hsum_zero : ∀ xs : List LLBCSharp.RegionVar,
                    (List.map Prod.snd (List.map (fun ρ' => (ρ', 0)) xs)).sum = 0 := by
                  intro xs; induction xs with
                  | nil => rfl
                  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih
                rw [hsum_zero]
                iintro %pipeIns %Φ_p %Φ %hpure Hwp Hpend Houtl HoutlShr
                have hpipe_nil : pipeIns = [] := List.eq_nil_of_length_eq_zero hpure; subst hpipe_nil
                irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail, Pure.pure]; rw [LeanDev.ITree.Iris.wpWithAbort_ret]; iintro >Hwp
                irevert Hpend
                simp only [List.cons_append, List.nil_append, LLBCSharp.IrisWP.concreteDagPendingProjInputs,
                  LLBCSharp.giveBackDataTyDag?, LLBCSharp.giveBackDataTy?,
                  LLBCSharp.IrisWP.pendingProjLoanShrAtom, LLBCSharp.IrisWP.mkConcreteDagResCtx]
                iintro ⟨⟨%v_a, %shr_a, %hres_a, Hpsh_a⟩, ⟨%v_b, %shr_b, %hres_b, Hpsh_b⟩, _⟩
                obtain ⟨rfl, rfl⟩ := hres_a.1 trivial; obtain ⟨rfl, rfl⟩ := hres_b.2 trivial
                irevert Hpsh_a; rw [LLBCSharp.IrisWP.ProjResShr_ref]
                simp only [href_sym, Bool.false_eq_true, ↓reduceIte, List.contains_cons, beq_self_eq_true, Bool.true_or, LLBCSharp.IrisWP.symRawShrTok]
                iintro Hpsh_a
                irevert Hpsh_b; rw [LLBCSharp.IrisWP.ProjResShr_ref]
                simp only [href_sym, Bool.false_eq_true, ↓reduceIte, List.contains_cons, beq_self_eq_true, Bool.true_or, LLBCSharp.IrisWP.symRawShrTok]
                iintro Hpsh_b
                iexists []
                isplitl []; · ipureintro; simp [LLBCSharp.lookupErasedSlotTys]
                isplitl [Hwp]; · irevert Hwp; simp only [List.reverse_nil]; iintro Hwp; iexact Hwp
                isplitl []; · simp [LLBCSharp.IrisWP.concreteDagPendingProjOutputs]; imodintro; ipureintro; trivial
                isplitl []; · ipureintro; trivial
                · icases Hpsh_a with ⟨_, Hpsh_a⟩; icases Hpsh_b with ⟨_, Hpsh_b⟩; imodintro
                  isplitl [Hpsh_b]
                  · dsimp only [LLBCSharp.IrisWP.rawShrTok]; iexact Hpsh_b
                  · dsimp only [LLBCSharp.IrisWP.rawShrTok]; iexact Hpsh_a
            · dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpDagMainG]; simp only [ite_true]
              isplit; · iintro %habs; simp at habs
              · simp only [List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, List.flatMap_cons,
                  List.flatMap_nil, List.map, List.append_nil, List.filterMap_nil, List.eraseDups_nil,
                  LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
                  LLBCSharp.IrisWP.shrTokAt, LLBCSharp.IrisWP.llbcDagAdtShrSlotsAt, LLBCSharp.IrisWP.llbcDagRetMutProjSlotsAt,
                  LLBCSharp.IrisWP.llbcDagParamMutSlotsAt, LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.dagOuterEdgeDataTysAt,
                  LLBCSharp.FunDecl.remSlotTysFor, LLBCSharp.FunDecl.remEdgeSlotTysFor, LLBCSharp.outlivesChildrenFor,
                  List.filter, List.contains_nil, beq_self_eq_true, LLBCSharp.Ty.containsRegion, LLBCSharp.Ty.hasBorrows,
                  LLBCSharp.Ty.nestedMutShapeOk, hflat_sym, hcont_b, LLBCSharp.giveBackDataTyDag?, LLBCSharp.giveBackDataTy?]
                iintro %mainIns %nestedIns %Φ_p %Φ %hpure Hwp Hloans Hmut Hrem HremShr HoutlIn HoutlInShr HshrIn HprojShrIn
                simp only [List.length_nil, List.sum_nil, Nat.add_zero] at hpure
                have hmain_nil : mainIns = [] := List.eq_nil_of_length_eq_zero hpure; subst hmain_nil
                cases nestedIns with
                | cons _ _ => irevert Hloans; simp [LLBCSharp.IrisWP.absMutLoanInputsNested]; iintro %hfalse; exact False.elim hfalse
                | nil =>
                  irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail, Pure.pure]; rw [LeanDev.ITree.Iris.wpWithAbort_ret]; iintro >Hwp
                  irevert HremShr; simp only [↓reduceIte]; iintro ⟨Htok_a2_out, Htok_b2_out⟩
                  iexists []
                  have hbeq0' : (0 == b) = Bool.false := beq_false_of_ne hb0.symm
                  have hbeq1' : (1 == b) = Bool.false := beq_false_of_ne hb1.symm
                  have hbne0' : (0 != b) = Bool.true := bne_iff_ne.mpr hb0.symm
                  have hbne1' : (1 != b) = Bool.true := bne_iff_ne.mpr hb1.symm
                  isplitl []; · ipureintro; simp only [LLBCSharp.IrisWP.llbcBorrowsOutListAtNested, LLBCSharp.IrisWP.llbcBorrowsOutAtNested, hbeq0', hbeq1', hbne0', hbne1', Bool.and_self, Bool.true_or, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.length_nil, Option.isSome_none, Nat.zero_add, LLBCSharp.Ty.nestedMutInnerDataTysForOuterDag]; split <;> rfl
                  isplitl [Hwp]; · iexact Hwp
                  isplitl []; · simp [LLBCSharp.IrisWP.llbcBorrowsOutListAtNested, LLBCSharp.IrisWP.llbcBorrowsOutAtNested, hbeq0', hbeq1', LLBCSharp.IrisWP.concreteAbsMutOutputsDag]; imodintro; ipureintro; trivial
                  isplitl []; · simp [LLBCSharp.IrisWP.concreteProjMut]; imodintro; ipureintro; trivial
                  isplitl []; · simp [LLBCSharp.IrisWP.absNestedLoanResiduals]; imodintro; ipureintro; trivial
                  isplitl []; · simp only [LLBCSharp.Ty.nestedMutInnerDataTysForOuterDag, List.length_nil]; split <;> simp [LLBCSharp.IrisWP.concreteChildEdgesOut] <;> imodintro <;> ipureintro <;> trivial
                  isplitl []; · simp only [LLBCSharp.Ty.nestedMutInnerDataTysForOuterDag, List.length_nil]; split <;> simp [BI.BigSepL.bigSepL_singleton.to_eq, BI.BigSepL.bigSepL_nil.to_eq] <;> ipureintro <;> trivial
                  isplitl []; · simp only [LLBCSharp.IrisWP.llbcBorrowsOutListAtNested, LLBCSharp.IrisWP.llbcBorrowsOutAtNested, hbeq0', hbeq1', Bool.false_eq_true, ↓reduceIte, List.append_nil, List.length_nil, Option.isSome_none, Nat.zero_add, LLBCSharp.Ty.nestedMutInnerDataTysForOuterDag]; split <;> simp [LLBCSharp.IrisWP.concreteChildEdgesOut] <;> imodintro <;> ipureintro <;> trivial
                  isplitl []; · simp [BI.BigSepL.bigSepL_nil.to_eq]; ipureintro; trivial
                  isplitl [Htok_a2_out Htok_b2_out]
                  · dsimp only [LLBCSharp.IrisWP.rawShrTokBag]
                    isplitl [Htok_a2_out]; · iexact Htok_a2_out
                    isplitl [Htok_b2_out]; · iexact Htok_b2_out
                    · ipureintro; trivial
                  · simp [LLBCSharp.IrisWP.concreteProjShr]; ipureintro; trivial

/-- Stage 2b DAG soundness for `core::mem::swap<&'b Int>` (`b ≠ 0`, `b ≠ 1`). -/
theorem memSwapBorrowExternOf_externFnBodySound_refInt
    {hlc : HasLC} (st : Stuckness) {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    {lp : LinkedProgNested Eff} {b : LLBC.RegionVar}
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) {name : String}
    (hfind : lp.fnEnv name = some (memSwapBorrowExternOf (Eff := Eff) (.ref b .int) name).fSem) :
    ExternFnBodySoundNested (hlc := hlc) (GF := GF) st MSpecs lp
      (memSwapBorrowExternOf (Eff := Eff) (.ref b .int) name) :=
  memSwapBorrowExternOf_externFnBodySound_ref st MSpecs hb0 hb1 rfl rfl hfind

end SharedBorrowMemSwap

end LeanDev.LLBC.MemSwapLib
