/-
  Reusable Core VerusBelt `UnsafeCell<T>` Primitives (`LeanDev/Examples/Lib/UnsafeCell.lean`).

  Provides parametric (`τ : LLBC.Ty`, borrow-free) signatures, `PL` implementations,
  `ITree (BaseE ⊕ₑ SpecE)` models (`domain := "pcell"`), `pcellMagicSpecs`, high-level
  ITree WP specifications, and `ExternFnBodySound` proofs for:
  1. `unsafe_cell_new` (`(x : T) -> UnsafeCell<T>`)
  2. `unsafe_cell_into_inner` (`(u : UnsafeCell<T>) -> T`)
  3. `unsafe_cell_get_mut` (`<'0>(u : &'0 mut UnsafeCell<T>) -> &'0 mut T`)
  4. `unsafe_cell_from_mut` (`<'0>(x : &'0 mut T) -> &'0 mut UnsafeCell<T>`)
  5. `unsafe_cell_get` (`<'0>(u : &'0 UnsafeCell<T>) -> *mut T`, `emitBack := true`)
  Plus ergonomic pointer helpers using `pcell_checkout` / `pcell_checkin` (`2`-step `PL`):
  6. `unsafe_cell_ptr_read` (`(p : *mut T) -> T`, `T : Copy`)
  7. `unsafe_cell_ptr_write` (`(p : *mut T, x : T) -> ()`)
-/
import LeanDev.LinkedProg
import LeanDev.LLBCSharp.SpecE
import LeanDev.Examples.Utils.Ergonomics
import LeanDev.UnsafeAutomation

namespace LeanDev.LLBC.UnsafeCellLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## 1. Type & Backward-Closure Helpers (Parametric over Borrow-Free `τ : LLBC.Ty`) -/

section Helpers

def eraseTyToData : (σ : LLBCSharp.Ty) → eraseTy σ → eraseDataTy (eraseTyData σ)
  | .bool, b => b
  | .int, n => n
  | .unit, _ => ()
  | .pair τ₀ τ₁, (x₀, x₁) => (eraseTyToData τ₀ x₀, eraseTyToData τ₁ x₁)
  | .sum τ₀ _, .inl x₀ => .inl (eraseTyToData τ₀ x₀)
  | .sum _ τ₁, .inr x₁ => .inr (eraseTyToData τ₁ x₁)
  | .ref _ τ, x => eraseTyToData τ x
  | .refMut _ τ, x => eraseTyToData τ x
  | .rawPtr _, a => a
  | .unsafeCell _, a => a
  | .adt _, a => a

def dataToEraseTy : (σ : LLBCSharp.Ty) → eraseDataTy (eraseTyData σ) → eraseTy σ
  | .bool, b => b
  | .int, n => n
  | .unit, _ => ()
  | .pair τ₀ τ₁, (x₀, x₁) => (dataToEraseTy τ₀ x₀, dataToEraseTy τ₁ x₁)
  | .sum τ₀ _, .inl x₀ => .inl (dataToEraseTy τ₀ x₀)
  | .sum _ τ₁, .inr x₁ => .inr (dataToEraseTy τ₁ x₁)
  | .ref _ τ, x => dataToEraseTy τ x
  | .refMut _ τ, x => dataToEraseTy τ x
  | .rawPtr _, a => a
  | .unsafeCell _, a => a
  | .adt _, a => a

@[simp] theorem toDataValD_eraseTyToData (σ : LLBCSharp.Ty) (x : eraseTy σ) :
    toDataValD (eraseTyData σ) (eraseTyToData σ x) = toDataVal σ x := by
  induction σ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [eraseTyData, eraseTyToData, toDataValD, toDataVal, ih₀ x.1, ih₁ x.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => simp only [eraseTyData, eraseTyToData, toDataValD, toDataVal, ih₀ x₀]
    | inr x₁ => simp only [eraseTyData, eraseTyToData, toDataValD, toDataVal, ih₁ x₁]
  | ref _ _ ih | refMut _ _ ih => exact ih x

@[simp] theorem toDataVal_dataToEraseTy (σ : LLBCSharp.Ty)
    (x : eraseDataTy (eraseTyData σ)) :
    toDataVal σ (dataToEraseTy σ x) = toDataValD (eraseTyData σ) x := by
  induction σ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    rcases x with ⟨x₀, x₁⟩
    simp only [eraseTyData, dataToEraseTy, toDataValD, toDataVal, ih₀ x₀, ih₁ x₁]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => simp only [eraseTyData, dataToEraseTy, toDataValD, toDataVal, ih₀ x₀]
    | inr x₁ => simp only [eraseTyData, dataToEraseTy, toDataValD, toDataVal, ih₁ x₁]
  | ref _ _ ih | refMut _ _ ih => exact ih x

@[simp] theorem dataToEraseTy_eraseTyToData (σ : LLBCSharp.Ty) (x : eraseTy σ) :
    dataToEraseTy σ (eraseTyToData σ x) = x := by
  induction σ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    rcases x with ⟨x₀, x₁⟩
    simp only [eraseTyToData, dataToEraseTy, ih₀ x₀, ih₁ x₁]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => simp only [eraseTyToData, dataToEraseTy, ih₀ x₀]
    | inr x₁ => simp only [eraseTyToData, dataToEraseTy, ih₁ x₁]
  | ref _ _ ih | refMut _ _ ih => exact ih x

@[simp] theorem eraseTyToData_dataToEraseTy (σ : LLBCSharp.Ty)
    (x : eraseDataTy (eraseTyData σ)) :
    eraseTyToData σ (dataToEraseTy σ x) = x := by
  induction σ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    rcases x with ⟨x₀, x₁⟩
    simp only [eraseTyData, eraseTyToData, dataToEraseTy, ih₀ x₀, ih₁ x₁]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => simp only [eraseTyData, eraseTyToData, dataToEraseTy, ih₀ x₀]
    | inr x₁ => simp only [eraseTyData, eraseTyToData, dataToEraseTy, ih₁ x₁]
  | ref _ _ ih | refMut _ _ ih => exact ih x

theorem eraseTyToData_inj (σ : LLBCSharp.Ty) {x y : eraseTy σ}
    (h : eraseTyToData σ x = eraseTyToData σ y) : x = y := by
  calc
    x = dataToEraseTy σ (eraseTyToData σ x) := (dataToEraseTy_eraseTyToData σ x).symm
    _ = dataToEraseTy σ (eraseTyToData σ y) := congrArg (dataToEraseTy σ) h
    _ = y := dataToEraseTy_eraseTyToData σ y

theorem dataToEraseTy_inj (σ : LLBCSharp.Ty) {x y : eraseDataTy (eraseTyData σ)}
    (h : dataToEraseTy σ x = dataToEraseTy σ y) : x = y := by
  calc
    x = eraseTyToData σ (dataToEraseTy σ x) := (eraseTyToData_dataToEraseTy σ x).symm
    _ = eraseTyToData σ (dataToEraseTy σ y) := congrArg (eraseTyToData σ) h
    _ = y := eraseTyToData_dataToEraseTy σ y

theorem toDataValD_eraseTyData_inj (σ : LLBCSharp.Ty)
    {x y : eraseDataTy (eraseTyData σ)}
    (h : toDataValD (eraseTyData σ) x = toDataValD (eraseTyData σ) y) : x = y :=
  eq_of_toDataValD_eq h

theorem eq_eraseTyToData_of_toDataValD_eq (σ : LLBCSharp.Ty)
    {z : eraseDataTy (eraseTyData σ)} {x : eraseTy σ}
    (h : toDataValD (eraseTyData σ) z = toDataVal σ x) :
    z = eraseTyToData σ x := by
  rw [← toDataValD_eraseTyToData σ x] at h
  exact eq_of_toDataValD_eq h

theorem dataToEraseTy_eq_of_toDataValD_eq (σ : LLBCSharp.Ty)
    {z : eraseDataTy (eraseTyData σ)} {x : eraseTy σ}
    (h : toDataValD (eraseTyData σ) z = toDataVal σ x) :
    dataToEraseTy σ z = x := by
  rw [eq_eraseTyToData_of_toDataValD_eq σ h, dataToEraseTy_eraseTyToData]

theorem mutBorrowDataTysAt_eq_nil_of_hasBorrows_false {σ : LLBCSharp.Ty}
    (hnb : σ.hasBorrows = Bool.false) (ρ : LLBC.RegionVar) :
    σ.mutBorrowDataTysAt ρ = [] := by
  induction σ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | unsafeCell _ ih =>
    simp only [LLBCSharp.Ty.hasBorrows] at hnb
    simp [LLBCSharp.Ty.mutBorrowDataTysAt, ih hnb]
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [LLBCSharp.Ty.mutBorrowDataTysAt, ih₀ hnb.1, ih₁ hnb.2]
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb

theorem hasMutBorrows_eq_false_of_hasBorrows_false {σ : LLBCSharp.Ty}
    (hnb : σ.hasBorrows = Bool.false) :
    σ.hasMutBorrows = Bool.false := by
  induction σ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | unsafeCell _ ih =>
    simp only [LLBCSharp.Ty.hasBorrows] at hnb
    simp [LLBCSharp.Ty.hasMutBorrows, ih hnb]
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [LLBCSharp.Ty.hasMutBorrows, ih₀ hnb.1, ih₁ hnb.2]
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb

theorem llbcShrLeaves_eq_nil_of_hasBorrows_false :
    ∀ {σ : LLBCSharp.Ty} (_hnb : σ.hasBorrows = Bool.false) (v : LLBC.Val) (hv : DataVal),
      llbcShrLeaves σ v hv = []
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _ | .adt _, _, _, _ => rfl
  | .unsafeCell _, hnb, _, _ => by
    simp only [LLBCSharp.Ty.hasBorrows] at hnb
    rfl
  | .ref _ _, hnb, _, _ | .refMut _ _, hnb, _, _ => by
    simp [LLBCSharp.Ty.hasBorrows] at hnb
  | .pair τ₀ τ₁, hnb, v, hv => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    have ih₀ := fun v₀ hv₀ => llbcShrLeaves_eq_nil_of_hasBorrows_false hnb.1 v₀ hv₀
    have ih₁ := fun v₁ hv₁ => llbcShrLeaves_eq_nil_of_hasBorrows_false hnb.2 v₁ hv₁
    cases v <;> cases hv <;> simp [llbcShrLeaves]
    exact ⟨ih₀ _ _, ih₁ _ _⟩
  | .sum τ₀ τ₁, hnb, v, hv => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    have ih₀ := fun v₀ hv₀ => llbcShrLeaves_eq_nil_of_hasBorrows_false hnb.1 v₀ hv₀
    have ih₁ := fun v₁ hv₁ => llbcShrLeaves_eq_nil_of_hasBorrows_false hnb.2 v₁ hv₁
    cases v <;> cases hv <;> simp [llbcShrLeaves] <;> first | exact ih₀ _ _ | exact ih₁ _ _

theorem wrapBackClosure_cast {E : LeanDev.ITree.Effect}
    {inTys outTys outTys' : List DataTy} (h : outTys = outTys')
    (b : EraseBackClosure E inTys outTys) (inVals : List DataVal) :
    wrapBackClosure inTys outTys'
      (cast (congrArg (EraseBackClosure E inTys) h) b) inVals =
      wrapBackClosure inTys outTys b inVals := by
  subst h; rfl

theorem wrapBackClosure_cast_in {E : LeanDev.ITree.Effect}
    {inTys inTys' outTys : List DataTy} (h : inTys = inTys')
    (b : EraseBackClosure E inTys outTys) (inVals : List DataVal) :
    wrapBackClosure inTys' outTys
      (cast (congrArg (fun xs => EraseBackClosure E xs outTys) h) b) inVals =
      wrapBackClosure inTys outTys b inVals := by
  subst h; rfl

theorem eraseReturn_noRegions {E : Effect} {fd : LLBCSharp.FunDecl} (h : fd.regions = []) :
    EraseReturn E fd = eraseTy fd.retTy := by
  simp [EraseReturn, h]

theorem eraseReturn_oneRegion {E : Effect} {fd : LLBCSharp.FunDecl} {ρ : LLBC.RegionVar}
    (hm : fd.hasMutSignature = Bool.true) (hr : fd.regions = [ρ])
    {inTys outTys : List DataTy}
    (hin : fd.retTy.mutBorrowDataTysAt ρ = inTys)
    (hout : ((fd.params.map Prod.snd).flatMap fun τ => τ.mutBorrowDataTysAt ρ) = outTys) :
    EraseReturn E fd = (eraseTy fd.retTy × EraseBackClosure E inTys outTys) := by
  simp [EraseReturn, hm, hr, EraseBackTuple, hin, hout]

theorem toLLBCTy_toSymbolicTy (τ : LLBC.Ty) : toLLBCTy (toSymbolicTy τ) = τ := by
  induction τ <;> simp [toSymbolicTy, toLLBCTy, *]

theorem toSymbolicTy_sizeof_eq (τ : LLBC.Ty) : (toSymbolicTy τ).sizeof = τ.sizeof := by
  induction τ <;> simp [toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof, *]

theorem toSymbolicTy_isCopy_eq (τ : LLBC.Ty) : (toSymbolicTy τ).isCopy = τ.isCopy := by
  induction τ <;> simp [toSymbolicTy, LLBCSharp.Ty.isCopy, LLBC.Ty.isCopy, *]

theorem wpWith_cast {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {A B : Type} (h : A = B) (t : ITree (BaseE ⊕ₑ E) A) (Φ : B → IProp GF) :
    wpWith MSpecs M Φ_panic (cast (congrArg (ITree (BaseE ⊕ₑ E)) h) t) Φ =
      wpWith MSpecs M Φ_panic t (fun a => Φ (cast h a)) := by
  subst h; rfl

private theorem tyMatchesLLBC_of_hasBorrows_false {τ : LLBCSharp.Ty} (hnb : τ.hasBorrows = Bool.false)
    {v : LLBC.Val} {hv : DataVal} (h : LLBCSharp.IrisWP.TyMatchesLLBC τ v hv) :
    OwnPlainValTy τ v hv := by
  induction h with
  | plain _ hp => exact hp
  | pair _ _ ih0 ih1 =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .pair (ih0 hnb.1) (ih1 hnb.2)
  | «mut» => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | shr => simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem ownVal_borrowMut {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (ℓ_pl : LLBC.Loan) (a : PL.Addr) (v : LLBC.Val) :
    (ℓ_pl ↦addr a) -∗ LLBC.Iris.ownValCells γt a v -∗
      LLBC.Iris.ownVal (GF := GF) γt (.borrowMut ℓ_pl v) [PL.Cell.ptr a] := by
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
  iintro #Haddr Hcells
  isplitl []
  · iexists a; iframe Haddr; ipureintro; rfl
  · iexists a; iframe Haddr Hcells

private theorem wrapReturnData_eq_of_noRegions (fd : LLBCSharp.FunDecl) (h : fd.regions = [])
    (x : eraseTy fd.retTy) :
    wrapReturnData fd (cast (eraseReturn_noRegions (E := SpecE) h).symm x) =
      (toDataVal fd.retTy x, []) := by
  have hcond : (fd.hasMutSignature && !fd.regions.isEmpty) = Bool.false := by simp [h]
  unfold wrapReturnData
  simp only [hcond, Bool.false_eq_true, ↓reduceDIte]
  congr 1
  congr 1
  refine eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

private theorem wrapBackTuple_singleton {E : Effect} (fd : LLBCSharp.FunDecl) {ρ : LLBC.RegionVar}
    (hr : fd.regions = [ρ]) (b : EraseBackTuple E fd fd.regions)
    (b' : EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ)
      ((fd.params.map Prod.snd).flatMap fun τ => τ.mutBorrowDataTysAt ρ))
    (hb : HEq b b') :
    wrapBackTuple fd fd.regions b = [wrapBackClosure _ _ b'] := by
  revert b hb
  rw [hr]
  intro b hb
  cases hb
  rfl

private theorem prod_heq_fst_snd {A B A' B' : Type} (hA : A = A') (hB : B = B')
    {p : A × B} {q : A' × B'} (h : HEq p q) : HEq p.1 q.1 ∧ HEq p.2 q.2 := by
  subst hA hB
  cases eq_of_heq h
  exact ⟨HEq.rfl, HEq.rfl⟩

private theorem wrapReturnData_oneRegion (fd : LLBCSharp.FunDecl) {ρ : LLBC.RegionVar}
    (hm : fd.hasMutSignature = Bool.true) (hr : fd.regions = [ρ])
    {inTys outTys : List DataTy}
    (hin : fd.retTy.mutBorrowDataTysAt ρ = inTys)
    (hout : ((fd.params.map Prod.snd).flatMap fun τ => τ.mutBorrowDataTysAt ρ) = outTys)
    (x : eraseTy fd.retTy) (b : EraseBackClosure SpecE inTys outTys) :
    wrapReturnData fd
      (cast (eraseReturn_oneRegion (E := SpecE) hm hr hin hout).symm (x, b)) =
      (toDataVal fd.retTy x, [wrapBackClosure inTys outTys b]) := by
  subst hin; subst hout
  have hcond : (fd.hasMutSignature && !fd.regions.isEmpty) = Bool.true := by simp [hm, hr]
  unfold wrapReturnData
  simp only [hcond, ↓reduceDIte]
  have hpair :
      cast (show EraseReturn SpecE fd = (eraseTy fd.retTy × EraseBackTuple SpecE fd fd.regions) from
          by simp [EraseReturn, hcond])
        (cast (eraseReturn_oneRegion (E := SpecE) hm hr rfl rfl).symm (x, b)) ≍
        (x, b) :=
    (cast_heq _ _).trans (cast_heq _ _)
  have hfst :
      (cast (show EraseReturn SpecE fd = (eraseTy fd.retTy × EraseBackTuple SpecE fd fd.regions) from
          by simp [EraseReturn, hcond])
        (cast (eraseReturn_oneRegion (E := SpecE) hm hr rfl rfl).symm (x, b))).1 = x :=
    eq_of_heq (prod_heq_fst_snd rfl (by rw [hr]) hpair).1
  have hsnd :
      HEq
        (cast (show EraseReturn SpecE fd = (eraseTy fd.retTy × EraseBackTuple SpecE fd fd.regions) from
            by simp [EraseReturn, hcond])
          (cast (eraseReturn_oneRegion (E := SpecE) hm hr rfl rfl).symm (x, b))).2 b :=
    (prod_heq_fst_snd rfl (by rw [hr]) hpair).2
  rw [hfst]
  congr 1
  exact wrapBackTuple_singleton fd hr _ b hsnd

private theorem ownValCellsNoAddr_dup_of_isCopy {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} :
    ∀ {τ : LLBC.Ty} {v : LLBC.Val} {hv : DataVal},
      LLBC.OwnPlainValTyLLBC τ v hv → τ.isCopy = Bool.true →
      LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v ⊢
        LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v ∗
        LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v
  | .bool, _, _, .bool _, _ => by
    dsimp only [LLBC.Iris.ownValCellsNoAddr]
    iintro _; isplit <;> ipureintro <;> trivial
  | .int, _, _, .int _, _ => by
    dsimp only [LLBC.Iris.ownValCellsNoAddr]
    iintro _; isplit <;> ipureintro <;> trivial
  | .unit, _, _, .unit, _ => by
    dsimp only [LLBC.Iris.ownValCellsNoAddr]
    iintro _; isplit <;> ipureintro <;> trivial
  | .rawPtr _, _, _, .rawPtr _ _ _, _ => by
    dsimp only [LLBC.Iris.ownValCellsNoAddr]
    iintro _; isplit <;> ipureintro <;> trivial
  | .unsafeCell _, _, _, .unsafeCell _, hcopy => by simp [LLBC.Ty.isCopy] at hcopy
  | .adt _, _, _, .adt _ _, hcopy => by simp [LLBC.Ty.isCopy] at hcopy
  | .pair τ₀ τ₁, .pair v₀ v₁, .pair hv₀ hv₁, .pair h₀ h₁, hcopy => by
    simp only [LLBC.Ty.isCopy, Bool.and_eq_true] at hcopy
    dsimp only [LLBC.Iris.ownValCellsNoAddr]
    iintro ⟨H₀, H₁⟩
    icases ownValCellsNoAddr_dup_of_isCopy h₀ hcopy.1 $$ H₀ with ⟨H₀a, H₀b⟩
    icases ownValCellsNoAddr_dup_of_isCopy h₁ hcopy.2 $$ H₁ with ⟨H₁a, H₁b⟩
    isplitl [H₀a H₁a] <;> iframe
  | .sum τ₀ τ₁, .left v₀ _, .inl hv₀, .left h₀ _, hcopy => by
    simp only [LLBC.Ty.isCopy, Bool.and_eq_true] at hcopy
    dsimp only [LLBC.Iris.ownValCellsNoAddr]
    exact ownValCellsNoAddr_dup_of_isCopy h₀ hcopy.1
  | .sum τ₀ τ₁, .right v₁ _, .inr hv₁, .right h₁ _, hcopy => by
    simp only [LLBC.Ty.isCopy, Bool.and_eq_true] at hcopy
    dsimp only [LLBC.Iris.ownValCellsNoAddr]
    exact ownValCellsNoAddr_dup_of_isCopy h₁ hcopy.2

theorem ownVal_dup_of_isCopy {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {τ : LLBC.Ty} {v : LLBC.Val} {hv : DataVal} {vs : PL.PLVal}
    (hplain : LLBC.OwnPlainValTyLLBC τ v hv) (hcopy : τ.isCopy = Bool.true) :
    LLBC.Iris.ownVal (GF := GF) γt v vs ⊢
      LLBC.Iris.ownVal (GF := GF) γt v vs ∗ LLBC.Iris.ownVal (GF := GF) γt v vs := by
  unfold LLBC.Iris.ownVal
  iintro ⟨#Hconcr, Hno⟩
  icases ownValCellsNoAddr_dup_of_isCopy hplain hcopy $$ Hno with ⟨Hno₁, Hno₂⟩
  isplitl [Hno₁]
  · isplit; · iexact Hconcr
    · iexact Hno₁
  · isplit; · iexact Hconcr
    · iexact Hno₂

end Helpers

/-! ## 2. Signatures & `PL` Implementations -/

section SignaturesAndPL

/-- Signature of `unsafe_cell_new<T>(x : T) -> UnsafeCell<T>`. -/
def unsafeCellNewSigOf (τ : LLBC.Ty) (name : String := "unsafe_cell_new") : LLBC.FunSig :=
  { name, regions := [], params := [("x", τ)], retTy := .unsafeCell τ }

/-- Signature of `unsafe_cell_into_inner<T>(u : UnsafeCell<T>) -> T`. -/
def unsafeCellIntoInnerSigOf (τ : LLBC.Ty) (name : String := "unsafe_cell_into_inner") : LLBC.FunSig :=
  { name, regions := [], params := [("u", .unsafeCell τ)], retTy := τ }

/-- Signature of `unsafe_cell_get_mut<'0, T>(u : &'0 mut UnsafeCell<T>) -> &'0 mut T`. -/
def unsafeCellGetMutSigOf (τ : LLBC.Ty) (name : String := "unsafe_cell_get_mut") : LLBC.FunSig :=
  { name, regions := [0], params := [("u", .refMut 0 (.unsafeCell τ))], retTy := .refMut 0 τ }

/-- Signature of `unsafe_cell_from_mut<'0, T>(x : &'0 mut T) -> &'0 mut UnsafeCell<T>`. -/
def unsafeCellFromMutSigOf (τ : LLBC.Ty) (name : String := "unsafe_cell_from_mut") : LLBC.FunSig :=
  { name, regions := [0], params := [("x", .refMut 0 τ)], retTy := .refMut 0 (.unsafeCell τ) }

/-- Signature of `unsafe_cell_get<'0, T>(u : &'0 UnsafeCell<T>) -> *mut T` (`emitBack := true`). -/
def unsafeCellGetSigOf (τ : LLBC.Ty) (name : String := "unsafe_cell_get") : LLBC.FunSig :=
  { name, regions := [0], params := [("u", .ref 0 (.unsafeCell τ))],
    retTy := .rawPtr τ, emitBack := Bool.true }

/-- Signature of `unsafe_cell_ptr_read<T>(p : *mut T) -> T` (`T : Copy`). -/
def unsafeCellPtrReadSigOf (τ : LLBC.Ty) (name : String := "unsafe_cell_ptr_read") : LLBC.FunSig :=
  { name, regions := [], params := [("p", .rawPtr τ)], retTy := τ }

/-- Signature of `unsafe_cell_ptr_write<T>(p : *mut T, x : T) -> ()`. -/
def unsafeCellPtrWriteSigOf (τ : LLBC.Ty) (name : String := "unsafe_cell_ptr_write") : LLBC.FunSig :=
  { name, regions := [], params := [("p", .rawPtr τ), ("x", τ)], retTy := .unit }

/-- `PL` implementation of `unsafe_cell_new`: `ret := copy x τ.sizeof; return`. -/
def unsafeCellNewPLDeclOf (τ : LLBC.Ty) (name : String := "unsafe_cell_new") : PL.FunDecl :=
  { name, params := ["x"], locals := [], retVar := "ret", retSz := τ.sizeof,
    body := .seq (.assign (.var "ret") (.op (.copy (.var "x") τ.sizeof))) .ret }

/-- `PL` implementation of `unsafe_cell_into_inner`: `ret := copy u τ.sizeof; return`. -/
def unsafeCellIntoInnerPLDeclOf (τ : LLBC.Ty) (name : String := "unsafe_cell_into_inner") : PL.FunDecl :=
  { name, params := ["u"], locals := [], retVar := "ret", retSz := τ.sizeof,
    body := .seq (.assign (.var "ret") (.op (.copy (.var "u") τ.sizeof))) .ret }

/-- `PL` implementation of `unsafe_cell_get_mut`: 1-word pointer copy. -/
def unsafeCellGetMutPLDeclOf (name : String := "unsafe_cell_get_mut") : PL.FunDecl :=
  { name, params := ["u"], locals := [], retVar := "ret", retSz := 1,
    body := .seq (.assign (.var "ret") (.op (.copy (.var "u") 1))) .ret }

/-- `PL` implementation of `unsafe_cell_from_mut`: 1-word pointer copy. -/
def unsafeCellFromMutPLDeclOf (name : String := "unsafe_cell_from_mut") : PL.FunDecl :=
  { name, params := ["x"], locals := [], retVar := "ret", retSz := 1,
    body := .seq (.assign (.var "ret") (.op (.copy (.var "x") 1))) .ret }

/-- `PL` implementation of `unsafe_cell_get`: 1-word pointer copy. -/
def unsafeCellGetPLDeclOf (name : String := "unsafe_cell_get") : PL.FunDecl :=
  { name, params := ["u"], locals := [], retVar := "ret", retSz := 1,
    body := .seq (.assign (.var "ret") (.op (.copy (.var "u") 1))) .ret }

/-- `PL` implementation of `unsafe_cell_ptr_read`: `ret := copy (*p) τ.sizeof; return`. -/
def unsafeCellPtrReadPLDeclOf (τ : LLBC.Ty) (name : String := "unsafe_cell_ptr_read") : PL.FunDecl :=
  { name, params := ["p"], locals := [], retVar := "ret", retSz := τ.sizeof,
    body := .seq (.assign (.var "ret") (.op (.copy (.deref (.var "p")) τ.sizeof))) .ret }

/-- `PL` implementation of `unsafe_cell_ptr_write`: `*p := copy x τ.sizeof; return`. -/
def unsafeCellPtrWritePLDeclOf (τ : LLBC.Ty) (name : String := "unsafe_cell_ptr_write") : PL.FunDecl :=
  { name, params := ["p", "x"], locals := [], retVar := "ret", retSz := 1,
    body := .seq (.assign (.deref (.var "p")) (.op (.copy (.var "x") τ.sizeof)))
      (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret) }

end SignaturesAndPL

/-! ## 3. `ITree (BaseE ⊕ₑ SpecE)` Specifications (`domain := "pcell"`) -/

section ITreeSpecs

private theorem getMutSig_hasMut (τ : LLBC.Ty) (name : String) :
    (unsafeCellGetMutSigOf τ name).toSymbolicStub.hasMutSignature = Bool.true := by
  simp [unsafeCellGetMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]

private theorem fromMutSig_hasMut (τ : LLBC.Ty) (name : String) :
    (unsafeCellFromMutSigOf τ name).toSymbolicStub.hasMutSignature = Bool.true := by
  simp [unsafeCellFromMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]

private theorem getShrSig_hasMut (τ : LLBC.Ty) (name : String) :
    (unsafeCellGetSigOf τ name).toSymbolicStub.hasMutSignature = Bool.true := by
  simp [unsafeCellGetSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasMutSignature]

private theorem getMutBackInTys_eq {τ : LLBC.Ty}
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    (unsafeCellGetMutSigOf τ name).toSymbolicStub.retTy.mutBorrowDataTysAt 0 =
      [eraseTyData (toSymbolicTy τ)] := by
  simp [unsafeCellGetMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    LLBCSharp.Ty.mutBorrowDataTysAt, mutBorrowDataTysAt_eq_nil_of_hasBorrows_false hnb]

private theorem getMutBackOutTys_eq {τ : LLBC.Ty}
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    (((unsafeCellGetMutSigOf τ name).toSymbolicStub.params.map Prod.snd).flatMap
        (fun τ' => τ'.mutBorrowDataTysAt 0)) = [DataTy.cellId] := by
  simp [unsafeCellGetMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    LLBCSharp.Ty.mutBorrowDataTysAt, mutBorrowDataTysAt_eq_nil_of_hasBorrows_false hnb]

private theorem fromMutBackInTys_eq {τ : LLBC.Ty}
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    (unsafeCellFromMutSigOf τ name).toSymbolicStub.retTy.mutBorrowDataTysAt 0 = [DataTy.cellId] := by
  simp [unsafeCellFromMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    LLBCSharp.Ty.mutBorrowDataTysAt, mutBorrowDataTysAt_eq_nil_of_hasBorrows_false hnb]

private theorem fromMutBackOutTys_eq {τ : LLBC.Ty}
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    (((unsafeCellFromMutSigOf τ name).toSymbolicStub.params.map Prod.snd).flatMap
        (fun τ' => τ'.mutBorrowDataTysAt 0)) = [eraseTyData (toSymbolicTy τ)] := by
  simp [unsafeCellFromMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    LLBCSharp.Ty.mutBorrowDataTysAt, mutBorrowDataTysAt_eq_nil_of_hasBorrows_false hnb]

private theorem getShrBackInTys_eq (τ : LLBC.Ty) (name : String) :
    (unsafeCellGetSigOf τ name).toSymbolicStub.retTy.mutBorrowDataTysAt 0 = [] := by
  simp [unsafeCellGetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    LLBCSharp.Ty.mutBorrowDataTysAt]

private theorem getShrBackOutTys_eq {τ : LLBC.Ty}
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    (((unsafeCellGetSigOf τ name).toSymbolicStub.params.map Prod.snd).flatMap
        (fun τ' => τ'.mutBorrowDataTysAt 0)) = [] := by
  simp [unsafeCellGetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    LLBCSharp.Ty.mutBorrowDataTysAt, mutBorrowDataTysAt_eq_nil_of_hasBorrows_false hnb]

/-- Cast-free ITree body of `unsafe_cell_new<T>`. -/
def unsafeCellNewCore (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) :
    ITree (BaseE ⊕ₑ SpecE) LLBC.CellId :=
  SpecE.call "pcell" "new" [toDataVal (toSymbolicTy τ) x] (.data .cellId) (some (1, .bot τ))

/-- Typed `ITree` model of `unsafe_cell_new<T>`. -/
def unsafeCellNewFnOf (τ : LLBC.Ty) (name : String := "unsafe_cell_new") :
    FnLean SpecE (unsafeCellNewSigOf τ name).toSymbolicStub :=
  fun x =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (eraseReturn_noRegions (E := SpecE) rfl).symm)
      (unsafeCellNewCore τ x)

/-- Cast-free ITree body of `unsafe_cell_into_inner<T>`. -/
def unsafeCellIntoInnerCore (τ : LLBC.Ty) (cid : LLBC.CellId) :
    ITree (BaseE ⊕ₑ SpecE) (eraseTy (toSymbolicTy τ)) :=
  ITree.bind
    (SpecE.call "pcell" "into_inner" [.cellId cid]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun z => .ret (dataToEraseTy (toSymbolicTy τ) z)

/-- Typed `ITree` model of `unsafe_cell_into_inner<T>`. -/
def unsafeCellIntoInnerFnOf (τ : LLBC.Ty) (name : String := "unsafe_cell_into_inner") :
    FnLean SpecE (unsafeCellIntoInnerSigOf τ name).toSymbolicStub :=
  fun cid =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (eraseReturn_noRegions (E := SpecE) rfl).symm)
      (unsafeCellIntoInnerCore τ cid)

/-- Backward `ITree` action of `unsafe_cell_get_mut<T>` on `(cid, y)`. -/
abbrev unsafeCellGetMutBackFnOf (τ : LLBC.Ty) (cid : LLBC.CellId)
    (y : eraseDataTy (eraseTyData (toSymbolicTy τ))) : ITree (BaseE ⊕ₑ SpecE) LLBC.CellId :=
  ITree.bind
    (SpecE.call "pcell" "get_mut_back"
      [.cellId cid, toDataValD (eraseTyData (toSymbolicTy τ)) y] (.data .unit) (some (1, .bot τ)))
    fun _ => .ret cid

/-- Cast-free ITree body of `unsafe_cell_get_mut<T>`. -/
def unsafeCellGetMutCore (τ : LLBC.Ty) (cid : LLBC.CellId) :
    ITree (BaseE ⊕ₑ SpecE)
      (eraseTy (toSymbolicTy τ) ×
        EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)] [.cellId]) :=
  ITree.bind
    (SpecE.call "pcell" "get_mut_fwd" [.cellId cid]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun x => .ret (dataToEraseTy (toSymbolicTy τ) x, fun y => unsafeCellGetMutBackFnOf τ cid y)

/-- Typed `ITree` model of `unsafe_cell_get_mut<T>`. -/
def unsafeCellGetMutFnOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "unsafe_cell_get_mut") :
    FnLean SpecE (unsafeCellGetMutSigOf τ name).toSymbolicStub :=
  fun cid =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
      (eraseReturn_oneRegion (E := SpecE) (getMutSig_hasMut τ name) rfl
        (getMutBackInTys_eq hnb name) (getMutBackOutTys_eq hnb name)).symm)
      (unsafeCellGetMutCore τ cid)

/-- Backward `ITree` action of `unsafe_cell_from_mut<T>` on `cid`. -/
abbrev unsafeCellFromMutBackFnOf (τ : LLBC.Ty) (cid : LLBC.CellId) :
    ITree (BaseE ⊕ₑ SpecE) (eraseDataTy (eraseTyData (toSymbolicTy τ))) :=
  SpecE.call "pcell" "from_mut_back" [.cellId cid]
    (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))

/-- Cast-free ITree body of `unsafe_cell_from_mut<T>`. -/
def unsafeCellFromMutCore (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) :
    ITree (BaseE ⊕ₑ SpecE)
      (LLBC.CellId × EraseBackClosure SpecE [.cellId] [eraseTyData (toSymbolicTy τ)]) :=
  ITree.bind
    (SpecE.call "pcell" "from_mut_fwd" [toDataVal (toSymbolicTy τ) x]
      (.data .cellId) (some (1, .bot τ)))
    fun cid => .ret (cid, fun cid_out => unsafeCellFromMutBackFnOf τ cid_out)

/-- Typed `ITree` model of `unsafe_cell_from_mut<T>`. -/
def unsafeCellFromMutFnOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "unsafe_cell_from_mut") :
    FnLean SpecE (unsafeCellFromMutSigOf τ name).toSymbolicStub :=
  fun x =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
      (eraseReturn_oneRegion (E := SpecE) (fromMutSig_hasMut τ name) rfl
        (fromMutBackInTys_eq hnb name) (fromMutBackOutTys_eq hnb name)).symm)
      (unsafeCellFromMutCore τ x)

/-- Backward `ITree` action of `unsafe_cell_get<T>` releasing the `pcell` share witness. -/
abbrev unsafeCellGetBackFnOf (a : PL.Addr) (q : _root_.Iris.Qp) (v_shr : LLBC.Val) :
    ITree (BaseE ⊕ₑ SpecE) Unit :=
  SpecE.call "pcell" "release_shr" [.rawPtr a.blockId a.offset] (.data .unit) (some (q, v_shr))

/-- Cast-free ITree body of `unsafe_cell_get<T>`. -/
def unsafeCellGetCore (τ : LLBC.Ty) (cid : LLBC.CellId) :
    ITree (BaseE ⊕ₑ SpecE) (PL.Addr × EraseBackClosure SpecE [] []) :=
  ITree.bind
    (SpecE.call "pcell" "get_shr" [.cellId cid] .shrAllocWitness (some (1, .bot τ)))
    fun res => .ret (res.1, fun _ => unsafeCellGetBackFnOf res.1 res.2.1 res.2.2)

/-- Typed `ITree` model of `unsafe_cell_get<T>` (`emitBack := true`). -/
def unsafeCellGetFnOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "unsafe_cell_get") :
    FnLean SpecE (unsafeCellGetSigOf τ name).toSymbolicStub :=
  fun cid =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
      (eraseReturn_oneRegion (E := SpecE) (getShrSig_hasMut τ name) rfl
        (getShrBackInTys_eq τ name) (getShrBackOutTys_eq hnb name)).symm)
      (unsafeCellGetCore τ cid)

/-- Cast-free ITree body of `unsafe_cell_ptr_read<T>`. -/
def unsafeCellPtrReadCore (τ : LLBC.Ty) (p : PL.Addr) :
    ITree (BaseE ⊕ₑ SpecE) (eraseTy (toSymbolicTy τ)) :=
  ITree.bind
    (SpecE.call "pcell" "ptr_read" [.rawPtr p.blockId p.offset]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun z => .ret (dataToEraseTy (toSymbolicTy τ) z)

/-- Typed `ITree` model of `unsafe_cell_ptr_read<T>`. -/
def unsafeCellPtrReadFnOf (τ : LLBC.Ty) (name : String := "unsafe_cell_ptr_read") :
    FnLean SpecE (unsafeCellPtrReadSigOf τ name).toSymbolicStub :=
  fun p =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (eraseReturn_noRegions (E := SpecE) rfl).symm)
      (unsafeCellPtrReadCore τ p)

/-- Cast-free ITree body of `unsafe_cell_ptr_write<T>`. -/
def unsafeCellPtrWriteCore (τ : LLBC.Ty) (p : PL.Addr) (x : eraseTy (toSymbolicTy τ)) :
    ITree (BaseE ⊕ₑ SpecE) Unit :=
  SpecE.call "pcell" "ptr_write"
    [.rawPtr p.blockId p.offset, toDataVal (toSymbolicTy τ) x]
    (.data .unit) (some (1, .bot τ))

/-- Typed `ITree` model of `unsafe_cell_ptr_write<T>`. -/
def unsafeCellPtrWriteFnOf (τ : LLBC.Ty) (name : String := "unsafe_cell_ptr_write") :
    FnLean SpecE (unsafeCellPtrWriteSigOf τ name).toSymbolicStub :=
  fun args =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (eraseReturn_noRegions (E := SpecE) rfl).symm)
      (unsafeCellPtrWriteCore τ args.1 args.2)

/-! ### `ExternFun` Packagers & Structural Well-Formedness -/

abbrev unsafeCellNewExternOf (τ : LLBC.Ty) (name : String := "unsafe_cell_new") : ExternFun SpecE :=
  ExternFun.ofFnLean (unsafeCellNewSigOf τ name) (unsafeCellNewPLDeclOf τ name) (unsafeCellNewFnOf τ name)

abbrev unsafeCellIntoInnerExternOf (τ : LLBC.Ty) (name : String := "unsafe_cell_into_inner") :
    ExternFun SpecE :=
  ExternFun.ofFnLean (unsafeCellIntoInnerSigOf τ name) (unsafeCellIntoInnerPLDeclOf τ name)
    (unsafeCellIntoInnerFnOf τ name)

abbrev unsafeCellGetMutExternOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "unsafe_cell_get_mut") : ExternFun SpecE :=
  ExternFun.ofFnLean (unsafeCellGetMutSigOf τ name) (unsafeCellGetMutPLDeclOf name)
    (unsafeCellGetMutFnOf τ hnb name)

abbrev unsafeCellFromMutExternOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "unsafe_cell_from_mut") : ExternFun SpecE :=
  ExternFun.ofFnLean (unsafeCellFromMutSigOf τ name) (unsafeCellFromMutPLDeclOf name)
    (unsafeCellFromMutFnOf τ hnb name)

abbrev unsafeCellGetExternOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "unsafe_cell_get") : ExternFun SpecE :=
  ExternFun.ofFnLean (unsafeCellGetSigOf τ name) (unsafeCellGetPLDeclOf name)
    (unsafeCellGetFnOf τ hnb name)

abbrev unsafeCellPtrReadExternOf (τ : LLBC.Ty) (name : String := "unsafe_cell_ptr_read") :
    ExternFun SpecE :=
  ExternFun.ofFnLean (unsafeCellPtrReadSigOf τ name) (unsafeCellPtrReadPLDeclOf τ name)
    (unsafeCellPtrReadFnOf τ name)

abbrev unsafeCellPtrWriteExternOf (τ : LLBC.Ty) (name : String := "unsafe_cell_ptr_write") :
    ExternFun SpecE :=
  ExternFun.ofFnLean (unsafeCellPtrWriteSigOf τ name) (unsafeCellPtrWritePLDeclOf τ name)
    (unsafeCellPtrWriteFnOf τ name)

theorem unsafeCellNew_wellFormed (τ : LLBC.Ty) (name : String := "unsafe_cell_new") :
    (unsafeCellNewExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (simp only [unsafeCellNewExternOf, ExternFun.ofFnLean, unsafeCellNewPLDeclOf,
      unsafeCellNewSigOf, List.map, List.cons_append, List.nil_append]; decide)

theorem unsafeCellIntoInner_wellFormed (τ : LLBC.Ty) (name : String := "unsafe_cell_into_inner") :
    (unsafeCellIntoInnerExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (simp only [unsafeCellIntoInnerExternOf, ExternFun.ofFnLean, unsafeCellIntoInnerPLDeclOf,
      unsafeCellIntoInnerSigOf, List.map, List.cons_append, List.nil_append]; decide)

theorem unsafeCellGetMut_wellFormed (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "unsafe_cell_get_mut") :
    (unsafeCellGetMutExternOf τ hnb name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (simp only [unsafeCellGetMutExternOf, ExternFun.ofFnLean, unsafeCellGetMutPLDeclOf,
      unsafeCellGetMutSigOf, List.map, List.cons_append, List.nil_append]; decide)

theorem unsafeCellFromMut_wellFormed (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "unsafe_cell_from_mut") :
    (unsafeCellFromMutExternOf τ hnb name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (simp only [unsafeCellFromMutExternOf, ExternFun.ofFnLean, unsafeCellFromMutPLDeclOf,
      unsafeCellFromMutSigOf, List.map, List.cons_append, List.nil_append]; decide)

theorem unsafeCellGet_wellFormed (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "unsafe_cell_get") :
    (unsafeCellGetExternOf τ hnb name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (simp only [unsafeCellGetExternOf, ExternFun.ofFnLean, unsafeCellGetPLDeclOf,
      unsafeCellGetSigOf, List.map, List.cons_append, List.nil_append]; decide)

theorem unsafeCellPtrRead_wellFormed (τ : LLBC.Ty) (name : String := "unsafe_cell_ptr_read") :
    (unsafeCellPtrReadExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (simp only [unsafeCellPtrReadExternOf, ExternFun.ofFnLean, unsafeCellPtrReadPLDeclOf,
      unsafeCellPtrReadSigOf, List.map, List.cons_append, List.nil_append]; decide)

theorem unsafeCellPtrWrite_wellFormed (τ : LLBC.Ty) (name : String := "unsafe_cell_ptr_write") :
    (unsafeCellPtrWriteExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (simp only [unsafeCellPtrWriteExternOf, ExternFun.ofFnLean, unsafeCellPtrWritePLDeclOf,
      unsafeCellPtrWriteSigOf, List.map, List.cons_append, List.nil_append]; decide)

end ITreeSpecs

/-! ## 4. `pcellMagicSpecs` & High-Level `ITree` WP Rules (`domain := "pcell"`) -/

section MagicSpecsDef

structure PCellValIdx where
  v_llbc : LLBC.Val
  dv : DataVal

structure PCellReadIdx where
  cid : LLBC.CellId
  γ_sh : _root_.Iris.GName
  q : _root_.Iris.Qp
  v_llbc : LLBC.Val
  dv : DataVal

structure PCellWriteIdx where
  cid : LLBC.CellId
  γ_sh : _root_.Iris.GName
  q : _root_.Iris.Qp
  v_old : LLBC.Val

/-- `HoareMagicSpec` handler for all `"pcell"` `SpecE` operations. -/
def pcellMagicSpec {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] (γt : LLBC.ThreadId) (c : SpecCall) :
    Option (HoareMagicSpec GF SpecE c) :=
  match c with
  | ⟨"pcell", "new", [x_dv], some (_, .bot τ), .data .cellId⟩ =>
    some
      { Idx := Unit
        Pre _ := iprop(emp)
        Post _ cid := iprop(∃ v_llbc : LLBC.Val,
          ⌜LLBC.OwnPlainValTyLLBC τ v_llbc x_dv⌝ ∗ LLBC.Iris.UnsafeCellPerm γt cid v_llbc) }
  | ⟨"pcell", "into_inner", [.cellId cid], some (_, .bot τ), .data dty⟩ =>
    some
      { Idx := PCellValIdx
        Pre idx := iprop(⌜dty = eraseTyData (toSymbolicTy τ) ∧
            LLBC.OwnPlainValTyLLBC τ idx.v_llbc idx.dv⌝ ∗
          LLBC.Iris.UnsafeCellPerm γt cid idx.v_llbc)
        Post idx res := iprop(⌜toDataValD dty res = idx.dv⌝) }
  | ⟨"pcell", "get_mut_fwd", [.cellId cid], some (_, .bot τ), .data dty⟩ =>
    some
      { Idx := PCellValIdx
        Pre idx := iprop(⌜dty = eraseTyData (toSymbolicTy τ) ∧
            LLBC.OwnPlainValTyLLBC τ idx.v_llbc idx.dv⌝ ∗
          LLBC.Iris.UnsafeCellPerm γt cid idx.v_llbc)
        Post idx res := iprop(⌜toDataValD dty res = idx.dv⌝) }
  | ⟨"pcell", "get_mut_back", [.cellId cid, x_dv], some (_, .bot τ), .data .unit⟩ =>
    some
      { Idx := Unit
        Pre _ := iprop(emp)
        Post _ _ := iprop(∃ v_llbc : LLBC.Val,
          ⌜LLBC.OwnPlainValTyLLBC τ v_llbc x_dv⌝ ∗ LLBC.Iris.UnsafeCellPerm γt cid v_llbc) }
  | ⟨"pcell", "from_mut_fwd", [x_dv], some (_, .bot τ), .data .cellId⟩ =>
    some
      { Idx := Unit
        Pre _ := iprop(emp)
        Post _ cid := iprop(∃ v_llbc : LLBC.Val,
          ⌜LLBC.OwnPlainValTyLLBC τ v_llbc x_dv⌝ ∗ LLBC.Iris.UnsafeCellPerm γt cid v_llbc) }
  | ⟨"pcell", "from_mut_back", [.cellId cid], some (_, .bot τ), .data dty⟩ =>
    some
      { Idx := PCellValIdx
        Pre idx := iprop(⌜dty = eraseTyData (toSymbolicTy τ) ∧
            LLBC.OwnPlainValTyLLBC τ idx.v_llbc idx.dv⌝ ∗
          LLBC.Iris.UnsafeCellPerm γt cid idx.v_llbc)
        Post idx res := iprop(⌜toDataValD dty res = idx.dv⌝) }
  | ⟨"pcell", "get_shr", [.cellId cid], some (_, .bot τ), .shrAllocWitness⟩ =>
    some
      { Idx := Unit
        Pre _ := iprop(emp)
        Post _ o := iprop(∃ γ_sh : _root_.Iris.GName,
          ⌜o.2.2 = .unsafeCellShr τ cid γ_sh⌝ ∗
          LLBC.Iris.shrValCells γt o.2.1 o.1 o.2.2) }
  | ⟨"pcell", "release_shr", [.rawPtr bi off], some (q, v_shr), .data .unit⟩ =>
    some
      { Idx := Unit
        Pre _ := LLBC.Iris.shrValCells γt q ⟨bi, off⟩ v_shr
        Post _ _ := iprop(emp) }
  | ⟨"pcell", "ptr_read", [.rawPtr bi off], some (_, .bot τ), .data dty⟩ =>
    some
      { Idx := PCellReadIdx
        Pre idx := iprop(⌜τ.isCopy = Bool.true ∧ dty = eraseTyData (toSymbolicTy τ) ∧
            LLBC.OwnPlainValTyLLBC τ idx.v_llbc idx.dv⌝ ∗
          LLBC.Iris.UnsafeCellPerm γt idx.cid idx.v_llbc ∗
          LLBC.Iris.shrValCells γt idx.q ⟨bi, off⟩ (.unsafeCellShr τ idx.cid idx.γ_sh))
        Post idx res := iprop(⌜toDataValD dty res = idx.dv⌝ ∗
          LLBC.Iris.UnsafeCellPerm γt idx.cid idx.v_llbc ∗
          LLBC.Iris.shrValCells γt idx.q ⟨bi, off⟩ (.unsafeCellShr τ idx.cid idx.γ_sh)) }
  | ⟨"pcell", "ptr_write", [.rawPtr bi off, x_dv], some (_, .bot τ), .data .unit⟩ =>
    some
      { Idx := PCellWriteIdx
        Pre idx := iprop(LLBC.Iris.UnsafeCellPerm γt idx.cid idx.v_old ∗
          LLBC.Iris.shrValCells γt idx.q ⟨bi, off⟩ (.unsafeCellShr τ idx.cid idx.γ_sh))
        Post idx _ := iprop((∃ v_new : LLBC.Val,
            ⌜LLBC.OwnPlainValTyLLBC τ v_new x_dv⌝ ∗ LLBC.Iris.UnsafeCellPerm γt idx.cid v_new) ∗
          LLBC.Iris.shrValCells γt idx.q ⟨bi, off⟩ (.unsafeCellShr τ idx.cid idx.γ_sh)) }
  | _ => none

/-- Domain-specific `MagicSpecs GF SpecE` for `"pcell"`. -/
def pcellMagicSpecs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] (γt : LLBC.ThreadId) : MagicSpecs GF SpecE :=
  MagicSpecs.ofHoare (pcellMagicSpec γt)

/-- Subsumption condition allowing `ExternFnBodySound` proofs to unpack `"pcell"` events from any
    larger `MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE` (`ofDomains`, `ofDomainsFix`, etc.). -/
def HasPCellMagicSpecs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE) : Prop :=
  ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
    c.domain = "pcell" →
    (MSpecs γt).run c M Ψ ⊢ |={M}=> (pcellMagicSpecs γt).run c M Ψ

theorem hasPCellMagicSpecs_self {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] :
    HasPCellMagicSpecs (pcellMagicSpecs (hlc := hlc) (GF := GF)) := by
  intro _ _ _ _ _; exact fupd_intro

private theorem hasPCellMagicSpecs_of_gs_eq {hlc : HasLC} {GF : BundledGFunctors}
    {inst1 inst2 : LLBC.Iris.LLBCGS hlc GF} [_root_.Iris.InvGS_gen hlc GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (h1 : inst1 = inst2)
    (hm : @HasPCellMagicSpecs hlc GF inst1 _ MSpecs) :
    @HasPCellMagicSpecs hlc GF inst2 _ MSpecs := by
  subst h1; exact hm

theorem hasPCellMagicSpecs_ofDomains {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    (specs : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (hpcell : ∀ γt, specs γt "pcell" = pcellMagicSpecs γt) :
    HasPCellMagicSpecs (fun γt => MagicSpecs.ofDomains (specs γt)) := by
  intro γt c M Ψ hdom
  rw [MagicSpecs.ofDomains_run, hdom, hpcell γt]
  exact fupd_intro

theorem hasPCellMagicSpecs_ofDomainsFix {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [OFE.Contractive extra]
    (hbase : ∀ γt, base γt "pcell" = pcellMagicSpecs γt)
    (hextra : ∀ self γt, extra self γt "pcell" = MagicSpecs.empty) :
    HasPCellMagicSpecs (MagicSpecs.ofDomainsFix base extra) := by
  intro γt c M Ψ hdom
  rw [MagicSpecs.ofDomainsFix_unfold, MagicSpecs.ofDomains_run, hdom, hbase γt, hextra _ γt,
    MagicSpecs.or_run, MagicSpecs.empty_run]
  iintro H
  imod H with (H1 | H2)
  · imodintro; iexact H1
  · imod H2; iexfalso; iexact H2

/-- Helper for client WP lifting into any ambient `MSpec` containing `pcellMagicSpecs γt`. -/
def PCellMagicSpecsIn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] (γt : LLBC.ThreadId) (MSpec : MagicSpecs GF SpecE) : Prop :=
  ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
    c.domain = "pcell" →
    (pcellMagicSpecs γt).run c M Ψ ⊢ MSpec.run c M Ψ

theorem pcellMagicSpecsIn_self {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] (γt : LLBC.ThreadId) :
    PCellMagicSpecsIn γt (pcellMagicSpecs (hlc := hlc) (GF := GF) γt) := by
  intro _ _ _ _; exact .rfl

theorem pcellMagicSpecsIn_ofDomains {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] (γt : LLBC.ThreadId)
    (specs : String → MagicSpecs GF SpecE) (hpcell : specs "pcell" = pcellMagicSpecs γt) :
    PCellMagicSpecsIn γt (MagicSpecs.ofDomains specs) := by
  intro c M Ψ hdom
  rw [MagicSpecs.ofDomains_run, hdom, hpcell]

theorem pcellMagicSpecsIn_ofDomainsFix {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [OFE.Contractive extra] (γt : LLBC.ThreadId)
    (hbase : base γt "pcell" = pcellMagicSpecs γt) :
    PCellMagicSpecsIn γt (MagicSpecs.ofDomainsFix base extra γt) := by
  intro c M Ψ hdom
  have h := MagicSpecs.ofDomainsFix_base base extra γt c M Ψ
  rwa [hdom, hbase] at h

/-! ### High-Level ITree WPs for `"pcell"` Calls -/

theorem wpWith_pcell_new {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : PCellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) (Φ : LLBC.CellId → IProp GF) :
    (∀ (cid : LLBC.CellId) (v_llbc : LLBC.Val),
      ⌜LLBC.OwnPlainValTyLLBC τ v_llbc (toDataVal (toSymbolicTy τ) x)⌝ -∗
      LLBC.Iris.UnsafeCellPerm γt cid v_llbc ={M}=∗ Φ cid) -∗
    wpWith MSpec M Φ_panic (unsafeCellNewCore τ x) Φ := by
  iintro Hk
  dsimp only [unsafeCellNewCore, SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [pcellMagicSpecs, MagicSpecs.ofHoare, pcellMagicSpec]
  imodintro
  iexists ()
  isplitl []; · ipureintro; trivial
  iintro %cid ⟨%v_llbc, %hplain, Hperm⟩
  ispecialize Hk $$ %cid %v_llbc [//]
  iapply Hk $$ Hperm

theorem wpWith_pcell_into_inner {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : PCellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (cid : LLBC.CellId) (v_llbc : LLBC.Val) (x_dv : DataVal)
    (hplain : LLBC.OwnPlainValTyLLBC τ v_llbc x_dv)
    (Φ : eraseTy (toSymbolicTy τ) → IProp GF) :
    LLBC.Iris.UnsafeCellPerm γt cid v_llbc -∗
    (∀ res : eraseTy (toSymbolicTy τ), ⌜toDataVal (toSymbolicTy τ) res = x_dv⌝ ={M}=∗ Φ res) -∗
    wpWith MSpec M Φ_panic (unsafeCellIntoInnerCore τ cid) Φ := by
  iintro Hperm Hk
  dsimp only [unsafeCellIntoInnerCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [pcellMagicSpecs, MagicSpecs.ofHoare, pcellMagicSpec]
  imodintro
  iexists { v_llbc := v_llbc, dv := x_dv }
  isplitl [Hperm]
  · iframe Hperm; ipureintro; exact ⟨trivial, hplain⟩
  iintro %z %hz
  rw [wpWith_ret]
  iapply Hk
  ipureintro
  simpa [toDataVal_dataToEraseTy] using hz

theorem wpWith_pcell_get_shr {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : PCellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (cid : LLBC.CellId)
    (Φ : PL.Addr × _root_.Iris.Qp × LLBC.Val → IProp GF) :
    (∀ (a : PL.Addr) (q : _root_.Iris.Qp) (γ_sh : _root_.Iris.GName),
      LLBC.Iris.shrValCells γt q a (.unsafeCellShr τ cid γ_sh) ={M}=∗
      Φ (a, q, .unsafeCellShr τ cid γ_sh)) -∗
    wpWith MSpec M Φ_panic
      (SpecE.call "pcell" "get_shr" [.cellId cid] .shrAllocWitness (some (1, .bot τ))) Φ := by
  iintro Hk
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [pcellMagicSpecs, MagicSpecs.ofHoare, pcellMagicSpec]
  imodintro
  iexists ()
  isplitl []; · ipureintro; trivial
  iintro %o ⟨%γ_sh, %hv, Hshr⟩
  rcases o with ⟨a, q, v⟩
  dsimp only at hv
  subst hv
  iapply Hk $$ Hshr

theorem wpWith_pcell_release_shr {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : PCellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (a : PL.Addr) (q : _root_.Iris.Qp) (v_shr : LLBC.Val) (Φ : Unit → IProp GF) :
    LLBC.Iris.shrValCells γt q a v_shr -∗
    Φ () -∗
    wpWith MSpec M Φ_panic (unsafeCellGetBackFnOf a q v_shr) Φ := by
  iintro Hshr HΦ
  dsimp only [unsafeCellGetBackFnOf, SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [pcellMagicSpecs, MagicSpecs.ofHoare, pcellMagicSpec]
  imodintro
  iexists ()
  isplitl [Hshr]; · iexact Hshr
  iintro %_ _; imodintro; iexact HΦ

theorem wpWith_pcell_ptr_read {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : PCellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (hcopy : τ.isCopy = Bool.true) (cid : LLBC.CellId) (γ_sh : _root_.Iris.GName)
    (q : _root_.Iris.Qp) (p : PL.Addr) (v_llbc : LLBC.Val) (x_dv : DataVal)
    (hplain : LLBC.OwnPlainValTyLLBC τ v_llbc x_dv)
    (Φ : eraseTy (toSymbolicTy τ) → IProp GF) :
    LLBC.Iris.UnsafeCellPerm γt cid v_llbc -∗
    LLBC.Iris.shrValCells γt q p (.unsafeCellShr τ cid γ_sh) -∗
    (∀ res : eraseTy (toSymbolicTy τ),
      ⌜toDataVal (toSymbolicTy τ) res = x_dv⌝ -∗
      LLBC.Iris.UnsafeCellPerm γt cid v_llbc -∗
      LLBC.Iris.shrValCells γt q p (.unsafeCellShr τ cid γ_sh) ={M}=∗ Φ res) -∗
    wpWith MSpec M Φ_panic (unsafeCellPtrReadCore τ p) Φ := by
  iintro Hperm Hshr Hk
  dsimp only [unsafeCellPtrReadCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [pcellMagicSpecs, MagicSpecs.ofHoare, pcellMagicSpec]
  imodintro
  iexists { cid := cid, γ_sh := γ_sh, q := q, v_llbc := v_llbc, dv := x_dv }
  isplitl [Hperm Hshr]
  · iframe Hperm Hshr; ipureintro; exact ⟨hcopy, trivial, hplain⟩
  iintro %z ⟨%hz, Hperm', Hshr'⟩
  rw [wpWith_ret]
  irevert Hperm' Hshr'
  dsimp only
  iintro Hperm' Hshr'
  ispecialize Hk $$ %(dataToEraseTy (toSymbolicTy τ) z) [//]
  iapply Hk $$ Hperm' Hshr'

theorem wpWith_pcell_ptr_write {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : PCellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (cid : LLBC.CellId) (γ_sh : _root_.Iris.GName) (q : _root_.Iris.Qp)
    (p : PL.Addr) (v_old : LLBC.Val) (x : eraseTy (toSymbolicTy τ)) (Φ : Unit → IProp GF) :
    LLBC.Iris.UnsafeCellPerm γt cid v_old -∗
    LLBC.Iris.shrValCells γt q p (.unsafeCellShr τ cid γ_sh) -∗
    (∀ v_new : LLBC.Val,
      ⌜LLBC.OwnPlainValTyLLBC τ v_new (toDataVal (toSymbolicTy τ) x)⌝ -∗
      LLBC.Iris.UnsafeCellPerm γt cid v_new -∗
      LLBC.Iris.shrValCells γt q p (.unsafeCellShr τ cid γ_sh) ={M}=∗ Φ ()) -∗
    wpWith MSpec M Φ_panic (unsafeCellPtrWriteCore τ p x) Φ := by
  iintro Hperm Hshr Hk
  dsimp only [unsafeCellPtrWriteCore, SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [pcellMagicSpecs, MagicSpecs.ofHoare, pcellMagicSpec]
  imodintro
  iexists { cid := cid, γ_sh := γ_sh, q := q, v_old := v_old }
  isplitl [Hperm Hshr]; · iframe Hperm Hshr
  iintro %_ ⟨⟨%v_new, %hplain, Hperm'⟩, Hshr'⟩
  irevert Hperm' Hshr'
  dsimp only
  iintro Hperm' Hshr'
  ispecialize Hk $$ %v_new [//]
  iapply Hk $$ Hperm' Hshr'

/-! ### Trigger-Level Direct-Style `ITree` WPs for `"pcell"` (for `wp_apply`) -/

theorem wp_pcell_new_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : PCellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) :
    ⊢@{IProp GF}
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "pcell", op := "new", args := [toDataVal (toSymbolicTy τ) x],
            extra := some (1, .bot τ), ret := .data .cellId })
        (fun cid => iprop(∃ v_llbc : LLBC.Val,
          ⌜LLBC.OwnPlainValTyLLBC τ v_llbc (toDataVal (toSymbolicTy τ) x)⌝ ∗
          LLBC.Iris.UnsafeCellPerm γt cid v_llbc)) := by
  have h := wpWith_pcell_new (GF := GF) hin (M := M) (Φ_panic := Φ_panic) τ x
    (fun cid => iprop(∃ v_llbc : LLBC.Val,
      ⌜LLBC.OwnPlainValTyLLBC τ v_llbc (toDataVal (toSymbolicTy τ) x)⌝ ∗
      LLBC.Iris.UnsafeCellPerm γt cid v_llbc))
  dsimp only [unsafeCellNewCore, SpecE.call] at h
  iapply h
  iintro %cid %v_llbc %hplain Hperm
  imodintro
  iexists v_llbc
  isplitl []; · ipureintro; exact hplain
  · iexact Hperm

theorem wp_pcell_get_shr_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : PCellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (cid : LLBC.CellId) :
    ⊢@{IProp GF}
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "pcell", op := "get_shr", args := [.cellId cid],
            extra := some (1, .bot τ), ret := .shrAllocWitness })
        (fun o => iprop(∃ γ_sh : _root_.Iris.GName,
          ⌜o.2.2 = .unsafeCellShr τ cid γ_sh⌝ ∗
          LLBC.Iris.shrValCells γt o.2.1 o.1 o.2.2)) := by
  have h := wpWith_pcell_get_shr (GF := GF) hin (M := M) (Φ_panic := Φ_panic) τ cid
    (fun o => iprop(∃ γ_sh : _root_.Iris.GName,
      ⌜o.2.2 = .unsafeCellShr τ cid γ_sh⌝ ∗
      LLBC.Iris.shrValCells γt o.2.1 o.1 o.2.2))
  dsimp only [SpecE.call] at h
  iapply h
  iintro %a %q %γ_sh Hshr
  imodintro
  iexists γ_sh
  isplitl []; · ipureintro; rfl
  · iexact Hshr

theorem wp_pcell_release_shr_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : PCellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (a : PL.Addr) (q : _root_.Iris.Qp) (v_shr : LLBC.Val) :
    ⊢@{IProp GF}
      LLBC.Iris.shrValCells γt q a v_shr -∗
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "pcell", op := "release_shr", args := [.rawPtr a.blockId a.offset],
            extra := some (q, v_shr), ret := .data .unit })
        (fun _ => iprop(emp)) := by
  have h := wpWith_pcell_release_shr (GF := GF) hin (M := M) (Φ_panic := Φ_panic)
    a q v_shr (fun _ => iprop(emp))
  dsimp only [unsafeCellGetBackFnOf, SpecE.call] at h
  iintro Hshr
  iapply h $$ Hshr
  ipureintro; trivial

theorem wp_pcell_ptr_write_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : PCellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (cid : LLBC.CellId) (γ_sh : _root_.Iris.GName) (q : _root_.Iris.Qp)
    (p : PL.Addr) (v_old : LLBC.Val) (x : eraseTy (toSymbolicTy τ)) :
    ⊢@{IProp GF}
      LLBC.Iris.UnsafeCellPerm γt cid v_old -∗
      LLBC.Iris.shrValCells γt q p (.unsafeCellShr τ cid γ_sh) -∗
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "pcell", op := "ptr_write",
            args := [.rawPtr p.blockId p.offset, toDataVal (toSymbolicTy τ) x],
            extra := some (1, .bot τ), ret := .data .unit })
        (fun _ => iprop((∃ v_new : LLBC.Val,
          ⌜LLBC.OwnPlainValTyLLBC τ v_new (toDataVal (toSymbolicTy τ) x)⌝ ∗
          LLBC.Iris.UnsafeCellPerm γt cid v_new) ∗
          LLBC.Iris.shrValCells γt q p (.unsafeCellShr τ cid γ_sh))) := by
  have h := wpWith_pcell_ptr_write (GF := GF) hin (M := M) (Φ_panic := Φ_panic)
    τ cid γ_sh q p v_old x
    (fun _ => iprop((∃ v_new : LLBC.Val,
      ⌜LLBC.OwnPlainValTyLLBC τ v_new (toDataVal (toSymbolicTy τ) x)⌝ ∗
      LLBC.Iris.UnsafeCellPerm γt cid v_new) ∗
      LLBC.Iris.shrValCells γt q p (.unsafeCellShr τ cid γ_sh)))
  dsimp only [unsafeCellPtrWriteCore, SpecE.call] at h
  iintro Hperm Hshr
  iapply h $$ Hperm Hshr
  iintro %v_new %hplain Hperm' Hshr'
  imodintro
  isplitl [Hperm']
  · iexists v_new; isplitl []; · ipureintro; exact hplain
    · iexact Hperm'
  · iexact Hshr'

theorem wp_pcell_ptr_read_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : PCellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (hcopy : τ.isCopy = Bool.true) (cid : LLBC.CellId) (γ_sh : _root_.Iris.GName)
    (q : _root_.Iris.Qp) (p : PL.Addr) (v_llbc : LLBC.Val) (x : eraseTy (toSymbolicTy τ))
    (hplain : LLBC.OwnPlainValTyLLBC τ v_llbc (toDataVal (toSymbolicTy τ) x)) :
    ⊢@{IProp GF}
      LLBC.Iris.UnsafeCellPerm γt cid v_llbc -∗
      LLBC.Iris.shrValCells γt q p (.unsafeCellShr τ cid γ_sh) -∗
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "pcell", op := "ptr_read", args := [.rawPtr p.blockId p.offset],
            extra := some (1, .bot τ), ret := .data (eraseTyData (toSymbolicTy τ)) })
        (fun z => iprop(⌜z = eraseTyToData (toSymbolicTy τ) x⌝ ∗
          LLBC.Iris.UnsafeCellPerm γt cid v_llbc ∗
          LLBC.Iris.shrValCells γt q p (.unsafeCellShr τ cid γ_sh))) := by
  iintro Hperm Hshr
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [pcellMagicSpecs, MagicSpecs.ofHoare, pcellMagicSpec]
  imodintro
  iexists { cid := cid, γ_sh := γ_sh, q := q, v_llbc := v_llbc, dv := toDataVal (toSymbolicTy τ) x }
  isplitl [Hperm Hshr]
  · iframe Hperm Hshr; ipureintro; exact ⟨hcopy, trivial, hplain⟩
  iintro %z ⟨%hz, Hperm', Hshr'⟩
  imodintro
  isplitl []; · ipureintro; exact eq_eraseTyToData_of_toDataValD_eq (toSymbolicTy τ) hz
  · iframe Hperm' Hshr'

theorem wp_pcell_into_inner_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : PCellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (cid : LLBC.CellId) (v_llbc : LLBC.Val) (x : eraseTy (toSymbolicTy τ))
    (hplain : LLBC.OwnPlainValTyLLBC τ v_llbc (toDataVal (toSymbolicTy τ) x)) :
    ⊢@{IProp GF}
      LLBC.Iris.UnsafeCellPerm γt cid v_llbc -∗
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "pcell", op := "into_inner", args := [.cellId cid],
            extra := some (1, .bot τ), ret := .data (eraseTyData (toSymbolicTy τ)) })
        (fun z => iprop(⌜z = eraseTyToData (toSymbolicTy τ) x⌝)) := by
  iintro Hperm
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [pcellMagicSpecs, MagicSpecs.ofHoare, pcellMagicSpec]
  imodintro
  iexists { v_llbc := v_llbc, dv := toDataVal (toSymbolicTy τ) x }
  isplitl [Hperm]
  · iframe Hperm; ipureintro; exact ⟨trivial, hplain⟩
  iintro %z %hz
  imodintro
  ipureintro
  exact eq_eraseTyToData_of_toDataValD_eq (toSymbolicTy τ) hz

end MagicSpecsDef

/-! ## 5. Low-Level `PL` Body Rules & `ExternFnBodySound` Proofs (Parametric over `τ`) -/

section PLBodyAndSoundness

open PL.Iris

private theorem wp_copy_ptr_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : VarEnv} {paramName : String} {b_p retBlock : PL.BlockId} {a : PL.Addr}
    {Φ : RtVal → IProp GF}
    (hp : calleeEnv paramName = some b_p) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      ownBlocks [(b_p, [.ptr a])] -∗
      ▷ Φ (.val [.ptr a]) -∗
      WP (Expr.callWrap [b_p] retBlock 1
          (toRuntimeStmt calleeEnv
            (.seq (.assign (.var "ret") (.op (.copy (.var paramName) 1))) .ret))) @ st ; E {{ Φ }} := by
  unfold ownBlocks
  iintro Hret_sz Hret_sl ⟨Hbp_sz, Hbp_sl, _⟩ HΦ
  dsimp only [toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
  rw [hp, hret]
  dsimp only
  pl_steps
  iexact HΦ

private theorem wp_copy_slice_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : VarEnv} {paramName : String} {b_p retBlock : PL.BlockId}
    {sz : Nat} {vs : PL.PLVal} {Φ : RtVal → IProp GF}
    (hsz_pos : 1 ≤ sz) (hlen : vs.length = sz)
    (hp : calleeEnv paramName = some b_p) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz sz) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate sz .bot)) -∗
      (b_p ↦sz sz) -∗
      (⟨b_p, 0⟩ ↦slice vs) -∗
      ▷ Φ (.val vs) -∗
      WP (Expr.callWrap [b_p] retBlock sz
          (toRuntimeStmt calleeEnv
            (.seq (.assign (.var "ret") (.op (.copy (.var paramName) sz))) .ret))) @ st ; E {{ Φ }} := by
  rcases hlen with rfl
  have hne : vs ≠ [] := by intro h; subst h; simp at hsz_pos
  have hne_bot : List.replicate vs.length PL.Cell.bot ≠ [] := by
    intro h; rw [List.replicate_eq_nil_iff] at h; omega
  iintro Hret_sz Hret_sl Hbp_sz Hbp_sl HΦ
  dsimp only [toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
  rw [hp, hret]
  dsimp only
  pl_steps
  iexact HΦ

private theorem wpWith_pcell_unpack {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasPCellMagicSpecs MSpecs) {γt : LLBC.ThreadId} {E : CoPset} {Φ_panic : IProp GF}
    (c : SpecCall) (hdom : c.domain = "pcell")
    (Φ : c.ret.TypeOf → IProp GF)
    (s : HoareMagicSpec GF SpecE c) (hs : pcellMagicSpec γt c = some s) :
    wpWith (MSpecs γt) E Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE) c) Φ ⊢
      |={E}=> ∃ idx : s.Idx, s.Pre idx ∗ (∀ o, s.Post idx o ={E}=∗ Φ o) := by
  rw [wpWith_trigger_inr (E := SpecE)]
  iintro H
  imod (hm γt c E _ hdom) $$ H with Hpc
  have hrun : (pcellMagicSpecs (hlc := hlc) (GF := GF) γt).run c E Φ =
      iprop(|={E}=> ∃ idx : s.Idx, s.Pre idx ∗ (∀ o, s.Post idx o ={E}=∗ Φ o)) := by
    simp [pcellMagicSpecs, MagicSpecs.ofHoare, hs]
  irevert Hpc
  rw [hrun]
  iintro Hpc
  iexact Hpc

/-! ### 5.1 `unsafe_cell_new` Soundness -/

theorem unsafeCellNew_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (unsafeCellNewExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasPCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (unsafeCellNewExternOf τ name) := by
  intro _ hm
  refine externFnBodySound_unary_plain' (ef := unsafeCellNewExternOf τ name)
    (fLean := unsafeCellNewFnOf τ name) hfind_sem rfl rfl hnb rfl ?_
  intro instGS γt E _ i _ hi_fd x vs_in v_arg_llbc _ _ _ _
    hplain_in calleeEnv b_x localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  unpack_callee_frame
  have hplain_llbc : LLBC.OwnPlainValTyLLBC τ v_arg_llbc (toDataVal (toSymbolicTy τ) x) := by
    simpa [toLLBCTy_toSymbolicTy] using (OwnPlainValTy.to_llbc.mp hplain_in)
  iintro #Hprog #Hall Hown_in Hwp Hret_sz Hret_sl Hbx_sz Hbx_sl _
  iclear Hprog Hall
  have hconcr_len :
      LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in ⊢
        ⌜vs_in.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in := by
    unfold LLBC.Iris.ownVal
    iintro ⟨Hconcr, Hno⟩
    icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen
    have hvsz : v_arg_llbc.sizeof = τ.sizeof := by
      have h1 := hplain_in.sizeof_eq; rwa [toSymbolicTy_sizeof_eq] at h1
    isplitl []; · ipureintro; rw [hlen, hvsz]
    · iframe Hconcr Hno
  icases hconcr_len $$ Hown_in with ⟨%hlen_vs, Hown_in⟩
  irevert Hbx_sz; rw [hlen_vs]; iintro Hbx_sz
  iapply LLBC.Iris.fupd_lwp
  imod (LLBC.Iris.pcell_alloc (GF := GF) vs_in) with ⟨%cid, Hauth, Hfrag, Hpark⟩
  irevert Hwp
  erw [cast_eq]
  dsimp only [unsafeCellNewFnOf]
  have hret_eq : LLBC.CellId =
      LLBCSharp.EraseReturn (E := SpecE) (unsafeCellNewSigOf τ name).toSymbolicStub := by
    simp [LLBCSharp.EraseReturn, unsafeCellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
      hasMutBorrows_eq_false_of_hasBorrows_false hnb]
  erw [wpWith_cast_ret _ hret_eq]
  dsimp only [unsafeCellNewCore, SpecE.call]
  iintro Hwp
  imod (wpWith_pcell_unpack hm
      { domain := "pcell", op := "new", args := [toDataVal (toSymbolicTy τ) x],
        extra := some (1, .bot τ), ret := .data .cellId } rfl _
      { Idx := Unit, Pre := fun _ => iprop(emp),
        Post := fun _ cid => iprop(∃ v_llbc : LLBC.Val,
          ⌜LLBC.OwnPlainValTyLLBC τ v_llbc (toDataVal (toSymbolicTy τ) x)⌝ ∗
          LLBC.Iris.UnsafeCellPerm γt cid v_llbc) } rfl) $$ Hwp with ⟨%_, _, Hpost⟩
  ispecialize Hpost $$ %cid [Hfrag Hown_in]
  · iexists v_arg_llbc
    isplitl []; · ipureintro; exact hplain_llbc
    · unfold LLBC.Iris.UnsafeCellPerm; iexists vs_in; iframe Hfrag Hown_in
  imod Hpost with HΨ
  imodintro
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_copy_slice_pl_body (st := st) (E := E) (sz := τ.sizeof) (vs := vs_in)
    (Φ := funSpecPost γt E i) τ.sizeof_pos hlen_vs h_x h_ret) $$ Hret_sz Hret_sl Hbx_sz Hbx_sl
  iintro !>
  have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
  have hsz_sym := toSymbolicTy_sizeof_eq τ
  have hplain_ret : OwnPlainValTy (.unsafeCell (toSymbolicTy τ)) (.unsafeCell τ cid vs_in) (.cellId cid) := by
    simpa [toLLBCTy_toSymbolicTy] using
      (OwnPlainValTy.unsafeCell (τ := toSymbolicTy τ) (cid := cid) (vs := vs_in)
        (by simpa [toSymbolicTy_sizeof_eq] using hlen_vs))
  have htm_ret : TyMatchesLLBC i.fd.retTy (.unsafeCell τ cid vs_in) (.cellId cid) := by
    rw [hi_fd]; exact .plain hnb hplain_ret
  dsimp only [unsafeCellNewSigOf] at hi_fd
  extern_post_plain_auto (.unsafeCell τ cid vs_in) (.cellId cid) $$ [Hauth Hpark] [HΨ]
  · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    isplitl []; · ipureintro; exact ⟨rfl, hlen_vs⟩
    · isplitl []; · ipureintro; exact hlen_vs
      iframe Hauth; iexists 1; iexact Hpark
  · imodintro
    have hwrap := wrapReturnData_eq_of_noRegions (unsafeCellNewSigOf τ name).toSymbolicStub rfl cid
    dsimp only [unsafeCellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
    irevert HΨ; erw [hwrap]; iintro $
  · simp_abs_interp
    iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! ### 5.2 `unsafe_cell_into_inner` Soundness -/

theorem unsafeCellIntoInner_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (unsafeCellIntoInnerExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasPCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (unsafeCellIntoInnerExternOf τ name) := by
  intro _ hm
  refine externFnBodySound_unary_plain' (ef := unsafeCellIntoInnerExternOf τ name)
    (fLean := unsafeCellIntoInnerFnOf τ name) hfind_sem rfl rfl
    (by simpa [toSymbolicTy, LLBCSharp.Ty.hasBorrows] using hnb) rfl ?_
  intro instGS γt E _ i _ hi_fd x vs_in v_arg_llbc _ _ hhvs_eq _
    hplain_in calleeEnv b_u localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  unpack_callee_frame
  dsimp only [toSymbolicTy, toDataVal] at x hplain_in hhvs_eq
  cases hplain_in with
  | @unsafeCell _ cid_u vs_u hlen_u =>
    let cid : LLBC.CellId := x
    iintro #Hprog #Hall Hown_in Hwp Hret_sz Hret_sl Hbu_sz Hbu_sl _
    iclear Hprog Hall
    have hconcr_eq : LLBC.Iris.ownVal (GF := GF) γt
        (Val.unsafeCell (toLLBCTy (toSymbolicTy τ)) x vs_u) vs_in ⊢
        ⌜vs_in = vs_u ∧ vs_u.length = τ.sizeof⌝ ∗
          LLBC.Iris.pcellAuth (GF := GF) x (some vs_u) := by
      unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      rw [toLLBCTy_toSymbolicTy]
      iintro ⟨⟨%h1, %h2⟩, ⟨_, Hauth, -⟩⟩
      iframe Hauth; ipureintro; exact ⟨h1, h2⟩
    icases hconcr_eq $$ Hown_in with ⟨⟨%hvs_eq, %hlen_u'⟩, Hauth⟩
    subst vs_in
    irevert Hbu_sz; rw [hlen_u']; iintro Hbu_sz
    iapply LLBC.Iris.fupd_lwp
    irevert Hwp
    erw [cast_eq]
    dsimp only [unsafeCellIntoInnerFnOf]
    have hret_eq : eraseTy (toSymbolicTy τ) =
        LLBCSharp.EraseReturn (E := SpecE) (unsafeCellIntoInnerSigOf τ name).toSymbolicStub := by
      simp [LLBCSharp.EraseReturn, unsafeCellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
        hasMutBorrows_eq_false_of_hasBorrows_false hnb]
    erw [wpWith_cast_ret _ hret_eq]
    dsimp only [unsafeCellIntoInnerCore, SpecE.call]
    rw [wpWith_bind_eq]
    iintro Hwp
    imod (wpWith_pcell_unpack hm
        { domain := "pcell", op := "into_inner", args := [.cellId x],
          extra := some (1, .bot τ), ret := .data (eraseTyData (toSymbolicTy τ)) } rfl _
        { Idx := PCellValIdx,
          Pre := fun idx => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              LLBC.OwnPlainValTyLLBC τ idx.v_llbc idx.dv⌝ ∗ LLBC.Iris.UnsafeCellPerm γt x idx.v_llbc),
          Post := fun idx res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = idx.dv⌝) } rfl) $$ Hwp with
      ⟨%idx, ⟨⟨_, %hplain_out⟩, Hperm⟩, Hpost⟩
    irevert Hperm; unfold LLBC.Iris.UnsafeCellPerm; iintro ⟨%vs_perm, Hfrag, Hown_out⟩
    icases LLBC.Iris.pcellAuth_frag_agree $$ Hauth Hfrag with %heq_opt
    injection heq_opt with heq_vs; subst heq_vs
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) idx.v_llbc idx.dv := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_out
    obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ispecialize Hpost $$ %z_out [//]
    imod Hpost with Hcont
    irevert Hcont; rw [wpWith_ret]; iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    imodintro
    iapply LLBC.Iris.lwp_of_wp
    iapply (wp_copy_slice_pl_body (st := st) (E := E) (sz := τ.sizeof) (vs := vs_u)
      (Φ := funSpecPost γt E i) τ.sizeof_pos hlen_u' h_u h_ret) $$ Hret_sz Hret_sl Hbu_sz Hbu_sl
    iintro !>
    have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
    have hsz_sym := toSymbolicTy_sizeof_eq τ
    have his_llbc := hplain_sym.to_ownPlainVal.isLLBC
    have hno_loan := hplain_sym.to_ownPlainVal.hasOuterLoan_false
    have hv_sz : idx.v_llbc.sizeof = τ.sizeof := by
      have h1 := hplain_sym.sizeof_eq; rwa [hsz_sym] at h1
    have htm_ret : TyMatchesLLBC i.fd.retTy idx.v_llbc idx.dv := by
      rw [hi_fd]; exact .plain hnb hplain_sym
    have hshr_nil : llbcShrLeaves (toSymbolicTy τ) idx.v_llbc idx.dv = [] :=
      llbcShrLeaves_eq_nil_of_hasBorrows_false hnb _ _
    dsimp only [unsafeCellIntoInnerSigOf] at hi_fd
    extern_post_plain_auto idx.v_llbc idx.dv $$ [Hown_out] [HΨ]
    · iexact Hown_out
    · imodintro
      have hwrap := wrapReturnData_eq_of_noRegions
        (unsafeCellIntoInnerSigOf τ name).toSymbolicStub rfl (dataToEraseTy (toSymbolicTy τ) z_out)
      dsimp only [unsafeCellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] at hwrap
      rw [toDataVal_dataToEraseTy, hz_out] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · simp_abs_interp
      iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! ### 5.3 `unsafe_cell_get_mut` Soundness -/

private theorem getMutBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE} (hm : HasPCellMagicSpecs MSpecs)
    (γt : LLBC.ThreadId) (τ : LLBC.Ty) (ℓ_pl : LLBC.Loan) (a : PL.Addr)
    (cid : LLBC.CellId) (vs_u : PL.PLVal)
    (v_back : BackClosure SpecE)
    (hv_eq : ∀ (y : eraseDataTy (eraseTyData (toSymbolicTy τ))),
      v_back [toDataValD (eraseTyData (toSymbolicTy τ)) y] =
        ITree.bind (unsafeCellGetMutBackFnOf τ cid y) fun c => .ret [.cellId c]) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      LLBC.Iris.pcellAuth cid (some vs_u) -∗
      LLBC.Iris.pcellFrag cid (some vs_u) -∗
      (∃ q_idle, LLBC.Iris.pcellPark cid 1 q_idle) -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ SpecE { mspecs := MSpecs γt } γt E
        [(ℓ_pl, toSymbolicTy τ)] [(ℓ_pl, LLBCSharp.Ty.unsafeCell (toSymbolicTy τ))] [] []
        v_back Bool.true := by
  letI := PLGS.invGS (hlc := hlc) (GF := GF)
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  iintro #Haddr Hauth Hfrag Hpark
  iapply (concreteAbsInterpG_mut_single_framed γt E
    iprop(LLBC.Iris.pcellAuth cid (some vs_u) ∗ LLBC.Iris.pcellFrag cid (some vs_u) ∗
      (∃ q_idle, LLBC.Iris.pcellPark cid 1 q_idle))
    ℓ_pl (toSymbolicTy τ) a ℓ_pl (.unsafeCell (toSymbolicTy τ)) a v_back
    fun hv_in v_out_llbc Φ_panic Ψ hpty_loan => by
      iintro ⟨Hauth, Hfrag, Hpark⟩ #Haddr1 #Haddr2 Hcells_out Hwp
      icases (ownValCells_extract_slice γt a v_out_llbc hpty_loan.to_ownPlainVal.hasOuterLoan_false) $$
          Hcells_out with ⟨%vs_out, %hlen_vs_out, Hsl_out, Hown_out⟩
      have hlen_vs_out' : vs_out.length = τ.sizeof := by
        have h1 := hpty_loan.sizeof_eq
        rw [toSymbolicTy_sizeof_eq] at h1
        exact hlen_vs_out.trans h1
      obtain ⟨x_loan, hx_loan⟩ := exists_of_dataValHasTy hpty_loan.valHasType
      rw [← hx_loan]
      irevert Hwp; dsimp only [wpMWith]; rw [hv_eq x_loan]
      dsimp only [unsafeCellGetMutBackFnOf, SpecE.call]
      rw [ITree.bind_assoc, wpWith_bind_eq]; iintro Hwp
      icases (wpWith_pcell_unpack hm
          { domain := "pcell", op := "get_mut_back",
            args := [.cellId cid, toDataValD (eraseTyData (toSymbolicTy τ)) x_loan],
            extra := some (1, .bot τ), ret := .data .unit } rfl _
          { Idx := Unit, Pre := fun _ => iprop(emp),
            Post := fun _ _ => iprop(∃ v_llbc : LLBC.Val,
              ⌜LLBC.OwnPlainValTyLLBC τ v_llbc (toDataValD (eraseTyData (toSymbolicTy τ)) x_loan)⌝ ∗
              LLBC.Iris.UnsafeCellPerm γt cid v_llbc) } rfl) $$ Hwp with
        >⟨%_, _, Hpost⟩
      imod (LLBC.Iris.pcellAuth_frag_update (some vs_out)) $$ Hauth Hfrag with ⟨Hauth', Hfrag'⟩
      have hplain_llbc : LLBC.OwnPlainValTyLLBC τ v_out_llbc
          (toDataValD (eraseTyData (toSymbolicTy τ)) x_loan) := by
        have h := OwnPlainValTy.to_llbc.mp hpty_loan
        rw [hx_loan]; rwa [toLLBCTy_toSymbolicTy] at h
      ispecialize Hpost $$ %() [Hfrag' Hown_out]
      · iexists v_out_llbc
        isplitl []; · ipureintro; exact hplain_llbc
        · unfold LLBC.Iris.UnsafeCellPerm; iexists vs_out; iframe Hfrag' Hown_out
      imod Hpost with Hcont
      irevert Hcont; rw [wpWith_bind_eq, wpWith_ret]; iintro Hfupd_Ψ
      imod Hfupd_Ψ with HΨ
      irevert HΨ; rw [wpWith_ret]; iintro Hfupd_Ψ2
      imod Hfupd_Ψ2 with HΨ
      imodintro
      have hplain_u : OwnPlainValTy (.unsafeCell (toSymbolicTy τ)) (.unsafeCell τ cid vs_out) (.cellId cid) := by
        simpa [toLLBCTy_toSymbolicTy] using
          (OwnPlainValTy.unsafeCell (τ := toSymbolicTy τ) (cid := cid) (vs := vs_out)
            (by simpa [toSymbolicTy_sizeof_eq] using hlen_vs_out'))
      iexists (.cellId cid), (.unsafeCell τ cid vs_out)
      isplitl []; · ipureintro; exact hplain_u
      iframe HΨ
      iapply (LLBC.Iris.ownValCells_iff_ownVal (v := .unsafeCell τ cid vs_out) rfl).mpr
      iexists vs_out; iframe Hsl_out
      unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      isplitl []; · ipureintro; exact ⟨rfl, hlen_vs_out'⟩
      · isplitl []; · ipureintro; exact hlen_vs_out'
        iframe Hauth' Hpark) $$ [Hauth Hfrag Hpark] Haddr Haddr
  iframe Hauth Hfrag Hpark

theorem unsafeCellGetMut_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (unsafeCellGetMutExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasPCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (unsafeCellGetMutExternOf τ hnb name) := by
  intro _ hm
  refine externFnBodySound_unary_mut' (ef := unsafeCellGetMutExternOf τ hnb name)
    (fLean := unsafeCellGetMutFnOf τ hnb name) hfind_sem rfl rfl rfl ?_
  intro instGS γt E _ i _ hi_fd x ℓ_pl v_in a _ hv_in_llbc hhvs_eq hshr_nil
    hplain_in calleeEnv b_u localBlocks' retBlock hlen_lb henv
  letI := instGS
  have hm' : HasPCellMagicSpecs MSpecs := hm
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  unpack_callee_frame
  dsimp only [toSymbolicTy, toDataVal] at x hplain_in hhvs_eq
  cases hplain_in with
  | @unsafeCell _ cid_u vs_u hlen_u =>
    let cid : LLBC.CellId := x
    iintro #Hprog #Hall #Haddr Hcell Hwp Hret_sz Hret_sl Hbu_sz Hbu_sl _
    iclear Hprog Hall
    irevert Hcell; rw [toLLBCTy_toSymbolicTy]; iintro Hcell
    icases (LLBC.Iris.ownValCells_iff_ownVal rfl).mp $$ Hcell with ⟨%vs_c, Hsl_a, Hown_c⟩
    have hunpack_u :
        LLBC.Iris.ownVal (GF := GF) γt (.unsafeCell τ x vs_u) vs_c ⊢
          ⌜vs_c = vs_u ∧ vs_u.length = τ.sizeof⌝ ∗
            LLBC.Iris.pcellAuth (GF := GF) x (some vs_u) ∗
            (∃ q_idle, LLBC.Iris.pcellPark (GF := GF) x 1 q_idle) := by
      unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      iintro ⟨⟨%h1, %h2⟩, ⟨_, Hauth, Hpark⟩⟩
      iframe Hauth Hpark; ipureintro; exact ⟨h1, h2⟩
    icases hunpack_u $$ Hown_c with ⟨⟨%hvs_c_eq, %hlen_u'⟩, Hauth, Hpark⟩
    subst hvs_c_eq
    iapply LLBC.Iris.fupd_lwp
    irevert Hwp
    erw [cast_eq]
    dsimp only [unsafeCellGetMutFnOf]
    have hret_eq :
        (eraseTy (toSymbolicTy τ) × EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)] [.cellId]) =
        LLBCSharp.EraseReturn (E := SpecE) (unsafeCellGetMutSigOf τ name).toSymbolicStub :=
      (eraseReturn_oneRegion (E := SpecE) (getMutSig_hasMut τ name) rfl
        (getMutBackInTys_eq hnb name) (getMutBackOutTys_eq hnb name)).symm
    erw [wpWith_cast_ret _ hret_eq]
    dsimp only [unsafeCellGetMutCore, SpecE.call]
    rw [wpWith_bind_eq]
    iintro Hwp
    imod (wpWith_pcell_unpack hm
        { domain := "pcell", op := "get_mut_fwd", args := [.cellId x],
          extra := some (1, .bot τ), ret := .data (eraseTyData (toSymbolicTy τ)) } rfl _
        { Idx := PCellValIdx,
          Pre := fun idx => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              LLBC.OwnPlainValTyLLBC τ idx.v_llbc idx.dv⌝ ∗ LLBC.Iris.UnsafeCellPerm γt x idx.v_llbc),
          Post := fun idx res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = idx.dv⌝) } rfl) $$ Hwp with
      ⟨%idx, ⟨⟨_, %hplain_out⟩, Hperm⟩, Hpost⟩
    irevert Hperm; unfold LLBC.Iris.UnsafeCellPerm; iintro ⟨%vs_perm, Hfrag, Hown_out⟩
    icases LLBC.Iris.pcellAuth_frag_agree $$ Hauth Hfrag with %heq_opt
    injection heq_opt with heq_vs; subst heq_vs
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) idx.v_llbc idx.dv := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_out
    obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ispecialize Hpost $$ %z_out [//]
    imod Hpost with Hcont
    irevert Hcont; rw [wpWith_ret]; iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    imodintro
    ihave Hblocks : ownBlocks [(b_u, [.ptr a])] $$ [Hbu_sz Hbu_sl]
    · dsimp only [ownBlocks]; iframe Hbu_sz Hbu_sl
    iapply LLBC.Iris.lwp_of_wp
    iapply (wp_copy_ptr_pl_body (st := st) (E := E) (a := a)
      (Φ := funSpecPost γt E i) h_u h_ret) $$ Hret_sz Hret_sl Hblocks
    iintro !>
    have hmut_t := getMutSig_hasMut τ name
    have htm_ret : TyMatchesLLBC i.fd.retTy (.borrowMut ℓ_pl idx.v_llbc) idx.dv := by
      rw [hi_fd]; exact .«mut» hnb hplain_sym
    have his_llbc := hplain_sym.to_ownPlainVal.isLLBC
    have hno_loan := hplain_sym.to_ownPlainVal.hasOuterLoan_false
    have hshr_nil : llbcShrLeaves (toSymbolicTy τ) idx.v_llbc idx.dv = [] :=
      llbcShrLeaves_eq_nil_of_hasBorrows_false hnb _ _
    let v_back := wrapBackClosure [eraseTyData (toSymbolicTy τ)] [DataTy.cellId]
      (fun y => unsafeCellGetMutBackFnOf τ cid y)
    dsimp only [unsafeCellGetMutSigOf] at hi_fd
    extern_post_mut_0_auto (.borrowMut ℓ_pl idx.v_llbc) idx.dv v_back $$ [Hsl_a Hown_out] [HΨ] [Hauth Hfrag Hpark]
    · iapply (ownVal_borrowMut_intro γt ℓ_pl a idx.v_llbc) $$ Haddr
      iapply (LLBC.Iris.ownValCells_iff_ownVal hplain_sym.to_ownPlainVal.hasOuterLoan_false).mpr
      iexists vs_c; iframe Hsl_a Hown_out
    · imodintro
      have hwrap := wrapReturnData_mut_single_eq (unsafeCellGetMutSigOf τ name).toSymbolicStub
        (ρ := 0) hmut_t rfl (getMutBackInTys_eq hnb name) (getMutBackOutTys_eq hnb name)
        (dataToEraseTy (toSymbolicTy τ) z_out) (fun y => unsafeCellGetMutBackFnOf τ cid y)
      dsimp only [unsafeCellGetMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
      rw [toDataVal_dataToEraseTy, hz_out] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · simp_abs_interp
      iapply (getMutBack_concreteAbsInterpG hm' γt τ ℓ_pl a cid vs_c v_back
        (fun y => by
          dsimp only [v_back]
          rw [show [toDataValD (eraseTyData (toSymbolicTy τ)) y] =
                toDataTupleD [eraseTyData (toSymbolicTy τ)] y from rfl,
              wrapBackClosure_toDataTupleD]
          rfl)) $$ Haddr Hauth Hfrag Hpark

/-! ### 5.4 `unsafe_cell_from_mut` Soundness -/

private theorem fromMutBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE} (hm : HasPCellMagicSpecs MSpecs)
    (γt : LLBC.ThreadId) (τ : LLBC.Ty) (_hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ℓ_pl : LLBC.Loan) (a : PL.Addr)
    (v_back : BackClosure SpecE)
    (hv_eq : ∀ (cid_out : LLBC.CellId),
      v_back [.cellId cid_out] =
        ITree.bind (unsafeCellFromMutBackFnOf τ cid_out)
          fun z => .ret [toDataValD (eraseTyData (toSymbolicTy τ)) z]) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ SpecE { mspecs := MSpecs γt } γt E
        [(ℓ_pl, LLBCSharp.Ty.unsafeCell (toSymbolicTy τ))] [(ℓ_pl, toSymbolicTy τ)] [] []
        v_back Bool.true := by
  letI := PLGS.invGS (hlc := hlc) (GF := GF)
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  iintro #Haddr
  iapply (concreteAbsInterpG_mut_single γt E ℓ_pl (.unsafeCell (toSymbolicTy τ)) a
    ℓ_pl (toSymbolicTy τ) a v_back fun hv_in v_in Φ_panic Ψ hpty_loan => by
      cases hpty_loan with
      | @unsafeCell _ cid_out vs_out hlen_out =>
        iintro #Haddr1 #Haddr2 Hcells_out Hwp
        icases (LLBC.Iris.ownValCells_iff_ownVal (v := .unsafeCell (toLLBCTy (toSymbolicTy τ)) cid_out vs_out)
            rfl).mp $$ Hcells_out with ⟨%vs_c, Hsl_out, Hown_out⟩
        have hunpack_u :
            LLBC.Iris.ownVal (GF := GF) γt (.unsafeCell (toLLBCTy (toSymbolicTy τ)) cid_out vs_out) vs_c ⊢
              ⌜vs_c = vs_out ∧ vs_out.length = τ.sizeof⌝ ∗
                LLBC.Iris.pcellAuth (GF := GF) cid_out (some vs_out) := by
          unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
          rw [toLLBCTy_toSymbolicTy]
          iintro ⟨⟨%h1, %h2⟩, ⟨_, Hauth, -⟩⟩
          iframe Hauth; ipureintro; exact ⟨h1, h2⟩
        icases hunpack_u $$ Hown_out with ⟨⟨%hvs_c_eq, _⟩, Hauth_out⟩
        subst hvs_c_eq
        irevert Hwp
        dsimp only [wpMWith]
        rw [hv_eq cid_out]
        dsimp only [unsafeCellFromMutBackFnOf, SpecE.call]
        rw [wpWith_bind_eq]
        iintro Hwp
        icases (wpWith_pcell_unpack hm
            { domain := "pcell", op := "from_mut_back", args := [.cellId cid_out],
              extra := some (1, .bot τ), ret := .data (eraseTyData (toSymbolicTy τ)) } rfl _
            { Idx := PCellValIdx,
              Pre := fun idx => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
                  LLBC.OwnPlainValTyLLBC τ idx.v_llbc idx.dv⌝ ∗
                LLBC.Iris.UnsafeCellPerm γt cid_out idx.v_llbc),
              Post := fun idx res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = idx.dv⌝) } rfl) $$ Hwp with
          >⟨%idx, ⟨⟨_, %hplain_out⟩, Hperm⟩, Hpost⟩
        irevert Hperm; unfold LLBC.Iris.UnsafeCellPerm; iintro ⟨%vs_perm, Hfrag, Hown_final⟩
        icases LLBC.Iris.pcellAuth_frag_agree $$ Hauth_out Hfrag with %heq_opt
        injection heq_opt with heq_vs; subst heq_vs
        have hplain_sym : OwnPlainValTy (toSymbolicTy τ) idx.v_llbc idx.dv := by
          apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_out
        obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
        ispecialize Hpost $$ %z_out [//]
        imod Hpost with Hcont
        irevert Hcont; rw [wpWith_ret]; iintro Hfupd_Ψ
        imod Hfupd_Ψ with HΨ
        imodintro
        iexists idx.dv, idx.v_llbc
        isplitl []; · ipureintro; exact hplain_sym
        irevert HΨ; rw [hz_out]; iintro HΨ
        iframe HΨ
        iapply (LLBC.Iris.ownValCells_iff_ownVal hplain_sym.to_ownPlainVal.hasOuterLoan_false).mpr
        iexists vs_c; iframe Hsl_out Hown_final) $$ Haddr Haddr

theorem unsafeCellFromMut_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (unsafeCellFromMutExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasPCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (unsafeCellFromMutExternOf τ hnb name) := by
  intro _ hm
  refine externFnBodySound_unary_mut' (ef := unsafeCellFromMutExternOf τ hnb name)
    (fLean := unsafeCellFromMutFnOf τ hnb name) hfind_sem rfl rfl rfl ?_
  intro instGS γt E _ i _ hi_fd x ℓ_pl v_in_llbc a _ hv_in_llbc hhvs_eq hshr_nil
    hplain_in calleeEnv b_x localBlocks' retBlock hlen_lb henv
  letI := instGS
  have hm' : HasPCellMagicSpecs MSpecs := hm
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  unpack_callee_frame
  iintro #Hprog #Hall #Haddr Hcell Hwp Hret_sz Hret_sl Hbx_sz Hbx_sl _
  iclear Hprog Hall
  icases (ownValCells_extract_slice γt a v_in_llbc hplain_in.to_ownPlainVal.hasOuterLoan_false) $$
      Hcell with ⟨%vs_x, %hlen_vs_x, Hsl_a, Hown_x⟩
  have hlen_vs_x' : vs_x.length = τ.sizeof := by
    have h1 := hplain_in.sizeof_eq
    rw [toSymbolicTy_sizeof_eq] at h1
    exact hlen_vs_x.trans h1
  have hplain_llbc : LLBC.OwnPlainValTyLLBC τ v_in_llbc
      (toDataVal (toSymbolicTy τ) (x : eraseTy (toSymbolicTy τ))) := by
    have h := OwnPlainValTy.to_llbc.mp hplain_in
    rwa [toLLBCTy_toSymbolicTy] at h
  iapply LLBC.Iris.fupd_lwp
  imod (LLBC.Iris.pcell_alloc (GF := GF) vs_x) with ⟨%cid, Hauth, Hfrag, Hpark⟩
  irevert Hwp
  erw [cast_eq]
  dsimp only [unsafeCellFromMutFnOf]
  have hret_eq :
      (LLBC.CellId × EraseBackClosure SpecE [.cellId] [eraseTyData (toSymbolicTy τ)]) =
      LLBCSharp.EraseReturn (E := SpecE) (unsafeCellFromMutSigOf τ name).toSymbolicStub :=
    (eraseReturn_oneRegion (E := SpecE) (fromMutSig_hasMut τ name) rfl
      (fromMutBackInTys_eq hnb name) (fromMutBackOutTys_eq hnb name)).symm
  erw [wpWith_cast_ret _ hret_eq]
  dsimp only [unsafeCellFromMutCore, SpecE.call]
  rw [wpWith_bind_eq]
  iintro Hwp
  imod (wpWith_pcell_unpack hm
      { domain := "pcell", op := "from_mut_fwd",
        args := [toDataVal (toSymbolicTy τ) (x : eraseTy (toSymbolicTy τ))],
        extra := some (1, .bot τ), ret := .data .cellId } rfl _
      { Idx := Unit, Pre := fun _ => iprop(emp),
        Post := fun _ cid => iprop(∃ v_llbc : LLBC.Val,
          ⌜LLBC.OwnPlainValTyLLBC τ v_llbc
              (toDataVal (toSymbolicTy τ) (x : eraseTy (toSymbolicTy τ)))⌝ ∗
          LLBC.Iris.UnsafeCellPerm γt cid v_llbc) } rfl) $$ Hwp with
    ⟨%_, _, Hpost⟩
  ispecialize Hpost $$ %cid [Hfrag Hown_x]
  · iexists v_in_llbc
    isplitl []; · ipureintro; exact hplain_llbc
    · unfold LLBC.Iris.UnsafeCellPerm; iexists vs_x; iframe Hfrag Hown_x
  imod Hpost with Hcont
  irevert Hcont; rw [wpWith_ret]; iintro Hfupd_Ψ
  imod Hfupd_Ψ with HΨ
  imodintro
  ihave Hblocks : ownBlocks [(b_x, [.ptr a])] $$ [Hbx_sz Hbx_sl]
  · dsimp only [ownBlocks]; iframe Hbx_sz Hbx_sl
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_copy_ptr_pl_body (st := st) (E := E) (a := a)
    (Φ := funSpecPost γt E i) h_x h_ret) $$ Hret_sz Hret_sl Hblocks
  iintro !>
  have hmut_t := fromMutSig_hasMut τ name
  have hplain_u : OwnPlainValTy (.unsafeCell (toSymbolicTy τ))
      (.unsafeCell τ cid vs_x) (.cellId cid) := by
    simpa [toLLBCTy_toSymbolicTy] using
      (OwnPlainValTy.unsafeCell (τ := toSymbolicTy τ) (cid := cid) (vs := vs_x)
        (by simpa [toSymbolicTy_sizeof_eq] using hlen_vs_x'))
  have htm_ret : TyMatchesLLBC i.fd.retTy (.borrowMut ℓ_pl (.unsafeCell τ cid vs_x)) (.cellId cid) := by
    rw [hi_fd]; exact .«mut» hnb hplain_u
  let v_back := wrapBackClosure [.cellId] [eraseTyData (toSymbolicTy τ)]
    (fun cid_out => unsafeCellFromMutBackFnOf τ cid_out)
  dsimp only [unsafeCellFromMutSigOf] at hi_fd
  extern_post_mut_0_auto (.borrowMut ℓ_pl (.unsafeCell τ cid vs_x)) (.cellId cid) v_back
    $$ [Hsl_a Hauth Hpark] [HΨ]
  · iapply (ownVal_borrowMut_intro γt ℓ_pl a (.unsafeCell τ cid vs_x)) $$ Haddr
    iapply (LLBC.Iris.ownValCells_iff_ownVal (v := .unsafeCell τ cid vs_x) rfl).mpr
    iexists vs_x; iframe Hsl_a
    unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    isplitl []; · ipureintro; exact ⟨rfl, hlen_vs_x'⟩
    · isplitl []; · ipureintro; exact hlen_vs_x'
      iframe Hauth; iexists 1; iexact Hpark
  · imodintro
    have hwrap := wrapReturnData_mut_single_eq (unsafeCellFromMutSigOf τ name).toSymbolicStub
      (ρ := 0) hmut_t rfl (fromMutBackInTys_eq hnb name) (fromMutBackOutTys_eq hnb name)
      cid (fun cid_out => unsafeCellFromMutBackFnOf τ cid_out)
    dsimp only [unsafeCellFromMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
    irevert HΨ; erw [hwrap]; iintro $
  · simp_abs_interp
    iapply (fromMutBack_concreteAbsInterpG hm' γt τ hnb ℓ_pl a v_back
      (fun cid_out => by
        dsimp only [v_back]
        rw [show [.cellId cid_out] = toDataTupleD [.cellId] cid_out from rfl,
          wrapBackClosure_toDataTupleD]
        rfl)) $$ Haddr

/-! ### 5.5 `unsafe_cell_get` Soundness (`emitBack := true`) -/

private theorem getShrBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE} (hm : HasPCellMagicSpecs MSpecs)
    (γt : LLBC.ThreadId) (ℓ_pl : LLBC.Loan) (a : PL.Addr)
    (F : PosFrac) (q : _root_.Iris.Qp) (v_in_llbc : LLBC.Val)
    (v_back : BackClosure SpecE)
    (hv_eq : ∀ loanHVs, v_back loanHVs =
      ITree.bind (unsafeCellGetBackFnOf a q v_in_llbc) fun _ => .ret []) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      ((ℓ_pl ↦shr[γt]{q} v_in_llbc) -∗ shrLoanTokFrac γt ℓ_pl F.toShrFrac v_in_llbc) -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ SpecE { mspecs := MSpecs γt } γt E
        [] [] [] [(ℓ_pl, F.toShrFrac, v_in_llbc)] v_back Bool.false := by
  letI := PLGS.invGS (hlc := hlc) (GF := GF)
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  iintro #Haddr Hrem
  iapply (concreteAbsInterpG_shr_release γt E ℓ_pl F q a v_in_llbc v_back fun Φ_panic Ψ => by
    iintro Hwp
    irevert Hwp; dsimp only [wpMWith]; rw [hv_eq []]; dsimp only [unsafeCellGetBackFnOf, SpecE.call]
    rw [wpWith_bind_eq]; iintro Hwp
    icases (wpWith_pcell_unpack hm
        { domain := "pcell", op := "release_shr", args := [.rawPtr a.blockId a.offset],
          extra := some (q, v_in_llbc), ret := .data .unit } rfl _
        { Idx := Unit, Pre := fun _ => LLBC.Iris.shrValCells γt q ⟨a.blockId, a.offset⟩ v_in_llbc,
          Post := fun _ _ => iprop(emp) } rfl) $$ Hwp with
      >⟨%_, Hshr_cells, Hpost⟩
    ispecialize Hpost $$ %() [//]
    imod Hpost with Hcont
    irevert Hcont; rw [wpWith_ret]; iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    imodintro
    iframe HΨ Hshr_cells) $$ Haddr Hrem

theorem unsafeCellGet_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (unsafeCellGetExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasPCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (unsafeCellGetExternOf τ hnb name) := by
  intro _ hm
  refine externFnBodySound_unary_shr' (ef := unsafeCellGetExternOf τ hnb name)
    (fLean := unsafeCellGetFnOf τ hnb name) hfind_sem rfl rfl rfl ?_
  intro instGS γt E _ i _ hi_fd x ℓ_pl F_in q v_in_llbc a _ hv_in_llbc hhvs_eq hx_shr
    hshr_plain hv_sz calleeEnv b_u localBlocks' retBlock hlen_lb henv
  letI := instGS
  have hm' : HasPCellMagicSpecs MSpecs := hm
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  unpack_callee_frame
  dsimp only [toSymbolicTy, toDataVal] at x hshr_plain hhvs_eq
  cases hshr_plain with
  | @unsafeCell _ cid_u γ_sh =>
    let cid : LLBC.CellId := x
    iintro #Hprog #Hall #Haddr Hshr_cells Hrem Hwp Hret_sz Hret_sl Hbu_sz Hbu_sl _
    iclear Hprog Hall
    irevert Hshr_cells Hrem; rw [toLLBCTy_toSymbolicTy]; iintro Hshr_cells Hrem
    iapply LLBC.Iris.fupd_lwp
    irevert Hwp
    erw [cast_eq]
    dsimp only [unsafeCellGetFnOf]
    have hret_eq :
        (PL.Addr × EraseBackClosure SpecE [] []) =
        LLBCSharp.EraseReturn (E := SpecE) (unsafeCellGetSigOf τ name).toSymbolicStub :=
      (eraseReturn_oneRegion (E := SpecE) (getShrSig_hasMut τ name) rfl
        (getShrBackInTys_eq τ name) (getShrBackOutTys_eq hnb name)).symm
    erw [wpWith_cast_ret _ hret_eq]
    dsimp only [unsafeCellGetCore, SpecE.call]
    rw [wpWith_bind_eq]
    iintro Hwp
    imod (wpWith_pcell_unpack hm
        { domain := "pcell", op := "get_shr", args := [.cellId x],
          extra := some (1, .bot τ), ret := .shrAllocWitness } rfl _
        { Idx := Unit, Pre := fun _ => iprop(emp),
          Post := fun _ o => iprop(∃ γ_sh : _root_.Iris.GName,
            ⌜o.2.2 = .unsafeCellShr τ x γ_sh⌝ ∗
            LLBC.Iris.shrValCells γt o.2.1 o.1 o.2.2) } rfl) $$ Hwp with
      ⟨%_, _, Hpost⟩
    ispecialize Hpost $$ %(a, q, .unsafeCellShr τ x γ_sh) [Hshr_cells]
    · iexists γ_sh; iframe Hshr_cells; ipureintro; rfl
    imod Hpost with Hcont
    irevert Hcont; rw [wpWith_ret]; iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    imodintro
    ihave Hblocks : ownBlocks [(b_u, [.ptr a])] $$ [Hbu_sz Hbu_sl]
    · dsimp only [ownBlocks]; iframe Hbu_sz Hbu_sl
    iapply LLBC.Iris.lwp_of_wp
    iapply (wp_copy_ptr_pl_body (st := st) (E := E) (a := a)
      (Φ := funSpecPost γt E i) h_u h_ret) $$ Hret_sz Hret_sl Hblocks
    iintro !>
    have hmut_t := getShrSig_hasMut τ name
    have htm_ret : TyMatchesLLBC i.fd.retTy (.rawPtr a.blockId a.offset) (.rawPtr a.blockId a.offset) := by
      rw [hi_fd]; exact .plain rfl (.rawPtr a.blockId a.offset _)
    let v_back := wrapBackClosure [] [] (fun _ => unsafeCellGetBackFnOf a q (.unsafeCellShr τ x γ_sh))
    dsimp only [unsafeCellGetSigOf] at hi_fd
    extern_post_mut_0_auto (.rawPtr a.blockId a.offset) (.rawPtr a.blockId a.offset) v_back
      $$ [] [HΨ] [Hrem]
    · iapply ownVal_rawPtr_intro
    · imodintro
      have hwrap := wrapReturnData_mut_single_eq (unsafeCellGetSigOf τ name).toSymbolicStub
        (ρ := 0) hmut_t rfl (getShrBackInTys_eq τ name) (getShrBackOutTys_eq hnb name)
        a (fun _ => unsafeCellGetBackFnOf a q (.unsafeCellShr τ x γ_sh))
      dsimp only [unsafeCellGetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · simp_abs_interp
      rw [toLLBCTy_toSymbolicTy]
      iapply (getShrBack_concreteAbsInterpG hm' γt ℓ_pl a F_in q (.unsafeCellShr τ x γ_sh) v_back
        (fun loanHVs => by simp [v_back, wrapBackClosure, toDataTupleD]; rfl)) $$ Haddr [Hrem]
      iintro Htok; iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexact Htok

/-! ### 5.6 `unsafe_cell_ptr_read` Soundness (`pcell_checkout` / `pcell_checkin`) -/

theorem unsafeCellPtrRead_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (unsafeCellPtrReadExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasPCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (unsafeCellPtrReadExternOf τ name) := by
  intro _ hm
  refine externFnBodySound_unary_plain' (ef := unsafeCellPtrReadExternOf τ name)
    (fLean := unsafeCellPtrReadFnOf τ name) hfind_sem rfl rfl rfl rfl ?_
  intro instGS γt E hsub i _ hi_fd x vs_in v_arg_llbc _ _ hhvs_eq _
    hplain_in calleeEnv b_p localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  unpack_callee_frame
  dsimp only [toSymbolicTy, toDataVal] at x hplain_in hhvs_eq
  cases hplain_in with
  | rawPtr _ _ _ =>
    let a : PL.Addr := x
    iintro #Hprog #Hall Hown_in Hwp Hret_sz Hret_sl Hbp_sz Hbp_sl _
    iclear Hprog Hall
    icases (ownVal_rawPtr_elim γt a.blockId a.offset vs_in) $$ Hown_in with %hvs_eq
    subst hvs_eq
    iapply LLBC.Iris.fupd_lwp
    irevert Hwp
    erw [cast_eq]
    dsimp only [unsafeCellPtrReadFnOf]
    have hret_eq : eraseTy (toSymbolicTy τ) =
        LLBCSharp.EraseReturn (E := SpecE) (unsafeCellPtrReadSigOf τ name).toSymbolicStub := by
      simp [LLBCSharp.EraseReturn, unsafeCellPtrReadSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
        hasMutBorrows_eq_false_of_hasBorrows_false hnb]
    erw [wpWith_cast_ret _ hret_eq]
    dsimp only [unsafeCellPtrReadCore, SpecE.call]
    rw [wpWith_bind_eq]
    iintro Hwp
    imod (wpWith_pcell_unpack hm
        { domain := "pcell", op := "ptr_read", args := [.rawPtr x.blockId x.offset],
          extra := some (1, .bot τ), ret := .data (eraseTyData (toSymbolicTy τ)) } rfl _
        { Idx := PCellReadIdx,
          Pre := fun idx => iprop(⌜τ.isCopy = Bool.true ∧
              eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              LLBC.OwnPlainValTyLLBC τ idx.v_llbc idx.dv⌝ ∗
            LLBC.Iris.UnsafeCellPerm γt idx.cid idx.v_llbc ∗
            LLBC.Iris.shrValCells γt idx.q ⟨x.blockId, x.offset⟩ (.unsafeCellShr τ idx.cid idx.γ_sh)),
          Post := fun idx res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = idx.dv⌝ ∗
            LLBC.Iris.UnsafeCellPerm γt idx.cid idx.v_llbc ∗
            LLBC.Iris.shrValCells γt idx.q ⟨x.blockId, x.offset⟩ (.unsafeCellShr τ idx.cid idx.γ_sh)) } rfl) $$ Hwp with
      ⟨%idx, ⟨⟨%hcopy, _, %hplain_out⟩, Hperm, Hshr⟩, Hpost⟩
    irevert Hperm; unfold LLBC.Iris.UnsafeCellPerm; iintro ⟨%vs_cell, Hfrag, Hown_cell⟩
    irevert Hshr; dsimp only [LLBC.Iris.shrValCells]; iintro ⟨#Hcinv, Hown_sh⟩
    imod (LLBC.Iris.pcell_checkout (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN idx.cid) hsub)) $$
      Hcinv Hown_sh Hfrag with ⟨%hlen_cell, Hsl_a, Hfrag_none, Hpark_half, Hown_half⟩
    imodintro
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) idx.v_llbc idx.dv := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_out
    obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    icases ownVal_dup_of_isCopy hplain_out hcopy $$ Hown_cell with ⟨Hown_keep, Hown_ret⟩
    have hpos := τ.sizeof_pos
    have hne_cell : vs_cell ≠ [] := by
      intro h; subst h; simp at hlen_cell; omega
    have hne_bot : List.replicate τ.sizeof PL.Cell.bot ≠ [] := by
      intro h; rw [List.replicate_eq_nil_iff] at h; omega
    iapply LLBC.Iris.lwp_of_wp
    iapply _root_.Iris.wp_fupd
    dsimp only [unsafeCellPtrReadExternOf, ExternFun.ofFnLean, unsafeCellPtrReadPLDeclOf,
      toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
    rw [h_p, h_ret]
    dsimp only
    pl_steps
    imod (LLBC.Iris.pcell_checkin (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN idx.cid) hsub)
        (vs' := vs_cell)) $$ Hcinv [//] Hsl_a Hfrag_none Hpark_half Hown_half with
      ⟨Hfrag', Hown_sh'⟩
    ispecialize Hpost $$ %z_out [Hfrag' Hown_keep Hcinv Hown_sh']
    · isplitl []; · ipureintro; exact hz_out
      · isplitl [Hfrag' Hown_keep]
        · iexists vs_cell; iframe Hfrag' Hown_keep
        · iframe Hcinv Hown_sh'
    imod Hpost with Hcont
    irevert Hcont; rw [wpWith_ret]; iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    imodintro
    have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
    have hsz_sym := toSymbolicTy_sizeof_eq τ
    have his_llbc := hplain_sym.to_ownPlainVal.isLLBC
    have hno_loan := hplain_sym.to_ownPlainVal.hasOuterLoan_false
    have hv_sz : idx.v_llbc.sizeof = τ.sizeof := by
      have h1 := hplain_sym.sizeof_eq; rwa [hsz_sym] at h1
    have htm_ret : TyMatchesLLBC i.fd.retTy idx.v_llbc idx.dv := by
      rw [hi_fd]; exact .plain hnb hplain_sym
    have hshr_nil : llbcShrLeaves (toSymbolicTy τ) idx.v_llbc idx.dv = [] :=
      llbcShrLeaves_eq_nil_of_hasBorrows_false hnb _ _
    dsimp only [unsafeCellPtrReadSigOf] at hi_fd
    extern_post_plain_auto idx.v_llbc idx.dv $$ [Hown_ret] [HΨ]
    · iexact Hown_ret
    · imodintro
      have hwrap := wrapReturnData_eq_of_noRegions
        (unsafeCellPtrReadSigOf τ name).toSymbolicStub rfl (dataToEraseTy (toSymbolicTy τ) z_out)
      dsimp only [unsafeCellPtrReadSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] at hwrap
      rw [toDataVal_dataToEraseTy, hz_out] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · simp_abs_interp
      iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! ### 5.7 `unsafe_cell_ptr_write` Soundness (`pcell_checkout` / `pcell_checkin`) -/

theorem unsafeCellPtrWrite_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (unsafeCellPtrWriteExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasPCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (unsafeCellPtrWriteExternOf τ name) := by
  intro _ hm
  refine externFnBodySound_binary_plain_plain' (ef := unsafeCellPtrWriteExternOf τ name)
    (fLean := unsafeCellPtrWriteFnOf τ name) hfind_sem rfl rfl rfl hnb rfl ?_
  intro instGS γt E hsub i _ hi_fd x₀ x₁ vs_p vs_new _ v₁_llbc _ _ hhvs_eq _
    hplain_p hplain_x calleeEnv b_p b_x localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  unpack_callee_frame
  dsimp only [toSymbolicTy, toDataVal] at x₀ hplain_p hhvs_eq
  cases hplain_p with
  | rawPtr _ _ _ =>
    let a : PL.Addr := x₀
    iintro #Hprog #Hall Hown_p Hown_x Hwp Hret_sz Hret_sl Hbp_sz Hbp_sl Hbx_sz Hbx_sl _
    iclear Hprog Hall
    icases (ownVal_rawPtr_elim γt a.blockId a.offset vs_p) $$ Hown_p with %hvsp_eq
    subst hvsp_eq
    have hplain_x_llbc : LLBC.OwnPlainValTyLLBC τ v₁_llbc (toDataVal (toSymbolicTy τ) x₁) := by
      have h := OwnPlainValTy.to_llbc.mp hplain_x
      rwa [toLLBCTy_toSymbolicTy] at h
    have hconcr_len :
        LLBC.Iris.ownVal (GF := GF) γt v₁_llbc vs_new ⊢
          ⌜vs_new.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v₁_llbc vs_new := by
      unfold LLBC.Iris.ownVal
      iintro ⟨Hconcr, Hno⟩
      icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen
      have hvsz : v₁_llbc.sizeof = τ.sizeof := by
        have h1 := hplain_x.sizeof_eq
        rwa [toSymbolicTy_sizeof_eq] at h1
      isplitl []; · ipureintro; rw [hlen, hvsz]
      · iframe Hconcr Hno
    icases hconcr_len $$ Hown_x with ⟨%hlen_new, Hown_x⟩
    irevert Hbx_sz; rw [hlen_new]; iintro Hbx_sz
    iapply LLBC.Iris.fupd_lwp
    irevert Hwp
    erw [cast_eq]
    dsimp only [unsafeCellPtrWriteFnOf]
    have hret_eq : Unit =
        LLBCSharp.EraseReturn (E := SpecE) (unsafeCellPtrWriteSigOf τ name).toSymbolicStub := by
      simp [LLBCSharp.EraseReturn, unsafeCellPtrWriteSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
        hasMutBorrows_eq_false_of_hasBorrows_false hnb]
    erw [wpWith_cast_ret _ hret_eq]
    dsimp only [unsafeCellPtrWriteCore, SpecE.call]
    iintro Hwp
    imod (wpWith_pcell_unpack hm
        { domain := "pcell", op := "ptr_write",
          args := [.rawPtr x₀.blockId x₀.offset, toDataVal (toSymbolicTy τ) x₁],
          extra := some (1, .bot τ), ret := .data .unit } rfl _
        { Idx := PCellWriteIdx,
          Pre := fun idx => iprop(LLBC.Iris.UnsafeCellPerm γt idx.cid idx.v_old ∗
            LLBC.Iris.shrValCells γt idx.q ⟨x₀.blockId, x₀.offset⟩ (.unsafeCellShr τ idx.cid idx.γ_sh)),
          Post := fun idx _ => iprop((∃ v_new : LLBC.Val,
              ⌜LLBC.OwnPlainValTyLLBC τ v_new (toDataVal (toSymbolicTy τ) x₁)⌝ ∗
              LLBC.Iris.UnsafeCellPerm γt idx.cid v_new) ∗
            LLBC.Iris.shrValCells γt idx.q ⟨x₀.blockId, x₀.offset⟩ (.unsafeCellShr τ idx.cid idx.γ_sh)) }
        rfl) $$ Hwp with
      ⟨%idx, ⟨Hperm, Hshr⟩, Hpost⟩
    irevert Hperm; unfold LLBC.Iris.UnsafeCellPerm; iintro ⟨%vs_old, Hfrag, _⟩
    irevert Hshr; dsimp only [LLBC.Iris.shrValCells]; iintro ⟨#Hcinv, Hown_sh⟩
    imod (LLBC.Iris.pcell_checkout
        (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN idx.cid) hsub)) $$
      Hcinv Hown_sh Hfrag with ⟨%hlen_old, Hsl_a, Hfrag_none, Hpark_half, Hown_half⟩
    imodintro
    have hpos := τ.sizeof_pos
    have hne_new : vs_new ≠ [] := by
      intro h; subst h; simp at hlen_new; omega
    have hne_old : vs_old ≠ [] := by
      intro h; subst h; simp at hlen_old; omega
    iapply LLBC.Iris.lwp_of_wp
    iapply _root_.Iris.wp_fupd
    dsimp only [unsafeCellPtrWriteExternOf, ExternFun.ofFnLean, unsafeCellPtrWritePLDeclOf,
      toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
    rw [h_p, h_x, h_ret]
    dsimp only
    pl_steps
    irevert Hbx_sz; rw [← hlen_new]; iintro Hbx_sz
    pl_steps
    imod (LLBC.Iris.pcell_checkin
        (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN idx.cid) hsub)
        (vs' := vs_new)) $$ Hcinv [//] Hsl_a Hfrag_none Hpark_half Hown_half with
      ⟨Hfrag', Hown_sh'⟩
    ispecialize Hpost $$ %() [Hfrag' Hown_x Hcinv Hown_sh']
    · isplitl [Hfrag' Hown_x]
      · iexists v₁_llbc
        isplitl []; · ipureintro; exact hplain_x_llbc
        · iexists vs_new; iframe Hfrag' Hown_x
      · iframe Hcinv Hown_sh'
    imod Hpost with HΨ
    imodintro
    have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
    have htm_ret : TyMatchesLLBC i.fd.retTy (.lit .unit) (.lit .unit) := by
      rw [hi_fd]; exact .plain rfl .unit
    dsimp only [unsafeCellPtrWriteSigOf] at hi_fd
    extern_post_plain_auto (.lit .unit) (.lit .unit) $$ [] [HΨ]
    · rw [show PL.Lit.unit = PL.compileLit .unit from rfl]
      iapply (ownVal_lit_intro γt .unit)
    · imodintro
      have hwrap := wrapReturnData_eq_of_noRegions (unsafeCellPtrWriteSigOf τ name).toSymbolicStub rfl ()
      dsimp only [unsafeCellPtrWriteSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · simp_abs_interp
      iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

end PLBodyAndSoundness

end LeanDev.LLBC.UnsafeCellLib
