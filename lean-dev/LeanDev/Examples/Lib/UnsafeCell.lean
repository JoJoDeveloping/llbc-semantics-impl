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

namespace LeanDev.LLBC.UnsafeCellLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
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
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [unsafeCellNewExternOf, ExternFun.ofFnLean, unsafeCellNewPLDeclOf]; decide
  · dsimp only [unsafeCellNewExternOf, ExternFun.ofFnLean, unsafeCellNewSigOf]; decide

theorem unsafeCellIntoInner_wellFormed (τ : LLBC.Ty) (name : String := "unsafe_cell_into_inner") :
    (unsafeCellIntoInnerExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [unsafeCellIntoInnerExternOf, ExternFun.ofFnLean, unsafeCellIntoInnerPLDeclOf]; decide
  · dsimp only [unsafeCellIntoInnerExternOf, ExternFun.ofFnLean, unsafeCellIntoInnerSigOf]; decide

theorem unsafeCellGetMut_wellFormed (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "unsafe_cell_get_mut") :
    (unsafeCellGetMutExternOf τ hnb name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [unsafeCellGetMutExternOf, ExternFun.ofFnLean, unsafeCellGetMutPLDeclOf]; decide
  · dsimp only [unsafeCellGetMutExternOf, ExternFun.ofFnLean, unsafeCellGetMutSigOf]; decide

theorem unsafeCellFromMut_wellFormed (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "unsafe_cell_from_mut") :
    (unsafeCellFromMutExternOf τ hnb name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [unsafeCellFromMutExternOf, ExternFun.ofFnLean, unsafeCellFromMutPLDeclOf]; decide
  · dsimp only [unsafeCellFromMutExternOf, ExternFun.ofFnLean, unsafeCellFromMutSigOf]; decide

theorem unsafeCellGet_wellFormed (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "unsafe_cell_get") :
    (unsafeCellGetExternOf τ hnb name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [unsafeCellGetExternOf, ExternFun.ofFnLean, unsafeCellGetPLDeclOf]; decide
  · dsimp only [unsafeCellGetExternOf, ExternFun.ofFnLean, unsafeCellGetSigOf]; decide

theorem unsafeCellPtrRead_wellFormed (τ : LLBC.Ty) (name : String := "unsafe_cell_ptr_read") :
    (unsafeCellPtrReadExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [unsafeCellPtrReadExternOf, ExternFun.ofFnLean, unsafeCellPtrReadPLDeclOf]; decide
  · dsimp only [unsafeCellPtrReadExternOf, ExternFun.ofFnLean, unsafeCellPtrReadSigOf]; decide

theorem unsafeCellPtrWrite_wellFormed (τ : LLBC.Ty) (name : String := "unsafe_cell_ptr_write") :
    (unsafeCellPtrWriteExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [unsafeCellPtrWriteExternOf, ExternFun.ofFnLean, unsafeCellPtrWritePLDeclOf]; decide
  · dsimp only [unsafeCellPtrWriteExternOf, ExternFun.ofFnLean, unsafeCellPtrWriteSigOf]; decide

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
  have hbp_cell : (⟨b_p, 0⟩ ↦slice [.ptr a]) ⊣⊢@{IProp GF} (⟨b_p, 0⟩ ↦cell .ptr a) :=
    pointsToSlice_singleton ⟨b_p, 0⟩ (.own 1) (.ptr a)
  have hret_cell : (⟨retBlock, 0⟩ ↦slice [.bot]) ⊣⊢@{IProp GF} (⟨retBlock, 0⟩ ↦cell .bot) :=
    pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot
  icases hbp_cell.mp $$ Hbp_sl with Hbp_c
  icases hret_cell.mp $$ Hret_sl with Hret_c
  have hbind₁ :
      Expr.callWrap [b_p] retBlock 1
        (.seq (.store (.val (.val [.ptr ⟨retBlock, 0⟩])) (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1))
          (.val (.eff .ret))) =
      (EctxItem.callWrap [b_p] retBlock 1).fillItem
        (.seq (.store (.val (.val [.ptr ⟨retBlock, 0⟩])) (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1))
          (.val (.eff .ret))) := rfl
  rw [hbind₁]
  iapply (wp_bind_fillItem (.callWrap [b_p] retBlock 1))
  iapply _root_.Iris.twp.to_wp
  iapply twp_seq
  have hbind₂ :
      Expr.store (.val (.val [.ptr ⟨retBlock, 0⟩])) (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1) =
      (EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
        (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1) := rfl
  rw [hbind₂]
  iapply (twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))))
  iapply twp_load_cell $$ Hbp_c
  iintro Hbp_c'
  dsimp only [EctxItem.fillItem]
  iapply twp_store_cell $$ Hret_c
  iintro Hret_c'
  iapply twp_val
  iapply (wp_callWrap_ret [(b_p, [.ptr a])] (localBlocks := [b_p]) (retSz := 1)
    (v_ret := [.ptr a]) rfl rfl) $$ [Hbp_sz Hbp_c'] Hret_sz [Hret_c'] HΦ
  · unfold ownBlocks
    iframe Hbp_sz
    isplitr []
    · iapply hbp_cell.mpr $$ Hbp_c'
    · dsimp only [ownBlocks]; ipureintro; trivial
  · iapply (pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) (.ptr a)).mpr $$ Hret_c'

private theorem wp_copy_slice_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : VarEnv} {paramName : String} {b_p retBlock : PL.BlockId}
    {sz : Nat} {vs : PL.PLVal} {Φ : RtVal → IProp GF}
    (hsz_pos : 1 ≤ sz) (hlen : vs.length = sz)
    (hp : calleeEnv paramName = some b_p) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz sz) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate sz .bot)) -∗
      ownBlocks [(b_p, vs)] -∗
      ▷ Φ (.val vs) -∗
      WP (Expr.callWrap [b_p] retBlock sz
          (toRuntimeStmt calleeEnv
            (.seq (.assign (.var "ret") (.op (.copy (.var paramName) sz))) .ret))) @ st ; E {{ Φ }} := by
  have hne : vs ≠ [] := by intro h; subst h; simp at hlen; omega
  have hne_bot : List.replicate sz PL.Cell.bot ≠ [] := by
    intro h; have : (List.replicate sz PL.Cell.bot).length = 0 := by rw [h]; rfl
    simp at this; omega
  have hlen_eq : vs.length = (List.replicate sz PL.Cell.bot).length := by simp [hlen]
  unfold ownBlocks
  iintro Hret_sz Hret_sl ⟨Hbp_sz, Hbp_sl, _⟩ HΦ
  dsimp only [toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
  rw [hp, hret]
  dsimp only
  have hbind₁ :
      Expr.callWrap [b_p] retBlock sz
        (.seq (.store (.val (.val [.ptr ⟨retBlock, 0⟩])) (.load (.val (.val [.ptr ⟨b_p, 0⟩])) sz))
          (.val (.eff .ret))) =
      (EctxItem.callWrap [b_p] retBlock sz).fillItem
        (.seq (.store (.val (.val [.ptr ⟨retBlock, 0⟩])) (.load (.val (.val [.ptr ⟨b_p, 0⟩])) sz))
          (.val (.eff .ret))) := rfl
  rw [hbind₁]
  iapply (wp_bind_fillItem (.callWrap [b_p] retBlock sz))
  iapply _root_.Iris.twp.to_wp
  iapply twp_seq
  have hbind₂ :
      Expr.store (.val (.val [.ptr ⟨retBlock, 0⟩])) (.load (.val (.val [.ptr ⟨b_p, 0⟩])) sz) =
      (EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
        (.load (.val (.val [.ptr ⟨b_p, 0⟩])) sz) := rfl
  rw [hbind₂]
  iapply (twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))))
  iapply (twp_load hlen hne) $$ Hbp_sl
  iintro Hbp_sl'
  dsimp only [EctxItem.fillItem]
  iapply (twp_store hne_bot hlen_eq) $$ Hret_sl
  iintro Hret_sl'
  iapply twp_val
  iapply (wp_callWrap_ret [(b_p, vs)] (localBlocks := [b_p]) (retSz := sz)
    (v_ret := vs) rfl hlen) $$ [Hbp_sz Hbp_sl'] Hret_sz Hret_sl' HΦ
  dsimp only [ownBlocks]
  iframe Hbp_sz Hbp_sl'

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
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (unsafeCellNewExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasPCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (unsafeCellNewExternOf τ name) := by
  intro instGS hm
  letI := instGS
  refine externFnBodySound_of_fnLean (ef := unsafeCellNewExternOf τ name)
    (fLean := unsafeCellNewFnOf τ name) hfind_sem rfl ?_
  intro instGS' γt E _ i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI := instGS'
  letI := PLGS.invGS (hlc := hlc) (GF := GF)
  dsimp only [unsafeCellNewExternOf, ExternFun.ofFnLean,
    unsafeCellNewSigOf, LLBC.FunSig.toSymbolicStub, EraseTuple, List.map, toSymbolicTy] at args hl_llbc hargs_eq htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; simpa [hi_fd, unsafeCellNewSigOf] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases hx : i.arg_pls with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_pls; cases hlen_pls
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_pls; cases hlen_pls
  have hlen_llbc : i.arg_llbcs.length = 1 := by simpa [unsafeCellNewSigOf] using hl_llbc
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases hx : i.arg_llbcs with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
  rw [hv_arg_llbc, hargs_eq] at htm hshr
  simp only [toDataTuple, List.zip_cons_cons, List.zip_nil_left,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
      have hplain_in : OwnPlainValTy (toSymbolicTy τ) v_arg_llbc (toDataVal (toSymbolicTy τ) args) :=
        tyMatchesLLBC_of_hasBorrows_false hnb htm₀
      rw [llbcShrLeaves_eq_nil_of_hasBorrows_false hnb] at hshr
      have hshr_nil : i.shrArgs = [] := by
        rcases hx : i.shrArgs with _ | ⟨_, _⟩
        · rfl
        · rw [hx] at hshr; cases hshr
      rw [hvs_in, hv_arg_llbc, hshr_nil]
      dsimp only [unsafeCellNewExternOf, unsafeCellNewPLDeclOf, ExternFun.ofFnLean,
        List.replicate, List.map_nil]
      iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
        %hframe Hret_sz Hret_sl Hblocks
      rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
      obtain ⟨b_x, rfl⟩ : ∃ b_x, paramBlocks = [b_x] := by
        rcases hx : paramBlocks with _ | ⟨b, _ | _⟩
        · rw [hx] at hlen_pb; cases hlen_pb
        · exact ⟨b, rfl⟩
        · rw [hx] at hlen_pb; cases hlen_pb
      have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
      subst hlb_nil
      have hx_env : calleeEnv "x" = some b_x := by simpa [PL.lookupVarBlock] using henv "x"
      have hret_env : calleeEnv "ret" = some retBlock := by simpa [PL.lookupVarBlock] using henv "ret"
      have hzip_args : [vs_in].zip [v_arg_llbc] = [(vs_in, v_arg_llbc)] := rfl
      irevert Hargs; rw [hzip_args]; iintro Hargs
      icases BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_in⟩, _⟩
      have hblocks_eq : ([b_x].zip [vs_in] ++
          [].zip (List.map (fun p : PL.Var × Nat => List.replicate p.snd PL.Cell.bot) [])) =
          [(b_x, vs_in)] := rfl
      irevert Hblocks; rw [hblocks_eq, List.append_nil]; iintro Hblocks
      have hplain_llbc : LLBC.OwnPlainValTyLLBC τ v_arg_llbc
          (toDataVal (toSymbolicTy τ) (args : eraseTy (toSymbolicTy τ))) := by
        simpa [toLLBCTy_toSymbolicTy] using (OwnPlainValTy.to_llbc.mp hplain_in)
      iapply LLBC.Iris.fupd_lwp
      have hconcr_len :
          LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in ⊢
            ⌜vs_in.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in := by
        iintro H
        unfold LLBC.Iris.ownVal
        icases H with ⟨Hconcr, Hno⟩
        icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen
        have hvsz : v_arg_llbc.sizeof = τ.sizeof := by
          have h1 := hplain_in.sizeof_eq
          rwa [toSymbolicTy_sizeof_eq] at h1
        isplitl []
        · ipureintro; rw [hlen, hvsz]
        · iframe Hconcr Hno
      icases hconcr_len $$ Hown_in with ⟨%hlen_vs, Hown_in⟩
      imod (LLBC.Iris.pcell_alloc (GF := GF) vs_in) with ⟨%cid, Hauth, Hfrag, Hpark⟩
      irevert Hwp
      dsimp only [unsafeCellNewFnOf, unsafeCellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
      rw [wpWith_cast]
      rotate_left
      · simp [EraseReturn]
      dsimp only [unsafeCellNewCore, SpecE.call]
      iintro Hwp
      icases (wpWith_pcell_unpack hm
          { domain := "pcell", op := "new", args := [toDataVal (toSymbolicTy τ) args],
            extra := some (1, .bot τ), ret := .data .cellId } rfl _
          { Idx := Unit, Pre := fun _ => iprop(emp),
            Post := fun _ cid => iprop(∃ v_llbc : LLBC.Val,
              ⌜LLBC.OwnPlainValTyLLBC τ v_llbc (toDataVal (toSymbolicTy τ) args)⌝ ∗
              LLBC.Iris.UnsafeCellPerm γt cid v_llbc) } rfl) $$ Hwp with
        >⟨%_, _, Hpost⟩
      ispecialize Hpost $$ %cid [Hfrag Hown_in]
      · iexists v_arg_llbc
        isplitl []
        · ipureintro; exact hplain_llbc
        · unfold LLBC.Iris.UnsafeCellPerm
          iexists vs_in; iframe Hfrag Hown_in
      imod Hpost with HΨ
      imodintro
      let instMSpecs : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
      letI := instMSpecs
      iapply LLBC.Iris.lwp_of_wp
      iapply (wp_copy_slice_pl_body (st := st) (E := E) (sz := τ.sizeof) (vs := vs_in)
        (Φ := @funSpecPost hlc γt E GF _ SpecE _ lp.toSymbolicProg i)
        τ.sizeof_pos hlen_vs hx_env hret_env) $$ Hret_sz Hret_sl Hblocks
      iintro !>
      unfold funSpecPost
      rw [hi_fd, hv_arg_llbc, hshr_nil]
      simp only [unsafeCellNewExternOf, ExternFun.ofFnLean,
        unsafeCellNewSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasMutSignature,
        toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, List.any, List.map, Bool.or_false,
        hasMutBorrows_eq_false_of_hasBorrows_false hnb, Bool.false_eq_true, ↓reduceIte]
      have hplain_ret : OwnPlainValTy (.unsafeCell (toSymbolicTy τ))
          (.unsafeCell τ cid vs_in) (.cellId cid) := by
        simpa [toLLBCTy_toSymbolicTy] using
          (OwnPlainValTy.unsafeCell (τ := toSymbolicTy τ) (cid := cid) (vs := vs_in)
            (by simpa [toSymbolicTy_sizeof_eq] using hlen_vs))
      have hlen_sym : vs_in.length = (toSymbolicTy τ).sizeof := by
        rw [toSymbolicTy_sizeof_eq]; exact hlen_vs
      have hsz_sym : (LLBC.Val.unsafeCell τ cid vs_in).sizeof = (toSymbolicTy τ).unsafeCell.sizeof := by
        simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof]
      iexists (.unsafeCell τ cid vs_in), (.cellId cid), [], []
      isplitl []
      · ipureintro
        dsimp only [llbcShrLeaves]
        refine ⟨hlen_sym, rfl, rfl, hsz_sym, .plain hnb hplain_ret, rfl, .nil⟩
      isplitl [Hauth Hpark]
      · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
        isplitl []
        · ipureintro; exact ⟨rfl, hlen_vs⟩
        · isplitl []; · ipureintro; exact hlen_vs
          iframe Hauth
          iexists 1; iexact Hpark
      isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
      isplitl [HΨ]
      · imodintro
        have hwrap := wrapReturnData_eq_of_noRegions (unsafeCellNewSigOf τ name).toSymbolicStub rfl cid
        dsimp only [unsafeCellNewSigOf, LLBC.FunSig.toSymbolicStub, List.map, toSymbolicTy,
          toDataVal] at hwrap
        irevert HΨ
        rw [hwrap]
        iintro $
      · dsimp only [List.zip, List.zipWith_nil_left]
        iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! ### 5.2 `unsafe_cell_into_inner` Soundness -/

theorem unsafeCellIntoInner_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (unsafeCellIntoInnerExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasPCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (unsafeCellIntoInnerExternOf τ name) := by
  intro instGS hm
  letI := instGS
  refine externFnBodySound_of_fnLean (ef := unsafeCellIntoInnerExternOf τ name)
    (fLean := unsafeCellIntoInnerFnOf τ name) hfind_sem rfl ?_
  intro instGS' γt E _ i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI := instGS'
  letI := PLGS.invGS (hlc := hlc) (GF := GF)
  dsimp only [unsafeCellIntoInnerExternOf, ExternFun.ofFnLean,
    unsafeCellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, EraseTuple, List.map, toSymbolicTy] at args hl_llbc hargs_eq htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; simpa [hi_fd, unsafeCellIntoInnerSigOf] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases hx : i.arg_pls with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_pls; cases hlen_pls
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_pls; cases hlen_pls
  have hlen_llbc : i.arg_llbcs.length = 1 := by simpa [unsafeCellIntoInnerSigOf] using hl_llbc
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases hx : i.arg_llbcs with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
  rw [hv_arg_llbc, hargs_eq] at htm hshr
  dsimp only [toDataTuple, toDataVal, List.map, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    cases htm₀ with
    | plain _ hplain_in =>
      cases hplain_in with
      | @unsafeCell _ cid_u vs_u hlen_u =>
        have hshr_nil : i.shrArgs = [] := by
          rcases hx : i.shrArgs with _ | ⟨_, _⟩
          · rfl
          · rw [hx] at hshr; cases hshr
        rw [hvs_in, hv_arg_llbc, hshr_nil]
        dsimp only [unsafeCellIntoInnerExternOf, unsafeCellIntoInnerPLDeclOf, ExternFun.ofFnLean,
          List.replicate, List.map_nil]
        iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
          %hframe Hret_sz Hret_sl Hblocks
        rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
        obtain ⟨b_u, rfl⟩ : ∃ b_u, paramBlocks = [b_u] := by
          rcases hx : paramBlocks with _ | ⟨b, _ | _⟩
          · rw [hx] at hlen_pb; cases hlen_pb
          · exact ⟨b, rfl⟩
          · rw [hx] at hlen_pb; cases hlen_pb
        have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
        subst hlb_nil
        have hu_env : calleeEnv "u" = some b_u := by simpa [PL.lookupVarBlock] using henv "u"
        have hret_env : calleeEnv "ret" = some retBlock := by simpa [PL.lookupVarBlock] using henv "ret"
        have hzip_args : [vs_in].zip [Val.unsafeCell (toLLBCTy (toSymbolicTy τ)) args vs_u] =
            [(vs_in, Val.unsafeCell (toLLBCTy (toSymbolicTy τ)) args vs_u)] := rfl
        irevert Hargs; rw [hzip_args]; iintro Hargs
        icases BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_in⟩, _⟩
        have hconcr_eq : LLBC.Iris.ownVal (GF := GF) γt
            (Val.unsafeCell (toLLBCTy (toSymbolicTy τ)) args vs_u) vs_in ⊢
            ⌜vs_in = vs_u ∧ vs_u.length = τ.sizeof⌝ ∗
              LLBC.Iris.pcellAuth (GF := GF) args (some vs_u) := by
          unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
          rw [toLLBCTy_toSymbolicTy]
          iintro ⟨⟨%hvs, %hlen⟩, ⟨_, Hauth, -⟩⟩
          iframe Hauth
          ipureintro; exact ⟨hvs, hlen⟩
        icases hconcr_eq $$ Hown_in with ⟨⟨%hvs_eq, %hlen_vs_u⟩, Hauth⟩
        subst vs_in
        have hblocks_eq : ([b_u].zip [vs_u] ++
            [].zip (List.map (fun p : PL.Var × Nat => List.replicate p.snd PL.Cell.bot) [])) =
            [(b_u, vs_u)] := rfl
        irevert Hblocks; rw [hblocks_eq, List.append_nil]; iintro Hblocks
        iapply LLBC.Iris.fupd_lwp
        irevert Hwp
        dsimp only [unsafeCellIntoInnerFnOf, unsafeCellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
        rw [wpWith_cast]
        rotate_left
        · simp [EraseReturn]
        dsimp only [unsafeCellIntoInnerCore, SpecE.call]
        rw [wpWith_bind_eq]
        iintro Hwp
        icases (wpWith_pcell_unpack hm
            { domain := "pcell", op := "into_inner", args := [.cellId args],
              extra := some (1, .bot τ), ret := .data (eraseTyData (toSymbolicTy τ)) } rfl _
            { Idx := PCellValIdx,
              Pre := fun idx => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
                  LLBC.OwnPlainValTyLLBC τ idx.v_llbc idx.dv⌝ ∗ LLBC.Iris.UnsafeCellPerm γt args idx.v_llbc),
              Post := fun idx res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = idx.dv⌝) } rfl) $$ Hwp with
          >⟨%idx, ⟨⟨_, %hplain_out⟩, Hperm⟩, Hpost⟩
        irevert Hperm
        unfold LLBC.Iris.UnsafeCellPerm
        iintro ⟨%vs_perm, Hfrag, Hown_out⟩
        icases LLBC.Iris.pcellAuth_frag_agree $$ Hauth Hfrag with %heq_opt
        injection heq_opt with heq_vs
        subst heq_vs
        have hplain_sym : OwnPlainValTy (toSymbolicTy τ) idx.v_llbc idx.dv := by
          apply OwnPlainValTy.to_llbc.mpr
          simpa [toLLBCTy_toSymbolicTy] using hplain_out
        obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
        ispecialize Hpost $$ %z_out [//]
        imod Hpost with Hcont
        irevert Hcont
        rw [wpWith_ret]
        iintro Hfupd_Ψ
        imod Hfupd_Ψ with HΨ
        imodintro
        let instMSpecs : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
        letI := instMSpecs
        iapply LLBC.Iris.lwp_of_wp
        iapply (wp_copy_slice_pl_body (st := st) (E := E) (sz := τ.sizeof) (vs := vs_u)
          (Φ := @funSpecPost hlc γt E GF _ SpecE _ lp.toSymbolicProg i)
          τ.sizeof_pos hlen_vs_u hu_env hret_env) $$ Hret_sz Hret_sl Hblocks
        iintro !>
        unfold funSpecPost
        rw [hi_fd, hv_arg_llbc, hshr_nil]
        simp only [unsafeCellIntoInnerExternOf, ExternFun.ofFnLean,
          unsafeCellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasMutSignature,
          toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, List.any, List.map, Bool.or_false,
          hasMutBorrows_eq_false_of_hasBorrows_false hnb, Bool.false_eq_true, ↓reduceIte]
        have hv_sz : idx.v_llbc.sizeof = τ.sizeof := by
          have h1 := hplain_sym.sizeof_eq
          rwa [toSymbolicTy_sizeof_eq] at h1
        have hlen_sym : vs_u.length = (toSymbolicTy τ).sizeof := by
          rw [toSymbolicTy_sizeof_eq]; exact hlen_vs_u
        iexists idx.v_llbc, idx.dv, [], []
        isplitl []
        · ipureintro
          rw [llbcShrLeaves_eq_nil_of_hasBorrows_false hnb]
          refine ⟨hlen_sym, hplain_sym.to_ownPlainVal.isLLBC,
            hplain_sym.to_ownPlainVal.hasOuterLoan_false, hplain_sym.sizeof_eq,
            .plain hnb hplain_sym, rfl, .nil⟩
        isplitl [Hown_out]; · iexact Hown_out
        isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
        isplitl [HΨ]
        · imodintro
          have hwrap := wrapReturnData_eq_of_noRegions
            (unsafeCellIntoInnerSigOf τ name).toSymbolicStub rfl (dataToEraseTy (toSymbolicTy τ) z_out)
          dsimp only [unsafeCellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, List.map,
            toSymbolicTy] at hwrap
          rw [toDataVal_dataToEraseTy, hz_out] at hwrap
          irevert HΨ
          rw [hwrap]
          iintro $
        · dsimp only [List.zip, List.zipWith_nil_left]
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
    letI := PLGS.invGS (hlc := hlc) (GF := GF);
    letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt };
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      LLBC.Iris.pcellAuth cid (some vs_u) -∗
      LLBC.Iris.pcellFrag cid (some vs_u) -∗
      (∃ q_idle, LLBC.Iris.pcellPark cid 1 q_idle) -∗
      ConcreteAbsInterpG γt E [(ℓ_pl, toSymbolicTy τ)]
        [(ℓ_pl, LLBCSharp.Ty.unsafeCell (toSymbolicTy τ))] [] [] v_back Bool.true := by
  letI := PLGS.invGS (hlc := hlc) (GF := GF)
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  iintro #Haddr Hauth Hfrag Hpark
  dsimp only [ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw'; imodintro; iexact Hraw'
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp Hloans_in Hraw
  rcases loanHVs with _ | ⟨hv_loan, _ | _⟩
  · cases hlen_l
  rotate_left
  · cases hlen_l
  irevert Hloans_in
  dsimp only [absMutLoanInputs, List.zip, List.map, id_eq]
  iintro Hloans_in
  icases Hloans_in with ⟨⟨%v_out_llbc, Hmut_in, %hpty_loan⟩, _⟩
  irevert Hmut_in
  unfold LLBC.Iris.mutLoanTok
  iintro ⟨%a_out, #Haddr_out, Hcells_out⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr_out with %ha_eq
  subst ha_eq
  have hv_loan_out : v_out_llbc.hasOuterLoan = Bool.false := hpty_loan.to_ownPlainVal.hasOuterLoan_false
  icases (LLBC.Iris.ownValCells_iff_ownVal hv_loan_out).mp $$ Hcells_out with
    ⟨%vs_out, Hsl_out, Hown_out⟩
  have hconcr_len :
      LLBC.Iris.ownVal (GF := GF) γt v_out_llbc vs_out ⊢
        ⌜vs_out.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_out_llbc vs_out := by
    iintro H
    unfold LLBC.Iris.ownVal
    icases H with ⟨Hconcr, Hno⟩
    icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen
    have h1 := hpty_loan.sizeof_eq
    rw [toSymbolicTy_sizeof_eq] at h1
    isplitl []
    · ipureintro; rw [hlen, h1]
    · iframe Hconcr Hno
  icases hconcr_len $$ Hown_out with ⟨%hlen_vs_out, Hown_out⟩
  obtain ⟨x_loan, hx_loan⟩ := exists_of_dataValHasTy hpty_loan.valHasType
  rw [← hx_loan]
  irevert Hwp
  dsimp only [wpMWith]
  rw [hv_eq x_loan]
  dsimp only [unsafeCellGetMutBackFnOf, SpecE.call]
  rw [ITree.bind_assoc, wpWith_bind_eq]
  iintro Hwp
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
    rw [hx_loan]
    rwa [toLLBCTy_toSymbolicTy] at h
  ispecialize Hpost $$ %() [Hfrag' Hown_out]
  · iexists v_out_llbc
    isplitl []
    · ipureintro; exact hplain_llbc
    · unfold LLBC.Iris.UnsafeCellPerm
      iexists vs_out; iframe Hfrag' Hown_out
  imod Hpost with Hcont
  irevert Hcont
  rw [wpWith_bind_eq, wpWith_ret]
  iintro Hfupd_Ψ
  imod Hfupd_Ψ with HΨ
  irevert HΨ
  rw [wpWith_ret]
  iintro Hfupd_Ψ2
  imod Hfupd_Ψ2 with HΨ
  imodintro
  iexists [.cellId cid]
  isplitl []; · ipureintro; rfl
  iframe HΨ
  dsimp only [absMutBorrowOutputs, id_eq]
  isplitl [Hsl_out Hauth' Hpark]
  · isplitl [Hsl_out Hauth' Hpark]
    · iexists (.unsafeCell τ cid vs_out)
      have hplain_u : OwnPlainValTy (.unsafeCell (toSymbolicTy τ)) (.unsafeCell τ cid vs_out) (.cellId cid) := by
        simpa [toLLBCTy_toSymbolicTy] using
          (OwnPlainValTy.unsafeCell (τ := toSymbolicTy τ) (cid := cid) (vs := vs_out)
            (by simpa [toSymbolicTy_sizeof_eq] using hlen_vs_out))
      isplitl [Hsl_out Hauth' Hpark]
      · unfold LLBC.Iris.mutLoanTok
        iexists a; iframe Haddr
        iapply (LLBC.Iris.ownValCells_iff_ownVal (v := .unsafeCell τ cid vs_out) rfl).mpr
        iexists vs_out; iframe Hsl_out
        unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
        isplitl []
        · ipureintro; exact ⟨rfl, hlen_vs_out⟩
        · isplitl []; · ipureintro; exact hlen_vs_out
          iframe Hauth' Hpark
      · ipureintro; exact hplain_u
    · ipureintro; trivial
  · iexact Hraw

theorem unsafeCellGetMut_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (unsafeCellGetMutExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasPCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (unsafeCellGetMutExternOf τ hnb name) := by
  intro instGS hm
  letI := instGS
  refine externFnBodySound_of_fnLean (ef := unsafeCellGetMutExternOf τ hnb name)
    (fLean := unsafeCellGetMutFnOf τ hnb name) hfind_sem rfl ?_
  intro instGS' γt E _ i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI := instGS'
  letI := PLGS.invGS (hlc := hlc) (GF := GF)
  have hm' : @HasPCellMagicSpecs hlc GF instGS' (PLGS.invGS (hlc := hlc) (GF := GF)) MSpecs :=
    hasPCellMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  dsimp only [unsafeCellGetMutExternOf, ExternFun.ofFnLean,
    unsafeCellGetMutSigOf, LLBC.FunSig.toSymbolicStub, EraseTuple, List.map, toSymbolicTy] at args hl_llbc hargs_eq htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; simpa [hi_fd, unsafeCellGetMutSigOf] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases hx : i.arg_pls with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_pls; cases hlen_pls
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_pls; cases hlen_pls
  have hlen_llbc : i.arg_llbcs.length = 1 := by simpa [unsafeCellGetMutSigOf] using hl_llbc
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases hx : i.arg_llbcs with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
  rw [hv_arg_llbc, hargs_eq] at htm hshr
  dsimp only [toDataTuple, toDataVal, List.map, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    cases htm₀ with
    | plain hnb_ref _ => cases hnb_ref
    | @«mut» _ _ ℓ_pl v_in_llbc _ _ hplain_in =>
      cases hplain_in with
      | @unsafeCell _ cid_u vs_u hlen_u =>
        have hshr_nil : i.shrArgs = [] := by
          rcases hx : i.shrArgs with _ | ⟨_, _⟩
          · rfl
          · rw [hx] at hshr; cases hshr
        let cid : LLBC.CellId := args
        rw [hvs_in, hv_arg_llbc, hshr_nil]
        dsimp only [unsafeCellGetMutExternOf, unsafeCellGetMutPLDeclOf, ExternFun.ofFnLean,
          List.replicate, List.map_nil]
        iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
          %hframe Hret_sz Hret_sl Hblocks
        rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
        obtain ⟨b_u, rfl⟩ : ∃ b_u, paramBlocks = [b_u] := by
          rcases hx : paramBlocks with _ | ⟨b, _ | _⟩
          · rw [hx] at hlen_pb; cases hlen_pb
          · exact ⟨b, rfl⟩
          · rw [hx] at hlen_pb; cases hlen_pb
        have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
        subst hlb_nil
        have hu_env : calleeEnv "u" = some b_u := by simpa [PL.lookupVarBlock] using henv "u"
        have hret_env : calleeEnv "ret" = some retBlock := by simpa [PL.lookupVarBlock] using henv "ret"
        have hzip_args : [vs_in].zip [Val.borrowMut ℓ_pl (.unsafeCell (toLLBCTy (toSymbolicTy τ)) cid vs_u)] =
            [(vs_in, Val.borrowMut ℓ_pl (.unsafeCell (toLLBCTy (toSymbolicTy τ)) cid vs_u))] := rfl
        irevert Hargs; rw [hzip_args]; iintro Hargs
        icases BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown0⟩, _⟩
        irevert Hown0
        unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
        iintro ⟨⟨%a, #Haddr, %hvs_eq⟩, ⟨%a', #Haddr', Hcell⟩⟩
        subst hvs_eq
        icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr' with %ha_eq
        subst ha_eq
        irevert Hcell; rw [toLLBCTy_toSymbolicTy]; iintro Hcell
        icases (LLBC.Iris.ownValCells_iff_ownVal rfl).mp $$ Hcell with ⟨%vs_c, Hsl_a, Hown_c⟩
        have hunpack_u :
            LLBC.Iris.ownVal (GF := GF) γt (.unsafeCell τ cid vs_u) vs_c ⊢
              ⌜vs_c = vs_u ∧ vs_u.length = τ.sizeof⌝ ∗
                LLBC.Iris.pcellAuth (GF := GF) cid (some vs_u) ∗
                (∃ q_idle, LLBC.Iris.pcellPark (GF := GF) cid 1 q_idle) := by
          unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
          iintro ⟨⟨%h1, %h2⟩, ⟨_, Hauth, Hpark⟩⟩
          iframe Hauth Hpark
          ipureintro; exact ⟨h1, h2⟩
        icases hunpack_u $$ Hown_c with ⟨⟨%hvs_c_eq, %hlen_u'⟩, Hauth, Hpark⟩
        subst hvs_c_eq
        have hblocks_eq : ([b_u].zip [[PL.Cell.ptr a]] ++
            [].zip (List.map (fun p : PL.Var × Nat => List.replicate p.snd PL.Cell.bot) [])) =
            [(b_u, [PL.Cell.ptr a])] := rfl
        irevert Hblocks; rw [hblocks_eq, List.append_nil]; iintro Hblocks
        iapply LLBC.Iris.fupd_lwp
        irevert Hwp
        dsimp only [unsafeCellGetMutFnOf, unsafeCellGetMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
        rw [wpWith_cast]
        rotate_left
        · change _ = EraseReturn SpecE (unsafeCellGetMutSigOf τ name).toSymbolicStub
          rw [EraseReturn, getMutSig_hasMut τ name]
          change _ = (eraseTy (toSymbolicTy τ) ×
            EraseBackClosure SpecE
              (Ty.mutBorrowDataTysAt 0 (unsafeCellGetMutSigOf τ name).toSymbolicStub.retTy)
              (List.flatMap (Ty.mutBorrowDataTysAt 0)
                ((unsafeCellGetMutSigOf τ name).toSymbolicStub.params.map Prod.snd)))
          rw [getMutBackInTys_eq hnb name, getMutBackOutTys_eq hnb name]
        dsimp only [unsafeCellGetMutCore, SpecE.call]
        rw [wpWith_bind_eq]
        iintro Hwp
        icases (wpWith_pcell_unpack hm'
            { domain := "pcell", op := "get_mut_fwd", args := [.cellId args],
              extra := some (1, .bot τ), ret := .data (eraseTyData (toSymbolicTy τ)) } rfl _
            { Idx := PCellValIdx,
              Pre := fun idx => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
                  LLBC.OwnPlainValTyLLBC τ idx.v_llbc idx.dv⌝ ∗ LLBC.Iris.UnsafeCellPerm γt args idx.v_llbc),
              Post := fun idx res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = idx.dv⌝) } rfl) $$ Hwp with
          >⟨%idx, ⟨⟨_, %hplain_out⟩, Hperm⟩, Hpost⟩
        irevert Hperm
        unfold LLBC.Iris.UnsafeCellPerm
        iintro ⟨%vs_perm, Hfrag, Hown_out⟩
        icases LLBC.Iris.pcellAuth_frag_agree $$ Hauth Hfrag with %heq_opt
        injection heq_opt with heq_vs
        subst heq_vs
        have hplain_sym : OwnPlainValTy (toSymbolicTy τ) idx.v_llbc idx.dv := by
          apply OwnPlainValTy.to_llbc.mpr
          simpa [toLLBCTy_toSymbolicTy] using hplain_out
        obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
        ispecialize Hpost $$ %z_out [//]
        imod Hpost with Hcont
        irevert Hcont
        rw [wpWith_ret]
        iintro Hfupd_Ψ
        imod Hfupd_Ψ with HΨ
        imodintro
        let instMSpecs : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
        letI := instMSpecs
        iapply LLBC.Iris.lwp_of_wp
        iapply (wp_copy_ptr_pl_body (st := st) (E := E) (a := a)
          (Φ := @funSpecPost hlc γt E GF _ SpecE _ lp.toSymbolicProg i)
          hu_env hret_env) $$ Hret_sz Hret_sl Hblocks
        iintro !>
        unfold funSpecPost
        rw [hi_fd, hv_arg_llbc, hshr_nil]
        irevert HΨ
        have hmut_t := getMutSig_hasMut τ name
        simp only [unsafeCellGetMutExternOf, ExternFun.ofFnLean]
        iintro HΨ
        iexists (.borrowMut ℓ_pl idx.v_llbc), idx.dv,
          [wrapBackClosure [eraseTyData (toSymbolicTy τ)] [DataTy.cellId]
            (fun y => unsafeCellGetMutBackFnOf τ cid y)], []
        isplitl []
        · ipureintro
          refine ⟨rfl, hplain_sym.to_ownPlainVal.isLLBC, rfl, rfl, .«mut» hnb hplain_sym, rfl, .nil⟩
        isplitl [Hsl_a Hown_out]
        · iapply (ownVal_borrowMut γt ℓ_pl a idx.v_llbc) $$ Haddr
          iapply (LLBC.Iris.ownValCells_iff_ownVal hplain_sym.to_ownPlainVal.hasOuterLoan_false).mpr
          iexists vs_c; iframe Hsl_a Hown_out
        isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
        isplitl [HΨ]
        · imodintro
          have hwrap := wrapReturnData_oneRegion (unsafeCellGetMutSigOf τ name).toSymbolicStub
            (ρ := 0) hmut_t rfl (getMutBackInTys_eq hnb name) (getMutBackOutTys_eq hnb name)
            (dataToEraseTy (toSymbolicTy τ) z_out) (fun y => unsafeCellGetMutBackFnOf τ cid y)
          dsimp only [unsafeCellGetMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
          rw [toDataVal_dataToEraseTy, hz_out] at hwrap
          irevert HΨ
          rw [hwrap]
          simp only [unsafeCellGetMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
            FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows, List.any, List.map,
            Bool.or_false, Bool.or_true, ↓reduceIte]
          iintro $
        simp only [unsafeCellGetMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows, List.any, List.map,
          Bool.or_false, Bool.or_true, Bool.not_false,
          List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, ↓reduceIte]
        isplitr []
        · dsimp only [llbcLoansAt, shrTokAt, List.flatMap, List.flatten, List.zip,
            List.zip_cons_cons, List.zip_nil_left, List.filter, List.map, Bool.not_false]
          simp only [beq_self_eq_true, ↓reduceIte]
          dsimp only [List.append]
          iapply (getMutBack_concreteAbsInterpG hm' γt τ ℓ_pl a cid vs_c
            (wrapBackClosure [eraseTyData (toSymbolicTy τ)] [DataTy.cellId]
              (fun y => unsafeCellGetMutBackFnOf τ cid y))
            (fun y => by
              rw [show [toDataValD (eraseTyData (toSymbolicTy τ)) y] =
                    toDataTupleD [eraseTyData (toSymbolicTy τ)] y from rfl,
                  wrapBackClosure_toDataTupleD]
              rfl)) $$
            Haddr Hauth Hfrag Hpark
        · iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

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
    letI := PLGS.invGS (hlc := hlc) (GF := GF);
    letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt };
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      ConcreteAbsInterpG γt E [(ℓ_pl, LLBCSharp.Ty.unsafeCell (toSymbolicTy τ))]
        [(ℓ_pl, toSymbolicTy τ)] [] [] v_back Bool.true := by
  letI := PLGS.invGS (hlc := hlc) (GF := GF)
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  iintro #Haddr
  dsimp only [ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw'; imodintro; iexact Hraw'
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp Hloans_in Hraw
  rcases loanHVs with _ | ⟨hv_loan, _ | _⟩
  · cases hlen_l
  rotate_left
  · cases hlen_l
  irevert Hloans_in
  dsimp only [absMutLoanInputs, List.zip, List.map, id_eq]
  iintro Hloans_in
  icases Hloans_in with ⟨⟨%v_out_llbc, Hmut_in, %hpty_loan⟩, _⟩
  cases hpty_loan with
  | @unsafeCell _ cid_out vs_out hlen_out =>
    irevert Hmut_in
    rw [toLLBCTy_toSymbolicTy]
    unfold LLBC.Iris.mutLoanTok
    iintro ⟨%a_out, #Haddr_out, Hcells_out⟩
    icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr_out with %ha_eq
    subst ha_eq
    icases (LLBC.Iris.ownValCells_iff_ownVal rfl).mp $$ Hcells_out with
      ⟨%vs_c, Hsl_out, Hown_out⟩
    have hunpack_u :
        LLBC.Iris.ownVal (GF := GF) γt (.unsafeCell τ cid_out vs_out) vs_c ⊢
          ⌜vs_c = vs_out ∧ vs_out.length = τ.sizeof⌝ ∗
            LLBC.Iris.pcellAuth (GF := GF) cid_out (some vs_out) := by
      unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      iintro ⟨⟨%h1, %h2⟩, ⟨_, Hauth, -⟩⟩
      iframe Hauth
      ipureintro; exact ⟨h1, h2⟩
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
    irevert Hperm
    unfold LLBC.Iris.UnsafeCellPerm
    iintro ⟨%vs_perm, Hfrag, Hown_final⟩
    icases LLBC.Iris.pcellAuth_frag_agree $$ Hauth_out Hfrag with %heq_opt
    injection heq_opt with heq_vs
    subst heq_vs
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) idx.v_llbc idx.dv := by
      apply OwnPlainValTy.to_llbc.mpr
      simpa [toLLBCTy_toSymbolicTy] using hplain_out
    obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ispecialize Hpost $$ %z_out [//]
    imod Hpost with Hcont
    irevert Hcont
    rw [wpWith_ret]
    iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    imodintro
    iexists [idx.dv]
    isplitl []; · ipureintro; rfl
    irevert HΨ; rw [hz_out]; iintro HΨ
    iframe HΨ
    dsimp only [absMutBorrowOutputs, id_eq]
    isplitl [Hsl_out Hown_final]
    · isplitl [Hsl_out Hown_final]
      · iexists idx.v_llbc
        isplitl [Hsl_out Hown_final]
        · unfold LLBC.Iris.mutLoanTok
          iexists a; iframe Haddr
          iapply (LLBC.Iris.ownValCells_iff_ownVal hplain_sym.to_ownPlainVal.hasOuterLoan_false).mpr
          iexists vs_c; iframe Hsl_out Hown_final
        · ipureintro; exact hplain_sym
      · ipureintro; trivial
    · iexact Hraw

theorem unsafeCellFromMut_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (unsafeCellFromMutExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasPCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (unsafeCellFromMutExternOf τ hnb name) := by
  intro instGS hm
  letI := instGS
  refine externFnBodySound_of_fnLean (ef := unsafeCellFromMutExternOf τ hnb name)
    (fLean := unsafeCellFromMutFnOf τ hnb name) hfind_sem rfl ?_
  intro instGS' γt E _ i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI := instGS'
  letI := PLGS.invGS (hlc := hlc) (GF := GF)
  have hm' : @HasPCellMagicSpecs hlc GF instGS' (PLGS.invGS (hlc := hlc) (GF := GF)) MSpecs :=
    hasPCellMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  dsimp only [unsafeCellFromMutExternOf, ExternFun.ofFnLean,
    unsafeCellFromMutSigOf, LLBC.FunSig.toSymbolicStub, EraseTuple, List.map, toSymbolicTy] at args hl_llbc hargs_eq htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; simpa [hi_fd, unsafeCellFromMutSigOf] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases hx : i.arg_pls with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_pls; cases hlen_pls
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_pls; cases hlen_pls
  have hlen_llbc : i.arg_llbcs.length = 1 := by simpa [unsafeCellFromMutSigOf] using hl_llbc
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases hx : i.arg_llbcs with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
  rw [hv_arg_llbc, hargs_eq] at htm hshr
  simp only [toDataTuple, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil, llbcShrLeaves] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    cases htm₀ with
    | plain hnb_ref _ => cases hnb_ref
    | @«mut» _ _ ℓ_pl v_in_llbc _ _ hplain_in =>
      have hshr_nil : i.shrArgs = [] := by
        rcases hx : i.shrArgs with _ | ⟨_, _⟩
        · rfl
        · rw [hx] at hshr; cases hshr
      rw [hvs_in, hv_arg_llbc, hshr_nil]
      dsimp only [unsafeCellFromMutExternOf, unsafeCellFromMutPLDeclOf, ExternFun.ofFnLean,
        List.replicate, List.map_nil]
      iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
        %hframe Hret_sz Hret_sl Hblocks
      rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
      obtain ⟨b_x, rfl⟩ : ∃ b_x, paramBlocks = [b_x] := by
        rcases hx : paramBlocks with _ | ⟨b, _ | _⟩
        · rw [hx] at hlen_pb; cases hlen_pb
        · exact ⟨b, rfl⟩
        · rw [hx] at hlen_pb; cases hlen_pb
      have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
      subst hlb_nil
      have hx_env : calleeEnv "x" = some b_x := by simpa [PL.lookupVarBlock] using henv "x"
      have hret_env : calleeEnv "ret" = some retBlock := by simpa [PL.lookupVarBlock] using henv "ret"
      have hzip_args : [vs_in].zip [Val.borrowMut ℓ_pl v_in_llbc] =
          [(vs_in, Val.borrowMut ℓ_pl v_in_llbc)] := rfl
      irevert Hargs; rw [hzip_args]; iintro Hargs
      icases BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown0⟩, _⟩
      irevert Hown0
      unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      iintro ⟨⟨%a, #Haddr, %hvs_eq⟩, ⟨%a', #Haddr', Hcell⟩⟩
      subst hvs_eq
      icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr' with %ha_eq
      subst ha_eq
      icases (LLBC.Iris.ownValCells_iff_ownVal hplain_in.to_ownPlainVal.hasOuterLoan_false).mp $$
        Hcell with ⟨%vs_x, Hsl_a, Hown_x⟩
      have hconcr_len :
          LLBC.Iris.ownVal (GF := GF) γt v_in_llbc vs_x ⊢
            ⌜vs_x.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_in_llbc vs_x := by
        iintro H
        unfold LLBC.Iris.ownVal
        icases H with ⟨Hconcr, Hno⟩
        icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen
        have hvsz : v_in_llbc.sizeof = τ.sizeof := by
          have hlen_p := hplain_in.sizeof_eq
          rwa [toSymbolicTy_sizeof_eq] at hlen_p
        isplitl []
        · ipureintro; rw [hlen, hvsz]
        · iframe Hconcr Hno
      icases hconcr_len $$ Hown_x with ⟨%hlen_vs_x, Hown_x⟩
      have hplain_llbc : LLBC.OwnPlainValTyLLBC τ v_in_llbc
          (toDataVal (toSymbolicTy τ) (args : eraseTy (toSymbolicTy τ))) := by
        have h := OwnPlainValTy.to_llbc.mp hplain_in
        rwa [toLLBCTy_toSymbolicTy] at h
      have hblocks_eq : ([b_x].zip [[PL.Cell.ptr a]] ++
          [].zip (List.map (fun p : PL.Var × Nat => List.replicate p.snd PL.Cell.bot) [])) =
          [(b_x, [PL.Cell.ptr a])] := rfl
      irevert Hblocks; rw [hblocks_eq, List.append_nil]; iintro Hblocks
      iapply LLBC.Iris.fupd_lwp
      imod (LLBC.Iris.pcell_alloc (GF := GF) vs_x) with ⟨%cid, Hauth, Hfrag, Hpark⟩
      irevert Hwp
      dsimp only [unsafeCellFromMutFnOf, unsafeCellFromMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
      rw [wpWith_cast]
      rotate_left
      · change _ = EraseReturn SpecE (unsafeCellFromMutSigOf τ name).toSymbolicStub
        rw [EraseReturn, fromMutSig_hasMut τ name]
        change _ = (LLBC.CellId ×
          EraseBackClosure SpecE
            (Ty.mutBorrowDataTysAt 0 (unsafeCellFromMutSigOf τ name).toSymbolicStub.retTy)
            (List.flatMap (Ty.mutBorrowDataTysAt 0)
              ((unsafeCellFromMutSigOf τ name).toSymbolicStub.params.map Prod.snd)))
        rw [fromMutBackInTys_eq hnb name, fromMutBackOutTys_eq hnb name]
      dsimp only [unsafeCellFromMutCore, SpecE.call]
      rw [wpWith_bind_eq]
      iintro Hwp
      icases (wpWith_pcell_unpack hm'
          { domain := "pcell", op := "from_mut_fwd",
            args := [toDataVal (toSymbolicTy τ) (args : eraseTy (toSymbolicTy τ))],
            extra := some (1, .bot τ), ret := .data .cellId } rfl _
          { Idx := Unit, Pre := fun _ => iprop(emp),
            Post := fun _ cid => iprop(∃ v_llbc : LLBC.Val,
              ⌜LLBC.OwnPlainValTyLLBC τ v_llbc
                  (toDataVal (toSymbolicTy τ) (args : eraseTy (toSymbolicTy τ)))⌝ ∗
              LLBC.Iris.UnsafeCellPerm γt cid v_llbc) } rfl) $$ Hwp with
        >⟨%_, _, Hpost⟩
      ispecialize Hpost $$ %cid [Hfrag Hown_x]
      · iexists v_in_llbc
        isplitl []
        · ipureintro; exact hplain_llbc
        · unfold LLBC.Iris.UnsafeCellPerm
          iexists vs_x; iframe Hfrag Hown_x
      imod Hpost with Hcont
      irevert Hcont
      rw [wpWith_ret]
      iintro Hfupd_Ψ
      imod Hfupd_Ψ with HΨ
      imodintro
      let instMSpecs : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
      letI := instMSpecs
      iapply LLBC.Iris.lwp_of_wp
      iapply (wp_copy_ptr_pl_body (st := st) (E := E) (a := a)
        (Φ := @funSpecPost hlc γt E GF _ SpecE _ lp.toSymbolicProg i)
        hx_env hret_env) $$ Hret_sz Hret_sl Hblocks
      iintro !>
      unfold funSpecPost
      rw [hi_fd, hv_arg_llbc, hshr_nil]
      irevert HΨ
      have hmut_t := fromMutSig_hasMut τ name
      simp only [unsafeCellFromMutExternOf, ExternFun.ofFnLean]
      iintro HΨ
      have hplain_u : OwnPlainValTy (.unsafeCell (toSymbolicTy τ))
          (.unsafeCell τ cid vs_x) (.cellId cid) := by
        simpa [toLLBCTy_toSymbolicTy] using
          (OwnPlainValTy.unsafeCell (τ := toSymbolicTy τ) (cid := cid) (vs := vs_x)
            (by simpa [toSymbolicTy_sizeof_eq] using hlen_vs_x))
      iexists (.borrowMut ℓ_pl (.unsafeCell τ cid vs_x)), (.cellId cid),
        [wrapBackClosure [.cellId] [eraseTyData (toSymbolicTy τ)]
          (fun cid_out => unsafeCellFromMutBackFnOf τ cid_out)], []
      isplitl []
      · ipureintro
        refine ⟨rfl, rfl, rfl, rfl, .«mut» hnb hplain_u, rfl, .nil⟩
      isplitl [Hsl_a Hauth Hpark]
      · iapply (ownVal_borrowMut γt ℓ_pl a (.unsafeCell τ cid vs_x)) $$ Haddr
        iapply (LLBC.Iris.ownValCells_iff_ownVal (v := .unsafeCell τ cid vs_x) rfl).mpr
        iexists vs_x; iframe Hsl_a
        unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
        isplitl []
        · ipureintro; exact ⟨rfl, hlen_vs_x⟩
        · isplitl []; · ipureintro; exact hlen_vs_x
          iframe Hauth
          iexists 1; iexact Hpark
      isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
      isplitl [HΨ]
      · imodintro
        have hwrap := wrapReturnData_oneRegion (unsafeCellFromMutSigOf τ name).toSymbolicStub
          (ρ := 0) hmut_t rfl (fromMutBackInTys_eq hnb name) (fromMutBackOutTys_eq hnb name)
          cid (fun cid_out => unsafeCellFromMutBackFnOf τ cid_out)
        dsimp only [unsafeCellFromMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
        irevert HΨ
        rw [hwrap]
        simp only [unsafeCellFromMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows, List.any, List.map,
          Bool.or_false, Bool.or_true, ↓reduceIte]
        iintro $
      simp only [unsafeCellFromMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows, List.any, List.map,
        Bool.or_false, Bool.or_true, Bool.not_false,
        List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, ↓reduceIte]
      isplitr []
      · dsimp only [llbcLoansAt, shrTokAt, List.flatMap, List.flatten, List.zip,
          List.zip_cons_cons, List.zip_nil_left, List.filter, List.map, Bool.not_false]
        simp only [beq_self_eq_true, ↓reduceIte]
        dsimp only [List.append]
        iapply (fromMutBack_concreteAbsInterpG hm' γt τ hnb ℓ_pl a
          (wrapBackClosure [.cellId] [eraseTyData (toSymbolicTy τ)]
            (fun cid_out => unsafeCellFromMutBackFnOf τ cid_out))
          (fun cid_out => by
            rw [show [.cellId cid_out] = toDataTupleD [.cellId] cid_out from rfl,
              wrapBackClosure_toDataTupleD]
            rfl)) $$ Haddr
      · iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! ### 5.5 `unsafe_cell_get` Soundness (`emitBack := true`) -/

private theorem getShrBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE} (hm : HasPCellMagicSpecs MSpecs)
    (γt : LLBC.ThreadId) (ℓ_pl : LLBC.Loan) (a : PL.Addr)
    (F : PosFrac) (q : _root_.Iris.Qp) (v_in_llbc : LLBC.Val)
    (v_back : BackClosure SpecE)
    (hv_eq : ∀ loanHVs, v_back loanHVs =
      ITree.bind (unsafeCellGetBackFnOf a q v_in_llbc) fun _ => .ret []) :
    letI := PLGS.invGS (hlc := hlc) (GF := GF);
    letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt };
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      ((ℓ_pl ↦shr[γt]{q} v_in_llbc) -∗ shrLoanTokFrac γt ℓ_pl F.toShrFrac v_in_llbc) -∗
      ConcreteAbsInterpG γt E [] [] [] [(ℓ_pl, F.toShrFrac, v_in_llbc)] v_back Bool.false := by
  letI := PLGS.invGS (hlc := hlc) (GF := GF)
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  iintro #Haddr Hrem
  dsimp only [ConcreteAbsInterpG]
  isplit
  · iintro %hpure; cases hpure
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp _ _
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
  subst hnil
  irevert Hwp
  dsimp only [wpMWith]
  rw [hv_eq []]
  dsimp only [unsafeCellGetBackFnOf, SpecE.call]
  rw [wpWith_bind_eq]
  iintro Hwp
  icases (wpWith_pcell_unpack hm
      { domain := "pcell", op := "release_shr", args := [.rawPtr a.blockId a.offset],
        extra := some (q, v_in_llbc), ret := .data .unit } rfl _
      { Idx := Unit, Pre := fun _ => LLBC.Iris.shrValCells γt q ⟨a.blockId, a.offset⟩ v_in_llbc,
        Post := fun _ _ => iprop(emp) } rfl) $$ Hwp with
    >⟨%_, Hshr_cells, Hpost⟩
  ispecialize Hpost $$ %() [//]
  imod Hpost with Hcont
  irevert Hcont
  rw [wpWith_ret]
  iintro Hfupd_Ψ
  imod Hfupd_Ψ with HΨ
  imodintro
  iexists []
  isplitl []; · ipureintro; rfl
  iframe HΨ
  dsimp only [absMutBorrowOutputs, rawShrTokBag, rawShrTok]
  isplitl []; · ipureintro; trivial
  isplitr []
  · iexists a
    iframe Haddr
    iapply Hrem
    unfold LLBC.Iris.shrLoanTok
    iexists a
    iframe Haddr Hshr_cells
  · ipureintro; trivial

theorem unsafeCellGet_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (unsafeCellGetExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasPCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (unsafeCellGetExternOf τ hnb name) := by
  intro instGS hm
  letI := instGS
  refine externFnBodySound_of_fnLean (ef := unsafeCellGetExternOf τ hnb name)
    (fLean := unsafeCellGetFnOf τ hnb name) hfind_sem rfl ?_
  intro instGS' γt E _ i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI := instGS'
  letI := PLGS.invGS (hlc := hlc) (GF := GF)
  have hm' : @HasPCellMagicSpecs hlc GF instGS' (PLGS.invGS (hlc := hlc) (GF := GF)) MSpecs :=
    hasPCellMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  dsimp only [unsafeCellGetExternOf, ExternFun.ofFnLean,
    unsafeCellGetSigOf, LLBC.FunSig.toSymbolicStub, EraseTuple, List.map, toSymbolicTy] at args hl_llbc hargs_eq htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; simpa [hi_fd, unsafeCellGetSigOf] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases hx : i.arg_pls with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_pls; cases hlen_pls
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_pls; cases hlen_pls
  have hlen_llbc : i.arg_llbcs.length = 1 := by simpa [unsafeCellGetSigOf] using hl_llbc
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases hx : i.arg_llbcs with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
  rw [hv_arg_llbc, hargs_eq] at htm hshr
  dsimp only [toDataTuple, toDataVal, List.map, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    llbcShrLeaves] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    cases htm₀ with
    | plain hnb_ref _ => cases hnb_ref
    | @shr _ _ ℓ_pl _ _ =>
      obtain ⟨x_shr, hx_shr⟩ : ∃ x_shr, i.shrArgs = [x_shr] := by
        rcases hx : i.shrArgs with _ | ⟨x, _ | _⟩
        · rw [hx] at hshr; cases hshr
        · exact ⟨x, rfl⟩
        · rw [hx] at hshr; cases hshr with | cons _ htail => cases htail
      rw [hx_shr] at hshr ⊢
      cases hshr with
      | cons hhead _ =>
        rcases x_shr with ⟨ρ_s, ℓ_s, F_in, v_in_llbc⟩
        dsimp only at hhead
        rcases hhead with ⟨rfl, hℓ_eq, hplain_in, _⟩
        subst ℓ_s
        cases hplain_in with
        | @unsafeCell _ cid_u γ_sh =>
          rw [hvs_in, hv_arg_llbc]
          dsimp only [unsafeCellGetExternOf, unsafeCellGetPLDeclOf, ExternFun.ofFnLean,
            List.replicate, List.map_nil]
          iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
            %hframe Hret_sz Hret_sl Hblocks
          rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
          obtain ⟨b_u, rfl⟩ : ∃ b_u, paramBlocks = [b_u] := by
            rcases hx : paramBlocks with _ | ⟨b, _ | _⟩
            · rw [hx] at hlen_pb; cases hlen_pb
            · exact ⟨b, rfl⟩
            · rw [hx] at hlen_pb; cases hlen_pb
          have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
          subst hlb_nil
          have hu_env : calleeEnv "u" = some b_u := by simpa [PL.lookupVarBlock] using henv "u"
          have hret_env : calleeEnv "ret" = some retBlock := by simpa [PL.lookupVarBlock] using henv "ret"
          have hzip_args : [vs_in].zip [Val.borrowShr ℓ_pl] = [(vs_in, Val.borrowShr ℓ_pl)] := rfl
          irevert Hargs; rw [hzip_args]; iintro Hargs
          icases BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown0⟩, _⟩
          irevert Hown0
          unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
          iintro ⟨⟨%a, #Haddr, %hvs_eq⟩, _⟩
          subst hvs_eq
          have hblocks_eq : ([b_u].zip [[PL.Cell.ptr a]] ++
              [].zip (List.map (fun p : PL.Var × Nat => List.replicate p.snd PL.Cell.bot) [])) =
              [(b_u, [PL.Cell.ptr a])] := rfl
          irevert Hblocks; rw [hblocks_eq, List.append_nil]; iintro Hblocks
          irevert Htoks
          dsimp only [rawShrTokBag, rawShrTok, List.map]
          iintro ⟨⟨%a_f, Hshr_f', _⟩, _⟩
          icases shrLoanTokFrac_extract_uniform γt ℓ_pl F_in
              (.unsafeCellShr (toLLBCTy (toSymbolicTy τ)) args γ_sh) $$ Hshr_f' with
            ⟨%q, Hshr_q, Hrem⟩
          irevert Hshr_q
          unfold LLBC.Iris.shrLoanTok
          iintro ⟨%a', #Haddr', Hshr_cells⟩
          icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr' with %ha_eq
          subst ha_eq
          irevert Hshr_cells
          rw [toLLBCTy_toSymbolicTy]
          iintro Hshr_cells
          iapply LLBC.Iris.fupd_lwp
          irevert Hwp
          dsimp only [unsafeCellGetFnOf, unsafeCellGetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
          rw [wpWith_cast]
          rotate_left
          · change _ = EraseReturn SpecE (unsafeCellGetSigOf τ name).toSymbolicStub
            rw [EraseReturn, getShrSig_hasMut τ name]
            change _ = (PL.Addr ×
              EraseBackClosure SpecE
                (Ty.mutBorrowDataTysAt 0 (unsafeCellGetSigOf τ name).toSymbolicStub.retTy)
                (List.flatMap (Ty.mutBorrowDataTysAt 0)
                  ((unsafeCellGetSigOf τ name).toSymbolicStub.params.map Prod.snd)))
            rw [getShrBackInTys_eq τ name, getShrBackOutTys_eq hnb name]
          dsimp only [unsafeCellGetCore, SpecE.call]
          rw [wpWith_bind_eq]
          iintro Hwp
          icases (wpWith_pcell_unpack hm'
              { domain := "pcell", op := "get_shr", args := [.cellId args],
                extra := some (1, .bot τ), ret := .shrAllocWitness } rfl _
              { Idx := Unit, Pre := fun _ => iprop(emp),
                Post := fun _ o => iprop(∃ γ_sh : _root_.Iris.GName,
                  ⌜o.2.2 = .unsafeCellShr τ args γ_sh⌝ ∗
                  LLBC.Iris.shrValCells γt o.2.1 o.1 o.2.2) } rfl) $$ Hwp with
            >⟨%_, _, Hpost⟩
          ispecialize Hpost $$ %(a, q, .unsafeCellShr τ args γ_sh) [Hshr_cells]
          · iexists γ_sh; iframe Hshr_cells; ipureintro; rfl
          imod Hpost with Hcont
          irevert Hcont
          rw [wpWith_ret]
          iintro Hfupd_Ψ
          imod Hfupd_Ψ with HΨ
          imodintro
          let instMSpecs : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
          letI := instMSpecs
          iapply LLBC.Iris.lwp_of_wp
          iapply (wp_copy_ptr_pl_body (st := st) (E := E) (a := a)
            (Φ := @funSpecPost hlc γt E GF _ SpecE _ lp.toSymbolicProg i)
            hu_env hret_env) $$ Hret_sz Hret_sl Hblocks
          iintro !>
          unfold funSpecPost
          rw [hi_fd, hv_arg_llbc, hx_shr]
          irevert HΨ
          have hmut_t := getShrSig_hasMut τ name
          simp only [unsafeCellGetExternOf, ExternFun.ofFnLean]
          iintro HΨ
          iexists (.rawPtr a.blockId a.offset), (.rawPtr a.blockId a.offset),
            [wrapBackClosure [] [] (fun _ => unsafeCellGetBackFnOf a q (.unsafeCellShr τ args γ_sh))], []
          isplitl []
          · ipureintro
            exact ⟨rfl, rfl, rfl, rfl, .plain rfl (.rawPtr a.blockId a.offset _), rfl, .nil⟩
          isplitl []
          · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
            isplitl []; · ipureintro; rcases a with ⟨bi, off⟩; rfl
            · ipureintro; trivial
          isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
          isplitl [HΨ]
          · imodintro
            have hwrap := wrapReturnData_oneRegion (unsafeCellGetSigOf τ name).toSymbolicStub
              (ρ := 0) hmut_t rfl (getShrBackInTys_eq τ name) (getShrBackOutTys_eq hnb name)
              a (fun _ => unsafeCellGetBackFnOf a q (.unsafeCellShr τ args γ_sh))
            dsimp only [unsafeCellGetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
            irevert HΨ
            rw [hwrap]
            simp only [unsafeCellGetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
              FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows, List.any, List.map,
              Bool.or_false, Bool.true_or, ↓reduceIte]
            iintro $
          simp only [unsafeCellGetSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
            FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows, List.any, List.map,
            Bool.or_false, Bool.true_or,
            List.zip, List.zipWith_cons_cons, List.zipWith_nil_left,
            llbcLoansAt, shrTokAt, ↓reduceIte]
          isplitr []
          · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, llbcLoansAt,
              Bool.not_true, List.filter, beq_self_eq_true, List.map]
            irevert Hrem
            rw [toLLBCTy_toSymbolicTy]
            iintro Hrem
            iapply (getShrBack_concreteAbsInterpG hm' γt ℓ_pl a F_in q (.unsafeCellShr τ args γ_sh)
              (wrapBackClosure [] [] (fun _ => unsafeCellGetBackFnOf a q (.unsafeCellShr τ args γ_sh)))
              (fun loanHVs => by
                simp [wrapBackClosure, toDataTupleD]
                rfl)) $$ Haddr [Hrem]
            · iintro Htok; iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexact Htok
          · iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! ### 5.6 `unsafe_cell_ptr_read` Soundness (`pcell_checkout` / `pcell_checkin`) -/

theorem unsafeCellPtrRead_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (unsafeCellPtrReadExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasPCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (unsafeCellPtrReadExternOf τ name) := by
  intro instGS hm
  letI := instGS
  refine externFnBodySound_of_fnLean (ef := unsafeCellPtrReadExternOf τ name)
    (fLean := unsafeCellPtrReadFnOf τ name) hfind_sem rfl ?_
  intro instGS' γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI := instGS'
  letI := PLGS.invGS (hlc := hlc) (GF := GF)
  dsimp only [unsafeCellPtrReadExternOf, ExternFun.ofFnLean,
    unsafeCellPtrReadSigOf, LLBC.FunSig.toSymbolicStub, EraseTuple, List.map, toSymbolicTy] at args hl_llbc hargs_eq htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; simpa [hi_fd, unsafeCellPtrReadSigOf] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases hx : i.arg_pls with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_pls; cases hlen_pls
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_pls; cases hlen_pls
  have hlen_llbc : i.arg_llbcs.length = 1 := by simpa [unsafeCellPtrReadSigOf] using hl_llbc
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases hx : i.arg_llbcs with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
  rw [hv_arg_llbc, hargs_eq] at htm hshr
  dsimp only [toDataTuple, toDataVal, List.map, Prod.snd, Function.comp, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil, llbcShrLeaves] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    cases htm₀ with
    | plain _ hplain_in =>
      cases hplain_in with
      | rawPtr _ _ _ =>
        have hshr_nil : i.shrArgs = [] := by
          rcases hx : i.shrArgs with _ | ⟨_, _⟩
          · rfl
          · rw [hx] at hshr; cases hshr
        let a : PL.Addr := args
        rw [hvs_in, hv_arg_llbc, hshr_nil]
        dsimp only [unsafeCellPtrReadExternOf, unsafeCellPtrReadPLDeclOf, ExternFun.ofFnLean,
          List.replicate, List.map_nil]
        iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
          %hframe Hret_sz Hret_sl Hblocks
        rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
        obtain ⟨b_p, rfl⟩ : ∃ b_p, paramBlocks = [b_p] := by
          rcases hx : paramBlocks with _ | ⟨b, _ | _⟩
          · rw [hx] at hlen_pb; cases hlen_pb
          · exact ⟨b, rfl⟩
          · rw [hx] at hlen_pb; cases hlen_pb
        have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
        subst hlb_nil
        have hp_env : calleeEnv "p" = some b_p := by simpa [PL.lookupVarBlock] using henv "p"
        have hret_env : calleeEnv "ret" = some retBlock := by simpa [PL.lookupVarBlock] using henv "ret"
        have hzip_args : [vs_in].zip [Val.rawPtr a.blockId a.offset] =
            [(vs_in, Val.rawPtr a.blockId a.offset)] := rfl
        irevert Hargs; rw [hzip_args]; iintro Hargs
        icases BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown0⟩, _⟩
        have hconcr_eq : LLBC.Iris.HasValConcretizes (GF := GF) (Val.rawPtr a.blockId a.offset) vs_in =
            iprop(⌜vs_in = [PL.Cell.ptr a]⌝) := by
          rcases a with ⟨bi, off⟩; rfl
        irevert Hown0; unfold LLBC.Iris.ownVal; rw [hconcr_eq]; iintro ⟨%hvs_eq, _⟩
        subst hvs_eq
        have hblocks_eq : ([b_p].zip [[PL.Cell.ptr a]] ++
            [].zip (List.map (fun p : PL.Var × Nat => List.replicate p.snd PL.Cell.bot) [])) =
            [(b_p, [PL.Cell.ptr a])] := rfl
        irevert Hblocks; rw [hblocks_eq, List.append_nil]; iintro Hblocks
        iapply LLBC.Iris.fupd_lwp
        irevert Hwp
        dsimp only [unsafeCellPtrReadFnOf, unsafeCellPtrReadSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
        rw [wpWith_cast]
        rotate_left
        · simp [EraseReturn]
        dsimp only [unsafeCellPtrReadCore, SpecE.call]
        rw [wpWith_bind_eq]
        iintro Hwp
        icases (wpWith_pcell_unpack hm
            { domain := "pcell", op := "ptr_read", args := [.rawPtr a.blockId a.offset],
              extra := some (1, .bot τ), ret := .data (eraseTyData (toSymbolicTy τ)) } rfl _
            { Idx := PCellReadIdx,
              Pre := fun idx => iprop(⌜τ.isCopy = Bool.true ∧
                  eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
                  LLBC.OwnPlainValTyLLBC τ idx.v_llbc idx.dv⌝ ∗
                LLBC.Iris.UnsafeCellPerm γt idx.cid idx.v_llbc ∗
                LLBC.Iris.shrValCells γt idx.q ⟨a.blockId, a.offset⟩ (.unsafeCellShr τ idx.cid idx.γ_sh)),
              Post := fun idx res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = idx.dv⌝ ∗
                LLBC.Iris.UnsafeCellPerm γt idx.cid idx.v_llbc ∗
                LLBC.Iris.shrValCells γt idx.q ⟨a.blockId, a.offset⟩ (.unsafeCellShr τ idx.cid idx.γ_sh)) } rfl) $$ Hwp with
          >⟨%idx, ⟨⟨%hcopy, _, %hplain_out⟩, Hperm, Hshr⟩, Hpost⟩
        irevert Hperm
        unfold LLBC.Iris.UnsafeCellPerm
        iintro ⟨%vs_cell, Hfrag, Hown_cell⟩
        irevert Hshr
        dsimp only [LLBC.Iris.shrValCells]
        iintro ⟨#Hcinv, Hown_sh⟩
        imod (LLBC.Iris.pcell_checkout (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN idx.cid) hsub)) $$
          Hcinv Hown_sh Hfrag with ⟨%hlen_cell, Hsl_a, Hfrag_none, Hpark_half, Hown_half⟩
        imodintro
        have hplain_sym : OwnPlainValTy (toSymbolicTy τ) idx.v_llbc idx.dv := by
          apply OwnPlainValTy.to_llbc.mpr
          simpa [toLLBCTy_toSymbolicTy] using hplain_out
        obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
        icases ownVal_dup_of_isCopy hplain_out hcopy $$ Hown_cell with ⟨Hown_keep, Hown_ret⟩
        have hne_cell : vs_cell ≠ [] := by
          intro h; subst h; simp at hlen_cell; have := τ.sizeof_pos; omega
        have hne_bot : List.replicate τ.sizeof PL.Cell.bot ≠ [] := by
          intro h; have : (List.replicate τ.sizeof PL.Cell.bot).length = 0 := by rw [h]; rfl
          simp at this; have := τ.sizeof_pos; omega
        have hlen_eq : vs_cell.length = (List.replicate τ.sizeof PL.Cell.bot).length := by
          simp [hlen_cell]
        irevert Hblocks
        unfold ownBlocks
        iintro ⟨Hbp_sz, Hbp_sl, _⟩
        have hbp_cell : (⟨b_p, 0⟩ ↦slice [PL.Cell.ptr a]) ⊣⊢@{IProp GF} (⟨b_p, 0⟩ ↦cell .ptr a) :=
          pointsToSlice_singleton ⟨b_p, 0⟩ (.own 1) (.ptr a)
        icases hbp_cell.mp $$ Hbp_sl with Hbp_c
        let instMSpecs : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
        letI := instMSpecs
        iapply LLBC.Iris.lwp_of_wp
        dsimp only [toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
        rw [hp_env, hret_env]
        dsimp only
        have hbind₁ :
            Expr.callWrap [b_p] retBlock τ.sizeof
              (.seq (.store (.val (.val [.ptr ⟨retBlock, 0⟩]))
                  (.load (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1) τ.sizeof))
                (.val (.eff .ret))) =
            (EctxItem.callWrap [b_p] retBlock τ.sizeof).fillItem
              (.seq (.store (.val (.val [.ptr ⟨retBlock, 0⟩]))
                  (.load (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1) τ.sizeof))
                (.val (.eff .ret))) := rfl
        rw [hbind₁]
        iapply (wp_bind_fillItem (.callWrap [b_p] retBlock τ.sizeof))
        iapply _root_.Iris.twp.to_wp
        iapply twp_seq
        have hbind₂ :
            Expr.store (.val (.val [.ptr ⟨retBlock, 0⟩]))
              (.load (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1) τ.sizeof) =
            (EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
              (.load (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1) τ.sizeof) := rfl
        rw [hbind₂]
        iapply (twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))))
        have hbind₃ :
            Expr.load (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1) τ.sizeof =
            (EctxItem.load τ.sizeof).fillItem (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1) := rfl
        rw [hbind₃]
        iapply (twp_bind_fillItem (.load τ.sizeof))
        iapply twp_load_cell $$ Hbp_c
        iintro Hbp_c'
        dsimp only [EctxItem.fillItem]
        iapply (twp_load hlen_cell hne_cell) $$ Hsl_a
        iintro Hsl_a'
        iapply (twp_store hne_bot hlen_eq) $$ Hret_sl
        iintro Hret_sl'
        iapply twp_val
        iapply _root_.Iris.wp_fupd
        iapply (wp_callWrap_ret [(b_p, [PL.Cell.ptr a])] (localBlocks := [b_p]) (retSz := τ.sizeof)
          (v_ret := vs_cell) rfl hlen_cell) $$ [Hbp_sz Hbp_c'] Hret_sz Hret_sl'
        · unfold ownBlocks
          iframe Hbp_sz
          isplitr []; · iapply hbp_cell.mpr $$ Hbp_c'
          · dsimp only [ownBlocks]; ipureintro; trivial
        iintro !>
        imod (LLBC.Iris.pcell_checkin (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN idx.cid) hsub)
            (vs' := vs_cell)) $$ Hcinv [//] Hsl_a' Hfrag_none Hpark_half Hown_half with
          ⟨Hfrag', Hown_sh'⟩
        ispecialize Hpost $$ %z_out [Hfrag' Hown_keep Hcinv Hown_sh']
        · isplitl []
          · ipureintro; exact hz_out
          · isplitl [Hfrag' Hown_keep]
            · iexists vs_cell; iframe Hfrag' Hown_keep
            · iframe Hcinv Hown_sh'
        imod Hpost with Hcont
        irevert Hcont
        rw [wpWith_ret]
        iintro Hfupd_Ψ
        imod Hfupd_Ψ with HΨ
        imodintro
        unfold funSpecPost
        rw [hi_fd, hv_arg_llbc, hshr_nil]
        simp only [unsafeCellPtrReadExternOf, ExternFun.ofFnLean,
          unsafeCellPtrReadSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasMutSignature,
          toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, List.any, List.map, Bool.or_false,
          hasMutBorrows_eq_false_of_hasBorrows_false hnb, Bool.false_eq_true, ↓reduceIte]
        have hv_sz : idx.v_llbc.sizeof = τ.sizeof := by
          have h1 := hplain_sym.sizeof_eq
          rwa [toSymbolicTy_sizeof_eq] at h1
        have hlen_sym : vs_cell.length = (toSymbolicTy τ).sizeof := by
          rw [toSymbolicTy_sizeof_eq]; exact hlen_cell
        iexists idx.v_llbc, idx.dv, [], []
        isplitl []
        · ipureintro
          rw [llbcShrLeaves_eq_nil_of_hasBorrows_false hnb]
          refine ⟨hlen_sym, hplain_sym.to_ownPlainVal.isLLBC,
            hplain_sym.to_ownPlainVal.hasOuterLoan_false, hplain_sym.sizeof_eq,
            .plain hnb hplain_sym, rfl, .nil⟩
        isplitl [Hown_ret]; · iexact Hown_ret
        isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
        isplitl [HΨ]
        · imodintro
          have hwrap := wrapReturnData_eq_of_noRegions
            (unsafeCellPtrReadSigOf τ name).toSymbolicStub rfl (dataToEraseTy (toSymbolicTy τ) z_out)
          dsimp only [unsafeCellPtrReadSigOf, LLBC.FunSig.toSymbolicStub, List.map,
            toSymbolicTy] at hwrap
          rw [toDataVal_dataToEraseTy, hz_out] at hwrap
          irevert HΨ
          rw [hwrap]
          iintro $
        · dsimp only [List.zip, List.zipWith_nil_left]
          iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! ### 5.7 `unsafe_cell_ptr_write` Soundness (`pcell_checkout` / `pcell_checkin`) -/

theorem unsafeCellPtrWrite_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (unsafeCellPtrWriteExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasPCellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (unsafeCellPtrWriteExternOf τ name) := by
  intro instGS hm
  letI := instGS
  refine externFnBodySound_of_fnLean (ef := unsafeCellPtrWriteExternOf τ name)
    (fLean := unsafeCellPtrWriteFnOf τ name) hfind_sem rfl ?_
  intro instGS' γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI := instGS'
  letI := PLGS.invGS (hlc := hlc) (GF := GF)
  dsimp only [unsafeCellPtrWriteExternOf, ExternFun.ofFnLean,
    unsafeCellPtrWriteSigOf, LLBC.FunSig.toSymbolicStub, EraseTuple, List.map, toSymbolicTy] at args hl_llbc hargs_eq htm hshr
  have hlen_pls : i.arg_pls.length = 2 := by
    have h := i.hlen_pls; simpa [hi_fd, unsafeCellPtrWriteSigOf] using h
  obtain ⟨vs_p, vs_new, hvs_in⟩ : ∃ v₀ v₁, i.arg_pls = [v₀, v₁] := by
    rcases hx : i.arg_pls with _ | ⟨v₀, _ | ⟨v₁, _ | _⟩⟩
    · rw [hx] at hlen_pls; cases hlen_pls
    · rw [hx] at hlen_pls; cases hlen_pls
    · exact ⟨v₀, v₁, rfl⟩
    · rw [hx] at hlen_pls; cases hlen_pls
  have hlen_llbc : i.arg_llbcs.length = 2 := by simpa [unsafeCellPtrWriteSigOf] using hl_llbc
  obtain ⟨v_p_llbc, v_x_llbc, hv_arg_llbc⟩ : ∃ v₀ v₁, i.arg_llbcs = [v₀, v₁] := by
    rcases hx : i.arg_llbcs with _ | ⟨v₀, _ | ⟨v₁, _ | _⟩⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · exact ⟨v₀, v₁, rfl⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
  rcases args with ⟨arg_p, arg_x⟩
  rw [hv_arg_llbc, hargs_eq] at htm hshr
  simp only [toDataTuple, toDataVal, List.zip_cons_cons, List.zip_nil_left,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, llbcShrLeaves] at htm hshr
  cases htm with
  | cons htm₀ htm_rest =>
    cases htm_rest with
    | cons htm₁ _ =>
      cases htm₀ with
      | plain _ hplain_p =>
        cases hplain_p with
        | rawPtr _ _ _ =>
            have hplain_x : OwnPlainValTy (toSymbolicTy τ) v_x_llbc (toDataVal (toSymbolicTy τ) arg_x) :=
              tyMatchesLLBC_of_hasBorrows_false hnb htm₁
            rw [llbcShrLeaves_eq_nil_of_hasBorrows_false hnb] at hshr
            have hshr_nil : i.shrArgs = [] := by
              rcases hx : i.shrArgs with _ | ⟨_, _⟩
              · rfl
              · rw [hx] at hshr; cases hshr
            let a : PL.Addr := arg_p
            rw [hvs_in, hv_arg_llbc, hshr_nil]
            dsimp only [unsafeCellPtrWriteExternOf, unsafeCellPtrWritePLDeclOf, ExternFun.ofFnLean,
              List.replicate, List.map_nil]
            iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
              %hframe Hret_sz Hret_sl Hblocks
            rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
            obtain ⟨b_p, b_x, rfl⟩ : ∃ b_p b_x, paramBlocks = [b_p, b_x] := by
              rcases hx : paramBlocks with _ | ⟨b₀, _ | ⟨b₁, _ | _⟩⟩
              · rw [hx] at hlen_pb; cases hlen_pb
              · rw [hx] at hlen_pb; cases hlen_pb
              · exact ⟨b₀, b₁, rfl⟩
              · rw [hx] at hlen_pb; cases hlen_pb
            have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
            subst hlb_nil
            have hp_env : calleeEnv "p" = some b_p := by simpa [PL.lookupVarBlock] using henv "p"
            have hx_env : calleeEnv "x" = some b_x := by simpa [PL.lookupVarBlock] using henv "x"
            have hret_env : calleeEnv "ret" = some retBlock := by
              simpa [PL.lookupVarBlock] using henv "ret"
            have hzip_args : [vs_p, vs_new].zip [Val.rawPtr a.blockId a.offset, v_x_llbc] =
                [(vs_p, Val.rawPtr a.blockId a.offset), (vs_new, v_x_llbc)] := rfl
            irevert Hargs; rw [hzip_args]; iintro Hargs
            icases BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_p⟩, Hargs1⟩
            icases BigSepL.bigSepL_cons.mp $$ Hargs1 with ⟨⟨_, Hown_x⟩, _⟩
            have hconcr_p : LLBC.Iris.HasValConcretizes (GF := GF) (Val.rawPtr a.blockId a.offset) vs_p =
                iprop(⌜vs_p = [PL.Cell.ptr a]⌝) := by
              rcases a with ⟨bi, off⟩; rfl
            irevert Hown_p; unfold LLBC.Iris.ownVal; rw [hconcr_p]; iintro ⟨%hvsp_eq, _⟩
            subst hvsp_eq
            have hplain_x_llbc : LLBC.OwnPlainValTyLLBC τ v_x_llbc
                (toDataVal (toSymbolicTy τ) arg_x) := by
              have h := OwnPlainValTy.to_llbc.mp hplain_x
              rwa [toLLBCTy_toSymbolicTy] at h
            have hconcr_len :
                LLBC.Iris.HasValConcretizes (GF := GF) v_x_llbc vs_new ∗
                  LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v_x_llbc ⊢
                  ⌜vs_new.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_x_llbc vs_new := by
              iintro ⟨Hconcr, Hno⟩
              icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen
              have hvsz : v_x_llbc.sizeof = τ.sizeof := by
                have h1 := hplain_x.sizeof_eq
                rwa [toSymbolicTy_sizeof_eq] at h1
              isplitl []
              · ipureintro; rw [hlen, hvsz]
              · unfold LLBC.Iris.ownVal; iframe Hconcr Hno
            irevert Hown_x; dsimp only; iintro Hown_x
            icases hconcr_len $$ Hown_x with ⟨%hlen_new, Hown_x⟩
            have hblocks_eq : ([b_p, b_x].zip [[PL.Cell.ptr a], vs_new] ++
                [].zip (List.map (fun p : PL.Var × Nat => List.replicate p.snd PL.Cell.bot) [])) =
                [(b_p, [PL.Cell.ptr a]), (b_x, vs_new)] := rfl
            irevert Hblocks; rw [hblocks_eq, List.append_nil]; iintro Hblocks
            iapply LLBC.Iris.fupd_lwp
            irevert Hwp
            dsimp only [unsafeCellPtrWriteFnOf, unsafeCellPtrWriteSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
            rw [wpWith_cast]
            rotate_left
            · simp [EraseReturn]
            dsimp only [unsafeCellPtrWriteCore, SpecE.call]
            iintro Hwp
            icases (wpWith_pcell_unpack hm
                { domain := "pcell", op := "ptr_write",
                  args := [.rawPtr a.blockId a.offset, toDataVal (toSymbolicTy τ) arg_x],
                  extra := some (1, .bot τ), ret := .data .unit } rfl _
                { Idx := PCellWriteIdx,
                  Pre := fun idx => iprop(LLBC.Iris.UnsafeCellPerm γt idx.cid idx.v_old ∗
                    LLBC.Iris.shrValCells γt idx.q ⟨a.blockId, a.offset⟩ (.unsafeCellShr τ idx.cid idx.γ_sh)),
                  Post := fun idx _ => iprop((∃ v_new : LLBC.Val,
                      ⌜LLBC.OwnPlainValTyLLBC τ v_new (toDataVal (toSymbolicTy τ) arg_x)⌝ ∗
                      LLBC.Iris.UnsafeCellPerm γt idx.cid v_new) ∗
                    LLBC.Iris.shrValCells γt idx.q ⟨a.blockId, a.offset⟩ (.unsafeCellShr τ idx.cid idx.γ_sh)) }
                rfl) $$ Hwp with
              >⟨%idx, ⟨Hperm, Hshr⟩, Hpost⟩
            irevert Hperm
            unfold LLBC.Iris.UnsafeCellPerm
            iintro ⟨%vs_old, Hfrag, _⟩
            irevert Hshr
            dsimp only [LLBC.Iris.shrValCells]
            iintro ⟨#Hcinv, Hown_sh⟩
            imod (LLBC.Iris.pcell_checkout
                (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN idx.cid) hsub)) $$
              Hcinv Hown_sh Hfrag with ⟨%hlen_old, Hsl_a, Hfrag_none, Hpark_half, Hown_half⟩
            imodintro
            have hne_old : vs_old ≠ [] := by
              intro h; subst h; simp at hlen_old; have := τ.sizeof_pos; omega
            have hne_new : vs_new ≠ [] := by
              intro h; subst h; simp at hlen_new; have := τ.sizeof_pos; omega
            have hlen_new_old : vs_new.length = vs_old.length := by rw [hlen_new, hlen_old]
            irevert Hblocks
            dsimp only [ownBlocks]
            iintro ⟨Hbp_sz, Hbp_sl, Hbx_sz, Hbx_sl, _⟩
            have hbp_cell : (⟨b_p, 0⟩ ↦slice [PL.Cell.ptr a]) ⊣⊢@{IProp GF} (⟨b_p, 0⟩ ↦cell .ptr a) :=
              pointsToSlice_singleton ⟨b_p, 0⟩ (.own 1) (.ptr a)
            have hret_cell : (⟨retBlock, 0⟩ ↦slice [.bot]) ⊣⊢@{IProp GF} (⟨retBlock, 0⟩ ↦cell .bot) :=
              pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot
            icases hbp_cell.mp $$ Hbp_sl with Hbp_c
            icases hret_cell.mp $$ Hret_sl with Hret_c
            let instMSpecs : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
            letI := instMSpecs
            iapply LLBC.Iris.lwp_of_wp
            dsimp only [toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
            rw [hp_env, hx_env, hret_env]
            dsimp only
            have hbind₁ :
                Expr.callWrap [b_p, b_x] retBlock 1
                  (.seq (.store (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1)
                      (.load (.val (.val [.ptr ⟨b_x, 0⟩])) τ.sizeof))
                    (.seq (.store (.val (.val [.ptr ⟨retBlock, 0⟩])) (.val (.val [.lit .unit])))
                      (.val (.eff .ret)))) =
                (EctxItem.callWrap [b_p, b_x] retBlock 1).fillItem
                  (.seq (.store (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1)
                      (.load (.val (.val [.ptr ⟨b_x, 0⟩])) τ.sizeof))
                    (.seq (.store (.val (.val [.ptr ⟨retBlock, 0⟩])) (.val (.val [.lit .unit])))
                      (.val (.eff .ret)))) := rfl
            rw [hbind₁]
            iapply (wp_bind_fillItem (.callWrap [b_p, b_x] retBlock 1))
            iapply _root_.Iris.twp.to_wp
            iapply twp_seq
            have hbind₂ :
                Expr.store (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1)
                  (.load (.val (.val [.ptr ⟨b_x, 0⟩])) τ.sizeof) =
                (EctxItem.storeR (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1)).fillItem
                  (.load (.val (.val [.ptr ⟨b_x, 0⟩])) τ.sizeof) := rfl
            rw [hbind₂]
            iapply (twp_bind_fillItem (.storeR (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1)))
            iapply (twp_load hlen_new hne_new) $$ Hbx_sl
            iintro Hbx_sl'
            dsimp only [EctxItem.fillItem]
            have hbind₃ :
                Expr.store (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1) (.val (.val vs_new)) =
                (EctxItem.storeL vs_new).fillItem (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1) := rfl
            rw [hbind₃]
            iapply (twp_bind_fillItem (.storeL vs_new))
            iapply twp_load_cell $$ Hbp_c
            iintro Hbp_c'
            dsimp only [EctxItem.fillItem]
            iapply (twp_store hne_old hlen_new_old) $$ Hsl_a
            iintro Hsl_a'
            iapply twp_seq
            iapply twp_store_cell $$ Hret_c
            iintro Hret_c'
            iapply twp_val
            iapply _root_.Iris.wp_fupd
            iapply (wp_callWrap_ret [(b_p, [PL.Cell.ptr a]), (b_x, vs_new)]
              (localBlocks := [b_p, b_x]) (retSz := 1) (v_ret := [.lit .unit]) rfl rfl) $$
              [Hbp_sz Hbp_c' Hbx_sz Hbx_sl'] Hret_sz [Hret_c']
            · dsimp only [ownBlocks]
              iframe Hbp_sz
              isplitl [Hbp_c']; · iapply hbp_cell.mpr $$ Hbp_c'
              iframe Hbx_sz Hbx_sl'
            · iapply (pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) (.lit .unit)).mpr $$ Hret_c'
            iintro !>
            imod (LLBC.Iris.pcell_checkin
                (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN idx.cid) hsub)
                (vs' := vs_new)) $$ Hcinv [//] Hsl_a' Hfrag_none Hpark_half Hown_half with
              ⟨Hfrag', Hown_sh'⟩
            ispecialize Hpost $$ %() [Hfrag' Hown_x Hcinv Hown_sh']
            · isplitl [Hfrag' Hown_x]
              · iexists v_x_llbc
                isplitl []
                · ipureintro; exact hplain_x_llbc
                · iexists vs_new; iframe Hfrag' Hown_x
              · iframe Hcinv Hown_sh'
            imod Hpost with HΨ
            imodintro
            unfold funSpecPost
            rw [hi_fd, hv_arg_llbc, hshr_nil]
            simp only [unsafeCellPtrWriteExternOf, ExternFun.ofFnLean,
              unsafeCellPtrWriteSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasMutSignature,
              toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, List.any, List.map, Bool.or_false,
              hasMutBorrows_eq_false_of_hasBorrows_false hnb, Bool.false_eq_true, ↓reduceIte]
            iexists (.lit .unit), (.lit .unit), [], []
            isplitl []
            · ipureintro
              exact ⟨rfl, rfl, rfl, rfl, .plain rfl .unit, rfl, .nil⟩
            isplitl []
            · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
              isplitl []; · ipureintro; rfl
              · ipureintro; trivial
            isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
            isplitl [HΨ]
            · imodintro
              have hwrap := wrapReturnData_eq_of_noRegions
                (unsafeCellPtrWriteSigOf τ name).toSymbolicStub rfl ()
              dsimp only [unsafeCellPtrWriteSigOf, LLBC.FunSig.toSymbolicStub, List.map,
                toSymbolicTy, toDataVal] at hwrap
              irevert HΨ
              rw [hwrap]
              iintro $
            · dsimp only [List.zip, List.zipWith_nil_left]
              iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

end PLBodyAndSoundness

end LeanDev.LLBC.UnsafeCellLib
