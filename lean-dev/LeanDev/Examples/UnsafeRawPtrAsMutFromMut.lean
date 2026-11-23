import LeanDev.LLBC.Syntax
import LeanDev.PL.Syntax
import LeanDev.PL.Compilation
import LeanDev.Translation.Syntax
import LeanDev.Examples.Utils.FormatLLBC
import LeanDev.Examples.Utils.FormatPL
import LeanDev.Examples.Utils.FormatITree
import LeanDev.Examples.Utils.Ergonomics
import LeanDev.Elab.CompileLLBC
import LeanDev.ITree
import LeanDev.LinkedProg

namespace LeanDev.LLBC.UnsafeRawPtrAsMutFromMut

open LeanDev.LLBC Ergonomics
open LeanDev.ITree LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

/-!
# Case Study: Unsafe Raw Mutable Pointers (`from_mut` + `as_mut`) with Typed `RawPtrMutE` Events

Verifies unsafe Rust-style raw-pointer conversions `from_mut<'0, T>(&'0 mut T) -> *mut T` and
`as_mut<'0, T>(*mut T) -> &'0 mut T` (parametrically in Section 2 for any borrow-free `T`, and
linked end-to-end at `T = int` against a safe `LLBC` client `main`) down to a closed Iris
`.NotStuck` adequacy theorem (`main_adequate`):

- **Typed-Effect `ITree` Specs (`RawPtrMutE`)**:
  Instead of untyped `.magic` calls with explicit byte-size arguments, `from_mut<τ>` and
  `as_mut<τ>` trigger typed `RawPtrMutE` events indexed directly by `(τ : LLBC.Ty)` and native
  Lean erased values `LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)` / `PL.Addr`:
  `ptrAlloc τ v`, `ptrRead τ p`, and `ptrWrite τ p v`.
- **Manual `BorrowChecksITree` & `#compile_llbc (reorg := mainManualReorg)`**:
  `mainDecl` is compiled directly to an `ITree` function `main` with manual reorganization
  schedule `mainManualReorg`, ending each `A_as_mut` (`ptrWrite`) before the next `ptrRead`
  and before `A_from_mut` (`ptrRead`).
- **Four-Section Layout**:
  1. `GhostUpdates`: `LLBCInv` view shifts over `plainCells a v`.
  2. `UnsafeImplMatchesITreeSpec`: `PL.Iris` pointer-copy WP + `fromMut_externFnBodySound_ty` /
     `asMut_externFnBodySound_ty` via `externFnBodySound_of_fnLean`.
  3. `ManualBorrowCheckAndHighLevelWPs`: `main_borrowChecksITree`, `wp_from_mut`, `wp_as_mut`,
     `wp_main`, and order sensitivity (`premature_fromMutBack_not_provable`).
  4. `Adequacy`: closed `.NotStuck` Iris adequacy (`main_adequate`).
-/

/-! ## Program & Specification Definitions -/

section Definitions

/-- Typed raw-pointer effect input constructors indexed by `(τ : LLBC.Ty)`. -/
inductive RawPtrMutI : Type where
  | ptrAlloc (τ : LLBC.Ty) (v : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ))
  | ptrRead  (τ : LLBC.Ty) (p : PL.Addr)
  | ptrWrite (τ : LLBC.Ty) (p : PL.Addr) (v : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ))

/-- Response type of each `RawPtrMutI` event. -/
@[reducible] def RawPtrMutO : RawPtrMutI → Type
  | .ptrAlloc _ _ => PL.Addr
  | .ptrRead  τ _ => LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)
  | .ptrWrite _ _ _ => Unit

/-- Typed raw-pointer `Effect` (`Type 0`). -/
abbrev RawPtrMutE : LeanDev.ITree.Effect := ⟨RawPtrMutI, RawPtrMutO⟩

/-- Parametric external `LLBC` signature: `fn from_mut<'0>(r : &'0 mut τ) -> *mut τ`. -/
def fromMutSigOf (τ : LLBC.Ty) (name : String := "from_mut") : LLBC.FunSig :=
  { name := name
    regions := [0]
    params := [("r", .refMut 0 τ)]
    retTy := .rawPtr τ }

/-- `PL` implementation of `from_mut`: 1-word pointer copy (`ret := copy r 1; return`). -/
abbrev fromMutPLDeclOf (name : String := "from_mut") : PL.FunDecl :=
  { name := name
    params := ["r"]
    locals := []
    retVar := "ret"
    retSz := 1
    body := .seq (.assign (.var "ret") (.op (.copy (.var "r") 1))) .ret }

/-- Parametric external `LLBC` signature: `fn as_mut<'0>(p : *mut τ) -> &'0 mut τ`. -/
def asMutSigOf (τ : LLBC.Ty) (name : String := "as_mut") : LLBC.FunSig :=
  { name := name
    regions := [0]
    params := [("p", .rawPtr τ)]
    retTy := .refMut 0 τ }

/-- `PL` implementation of `as_mut`: 1-word pointer copy (`ret := copy p 1; return`). -/
abbrev asMutPLDeclOf (name : String := "as_mut") : PL.FunDecl :=
  { name := name
    params := ["p"]
    locals := []
    retVar := "ret"
    retSz := 1
    body := .seq (.assign (.var "ret") (.op (.copy (.var "p") 1))) .ret }

private theorem eraseDataTy_eraseTyData_eq (σ : LLBCSharp.Ty) :
    LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData σ) = LLBCSharp.eraseTy σ := by
  induction σ <;> simp [LLBCSharp.eraseTyData, LLBCSharp.eraseDataTy, LLBCSharp.eraseTy, *]

/-- Structural coercion from `eraseTy σ` to `eraseDataTy (eraseTyData σ)`. -/
def eraseTyToData : (σ : LLBCSharp.Ty) → LLBCSharp.eraseTy σ →
    LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData σ)
  | .bool, b => b
  | .int, n => n
  | .unit, _ => ()
  | .pair τ₀ τ₁, (x₀, x₁) => (eraseTyToData τ₀ x₀, eraseTyToData τ₁ x₁)
  | .sum τ₀ _, .inl x₀ => .inl (eraseTyToData τ₀ x₀)
  | .sum _ τ₁, .inr x₁ => .inr (eraseTyToData τ₁ x₁)
  | .ref _ τ, x => eraseTyToData τ x
  | .refMut _ τ, x => eraseTyToData τ x
  | .rawPtr _, a => a
  | .extern _, a => a

/-- Structural coercion from `eraseDataTy (eraseTyData σ)` to `eraseTy σ`. -/
def dataToEraseTy : (σ : LLBCSharp.Ty) →
    LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData σ) → LLBCSharp.eraseTy σ
  | .bool, b => b
  | .int, n => n
  | .unit, _ => ()
  | .pair τ₀ τ₁, (x₀, x₁) => (dataToEraseTy τ₀ x₀, dataToEraseTy τ₁ x₁)
  | .sum τ₀ _, .inl x₀ => .inl (dataToEraseTy τ₀ x₀)
  | .sum _ τ₁, .inr x₁ => .inr (dataToEraseTy τ₁ x₁)
  | .ref _ τ, x => dataToEraseTy τ x
  | .refMut _ τ, x => dataToEraseTy τ x
  | .rawPtr _, a => a
  | .extern _, a => a

@[simp] theorem toDataValD_eraseTyToData (σ : LLBCSharp.Ty) (x : LLBCSharp.eraseTy σ) :
    LLBCSharp.toDataValD (LLBCSharp.eraseTyData σ) (eraseTyToData σ x) =
      LLBCSharp.toDataVal σ x := by
  induction σ with
  | bool | int | unit | rawPtr _ => rfl
  | extern e => cases e <;> rfl
  | pair τ₀ τ₁ ih₀ ih₁ => simp only [LLBCSharp.eraseTyData, eraseTyToData, LLBCSharp.toDataValD,
      LLBCSharp.toDataVal, ih₀ x.1, ih₁ x.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => simp only [LLBCSharp.eraseTyData, eraseTyToData, LLBCSharp.toDataValD,
        LLBCSharp.toDataVal, ih₀ x₀]
    | inr x₁ => simp only [LLBCSharp.eraseTyData, eraseTyToData, LLBCSharp.toDataValD,
        LLBCSharp.toDataVal, ih₁ x₁]
  | ref _ _ ih | refMut _ _ ih => exact ih x

@[simp] theorem toDataVal_dataToEraseTy (σ : LLBCSharp.Ty)
    (x : LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData σ)) :
    LLBCSharp.toDataVal σ (dataToEraseTy σ x) =
      LLBCSharp.toDataValD (LLBCSharp.eraseTyData σ) x := by
  induction σ with
  | bool | int | unit | rawPtr _ => rfl
  | extern e => cases e <;> rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    rcases x with ⟨x₀, x₁⟩
    simp only [LLBCSharp.eraseTyData, dataToEraseTy, LLBCSharp.toDataValD,
      LLBCSharp.toDataVal, ih₀ x₀, ih₁ x₁]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => simp only [LLBCSharp.eraseTyData, dataToEraseTy, LLBCSharp.toDataValD,
        LLBCSharp.toDataVal, ih₀ x₀]
    | inr x₁ => simp only [LLBCSharp.eraseTyData, dataToEraseTy, LLBCSharp.toDataValD,
        LLBCSharp.toDataVal, ih₁ x₁]
  | ref _ _ ih | refMut _ _ ih => exact ih x

theorem mutBorrowDataTysAt_eq_nil_of_hasBorrows_false {σ : LLBCSharp.Ty}
    (hnb : σ.hasBorrows = Bool.false) (ρ : LLBC.RegionVar) :
    σ.mutBorrowDataTysAt ρ = [] := by
  induction σ with
  | bool | int | unit | rawPtr _ | extern _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [LLBCSharp.Ty.mutBorrowDataTysAt, ih₀ hnb.1, ih₁ hnb.2]
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem fromMutBackOutTys_eq {τ : LLBC.Ty}
    (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    [LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)] =
      (((fromMutSigOf τ name).toSymbolicStub.params.map Prod.snd).flatMap
        (fun τ' => τ'.mutBorrowDataTysAt 0)) := by
  simp [fromMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.mutBorrowDataTysAt, mutBorrowDataTysAt_eq_nil_of_hasBorrows_false hnb]

private theorem asMutBackInTys_eq {τ : LLBC.Ty}
    (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    [LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)] =
      ((asMutSigOf τ name).toSymbolicStub.retTy.mutBorrowDataTysAt 0) := by
  simp [asMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.mutBorrowDataTysAt, mutBorrowDataTysAt_eq_nil_of_hasBorrows_false hnb]

/-- Parametric typed `ITree` model of `from_mut<τ>` using `RawPtrMutE`. -/
def fromMutFnOf (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "from_mut") :
    LLBCSharp.FnLean RawPtrMutE (fromMutSigOf τ name).toSymbolicStub :=
  fun x =>
    ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrAlloc τ x)) fun a =>
      .ret (a, cast (congrArg (LLBCSharp.EraseBackClosure RawPtrMutE []) (fromMutBackOutTys_eq hnb name))
        (fun (_ : Unit) =>
          ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
            fun z => .ret (eraseTyToData (LLBCSharp.toSymbolicTy τ) z)))

/-- Parametric typed `ITree` model of `as_mut<τ>` using `RawPtrMutE`. -/
def asMutFnOf (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "as_mut") :
    LLBCSharp.FnLean RawPtrMutE (asMutSigOf τ name).toSymbolicStub :=
  fun a =>
    ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a)) fun x =>
      .ret (x, cast (congrArg (fun xs => LLBCSharp.EraseBackClosure RawPtrMutE xs []) (asMutBackInTys_eq hnb name))
        (fun y =>
          ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
            (.ptrWrite τ a (dataToEraseTy (LLBCSharp.toSymbolicTy τ) y))))

abbrev fromMutExternOf (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "from_mut") : ExternFun RawPtrMutE :=
  ExternFun.ofFnLean (fromMutSigOf τ name) (fromMutPLDeclOf name) (fromMutFnOf τ hnb name)

abbrev asMutExternOf (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "as_mut") : ExternFun RawPtrMutE :=
  ExternFun.ofFnLean (asMutSigOf τ name) (asMutPLDeclOf name) (asMutFnOf τ hnb name)

abbrev fromMutSig : LLBC.FunSig := fromMutSigOf .int
abbrev fromMutPLDecl : PL.FunDecl := fromMutPLDeclOf
abbrev asMutSig : LLBC.FunSig := asMutSigOf .int
abbrev asMutPLDecl : PL.FunDecl := asMutPLDeclOf

/-- Concrete `T = int` `ITree` model of `from_mut`, cast-free for `#compile_llbc` and WP proofs. -/
def fromMutFn : LLBCSharp.FnLean RawPtrMutE fromMutSig.toSymbolicStub :=
  fun x =>
    ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrAlloc .int x)) fun a =>
      .ret (a, fun _ => ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead .int a))

/-- Concrete `T = int` `ITree` model of `as_mut`, cast-free for `#compile_llbc` and WP proofs. -/
def asMutFn : LLBCSharp.FnLean RawPtrMutE asMutSig.toSymbolicStub :=
  fun a =>
    ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead .int a)) fun x =>
      .ret (x, fun y => ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrWrite .int a y))

def fromMutExtern : ExternFun RawPtrMutE :=
  ExternFun.ofFnLean fromMutSig fromMutPLDecl fromMutFn

def asMutExtern : ExternFun RawPtrMutE :=
  ExternFun.ofFnLean asMutSig asMutPLDecl asMutFn

private theorem fromMutFnOf_int_eq : fromMutFnOf .int rfl = fromMutFn := by
  funext x
  dsimp only [fromMutFnOf, fromMutFn]
  congr 1; funext a
  refine congrArg (fun b => ITree.ret (a, b)) (eq_of_heq ((cast_heq _ _).trans ?_))
  have h : (fun (_ : Unit) =>
      ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead .int a))
        fun z => .ret (eraseTyToData (LLBCSharp.toSymbolicTy .int) z)) =
      (fun _ => ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead .int a)) := by
    funext _; exact LeanDev.ITree.bind_ret_right _
  rw [h]
  exact HEq.rfl

private theorem asMutFnOf_int_eq : asMutFnOf .int rfl = asMutFn := by
  funext a
  dsimp only [asMutFnOf, asMutFn]
  congr 1

/-- Loan-independent physical `PL` cell ownership of a plain `LLBC.Val` at address `a : PL.Addr`.
    For `v = .lit (.int x)`, `plainCells a (.lit (.int x))` is definitionally `a ↦cell .lit (.int x)`. -/
def plainCells {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (a : PL.Addr) (v : LLBC.Val) : IProp GF :=
  LLBC.Iris.valCells (fun _ => ⟨0, 0⟩) a v

/-- `HoareMagicSpec` family for the typed `RawPtrMutE` events. -/
def rawPtrMagicSpec {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] :
    (i : RawPtrMutI) → HoareMagicSpec GF RawPtrMutE i
  | .ptrAlloc τ x =>
    { Idx := Unit
      Pre _ := iprop(emp)
      Post _ a := iprop(∃ v_llbc : LLBC.Val,
        ⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_llbc
          (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x)⌝ ∗
        plainCells a v_llbc) }
  | .ptrRead τ p =>
    { Idx := LLBC.Val × LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)
      Pre idx := iprop(
        ⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) idx.1
          (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) idx.2)⌝ ∗
        plainCells p idx.1)
      Post idx o := iprop(⌜o = idx.2⌝) }
  | .ptrWrite τ p x =>
    { Idx := Unit
      Pre _ := iprop(emp)
      Post _ _ := iprop(∃ v_llbc : LLBC.Val,
        ⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_llbc
          (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x)⌝ ∗
        plainCells p v_llbc) }

/-- `MagicSpecs` instance induced by `rawPtrMagicSpec`. -/
def rawPtrMagicSpecs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] :
    @MagicSpecs hlc GF PL.Iris.PLGS.invGS RawPtrMutE :=
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  MagicSpecs.ofHoareAll rawPtrMagicSpec

def X_M : TypedVar := Var.of "x" .int
def RX_M : TypedVar := Var.of "rx" (.refMut 0 .int)
def P_M : TypedVar := Var.of "p" (.rawPtr .int)
def RY1_M : TypedVar := Var.of "ry1" (.refMut 0 .int)
def RY2_M : TypedVar := Var.of "ry2" (.refMut 0 .int)
def C_M : TypedVar := Var.of "c" .bool
def RET_M : TypedVar := Var.of "ret" .unit

def mainDecl : LLBC.FunDecl :=
  { name := "main"
    regions := [0]
    params := []
    locals := [X_M.decl, RX_M.decl, P_M.decl, RY1_M.decl, RY2_M.decl, C_M.decl]
    retVar := RET_M
    retTy := .unit
    body := seq [
      X_M.assign_to (i 40),
      RX_M.assign_to (X_M.borrowed Mut),
      call P_M "from_mut" [RX_M.moved],
      call RY1_M "as_mut" [P_M.copied],
      RY1_M.deref.assign_to (RY1_M.deref.copied.add (i 1)),
      call RY2_M "as_mut" [P_M.copied],
      RY2_M.deref.assign_to (RY2_M.deref.copied.add (i 1)),
      C_M.assign_to (X_M.copied.eq (i 42)),
      assert_ C_M.copied,
      RET_M.assign_to u,
      ret
    ] }

def safeFuns : LLBC.Prog := [mainDecl]
def externFuns : List (ExternFun RawPtrMutE) := [fromMutExtern, asMutExtern]

def externFnEnv : LLBCSharp.FnEnv RawPtrMutE :=
  LLBCSharp.buildFnEnv
    [("from_mut", fromMutExtern.fSem), ("as_mut", asMutExtern.fSem)]
    fun _ => none

def symProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ externFuns.map (fun ef => ef.sig.toSymbolicStub)

/-- Manual region-abstraction ending schedule for `main`. -/
def mainManualReorg : LLBCSharp.Stmt → List LLBCSharp.ReorgStep
  | .call (.var "ry2" _) "as_mut" _ => [.endMut 1, .endAbs 2]
  | .assign (.var "c" _) _          => [.endMut 1, .endAbs 2, .endAbs 1, .endMut 0]
  | _                               => []

#compile_llbc (eff := RawPtrMutE) (fnEnv := externFnEnv) (reorg := mainManualReorg)
  symProg (LLBCSharp.toSymbolicFunDecl mainDecl)

def safeFnEnv : LLBCSharp.FnEnv RawPtrMutE :=
  LLBCSharp.buildFnEnv
    [("main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main)]
    fun _ => none

def linkedProg : LinkedProg RawPtrMutE :=
  { externFuns := externFuns
    safeFuns := safeFuns
    safeFnEnv := safeFnEnv }

end Definitions

/-!
## 1. Ghost Updates (`LLBCInv` Plain-Value Cell Extraction, Allocation, and Loan Minting)
-/

section GhostUpdates

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- For any plain (loan/borrow-free) `v : LLBC.Val`, `valCells addrof a v` is independent of
    `addrof` and coincides with `plainCells a v`. -/
theorem valCells_eq_plainCells_of_ownPlainVal {v : LLBC.Val} {hv : LLBCSharp.DataVal}
    (hp : LLBCSharp.IrisWP.OwnPlainVal v hv) (addrof : LLBC.Loan → PL.Addr) (a : PL.Addr) :
    LLBC.Iris.valCells (GF := GF) addrof a v = plainCells a v := by
  unfold plainCells
  induction hp generalizing a with
  | lit _ | rawPtr _ _ | extern _ _ _ => rfl
  | pair _ _ ih₀ ih₁ => dsimp only [LLBC.Iris.valCells]; rw [ih₀, ih₁]
  | left _ ih => dsimp only [LLBC.Iris.valCells]; rw [ih]
  | right _ ih => dsimp only [LLBC.Iris.valCells]; rw [ih]

/-- Extract `plainCells a v` from `u ↦anon (.borrowMut ℓ v)` inside `LLBCInv` for any plain `v`,
    replacing `u`'s ghost binding with `.rawPtr a.blockId a.offset`. -/
theorem llbcInv_extract_anon_borrowMut {E : CoPset} {u : LLBC.Unnamed} {ℓ : LLBC.Loan}
    {a : PL.Addr} {v : LLBC.Val} {hv : LLBCSharp.DataVal}
    (hp : LLBCSharp.IrisWP.OwnPlainVal v hv) (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (ℓ ↦addr a) -∗
      (u ↦anon (.borrowMut ℓ v)) ={E}=∗
      (u ↦anon (.rawPtr a.blockId a.offset)) ∗ plainCells a v := by
  have hupd : ⊢@{IProp GF}
      LLBC.Iris.LLBCInvBody -∗
      (ℓ ↦addr a) -∗
      (u ↦anon (.borrowMut ℓ v)) ==∗
      LLBC.Iris.LLBCInvBody ∗
        ((u ↦anon (.rawPtr a.blockId a.offset)) ∗ plainCells a v) := by
    unfold LLBC.Iris.LLBCInvBody LLBC.Iris.pointsToAnon
    iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ #Htok Hanon
    icases LLBC.Iris.pointsToLoc_lookup $$ Hloc Hanon with %hget
    icases LLBC.Iris.ownAddrMap_lookup hwf.addr_sound $$ Haddr Htok with ⟨%ha_eq, Haddr⟩
    have hacc := LLBC.Iris.ownStateCells_insert_acc (GF := GF) (addrof := addrof) hget
    dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?,
      LLBC.Iris.valCellsOpt, LLBC.Iris.valCellsNoAddr] at hacc
    rw [ha_eq, valCells_eq_plainCells_of_ownPlainVal hp addrof a] at hacc
    icases hacc $$ Hcells with ⟨⟨_, Hcell⟩, Hclose⟩
    imod (LLBC.Iris.pointsToLoc_update (.rawPtr a.blockId a.offset)) $$ Hloc Hanon with ⟨Hloc', Hanon'⟩
    imodintro
    isplitr [Hanon' Hcell]
    · iexists (Ω.set (.anon u) (.rawPtr a.blockId a.offset)), m_addr, addrof
      iframe Hloc' Haddr
      isplit
      · ipureintro; exact hwf.update_loc rfl
      · iapply Hclose $$ %(.rawPtr a.blockId a.offset)
        dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?,
          LLBC.Iris.valCellsOpt, LLBC.Iris.valCellsNoAddr]
        isplit <;> (ipureintro; trivial)
    · iframe Hanon' Hcell
  exact LLBC.Iris.llbcInv_open₂ hsub hupd

/-- Allocate a fresh anonymous `.borrowMut ℓ v` inside `LLBCInv` by returning `plainCells a v`
    at known loan address `ℓ ↦addr a`. -/
theorem llbcInv_alloc_anon_borrowMut {E : CoPset} {ℓ : LLBC.Loan}
    {a : PL.Addr} {v : LLBC.Val} {hv : LLBCSharp.DataVal}
    (hp : LLBCSharp.IrisWP.OwnPlainVal v hv) (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (ℓ ↦addr a) -∗
      plainCells a v ={E}=∗
      ∃ u_out : LLBC.Unnamed, (u_out ↦anon (.borrowMut ℓ v)) := by
  have hupd : ⊢@{IProp GF}
      LLBC.Iris.LLBCInvBody -∗
      (ℓ ↦addr a) -∗
      plainCells a v ==∗
      LLBC.Iris.LLBCInvBody ∗
        ∃ u_out : LLBC.Unnamed, (u_out ↦anon (.borrowMut ℓ v)) := by
    unfold LLBC.Iris.LLBCInvBody
    iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ #Htok Hcell
    icases LLBC.Iris.ownAddrMap_lookup hwf.addr_sound $$ Haddr Htok with ⟨%ha_eq, Haddr⟩
    let u_out := Ω.freshAnon
    have hfresh : Ω (.anon u_out) = none := Ω.get?_freshAnon
    imod (LLBC.Iris.pointsToAnon_alloc (.borrowMut ℓ v) hfresh) $$ Hloc with ⟨Hloc', Hanon'⟩
    imodintro
    isplitr [Hanon']
    · iexists (Ω.set (.anon u_out) (.borrowMut ℓ v)), m_addr, addrof
      iframe Hloc' Haddr
      isplit
      · ipureintro; exact hwf.update_loc hp.isLLBC
      · iapply (LLBC.Iris.ownStateCells_insert hfresh).mpr
        iframe Hcells
        dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?,
          LLBC.Iris.valCellsOpt, LLBC.Iris.valCellsNoAddr]
        rw [ha_eq, valCells_eq_plainCells_of_ownPlainVal hp addrof a]
        isplitl []; · ipureintro; trivial
        iexact Hcell
    · iexists u_out; iexact Hanon'
  exact LLBC.Iris.llbcInv_open₂ hsub hupd

/-- Mint a fresh loan `ℓ_fresh ↦addr ⟨bi, off⟩` and upgrade `u ↦anon (.rawPtr bi off)` together
    with `plainCells ⟨bi, off⟩ v` into `u ↦anon (.borrowMut ℓ_fresh v)`. -/
theorem llbcInv_mint_anon_borrowMut {E : CoPset} {u : LLBC.Unnamed}
    {bi off : Nat} {v : LLBC.Val} {hv : LLBCSharp.DataVal}
    (hp : LLBCSharp.IrisWP.OwnPlainVal v hv) (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (u ↦anon (.rawPtr bi off)) -∗
      plainCells ⟨bi, off⟩ v ={E}=∗
      ∃ ℓ_fresh : LLBC.Loan,
        (ℓ_fresh ↦addr ⟨bi, off⟩) ∗ (u ↦anon (.borrowMut ℓ_fresh v)) := by
  have hupd : ∀ (ℓ_fresh : LLBC.Loan),
      ⊢@{IProp GF}
        LLBC.Iris.LLBCInvBody -∗
        (ℓ_fresh ↦addr ⟨bi, off⟩) -∗
        (u ↦anon (.rawPtr bi off)) -∗
        plainCells ⟨bi, off⟩ v ==∗
        LLBC.Iris.LLBCInvBody ∗ (u ↦anon (.borrowMut ℓ_fresh v)) := by
    intro ℓ_fresh
    unfold LLBC.Iris.LLBCInvBody LLBC.Iris.pointsToAnon
    iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ #Htok Hanon Hcell
    icases LLBC.Iris.pointsToLoc_lookup $$ Hloc Hanon with %hget
    icases LLBC.Iris.ownAddrMap_lookup hwf.addr_sound $$ Haddr Htok with ⟨%ha_eq, Haddr⟩
    have hacc := LLBC.Iris.ownStateCells_insert_acc (GF := GF) (addrof := addrof) hget
    icases hacc $$ Hcells with ⟨_, Hclose⟩
    imod (LLBC.Iris.pointsToLoc_update (.borrowMut ℓ_fresh v)) $$ Hloc Hanon
      with ⟨Hloc', Hanon'⟩
    imodintro
    iframe Hanon'
    iexists (Ω.set (.anon u) (.borrowMut ℓ_fresh v)), m_addr, addrof
    iframe Hloc' Haddr
    isplit
    · ipureintro; exact hwf.update_loc hp.isLLBC
    · iapply Hclose $$ %(.borrowMut ℓ_fresh v)
      dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?,
        LLBC.Iris.valCellsOpt, LLBC.Iris.valCellsNoAddr]
      rw [ha_eq, valCells_eq_plainCells_of_ownPlainVal hp addrof ⟨bi, off⟩]
      isplitl []; · ipureintro; trivial
      iexact Hcell
  iintro #Hinv Hanon Hcell
  imod (LLBC.Iris.llbcInv_mint_loanAddr hsub ⟨bi, off⟩) $$ Hinv with ⟨%ℓ_fresh, #Htok⟩
  imod (LLBC.Iris.llbcInv_open₃ hsub (hupd ℓ_fresh)) $$ Hinv Htok Hanon Hcell with Hanon'
  imodintro
  iexists ℓ_fresh
  iframe Htok Hanon'

end GhostUpdates

/-!
## 2. Unsafe `PL` Implementations Match `ITree` Specs (`ExternFnBodySound`)
-/

section UnsafeImplMatchesITreeSpec

private theorem wrapBackClosure_cast {E : LeanDev.ITree.Effect}
    {inTys outTys outTys' : List LLBCSharp.DataTy} (h : outTys = outTys')
    (b : LLBCSharp.EraseBackClosure E inTys outTys) :
    LLBCSharp.wrapBackClosure inTys outTys'
      (cast (congrArg (LLBCSharp.EraseBackClosure E inTys) h) b) =
      LLBCSharp.wrapBackClosure inTys outTys b := by
  subst h; rfl

private theorem wrapBackClosure_cast_in {E : LeanDev.ITree.Effect}
    {inTys inTys' outTys : List LLBCSharp.DataTy} (h : inTys = inTys')
    (b : LLBCSharp.EraseBackClosure E inTys outTys) :
    LLBCSharp.wrapBackClosure inTys' outTys
      (cast (congrArg (fun xs => LLBCSharp.EraseBackClosure E xs outTys) h) b) =
      LLBCSharp.wrapBackClosure inTys outTys b := by
  subst h; rfl

private theorem wpWith_hoareAll_bind_trigger_eq {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect.{0}} {M : CoPset} {Φ_panic : IProp GF} {R : Type}
    (tbl : ∀ i : E.I, HoareMagicSpec GF E i) (e : E.I)
    (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWith (MagicSpecs.ofHoareAll tbl) M Φ_panic
      (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ =
    iprop(|={M}=> ∃ idx : (tbl e).Idx, (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗ wpWith (MagicSpecs.ofHoareAll tbl) M Φ_panic (k o) Φ)) := by
  rw [wpWith_bind_eq, wpWith_trigger_inr]
  rfl

theorem fromMut_wellFormed : fromMutExtern.WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;> decide

theorem asMut_wellFormed : asMutExtern.WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;> decide

/-- Reusable `PL.Iris` WP for a 1-word pointer-copy function (`ret := copy param 1; return`). -/
theorem wp_copy_ptr_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {paramName : String} {b_p retBlock : PL.BlockId} {a : PL.Addr}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hp : calleeEnv paramName = some b_p)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks [(b_p, [.ptr a])] -∗
      ▷ Φ (.val [.ptr a]) -∗
      WP (PL.Iris.Expr.callWrap [b_p] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv
            (.seq (.assign (.var "ret") (.op (.copy (.var paramName) 1))) .ret))) @ st ; E {{ Φ }} := by
  unfold PL.Iris.ownBlocks
  iintro Hret_sz Hret_sl ⟨Hbp_sz, Hbp_sl, _⟩ HΦ
  dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hp, hret]
  dsimp only
  have hbp_cell : (⟨b_p, 0⟩ ↦slice [.ptr a]) ⊣⊢@{IProp GF} (⟨b_p, 0⟩ ↦cell .ptr a) :=
    PL.Iris.pointsToSlice_singleton ⟨b_p, 0⟩ (.own 1) (.ptr a)
  have hret_cell : (⟨retBlock, 0⟩ ↦slice [.bot]) ⊣⊢@{IProp GF} (⟨retBlock, 0⟩ ↦cell .bot) :=
    PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot
  icases hbp_cell.mp $$ Hbp_sl with Hbp_c
  icases hret_cell.mp $$ Hret_sl with Hret_c
  have hbind₁ :
      PL.Iris.Expr.callWrap [b_p] retBlock 1
        (.seq (.store (.val (.val [.ptr ⟨retBlock, 0⟩])) (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1))
          (.val (.eff .ret))) =
      (PL.Iris.EctxItem.callWrap [b_p] retBlock 1).fillItem
        (.seq (.store (.val (.val [.ptr ⟨retBlock, 0⟩])) (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1))
          (.val (.eff .ret))) := rfl
  rw [hbind₁]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap [b_p] retBlock 1))
  iapply _root_.Iris.twp.to_wp
  iapply PL.Iris.twp_seq
  have hbind₂ :
      PL.Iris.Expr.store (.val (.val [.ptr ⟨retBlock, 0⟩])) (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1) =
      (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
        (.load (.val (.val [.ptr ⟨b_p, 0⟩])) 1) := rfl
  rw [hbind₂]
  iapply (PL.Iris.twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))))
  iapply PL.Iris.twp_load_cell $$ Hbp_c
  iintro Hbp_c'
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_store_cell $$ Hret_c
  iintro Hret_c'
  iapply PL.Iris.twp_val
  iapply (PL.Iris.wp_callWrap_ret [(b_p, [.ptr a])] (localBlocks := [b_p]) (retSz := 1)
    (v_ret := [.ptr a]) rfl rfl) $$ [Hbp_sz Hbp_c'] Hret_sz [Hret_c'] HΦ
  · unfold PL.Iris.ownBlocks
    iframe Hbp_sz
    isplitr []
    · iapply hbp_cell.mpr $$ Hbp_c'
    · unfold PL.Iris.ownBlocks; ipureintro; trivial
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) (.ptr a)).mpr $$ Hret_c'

local instance instInvGS_of_LLBCGS_sec2 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] : InvGS_gen hlc GF :=
  PL.Iris.PLGS.invGS

/-- Parametric backward `ConcreteAbsInterpG` for `from_mut<τ>` at `a : PL.Addr`
    (`loansIn = []`, `borrowsOut = [(ℓ_pl, toSymbolicTy τ)]`): consumes `ptrRead τ a` and
    allocates `u_out ↦anon (.borrowMut ℓ_pl v_out)` inside `LLBCInv`. -/
private theorem fromMutBack_concreteAbsInterpG_ty {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (τ : LLBC.Ty) (hsub : ↑LLBC.Iris.llbcN ⊆ E) (ℓ_pl : LLBC.Loan) (a : PL.Addr)
    (v_back : LLBCSharp.BackClosure RawPtrMutE)
    (hv_eq : ∀ loanHVs, v_back loanHVs =
      ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
        fun z => .ret [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) z]) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (ℓ_pl ↦addr a) -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ RawPtrMutE { mspecs := rawPtrMagicSpecs } E
        [] [(ℓ_pl, LLBCSharp.toSymbolicTy τ)] [] [] v_back Bool.true := by
  letI : HasMagicSpecs GF RawPtrMutE := { mspecs := rawPtrMagicSpecs }
  iintro #Hinv #Haddr
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp _ Hraw
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
  subst hnil
  irevert Hwp
  dsimp only [wpMWith, rawPtrMagicSpecs]
  rw [hv_eq [], wpWith_hoareAll_bind_trigger_eq]
  dsimp only [rawPtrMagicSpec]
  iintro Hmagic
  imod Hmagic with ⟨%idx, ⟨%hpty, Hcell⟩, Hpost⟩
  rcases idx with ⟨v_out, x_out⟩
  imod (llbcInv_alloc_anon_borrowMut hpty.to_ownPlainVal hsub) $$ Hinv Haddr Hcell
    with ⟨%u_out, Hanon_out⟩
  ispecialize Hpost $$ %x_out []
  · ipureintro; rfl
  imod Hpost with Hcont
  irevert Hcont
  rw [wpWith_ret]
  iintro Hfupd_Ψ
  imod Hfupd_Ψ with HΨ
  imodintro
  iexists [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x_out]
  isplitl []; · ipureintro; rfl
  iframe HΨ
  dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs, id_eq]
  isplitl [Hanon_out]
  · isplitl [Hanon_out]
    · iexists u_out, v_out
      iframe Hanon_out
      ipureintro; exact hpty
    · ipureintro; trivial
  · iexact Hraw

private theorem wrapReturnData_fromMut_eq {τ : LLBC.Ty}
    (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) (name : String) (a : PL.Addr) :
    LLBCSharp.wrapReturnData (fromMutSigOf τ name).toSymbolicStub
      (a, cast (congrArg (LLBCSharp.EraseBackClosure RawPtrMutE []) (fromMutBackOutTys_eq hnb name))
        (fun (_ : Unit) =>
          ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
            fun z => .ret (eraseTyToData (LLBCSharp.toSymbolicTy τ) z))) =
    (LLBCSharp.DataVal.rawPtr a.blockId a.offset,
      [fun _ =>
        ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
          fun z => .ret [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) z]]) := by
  change (LLBCSharp.DataVal.rawPtr a.blockId a.offset,
      [LLBCSharp.wrapBackClosure []
        (((fromMutSigOf τ name).toSymbolicStub.params.map Prod.snd).flatMap
          (fun τ' => τ'.mutBorrowDataTysAt 0))
        (cast (congrArg (LLBCSharp.EraseBackClosure RawPtrMutE []) (fromMutBackOutTys_eq hnb name))
          (fun (_ : Unit) =>
            ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
              fun z => .ret (eraseTyToData (LLBCSharp.toSymbolicTy τ) z)))]) = _
  rw [wrapBackClosure_cast (fromMutBackOutTys_eq hnb name)]
  congr 2
  funext _
  change ITree.bind
      (ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
        fun z => .ret (eraseTyToData (LLBCSharp.toSymbolicTy τ) z))
      (fun x => .ret [LLBCSharp.toDataValD (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)) x]) = _
  simp [LeanDev.ITree.bind_assoc, LeanDev.ITree.bind_ret, toDataValD_eraseTyToData]

private theorem wpWith_fromMutFnOf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) (name : String)
    (x : LLBCSharp.EraseTuple (List.map Prod.snd (fromMutSigOf τ name).toSymbolicStub.params))
    (Φ : LLBCSharp.EraseReturn RawPtrMutE (fromMutSigOf τ name).toSymbolicStub → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    let x_ty : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) := x
    wpWith (rawPtrMagicSpecs (GF := GF)) E Φ_panic (fromMutFnOf τ hnb name x) Φ =
    iprop(|={E}=> ∀ a : PL.Addr,
      (∃ v_llbc, ⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_llbc
        (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x_ty)⌝ ∗ plainCells a v_llbc) ={E}=∗
      Φ (a, cast (congrArg (LLBCSharp.EraseBackClosure RawPtrMutE []) (fromMutBackOutTys_eq hnb name))
        (fun (_ : Unit) =>
          ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
            fun z => .ret (eraseTyToData (LLBCSharp.toSymbolicTy τ) z)))) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  dsimp only [fromMutFnOf, rawPtrMagicSpecs]
  rw [wpWith_hoareAll_bind_trigger_eq]
  dsimp only [rawPtrMagicSpec]
  let rhs (a : PL.Addr) : IProp GF :=
    Φ (a, cast (congrArg (LLBCSharp.EraseBackClosure RawPtrMutE []) (fromMutBackOutTys_eq hnb name))
      (fun (_ : Unit) =>
        ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
          fun z => .ret (eraseTyToData (LLBCSharp.toSymbolicTy τ) z)))
  have hret (a : PL.Addr) :
      wpWith (MagicSpecs.ofHoareAll (E := RawPtrMutE) (rawPtrMagicSpec (hlc := hlc) (GF := GF)))
        E Φ_panic
        (.ret (R := LLBCSharp.EraseReturn RawPtrMutE (fromMutSigOf τ name).toSymbolicStub)
          (a, cast (congrArg (LLBCSharp.EraseBackClosure RawPtrMutE []) (fromMutBackOutTys_eq hnb name))
            (fun (_ : Unit) =>
              ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
                fun z => .ret (eraseTyToData (LLBCSharp.toSymbolicTy τ) z)))) Φ =
      iprop(|={E}=> rhs a) :=
    wpWith_ret _ Φ
  have h1 (a : PL.Addr) :
      wpWith (MagicSpecs.ofHoareAll (E := RawPtrMutE) (rawPtrMagicSpec (hlc := hlc) (GF := GF)))
        E Φ_panic
        (.ret (R := LLBCSharp.EraseReturn RawPtrMutE (fromMutSigOf τ name).toSymbolicStub)
          (a, cast (congrArg (LLBCSharp.EraseBackClosure RawPtrMutE []) (fromMutBackOutTys_eq hnb name))
            (fun (_ : Unit) =>
              ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
                fun z => .ret (eraseTyToData (LLBCSharp.toSymbolicTy τ) z)))) Φ ⊢
      iprop(|={E}=> rhs a) :=
    Eq.mp (congrArg (· ⊢ iprop(|={E}=> rhs a)) (hret a).symm) (by iintro H; iexact H)
  have h2 (a : PL.Addr) :
      iprop(|={E}=> rhs a) ⊢
      wpWith (MagicSpecs.ofHoareAll (E := RawPtrMutE) (rawPtrMagicSpec (hlc := hlc) (GF := GF)))
        E Φ_panic
        (.ret (R := LLBCSharp.EraseReturn RawPtrMutE (fromMutSigOf τ name).toSymbolicStub)
          (a, cast (congrArg (LLBCSharp.EraseBackClosure RawPtrMutE []) (fromMutBackOutTys_eq hnb name))
            (fun (_ : Unit) =>
              ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
                fun z => .ret (eraseTyToData (LLBCSharp.toSymbolicTy τ) z)))) Φ :=
    Eq.mp (congrArg (iprop(|={E}=> rhs a) ⊢ ·) (hret a).symm) (by iintro H; iexact H)
  apply BIBase.BiEntails.to_eq
  refine ⟨?_, ?_⟩
  · iintro H
    imod H with ⟨%_, _, Hpost⟩
    imodintro
    iintro %a Hpre
    ispecialize Hpost $$ %a Hpre
    imod Hpost with Hw
    iapply (h1 a) $$ Hw
  · iintro H
    imod H with Hpost
    imodintro
    iexists ()
    isplitl []; · ipureintro; trivial
    iintro %a Hpre
    ispecialize Hpost $$ %a Hpre
    imodintro
    iapply (h2 a) $$ Hpost

private theorem fromMutExternOf_int_eq : fromMutExtern = fromMutExternOf .int rfl := by
  simp [fromMutExtern, ExternFun.ofFnLean, fromMutFnOf_int_eq]

/-- Parametric soundness of `fromMutExternOf τ hnb name` for **any** borrow-free `τ : LLBC.Ty`
    (`(toSymbolicTy τ).hasBorrows = Bool.false`). -/
theorem fromMut_externFnBodySound_ty {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {lp : LinkedProg RawPtrMutE}
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) {name : String}
    (hfind_sem : lp.fnEnv name = some (fromMutExternOf τ hnb name).fSem)
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E (rawPtrMagicSpecs (GF := GF)) lp (fromMutExternOf τ hnb name) := by
  refine externFnBodySound_of_fnLean (ef := fromMutExternOf τ hnb name)
    (fLean := fromMutFnOf τ hnb name) hfind_sem rfl
    fun i hi_fn hi_fd u_anons args hl_llbc hl_hvs hl_u hargs_eq htm hshr => ?_
  dsimp only [fromMutExternOf, ExternFun.ofFnLean] at args hl_llbc hl_u hargs_eq htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls
    simpa [hi_fd, fromMutSigOf] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases hx : i.arg_pls with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_pls; cases hlen_pls
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_pls; cases hlen_pls
  have hlen_llbc : i.arg_llbcs.length = 1 := by
    simpa [fromMutSigOf] using hl_llbc
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases hx : i.arg_llbcs with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
  have hlen_u : u_anons.length = 1 := by
    simpa [fromMutSigOf] using hl_u
  obtain ⟨u_in, hu_in⟩ : ∃ u, u_anons = [u] := by
    rcases hx : u_anons with _ | ⟨u, _ | _⟩
    · rw [hx] at hlen_u; cases hlen_u
    · exact ⟨u, rfl⟩
    · rw [hx] at hlen_u; cases hlen_u
  rw [hv_arg_llbc, hargs_eq] at htm hshr
  dsimp only [fromMutExternOf, fromMutSigOf, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.toSymbolicTy, LLBCSharp.toDataTuple, List.map, List.zip_cons_cons,
    List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    cases htm₀ with
    | plain hnb_ref _ => cases hnb_ref
    | @«mut» _ _ ℓ_pl v_in_llbc _ _ hplain_in =>
      have hshr_nil : i.shrArgs = [] := by
        rcases hx : i.shrArgs with _ | ⟨_, _⟩
        · rfl
        · rw [hx] at hshr; cases hshr
      rw [hvs_in, hv_arg_llbc, hu_in, hshr_nil]
      dsimp only [fromMutExternOf, fromMutPLDeclOf, ExternFun.ofFnLean,
        List.replicate, List.map_nil]
      iintro #Hinv #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
        %hframe Hret_sz Hret_sl Hblocks
      rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
      obtain ⟨b_r, rfl⟩ : ∃ b_r, paramBlocks = [b_r] := by
        rcases hx : paramBlocks with _ | ⟨b, _ | _⟩
        · rw [hx] at hlen_pb; cases hlen_pb
        · exact ⟨b, rfl⟩
        · rw [hx] at hlen_pb; cases hlen_pb
      have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
      subst hlb_nil
      have hr : calleeEnv "r" = some b_r := by simpa [PL.lookupVarBlock] using henv "r"
      have hret : calleeEnv "ret" = some retBlock := by simpa [PL.lookupVarBlock] using henv "ret"
      have hzip_args : [vs_in].zip ([Val.borrowMut ℓ_pl v_in_llbc].zip [u_in]) =
          [(vs_in, (Val.borrowMut ℓ_pl v_in_llbc, u_in))] := rfl
      irevert Hargs
      rw [hzip_args]
      iintro Hargs
      icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨Harg0, _⟩
      irevert Harg0
      dsimp only [LLBC.Iris.HasValConcretizes]
      iintro ⟨⟨%a, %hvs_eq, #Haddr⟩, Hanon⟩
      subst hvs_eq
      have hblocks_eq : ([b_r].zip [[PL.Cell.ptr a]] ++
          [].zip (List.map (fun p : PL.Var × Nat => List.replicate p.snd PL.Cell.bot) [])) =
          [(b_r, [PL.Cell.ptr a])] := rfl
      irevert Hblocks
      rw [hblocks_eq, List.append_nil]
      iintro Hblocks
      iapply _root_.Iris.fupd_wp
      irevert Hwp
      rw [wpWith_fromMutFnOf]
      iintro Hpost
      imod Hpost with Hpost
      imod (llbcInv_extract_anon_borrowMut hplain_in.to_ownPlainVal hsub) $$ Hinv Haddr Hanon
        with ⟨Hanon_ptr, Hcell⟩
      ispecialize Hpost $$ %a [Hcell]
      · iexists v_in_llbc; iframe Hcell; ipureintro; exact hplain_in
      imod Hpost with Hfupd_Ψ
      irevert Hfupd_Ψ
      rw [wrapReturnData_fromMut_eq hnb name a]
      iintro Hfupd_Ψ
      imodintro
      letI : HasMagicSpecs GF RawPtrMutE := { mspecs := rawPtrMagicSpecs }
      iapply (wp_copy_ptr_pl_body (st := st) (E := E) (a := a)
        (Φ := LLBCSharp.IrisWP.funSpecPost E i) hr hret) $$ Hret_sz Hret_sl Hblocks
      iintro !>
      unfold LLBCSharp.IrisWP.funSpecPost
      rw [hi_fd, hv_arg_llbc, hshr_nil]
      simp only [fromMutExternOf, ExternFun.ofFnLean, fromMutSigOf,
        LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
        LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
        List.map, List.any, List.length,
        Bool.or_false, Bool.or_true, Bool.not_false, ↓reduceIte]
      iexists (.rawPtr a.blockId a.offset), u_in, (.rawPtr a.blockId a.offset),
        [fun _ =>
          ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
            fun z => .ret [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) z]], []
      isplitl []
      · ipureintro; exact ⟨rfl, rfl, rfl, .plain rfl (.rawPtr a.blockId a.offset _), rfl, .nil⟩
      isplitl []; · dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rcases a with ⟨bi, off⟩; rfl
      isplitl [Hanon_ptr]; · iexact Hanon_ptr
      isplitl []; · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
      isplitl [Hfupd_Ψ]; · imodintro; iexact Hfupd_Ψ
      dsimp only [List.zip]
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left]
      isplitr []
      · dsimp only [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt, List.flatMap,
          List.flatten, List.zip, List.zip_cons_cons, List.zip_nil_left, List.filter, List.map,
          Bool.not_false]
        simp only [beq_self_eq_true, ↓reduceIte]
        dsimp only [List.append]
        iapply (fromMutBack_concreteAbsInterpG_ty τ hsub ℓ_pl a _ ?_) $$ Hinv Haddr
        intro _; rfl
      · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-- Soundness of `fromMutExtern` (at `τ = .int`). -/
theorem fromMut_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E (rawPtrMagicSpecs (GF := GF)) linkedProg fromMutExtern := by
  have hfind : linkedProg.fnEnv "from_mut" = some (fromMutExternOf .int rfl).fSem := by
    change some fromMutExtern.fSem = some (fromMutExternOf .int rfl).fSem
    rw [fromMutExternOf_int_eq]
  have hs := fromMut_externFnBodySound_ty (st := st) (GF := GF) (lp := linkedProg)
    .int rfl hfind hsub
  rwa [← fromMutExternOf_int_eq] at hs

/-- Parametric backward `ConcreteAbsInterpG` for `as_mut<τ>` at `a : PL.Addr`
    (`loansIn = [(ℓ_fresh, toSymbolicTy τ)]`, `borrowsOut = []`): extracts `plainCells a v_loan_llbc`
    from `u_loan ↦anon .borrowMut ℓ_fresh v_loan_llbc` inside `LLBCInv` and feeds it to `ptrWrite τ a`. -/
private theorem asMutBack_concreteAbsInterpG_ty {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (τ : LLBC.Ty) (hsub : ↑LLBC.Iris.llbcN ⊆ E) (ℓ_fresh : LLBC.Loan) (a : PL.Addr)
    (v_back : LLBCSharp.BackClosure RawPtrMutE)
    (hv_eq : ∀ x_loan : LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)),
      v_back [LLBCSharp.toDataValD (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)) x_loan] =
        ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
            (.ptrWrite τ a (dataToEraseTy (LLBCSharp.toSymbolicTy τ) x_loan)))
          fun _ => .ret []) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (ℓ_fresh ↦addr a) -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ RawPtrMutE { mspecs := rawPtrMagicSpecs } E
        [(ℓ_fresh, LLBCSharp.toSymbolicTy τ)] [] [] [] v_back Bool.true := by
  letI : HasMagicSpecs GF RawPtrMutE := { mspecs := rawPtrMagicSpecs }
  iintro #Hinv #Haddr
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp Hloans Hraw
  obtain ⟨hv_loan, rfl⟩ : ∃ hv_loan, loanHVs = [hv_loan] := by
    rcases loanHVs with _ | ⟨hv, _ | _⟩ <;> simp at hlen_l; exact ⟨hv, rfl⟩
  dsimp only [LLBCSharp.IrisWP.absMutLoanInputs, id_eq]
  icases Hloans with ⟨⟨%u_loan, %v_loan_llbc, Hanon_loan, %hpty_loan⟩, _⟩
  obtain ⟨x_loan, rfl⟩ := LLBCSharp.exists_of_dataValHasTy hpty_loan.valHasType
  irevert Hwp
  dsimp only [wpMWith, rawPtrMagicSpecs]
  rw [hv_eq x_loan, wpWith_hoareAll_bind_trigger_eq]
  dsimp only [rawPtrMagicSpec]
  iintro Hmagic
  imod Hmagic with ⟨%_, _, Hpost⟩
  imod (llbcInv_extract_anon_borrowMut hpty_loan.to_ownPlainVal hsub) $$ Hinv Haddr Hanon_loan
    with ⟨_, Hcell⟩
  ispecialize Hpost $$ %() [Hcell]
  · iexists v_loan_llbc
    iframe Hcell
    ipureintro
    rw [toDataVal_dataToEraseTy]
    exact hpty_loan
  imod Hpost with Hcont
  irevert Hcont
  rw [wpWith_ret]
  iintro Hfupd_Ψ
  imod Hfupd_Ψ with HΨ
  imodintro
  iexists []
  isplitl []; · ipureintro; rfl
  iframe HΨ
  dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs]
  isplitl []; · ipureintro; trivial
  iexact Hraw

private theorem wrapReturnData_asMut_eq {τ : LLBC.Ty}
    (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) (name : String)
    (a : PL.Addr) (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)) :
    LLBCSharp.wrapReturnData (asMutSigOf τ name).toSymbolicStub
      (x, cast (congrArg (fun xs => LLBCSharp.EraseBackClosure RawPtrMutE xs []) (asMutBackInTys_eq hnb name))
        (fun y =>
          ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
            (.ptrWrite τ a (dataToEraseTy (LLBCSharp.toSymbolicTy τ) y)))) =
    (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x,
      [LLBCSharp.wrapBackClosure [LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)] []
        (fun y =>
          ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
            (.ptrWrite τ a (dataToEraseTy (LLBCSharp.toSymbolicTy τ) y)))]) := by
  change (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x,
      [LLBCSharp.wrapBackClosure
        ((asMutSigOf τ name).toSymbolicStub.retTy.mutBorrowDataTysAt 0) []
        (cast (congrArg (fun xs => LLBCSharp.EraseBackClosure RawPtrMutE xs []) (asMutBackInTys_eq hnb name))
          (fun y =>
            ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
              (.ptrWrite τ a (dataToEraseTy (LLBCSharp.toSymbolicTy τ) y))))]) = _
  rw [wrapBackClosure_cast_in (asMutBackInTys_eq hnb name)]

private theorem wpWith_asMutFnOf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) (name : String)
    (a : LLBCSharp.EraseTuple (List.map Prod.snd (asMutSigOf τ name).toSymbolicStub.params))
    (Φ : LLBCSharp.EraseReturn RawPtrMutE (asMutSigOf τ name).toSymbolicStub → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    let a_pl : PL.Addr := a
    wpWith (rawPtrMagicSpecs (GF := GF)) E Φ_panic (asMutFnOf τ hnb name a) Φ ⊢
    iprop(|={E}=> ∃ (v_llbc : LLBC.Val) (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)),
      (⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_llbc
        (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x)⌝ ∗ plainCells a_pl v_llbc) ∗
      iprop(|={E}=>
        Φ (x, cast (congrArg (fun xs => LLBCSharp.EraseBackClosure RawPtrMutE xs []) (asMutBackInTys_eq hnb name))
          (fun y =>
            ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
              (.ptrWrite τ a_pl (dataToEraseTy (LLBCSharp.toSymbolicTy τ) y)))))) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  dsimp only [asMutFnOf, rawPtrMagicSpecs]
  rw [wpWith_hoareAll_bind_trigger_eq]
  dsimp only [rawPtrMagicSpec]
  iintro H
  imod H with ⟨%idx, ⟨%hpty, Hcell⟩, Hpost⟩
  rcases idx with ⟨v_llbc, x⟩
  ispecialize Hpost $$ %x []
  · ipureintro; rfl
  imod Hpost with Hret
  let rhs : IProp GF :=
    Φ (x, cast (congrArg (fun xs => LLBCSharp.EraseBackClosure RawPtrMutE xs []) (asMutBackInTys_eq hnb name))
      (fun y =>
        ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
          (.ptrWrite τ a (dataToEraseTy (LLBCSharp.toSymbolicTy τ) y))))
  have hret_eq :
      wpWith (MagicSpecs.ofHoareAll (E := RawPtrMutE) (rawPtrMagicSpec (hlc := hlc) (GF := GF)))
        E Φ_panic
        (.ret (R := LLBCSharp.EraseReturn RawPtrMutE (asMutSigOf τ name).toSymbolicStub)
          (x, cast (congrArg (fun xs => LLBCSharp.EraseBackClosure RawPtrMutE xs []) (asMutBackInTys_eq hnb name))
            (fun y =>
              ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
                (.ptrWrite τ a (dataToEraseTy (LLBCSharp.toSymbolicTy τ) y))))) Φ =
      iprop(|={E}=> rhs) :=
    wpWith_ret _ Φ
  have h1 :
      wpWith (MagicSpecs.ofHoareAll (E := RawPtrMutE) (rawPtrMagicSpec (hlc := hlc) (GF := GF)))
        E Φ_panic
        (.ret (R := LLBCSharp.EraseReturn RawPtrMutE (asMutSigOf τ name).toSymbolicStub)
          (x, cast (congrArg (fun xs => LLBCSharp.EraseBackClosure RawPtrMutE xs []) (asMutBackInTys_eq hnb name))
            (fun y =>
              ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
                (.ptrWrite τ a (dataToEraseTy (LLBCSharp.toSymbolicTy τ) y))))) Φ ⊢
      iprop(|={E}=> rhs) :=
    Eq.mp (congrArg (· ⊢ iprop(|={E}=> rhs)) hret_eq.symm) (by iintro H; iexact H)
  icases h1 $$ Hret with Hrhs
  imodintro
  iexists v_llbc, x
  isplitl [Hcell]
  · iframe Hcell; ipureintro; exact hpty
  · iexact Hrhs

private theorem asMutExternOf_int_eq : asMutExtern = asMutExternOf .int rfl := by
  simp [asMutExtern, ExternFun.ofFnLean, asMutFnOf_int_eq]

/-- Parametric soundness of `asMutExternOf τ hnb name` for **any** borrow-free `τ : LLBC.Ty`
    (`(toSymbolicTy τ).hasBorrows = Bool.false`). -/
theorem asMut_externFnBodySound_ty {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {lp : LinkedProg RawPtrMutE}
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) {name : String}
    (hfind_sem : lp.fnEnv name = some (asMutExternOf τ hnb name).fSem)
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E (rawPtrMagicSpecs (GF := GF)) lp (asMutExternOf τ hnb name) := by
  refine externFnBodySound_of_fnLean (ef := asMutExternOf τ hnb name)
    (fLean := asMutFnOf τ hnb name) hfind_sem rfl
    fun i hi_fn hi_fd u_anons args hl_llbc hl_hvs hl_u hargs_eq htm hshr => ?_
  dsimp only [asMutExternOf, ExternFun.ofFnLean] at args hl_llbc hl_u hargs_eq htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; simpa [hi_fd, asMutSigOf] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases hx : i.arg_pls with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_pls; cases hlen_pls
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_pls; cases hlen_pls
  have hlen_llbc : i.arg_llbcs.length = 1 := by simpa [asMutSigOf] using hl_llbc
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases hx : i.arg_llbcs with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
  have hlen_u : u_anons.length = 1 := by simpa [asMutSigOf] using hl_u
  obtain ⟨u_in, hu_in⟩ : ∃ u, u_anons = [u] := by
    rcases hx : u_anons with _ | ⟨u, _ | _⟩
    · rw [hx] at hlen_u; cases hlen_u
    · exact ⟨u, rfl⟩
    · rw [hx] at hlen_u; cases hlen_u
  rw [hv_arg_llbc, hargs_eq] at htm hshr
  dsimp only [asMutExternOf, asMutSigOf, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.toSymbolicTy, LLBCSharp.toDataTuple, List.map, List.zip_cons_cons,
    List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    cases htm₀ with
    | plain hnb_p hplain_in =>
      cases hplain_in with
      | rawPtr _ _ _ =>
        have hshr_nil : i.shrArgs = [] := by
          rcases hx : i.shrArgs with _ | ⟨_, _⟩
          · rfl
          · rw [hx] at hshr; cases hshr
        rw [hvs_in, hv_arg_llbc, hu_in, hshr_nil]
        dsimp only [asMutExternOf, asMutPLDeclOf, ExternFun.ofFnLean,
          List.replicate, List.map_nil]
        iintro #Hinv #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
          %hframe Hret_sz Hret_sl Hblocks
        rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
        obtain ⟨b_p, rfl⟩ : ∃ b_p, paramBlocks = [b_p] := by
          rcases hx : paramBlocks with _ | ⟨b, _ | _⟩
          · rw [hx] at hlen_pb; cases hlen_pb
          · exact ⟨b, rfl⟩
          · rw [hx] at hlen_pb; cases hlen_pb
        have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
        subst hlb_nil
        have hp : calleeEnv "p" = some b_p := by simpa [PL.lookupVarBlock] using henv "p"
        have hret : calleeEnv "ret" = some retBlock := by simpa [PL.lookupVarBlock] using henv "ret"
        have hzip_args : [vs_in].zip ([Val.rawPtr (args : PL.Addr).blockId (args : PL.Addr).offset].zip [u_in]) =
            [(vs_in, (Val.rawPtr (args : PL.Addr).blockId (args : PL.Addr).offset, u_in))] := rfl
        irevert Hargs; rw [hzip_args]; iintro Hargs
        icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨Harg0, _⟩
        have hconcr_eq : LLBC.Iris.HasValConcretizes (GF := GF)
            (Val.rawPtr (args : PL.Addr).blockId (args : PL.Addr).offset) vs_in =
            iprop(⌜vs_in = [PL.Cell.ptr ⟨(args : PL.Addr).blockId, (args : PL.Addr).offset⟩]⌝) := rfl
        irevert Harg0; rw [hconcr_eq]; iintro ⟨%hvs_eq, _⟩
        subst hvs_eq
        let a_pl : PL.Addr := ⟨(args : PL.Addr).blockId, (args : PL.Addr).offset⟩
        have hblocks_eq : ([b_p].zip [[PL.Cell.ptr ⟨(args : PL.Addr).blockId, (args : PL.Addr).offset⟩]] ++
            [].zip (List.map (fun p : PL.Var × Nat => List.replicate p.snd PL.Cell.bot) [])) =
            [(b_p, [PL.Cell.ptr a_pl])] := rfl
        irevert Hblocks; rw [hblocks_eq, List.append_nil]; iintro Hblocks
        iapply _root_.Iris.fupd_wp
        icases wpWith_asMutFnOf τ hnb name args _ $$ Hwp with Hwp'
        imod Hwp' with ⟨%v_out_llbc, %x_out, ⟨%hpty_out, Hcell⟩, Hfupd_Ψ⟩
        imod Hfupd_Ψ with HΨ
        irevert HΨ; rw [wrapReturnData_asMut_eq hnb name args x_out]; iintro HΨ
        have hcell_eq : plainCells (GF := GF) args v_out_llbc = plainCells (GF := GF) a_pl v_out_llbc := rfl
        irevert Hcell; rw [hcell_eq]; iintro Hcell
        imod (LLBC.Iris.llbcInv_mint_loanAddr hsub a_pl) $$ Hinv with ⟨%ℓ_fresh, #Haddr_fresh⟩
        imod (llbcInv_alloc_anon_borrowMut hpty_out.to_ownPlainVal hsub) $$ Hinv Haddr_fresh Hcell
          with ⟨%u_out, Hanon_out⟩
        imodintro
        letI : HasMagicSpecs GF RawPtrMutE := { mspecs := rawPtrMagicSpecs }
        iapply (wp_copy_ptr_pl_body (st := st) (E := E) (a := a_pl)
          (Φ := LLBCSharp.IrisWP.funSpecPost E i) hp hret) $$ Hret_sz Hret_sl Hblocks
        iintro !>
        unfold LLBCSharp.IrisWP.funSpecPost
        rw [hi_fd, hv_arg_llbc, hshr_nil]
        simp only [asMutExternOf, ExternFun.ofFnLean, asMutSigOf,
          LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
          LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
          List.map, List.any, List.length,
          Bool.or_false, Bool.or_true, Bool.not_false, ↓reduceIte]
        iexists (.borrowMut ℓ_fresh v_out_llbc), u_out, (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x_out),
          [LLBCSharp.wrapBackClosure [LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)] []
            (fun y =>
              ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
                (.ptrWrite τ (args : PL.Addr) (dataToEraseTy (LLBCSharp.toSymbolicTy τ) y)))], []
        isplitl []
        · ipureintro; exact ⟨rfl, rfl, rfl, .«mut» hnb hpty_out, rfl, .nil⟩
        isplitl []
        · dsimp only [LLBC.Iris.HasValConcretizes]
          iexists a_pl
          isplitl []
          · ipureintro; rfl
          · iexact Haddr_fresh
        isplitl [Hanon_out]; · iexact Hanon_out
        isplitl []; · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
        isplitl [HΨ]; · imodintro; iexact HΨ
        dsimp only [List.zip]
        simp only [List.zipWith_cons_cons, List.zipWith_nil_left]
        isplitr []
        · dsimp only [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt, List.flatMap,
            List.flatten, List.zip, List.zip_cons_cons, List.zip_nil_left, List.filter, List.map,
            Bool.not_false]
          simp only [beq_self_eq_true, ↓reduceIte]
          dsimp only [List.append]
          iapply (asMutBack_concreteAbsInterpG_ty τ hsub ℓ_fresh a_pl _ ?_) $$ Hinv Haddr_fresh
          intro x_loan
          rw [show [LLBCSharp.toDataValD (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)) x_loan] =
              LLBCSharp.toDataTupleD [LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)] x_loan from rfl,
            LLBCSharp.wrapBackClosure_toDataTupleD]
          rfl
        · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-- Soundness of `asMutExtern` (at `τ = .int`). -/
theorem asMut_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E (rawPtrMagicSpecs (GF := GF)) linkedProg asMutExtern := by
  have hfind : linkedProg.fnEnv "as_mut" = some (asMutExternOf .int rfl).fSem := by
    change some asMutExtern.fSem = some (asMutExternOf .int rfl).fSem
    rw [asMutExternOf_int_eq]
  have hs := asMut_externFnBodySound_ty (st := st) (GF := GF) (lp := linkedProg)
    .int rfl hfind hsub
  rwa [← asMutExternOf_int_eq] at hs

end UnsafeImplMatchesITreeSpec

/-!
## 3. Manual Borrow Checking & High-Level `ITree.Iris.wp` Proofs
-/

section ManualBorrowCheckAndHighLevelWPs

theorem main_borrowChecksITree :
    LLBCSharp.BorrowChecksITree linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainDecl) main := by
  refine main_borrow_checks.congr_fnEnv_called (fun fn hmem => ?_)
  have hc : (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns =
      ["from_mut", "as_mut", "as_mut"] := by decide
  rw [hc] at hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · rfl
  · rcases List.mem_cons.mp hmem with rfl | hmem
    · rfl
    · have := List.mem_singleton.mp hmem; subst this; rfl

theorem main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) :=
  main_borrowChecksITree

theorem wp_ptr_alloc {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {τ : LLBC.Ty} (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ))
    (Φ : PL.Addr → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    (∀ a : PL.Addr,
      (∃ v_llbc, ⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_llbc
        (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x)⌝ ∗ plainCells a v_llbc) ={E}=∗ Φ a) ⊢
    wp (rawPtrMagicSpecs (GF := GF)) E
      (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrAlloc τ x)) Φ := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro Hpost
  dsimp only [rawPtrMagicSpecs]
  iapply (wp_hoareAll_trigger (rawPtrMagicSpec (hlc := hlc) (GF := GF)) (RawPtrMutI.ptrAlloc τ x) ())
  dsimp only [rawPtrMagicSpec]
  isplitl []; · ipureintro; trivial
  iexact Hpost

theorem wp_ptr_read {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {τ : LLBC.Ty} {p : PL.Addr}
    {v_llbc : LLBC.Val} (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ))
    (hpty : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_llbc
      (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x))
    (Φ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    plainCells p v_llbc ∗ Φ x ⊢
    wp (rawPtrMagicSpecs (GF := GF)) E
      (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ p)) Φ := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro ⟨Hcell, HΦ⟩
  dsimp only [rawPtrMagicSpecs]
  iapply (wp_hoareAll_trigger (rawPtrMagicSpec (hlc := hlc) (GF := GF)) (RawPtrMutI.ptrRead τ p) (v_llbc, x))
  dsimp only [rawPtrMagicSpec]
  isplitl [Hcell]; · iframe Hcell; ipureintro; exact hpty
  iintro %o %ho
  subst ho
  imodintro
  iexact HΦ

theorem wp_ptr_write {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {τ : LLBC.Ty} {p : PL.Addr} (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ))
    (Φ : Unit → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    ((∃ v_llbc, ⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_llbc
      (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x)⌝ ∗ plainCells p v_llbc) ={E}=∗ Φ ()) ⊢
    wp (rawPtrMagicSpecs (GF := GF)) E
      (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrWrite τ p x)) Φ := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro Hpost
  dsimp only [rawPtrMagicSpecs]
  iapply (wp_hoareAll_trigger (rawPtrMagicSpec (hlc := hlc) (GF := GF)) (RawPtrMutI.ptrWrite τ p x) ())
  dsimp only [rawPtrMagicSpec]
  isplitl []; · ipureintro; trivial
  iintro %u Hpre
  cases u
  iapply Hpost $$ Hpre

theorem wp_from_mut {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} (x : Int)
    (Φ : (PL.Addr × (Unit → ITree (BaseE ⊕ₑ RawPtrMutE) Int)) → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    (∀ a : PL.Addr, plainCells a (.lit (.int x)) ={E}=∗
      Φ (a, fun _ => ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead .int a))) ⊢
    wp (rawPtrMagicSpecs (GF := GF)) E (fromMutFn x) Φ := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro Hpost
  have hwp_eq :
      wp (rawPtrMagicSpecs (GF := GF)) E (fromMutFn x) Φ =
      wp (rawPtrMagicSpecs (GF := GF)) E
        (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (RawPtrMutI.ptrAlloc .int x))
        (fun a => wp (rawPtrMagicSpecs (GF := GF)) E
          (ITree.ret (R := PL.Addr × (Unit → ITree (BaseE ⊕ₑ RawPtrMutE) Int))
            (a, fun _ => ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
              (RawPtrMutI.ptrRead .int a))) Φ) :=
    wp_bind_eq (MSpecs := rawPtrMagicSpecs (GF := GF)) (M := E) _ _ Φ
  rw [hwp_eq]
  iapply (wp_ptr_alloc (τ := .int) x)
  iintro %a ⟨%v_llbc, %hpty, Hcell⟩
  obtain ⟨n, rfl, hveq⟩ := LLBCSharp.IrisWP.OwnPlainValTy.inv_int hpty
  obtain rfl : x = n := by simpa [LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal] using hveq
  rw [wp_ret]
  iapply Hpost $$ %a Hcell

theorem wp_as_mut {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {a : PL.Addr} (x : Int)
    (Φ : (Int × (Int → ITree (BaseE ⊕ₑ RawPtrMutE) Unit)) → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    plainCells a (.lit (.int x)) ∗
      Φ (x, fun y => ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrWrite .int a y)) ⊢
    wp (rawPtrMagicSpecs (GF := GF)) E (asMutFn a) Φ := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro ⟨Hcell, HΦ⟩
  have hwp_eq :
      wp (rawPtrMagicSpecs (GF := GF)) E (asMutFn a) Φ =
      wp (rawPtrMagicSpecs (GF := GF)) E
        (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (RawPtrMutI.ptrRead .int a))
        (fun o => wp (rawPtrMagicSpecs (GF := GF)) E
          (ITree.ret (R := Int × (Int → ITree (BaseE ⊕ₑ RawPtrMutE) Unit))
            (o, fun y => ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
              (RawPtrMutI.ptrWrite .int a y))) Φ) :=
    wp_bind_eq (MSpecs := rawPtrMagicSpecs (GF := GF)) (M := E) _ _ Φ
  rw [hwp_eq]
  iapply (wp_ptr_read (τ := .int) (p := a) x (LLBCSharp.IrisWP.OwnPlainValTy.int x))
  isplitl [Hcell]; · iexact Hcell
  rw [wp_ret]
  imodintro
  iexact HΦ

private theorem wp_bind_ptrAlloc_int {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {R : Type} (x : Int) (k : PL.Addr → ITree (BaseE ⊕ₑ RawPtrMutE) R) (Φ : R → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    (∀ a : PL.Addr, plainCells a (.lit (.int x)) ={E}=∗ wp (rawPtrMagicSpecs (GF := GF)) E (k a) Φ) ⊢
    wp (rawPtrMagicSpecs (GF := GF)) E
      (ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
        (RawPtrMutI.ptrAlloc .int x)) k) Φ := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro Hpost
  rw [wp_bind_eq]
  iapply (wp_ptr_alloc (τ := .int) x)
  iintro %a ⟨%v_llbc, %hpty, Hcell⟩
  obtain ⟨n, rfl, hveq⟩ := LLBCSharp.IrisWP.OwnPlainValTy.inv_int hpty
  obtain rfl : x = n := by simpa [LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal] using hveq
  iapply Hpost $$ %a Hcell

private theorem wp_bind_ptrRead_int {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {R : Type} (p : PL.Addr) (x : Int)
    (k : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy .int) → ITree (BaseE ⊕ₑ RawPtrMutE) R) (Φ : R → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    plainCells p (.lit (.int x)) ∗ wp (rawPtrMagicSpecs (GF := GF)) E (k x) Φ ⊢
    wp (rawPtrMagicSpecs (GF := GF)) E
      (ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
        (RawPtrMutI.ptrRead .int p)) k) Φ := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro ⟨Hcell, Hk⟩
  rw [wp_bind_eq]
  iapply (wp_ptr_read (τ := .int) (p := p) x (LLBCSharp.IrisWP.OwnPlainValTy.int x))
  isplitl [Hcell]; · iexact Hcell
  iexact Hk

private theorem wp_bind_ptrWrite_int {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {R : Type} (p : PL.Addr) (x : Int)
    (k : Unit → ITree (BaseE ⊕ₑ RawPtrMutE) R) (Φ : R → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    (plainCells p (.lit (.int x)) ={E}=∗ wp (rawPtrMagicSpecs (GF := GF)) E (k ()) Φ) ⊢
    wp (rawPtrMagicSpecs (GF := GF)) E
      (ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
        (RawPtrMutI.ptrWrite .int p x)) k) Φ := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro Hpost
  rw [wp_bind_eq]
  iapply (wp_ptr_write (τ := .int) (p := p) x)
  iintro ⟨%v_llbc, %hpty, Hcell⟩
  obtain ⟨n, rfl, hveq⟩ := LLBCSharp.IrisWP.OwnPlainValTy.inv_int hpty
  obtain rfl : x = n := by simpa [LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal] using hveq
  iapply Hpost $$ Hcell

private theorem wp_later_intro {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {R : Type} (t : ITree (BaseE ⊕ₑ RawPtrMutE) R) (Φ : R → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    ▷ wp (rawPtrMagicSpecs (GF := GF)) E t Φ ⊢
    wp (rawPtrMagicSpecs (GF := GF)) E (.later t) Φ := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro H
  rw [wp_later]
  imodintro
  iexact H

private theorem wp_ret_intro {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {R : Type} (r : R) (Φ : R → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    Φ r ⊢ wp (rawPtrMagicSpecs (GF := GF)) E (.ret r) Φ := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro H
  rw [wp_ret]
  imodintro
  iexact H

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF);
    ⊢@{IProp GF} wp (rawPtrMagicSpecs (GF := GF)) ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  dsimp only [main]
  iapply wp_later_intro; iapply BI.later_intro
  iapply (wp_bind_ptrAlloc_int 40)
  iintro %x Hcell
  rcases x with ⟨bi, off⟩
  dsimp only
  imodintro
  iapply wp_later_intro; iapply BI.later_intro
  iapply (wp_bind_ptrRead_int ⟨bi, off⟩ 40)
  isplitl [Hcell]; · iexact Hcell
  rw [show (40 : Int) + 1 = 41 from rfl]
  iapply (wp_bind_ptrWrite_int ⟨bi, off⟩ 41)
  iintro Hcell
  imodintro
  iapply wp_later_intro; iapply BI.later_intro
  iapply (wp_bind_ptrRead_int ⟨bi, off⟩ 41)
  isplitl [Hcell]; · iexact Hcell
  rw [show (41 : Int) + 1 = 42 from rfl]
  iapply (wp_bind_ptrWrite_int ⟨bi, off⟩ 42)
  iintro Hcell
  imodintro
  iapply (wp_bind_ptrRead_int ⟨bi, off⟩ 42)
  isplitl [Hcell]; · iexact Hcell
  simp only [↓reduceIte]
  iapply wp_ret_intro
  ipureintro; trivial

private theorem wp_rawPtr_bind_ptrRead_int_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {M : CoPset} {R : Type} (p : PL.Addr)
    (k : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy .int) → ITree (BaseE ⊕ₑ RawPtrMutE) R)
    (Φ : R → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    wp (rawPtrMagicSpecs (GF := GF)) M
      (ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
        (RawPtrMutI.ptrRead .int p)) k) Φ =
    iprop(|={M}=> ∃ idx : (rawPtrMagicSpec (hlc := hlc) (GF := GF) (.ptrRead .int p)).Idx,
      (rawPtrMagicSpec (hlc := hlc) (GF := GF) (.ptrRead .int p)).Pre idx ∗
      (∀ o, (rawPtrMagicSpec (hlc := hlc) (GF := GF) (.ptrRead .int p)).Post idx o ={M}=∗
        wp (rawPtrMagicSpecs (GF := GF)) M (k o) Φ)) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  dsimp only [LeanDev.ITree.Iris.wp, rawPtrMagicSpecs]
  exact wpWith_hoareAll_bind_trigger_eq _ _ _ _

/-- Order sensitivity: firing `from_mut`'s backward read without owning `plainCells` at `⟨bi, off⟩`
    cannot be proved in `ITree.Iris.wp rawPtrMagicSpecs`. -/
theorem premature_fromMutBack_not_provable (bi off : Nat) :
    ¬ (∀ [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS],
      letI := PL.Iris.PLGS.invGS (hlc := .hasLC) (GF := LLBC.Iris.LLBCS);
      ⊢@{IProp LLBC.Iris.LLBCS}
        wp (rawPtrMagicSpecs (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) ⊤
          (ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
              (.ptrRead .int ⟨bi, off⟩))
            fun z => .ret [LLBCSharp.DataVal.lit (.int z)])
          (fun _ => iprop(⌜True⌝))) := by
  intro h
  refine _root_.Iris.pure_soundness (PROP := IProp LLBC.Iris.LLBCS)
    (_root_.Iris.fupd_soundness .hasLC 0 (E1 := ⊤) (E2 := ⊤)
      (P := iprop(⌜False⌝)) (fun [instInv : _root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] => ?_))
  imod (ghost_map_alloc_empty :
      ⊢@{IProp LLBC.Iris.LLBCS} |==> ∃ γ, γ ↪●MAP (∅ : PL.Iris.FnEnvF PL.FunDecl)) with ⟨%γ_fn, _⟩
  imod (ghost_map_alloc_empty :
      ⊢@{IProp LLBC.Iris.LLBCS} |==> ∃ γ, γ ↪●MAP (∅ : PL.MemF Nat)) with ⟨%γ_sz, _⟩
  imod (ghost_map_alloc_empty :
      ⊢@{IProp LLBC.Iris.LLBCS} |==> ∃ γ, γ ↪●MAP (∅ : PL.Iris.AddrMapF PL.Cell)) with ⟨%γ_cell, Hcells_auth⟩
  imod (ghost_map_alloc_empty :
      ⊢@{IProp LLBC.Iris.LLBCS} |==> ∃ γ, γ ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val)) with ⟨%γ_loc, _⟩
  imod (ghost_map_alloc_empty :
      ⊢@{IProp LLBC.Iris.LLBCS} |==> ∃ γ, γ ↪●MAP (∅ : LLBC.Iris.LoanMapF PL.Addr)) with ⟨%γ_addr, _⟩
  letI instLLBC : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS :=
    { toLLBCGpreS := inferInstance, invGS := instInv,
      fnName := γ_fn, sizeName := γ_sz, cellName := γ_cell,
      locName := γ_loc, addrName := γ_addr }
  have hwp_eq := wp_rawPtr_bind_ptrRead_int_eq (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) (M := ⊤)
    ⟨bi, off⟩ (fun z => ITree.ret [LLBCSharp.DataVal.lit (.int z)]) (fun _ => iprop(⌜True⌝))
  have hwp_ent := Eq.mp (congrArg (fun X => ⊢@{IProp LLBC.Iris.LLBCS} X) hwp_eq) (@h instLLBC)
  imod hwp_ent with ⟨%idx, Hpre, _⟩
  rcases idx with ⟨v_idx, x_idx⟩
  irevert Hpre
  dsimp only [rawPtrMagicSpec]
  iintro ⟨%hpty, Hcell⟩
  obtain ⟨n, rfl, _⟩ := LLBCSharp.IrisWP.OwnPlainValTy.inv_int hpty
  irevert Hcell
  dsimp only [plainCells, LLBC.Iris.valCells, PL.Iris.pointsToCell]
  iintro Hcell
  icases ghost_map_lookup $$ Hcells_auth Hcell with %hlook
  rw [Iris.Std.LawfulPartialMap.get?_empty (M := PL.Iris.AddrMapF)] at hlook
  cases hlook

end ManualBorrowCheckAndHighLevelWPs

/-!
## 4. End-to-End Closed Iris `.NotStuck` Adequacy (`main_adequate`)
-/

section Adequacy

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_unit_of_linkedProg_wp_gen (GF := LLBC.Iris.LLBCS)
    (lp := linkedProg) (sig := mainDecl.sig) ?_ ?_ ?_
    rfl rfl rfl main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) rfl
    (wrapFnToSem_nil_unit_eq (fd := LLBCSharp.toSymbolicFunDecl mainDecl) rfl rfl rfl HEq.rfl)
    (fun [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS] => ?_)
  · decide
  · intro ef hef
    simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, or_false] at hef
    rcases hef with rfl | rfl
    · exact fromMut_wellFormed
    · exact asMut_wellFormed
  · intro fd hfd
    simp only [linkedProg, safeFuns, List.mem_singleton] at hfd
    subst hfd
    exact ⟨LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main, rfl,
      main_borrowChecksSem⟩
  · letI := PL.Iris.PLGS.invGS (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)
    iintro _
    imodintro
    iexists (rawPtrMagicSpecs (GF := LLBC.Iris.LLBCS))
    isplitl []
    · ipureintro
      intro ef hef
      simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, or_false] at hef
      rcases hef with rfl | rfl
      · exact fromMut_externFnBodySound (hlc := .hasLC) (st := .NotStuck) (E := ⊤)
          CoPset.subseteq_top
      · exact asMut_externFnBodySound (hlc := .hasLC) (st := .NotStuck) (E := ⊤)
          CoPset.subseteq_top
    · iapply (wp_main (GF := LLBC.Iris.LLBCS))

end Adequacy

/-- Print the safe `LLBC` program and the linked `PL` program (`safe + extern`). -/
def example_unsafe_raw_ptr_as_mut_from_mut : IO Unit := do
  IO.println "=== unsafe_raw_ptr_as_mut_from_mut ==="
  IO.println s!"Safe LLBC:\n{Prog.toStr safeFuns}\n"
  IO.println s!"Linked PL (safe + extern):\n{PL.Prog.toStr linkedProg.toPLProg}\n"

end LeanDev.LLBC.UnsafeRawPtrAsMutFromMut
