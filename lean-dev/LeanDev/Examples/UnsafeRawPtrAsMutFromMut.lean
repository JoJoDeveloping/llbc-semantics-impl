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
import LeanDev.UnsafeAutomation

namespace LeanDev.LLBC.UnsafeRawPtrAsMutFromMut

open LeanDev.LLBC Ergonomics
open LeanDev.ITree LeanDev.ITree.Iris LeanDev.UnsafeAutomation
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
- **Three-Section / Detached `ownVal` Layout**:
  1. `PlainCells`: `plainCells γt a v := LLBC.Iris.ownValCells γt a v`.
  2. `UnsafeImplMatchesITreeSpec`: `PL.Iris` pointer-copy WP + `fromMut_externFnBodySound_ty` /
     `asMut_externFnBodySound_ty` via `externFnBodySound_of_fnLean` and `LWP γt`.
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
  | .unsafeCell _, a => a
  | .adt _, a => a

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
  | .unsafeCell _, a => a
  | .adt _, a => a

@[simp] theorem toDataValD_eraseTyToData (σ : LLBCSharp.Ty) (x : LLBCSharp.eraseTy σ) :
    LLBCSharp.toDataValD (LLBCSharp.eraseTyData σ) (eraseTyToData σ x) =
      LLBCSharp.toDataVal σ x := by
  induction σ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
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
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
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
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | unsafeCell _ ih =>
    simp only [LLBCSharp.Ty.hasBorrows] at hnb
    simp [LLBCSharp.Ty.mutBorrowDataTysAt, ih hnb]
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

/-- Thread-indexed physical `PL` cell ownership of an owned `LLBC.Val` at address `a : PL.Addr`.
    For `v = .lit (.int x)`, `plainCells γt a (.lit (.int x))` is definitionally `a ↦cell .lit (.int x)`. -/
abbrev plainCells {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (a : PL.Addr) (v : LLBC.Val) : IProp GF :=
  LLBC.Iris.ownValCells γt a v

/-- `HoareMagicSpec` family for the typed `RawPtrMutE` events, indexed by `γt : LLBC.ThreadId`. -/
def rawPtrMagicSpec {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF]
    (γt : LLBC.ThreadId) : (i : RawPtrMutI) → HoareMagicSpec GF RawPtrMutE i
  | .ptrAlloc τ x =>
    { Idx := Unit
      Pre _ := iprop(emp)
      Post _ a := iprop(∃ v_llbc : LLBC.Val,
        ⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_llbc
          (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x)⌝ ∗
        plainCells γt a v_llbc) }
  | .ptrRead τ p =>
    { Idx := LLBC.Val × LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)
      Pre idx := iprop(
        ⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) idx.1
          (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) idx.2)⌝ ∗
        plainCells γt p idx.1)
      Post idx o := iprop(⌜o = idx.2⌝) }
  | .ptrWrite τ p x =>
    { Idx := Unit
      Pre _ := iprop(emp)
      Post _ _ := iprop(∃ v_llbc : LLBC.Val,
        ⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_llbc
          (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x)⌝ ∗
        plainCells γt p v_llbc) }

/-- Thread-indexed `MagicSpecs` family induced by `rawPtrMagicSpec`. -/
def rawPtrMagicSpecs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF]
    (γt : LLBC.ThreadId) : MagicSpecs GF RawPtrMutE :=
  MagicSpecs.ofHoareAll (rawPtrMagicSpec γt)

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
## 1. Detached `ownVal` & `mutLoanTok` Layout

With detached `ownVal γt v vs`, `ownValCells γt a v`, and `ℓ ↦mut[γt] v`, no global invariant is
needed: `from_mut` and `as_mut` extract and re-package `plainCells γt a v := ownValCells γt a v`
synchronously at `ℓ ↦addr a` (minting `ℓ_fresh ↦addr a` via `LLBC.Iris.loanAddrTok_alloc`).
-/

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
  pl_steps
  iexact HΦ

/-- Parametric backward `ConcreteAbsInterpG` for `from_mut<τ>` at `a : PL.Addr`
    (`loansIn = []`, `borrowsOut = [(ℓ_pl, toSymbolicTy τ)]`): consumes `ptrRead τ a` and
    packages detached `ℓ_pl ↦mut[γt] v_out` directly at `ℓ_pl ↦addr a`. -/
private theorem fromMutBack_concreteAbsInterpG_ty {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (τ : LLBC.Ty) (ℓ_pl : LLBC.Loan) (a : PL.Addr)
    (v_back : LLBCSharp.BackClosure RawPtrMutE)
    (hv_eq : ∀ loanHVs, v_back loanHVs =
      ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
        fun z => .ret [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) z]) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ RawPtrMutE { mspecs := rawPtrMagicSpecs γt }
        γt E [] [(ℓ_pl, LLBCSharp.toSymbolicTy τ)] [] [] v_back Bool.true := by
  letI : HasMagicSpecs GF RawPtrMutE := { mspecs := rawPtrMagicSpecs γt }
  iintro #Haddr
  iapply (concreteAbsInterpG_mut_out_only (hlc := hlc) (GF := GF) (Eff := RawPtrMutE)
    γt E ℓ_pl (LLBCSharp.toSymbolicTy τ) a v_back ?_) $$ Haddr
  intro Φ_panic Ψ
  iintro _ Hwp
  irevert Hwp
  dsimp only [wpMWith]
  rw [hv_eq [], show HasMagicSpecs.mspecs = MagicSpecs.ofHoareAll (rawPtrMagicSpec γt) from rfl,
    wpWith_hoareAll_bind_trigger_eq]
  dsimp only [rawPtrMagicSpec]
  iintro Hmagic
  imod Hmagic with ⟨%idx, ⟨%hpty, Hcell⟩, Hpost⟩
  rcases idx with ⟨v_out, x_out⟩
  ispecialize Hpost $$ %x_out []
  · ipureintro; rfl
  imod Hpost with Hcont
  irevert Hcont
  rw [wpWith_ret]
  iintro Hfupd_Ψ
  imod Hfupd_Ψ with HΨ
  imodintro
  iexists LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x_out, v_out
  isplitl []; · ipureintro; exact hpty
  iframe HΨ Hcell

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
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    (γt : LLBC.ThreadId) {E : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) (name : String)
    (x : LLBCSharp.EraseTuple (List.map Prod.snd (fromMutSigOf τ name).toSymbolicStub.params))
    (Φ : LLBCSharp.EraseReturn RawPtrMutE (fromMutSigOf τ name).toSymbolicStub → IProp GF) :
    let x_ty : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) := x
    wpWith (rawPtrMagicSpecs (GF := GF) γt) E Φ_panic (fromMutFnOf τ hnb name x) Φ =
    iprop(|={E}=> ∀ a : PL.Addr,
      (∃ v_llbc, ⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_llbc
        (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x_ty)⌝ ∗ plainCells γt a v_llbc) ={E}=∗
      Φ (a, cast (congrArg (LLBCSharp.EraseBackClosure RawPtrMutE []) (fromMutBackOutTys_eq hnb name))
        (fun (_ : Unit) =>
          ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
            fun z => .ret (eraseTyToData (LLBCSharp.toSymbolicTy τ) z)))) := by
  dsimp only [fromMutFnOf, rawPtrMagicSpecs]
  rw [wpWith_hoareAll_bind_trigger_eq]
  dsimp only [rawPtrMagicSpec]
  let rhs (a : PL.Addr) : IProp GF :=
    Φ (a, cast (congrArg (LLBCSharp.EraseBackClosure RawPtrMutE []) (fromMutBackOutTys_eq hnb name))
      (fun (_ : Unit) =>
        ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
          fun z => .ret (eraseTyToData (LLBCSharp.toSymbolicTy τ) z)))
  have hret (a : PL.Addr) :
      wpWith (MagicSpecs.ofHoareAll (E := RawPtrMutE) (rawPtrMagicSpec (hlc := hlc) (GF := GF) γt))
        E Φ_panic
        (.ret (R := LLBCSharp.EraseReturn RawPtrMutE (fromMutSigOf τ name).toSymbolicStub)
          (a, cast (congrArg (LLBCSharp.EraseBackClosure RawPtrMutE []) (fromMutBackOutTys_eq hnb name))
            (fun (_ : Unit) =>
              ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
                fun z => .ret (eraseTyToData (LLBCSharp.toSymbolicTy τ) z)))) Φ =
      iprop(|={E}=> rhs a) :=
    wpWith_ret _ Φ
  have h1 (a : PL.Addr) :
      wpWith (MagicSpecs.ofHoareAll (E := RawPtrMutE) (rawPtrMagicSpec (hlc := hlc) (GF := GF) γt))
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
      wpWith (MagicSpecs.ofHoareAll (E := RawPtrMutE) (rawPtrMagicSpec (hlc := hlc) (GF := GF) γt))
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
theorem fromMut_externFnBodySound_ty {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg RawPtrMutE}
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) {name : String}
    (hfind_sem : lp.fnEnv name = some (fromMutExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF :=
      LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    ExternFnBodySound st (rawPtrMagicSpecs (GF := GF)) lp (fromMutExternOf τ hnb name) := by
  refine externFnBodySound_unary_mut (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := @rawPtrMagicSpecs hlc GF (LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf)
      instBase.toPLGS.invGS)
    (lp := lp) (ef := fromMutExternOf τ hnb name) (fLean := fromMutFnOf τ hnb name)
    (hfind_sem := hfind_sem) (hbody := ?_)
  intro instGS γt E _ i _ hi_fd x ℓ_pl v_in_llbc a _ hv_arg_llbc _ hshr_nil hplain_in
    calleeEnv b_r localBlocks' retBlock hlen_lb henv
  letI := instGS
  have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
  subst hlb_nil
  have hr : calleeEnv "r" = some b_r := by
    simpa [PL.lookupVarBlock, fromMutExternOf, ExternFun.ofFnLean, fromMutPLDeclOf] using henv "r"
  have hret : calleeEnv "ret" = some retBlock := by
    simpa [PL.lookupVarBlock, fromMutExternOf, ExternFun.ofFnLean, fromMutPLDeclOf] using henv "ret"
  dsimp only [fromMutExternOf, ExternFun.ofFnLean, fromMutPLDeclOf]
  simp only [List.map_nil, List.zip_nil_left, List.replicate, PL.Iris.ownBlocks_nil]
  iintro #Hprog #Hall #Haddr Hcell Hwp Hret_sz Hret_sl Hbr_sz Hbr_sl _
  iclear Hprog Hall
  iapply LLBC.Iris.fupd_lwp
  irevert Hwp
  have hwp_eq :
      letI := instBase.toPLGS.invGS
      wpWith (rawPtrMagicSpecs (GF := GF) γt) E i.Φ_panic
        (fromMutFnOf τ hnb name (cast (by simp [LLBC.FunSig.toSymbolicStub, fromMutSigOf, LLBCSharp.toSymbolicTy]) x))
        (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData (fromMutSigOf τ name).toSymbolicStub res)) =
      iprop(|={E}=> ∀ a_1 : PL.Addr,
        (∃ v_llbc,
          ⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_llbc
            (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x)⌝ ∗ plainCells γt a_1 v_llbc) ={E}=∗
        i.Ψ_itree (LLBCSharp.wrapReturnData (fromMutSigOf τ name).toSymbolicStub
          (a_1, cast (congrArg (LLBCSharp.EraseBackClosure RawPtrMutE []) (fromMutBackOutTys_eq hnb name))
            (fun (_ : Unit) =>
              ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a_1))
                fun z => .ret (eraseTyToData (LLBCSharp.toSymbolicTy τ) z))))) := by
    letI : _root_.Iris.InvGS_gen hlc GF := instBase.toPLGS.invGS
    erw [wpWith_fromMutFnOf (hlc := hlc) (GF := GF), cast_eq]
  rw [hwp_eq]
  iintro Hpost
  have hfupd_conv : ∀ (inv1 inv2 : _root_.Iris.InvGS_gen hlc GF), inv1 = inv2 →
      ∀ (P : _root_.Iris.InvGS_gen hlc GF → IProp GF),
        (letI := inv1; iprop(|={E}=> P inv1)) ⊢ (letI := inv2; iprop(|={E}=> P inv2)) := by
    rintro inv1 _ rfl P; iintro H; iexact H
  let instInvGS : _root_.Iris.InvGS_gen hlc GF :=
    (@PL.Iris.instIrisGS_PL hlc GF instGS.toLLBCBaseGS.toPLGS).invGS
  letI := instInvGS
  icases (hfupd_conv instBase.toPLGS.invGS instInvGS rfl fun inv =>
    letI := inv
    iprop(∀ a_1 : PL.Addr,
      (∃ v_llbc,
        ⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_llbc
          (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x)⌝ ∗ plainCells γt a_1 v_llbc) ={E}=∗
      i.Ψ_itree (LLBCSharp.wrapReturnData (fromMutSigOf τ name).toSymbolicStub
        (a_1, cast (congrArg (LLBCSharp.EraseBackClosure RawPtrMutE []) (fromMutBackOutTys_eq hnb name))
          (fun (_ : Unit) =>
            ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a_1))
              fun z => .ret (eraseTyToData (LLBCSharp.toSymbolicTy τ) z)))))) $$ Hpost with Hpost'
  imod Hpost' with Hpost'
  have hcell_eq : @LLBC.Iris.ownValCells hlc GF instGS γt a v_in_llbc =
      @plainCells hlc GF (LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf) γt a v_in_llbc := rfl
  irevert Hcell; rw [hcell_eq]; iintro Hcell
  ispecialize Hpost' $$ %a [Hcell]
  · iexists v_in_llbc; iframe Hcell; ipureintro; exact hplain_in
  imod Hpost' with Hfupd_Ψ
  irevert Hfupd_Ψ
  rw [wrapReturnData_fromMut_eq hnb name a]
  iintro Hfupd_Ψ
  imodintro
  ihave Hpl_res :
    (@PL.Iris.blockSize hlc GF instGS.toLLBCBaseGS.toPLGS retBlock (.own 1) 1 ∗
     @PL.Iris.pointsToSlice hlc GF instGS.toLLBCBaseGS.toPLGS ⟨retBlock, 0⟩ (.own 1) [PL.Cell.bot] ∗
     @PL.Iris.ownBlocks hlc GF instGS.toLLBCBaseGS.toPLGS [(b_r, [.ptr a])])
    $$ [Hret_sz Hret_sl Hbr_sz Hbr_sl]
  · unfold PL.Iris.ownBlocks
    rw [show instGS.toLLBCBaseGS.toPLGS = instBase.toPLGS from rfl, PL.Iris.ownBlocks_nil]
    iframe Hret_sz Hret_sl Hbr_sz Hbr_sl
  icases Hpl_res with ⟨Hret_sz, Hret_sl, Hbr_blocks⟩
  iapply LLBC.Iris.lwp_of_wp
  iapply (@wp_copy_ptr_pl_body hlc st E GF instGS.toLLBCBaseGS.toPLGS
    calleeEnv "r" b_r retBlock a _ hr hret) $$ Hret_sz Hret_sl Hbr_blocks
  iintro !>
  let msRaw : @LeanDev.ITree.Iris.HasMagicSpecs hlc GF instInvGS RawPtrMutE :=
    { mspecs := @rawPtrMagicSpecs hlc GF (LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf)
        instBase.toPLGS.invGS γt }
  iapply (@extern_post_mut_0 hlc GF instGS RawPtrMutE msRaw γt E lp.toSymbolicProg i
    [.ptr a] 0 (.rawPtr a.blockId a.offset) (.rawPtr a.blockId a.offset)
    (fun _ => ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
      fun z => .ret [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) z])
    (by simp [hi_fd, fromMutExternOf, ExternFun.ofFnLean, fromMutSigOf, LLBC.FunSig.toSymbolicStub])
    (by simp [hi_fd, fromMutExternOf, ExternFun.ofFnLean, fromMutSigOf,
      LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.Ty.hasMutBorrows])
    (by simp [hi_fd, fromMutExternOf, ExternFun.ofFnLean, fromMutSigOf,
      LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof])
    rfl rfl
    (by simp [hi_fd, fromMutExternOf, ExternFun.ofFnLean, fromMutSigOf,
      LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBC.Val.sizeof, LLBCSharp.Ty.sizeof])
    (by simp only [hi_fd, fromMutExternOf, ExternFun.ofFnLean, fromMutSigOf,
          LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
        exact .plain rfl (.rawPtr a.blockId a.offset _))
    (by simp [hi_fd, fromMutExternOf, ExternFun.ofFnLean, fromMutSigOf,
      LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcShrLeaves])) $$
    [] [Hfupd_Ψ]
  · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    isplitl []; · ipureintro; rcases a with ⟨bi, off⟩; rfl
    · ipureintro; trivial
  · imodintro; iexact Hfupd_Ψ
  · rw [hi_fd, hv_arg_llbc, hshr_nil]
    dsimp only [fromMutExternOf, ExternFun.ofFnLean, fromMutSigOf,
      LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip, List.zipWith, List.flatMap, List.flatten, List.filter]
    simp only [beq_self_eq_true, ↓reduceIte, Bool.not_false]
    have hnil_app : ([(ℓ_pl, LLBCSharp.toSymbolicTy τ)].append [] : List (LLBC.Loan × LLBCSharp.Ty)) =
        [(ℓ_pl, LLBCSharp.toSymbolicTy τ)] := rfl
    rw [hnil_app]
    have hback : ⊢@{IProp GF}
        (@LLBC.Iris.loanAddrTok hlc GF instBase.toLLBCBaseGpreS ℓ_pl a) -∗
        @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF instGS RawPtrMutE msRaw γt E
          [] [(ℓ_pl, LLBCSharp.toSymbolicTy τ)] [] []
          (fun _ => ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ a))
            fun z => .ret [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) z]) Bool.true :=
      @fromMutBack_concreteAbsInterpG_ty hlc E GF instGS γt τ ℓ_pl a _ (fun _ => rfl)
    iapply hback $$ Haddr

/-- Soundness of `fromMutExtern` (at `τ = .int`). -/
theorem fromMut_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] :
    let _ : LLBC.Iris.LLBCGS hlc GF :=
      LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf
    ExternFnBodySound st (rawPtrMagicSpecs (GF := GF)) linkedProg fromMutExtern := by
  have hfind : linkedProg.fnEnv "from_mut" = some (fromMutExternOf .int rfl).fSem := by
    change some fromMutExtern.fSem = some (fromMutExternOf .int rfl).fSem
    rw [fromMutExternOf_int_eq]
  have hs := fromMut_externFnBodySound_ty (st := st) (GF := GF) (lp := linkedProg)
    .int rfl hfind
  rwa [← fromMutExternOf_int_eq] at hs

/-- Parametric backward `ConcreteAbsInterpG` for `as_mut<τ>` at `a : PL.Addr`
    (`loansIn = [(ℓ_fresh, toSymbolicTy τ)]`, `borrowsOut = []`): unpacks `plainCells γt a v_loan_llbc`
    from detached `ℓ_fresh ↦mut[γt] v_loan_llbc` and feeds it to `ptrWrite τ a`. -/
private theorem asMutBack_concreteAbsInterpG_ty {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (τ : LLBC.Ty) (ℓ_fresh : LLBC.Loan) (a : PL.Addr)
    (v_back : LLBCSharp.BackClosure RawPtrMutE)
    (hv_eq : ∀ x_loan : LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)),
      v_back [LLBCSharp.toDataValD (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)) x_loan] =
        ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
            (.ptrWrite τ a (dataToEraseTy (LLBCSharp.toSymbolicTy τ) x_loan)))
          fun _ => .ret []) :
    ⊢@{IProp GF}
      (ℓ_fresh ↦addr a) -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ RawPtrMutE { mspecs := rawPtrMagicSpecs γt }
        γt E [(ℓ_fresh, LLBCSharp.toSymbolicTy τ)] [] [] [] v_back Bool.true := by
  letI : HasMagicSpecs GF RawPtrMutE := { mspecs := rawPtrMagicSpecs γt }
  iintro #Haddr
  iapply (concreteAbsInterpG_mut_in_only (hlc := hlc) (GF := GF) (Eff := RawPtrMutE)
    γt E ℓ_fresh (LLBCSharp.toSymbolicTy τ) a v_back ?_) $$ Haddr
  intro hv_in v_loan_llbc Φ_panic Ψ hpty_loan
  obtain ⟨x_loan, rfl⟩ := LLBCSharp.exists_of_dataValHasTy hpty_loan.valHasType
  iintro _ Hcell Hwp
  irevert Hwp
  dsimp only [wpMWith]
  rw [hv_eq x_loan, show HasMagicSpecs.mspecs = MagicSpecs.ofHoareAll (rawPtrMagicSpec γt) from rfl,
    wpWith_hoareAll_bind_trigger_eq]
  dsimp only [rawPtrMagicSpec]
  iintro Hmagic
  imod Hmagic with ⟨%_, _, Hpost⟩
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
  iexact HΨ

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
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    (γt : LLBC.ThreadId) {E : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) (name : String)
    (a : LLBCSharp.EraseTuple (List.map Prod.snd (asMutSigOf τ name).toSymbolicStub.params))
    (Φ : LLBCSharp.EraseReturn RawPtrMutE (asMutSigOf τ name).toSymbolicStub → IProp GF) :
    let a_pl : PL.Addr := a
    wpWith (rawPtrMagicSpecs (GF := GF) γt) E Φ_panic (asMutFnOf τ hnb name a) Φ ⊢
    iprop(|={E}=> ∃ (v_llbc : LLBC.Val) (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)),
      (⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_llbc
        (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x)⌝ ∗ plainCells γt a_pl v_llbc) ∗
      iprop(|={E}=>
        Φ (x, cast (congrArg (fun xs => LLBCSharp.EraseBackClosure RawPtrMutE xs []) (asMutBackInTys_eq hnb name))
          (fun y =>
            ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
              (.ptrWrite τ a_pl (dataToEraseTy (LLBCSharp.toSymbolicTy τ) y)))))) := by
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
      wpWith (MagicSpecs.ofHoareAll (E := RawPtrMutE) (rawPtrMagicSpec (hlc := hlc) (GF := GF) γt))
        E Φ_panic
        (.ret (R := LLBCSharp.EraseReturn RawPtrMutE (asMutSigOf τ name).toSymbolicStub)
          (x, cast (congrArg (fun xs => LLBCSharp.EraseBackClosure RawPtrMutE xs []) (asMutBackInTys_eq hnb name))
            (fun y =>
              ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
                (.ptrWrite τ a (dataToEraseTy (LLBCSharp.toSymbolicTy τ) y))))) Φ =
      iprop(|={E}=> rhs) :=
    wpWith_ret _ Φ
  have h1 :
      wpWith (MagicSpecs.ofHoareAll (E := RawPtrMutE) (rawPtrMagicSpec (hlc := hlc) (GF := GF) γt))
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
theorem asMut_externFnBodySound_ty {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg RawPtrMutE}
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) {name : String}
    (hfind_sem : lp.fnEnv name = some (asMutExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF :=
      LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    ExternFnBodySound st (rawPtrMagicSpecs (GF := GF)) lp (asMutExternOf τ hnb name) := by
  refine externFnBodySound_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := @rawPtrMagicSpecs hlc GF (LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf)
      instBase.toPLGS.invGS)
    (lp := lp) (ef := asMutExternOf τ hnb name) (fLean := asMutFnOf τ hnb name)
    (hfind_sem := hfind_sem) (hbody := ?_)
  intro instGS γt E _ i _ hi_fd x vs_in v_arg_llbc _ hv_arg_llbc _ hshr_nil hplain_in
    calleeEnv b_p localBlocks' retBlock hlen_lb henv
  letI := instGS
  cases hplain_in with
  | rawPtr _ _ _ =>
    have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
    subst hlb_nil
    have hp : calleeEnv "p" = some b_p := by
      simpa [PL.lookupVarBlock, asMutExternOf, ExternFun.ofFnLean, asMutPLDeclOf] using henv "p"
    have hret : calleeEnv "ret" = some retBlock := by
      simpa [PL.lookupVarBlock, asMutExternOf, ExternFun.ofFnLean, asMutPLDeclOf] using henv "ret"
    dsimp only [asMutExternOf, ExternFun.ofFnLean, asMutPLDeclOf]
    simp only [List.map_nil, List.zip_nil_left, List.replicate, PL.Iris.ownBlocks_nil]
    iintro #Hprog #Hall Hown0 Hwp Hret_sz Hret_sl Hbp_sz Hbp_sl _
    iclear Hprog Hall
    irevert Hown0; unfold LLBC.Iris.ownVal; dsimp only [LLBC.Iris.HasValConcretizes]
    iintro ⟨%hvs_eq, _⟩
    subst hvs_eq
    let a_pl : PL.Addr := ⟨(x : PL.Addr).blockId, (x : PL.Addr).offset⟩
    irevert Hbp_sz Hbp_sl; dsimp only [List.length]; iintro Hbp_sz Hbp_sl
    iapply LLBC.Iris.fupd_lwp
    irevert Hwp; erw [cast_eq]; iintro Hwp
    icases (@wpWith_asMutFnOf hlc GF instGS instBase.toPLGS.invGS γt E i.Φ_panic τ hnb name x _) $$ Hwp with Hwp'
    irevert Hwp'
    iintro Hwp'
    have hfupd_conv : ∀ (inv1 inv2 : _root_.Iris.InvGS_gen hlc GF), inv1 = inv2 →
        ∀ (P : _root_.Iris.InvGS_gen hlc GF → IProp GF),
          (letI := inv1; iprop(|={E}=> P inv1)) ⊢ (letI := inv2; iprop(|={E}=> P inv2)) := by
      rintro inv1 _ rfl P; iintro H; iexact H
    let instInvGS : _root_.Iris.InvGS_gen hlc GF :=
      (@PL.Iris.instIrisGS_PL hlc GF instGS.toLLBCBaseGS.toPLGS).invGS
    letI := instInvGS
    icases (hfupd_conv instBase.toPLGS.invGS instInvGS rfl fun inv =>
      letI := inv
      iprop(∃ (v_llbc : LLBC.Val) (x_1 : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)),
        (⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_llbc
          (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x_1)⌝ ∗ plainCells γt x v_llbc) ∗
        (|={E}=>
          i.Ψ_itree (LLBCSharp.wrapReturnData (asMutSigOf τ name).toSymbolicStub
            (x_1, cast (congrArg (fun xs => LLBCSharp.EraseBackClosure RawPtrMutE xs []) (asMutBackInTys_eq hnb name))
              (fun y => ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
                (.ptrWrite τ x (dataToEraseTy (LLBCSharp.toSymbolicTy τ) y)))))))) $$ Hwp' with Hwp''
    imod Hwp'' with ⟨%v_out_llbc, %x_out, ⟨%hpty_out, Hcell⟩, Hfupd_Ψ⟩
    imod Hfupd_Ψ with HΨ
    irevert HΨ; rw [wrapReturnData_asMut_eq hnb name x x_out]; iintro HΨ
    imod (@LLBC.Iris.loanAddrTok_alloc hlc GF instGS.toLLBCBaseGS.toLLBCBaseGpreS a_pl)
      with ⟨%ℓ_fresh, #Haddr_fresh⟩
    imodintro
    ihave Hpl_res :
      (@PL.Iris.blockSize hlc GF instGS.toLLBCBaseGS.toPLGS retBlock (.own 1) 1 ∗
       @PL.Iris.pointsToSlice hlc GF instGS.toLLBCBaseGS.toPLGS ⟨retBlock, 0⟩ (.own 1) [PL.Cell.bot] ∗
       @PL.Iris.ownBlocks hlc GF instGS.toLLBCBaseGS.toPLGS [(b_p, [.ptr a_pl])])
      $$ [Hret_sz Hret_sl Hbp_sz Hbp_sl]
    · unfold PL.Iris.ownBlocks
      rw [show instGS.toLLBCBaseGS.toPLGS = instBase.toPLGS from rfl, PL.Iris.ownBlocks_nil]
      iframe Hret_sz Hret_sl Hbp_sz Hbp_sl
    icases Hpl_res with ⟨Hret_sz, Hret_sl, Hbp_blocks⟩
    iapply LLBC.Iris.lwp_of_wp
    iapply (@wp_copy_ptr_pl_body hlc st E GF instGS.toLLBCBaseGS.toPLGS
      calleeEnv "p" b_p retBlock a_pl _ hp hret) $$ Hret_sz Hret_sl Hbp_blocks
    iintro !>
    let msRaw : @LeanDev.ITree.Iris.HasMagicSpecs hlc GF instInvGS RawPtrMutE :=
      { mspecs := @rawPtrMagicSpecs hlc GF (LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf)
          instBase.toPLGS.invGS γt }
    iapply (@extern_post_mut_0 hlc GF instGS RawPtrMutE msRaw γt E lp.toSymbolicProg i
      [.ptr a_pl] 0 (.borrowMut ℓ_fresh v_out_llbc)
      (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x_out)
      (LLBCSharp.wrapBackClosure [LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)] []
        (fun y =>
          ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
            (.ptrWrite τ (x : PL.Addr) (dataToEraseTy (LLBCSharp.toSymbolicTy τ) y))))
      (by simp [hi_fd, asMutExternOf, ExternFun.ofFnLean, asMutSigOf, LLBC.FunSig.toSymbolicStub])
      (by simp [hi_fd, asMutExternOf, ExternFun.ofFnLean, asMutSigOf,
        LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.hasMutSignature,
        LLBCSharp.Ty.hasMutBorrows])
      (by simp [hi_fd, asMutExternOf, ExternFun.ofFnLean, asMutSigOf,
        LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof])
      hpty_out.to_ownPlainVal.isLLBC rfl
      (by simp [hi_fd, asMutExternOf, ExternFun.ofFnLean, asMutSigOf,
        LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBC.Val.sizeof, LLBCSharp.Ty.sizeof])
      (by simp only [hi_fd, asMutExternOf, ExternFun.ofFnLean, asMutSigOf,
            LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
          exact .«mut» hnb hpty_out)
      (by simp [hi_fd, asMutExternOf, ExternFun.ofFnLean, asMutSigOf,
        LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcShrLeaves])) $$
      [Hcell] [HΨ]
    · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      isplitl []
      · iexists a_pl; iframe Haddr_fresh; ipureintro; rfl
      · iexists a_pl; iframe Haddr_fresh
        have hcell_eq : @plainCells hlc GF (LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf)
            γt x v_out_llbc =
            @LLBC.Iris.ownValCells hlc GF instGS γt a_pl v_out_llbc := rfl
        irevert Hcell; rw [hcell_eq]; iintro Hcell; iexact Hcell
    · imodintro; iexact HΨ
    · rw [hi_fd, hv_arg_llbc, hshr_nil]
      dsimp only [asMutExternOf, ExternFun.ofFnLean, asMutSigOf,
        LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
        LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
        List.map, List.zip, List.zipWith, List.flatMap, List.flatten, List.filter]
      simp only [beq_self_eq_true, ↓reduceIte, Bool.not_false]
      have hnil_app : ([].append [] : List (LLBC.Loan × LLBCSharp.Ty)) = [] := rfl
      rw [hnil_app]
      have hback : ⊢@{IProp GF}
          (@LLBC.Iris.loanAddrTok hlc GF instGS.toLLBCBaseGS.toLLBCBaseGpreS ℓ_fresh a_pl) -∗
          @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF instGS RawPtrMutE msRaw γt E
            [(ℓ_fresh, LLBCSharp.toSymbolicTy τ)] [] [] []
            (LLBCSharp.wrapBackClosure [LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)] [] fun y =>
              ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
                (.ptrWrite τ (x : PL.Addr) (dataToEraseTy (LLBCSharp.toSymbolicTy τ) y))) Bool.true :=
        @asMutBack_concreteAbsInterpG_ty hlc E GF instGS γt τ ℓ_fresh a_pl _
          (fun x_loan => by
            rw [show [LLBCSharp.toDataValD (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)) x_loan] =
                LLBCSharp.toDataTupleD [LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)] x_loan from rfl,
              LLBCSharp.wrapBackClosure_toDataTupleD]
            rfl)
      iapply hback $$ Haddr_fresh

/-- Soundness of `asMutExtern` (at `τ = .int`). -/
theorem asMut_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] :
    let _ : LLBC.Iris.LLBCGS hlc GF :=
      LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf
    ExternFnBodySound st (rawPtrMagicSpecs (GF := GF)) linkedProg asMutExtern := by
  have hfind : linkedProg.fnEnv "as_mut" = some (asMutExternOf .int rfl).fSem := by
    change some asMutExtern.fSem = some (asMutExternOf .int rfl).fSem
    rw [asMutExternOf_int_eq]
  have hs := asMut_externFnBodySound_ty (st := st) (GF := GF) (lp := linkedProg)
    .int rfl hfind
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
    (γt : LLBC.ThreadId) {E : CoPset} {τ : LLBC.Ty}
    (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ))
    (Φ : PL.Addr → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    (∀ a : PL.Addr,
      (∃ v_llbc, ⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_llbc
        (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x)⌝ ∗ plainCells γt a v_llbc) ={E}=∗ Φ a) ⊢
    wp (rawPtrMagicSpecs (GF := GF) γt) E
      (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrAlloc τ x)) Φ := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro Hpost
  dsimp only [rawPtrMagicSpecs]
  iapply (wp_hoareAll_trigger (rawPtrMagicSpec (hlc := hlc) (GF := GF) γt) (RawPtrMutI.ptrAlloc τ x) ())
  dsimp only [rawPtrMagicSpec]
  isplitl []; · ipureintro; trivial
  iexact Hpost

theorem wp_ptr_read {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) {E : CoPset} {τ : LLBC.Ty} {p : PL.Addr}
    {v_llbc : LLBC.Val} (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ))
    (hpty : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_llbc
      (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x))
    (Φ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    plainCells γt p v_llbc ∗ Φ x ⊢
    wp (rawPtrMagicSpecs (GF := GF) γt) E
      (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead τ p)) Φ := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro ⟨Hcell, HΦ⟩
  dsimp only [rawPtrMagicSpecs]
  iapply (wp_hoareAll_trigger (rawPtrMagicSpec (hlc := hlc) (GF := GF) γt) (RawPtrMutI.ptrRead τ p) (v_llbc, x))
  dsimp only [rawPtrMagicSpec]
  isplitl [Hcell]; · iframe Hcell; ipureintro; exact hpty
  iintro %o %ho
  subst ho
  imodintro
  iexact HΦ

theorem wp_ptr_write {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) {E : CoPset} {τ : LLBC.Ty} {p : PL.Addr}
    (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ))
    (Φ : Unit → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    ((∃ v_llbc, ⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_llbc
      (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x)⌝ ∗ plainCells γt p v_llbc) ={E}=∗ Φ ()) ⊢
    wp (rawPtrMagicSpecs (GF := GF) γt) E
      (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrWrite τ p x)) Φ := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro Hpost
  dsimp only [rawPtrMagicSpecs]
  iapply (wp_hoareAll_trigger (rawPtrMagicSpec (hlc := hlc) (GF := GF) γt) (RawPtrMutI.ptrWrite τ p x) ())
  dsimp only [rawPtrMagicSpec]
  isplitl []; · ipureintro; trivial
  iintro %u Hpre
  cases u
  iapply Hpost $$ Hpre

theorem wp_from_mut {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) {E : CoPset} (x : Int)
    (Φ : (PL.Addr × (Unit → ITree (BaseE ⊕ₑ RawPtrMutE) Int)) → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    (∀ a : PL.Addr, plainCells γt a (.lit (.int x)) ={E}=∗
      Φ (a, fun _ => ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrRead .int a))) ⊢
    wp (rawPtrMagicSpecs (GF := GF) γt) E (fromMutFn x) Φ := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro Hpost
  have hwp_eq :
      wp (rawPtrMagicSpecs (GF := GF) γt) E (fromMutFn x) Φ =
      wp (rawPtrMagicSpecs (GF := GF) γt) E
        (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (RawPtrMutI.ptrAlloc .int x))
        (fun a => wp (rawPtrMagicSpecs (GF := GF) γt) E
          (ITree.ret (R := PL.Addr × (Unit → ITree (BaseE ⊕ₑ RawPtrMutE) Int))
            (a, fun _ => ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
              (RawPtrMutI.ptrRead .int a))) Φ) :=
    wp_bind_eq (MSpecs := rawPtrMagicSpecs (GF := GF) γt) (M := E) _ _ Φ
  rw [hwp_eq]
  iapply (wp_ptr_alloc (τ := .int) γt x)
  iintro %a ⟨%v_llbc, %hpty, Hcell⟩
  obtain ⟨n, rfl, hveq⟩ := LLBCSharp.IrisWP.OwnPlainValTy.inv_int hpty
  obtain rfl : x = n := by simpa [LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal] using hveq
  rw [wp_ret]
  iapply Hpost $$ %a Hcell

theorem wp_as_mut {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) {E : CoPset} {a : PL.Addr} (x : Int)
    (Φ : (Int × (Int → ITree (BaseE ⊕ₑ RawPtrMutE) Unit)) → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    plainCells γt a (.lit (.int x)) ∗
      Φ (x, fun y => ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (.ptrWrite .int a y)) ⊢
    wp (rawPtrMagicSpecs (GF := GF) γt) E (asMutFn a) Φ := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro ⟨Hcell, HΦ⟩
  have hwp_eq :
      wp (rawPtrMagicSpecs (GF := GF) γt) E (asMutFn a) Φ =
      wp (rawPtrMagicSpecs (GF := GF) γt) E
        (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) (RawPtrMutI.ptrRead .int a))
        (fun o => wp (rawPtrMagicSpecs (GF := GF) γt) E
          (ITree.ret (R := Int × (Int → ITree (BaseE ⊕ₑ RawPtrMutE) Unit))
            (o, fun y => ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
              (RawPtrMutI.ptrWrite .int a y))) Φ) :=
    wp_bind_eq (MSpecs := rawPtrMagicSpecs (GF := GF) γt) (M := E) _ _ Φ
  rw [hwp_eq]
  iapply (wp_ptr_read (τ := .int) (p := a) γt x (LLBCSharp.IrisWP.OwnPlainValTy.int x))
  isplitl [Hcell]; · iexact Hcell
  rw [wp_ret]
  imodintro
  iexact HΦ

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF);
    ⊢@{IProp GF} wp (rawPtrMagicSpecs (GF := GF) γt) ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  have hbind : ∀ {e : RawPtrMutI} {k : RawPtrMutE.O e → ITree (BaseE ⊕ₑ RawPtrMutE) Unit}
      {Φ : Unit → IProp GF},
      (|={⊤}=> ∃ idx : (rawPtrMagicSpec (GF := GF) γt e).Idx,
        (rawPtrMagicSpec (GF := GF) γt e).Pre idx ∗
        (∀ o, (rawPtrMagicSpec (GF := GF) γt e).Post idx o ={⊤}=∗
          wp (rawPtrMagicSpecs (GF := GF) γt) ⊤ (k o) Φ)) ⊢
      wp (rawPtrMagicSpecs (GF := GF) γt) ⊤
        (ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE) e) k) Φ := by
    intro e k Φ
    dsimp only [rawPtrMagicSpecs]
    rw [wp_hoareAll_bind_trigger_eq]
  dsimp only [main]
  itree_steps
  iapply hbind; dsimp only [rawPtrMagicSpec]
  imodintro; iexists (); isplitl []; · ipureintro; trivial
  iintro %x ⟨%v₀, %hpty₀, Hcell⟩
  rcases x with ⟨bi, off⟩
  obtain ⟨_, rfl, hveq₀⟩ := LLBCSharp.IrisWP.OwnPlainValTy.inv_int hpty₀
  dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal] at hveq₀
  cases hveq₀
  imodintro; itree_steps
  iapply hbind; dsimp only [rawPtrMagicSpec]
  imodintro; iexists (.lit (.int 40), (40 : Int))
  isplitl [Hcell]; · iframe Hcell; ipureintro; exact .int 40
  iintro %o %ho; subst ho; imodintro
  rw [show (40 : Int) + 1 = 41 from rfl]
  iapply hbind; dsimp only [rawPtrMagicSpec]
  imodintro; iexists (); isplitl []; · ipureintro; trivial
  iintro %u ⟨%v₁, %hpty₁, Hcell⟩; cases u
  obtain ⟨_, rfl, hveq₁⟩ := LLBCSharp.IrisWP.OwnPlainValTy.inv_int hpty₁
  dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal] at hveq₁
  cases hveq₁
  imodintro; itree_steps
  iapply hbind; dsimp only [rawPtrMagicSpec]
  imodintro; iexists (.lit (.int 41), (41 : Int))
  isplitl [Hcell]; · iframe Hcell; ipureintro; exact .int 41
  iintro %o %ho; subst ho; imodintro
  rw [show (41 : Int) + 1 = 42 from rfl]
  iapply hbind; dsimp only [rawPtrMagicSpec]
  imodintro; iexists (); isplitl []; · ipureintro; trivial
  iintro %u ⟨%v₂, %hpty₂, Hcell⟩; cases u
  obtain ⟨_, rfl, hveq₂⟩ := LLBCSharp.IrisWP.OwnPlainValTy.inv_int hpty₂
  dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal] at hveq₂
  cases hveq₂
  imodintro; itree_steps
  iapply hbind; dsimp only [rawPtrMagicSpec]
  imodintro; iexists (.lit (.int 42), (42 : Int))
  isplitl [Hcell]; · iframe Hcell; ipureintro; exact .int 42
  iintro %o %ho; subst ho; imodintro
  simp only [↓reduceIte]
  itree_steps

private theorem wp_rawPtr_bind_ptrRead_int_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) {M : CoPset} {R : Type} (p : PL.Addr)
    (k : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy .int) → ITree (BaseE ⊕ₑ RawPtrMutE) R)
    (Φ : R → IProp GF) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    wp (rawPtrMagicSpecs (GF := GF) γt) M
      (ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
        (RawPtrMutI.ptrRead .int p)) k) Φ =
    iprop(|={M}=> ∃ idx : (rawPtrMagicSpec (hlc := hlc) (GF := GF) γt (.ptrRead .int p)).Idx,
      (rawPtrMagicSpec (hlc := hlc) (GF := GF) γt (.ptrRead .int p)).Pre idx ∗
      (∀ o, (rawPtrMagicSpec (hlc := hlc) (GF := GF) γt (.ptrRead .int p)).Post idx o ={M}=∗
        wp (rawPtrMagicSpecs (GF := GF) γt) M (k o) Φ)) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  dsimp only [LeanDev.ITree.Iris.wp, rawPtrMagicSpecs]
  exact wpWith_hoareAll_bind_trigger_eq _ _ _ _

/-- Order sensitivity: firing `from_mut`'s backward read without owning `plainCells` at `⟨bi, off⟩`
    cannot be proved in `ITree.Iris.wp rawPtrMagicSpecs`. -/
theorem premature_fromMutBack_not_provable (bi off : Nat) :
    ¬ (∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] (γt : LLBC.ThreadId),
      letI : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS :=
        LLBC.Iris.LLBCGS.ofBase LLBC.Iris.SemAdtEnv.empty LLBC.Iris.WellFormedSemAdtEnv.empty;
      letI := PL.Iris.PLGS.invGS (hlc := .hasLC) (GF := LLBC.Iris.LLBCS);
      ⊢@{IProp LLBC.Iris.LLBCS}
        wp (rawPtrMagicSpecs (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) γt) ⊤
          (ITree.bind (ITree.trigger (E₁ := RawPtrMutE) (E₂ := BaseE ⊕ₑ RawPtrMutE)
              (.ptrRead .int ⟨bi, off⟩))
            fun z => .ret [LLBCSharp.DataVal.lit (.int z)])
          (fun _ => iprop(⌜True⌝))) := by
  intro h
  refine _root_.Iris.pure_soundness (PROP := IProp LLBC.Iris.LLBCS)
    (_root_.Iris.fupd_soundness .hasLC 0 (E1 := ⊤) (E2 := ⊤)
      (P := iprop(⌜False⌝)) (fun [instInv : _root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] => ?_))
  imod (PL.Iris.plGhost_init_empty_names (GF := LLBC.Iris.LLBCS) ∅)
    with ⟨%γ_fn, %γ_sz, %γ_cell, Hσ, _⟩
  letI instBase : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS :=
    { toLLBCBaseGpreS := inferInstance, invGS := instInv,
      fnName := γ_fn, sizeName := γ_sz, cellName := γ_cell }
  letI instLLBC : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS :=
    LLBC.Iris.LLBCGS.ofBase LLBC.Iris.SemAdtEnv.empty LLBC.Iris.WellFormedSemAdtEnv.empty
  imod (LLBC.Iris.llbcThread_alloc_empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) with ⟨%γt, _⟩
  have hwp_eq := wp_rawPtr_bind_ptrRead_int_eq (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) γt (M := ⊤)
    ⟨bi, off⟩ (fun z => ITree.ret [LLBCSharp.DataVal.lit (.int z)]) (fun _ => iprop(⌜True⌝))
  have hwp_ent : ⊢@{IProp LLBC.Iris.LLBCS} |={⊤}=>
      ∃ idx : (rawPtrMagicSpec (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) γt (.ptrRead .int ⟨bi, off⟩)).Idx,
        (rawPtrMagicSpec (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) γt (.ptrRead .int ⟨bi, off⟩)).Pre idx ∗
        (∀ o, (rawPtrMagicSpec (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) γt (.ptrRead .int ⟨bi, off⟩)).Post idx o ={⊤}=∗
          wp (rawPtrMagicSpecs (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) γt) ⊤
            (ITree.ret [LLBCSharp.DataVal.lit (.int o)]) (fun _ => iprop(⌜True⌝))) :=
    Eq.mp (congrArg (fun X => ⊢@{IProp LLBC.Iris.LLBCS} X) hwp_eq) (@h instBase γt)
  imod hwp_ent with ⟨%idx, Hpre, _⟩
  rcases idx with ⟨v_idx, x_idx⟩
  irevert Hpre
  dsimp only [rawPtrMagicSpec]
  iintro ⟨%hpty, Hcell⟩
  obtain ⟨n, rfl, _⟩ := LLBCSharp.IrisWP.OwnPlainValTy.inv_int hpty
  irevert Hcell
  dsimp only [plainCells, LLBC.Iris.ownValCells]
  iintro Hcell
  have hcell_eq : @PL.Iris.pointsToCell .hasLC LLBC.Iris.LLBCS instLLBC.toLLBCBaseGS.toPLGS
      ⟨bi, off⟩ (.own 1) (.lit (PL.compileLit (.int n))) =
      @PL.Iris.pointsToCell .hasLC LLBC.Iris.LLBCS instBase.toPLGS
      ⟨bi, off⟩ (.own 1) (.lit (PL.compileLit (.int n))) := rfl
  irevert Hcell
  rw [hcell_eq]
  iintro Hcell
  ihave Hσ' : @PL.Iris.PLStateInterp .hasLC LLBC.Iris.LLBCS instBase.toPLGS
      { fns := ∅, heap := ∅ } $$ [Hσ]
  · iexact Hσ
  icases @PL.Iris.plStateInterp_cell_lookup .hasLC LLBC.Iris.LLBCS instBase.toPLGS
      { fns := ∅, heap := ∅ } ⟨bi, off⟩ (.own 1) (.lit (PL.compileLit (.int n))) $$ Hσ' Hcell
    with ⟨%mcs, %mc, %hlook, -⟩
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
  refine pl_adequate_unit_of_linked_thread_itree_wp
    (lp := linkedProg) (sig := mainDecl.sig) ?_ ?_ ?_
    (fun [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] =>
      letI : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS :=
        LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf
      rawPtrMagicSpecs (hlc := .hasLC) (GF := LLBC.Iris.LLBCS))
    ?_ rfl rfl rfl main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) rfl
    (wrapFnToSem_nil_unit_eq (fd := LLBCSharp.toSymbolicFunDecl mainDecl) rfl rfl rfl HEq.rfl)
    (fun [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] γt =>
      letI : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS :=
        LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf
      wp_main γt)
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
  · intro _ ef hef
    simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, or_false] at hef
    rcases hef with rfl | rfl
    · exact fromMut_externFnBodySound
    · exact asMut_externFnBodySound

end Adequacy

/-- Print the safe `LLBC` program and the linked `PL` program (`safe + extern`). -/
def example_unsafe_raw_ptr_as_mut_from_mut : IO Unit := do
  IO.println "=== unsafe_raw_ptr_as_mut_from_mut ==="
  IO.println s!"Safe LLBC:\n{Prog.toStr safeFuns}\n"
  IO.println s!"Linked PL (safe + extern):\n{PL.Prog.toStr linkedProg.toPLProg}\n"

end LeanDev.LLBC.UnsafeRawPtrAsMutFromMut
