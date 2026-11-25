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

namespace LeanDev.LLBC.UnsafeRawPtrAsRefFromRef

open LeanDev.LLBC Ergonomics
open LeanDev.ITree LeanDev.ITree.Iris LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

/-!
# Case Study: Unsafe Shared Raw Pointers (`from_ref` + `as_ref`) with Fractional `PL` Permissions

Verifies unsafe Rust-style shared raw-pointer conversions `from_ref<'0, T>(&'0 T) -> *mut T` and
`as_ref<'0, T>(*mut T) -> &'0 T` (parametrically in Section 2 for any borrow-free `T`, and
linked end-to-end at `T = int` against a safe `LLBC` client `main` creating **two concurrently
live shared borrows** from the same raw pointer before ending them and mutating the underlying
local) down to a closed Iris `.NotStuck` adequacy theorem (`main_adequate`):

- **Why `from_ref` and `as_ref` opt into `() -> ()` backward closures (`emitBack = true`)**:
  Safe shared-borrow functions (`id_shr<'0>(&'0 int) -> &'0 int`) omit backward closures and can
  release `rawShrTokBag shrOut` without executing a backward `ITree` (`pureShr = true`). By contrast,
  unsafe `from_ref<'0>(&'0 T) -> *mut T` hands a positive fraction `q : Qp` of its physical `PL`
  points-to out to the `ITree` specification while `'0` is live, so it can only reassemble
  `rawShrTokBag shrOut` when `'0` ends by running its `() -> ()` backward `ITree` (`emitBack = true`,
  `pureShr = false`).
- **Ghost-state-free design via direct `(q : Qp, v_llbc : LLBC.Val)` passing**:
  Because `ITree` events and Lean backward closures can carry arbitrary Lean types (not just
  `Nat`s), `shrAlloc` and `shrRead` pass `(q : Qp, v_llbc : LLBC.Val)` directly into the backward
  closures `fromRefBackFnOf` and `asRefBackFnOf`, requiring **zero** extra ghost functors beyond
  standard `LLBC.Iris.LLBCGS` / `LLBC.Iris.LLBCS`! The high-level specs `wp_from_ref` and
  `wp_as_ref` expose **only** standard fractional `PL` cell ownership `a ↦cell{.own q} .lit (.int x)`
  (`Fractional` splitting `q = q.half + q.half` across concurrent `as_ref` borrows).

### File Organization
- **Definitions**: Typed `RawPtrShrE` effect (`shrAlloc`, `shrFree`, `shrRead`, `shrRelease`)
  carrying `(q : Qp, v : LLBC.Val)` directly, parametric `from_ref<τ>` / `as_ref<τ>` signatures
  (`emitBack := true`), `PL` bodies, and native `ITree` models (`ExternFun.ofFnLean`), fractional
  `shrPlainCells` & `HoareMagicSpec` family (`shrPtrMagicSpecs`) over standard `LLBC.Iris.LLBCGS`,
  safe client (`mainDecl`), and `#compile_llbc` synthesis (`linkedProg`).
- **2. Unsafe `PL` Implementations Match `ITree` Specs**: `PL.Iris` pointer-copy WP, backward
  `ConcreteAbsInterpG` proofs (`pureShr = false`), and parametric `fromRef_externFnBodySound_ty`
  & `asRef_externFnBodySound_ty` for arbitrary borrow-free `τ : LLBC.Ty` (instantiated at `.int`)
  with detached `ownVal γt`, `shrLoanTokFrac γt`, and `loanAddrTok_alloc` + `shrLoanTok_addr_equiv`.
- **3. Manual Borrow-Checking & High-Level `ITree` WPs**: `main_borrowChecksSem`, ghost-state-free
  composable specs `wp_from_ref` & `wp_as_ref`, `wp_main` (with two concurrent `as_ref` borrows
  followed by exclusive mutation), and order-sensitivity (`premature_fromRefBack_not_provable`).
- **4. Connecting to Adequacy**: Closed `.NotStuck` adequacy (`main_adequate` at `LLBC.Iris.LLBCS`)
  via `pl_adequate_unit_of_linked_thread_itree_wp` and runnable summary
  (`example_unsafe_raw_ptr_as_ref_from_ref`).
-/

/-! ## Program & Specification Definitions -/

section Definitions

/-- Parametric external `LLBC` signature: `fn from_ref<'0>(r : &'0 τ) -> *mut τ` (`emitBack = true`). -/
def fromRefSigOf (τ : LLBC.Ty) (name : String := "from_ref") : LLBC.FunSig :=
  { name := name
    regions := [0]
    params := [("r", .ref 0 τ)]
    retTy := .rawPtr τ
    emitBack := Bool.true }

/-- `PL` implementation of `from_ref`: 1-word pointer copy (`ret := copy r 1; return`),
    independent of `τ` because `&'0 τ` and `*mut τ` are both 1-cell pointers in `PL`. -/
abbrev fromRefPLDeclOf (name : String := "from_ref") : PL.FunDecl :=
  { name := name
    params := ["r"]
    locals := []
    retVar := "ret"
    retSz := 1
    body := .seq (.assign (.var "ret") (.op (.copy (.var "r") 1))) .ret }

/-- Parametric external `LLBC` signature: `fn as_ref<'0>(p : *mut τ) -> &'0 τ` (`emitBack = true`). -/
def asRefSigOf (τ : LLBC.Ty) (name : String := "as_ref") : LLBC.FunSig :=
  { name := name
    regions := [0]
    params := [("p", .rawPtr τ)]
    retTy := .ref 0 τ
    emitBack := Bool.true }

/-- `PL` implementation of `as_ref`: 1-word pointer copy (`ret := copy p 1; return`). -/
abbrev asRefPLDeclOf (name : String := "as_ref") : PL.FunDecl :=
  { name := name
    params := ["p"]
    locals := []
    retVar := "ret"
    retSz := 1
    body := .seq (.assign (.var "ret") (.op (.copy (.var "p") 1))) .ret }

/-- Typed custom `ITree` effect for unsafe shared raw pointers (`from_ref` and `as_ref`).
    Carries `τ : LLBC.Ty`, `p : PL.Addr`, `q : Qp`, `v : LLBC.Val`, and `LLBCSharp.eraseTy`
    directly in Lean's type system without ghost-map tickets or untyped integer encodings. -/
inductive RawPtrShrI : Type where
  | shrAlloc   (τ : LLBC.Ty) (v : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ))
  | shrFree    (τ : LLBC.Ty) (p : PL.Addr) (q : Qp) (v : LLBC.Val)
  | shrRead    (τ : LLBC.Ty) (p : PL.Addr)
  | shrRelease (τ : LLBC.Ty) (p : PL.Addr) (q : Qp) (v : LLBC.Val)

@[reducible] def RawPtrShrO : RawPtrShrI → Type
  | .shrAlloc _ _       => PL.Addr × Qp × LLBC.Val
  | .shrFree _ _ _ _    => Unit
  | .shrRead τ _        => LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) × Qp × LLBC.Val
  | .shrRelease _ _ _ _ => Unit

/-- Typed `ITree` effect for shared raw-pointer primitives. -/
abbrev RawPtrShrE : Effect := ⟨RawPtrShrI, RawPtrShrO⟩

theorem mutBorrowDataTysAt_eq_nil_of_hasBorrows_false {σ : LLBCSharp.Ty}
    (hnb : σ.hasBorrows = Bool.false) (ρ : LLBC.RegionVar) :
    σ.mutBorrowDataTysAt ρ = [] := by
  induction σ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | unsafeCell τ ih =>
    simp only [LLBCSharp.Ty.hasBorrows] at hnb
    simpa [LLBCSharp.Ty.mutBorrowDataTysAt] using ih hnb
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [LLBCSharp.Ty.mutBorrowDataTysAt, ih₀ hnb.1, ih₁ hnb.2]
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem fromRefBackOutTys_eq {τ : LLBC.Ty}
    (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    ([] : List LLBCSharp.DataTy) =
      (((fromRefSigOf τ name).toSymbolicStub.params.map Prod.snd).flatMap
        (fun τ' => τ'.mutBorrowDataTysAt 0)) := by
  simp [fromRefSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.mutBorrowDataTysAt, mutBorrowDataTysAt_eq_nil_of_hasBorrows_false hnb]

private theorem asRefBackInTys_eq {τ : LLBC.Ty}
    (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    ([] : List LLBCSharp.DataTy) =
      ((asRefSigOf τ name).toSymbolicStub.retTy.mutBorrowDataTysAt 0) := by
  simp [asRefSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.mutBorrowDataTysAt, mutBorrowDataTysAt_eq_nil_of_hasBorrows_false hnb]

/-- Backward `ITree` action produced by `from_ref<τ>` at `(p, q, v)`. -/
abbrev fromRefBackFnOf (τ : LLBC.Ty) (p : PL.Addr) (q : Qp) (v : LLBC.Val) :
    ITree (BaseE ⊕ₑ RawPtrShrE) Unit :=
  ITree.trigger (E₁ := RawPtrShrE) (E₂ := BaseE ⊕ₑ RawPtrShrE) (.shrFree τ p q v)

/-- Backward `ITree` action produced by `as_ref<τ>` on `(p, q, v)`. -/
abbrev asRefBackFnOf (τ : LLBC.Ty) (p : PL.Addr) (q : Qp) (v : LLBC.Val) :
    ITree (BaseE ⊕ₑ RawPtrShrE) Unit :=
  ITree.trigger (E₁ := RawPtrShrE) (E₂ := BaseE ⊕ₑ RawPtrShrE) (.shrRelease τ p q v)

/-- Parametric typed `ITree` model of `from_ref<τ>` using `RawPtrShrE`. -/
def fromRefFnOf (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "from_ref") :
    LLBCSharp.FnLean RawPtrShrE (fromRefSigOf τ name).toSymbolicStub :=
  fun x =>
    ITree.bind (ITree.trigger (E₁ := RawPtrShrE) (E₂ := BaseE ⊕ₑ RawPtrShrE) (.shrAlloc τ x))
      fun res =>
        .ret (res.1,
          cast (congrArg (LLBCSharp.EraseBackClosure RawPtrShrE []) (fromRefBackOutTys_eq hnb name))
            (fun (_ : Unit) => fromRefBackFnOf τ res.1 res.2.1 res.2.2))

/-- Parametric typed `ITree` model of `as_ref<τ>` using `RawPtrShrE`. -/
def asRefFnOf (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "as_ref") :
    LLBCSharp.FnLean RawPtrShrE (asRefSigOf τ name).toSymbolicStub :=
  fun p =>
    ITree.bind (ITree.trigger (E₁ := RawPtrShrE) (E₂ := BaseE ⊕ₑ RawPtrShrE) (.shrRead τ p))
      fun res =>
        .ret (res.1,
          cast (congrArg (fun xs => LLBCSharp.EraseBackClosure RawPtrShrE xs [])
              (asRefBackInTys_eq hnb name))
            (fun (_ : Unit) => asRefBackFnOf τ p res.2.1 res.2.2))

abbrev fromRefExternOf (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "from_ref") : ExternFun RawPtrShrE :=
  ExternFun.ofFnLean (fromRefSigOf τ name) (fromRefPLDeclOf name) (fromRefFnOf τ hnb name)

abbrev asRefExternOf (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "as_ref") : ExternFun RawPtrShrE :=
  ExternFun.ofFnLean (asRefSigOf τ name) (asRefPLDeclOf name) (asRefFnOf τ hnb name)

abbrev fromRefSig : LLBC.FunSig := fromRefSigOf .int
abbrev fromRefPLDecl : PL.FunDecl := fromRefPLDeclOf
abbrev asRefSig : LLBC.FunSig := asRefSigOf .int
abbrev asRefPLDecl : PL.FunDecl := asRefPLDeclOf

/-- Concrete `T = int` `ITree` model of `from_ref`, cast-free for `#compile_llbc` and WP proofs. -/
def fromRefFn : LLBCSharp.FnLean RawPtrShrE fromRefSig.toSymbolicStub :=
  fun x =>
    ITree.bind (ITree.trigger (E₁ := RawPtrShrE) (E₂ := BaseE ⊕ₑ RawPtrShrE) (.shrAlloc .int x))
      fun res => .ret (res.1, fun _ => fromRefBackFnOf .int res.1 res.2.1 res.2.2)

/-- Concrete `T = int` `ITree` model of `as_ref`, cast-free for `#compile_llbc` and WP proofs. -/
def asRefFn : LLBCSharp.FnLean RawPtrShrE asRefSig.toSymbolicStub :=
  fun p =>
    ITree.bind (ITree.trigger (E₁ := RawPtrShrE) (E₂ := BaseE ⊕ₑ RawPtrShrE) (.shrRead .int p))
      fun res => .ret (res.1, fun _ => asRefBackFnOf .int p res.2.1 res.2.2)

def fromRefExtern : ExternFun RawPtrShrE :=
  ExternFun.ofFnLean fromRefSig fromRefPLDecl fromRefFn

def asRefExtern : ExternFun RawPtrShrE :=
  ExternFun.ofFnLean asRefSig asRefPLDecl asRefFn

private theorem fromRefFnOf_int_eq : fromRefFnOf .int rfl = fromRefFn := by
  funext x; dsimp only [fromRefFnOf, fromRefFn]; congr 1

private theorem asRefFnOf_int_eq : asRefFnOf .int rfl = asRefFn := by
  funext p; dsimp only [asRefFnOf, asRefFn]; congr 1

/-- Fractional read-only physical `PL` cell ownership of a plain `LLBC.Val` at `a : PL.Addr`.
    At `v = .lit (.int x)`, `shrPlainCells γt q a (.lit (.int x))` reduces definitionally to
    `a ↦cell{.own q} .lit (.int x)`. -/
abbrev shrPlainCells {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (q : Qp) (a : PL.Addr) (v : LLBC.Val) : IProp GF :=
  LLBC.Iris.shrValCells γt q a v

/-- `HoareMagicSpec` family for the typed `RawPtrShrE` events (`shrAlloc`, `shrFree`, `shrRead`,
    and `shrRelease`), tracking fractional `shrPlainCells` with zero extra ghost state. -/
def shrPtrMagicSpec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] (γt : LLBC.ThreadId) :
    (i : RawPtrShrI) → HoareMagicSpec GF RawPtrShrE i
  | .shrAlloc τ x =>
    { Idx := Unit
      Pre _ := iprop(emp)
      Post _ o := iprop(
        ⌜LLBCSharp.IrisWP.ShrPlainValTy (LLBCSharp.toSymbolicTy τ) o.2.2
            (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x)⌝ ∗
        shrPlainCells γt o.2.1 o.1 o.2.2) }
  | .shrFree τ p q v_llbc =>
    { Idx := Unit
      Pre _ := iprop(
        ⌜v_llbc.sizeof = τ.sizeof⌝ ∗
        shrPlainCells γt q p v_llbc)
      Post _ _ := iprop(emp) }
  | .shrRead τ p =>
    { Idx := Qp × LLBC.Val × LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)
      Pre idx := iprop(
        ⌜LLBCSharp.IrisWP.ShrPlainValTy (LLBCSharp.toSymbolicTy τ) idx.2.1
            (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) idx.2.2)⌝ ∗
        shrPlainCells γt idx.1 p idx.2.1)
      Post idx o := iprop(⌜o = (idx.2.2, idx.1, idx.2.1)⌝) }
  | .shrRelease _ p q v_llbc =>
    { Idx := Unit
      Pre _ := iprop(emp)
      Post _ _ := iprop(shrPlainCells γt q p v_llbc) }

/-- `MagicSpecs` instance induced by `shrPtrMagicSpec`. -/
def shrPtrMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] (γt : LLBC.ThreadId) :
    MagicSpecs GF RawPtrShrE :=
  MagicSpecs.ofHoareAll (shrPtrMagicSpec γt)

/-!
Safe `LLBC` client program:
```rust
extern fn from_ref<'0>(r: &'0 int) -> *mut int;
extern fn as_ref<'0>(p: *mut int) -> &'0 int;

fn main() {
    let mut x: int = 21;
    let rx: &'0 int = &x;
    let p: *mut int = from_ref(move rx);
    let r1: &'0 int = as_ref(copy p);
    let r2: &'0 int = as_ref(copy p);       // r1 and r2 are concurrently live!
    let sum: int = *r1 + *r2;               // 21 + 21 = 42
    // End r1 & A_as_ref_1 and r2 & A_as_ref_2 first, then A_from_ref & x's shared loan:
    x = sum + 1;                            // 42 + 1 = 43
    assert!(x == 43);
}
```
-/

def X_M : TypedVar := Var.of "x" .int
def RX_M : TypedVar := Var.of "rx" (.ref 0 .int)
def P_M : TypedVar := Var.of "p" (.rawPtr .int)
def R1_M : TypedVar := Var.of "r1" (.ref 0 .int)
def R2_M : TypedVar := Var.of "r2" (.ref 0 .int)
def SUM_M : TypedVar := Var.of "sum" .int
def C_M : TypedVar := Var.of "c" .bool
def RET_M : TypedVar := Var.of "ret" .unit

def mainDecl : LLBC.FunDecl :=
  { name := "main"
    regions := [0]
    params := []
    locals := [X_M.decl, RX_M.decl, P_M.decl, R1_M.decl, R2_M.decl, SUM_M.decl, C_M.decl]
    retVar := RET_M
    retTy := .unit
    body := seq [
      X_M.assign_to (i 21),
      RX_M.assign_to (X_M.borrowed Shr),
      call P_M "from_ref" [RX_M.moved],
      call R1_M "as_ref" [P_M.copied],
      call R2_M "as_ref" [P_M.copied],
      SUM_M.assign_to (R1_M.deref.copied.add R2_M.deref.copied),
      X_M.assign_to (SUM_M.copied.add (i 1)),
      C_M.assign_to (X_M.copied.eq (i 43)),
      assert_ C_M.copied,
      RET_M.assign_to u,
      ret
    ] }

def safeFuns : LLBC.Prog := [mainDecl]

def externFuns : List (ExternFun RawPtrShrE) := [fromRefExtern, asRefExtern]

def externFnEnv : LLBCSharp.FnEnv RawPtrShrE :=
  LLBCSharp.buildFnEnv
    [("from_ref", fromRefExtern.fSem), ("as_ref", asRefExtern.fSem)]
    fun _ => none

def symProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ externFuns.map (fun ef => ef.sig.toSymbolicStub)

/-- Manual region-abstraction ending schedule for `main`:
    after reading `sum = *r1 + *r2` while both `r1` (`ℓ = 1`, `absId = 2`) and `r2` (`ℓ = 2`,
    `absId = 3`) are concurrently live, and before mutating `x = sum + 1`:
    1. End `r1` and `A_as_ref_1` (`shrRelease` #1, returning `q.half`),
    2. End `r2` and `A_as_ref_2` (`shrRelease` #2, returning `q.half`),
    3. End `A_from_ref` (`absId = 1`, `shrFree` consuming `q.half + q.half = q`) and
       end `x`'s shared borrow & loan (`ℓ = 0`), unfreezing `x` for exclusive mutation! -/
def mainManualReorg : LLBCSharp.Stmt → List LLBCSharp.ReorgStep
  | .assign (.var "x" _) (.binop .add _ _) =>
      [.endShrBor 1, .endShrLoan 1, .endAbs 2,
       .endShrBor 2, .endShrLoan 2, .endAbs 3,
       .endAbs 1, .endShrBor 0, .endShrLoan 0]
  | _ => []

#compile_llbc (eff := RawPtrShrE) (fnEnv := externFnEnv) (reorg := mainManualReorg)
  symProg (LLBCSharp.toSymbolicFunDecl mainDecl)

def safeFnEnv : LLBCSharp.FnEnv RawPtrShrE :=
  LLBCSharp.buildFnEnv
    [("main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main)]
    fun _ => none

def linkedProg : LinkedProg RawPtrShrE :=
  { externFuns := externFuns
    safeFuns := safeFuns
    safeFnEnv := safeFnEnv }

end Definitions

/-!
## 2. Unsafe `PL` Implementations Match `ITree` Specs (`ExternFnBodySound`)

Verifies `fromRefExternOf τ` and `asRefExternOf τ` parametrically for **any** borrow-free
`(τ : LLBC.Ty)` (`(toSymbolicTy τ).hasBorrows = Bool.false`) against `shrPtrMagicSpecs`, then
instantiates at `τ = .int`. Notice how `ConcreteAbsInterpG`'s `wpM`-free first conjunct has
`pureShr = !emitBack = Bool.false` and is discharged vacuously (`iintro %h; cases h`)!
-/

section UnsafeImplMatchesITreeSpec

private theorem fromRefExternOf_int_eq : fromRefExternOf .int rfl = fromRefExtern := by
  simp only [fromRefExternOf, fromRefExtern, fromRefSig, fromRefPLDecl,
    ExternFun.ofFnLean, fromRefFnOf_int_eq]

private theorem asRefExternOf_int_eq : asRefExternOf .int rfl = asRefExtern := by
  simp only [asRefExternOf, asRefExtern, asRefSig, asRefPLDecl,
    ExternFun.ofFnLean, asRefFnOf_int_eq]

private theorem wrapBackClosure_cast {E : LeanDev.ITree.Effect}
    {inTys outTys outTys' : List LLBCSharp.DataTy} (h : outTys = outTys')
    (b : LLBCSharp.EraseBackClosure E inTys outTys) (inVals : List LLBCSharp.DataVal) :
    LLBCSharp.wrapBackClosure inTys outTys'
      (cast (congrArg (LLBCSharp.EraseBackClosure E inTys) h) b) inVals =
      LLBCSharp.wrapBackClosure inTys outTys b inVals := by
  subst h; rfl

private theorem wrapBackClosure_cast_in {E : LeanDev.ITree.Effect}
    {inTys inTys' outTys : List LLBCSharp.DataTy} (h : inTys = inTys')
    (b : LLBCSharp.EraseBackClosure E inTys outTys) (inVals : List LLBCSharp.DataVal) :
    LLBCSharp.wrapBackClosure inTys' outTys
      (cast (congrArg (fun xs => LLBCSharp.EraseBackClosure E xs outTys) h) b) inVals =
      LLBCSharp.wrapBackClosure inTys outTys b inVals := by
  subst h; rfl

theorem fromRef_wellFormed : fromRefExtern.WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;> decide

theorem asRef_wellFormed : asRefExtern.WellFormed := by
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

/-- Parametric backward `ConcreteAbsInterpG` (`pureShr = false`) for `fromRefBackFnOf`:
    evaluates `shrFree` directly at `(a, q, v_in_llbc)` and reassembles
    `rawShrTok γt ℓ_pl F.toShrFrac v_in_llbc` with zero ticket ghost state. -/
private theorem fromRefBack_concreteAbsInterpG_ty {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (τ : LLBC.Ty) (ℓ_pl : LLBC.Loan) (a : PL.Addr)
    (F : LLBCSharp.IrisWP.PosFrac) (q : Qp) (v_in_llbc : LLBC.Val)
    (v_back : LLBCSharp.BackClosure RawPtrShrE)
    (hv_eq : ∀ loanHVs, v_back loanHVs =
      ITree.bind (fromRefBackFnOf τ a q v_in_llbc) fun _ => .ret []) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF);
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      ((ℓ_pl ↦shr[γt]{q} v_in_llbc) -∗ LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_pl F.toShrFrac v_in_llbc) -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ RawPtrShrE { mspecs := shrPtrMagicSpecs γt }
        γt E [] [] [] [(ℓ_pl, F.toShrFrac, v_in_llbc)] v_back Bool.false := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  letI : HasMagicSpecs GF RawPtrShrE := { mspecs := shrPtrMagicSpecs γt }
  iintro #Haddr Hrem
  iapply (concreteAbsInterpG_shr_release (hlc := hlc) (GF := GF) (Eff := RawPtrShrE)
    γt E ℓ_pl F q a v_in_llbc v_back ?_) $$ Haddr Hrem
  intro Φ_panic Ψ
  iintro Hwp
  irevert Hwp
  dsimp only [wpMWith]
  erw [hv_eq [], wpWith_hoareAll_bind_trigger_eq]
  dsimp only [shrPtrMagicSpec]
  iintro Hmagic
  imod Hmagic with ⟨%_, ⟨%_, Hcells⟩, Hpost⟩
  ispecialize Hpost $$ %() [//]
  imod Hpost with Hcont
  irevert Hcont
  rw [wpWith_ret]
  iintro Hfupd_Ψ
  imod Hfupd_Ψ with HΨ
  imodintro
  iframe HΨ Hcells

/-- Parametric soundness of `fromRefExternOf τ hnb name` for **any** borrow-free
    `τ : LLBC.Ty` (`(toSymbolicTy τ).hasBorrows = Bool.false`). -/
theorem fromRef_externFnBodySound_ty {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg RawPtrShrE}
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) {name : String}
    (hfind_sem : lp.fnEnv name = some (fromRefExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF :=
      LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    ExternFnBodySound st (shrPtrMagicSpecs (GF := GF)) lp (fromRefExternOf τ hnb name) := by
  refine externFnBodySound_unary_shr (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := @shrPtrMagicSpecs hlc GF (LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf)
      instBase.toPLGS.invGS)
    (lp := lp) (ef := fromRefExternOf τ hnb name) (fLean := fromRefFnOf τ hnb name)
    (hfind_sem := hfind_sem) (hbody := ?_)
  intro instGS γt E _ i _ hi_fd x ℓ_pl F_in q v_in_llbc a _ hv_arg_llbc _ hshr_eq hplain_in _
    calleeEnv b_r localBlocks' retBlock hlen_lb henv
  letI := instGS
  have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
  subst hlb_nil
  have hr : calleeEnv "r" = some b_r := by
    simpa [PL.lookupVarBlock, fromRefExternOf, ExternFun.ofFnLean, fromRefPLDeclOf] using henv "r"
  have hret : calleeEnv "ret" = some retBlock := by
    simpa [PL.lookupVarBlock, fromRefExternOf, ExternFun.ofFnLean, fromRefPLDeclOf] using henv "ret"
  dsimp only [fromRefExternOf, ExternFun.ofFnLean, fromRefPLDeclOf]
  simp only [List.map_nil, List.zip_nil_left, List.replicate, PL.Iris.ownBlocks_nil]
  iintro #Hprog #Hall #Haddr Hcells Hrem Hwp Hret_sz Hret_sl Hbr_sz Hbr_sl _
  iclear Hprog Hall
  iapply LLBC.Iris.fupd_lwp
  irevert Hwp
  dsimp only [fromRefFnOf]
  erw [cast_eq, wpWith_hoareAll_bind_trigger_eq]
  dsimp only [shrPtrMagicSpec]
  let instInvGS : _root_.Iris.InvGS_gen hlc GF :=
    (@PL.Iris.instIrisGS_PL hlc GF instGS.toLLBCBaseGS.toPLGS).invGS
  have hinv_eq : ∀ P : IProp GF,
      (letI := instBase.toPLGS.invGS; iprop(|={E}=> P)) =
      (letI := instInvGS; iprop(|={E}=> P)) := fun _ => rfl
  rw (occs := .pos [1]) [hinv_eq]
  iintro Hmagic
  imod Hmagic with ⟨%_, _, Hpost⟩
  have hcell_eq : @LLBC.Iris.shrValCells hlc GF instGS γt q a v_in_llbc =
      @shrPlainCells hlc GF (LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf) γt q a v_in_llbc := rfl
  irevert Hcells; rw [hcell_eq]; iintro Hcells
  ispecialize Hpost $$ %(a, q, v_in_llbc) [Hcells]
  · iframe Hcells; ipureintro; exact hplain_in
  irevert Hpost; rw [hinv_eq]; erw [wpWith_ret]; iintro Hcont; imod Hcont with Hfupd_Ψ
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
  let instMSpecs : @HasMagicSpecs hlc GF instInvGS RawPtrShrE :=
    { mspecs := @shrPtrMagicSpecs hlc GF (LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf)
        instBase.toPLGS.invGS γt }
  letI := instMSpecs
  iapply LLBC.Iris.lwp_of_wp
  iapply (@wp_copy_ptr_pl_body hlc st E GF instGS.toLLBCBaseGS.toPLGS
    calleeEnv "r" b_r retBlock a _ hr hret) $$ Hret_sz Hret_sl Hbr_blocks
  iintro !>
  have hout_eq : ([] : List LLBCSharp.DataTy) =
      List.flatMap (fun τ' => LLBCSharp.Ty.mutBorrowDataTysAt 0 τ')
        [LLBCSharp.Ty.ref 0 (LLBCSharp.toSymbolicTy τ)] := by
    simpa [fromRefSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy] using
      fromRefBackOutTys_eq hnb name
  have hwrap :
      LLBCSharp.wrapReturnData (fromRefSigOf τ name).toSymbolicStub
        (a, cast (congrArg (LLBCSharp.EraseBackClosure RawPtrShrE []) (fromRefBackOutTys_eq hnb name))
          (fun (_ : Unit) => fromRefBackFnOf τ a q v_in_llbc)) =
      (.rawPtr a.blockId a.offset,
        [LLBCSharp.wrapBackClosure
          (LLBCSharp.Ty.mutBorrowDataTysAt 0 (LLBCSharp.toSymbolicTy τ).rawPtr)
          (List.flatMap (fun τ' => LLBCSharp.Ty.mutBorrowDataTysAt 0 τ')
            [LLBCSharp.Ty.ref 0 (LLBCSharp.toSymbolicTy τ)])
          (cast (congrArg (LLBCSharp.EraseBackClosure RawPtrShrE []) hout_eq)
            (fun (_ : Unit) => fromRefBackFnOf τ a q v_in_llbc))]) := by
    dsimp only [fromRefSigOf,
      LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.wrapReturnData, LLBCSharp.wrapBackTuple,
      LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
      LLBCSharp.toDataVal, List.isEmpty_cons, List.map]
    simp only [Bool.true_or, Bool.or_false, Bool.and_true, Bool.not_false, ↓reduceDIte]
    rfl
  irevert Hfupd_Ψ; dsimp only; erw [hwrap]; iintro Hfupd_Ψ
  iapply (@extern_post_mut_0 hlc GF instGS RawPtrShrE instMSpecs γt E lp.toSymbolicProg i
    [.ptr a] 0 (.rawPtr a.blockId a.offset) (.rawPtr a.blockId a.offset) _
    (by simp [hi_fd, fromRefExternOf, ExternFun.ofFnLean, fromRefSigOf, LLBC.FunSig.toSymbolicStub])
    (by simp [hi_fd, fromRefExternOf, ExternFun.ofFnLean, fromRefSigOf,
      LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.Ty.hasMutBorrows])
    (by simp [hi_fd, fromRefExternOf, ExternFun.ofFnLean, fromRefSigOf,
      LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof])
    rfl rfl
    (by simp [hi_fd, fromRefExternOf, ExternFun.ofFnLean, fromRefSigOf,
      LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBC.Val.sizeof, LLBCSharp.Ty.sizeof])
    (by simp only [hi_fd, fromRefExternOf, ExternFun.ofFnLean, fromRefSigOf,
          LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
        exact .plain rfl (.rawPtr a.blockId a.offset _))
    (by simp [hi_fd, fromRefExternOf, ExternFun.ofFnLean, fromRefSigOf,
      LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcShrLeaves])) $$
    [] [Hfupd_Ψ]
  · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    isplitl []; · ipureintro; rcases a with ⟨bi, off⟩; rfl
    · ipureintro; trivial
  · rw [show instGS.toLLBCBaseGS.toPLGS = instBase.toPLGS from rfl]; iexact Hfupd_Ψ
  · rw [hi_fd, hv_arg_llbc, hshr_eq]
    rw [show ((fromRefExternOf τ hnb name).sig.toSymbolicStub.params.zip [Val.borrowShr ℓ_pl]).flatMap
        (fun q => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2) = [] from rfl]
    dsimp only [fromRefExternOf, ExternFun.ofFnLean, fromRefSigOf,
      LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip, List.zipWith, List.filter]
    simp only [beq_self_eq_true, Bool.not_true, List.map_cons, List.map_nil]
    let v_back_wrap : LLBCSharp.BackClosure RawPtrShrE :=
      LLBCSharp.wrapBackClosure
        (LLBCSharp.Ty.mutBorrowDataTysAt 0 (LLBCSharp.toSymbolicTy τ).rawPtr)
        (List.flatMap (fun τ' => LLBCSharp.Ty.mutBorrowDataTysAt 0 τ')
          [LLBCSharp.Ty.ref 0 (LLBCSharp.toSymbolicTy τ)])
        (cast (congrArg (LLBCSharp.EraseBackClosure RawPtrShrE []) hout_eq)
          (fun (_ : Unit) => fromRefBackFnOf τ a q v_in_llbc))
    have Hback : ⊢@{IProp GF}
        (@LLBC.Iris.loanAddrTok hlc GF instBase.toLLBCBaseGpreS ℓ_pl a) -∗
        ((ℓ_pl ↦shr[γt]{q} v_in_llbc) -∗
          LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_pl F_in.toShrFrac v_in_llbc) -∗
        @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF instGS RawPtrShrE instMSpecs
          γt E [] [] [] [(ℓ_pl, F_in.toShrFrac, v_in_llbc)] v_back_wrap Bool.false :=
      @fromRefBack_concreteAbsInterpG_ty hlc E GF
        (LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf) γt τ ℓ_pl a F_in q v_in_llbc v_back_wrap
        (fun loanHVs => by
          dsimp only [v_back_wrap]
          erw [wrapBackClosure_cast hout_eq]
          simp [LLBCSharp.wrapBackClosure, LLBCSharp.toDataTupleD]
          rfl)
    iapply Hback $$ Haddr [Hrem]
    · iintro Htok; iapply Hrem; unfold LLBC.Iris.shrLoanTok
      rw [show instGS.toLLBCBaseGS.toLLBCBaseGpreS = instBase.toLLBCBaseGpreS from rfl]
      iexact Htok

/-- Soundness of `fromRefExtern` (at `τ = .int`). -/
theorem fromRef_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] :
    let _ : LLBC.Iris.LLBCGS hlc GF :=
      LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf
    ExternFnBodySound st (shrPtrMagicSpecs (GF := GF)) linkedProg fromRefExtern := by
  have hfind : linkedProg.fnEnv "from_ref" = some (fromRefExternOf .int rfl).fSem := by
    change some fromRefExtern.fSem = some (fromRefExternOf .int rfl).fSem
    rw [fromRefExternOf_int_eq]
  have hs := fromRef_externFnBodySound_ty (st := st) (GF := GF) (lp := linkedProg)
    .int rfl hfind
  rw [fromRefExternOf_int_eq] at hs
  exact hs

/-- Parametric backward `ConcreteAbsInterpG` (`pureShr = false`) for `asRefBackFnOf`:
    evaluates `shrRelease` directly at `(a, q, v_out)` and hands `shrPlainCells γt q a v_out`
    back to `ITree` with zero ticket ghost state. -/
private theorem asRefBack_concreteAbsInterpG_ty {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (τ : LLBC.Ty) (ℓ_fresh : LLBC.Loan)
    (a : PL.Addr) (q : Qp) (v_out : LLBC.Val)
    (v_back : LLBCSharp.BackClosure RawPtrShrE)
    (hv_eq : ∀ loanHVs, v_back loanHVs =
      ITree.bind (asRefBackFnOf τ a q v_out) fun _ => .ret []) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF);
    ⊢@{IProp GF}
      (ℓ_fresh ↦addr a) -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ RawPtrShrE { mspecs := shrPtrMagicSpecs γt }
        γt E [] [] [(ℓ_fresh, (LLBCSharp.IrisWP.PosFrac.const q).toShrFrac, v_out)] []
        v_back Bool.false := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  letI : HasMagicSpecs GF RawPtrShrE := { mspecs := shrPtrMagicSpecs γt }
  iintro #Haddr
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro %hpure; cases hpure
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp _ Hshr_in
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
  subst hnil
  irevert Hshr_in
  dsimp only [LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok]
  rw [LLBCSharp.IrisWP.PosFrac.const_toShrFrac]
  iintro ⟨⟨%a_in, Hshr_f, #Haddr_in⟩, _⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr_in with %ha_in
  subst ha_in
  icases (LLBCSharp.IrisWP.shrLoanTokFrac_const_equiv γt ℓ_fresh q v_out).mp $$ Hshr_f
    with Hshr_tok
  irevert Hshr_tok; unfold LLBC.Iris.shrLoanTok; iintro ⟨%a_in', #Haddr_in', Hcells⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr_in' with %ha_in'
  subst ha_in'
  irevert Hwp
  dsimp only [wpMWith, shrPtrMagicSpecs]
  rw [hv_eq [], wpWith_hoareAll_bind_trigger_eq]
  dsimp only [shrPtrMagicSpec]
  iintro Hmagic
  imod Hmagic with ⟨%_, _, Hpost⟩
  ispecialize Hpost $$ %() [Hcells]
  · iexact Hcells
  imod Hpost with Hcont
  irevert Hcont
  rw [wpWith_ret]
  iintro Hfupd_Ψ
  imod Hfupd_Ψ with HΨ
  imodintro
  iexists []
  isplitl []; · ipureintro; rfl
  iframe HΨ
  dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs, LLBCSharp.IrisWP.rawShrTokBag]
  isplit <;> (ipureintro; trivial)

/-- Parametric soundness of `asRefExternOf τ hnb name` for **any** borrow-free
    `τ : LLBC.Ty` (`(toSymbolicTy τ).hasBorrows = Bool.false`). -/
theorem asRef_externFnBodySound_ty {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg RawPtrShrE}
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) {name : String}
    (hfind_sem : lp.fnEnv name = some (asRefExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF :=
      LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    ExternFnBodySound st (shrPtrMagicSpecs (GF := GF)) lp (asRefExternOf τ hnb name) := by
  refine externFnBodySound_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := @shrPtrMagicSpecs hlc GF (LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf)
      instBase.toPLGS.invGS)
    (lp := lp) (ef := asRefExternOf τ hnb name) (fLean := asRefFnOf τ hnb name)
    (hfind_sem := hfind_sem) (hbody := ?_)
  intro instGS γt E _ i _ hi_fd x vs_in v_arg_llbc _ hv_arg_llbc _ hshr_nil hplain_in
    calleeEnv b_p localBlocks' retBlock hlen_lb henv
  letI := instGS
  cases hplain_in with
  | rawPtr _ _ _ =>
    have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
    subst hlb_nil
    have hp : calleeEnv "p" = some b_p := by
      simpa [PL.lookupVarBlock, asRefExternOf, ExternFun.ofFnLean, asRefPLDeclOf] using henv "p"
    have hret : calleeEnv "ret" = some retBlock := by
      simpa [PL.lookupVarBlock, asRefExternOf, ExternFun.ofFnLean, asRefPLDeclOf] using henv "ret"
    dsimp only [asRefExternOf, ExternFun.ofFnLean, asRefPLDeclOf]
    simp only [List.map_nil, List.zip_nil_left, List.replicate, PL.Iris.ownBlocks_nil]
    iintro #Hprog #Hall Hown0 Hwp Hret_sz Hret_sl Hbp_sz Hbp_sl _
    iclear Hprog Hall
    icases (ownVal_rawPtr_elim γt (x : PL.Addr).blockId (x : PL.Addr).offset vs_in) $$ Hown0 with %hvs_eq
    subst hvs_eq
    let a_pl : PL.Addr := ⟨(x : PL.Addr).blockId, (x : PL.Addr).offset⟩
    irevert Hbp_sz Hbp_sl; dsimp only [List.length]; iintro Hbp_sz Hbp_sl
    iapply LLBC.Iris.fupd_lwp
    irevert Hwp
    dsimp only [asRefFnOf]
    erw [cast_eq, wpWith_hoareAll_bind_trigger_eq]
    dsimp only [shrPtrMagicSpec]
    let instInvGS : _root_.Iris.InvGS_gen hlc GF :=
      (@PL.Iris.instIrisGS_PL hlc GF instGS.toLLBCBaseGS.toPLGS).invGS
    have hinv_eq : ∀ P : IProp GF,
        (letI := instBase.toPLGS.invGS; iprop(|={E}=> P)) =
        (letI := instInvGS; iprop(|={E}=> P)) := fun _ => rfl
    rw (occs := .pos [1]) [hinv_eq]
    iintro Hmagic
    imod Hmagic with ⟨%idx, ⟨%hpty, Hcells⟩, Hpost⟩
    rcases idx with ⟨q, v_out, x_out⟩
    imod (@LLBC.Iris.loanAddrTok_alloc hlc GF instGS.toLLBCBaseGS.toLLBCBaseGpreS a_pl)
      with ⟨%ℓ_fresh, #Haddr_fresh⟩
    have hcells_eq : @shrPlainCells hlc GF
        (LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf) γt q (x : PL.Addr) v_out =
        @LLBC.Iris.shrValCells hlc GF instGS γt q a_pl v_out := rfl
    irevert Hcells; rw [hcells_eq]; iintro Hcells
    icases (@LLBC.Iris.shrLoanTok_addr_equiv hlc GF instGS γt ℓ_fresh q a_pl v_out).mpr $$
      [Hcells] with ⟨_, Hloan_fresh⟩
    · iframe Haddr_fresh Hcells
    ispecialize Hpost $$ %(x_out, q, v_out) []
    · ipureintro; rfl
    irevert Hpost; rw [hinv_eq]; erw [wpWith_ret]; iintro Hcont; imod Hcont with Hfupd_Ψ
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
    let instMSpecs : @HasMagicSpecs hlc GF instInvGS RawPtrShrE :=
      { mspecs := @shrPtrMagicSpecs hlc GF (LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf)
          instBase.toPLGS.invGS γt }
    letI := instMSpecs
    iapply LLBC.Iris.lwp_of_wp
    iapply (@wp_copy_ptr_pl_body hlc st E GF instGS.toLLBCBaseGS.toPLGS
      calleeEnv "p" b_p retBlock a_pl _ hp hret) $$ Hret_sz Hret_sl Hbp_blocks
    iintro !>
    have hin_eq : ([] : List LLBCSharp.DataTy) =
        LLBCSharp.Ty.mutBorrowDataTysAt 0 (LLBCSharp.Ty.ref 0 (LLBCSharp.toSymbolicTy τ)) :=
      (mutBorrowDataTysAt_eq_nil_of_hasBorrows_false hnb 0).symm
    have hwrap :
        LLBCSharp.wrapReturnData (asRefSigOf τ name).toSymbolicStub
          (x_out, cast (congrArg (fun xs => LLBCSharp.EraseBackClosure RawPtrShrE xs []) (asRefBackInTys_eq hnb name))
            (fun (_ : Unit) => asRefBackFnOf τ (x : PL.Addr) q v_out)) =
        (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x_out,
          [LLBCSharp.wrapBackClosure
            (LLBCSharp.Ty.mutBorrowDataTysAt 0 (LLBCSharp.Ty.ref 0 (LLBCSharp.toSymbolicTy τ)))
            (List.flatMap (fun τ' => LLBCSharp.Ty.mutBorrowDataTysAt 0 τ')
              [(LLBCSharp.toSymbolicTy τ).rawPtr])
            (cast (congrArg (fun xs => LLBCSharp.EraseBackClosure RawPtrShrE xs []) hin_eq)
              (fun (_ : Unit) => asRefBackFnOf τ (x : PL.Addr) q v_out))]) := by
      dsimp only [asRefSigOf,
        LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
        LLBCSharp.wrapReturnData, LLBCSharp.wrapBackTuple,
        LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
        LLBCSharp.toDataVal, List.isEmpty_cons, List.map]
      simp only [Bool.true_or, Bool.and_true, Bool.not_false, ↓reduceDIte]
      rfl
    irevert Hfupd_Ψ; dsimp only; erw [hwrap]; iintro Hfupd_Ψ
    iapply (@extern_post_shr_0 hlc GF instGS RawPtrShrE instMSpecs γt E lp.toSymbolicProg i
      [.ptr a_pl] 0 ℓ_fresh (LLBCSharp.IrisWP.PosFrac.const q) v_out
      (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x_out) _
      (by simp [hi_fd, asRefExternOf, ExternFun.ofFnLean, asRefSigOf, LLBC.FunSig.toSymbolicStub])
      (by simp [hi_fd, asRefExternOf, ExternFun.ofFnLean, asRefSigOf,
        LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.hasMutSignature,
        LLBCSharp.Ty.hasMutBorrows])
      (by simp [hi_fd, asRefExternOf, ExternFun.ofFnLean, asRefSigOf,
        LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof])
      (by simp only [hi_fd, asRefExternOf, ExternFun.ofFnLean, asRefSigOf,
            LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
          exact .shr hnb)
      (by simp only [hi_fd, asRefExternOf, ExternFun.ofFnLean, asRefSigOf,
            LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcShrLeaves]
          exact .cons ⟨rfl, rfl, hpty, hpty.sizeof_eq⟩ .nil)) $$
      [] [Hloan_fresh] [Hfupd_Ψ]
    · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      isplitl []
      · iexists a_pl; iframe Haddr_fresh; ipureintro; rfl
      · ipureintro; trivial
    · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok]
      isplitr []
      · iexists a_pl; iframe Haddr_fresh
        rw [LLBCSharp.IrisWP.PosFrac.const_toShrFrac]
        iapply (LLBCSharp.IrisWP.shrLoanTokFrac_const_equiv γt ℓ_fresh q v_out).mpr $$ Hloan_fresh
      · ipureintro; trivial
    · rw [show instGS.toLLBCBaseGS.toPLGS = instBase.toPLGS from rfl]; iexact Hfupd_Ψ
    · rw [hi_fd, hv_arg_llbc, hshr_nil]
      rw [show ((asRefExternOf τ hnb name).sig.toSymbolicStub.params.zip
          [Val.rawPtr (x : PL.Addr).blockId (x : PL.Addr).offset]).flatMap
          (fun q => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2) = [] from rfl]
      dsimp only [asRefExternOf, ExternFun.ofFnLean, asRefSigOf,
        LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
        LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
        List.map, List.zip, List.zipWith, List.filter]
      simp only [Bool.not_true]
      let v_back_wrap : LLBCSharp.BackClosure RawPtrShrE :=
        LLBCSharp.wrapBackClosure
          (LLBCSharp.Ty.mutBorrowDataTysAt 0 (LLBCSharp.Ty.ref 0 (LLBCSharp.toSymbolicTy τ)))
          (List.flatMap (fun τ' => LLBCSharp.Ty.mutBorrowDataTysAt 0 τ')
            [(LLBCSharp.toSymbolicTy τ).rawPtr])
          (cast (congrArg (fun xs => LLBCSharp.EraseBackClosure RawPtrShrE xs []) hin_eq)
            (fun (_ : Unit) => asRefBackFnOf τ (x : PL.Addr) q v_out))
      have Hback : ⊢@{IProp GF}
          (@LLBC.Iris.loanAddrTok hlc GF instGS.toLLBCBaseGS.toLLBCBaseGpreS ℓ_fresh a_pl) -∗
          @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF instGS RawPtrShrE instMSpecs
            γt E [] [] [(ℓ_fresh, (LLBCSharp.IrisWP.PosFrac.const q).toShrFrac, v_out)] [] v_back_wrap Bool.false :=
        @asRefBack_concreteAbsInterpG_ty hlc E GF
          (LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf) γt τ ℓ_fresh a_pl q v_out v_back_wrap
          (fun loanHVs => by
            dsimp only [v_back_wrap]
            erw [wrapBackClosure_cast_in hin_eq]
            simp [LLBCSharp.wrapBackClosure]
            rfl)
      iapply Hback $$ Haddr_fresh

/-- Soundness of `asRefExtern` (at `τ = .int`). -/
theorem asRef_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] :
    let _ : LLBC.Iris.LLBCGS hlc GF :=
      LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf
    ExternFnBodySound st (shrPtrMagicSpecs (GF := GF)) linkedProg asRefExtern := by
  have hfind : linkedProg.fnEnv "as_ref" = some (asRefExternOf .int rfl).fSem := by
    change some asRefExtern.fSem = some (asRefExternOf .int rfl).fSem
    rw [asRefExternOf_int_eq]
  have hs := asRef_externFnBodySound_ty (st := st) (GF := GF) (lp := linkedProg)
    .int rfl hfind
  rw [asRefExternOf_int_eq] at hs
  exact hs

end UnsafeImplMatchesITreeSpec

/-!
## 3. Manual Borrow-Checking, High-Level `ITree` WPs & Order Sensitivity
-/

section ManualBorrowCheckAndHighLevelWPs

theorem main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) := by
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_)
    main_borrow_checks
  have hmem' : fn ∈ (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns := hmem
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns,
      x = "from_ref" ∨ x = "as_ref" := by decide
  rcases hall fn hmem' with rfl | rfl <;> rfl

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns, ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
        (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hmem
  simp only [linkedProg, safeFuns, List.mem_singleton] at hmem
  subst hmem
  exact ⟨_, rfl, main_borrowChecksSem⟩

/-! ### High-Level `ITree` Weakest Preconditions -/

theorem wp_shr_alloc {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId)
    (E : CoPset) (x : Int) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF);
    ⊢@{IProp GF} wp (shrPtrMagicSpecs γt) E
      (ITree.trigger (E₁ := RawPtrShrE) (E₂ := BaseE ⊕ₑ RawPtrShrE) (RawPtrShrI.shrAlloc .int x))
      (fun o => iprop(∃ (q : Qp),
        ⌜o.2 = (q, .lit (.int x))⌝ ∗
        (o.1 ↦cell{.own q} .lit (.int x)))) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  dsimp only [shrPtrMagicSpecs]
  iapply (wp_hoareAll_trigger (shrPtrMagicSpec (GF := GF) γt) (RawPtrShrI.shrAlloc .int x) ())
  dsimp only [shrPtrMagicSpec]
  isplitl []
  · ipureintro; trivial
  · iintro %o ⟨%hp, Hcell⟩
    rcases o with ⟨a, q, v_llbc⟩
    dsimp only at hp
    cases hp
    irevert Hcell
    dsimp only [shrPlainCells, LLBC.Iris.shrValCells, PL.compileLit]
    iintro Hcell
    imodintro
    iexists q
    iframe Hcell
    ipureintro; rfl

theorem wp_shr_free {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId)
    (E : CoPset) (a : PL.Addr) (q : Qp) (x : Int) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF);
    ⊢@{IProp GF}
      (a ↦cell{.own q} .lit (.int x)) -∗
      wp (shrPtrMagicSpecs γt) E
        (fromRefBackFnOf .int a q (.lit (.int x)))
        (fun _ => iprop(⌜True⌝)) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro Hcell
  dsimp only [fromRefBackFnOf, shrPtrMagicSpecs]
  iapply (wp_hoareAll_trigger (shrPtrMagicSpec (GF := GF) γt)
    (RawPtrShrI.shrFree .int a q (.lit (.int x))) ())
  dsimp only [shrPtrMagicSpec, shrPlainCells, LLBC.Iris.shrValCells, PL.compileLit]
  isplitl [Hcell]
  · iframe Hcell; ipureintro; rfl
  · iintro %o _; imodintro; ipureintro; trivial

theorem wp_shr_read {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId)
    (E : CoPset) (a : PL.Addr) (q : Qp) (x : Int) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF);
    ⊢@{IProp GF}
      (a ↦cell{.own q} .lit (.int x)) -∗
      wp (shrPtrMagicSpecs γt) E
        (ITree.trigger (E₁ := RawPtrShrE) (E₂ := BaseE ⊕ₑ RawPtrShrE) (RawPtrShrI.shrRead .int a))
        (fun o => iprop(⌜o = (x, q, .lit (.int x))⌝)) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro Hcell
  dsimp only [shrPtrMagicSpecs]
  iapply (wp_hoareAll_trigger (shrPtrMagicSpec (GF := GF) γt) (RawPtrShrI.shrRead .int a)
    (q, .lit (.int x), x))
  dsimp only [shrPtrMagicSpec, shrPlainCells, LLBC.Iris.shrValCells, PL.compileLit]
  isplitl [Hcell]
  · iframe Hcell; ipureintro; exact .int x
  · iintro %o %ho
    imodintro; ipureintro; exact ho

theorem wp_shr_release {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId)
    (E : CoPset) (a : PL.Addr) (q : Qp) (x : Int) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF);
    ⊢@{IProp GF}
      wp (shrPtrMagicSpecs γt) E
        (asRefBackFnOf .int a q (.lit (.int x)))
        (fun _ => iprop(a ↦cell{.own q} .lit (.int x))) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  dsimp only [asRefBackFnOf, shrPtrMagicSpecs]
  iapply (wp_hoareAll_trigger (shrPtrMagicSpec (GF := GF) γt)
    (RawPtrShrI.shrRelease .int a q (.lit (.int x))) ())
  dsimp only [shrPtrMagicSpec, shrPlainCells, LLBC.Iris.shrValCells, PL.compileLit]
  isplitl []
  · ipureintro; trivial
  · iintro %o Hcell
    imodintro; iexact Hcell

/-- **Ghost-state-free high-level `ITree` spec for `from_ref`**:
    yields a backing `PL` address `r.1 : PL.Addr`, a positive fractional `PL` points-to
    `r.1 ↦cell{.own q} .lit (.int x)`, and a linear backward wand consuming
    `r.1 ↦cell{.own q} .lit (.int x)` to execute `r.2 ()` when `'0` ends. -/
theorem wp_from_ref {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId)
    (E : CoPset) (x : Int) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF);
    ⊢@{IProp GF} wp (shrPtrMagicSpecs γt) E (fromRefFn x)
      (fun r => iprop(∃ (q : Qp),
        (r.1 ↦cell{.own q} .lit (.int x)) ∗
        ((r.1 ↦cell{.own q} .lit (.int x)) -∗
          wp (shrPtrMagicSpecs γt) E (r.2 ()) (fun _ => iprop(⌜True⌝))))) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  dsimp only [fromRefFn]
  wp_bind
  ihave Halloc := wp_shr_alloc (GF := GF) γt E x
  iapply wpWith_wand $$ [] Halloc
  iintro %o ⟨%q, %ho2, Hcell⟩
  rcases o with ⟨a, q', v'⟩
  injection ho2 with hq_eq hv_eq
  subst q' v'
  irevert Hcell; dsimp only; iintro Hcell
  erw [LeanDev.ITree.Iris.wp_ret]
  imodintro
  iexists q
  iframe Hcell
  iintro Hcell'
  dsimp only [fromRefSig, fromRefSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.mutBorrowDataTysAt, LLBCSharp.EraseTupleD, List.map, List.flatMap,
    List.flatten, List.append, Prod.snd]
  ihave Hw := (wp_shr_free γt E a q x) $$ Hcell'
  iexact Hw

/-- **Ghost-state-free high-level `ITree` spec for `as_ref`**:
    borrows any positive fraction `q : Qp` of `a ↦cell{.own q} .lit (.int x)` and yields
    `(x, back)` together with the `ITree` `WP` for `back ()` restoring `a ↦cell{.own q} .lit (.int x)`. -/
theorem wp_as_ref {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId)
    (E : CoPset) (a : PL.Addr) (q : Qp) (x : Int) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF);
    ⊢@{IProp GF}
      (a ↦cell{.own q} .lit (.int x)) -∗
      wp (shrPtrMagicSpecs γt) E (asRefFn a)
        (fun r => iprop(⌜r.1 = x⌝ ∗
          wp (shrPtrMagicSpecs γt) E (r.2 ())
            (fun _ => iprop(a ↦cell{.own q} .lit (.int x))))) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro Hcell
  dsimp only [asRefFn]
  wp_bind
  ihave Hrd := (wp_shr_read γt E a q x) $$ Hcell
  iapply wpWith_wand $$ [] Hrd
  iintro %o %ho
  subst ho
  erw [LeanDev.ITree.Iris.wp_ret]
  imodintro
  isplitl []
  · ipureintro; rfl
  · dsimp only [asRefSig, asRefSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.mutBorrowDataTysAt, LLBCSharp.EraseTupleD, List.map, List.flatMap,
      List.flatten, List.append, Prod.snd]
    iapply (wp_shr_release γt E a q x)

/-- High-level `ITree` verification of `main`:
    1. Obtains `a ↦cell{.own q} .lit (.int 21)` from `from_ref(&x)`,
    2. Splits `q = q.half + q.half` across **two concurrently live** `as_ref(p)` calls (`r1` and `r2`),
    3. Evaluates `sum = *r1 + *r2 = 42` while both borrows remain active,
    4. Runs `back_as1 ()` and `back_as2 ()` to recombine `q.half + q.half = q`,
    5. Runs `back_from ()` to end `'0`, mutates `x = 42 + 1 = 43`, and verifies `assert!(x == 43)`. -/
theorem wp_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) :
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF);
    ⊢@{IProp GF} wp (shrPtrMagicSpecs γt) ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  dsimp only [main]
  itree_steps
  wp_bind
  ihave Halloc := wp_shr_alloc (GF := GF) γt ⊤ 21
  iapply wpWith_wand $$ [] Halloc
  iintro %x ⟨%q, %hx, Hcell⟩
  rcases x with ⟨⟨bi, off⟩, q_f, v_f⟩
  injection hx with hq_eq hv_eq
  subst q_f v_f
  irevert Hcell
  dsimp only
  iintro ⟨Hcell₁, Hcell₂⟩
  itree_steps
  wp_bind
  ihave Hrd1 := (wp_shr_read γt ⊤ ⟨bi, off⟩ q.half 21) $$ Hcell₁
  iapply wpWith_wand $$ [Hcell₂] Hrd1
  iintro %x_1 %hx1
  subst hx1
  itree_steps
  wp_bind
  ihave Hrd2 := (wp_shr_read γt ⊤ ⟨bi, off⟩ q.half 21) $$ Hcell₂
  iapply wpWith_wand $$ [] Hrd2
  iintro %x_2 %hx2
  subst hx2
  wp_bind
  ihave Hrel1 := wp_shr_release (GF := GF) γt ⊤ ⟨bi, off⟩ q.half 21
  iapply wpWith_wand $$ [] Hrel1
  iintro %_ Hcell₁'
  wp_bind
  ihave Hrel2 := wp_shr_release (GF := GF) γt ⊤ ⟨bi, off⟩ q.half 21
  iapply wpWith_wand $$ [Hcell₁'] Hrel2
  iintro %_ Hcell₂'
  ihave Hcell_full : (⟨bi, off⟩ ↦cell{.own q} .lit (.int 21)) $$ [Hcell₁' Hcell₂']
  · isplitl [Hcell₁']
    · iexact Hcell₁'
    · iexact Hcell₂'
  wp_bind
  ihave Hfree := (wp_shr_free γt ⊤ ⟨bi, off⟩ q 21) $$ Hcell_full
  iapply wpWith_wand $$ [] Hfree
  iintro %_ %_
  simp only [show (21 : Int) + 21 + 1 = 43 from rfl, ↓reduceIte]
  itree_steps

private theorem bupd_later_contra {GF : BundledGFunctors} {F : _root_.Iris.COFE.OFunctorPre}
    [RFunctorContractive F] [E : _root_.Iris.ElemG GF F] {γ : GName} {x_bad : F.ap (IProp GF)}
    (hv : ✓{1} x_bad)
    (h : _root_.Iris.iOwn (F := F) γ x_bad ⊢@{IProp GF} |==> ▷ False) : False := by
  have hm_op : ✓{1} ((_root_.Iris.iSingleton F γ x_bad : _root_.Iris.IResUR GF) • _root_.Iris.UORA.unit) :=
    _root_.Iris.validN_iSingleton_op (F := F) (γ := γ)
      (_root_.Iris.ORA.unit_validN (α := _root_.Iris.IResUR GF)) hv
      (by simp [_root_.Iris.IsFree, _root_.Iris.UORA.unit, _root_.Iris.GenMap.empty])
  have hm : ✓{1} (_root_.Iris.iSingleton F γ x_bad : _root_.Iris.IResUR GF) :=
    (OFE.Dist.validN (Eq.dist _root_.Iris.ORA.unit_right_id)).mp hm_op
  have hemp : (_root_.Iris.iOwn (F := F) γ x_bad).holds 1 ⟨_root_.Iris.iSingleton F γ x_bad, hm⟩ := by
    unfold _root_.Iris.iOwn
    exact _root_.Iris.ORA.ordN_refl _
  have hb := h 1 ⟨_root_.Iris.iSingleton F γ x_bad, hm⟩ hemp
  rcases hb 1 _root_.Iris.UORA.unit Nat.le.refl hm_op with ⟨x', _, Hlater⟩
  exact Hlater

private theorem fupd_iOwn_not_provable {GF : BundledGFunctors} {F : _root_.Iris.COFE.OFunctorPre}
    [RFunctorContractive F] [E : _root_.Iris.ElemG GF F] [_root_.Iris.InvGpreS GF]
    {γ : GName} {x x_bad : F.ap (IProp GF)} [_root_.Iris.ORA.Discrete (F.ap (IProp GF))]
    (hv : ✓{1} x_bad) (hincompat : ¬ ✓ (x • x_bad))
    (h : ∀ (_inst : _root_.Iris.InvGS_gen .hasLC GF),
      ⊢@{IProp GF} |={⊤}=> _root_.Iris.iOwn (F := F) γ x) : False := by
  refine bupd_later_contra hv (?_ : _root_.Iris.iOwn (F := F) γ x_bad ⊢@{IProp GF} |==> ▷ False)
  iintro Hbad
  imod (_root_.Iris.wsat_alloc (GF := GF)) with ⟨%W, Hw, HE⟩
  imod (_root_.Iris.lc_alloc (GF := GF) 0) with ⟨%LC, Hlc, _⟩
  let instInv : _root_.Iris.InvGS_gen .hasLC GF := _root_.Iris.InvGS_gen.mk W LC
  letI := instInv
  have Hf : ⊢@{IProp GF} |={⊤}=> _root_.Iris.iOwn (F := F) γ x := h instInv
  change ⊢@{IProp GF} @_root_.Iris.wsat GF W ∗ @_root_.Iris.ownE GF W ⊤ -∗
    |==£> (@_root_.Iris.wsat GF W ∗ @_root_.Iris.ownE GF W ⊤ ∗ _root_.Iris.iOwn (F := F) γ x) at Hf
  ihave Hf' := Hf
  icases Hf' $$ [Hw HE] with Hle
  · iframe Hw HE
  irevert Hle
  rw [(_root_.Iris.le_upd_unfold).to_eq]
  iintro Hle
  imod Hle $$ %0 Hlc with Hdisj
  imodintro
  icases Hdisj with (Hlat | (Hmid | Hlt))
  · have hlat_eq : iprop(▷^[Nat.succ 0] False : IProp GF) = iprop(▷ False : IProp GF) := rfl
    irevert Hlat; rw [hlat_eq]; iintro Hlat; iexact Hlat
  · icases Hmid with ⟨_, _, _, Hx⟩
    icombine Hx Hbad as Hcomb
    ihave Hval := _root_.Iris.iOwn_cmraValid $$ Hcomb
    irevert Hval
    rw [(_root_.UPred.discrete_valid (x • x_bad)).to_eq]
    iintro %hval
    exact False.elim (hincompat hval)
  · icases Hlt with ⟨%m, %hm, _⟩
    exact False.elim (Nat.not_lt_zero m hm)

/-- Order sensitivity (soundness in `LLBC.Iris.LLBCS`): ending `from_ref`'s region abstraction
    (`fromRefBackFnOf .int a q v_llbc`) without returning the borrowed `PL` cell is unprovable
    in `ITree.Iris.wp shrPtrMagicSpecs`. -/
theorem premature_fromRefBack_not_provable (a : PL.Addr) (q : Qp) (v_llbc : LLBC.Val) :
    ¬ (∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] (γt : LLBC.ThreadId),
      letI : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS :=
        LLBC.Iris.LLBCGS.ofBase LLBC.Iris.SemAdtEnv.empty LLBC.Iris.WellFormedSemAdtEnv.empty
      letI := PL.Iris.PLGS.invGS (hlc := .hasLC) (GF := LLBC.Iris.LLBCS);
      ⊢@{IProp LLBC.Iris.LLBCS}
        wp (shrPtrMagicSpecs (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) γt) ⊤
          (fromRefBackFnOf .int a q v_llbc) (fun _ => iprop(⌜True⌝))) := by
  intro H
  have H_trigger : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] (γt : LLBC.ThreadId),
      letI : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS :=
        LLBC.Iris.LLBCGS.ofBase LLBC.Iris.SemAdtEnv.empty LLBC.Iris.WellFormedSemAdtEnv.empty
      letI := PL.Iris.PLGS.invGS (hlc := .hasLC) (GF := LLBC.Iris.LLBCS);
      ⊢@{IProp LLBC.Iris.LLBCS} |={⊤}=> (⌜v_llbc.sizeof = 1⌝ ∗ LLBC.Iris.shrValCells γt q a v_llbc) := by
    intro instBase γt
    letI : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS :=
      LLBC.Iris.LLBCGS.ofBase LLBC.Iris.SemAdtEnv.empty LLBC.Iris.WellFormedSemAdtEnv.empty
    letI := PL.Iris.PLGS.invGS (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)
    have H' := @H instBase γt
    dsimp only [fromRefBackFnOf, shrPtrMagicSpecs] at H'
    rw [LeanDev.ITree.Iris.wp_trigger_inr] at H'
    dsimp only [MagicSpecs.ofHoareAll, MagicSpecs.ofHoare, shrPtrMagicSpec, shrPlainCells,
      LLBC.Ty.sizeof] at H'
    refine H'.trans (fupd_mono ?_)
    iintro ⟨%_, Hpre, _⟩
    iexact Hpre
  by_cases h_own : (∃ ℓ τ, v_llbc = .loanMut ℓ τ) ∨
      (∃ ℓ u, v_llbc = .loanShr ℓ u) ∨
      (∃ τ cid γ, v_llbc = .unsafeCellShr τ cid γ)
  · rcases h_own with ⟨ℓ, τ, rfl⟩ | ⟨ℓ, u, rfl⟩ | ⟨τ, cid, γ_sh, rfl⟩
    · refine fupd_iOwn_not_provable (GF := LLBC.Iris.LLBCS) (F := LLBC.Iris.LoanAddrF)
        (E := LLBC.Iris.instLLBCBaseGpreS_LLBCS.loanAddrElem)
        (γ := ℓ) (x := _root_.Iris.toAgree (DiscreteO.mk a))
        (x_bad := _root_.Iris.toAgree (DiscreteO.mk ⟨a.blockId + 1, 0⟩))
        (hv := _root_.Iris.Agree.toAgree_valid.validN)
        (hincompat := fun hv => by
          have heq := DiscreteO.eqv_inj (_root_.Iris.toAgree_op_valid_iff_eq.mp hv)
          have hbi : a.blockId = a.blockId + 1 := congrArg PL.Addr.blockId heq
          exact Nat.ne_of_lt (Nat.lt_succ_self _) hbi)
        (fun instInv => ?_)
      letI := instInv
      let instBase : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS :=
        { toLLBCBaseGpreS := LLBC.Iris.instLLBCBaseGpreS_LLBCS, invGS := instInv,
          fnName := 0, sizeName := 0, cellName := 0 }
      letI := instBase
      let instLLBC : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS :=
        LLBC.Iris.LLBCGS.ofBase LLBC.Iris.SemAdtEnv.empty LLBC.Iris.WellFormedSemAdtEnv.empty
      letI := instLLBC
      imod (LLBC.Iris.llbcThread_alloc_empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) with ⟨%γt, _⟩
      have H' := @H_trigger instBase γt
      dsimp only [LLBC.Iris.shrValCells, LLBC.Iris.loanAddrTok] at H'
      ihave H'' := H'
      imod H'' with ⟨_, Htok⟩
      imodintro
      have htok_eq : @_root_.Iris.iOwn LLBC.Iris.LLBCS LLBC.Iris.LoanAddrF _
          instLLBC.toLLBCBaseGS.toLLBCBaseGpreS.loanAddrElem ℓ (_root_.Iris.toAgree (DiscreteO.mk a)) =
          @_root_.Iris.iOwn LLBC.Iris.LLBCS LLBC.Iris.LoanAddrF _
            LLBC.Iris.instLLBCBaseGpreS_LLBCS.loanAddrElem ℓ
            (_root_.Iris.toAgree (DiscreteO.mk a)) := rfl
      irevert Htok; rw [htok_eq]; iintro Htok; iexact Htok
    · refine fupd_iOwn_not_provable (GF := LLBC.Iris.LLBCS) (F := LLBC.Iris.LoanAddrF)
        (E := LLBC.Iris.instLLBCBaseGpreS_LLBCS.loanAddrElem)
        (γ := ℓ) (x := _root_.Iris.toAgree (DiscreteO.mk a))
        (x_bad := _root_.Iris.toAgree (DiscreteO.mk ⟨a.blockId + 1, 0⟩))
        (hv := _root_.Iris.Agree.toAgree_valid.validN)
        (hincompat := fun hv => by
          have heq := DiscreteO.eqv_inj (_root_.Iris.toAgree_op_valid_iff_eq.mp hv)
          have hbi : a.blockId = a.blockId + 1 := congrArg PL.Addr.blockId heq
          exact Nat.ne_of_lt (Nat.lt_succ_self _) hbi)
        (fun instInv => ?_)
      letI := instInv
      let instBase : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS :=
        { toLLBCBaseGpreS := LLBC.Iris.instLLBCBaseGpreS_LLBCS, invGS := instInv,
          fnName := 0, sizeName := 0, cellName := 0 }
      letI := instBase
      let instLLBC : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS :=
        LLBC.Iris.LLBCGS.ofBase LLBC.Iris.SemAdtEnv.empty LLBC.Iris.WellFormedSemAdtEnv.empty
      letI := instLLBC
      imod (LLBC.Iris.llbcThread_alloc_empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) with ⟨%γt, _⟩
      have H' := @H_trigger instBase γt
      dsimp only [LLBC.Iris.shrValCells, LLBC.Iris.loanAddrTok] at H'
      ihave H'' := H'
      imod H'' with ⟨_, Htok⟩
      imodintro
      have htok_eq : @_root_.Iris.iOwn LLBC.Iris.LLBCS LLBC.Iris.LoanAddrF _
          instLLBC.toLLBCBaseGS.toLLBCBaseGpreS.loanAddrElem ℓ (_root_.Iris.toAgree (DiscreteO.mk a)) =
          @_root_.Iris.iOwn LLBC.Iris.LLBCS LLBC.Iris.LoanAddrF _
            LLBC.Iris.instLLBCBaseGpreS_LLBCS.loanAddrElem ℓ
            (_root_.Iris.toAgree (DiscreteO.mk a)) := rfl
      irevert Htok; rw [htok_eq]; iintro Htok; iexact Htok
    · refine fupd_iOwn_not_provable (GF := LLBC.Iris.LLBCS) (F := _root_.Iris.CInvF)
        (E := LLBC.Iris.instLLBCBaseGpreS_LLBCS.cinvG.inv)
        (γ := γ_sh) (x := (none, some (_root_.Iris.DFrac.own q)))
        (x_bad := (none, some (_root_.Iris.DFrac.own 1)))
        (hv := by
          change True ∧ _root_.Iris.DFrac.valid (_root_.Iris.DFrac.own 1)
          exact ⟨trivial, by simp [_root_.Iris.DFrac.valid]⟩)
        (hincompat := fun hv => by
          have h2 : _root_.Iris.DFrac.valid
              (_root_.Iris.DFrac.op (_root_.Iris.DFrac.own q) (_root_.Iris.DFrac.own 1)) := hv.2
          simp [_root_.Iris.DFrac.op, _root_.Iris.DFrac.valid] at h2
          have hpos := q.property
          grind)
        (fun instInv => ?_)
      letI := instInv
      let instBase : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS :=
        { toLLBCBaseGpreS := LLBC.Iris.instLLBCBaseGpreS_LLBCS, invGS := instInv,
          fnName := 0, sizeName := 0, cellName := 0 }
      letI := instBase
      let instLLBC : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS :=
        LLBC.Iris.LLBCGS.ofBase LLBC.Iris.SemAdtEnv.empty LLBC.Iris.WellFormedSemAdtEnv.empty
      letI := instLLBC
      imod (LLBC.Iris.llbcThread_alloc_empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) with ⟨%γt, _⟩
      have H' := @H_trigger instBase γt
      dsimp only [LLBC.Iris.shrValCells, _root_.Iris.CancelableInvariant.own] at H'
      ihave H'' := H'
      imod H'' with ⟨_, _, Hown⟩
      imodintro
      have hown_eq : @_root_.Iris.iOwn LLBC.Iris.LLBCS _root_.Iris.CInvF _
          instLLBC.toLLBCBaseGS.toLLBCBaseGpreS.cinvG.inv γ_sh
            (none, some (_root_.Iris.DFrac.own q)) =
          @_root_.Iris.iOwn LLBC.Iris.LLBCS _root_.Iris.CInvF _
            LLBC.Iris.instLLBCBaseGpreS_LLBCS.cinvG.inv γ_sh
            (none, some (_root_.Iris.DFrac.own q)) := rfl
      irevert Hown; rw [hown_eq]; iintro Hown; iexact Hown
  · refine _root_.Iris.pure_soundness (PROP := IProp LLBC.Iris.LLBCS)
      (_root_.Iris.fupd_soundness .hasLC 0 (E1 := ⊤) (E2 := ⊤) (P := iprop(⌜False⌝))
        fun instInv => ?_)
    letI := instInv
    iintro _
    imod (PL.Iris.plGhost_init_empty_names (GF := LLBC.Iris.LLBCS) ∅)
      with ⟨%γfn, %γsz, %γcell, Hσ, _⟩
    let instBase : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS :=
      { toLLBCBaseGpreS := inferInstance, invGS := instInv,
        fnName := γfn, sizeName := γsz, cellName := γcell }
    letI := instBase
    let instLLBC : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS :=
      LLBC.Iris.LLBCGS.ofBase LLBC.Iris.SemAdtEnv.empty LLBC.Iris.WellFormedSemAdtEnv.empty
    letI := instLLBC
    imod (LLBC.Iris.llbcThread_alloc_empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) with ⟨%γt, _⟩
    imod (@H_trigger instBase γt) with ⟨%hsz1, Hcells⟩
    ihave Hσ' : @PL.Iris.PLStateInterp .hasLC LLBC.Iris.LLBCS instBase.toPLGS
        { fns := ∅, heap := ∅ } $$ [Hσ]
    · iexact Hσ
    cases v_llbc with
    | loanMut ℓ τ => exact False.elim (h_own (Or.inl ⟨ℓ, τ, rfl⟩))
    | loanShr ℓ u => exact False.elim (h_own (Or.inr (Or.inl ⟨ℓ, u, rfl⟩)))
    | unsafeCellShr τ cid γ_sh => exact False.elim (h_own (Or.inr (Or.inr ⟨τ, cid, γ_sh, rfl⟩)))
    | unsafeCell _ _ _ | adt _ _ _ _ | loc _ _ | ptr _ =>
      irevert Hcells; dsimp only [LLBC.Iris.shrValCells]; iintro Hfalse
      iexfalso; iexact Hfalse
    | adtShr s mv aux =>
      irevert Hcells
      dsimp only [LLBC.Iris.shrValCells]
      rw [LLBC.Iris.evalAdtSpecSem_eq]
      have hadt_eq :
          (LLBC.Iris.LLBCGS.adtEnv (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) s
            (LLBC.Iris.evalTyListSem (LLBC.Iris.LLBCGS.adtEnv (hlc := .hasLC) (GF := LLBC.Iris.LLBCS))
              s.typeArgs)).adtShr γt q a mv aux = iprop(False) := rfl
      rw [hadt_eq]
      iintro Hfalse
      iexfalso; iexact Hfalse
    | lit l =>
      have hcell_eq : @PL.Iris.pointsToCell .hasLC LLBC.Iris.LLBCS instLLBC.toLLBCBaseGS.toPLGS
          a (.own q) (.lit (PL.compileLit l)) =
          @PL.Iris.pointsToCell .hasLC LLBC.Iris.LLBCS instBase.toPLGS
          a (.own q) (.lit (PL.compileLit l)) := rfl
      irevert Hcells; dsimp only [LLBC.Iris.shrValCells]; rw [hcell_eq]; iintro Hc
      icases @PL.Iris.plStateInterp_cell_lookup .hasLC LLBC.Iris.LLBCS instBase.toPLGS
          { fns := ∅, heap := ∅ } a (.own q) (.lit (PL.compileLit l)) $$ Hσ' Hc
        with ⟨%mcs, %mc, %hlook, -⟩
      cases hlook
    | rawPtr bi' off' =>
      have hcell_eq : @PL.Iris.pointsToCell .hasLC LLBC.Iris.LLBCS instLLBC.toLLBCBaseGS.toPLGS
          a (.own q) (.ptr ⟨bi', off'⟩) =
          @PL.Iris.pointsToCell .hasLC LLBC.Iris.LLBCS instBase.toPLGS
          a (.own q) (.ptr ⟨bi', off'⟩) := rfl
      irevert Hcells; dsimp only [LLBC.Iris.shrValCells]; rw [hcell_eq]; iintro Hc
      icases @PL.Iris.plStateInterp_cell_lookup .hasLC LLBC.Iris.LLBCS instBase.toPLGS
          { fns := ∅, heap := ∅ } a (.own q) (.ptr ⟨bi', off'⟩) $$ Hσ' Hc
        with ⟨%mcs, %mc, %hlook, -⟩
      cases hlook
    | bot σ =>
      irevert Hcells; dsimp only [LLBC.Iris.shrValCells]
      iintro ⟨%vs, %hlen, Hsl⟩
      rcases vs with _ | ⟨c, _⟩
      · simp at hlen; have := σ.sizeof_pos; omega
      · have hcell_eq : @PL.Iris.pointsToCell .hasLC LLBC.Iris.LLBCS instLLBC.toLLBCBaseGS.toPLGS
            a (.own q) c =
            @PL.Iris.pointsToCell .hasLC LLBC.Iris.LLBCS instBase.toPLGS
            a (.own q) c := rfl
        irevert Hsl; dsimp only [PL.Iris.pointsToSlice]; iintro ⟨Hc, _⟩
        irevert Hc; rw [hcell_eq]; iintro Hc
        icases @PL.Iris.plStateInterp_cell_lookup .hasLC LLBC.Iris.LLBCS instBase.toPLGS
            { fns := ∅, heap := ∅ } a (.own q) c $$ Hσ' Hc
          with ⟨%mcs, %mc, %hlook, -⟩
        cases hlook
    | pair v₀ v₁ =>
      have := v₀.sizeof_pos; have := v₁.sizeof_pos
      dsimp only [LLBC.Val.sizeof] at hsz1; omega
    | left v₀ _ | right v₀ _ =>
      have := v₀.sizeof_pos
      dsimp only [LLBC.Val.sizeof] at hsz1; omega
    | borrowMut _ _ =>
      irevert Hcells; dsimp only [LLBC.Iris.shrValCells]
      iintro ⟨%a', _, Hc, _⟩
      have hcell_eq : @PL.Iris.pointsToCell .hasLC LLBC.Iris.LLBCS instLLBC.toLLBCBaseGS.toPLGS
          a (.own q) (.ptr a') =
          @PL.Iris.pointsToCell .hasLC LLBC.Iris.LLBCS instBase.toPLGS
          a (.own q) (.ptr a') := rfl
      irevert Hc; rw [hcell_eq]; iintro Hc
      icases @PL.Iris.plStateInterp_cell_lookup .hasLC LLBC.Iris.LLBCS instBase.toPLGS
          { fns := ∅, heap := ∅ } a (.own q) (.ptr a') $$ Hσ' Hc
        with ⟨%mcs, %mc, %hlook, -⟩
      cases hlook
    | borrowShr _ | borrowRes _ =>
      irevert Hcells; dsimp only [LLBC.Iris.shrValCells]
      iintro ⟨%a', _, Hc⟩
      have hcell_eq : @PL.Iris.pointsToCell .hasLC LLBC.Iris.LLBCS instLLBC.toLLBCBaseGS.toPLGS
          a (.own q) (.ptr a') =
          @PL.Iris.pointsToCell .hasLC LLBC.Iris.LLBCS instBase.toPLGS
          a (.own q) (.ptr a') := rfl
      irevert Hc; rw [hcell_eq]; iintro Hc
      icases @PL.Iris.plStateInterp_cell_lookup .hasLC LLBC.Iris.LLBCS instBase.toPLGS
          { fns := ∅, heap := ∅ } a (.own q) (.ptr a') $$ Hσ' Hc
        with ⟨%mcs, %mc, %hlook, -⟩
      cases hlook

end ManualBorrowCheckAndHighLevelWPs

/-!
## 4. Connecting to Adequacy

Links the verified pieces into a closed Iris `.NotStuck` adequacy theorem for `main` at
`GF := LLBC.Iris.LLBCS`:
1. `main_borrowChecksSem` and `safe_borrowChecksSem`: lift the `#compile_llbc` borrow-checking proof
   to `linkedProg.fnEnv` via `BorrowChecksITree.congr_fnEnv_called` and `BorrowChecksITree.to_borrowChecksSem`.
2. `main_adequate`: combines `safe_borrowChecksSem`, `fromRef_externFnBodySound`,
   `asRef_externFnBodySound`, and `wp_main` via `pl_adequate_unit_of_linkedProg_wp_gen`.
-/

section Adequacy

/-- Closed Iris `.NotStuck` adequacy for `main`: combines manual `BorrowChecksSem` (`mainManualReorg`),
    `fromRef_externFnBodySound`, `asRef_externFnBodySound`, and `wp_main` via
    `pl_adequate_unit_of_linked_thread_itree_wp` at `GF := LLBC.Iris.LLBCS`. -/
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
      shrPtrMagicSpecs (hlc := .hasLC) (GF := LLBC.Iris.LLBCS))
    ?_ rfl rfl rfl main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main)
    rfl
    (wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl)
    (fun [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] γt =>
      letI : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS :=
        LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf
      wp_main γt)
  · decide
  · intro ef hef
    simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
    rcases hef with rfl | rfl
    · exact fromRef_wellFormed
    · exact asRef_wellFormed
  · exact safe_borrowChecksSem
  · intro instBase ef hef
    letI := instBase
    simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
    rcases hef with rfl | rfl
    · exact fromRef_externFnBodySound
    · exact asRef_externFnBodySound

end Adequacy

private def externSigToStr (sig : LLBC.FunSig) : String :=
  let regionsStr :=
    if sig.regions.isEmpty then ""
    else s!"<{String.intercalate ", " (sig.regions.map fun ρ => s!"'{ρ}")}>"
  let paramsStr := String.intercalate ", " (sig.params.map fun (x, τ) => s!"{x} : {τ}")
  s!"extern fn {sig.name}{regionsStr}({paramsStr}) -> {sig.retTy};"

def example_unsafe_raw_ptr_as_ref_from_ref : IO Unit := do
  IO.println "=== unsafe_raw_ptr_as_ref_from_ref ==="
  let externStr := String.intercalate "\n" (linkedProg.externFuns.map fun ef => externSigToStr ef.sig)
  IO.println s!"LLBC:\n{externStr}\n\n{Prog.toStr safeFuns}\n"
  IO.println s!"Linked PL:\n{PL.Prog.toStr linkedProg.toPLProg}\n"

end LeanDev.LLBC.UnsafeRawPtrAsRefFromRef
