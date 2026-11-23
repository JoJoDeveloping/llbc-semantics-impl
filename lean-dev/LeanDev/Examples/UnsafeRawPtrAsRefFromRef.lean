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

namespace LeanDev.LLBC.UnsafeRawPtrAsRefFromRef

open LeanDev.LLBC Ergonomics
open LeanDev.ITree LeanDev.ITree.Iris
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
- **1. Ghost Updates**: `LLBCInv` anonymous location updates (`llbcInv_borrowShr_to_rawPtr`,
  `llbcInv_mint_anon_borrowShr`).
- **2. Unsafe `PL` Implementations Match `ITree` Specs**: `PL.Iris` pointer-copy WP, backward
  `ConcreteAbsInterpG` proofs (`pureShr = false`), and parametric `fromRef_externFnBodySound_ty`
  & `asRef_externFnBodySound_ty` for arbitrary borrow-free `τ : LLBC.Ty` (instantiated at `.int`).
- **3. Manual Borrow-Checking & High-Level `ITree` WPs**: `main_borrowChecksSem`, ghost-state-free
  composable specs `wp_from_ref` & `wp_as_ref`, `wp_main` (with two concurrent `as_ref` borrows
  followed by exclusive mutation), and order-sensitivity (`premature_fromRefBack_not_provable`).
- **4. Connecting to Adequacy**: Closed `.NotStuck` adequacy (`main_adequate` at `LLBC.Iris.LLBCS`)
  and runnable summary (`example_unsafe_raw_ptr_as_ref_from_ref`).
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
  | bool | int | unit | rawPtr _ | extern _ => rfl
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
    At `v = .lit (.int x)`, `shrPlainCells q a (.lit (.int x))` reduces definitionally to
    `a ↦cell{.own q} .lit (.int x)`. -/
abbrev shrPlainCells {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (q : Qp) (a : PL.Addr) (v : LLBC.Val) : IProp GF :=
  LLBC.Iris.shrValCells q a v

/-- `HoareMagicSpec` family for the typed `RawPtrShrE` events (`shrAlloc`, `shrFree`, `shrRead`,
    and `shrRelease`), tracking fractional `shrPlainCells` with zero extra ghost state. -/
def shrPtrMagicSpec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] :
    (i : RawPtrShrI) → HoareMagicSpec GF RawPtrShrE i
  | .shrAlloc τ x =>
    { Idx := Unit
      Pre _ := iprop(emp)
      Post _ o := iprop(
        ⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) o.2.2
            (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x)⌝ ∗
        shrPlainCells o.2.1 o.1 o.2.2) }
  | .shrFree τ p q v_llbc =>
    { Idx := Unit
      Pre _ := iprop(
        ⌜v_llbc.sizeof = τ.sizeof⌝ ∗
        shrPlainCells q p v_llbc)
      Post _ _ := iprop(emp) }
  | .shrRead τ p =>
    { Idx := Qp × LLBC.Val × LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)
      Pre idx := iprop(
        ⌜LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) idx.2.1
            (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) idx.2.2)⌝ ∗
        shrPlainCells idx.1 p idx.2.1)
      Post idx o := iprop(⌜o = (idx.2.2, idx.1, idx.2.1)⌝) }
  | .shrRelease _ p q v_llbc =>
    { Idx := Unit
      Pre _ := iprop(emp)
      Post _ _ := iprop(shrPlainCells q p v_llbc) }

/-- `MagicSpecs` instance induced by `shrPtrMagicSpec`. -/
def shrPtrMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] :
    @MagicSpecs hlc GF PL.Iris.PLGS.invGS RawPtrShrE :=
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  MagicSpecs.ofHoareAll shrPtrMagicSpec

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
## 1. Ghost Updates (`LLBCInv` Anonymous Borrow Transitions)
-/

section GhostUpdates

private theorem llbcInv_open₁ {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {P Q : IProp GF} [BI.Timeless P]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hupd : ⊢@{IProp GF} LLBC.Iris.LLBCInvBody -∗ P ==∗ LLBC.Iris.LLBCInvBody ∗ Q) :
    ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ P ={E}=∗ Q := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  unfold LLBC.Iris.LLBCInv
  iintro #Hinv HP
  imod (inv_acc_timeless (N := LLBC.Iris.llbcN) (P := LLBC.Iris.LLBCInvBody) hsub) $$ Hinv
    with ⟨Hbody, Hclose⟩
  imod hupd $$ Hbody HP with ⟨Hbody', HQ⟩
  imod Hclose $$ Hbody' with -
  imodintro; iexact HQ

/-- Update `u ↦anon (.borrowShr ℓ)` to `u ↦anon (.rawPtr bi off)` inside `LLBCInv`
    (touching zero physical cells because anonymous locations have `toAddr? = none` and
    `valCellsNoAddr` is `True` for both `.borrowShr` and `.rawPtr`). -/
theorem llbcInv_borrowShr_to_rawPtr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {u : LLBC.Unnamed} {ℓ : LLBC.Loan}
    (bi off : Nat) (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (u ↦anon (.borrowShr ℓ)) ={E}=∗
      (u ↦anon (.rawPtr bi off)) := by
  have hupd : ⊢@{IProp GF}
      LLBC.Iris.LLBCInvBody -∗
      (u ↦anon (.borrowShr ℓ)) ==∗
      LLBC.Iris.LLBCInvBody ∗ (u ↦anon (.rawPtr bi off)) := by
    unfold LLBC.Iris.LLBCInvBody LLBC.Iris.pointsToAnon
    iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hanon
    icases LLBC.Iris.pointsToLoc_lookup $$ Hloc Hanon with %hget
    have hacc := LLBC.Iris.ownStateCells_insert_acc (GF := GF) (addrof := addrof) hget
    icases hacc $$ Hcells with ⟨_, Hclose⟩
    imod (LLBC.Iris.pointsToLoc_update (.rawPtr bi off)) $$ Hloc Hanon with ⟨Hloc', Hanon'⟩
    imodintro
    iframe Hanon'
    iexists (Ω.set (.anon u) (.rawPtr bi off)), m_addr, addrof
    iframe Hloc' Haddr
    isplit
    · ipureintro; exact hwf.update_loc rfl
    · iapply Hclose $$ %(.rawPtr bi off)
      dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?,
        LLBC.Iris.valCellsOpt, LLBC.Iris.valCellsNoAddr]
      isplit <;> (ipureintro; trivial)
  exact llbcInv_open₁ hsub hupd

/-- Mint a fresh shared loan `ℓ_fresh` at `⟨bi, off⟩` wrapping `shrPlainCells q ⟨bi, off⟩ v`
    into `(ℓ_fresh ↦shr{q} v)` and upgrade `u ↦anon (.rawPtr bi off)` to
    `u ↦anon (.borrowShr ℓ_fresh)`. -/
theorem llbcInv_mint_anon_borrowShr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {u : LLBC.Unnamed}
    {bi off : Nat} {q : Qp} {v : LLBC.Val} (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (u ↦anon (.rawPtr bi off)) -∗
      shrPlainCells q ⟨bi, off⟩ v ={E}=∗
      ∃ ℓ_fresh : LLBC.Loan,
        (ℓ_fresh ↦addr ⟨bi, off⟩) ∗
        (u ↦anon (.borrowShr ℓ_fresh)) ∗
        (ℓ_fresh ↦shr{q} v) := by
  have hupd : ∀ (ℓ_fresh : LLBC.Loan),
      ⊢@{IProp GF}
        LLBC.Iris.LLBCInvBody -∗
        (u ↦anon (.rawPtr bi off)) ==∗
        LLBC.Iris.LLBCInvBody ∗ (u ↦anon (.borrowShr ℓ_fresh)) := by
    intro ℓ_fresh
    unfold LLBC.Iris.LLBCInvBody LLBC.Iris.pointsToAnon
    iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hanon
    icases LLBC.Iris.pointsToLoc_lookup $$ Hloc Hanon with %hget
    have hacc := LLBC.Iris.ownStateCells_insert_acc (GF := GF) (addrof := addrof) hget
    icases hacc $$ Hcells with ⟨_, Hclose⟩
    imod (LLBC.Iris.pointsToLoc_update (.borrowShr ℓ_fresh)) $$ Hloc Hanon with ⟨Hloc', Hanon'⟩
    imodintro
    iframe Hanon'
    iexists (Ω.set (.anon u) (.borrowShr ℓ_fresh)), m_addr, addrof
    iframe Hloc' Haddr
    isplit
    · ipureintro; exact hwf.update_loc rfl
    · iapply Hclose $$ %(.borrowShr ℓ_fresh)
      dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?,
        LLBC.Iris.valCellsOpt, LLBC.Iris.valCellsNoAddr]
      isplit <;> (ipureintro; trivial)
  iintro #Hinv Hanon Hcells
  imod (LLBC.Iris.llbcInv_mint_sub_shrLoan hsub) $$ Hinv Hcells
    with ⟨%ℓ_fresh, #Haddr_fresh, Hshr_fresh⟩
  imod (llbcInv_open₁ hsub (hupd ℓ_fresh)) $$ Hinv Hanon with Hanon'
  imodintro
  iexists ℓ_fresh
  iframe Haddr_fresh Hanon' Hshr_fresh

end GhostUpdates

/-!
## 2. Unsafe `PL` Implementations Match `ITree` Specs (`ExternFnBodySound`)

Verifies `fromRefExternOf τ` and `asRefExternOf τ` parametrically for **any** borrow-free
`(τ : LLBC.Ty)` (`(toSymbolicTy τ).hasBorrows = Bool.false`) against `shrPtrMagicSpecs`, then
instantiates at `τ = .int`. Notice how `ConcreteAbsInterpG`'s `wpM`-free first conjunct has
`pureShr = !emitBack = Bool.false` and is discharged vacuously (`iintro %h; cases h`)!
-/

section UnsafeImplMatchesITreeSpec

local instance instInvGS_of_LLBCGS_sec2 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] : InvGS_gen hlc GF :=
  PL.Iris.PLGS.invGS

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
private theorem toSymbolicTy_sizeof_eq (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).sizeof = τ.sizeof := by
  induction τ <;> simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof]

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

/-- Parametric backward `ConcreteAbsInterpG` (`pureShr = false`) for `fromRefBackFnOf`:
    evaluates `shrFree` directly at `(a, q, v_in_llbc)` and reassembles
    `rawShrTok ℓ_pl F.toShrFrac v_in_llbc` with zero ticket ghost state. -/
private theorem fromRefBack_concreteAbsInterpG_ty {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (τ : LLBC.Ty) (ℓ_pl : LLBC.Loan) (a : PL.Addr)
    (F : LLBCSharp.IrisWP.PosFrac) (q : Qp) (v_in_llbc : LLBC.Val)
    (v_back : LLBCSharp.BackClosure RawPtrShrE)
    (hv_eq : ∀ loanHVs, v_back loanHVs =
      ITree.bind (fromRefBackFnOf τ a q v_in_llbc) fun _ => .ret []) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      ((ℓ_pl ↦shr{q} v_in_llbc) -∗ LLBCSharp.IrisWP.shrLoanTokFrac ℓ_pl F.toShrFrac v_in_llbc) -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ RawPtrShrE { mspecs := shrPtrMagicSpecs } E
        [] [] [] [(ℓ_pl, F.toShrFrac, v_in_llbc)] v_back Bool.false := by
  letI : HasMagicSpecs GF RawPtrShrE := { mspecs := shrPtrMagicSpecs }
  iintro #Haddr Hrem
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro %hpure; cases hpure
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp _ _
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
  subst hnil
  irevert Hwp
  dsimp only [wpMWith, shrPtrMagicSpecs]
  rw [hv_eq [], wpWith_hoareAll_bind_trigger_eq]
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
  iexists []
  isplitl []; · ipureintro; rfl
  iframe HΨ
  dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs, LLBCSharp.IrisWP.rawShrTokBag,
    LLBCSharp.IrisWP.rawShrTok]
  isplitl []; · ipureintro; trivial
  isplitr []
  · iexists a
    iframe Haddr
    iapply Hrem
    unfold LLBC.Iris.shrLoanTok
    iexists a
    iframe Haddr Hcells
  · ipureintro; trivial

/-- Parametric soundness of `fromRefExternOf τ hnb name` for **any** borrow-free
    `τ : LLBC.Ty` (`(toSymbolicTy τ).hasBorrows = Bool.false`). -/
theorem fromRef_externFnBodySound_ty {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {lp : LinkedProg RawPtrShrE}
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) {name : String}
    (hfind_sem : lp.fnEnv name = some (fromRefExternOf τ hnb name).fSem)
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E (shrPtrMagicSpecs (GF := GF)) lp (fromRefExternOf τ hnb name) := by
  refine externFnBodySound_of_fnLean (ef := fromRefExternOf τ hnb name)
    (fLean := fromRefFnOf τ hnb name) hfind_sem rfl
    fun i hi_fn hi_fd u_anons args hl_llbc hl_hvs hl_u hargs_eq htm hshr => ?_
  dsimp only [fromRefExternOf, ExternFun.ofFnLean] at args hl_llbc hl_u hargs_eq htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls
    simpa [hi_fd, fromRefSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases x : i.arg_pls with _ | ⟨v, _ | _⟩ <;> simp_all
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases x : i.arg_llbcs with _ | ⟨v, _ | _⟩ <;> simp_all [fromRefSigOf]
  obtain ⟨u_in, hu_in⟩ : ∃ u, u_anons = [u] := by
    rcases x : u_anons with _ | ⟨u, _ | _⟩ <;> simp_all [fromRefSigOf]
  rw [hv_arg_llbc, hargs_eq] at htm hshr
  dsimp only [fromRefSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.toDataTuple, LLBCSharp.toDataVal, List.map, List.zip_cons_cons,
    List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    cases htm₀ with
    | plain hnb_ref _ => cases hnb_ref
    | @shr _ _ ℓ_pl _ _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        LLBCSharp.IrisWP.llbcShrLeaves] at hshr
      obtain ⟨x_shr, hx_shr⟩ : ∃ x_shr, i.shrArgs = [x_shr] := by
        rcases hx : i.shrArgs with _ | ⟨x, _ | _⟩
        · rw [hx] at hshr; cases hshr
        · exact ⟨x, rfl⟩
        · rw [hx] at hshr; cases hshr with | cons _ htail => cases htail
      rw [hx_shr] at hshr ⊢
      cases hshr with
      | cons hhead _ =>
        rcases x_shr with ⟨ρ_in, ℓ_in, F_in, v_in_llbc⟩
        dsimp only at hhead
        rcases hhead with ⟨rfl, hℓ_eq, hplain_in, _⟩
        subst ℓ_in
        rw [hvs_in, hv_arg_llbc, hu_in]
        dsimp only [fromRefExternOf, ExternFun.ofFnLean, fromRefSigOf, fromRefPLDeclOf,
          LLBC.FunSig.toSymbolicStub, List.zip_cons_cons, List.zip_nil_left,
          List.replicate, List.map]
        iintro #Hinv #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
          %hframe Hret_sz Hret_sl Hblocks
        rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
        obtain ⟨b_r, rfl⟩ : ∃ b_r, paramBlocks = [b_r] := by
          rcases paramBlocks with _ | ⟨b, _ | _⟩ <;> simp_all
        have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
        subst hlb_nil
        have hr : calleeEnv "r" = some b_r := by simpa [PL.lookupVarBlock] using henv "r"
        have hret : calleeEnv "ret" = some retBlock := by simpa [PL.lookupVarBlock] using henv "ret"
        icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨Harg0, _⟩
        irevert Harg0; dsimp only [LLBC.Iris.HasValConcretizes]
        iintro ⟨⟨%a, %hvs_eq, #Haddr⟩, Hanon⟩; subst hvs_eq
        irevert Htoks; dsimp only [LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok]
        iintro ⟨⟨%a', Hshr_f, #Haddr'⟩, _⟩
        icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr' with %ha_eq; subst ha_eq
        icases LLBCSharp.IrisWP.shrLoanTokFrac_extract_uniform ℓ_pl F_in v_in_llbc $$ Hshr_f
          with ⟨%q, Hshr_tok, Hrem⟩
        irevert Hshr_tok; unfold LLBC.Iris.shrLoanTok; iintro ⟨%a'', #Haddr'', Hcells⟩
        icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr'' with %ha_eq'; subst ha_eq'
        irevert Hblocks; simp only [List.zip_cons_cons, List.zip_nil_left, List.append_nil]
        iintro Hblocks
        iapply _root_.Iris.fupd_wp
        irevert Hwp
        dsimp only [fromRefFnOf, shrPtrMagicSpecs]
        erw [wpWith_hoareAll_bind_trigger_eq]
        dsimp only [shrPtrMagicSpec]
        iintro Hmagic
        imod Hmagic with ⟨%_, _, Hpost⟩
        imod (llbcInv_borrowShr_to_rawPtr a.blockId a.offset hsub) $$ Hinv Hanon with Hanon_ptr
        ispecialize Hpost $$ %(a, q, v_in_llbc) [Hcells]
        · iframe Hcells; ipureintro; exact hplain_in
        imod Hpost with Hcont; irevert Hcont; erw [wpWith_ret]
        iintro Hfupd_Ψ; imodintro
        letI : HasMagicSpecs GF RawPtrShrE := { mspecs := shrPtrMagicSpecs }
        iapply (wp_copy_ptr_pl_body (st := st) (E := E) (a := a)
          (Φ := LLBCSharp.IrisWP.funSpecPost E i) hr hret) $$ Hret_sz Hret_sl Hblocks
        iintro !>
        unfold LLBCSharp.IrisWP.funSpecPost
        rw [hi_fd, hv_arg_llbc, hx_shr]
        irevert Hfupd_Ψ
        dsimp only [fromRefExternOf, ExternFun.ofFnLean, fromRefSigOf,
          LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
          LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
          LLBCSharp.wrapReturnData, LLBCSharp.wrapBackTuple, LLBCSharp.EraseReturn,
          LLBCSharp.toDataVal, List.isEmpty_cons, List.map]
        simp only [Bool.true_or, Bool.or_false, Bool.and_true, Bool.not_false,
          List.length_singleton, ↓reduceDIte, ↓reduceIte]
        erw [cast_eq]
        dsimp only
        iintro Hfupd_Ψ
        have hout_eq : ([] : List LLBCSharp.DataTy) =
            List.flatMap (fun τ' => LLBCSharp.Ty.mutBorrowDataTysAt 0 τ')
              [LLBCSharp.Ty.ref 0 (LLBCSharp.toSymbolicTy τ)] := by
          simpa [fromRefSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy] using
            fromRefBackOutTys_eq hnb name
        iexists (.rawPtr a.blockId a.offset), u_in, (.rawPtr a.blockId a.offset),
          [LLBCSharp.wrapBackClosure
            (LLBCSharp.Ty.mutBorrowDataTysAt 0 (LLBCSharp.toSymbolicTy τ).rawPtr)
            (List.flatMap (fun τ' => LLBCSharp.Ty.mutBorrowDataTysAt 0 τ')
              [LLBCSharp.Ty.ref 0 (LLBCSharp.toSymbolicTy τ)])
            (cast (congrArg (LLBCSharp.EraseBackClosure RawPtrShrE []) hout_eq)
              (fun (_ : Unit) => fromRefBackFnOf τ a q v_in_llbc))], []
        isplitl []
        · ipureintro
          exact ⟨rfl, rfl, rfl, .plain rfl (.rawPtr a.blockId a.offset _), rfl, .nil⟩
        isplitl []; · dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rcases a with ⟨bi, off⟩; rfl
        isplitl [Hanon_ptr]; · iexact Hanon_ptr
        isplitl []; · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
        isplitl [Hfupd_Ψ]; · iexact Hfupd_Ψ
        dsimp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt]
        isplitr []
        · rw [show List.flatMap (fun q => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
              [(("r", LLBCSharp.Ty.ref 0 (LLBCSharp.toSymbolicTy τ)), Val.borrowShr ℓ_pl)] = [] from rfl,
            List.map_nil]
          simp only [Bool.not_true, List.filter, beq_self_eq_true, List.map]
          iapply (fromRefBack_concreteAbsInterpG_ty τ ℓ_pl a F_in q v_in_llbc _ ?_) $$
            Haddr [Hrem]
          · intro loanHVs
            erw [wrapBackClosure_cast hout_eq]
            simp [LLBCSharp.wrapBackClosure, LLBCSharp.toDataTupleD]
            rfl
          · unfold LLBC.Iris.shrLoanTok; iexact Hrem
        · ipureintro; trivial

/-- Soundness of `fromRefExtern` (at `τ = .int`). -/
theorem fromRef_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E (shrPtrMagicSpecs (GF := GF)) linkedProg fromRefExtern := by
  have hfind : linkedProg.fnEnv "from_ref" = some (fromRefExternOf .int rfl).fSem := by
    change some fromRefExtern.fSem = some (fromRefExternOf .int rfl).fSem
    rw [fromRefExternOf_int_eq]
  have hs := fromRef_externFnBodySound_ty (st := st) (GF := GF) (lp := linkedProg)
    .int rfl hfind hsub
  rw [fromRefExternOf_int_eq] at hs
  exact hs

/-- Parametric backward `ConcreteAbsInterpG` (`pureShr = false`) for `asRefBackFnOf`:
    evaluates `shrRelease` directly at `(a, q, v_out)` and hands `shrPlainCells q a v_out`
    back to `ITree` with zero ticket ghost state. -/
private theorem asRefBack_concreteAbsInterpG_ty {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (τ : LLBC.Ty) (ℓ_fresh : LLBC.Loan)
    (a : PL.Addr) (q : Qp) (v_out : LLBC.Val)
    (v_back : LLBCSharp.BackClosure RawPtrShrE)
    (hv_eq : ∀ loanHVs, v_back loanHVs =
      ITree.bind (asRefBackFnOf τ a q v_out) fun _ => .ret []) :
    ⊢@{IProp GF}
      (ℓ_fresh ↦addr a) -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ RawPtrShrE { mspecs := shrPtrMagicSpecs } E
        [] [] [(ℓ_fresh, (LLBCSharp.IrisWP.PosFrac.const q).toShrFrac, v_out)] []
        v_back Bool.false := by
  letI : HasMagicSpecs GF RawPtrShrE := { mspecs := shrPtrMagicSpecs }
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
  icases (LLBCSharp.IrisWP.shrLoanTokFrac_const_equiv ℓ_fresh q v_out).mp $$ Hshr_f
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
theorem asRef_externFnBodySound_ty {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {lp : LinkedProg RawPtrShrE}
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) {name : String}
    (hfind_sem : lp.fnEnv name = some (asRefExternOf τ hnb name).fSem)
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E (shrPtrMagicSpecs (GF := GF)) lp (asRefExternOf τ hnb name) := by
  refine externFnBodySound_of_fnLean (ef := asRefExternOf τ hnb name)
    (fLean := asRefFnOf τ hnb name) hfind_sem rfl
    fun i hi_fn hi_fd u_anons args hl_llbc hl_hvs hl_u hargs_eq htm hshr => ?_
  dsimp only [asRefExternOf, ExternFun.ofFnLean] at args hl_llbc hl_u hargs_eq htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; simpa [hi_fd, asRefSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases x : i.arg_pls with _ | ⟨v, _ | _⟩ <;> simp_all
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases x : i.arg_llbcs with _ | ⟨v, _ | _⟩ <;> simp_all [asRefSigOf]
  obtain ⟨u_in, hu_in⟩ : ∃ u, u_anons = [u] := by
    rcases x : u_anons with _ | ⟨u, _ | _⟩ <;> simp_all [asRefSigOf]
  rcases args with ⟨bi, off⟩
  rw [hv_arg_llbc, hargs_eq] at htm hshr
  dsimp only [asRefSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.toDataTuple, LLBCSharp.toDataVal, List.map, List.zip_cons_cons,
    List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    cases htm₀ with
    | plain _ hplain_in =>
      cases hplain_in with
      | rawPtr bi off _ =>
        have hshr_nil : i.shrArgs = [] := by
          rcases hx : i.shrArgs with _ | ⟨_, _⟩
          · rfl
          · rw [hx] at hshr; cases hshr
        rw [hvs_in, hv_arg_llbc, hu_in, hshr_nil]
        dsimp only [asRefExternOf, ExternFun.ofFnLean, asRefSigOf, asRefPLDeclOf,
          LLBC.FunSig.toSymbolicStub, List.zip_cons_cons, List.zip_nil_left,
          List.replicate, List.map_nil]
        iintro #Hinv #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
          %hframe Hret_sz Hret_sl Hblocks
        rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
        obtain ⟨b_p, rfl⟩ : ∃ b_p, paramBlocks = [b_p] := by
          rcases paramBlocks with _ | ⟨b, _ | _⟩ <;> simp_all
        have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
        subst hlb_nil
        have hp : calleeEnv "p" = some b_p := by simpa [PL.lookupVarBlock] using henv "p"
        have hret : calleeEnv "ret" = some retBlock := by simpa [PL.lookupVarBlock] using henv "ret"
        icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨Harg0, _⟩
        irevert Harg0; dsimp only [LLBC.Iris.HasValConcretizes]
        iintro ⟨%hvs_eq, Hanon⟩; subst hvs_eq
        irevert Hblocks; simp only [List.zip_cons_cons, List.zip_nil_left, List.append_nil]
        iintro Hblocks
        iapply _root_.Iris.fupd_wp
        irevert Hwp
        dsimp only [asRefFnOf, shrPtrMagicSpecs]
        erw [wpWith_hoareAll_bind_trigger_eq]
        dsimp only [shrPtrMagicSpec]
        iintro Hmagic
        imod Hmagic with ⟨%idx, ⟨%hpty, Hcells⟩, Hpost⟩
        rcases idx with ⟨q, v_out, x_out⟩
        imod (llbcInv_mint_anon_borrowShr hsub) $$ Hinv Hanon Hcells
          with ⟨%ℓ_fresh, #Haddr_fresh, Hanon_bor, Hloan_fresh⟩
        ispecialize Hpost $$ %(x_out, q, v_out) []
        · ipureintro; rfl
        imod Hpost with Hcont; irevert Hcont; erw [wpWith_ret]
        iintro Hfupd_Ψ; imodintro
        letI : HasMagicSpecs GF RawPtrShrE := { mspecs := shrPtrMagicSpecs }
        iapply (wp_copy_ptr_pl_body (st := st) (E := E) (a := ⟨bi, off⟩)
          (Φ := LLBCSharp.IrisWP.funSpecPost E i) hp hret) $$ Hret_sz Hret_sl Hblocks
        iintro !>
        unfold LLBCSharp.IrisWP.funSpecPost
        rw [hi_fd, hv_arg_llbc, hshr_nil]
        irevert Hfupd_Ψ
        dsimp only [asRefExternOf, ExternFun.ofFnLean, asRefSigOf,
          LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
          LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
          LLBCSharp.wrapReturnData, LLBCSharp.wrapBackTuple, LLBCSharp.EraseReturn,
          LLBCSharp.toDataVal, List.isEmpty_cons, List.map]
        simp only [Bool.true_or, Bool.and_true, Bool.not_false,
          List.length_singleton, ↓reduceDIte, ↓reduceIte]
        erw [cast_eq]
        dsimp only
        iintro Hfupd_Ψ
        have hin_eq : ([] : List LLBCSharp.DataTy) =
            LLBCSharp.Ty.mutBorrowDataTysAt 0 (LLBCSharp.Ty.ref 0 (LLBCSharp.toSymbolicTy τ)) :=
          (mutBorrowDataTysAt_eq_nil_of_hasBorrows_false hnb 0).symm
        iexists (.borrowShr ℓ_fresh), u_in, LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x_out,
          [LLBCSharp.wrapBackClosure
            (LLBCSharp.Ty.mutBorrowDataTysAt 0 (LLBCSharp.Ty.ref 0 (LLBCSharp.toSymbolicTy τ)))
            (List.flatMap (fun τ' => LLBCSharp.Ty.mutBorrowDataTysAt 0 τ')
              [(LLBCSharp.toSymbolicTy τ).rawPtr])
            (cast (congrArg (fun xs => LLBCSharp.EraseBackClosure RawPtrShrE xs []) hin_eq)
              (fun (_ : Unit) => asRefBackFnOf τ ⟨bi, off⟩ q v_out))],
          [(0, ℓ_fresh, LLBCSharp.IrisWP.PosFrac.const q, v_out)]
        isplitl []
        · ipureintro; refine ⟨rfl, rfl, rfl, .shr hnb, rfl, .cons ⟨rfl, rfl, hpty, hpty.sizeof_eq⟩ .nil⟩
        isplitl []
        · dsimp only [LLBC.Iris.HasValConcretizes]
          iexists ⟨bi, off⟩
          isplitl []
          · ipureintro; rfl
          · iexact Haddr_fresh
        isplitl [Hanon_bor]; · iexact Hanon_bor
        isplitl [Hloan_fresh]
        · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok]
          isplitr []
          · iexists ⟨bi, off⟩; iframe Haddr_fresh
            rw [LLBCSharp.IrisWP.PosFrac.const_toShrFrac]
            iapply (LLBCSharp.IrisWP.shrLoanTokFrac_const_equiv ℓ_fresh q v_out).mpr $$ Hloan_fresh
          · ipureintro; trivial
        isplitl [Hfupd_Ψ]; · iexact Hfupd_Ψ
        dsimp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt]
        isplitr []
        · rw [show List.flatMap (fun q => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
              [(("p", (LLBCSharp.toSymbolicTy τ).rawPtr), Val.rawPtr bi off)] = [] from rfl,
            List.map_nil]
          simp only [Bool.not_true, List.filter, beq_self_eq_true, List.map]
          iapply (asRefBack_concreteAbsInterpG_ty τ ℓ_fresh ⟨bi, off⟩ q v_out _ ?_) $$
            Haddr_fresh
          intro loanHVs
          erw [wrapBackClosure_cast_in hin_eq]
          simp [LLBCSharp.wrapBackClosure]
          rfl
        · ipureintro; trivial

/-- Soundness of `asRefExtern` (at `τ = .int`). -/
theorem asRef_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E (shrPtrMagicSpecs (GF := GF)) linkedProg asRefExtern := by
  have hfind : linkedProg.fnEnv "as_ref" = some (asRefExternOf .int rfl).fSem := by
    change some asRefExtern.fSem = some (asRefExternOf .int rfl).fSem
    rw [asRefExternOf_int_eq]
  have hs := asRef_externFnBodySound_ty (st := st) (GF := GF) (lp := linkedProg)
    .int rfl hfind hsub
  rw [asRefExternOf_int_eq] at hs
  exact hs

end UnsafeImplMatchesITreeSpec

/-!
## 3. Manual Borrow-Checking, High-Level `ITree` WPs & Order Sensitivity
-/

section ManualBorrowCheckAndHighLevelWPs

local instance instInvGS_of_LLBCGS {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] :
    InvGS_gen hlc GF :=
  PL.Iris.PLGS.invGS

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
    [LLBC.Iris.LLBCGS hlc GF]
    (E : CoPset) (x : Int) :
    ⊢@{IProp GF} wp shrPtrMagicSpecs E
      (ITree.trigger (E₁ := RawPtrShrE) (E₂ := BaseE ⊕ₑ RawPtrShrE) (RawPtrShrI.shrAlloc .int x))
      (fun o => iprop(∃ (q : Qp),
        ⌜o.2 = (q, .lit (.int x))⌝ ∗
        (o.1 ↦cell{.own q} .lit (.int x)))) := by
  dsimp only [shrPtrMagicSpecs]
  iapply (wp_hoareAll_trigger (shrPtrMagicSpec (GF := GF)) (RawPtrShrI.shrAlloc .int x) ())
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
    [LLBC.Iris.LLBCGS hlc GF]
    (E : CoPset) (a : PL.Addr) (q : Qp) (x : Int) :
    ⊢@{IProp GF}
      (a ↦cell{.own q} .lit (.int x)) -∗
      wp shrPtrMagicSpecs E
        (fromRefBackFnOf .int a q (.lit (.int x)))
        (fun _ => iprop(⌜True⌝)) := by
  iintro Hcell
  dsimp only [fromRefBackFnOf, shrPtrMagicSpecs]
  iapply (wp_hoareAll_trigger (shrPtrMagicSpec (GF := GF))
    (RawPtrShrI.shrFree .int a q (.lit (.int x))) ())
  dsimp only [shrPtrMagicSpec, shrPlainCells, LLBC.Iris.shrValCells, PL.compileLit]
  isplitl [Hcell]
  · iframe Hcell; ipureintro; rfl
  · iintro %o _; imodintro; ipureintro; trivial

theorem wp_shr_read {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (E : CoPset) (a : PL.Addr) (q : Qp) (x : Int) :
    ⊢@{IProp GF}
      (a ↦cell{.own q} .lit (.int x)) -∗
      wp shrPtrMagicSpecs E
        (ITree.trigger (E₁ := RawPtrShrE) (E₂ := BaseE ⊕ₑ RawPtrShrE) (RawPtrShrI.shrRead .int a))
        (fun o => iprop(⌜o = (x, q, .lit (.int x))⌝)) := by
  iintro Hcell
  dsimp only [shrPtrMagicSpecs]
  iapply (wp_hoareAll_trigger (shrPtrMagicSpec (GF := GF)) (RawPtrShrI.shrRead .int a)
    (q, .lit (.int x), x))
  dsimp only [shrPtrMagicSpec, shrPlainCells, LLBC.Iris.shrValCells, PL.compileLit]
  isplitl [Hcell]
  · iframe Hcell; ipureintro; exact .int x
  · iintro %o %ho
    imodintro; ipureintro; exact ho

theorem wp_shr_release {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (E : CoPset) (a : PL.Addr) (q : Qp) (x : Int) :
    ⊢@{IProp GF}
      wp shrPtrMagicSpecs E
        (asRefBackFnOf .int a q (.lit (.int x)))
        (fun _ => iprop(a ↦cell{.own q} .lit (.int x))) := by
  dsimp only [asRefBackFnOf, shrPtrMagicSpecs]
  iapply (wp_hoareAll_trigger (shrPtrMagicSpec (GF := GF))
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
    [LLBC.Iris.LLBCGS hlc GF]
    (E : CoPset) (x : Int) :
    ⊢@{IProp GF} wp shrPtrMagicSpecs E (fromRefFn x)
      (fun r => iprop(∃ (q : Qp),
        (r.1 ↦cell{.own q} .lit (.int x)) ∗
        ((r.1 ↦cell{.own q} .lit (.int x)) -∗
          wp shrPtrMagicSpecs E (r.2 ()) (fun _ => iprop(⌜True⌝))))) := by
  dsimp only [fromRefFn]
  wp_bind
  ihave Halloc := wp_shr_alloc (GF := GF) E x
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
  ihave Hw := (wp_shr_free E a q x) $$ Hcell'
  iexact Hw

/-- **Ghost-state-free high-level `ITree` spec for `as_ref`**:
    borrows any positive fraction `q : Qp` of `a ↦cell{.own q} .lit (.int x)` and yields
    `(x, back)` together with the `ITree` `WP` for `back ()` restoring `a ↦cell{.own q} .lit (.int x)`. -/
theorem wp_as_ref {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (E : CoPset) (a : PL.Addr) (q : Qp) (x : Int) :
    ⊢@{IProp GF}
      (a ↦cell{.own q} .lit (.int x)) -∗
      wp shrPtrMagicSpecs E (asRefFn a)
        (fun r => iprop(⌜r.1 = x⌝ ∗
          wp shrPtrMagicSpecs E (r.2 ())
            (fun _ => iprop(a ↦cell{.own q} .lit (.int x))))) := by
  iintro Hcell
  dsimp only [asRefFn]
  wp_bind
  ihave Hrd := (wp_shr_read E a q x) $$ Hcell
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
    iapply (wp_shr_release E a q x)

/-- High-level `ITree` verification of `main`:
    1. Obtains `a ↦cell{.own q} .lit (.int 21)` from `from_ref(&x)`,
    2. Splits `q = q.half + q.half` across **two concurrently live** `as_ref(p)` calls (`r1` and `r2`),
    3. Evaluates `sum = *r1 + *r2 = 42` while both borrows remain active,
    4. Runs `back_as1 ()` and `back_as2 ()` to recombine `q.half + q.half = q`,
    5. Runs `back_from ()` to end `'0`, mutates `x = 42 + 1 = 43`, and verifies `assert!(x == 43)`. -/
theorem wp_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] :
    ⊢@{IProp GF} wp shrPtrMagicSpecs ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_step_later
  wp_bind
  ihave Halloc := wp_shr_alloc (GF := GF) ⊤ 21
  iapply wpWith_wand $$ [] Halloc
  iintro %x ⟨%q, %hx, Hcell⟩
  rcases x with ⟨⟨bi, off⟩, q_f, v_f⟩
  injection hx with hq_eq hv_eq
  subst q_f v_f
  irevert Hcell
  dsimp only
  iintro ⟨Hcell₁, Hcell₂⟩
  wp_step_later
  wp_bind
  ihave Hrd1 := (wp_shr_read ⊤ ⟨bi, off⟩ q.half 21) $$ Hcell₁
  iapply wpWith_wand $$ [Hcell₂] Hrd1
  iintro %x_1 %hx1
  subst hx1
  wp_step_later
  wp_bind
  ihave Hrd2 := (wp_shr_read ⊤ ⟨bi, off⟩ q.half 21) $$ Hcell₂
  iapply wpWith_wand $$ [] Hrd2
  iintro %x_2 %hx2
  subst hx2
  wp_bind
  ihave Hrel1 := wp_shr_release (GF := GF) ⊤ ⟨bi, off⟩ q.half 21
  iapply wpWith_wand $$ [] Hrel1
  iintro %_ Hcell₁'
  wp_bind
  ihave Hrel2 := wp_shr_release (GF := GF) ⊤ ⟨bi, off⟩ q.half 21
  iapply wpWith_wand $$ [Hcell₁'] Hrel2
  iintro %_ Hcell₂'
  ihave Hcell_full : (⟨bi, off⟩ ↦cell{.own q} .lit (.int 21)) $$ [Hcell₁' Hcell₂']
  · isplitl [Hcell₁']
    · iexact Hcell₁'
    · iexact Hcell₂'
  wp_bind
  ihave Hfree := (wp_shr_free ⊤ ⟨bi, off⟩ q 21) $$ Hcell_full
  iapply wpWith_wand $$ [] Hfree
  iintro %_ %_
  simp only [show (21 : Int) + 21 + 1 = 43 from rfl, ↓reduceIte]
  wp_pures

/-- Order sensitivity (soundness in `LLBC.Iris.LLBCS`): ending `from_ref`'s region abstraction
    (`fromRefBackFnOf .int a q v_llbc`) without returning the borrowed `PL` cell is unprovable
    in `ITree.Iris.wp shrPtrMagicSpecs`. -/
theorem premature_fromRefBack_not_provable (a : PL.Addr) (q : Qp) (v_llbc : LLBC.Val) :
    ¬ (∀ [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        wp shrPtrMagicSpecs ⊤ (fromRefBackFnOf .int a q v_llbc) (fun _ => iprop(⌜True⌝))) := by
  intro H
  have Hfalse : ⊢@{IProp LLBC.Iris.LLBCS} False := by
    refine _root_.Iris.fupd_soundness .hasLC 0 (E1 := ⊤) (E2 := ⊤) fun instInv => ?_
    letI := instInv
    iintro _
    imod (ghost_map_alloc_empty :
        ⊢@{IProp LLBC.Iris.LLBCS} |==> ∃ γ, γ ↪●MAP (∅ : PL.Iris.FnEnvF PL.FunDecl)) with ⟨%γfn, _⟩
    imod (ghost_map_alloc_empty :
        ⊢@{IProp LLBC.Iris.LLBCS} |==> ∃ γ, γ ↪●MAP (∅ : PL.MemF Nat)) with ⟨%γsz, _⟩
    imod (ghost_map_alloc_empty :
        ⊢@{IProp LLBC.Iris.LLBCS} |==> ∃ γ, γ ↪●MAP (∅ : PL.Iris.AddrMapF PL.Cell))
      with ⟨%γcell, Hcell_auth⟩
    imod (ghost_map_alloc_empty :
        ⊢@{IProp LLBC.Iris.LLBCS} |==> ∃ γ, γ ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val)) with ⟨%γloc, _⟩
    imod (ghost_map_alloc_empty :
        ⊢@{IProp LLBC.Iris.LLBCS} |==> ∃ γ, γ ↪●MAP (∅ : LLBC.Iris.LoanMapF PL.Addr))
      with ⟨%γaddr, Haddr_auth⟩
    let instLLBC : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS :=
      { toLLBCGpreS := inferInstance
        invGS := instInv
        fnName := γfn
        sizeName := γsz
        cellName := γcell
        locName := γloc
        addrName := γaddr }
    letI := instLLBC
    have H' : ⊢@{IProp LLBC.Iris.LLBCS}
        wp shrPtrMagicSpecs ⊤ (fromRefBackFnOf .int a q v_llbc) (fun _ => iprop(⌜True⌝)) :=
      @H instLLBC
    dsimp only [fromRefBackFnOf, shrPtrMagicSpecs] at H'
    rw [LeanDev.ITree.Iris.wp_trigger_inr] at H'
    dsimp only [MagicSpecs.ofHoareAll, MagicSpecs.ofHoare, shrPtrMagicSpec] at H'
    imod H' with ⟨%_, ⟨%hsz1, Hcells⟩, _⟩
    have hsz1 : v_llbc.sizeof = 1 := hsz1
    cases v_llbc with
    | extern e _ _ =>
      cases e <;> simp [LLBC.Val.sizeof, LLBC.ExternTy.sizeof] at hsz1
    | lit l | rawPtr _ _ =>
      irevert Hcells
      dsimp only [shrPlainCells, LLBC.Iris.shrValCells, PL.Iris.pointsToCell]
      iintro Hc
      icases ghost_map_lookup $$ Hcell_auth Hc with %hget
      rw [Iris.Std.LawfulPartialMap.get?_empty (M := PL.Iris.AddrMapF)] at hget
      cases hget
    | bot σ =>
      irevert Hcells
      dsimp only [shrPlainCells, LLBC.Iris.shrValCells]
      iintro ⟨%vs, %hlen, Hsl⟩
      rcases vs with _ | ⟨c, _⟩
      · simp at hlen; have := σ.sizeof_pos; omega
      · irevert Hsl
        dsimp only [PL.Iris.pointsToSlice, PL.Iris.pointsToCell]
        iintro ⟨Hc, _⟩
        icases ghost_map_lookup $$ Hcell_auth Hc with %hget
        rw [Iris.Std.LawfulPartialMap.get?_empty (M := PL.Iris.AddrMapF)] at hget
        cases hget
    | pair v₀ v₁ =>
      have := v₀.sizeof_pos; have := v₁.sizeof_pos
      dsimp only [LLBC.Val.sizeof] at hsz1; omega
    | left v₀ _ | right v₀ _ =>
      have := v₀.sizeof_pos
      dsimp only [LLBC.Val.sizeof] at hsz1; omega
    | borrowMut _ _ =>
      irevert Hcells
      dsimp only [shrPlainCells, LLBC.Iris.shrValCells, PL.Iris.pointsToCell]
      iintro ⟨%_, _, Hc, _⟩
      icases ghost_map_lookup $$ Hcell_auth Hc with %hget
      rw [Iris.Std.LawfulPartialMap.get?_empty (M := PL.Iris.AddrMapF)] at hget
      cases hget
    | borrowShr _ | borrowRes _ =>
      irevert Hcells
      dsimp only [shrPlainCells, LLBC.Iris.shrValCells, PL.Iris.pointsToCell]
      iintro ⟨%_, _, Hc⟩
      icases ghost_map_lookup $$ Hcell_auth Hc with %hget
      rw [Iris.Std.LawfulPartialMap.get?_empty (M := PL.Iris.AddrMapF)] at hget
      cases hget
    | loanMut ℓ _ | loanShr ℓ _ =>
      irevert Hcells
      dsimp only [shrPlainCells, LLBC.Iris.shrValCells, LLBC.Iris.loanAddrTok]
      iintro Htok_a
      icases ghost_map_lookup $$ Haddr_auth Htok_a with %hget
      rw [Iris.Std.LawfulPartialMap.get?_empty (M := LLBC.Iris.LoanMapF)] at hget
      cases hget
    | loc _ _ | ptr _ =>
      irevert Hcells; dsimp only [shrPlainCells, LLBC.Iris.shrValCells]; iintro Hfalse
      iexfalso; iexact Hfalse
  exact _root_.Iris.pure_soundness Hfalse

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

local instance instInvGS_of_LLBCGS_adeq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] : InvGS_gen hlc GF :=
  PL.Iris.PLGS.invGS

/-- Closed Iris `.NotStuck` adequacy for `main`: combines manual `BorrowChecksSem` (`mainManualReorg`),
    `fromRef_externFnBodySound`, `asRef_externFnBodySound`, and `wp_main` via
    `pl_adequate_unit_of_linkedProg_wp_gen` at `GF := LLBC.Iris.LLBCS`. -/
theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_unit_of_linkedProg_wp_gen (GF := LLBC.Iris.LLBCS)
    (lp := linkedProg) (sig := mainDecl.sig)
    (by decide)
    (fun ef hef => by
      simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
      rcases hef with rfl | rfl
      · exact fromRef_wellFormed
      · exact asRef_wellFormed)
    safe_borrowChecksSem
    rfl rfl rfl main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main)
    rfl
    (wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl)
    (fun [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS] => ?_)
  iintro _
  imodintro
  iexists (shrPtrMagicSpecs (GF := LLBC.Iris.LLBCS))
  isplitl []
  · ipureintro
    intro ef hef
    simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
    rcases hef with rfl | rfl
    · exact fromRef_externFnBodySound CoPset.subseteq_top
    · exact asRef_externFnBodySound CoPset.subseteq_top
  · iapply wp_main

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
