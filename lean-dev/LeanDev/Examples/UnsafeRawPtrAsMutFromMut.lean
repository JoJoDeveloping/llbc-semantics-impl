import LeanDev.Examples.Utils
import LeanDev.LinkedProg

namespace LeanDev.LLBC.UnsafeRawPtrAsMutFromMut

open LeanDev.LLBC Ergonomics
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

/-!
# Case Study: Unsafe Raw Mutable Pointers (`from_mut` + `as_mut`) with Untyped `HLLC` Pointers & Explicit Sizes

Verifies unsafe Rust-style raw-pointer conversions `from_mut<'0, T>(&'0 mut T) -> *mut T` and
`as_mut<'0, T>(*mut T) -> &'0 mut T` (parametrically in Section 2 for any borrow-free `T`, and
linked end-to-end at `T = int` against a safe `LLBC` client `main`) down to a closed Iris
`.NotStuck` adequacy theorem (`main_adequate`):

- **Why `HLLC` pointers are untyped (`HLLC.Ty.ptr`) and `.magic` primitives take explicit `sz : int`**:
  - While `LLBC` and `LLBCSharp` retain typed `*mut τ` for Rust MIR type-checking, `HLLC` erases
    `*mut τ` to the untyped 0-argument type `ptr`, matching untyped pointers in `PL`.
  - Consequently, `"ptr_read"` (`ptr_read(p, sz)`) takes an explicit cell count `sz` alongside
    `p : ptr`—exactly like `PL`'s `copy (*p) sz` (`Expr.load p sz`)—and relies on its annotated
    first-order `retTy : HLLC.Ty` to decode the loaded `HLLC` value.
  - Likewise, `"ptr_alloc"` (`ptr_alloc(sz, v_r)`) and `"ptr_write"` (`ptr_write(p, sz, y)`) take
    `sz` because untyped `HLLC` sum values (`inl`/`inr`) do not record the sibling branch's width
    (`τ₁.sizeof - v.sizeof` padding cells in `PL`), and `p : ptr` carries no pointee type.
  - All three primitives own `plainCells a v_llbc := LLBC.Iris.valCells (fun _ => ⟨0, 0⟩) a v_llbc`,
    which at `v_llbc = .lit (.int x)` reduces definitionally to `a ↦cell .lit (.int x)` (`sz = 1`).
- **Manual `BorrowChecksHLLC` derivation (`mainManualReorg` & `safe_borrowChecksHLLC`)**:
  Because `*mut int` carries no lifetime, `A_from_mut` holds zero active loans in `Ω`, so lifetime-only
  heuristics keep `A_as_mut` borrows alive across subsequent `as_mut(copy p)` calls and end `A_from_mut`
  prematurely before `A_as_mut`. Our explicit `ReorgStep` schedule ends each `A_as_mut` (`ptr_write`)
  before the next `ptr_read` and before `A_from_mut` (`ptr_read`), aligning borrow termination with
  linear `a ↦cell _` ownership in `HLLC`.

### File Organization
- **Definitions**: Parametric `from_mut<τ>` / `as_mut<τ>` signatures, `PL` bodies, and `HLLC` bodies
  (`fromMutHLLCBody`, `asMutHLLCBody`), polymorphic `plainCells` & `HoareMagicSpec` table
  (`rawPtrMagicSpecs`), safe client (`mainDecl`), and manual `BorrowChecksHLLC` translation (`prog_hllc`).
- **1. Ghost Updates**: Type-polymorphic `LLBCInv` view shifts (`llbcInv_extract_anon_borrowMut`,
  `llbcInv_alloc_anon_borrowMut`, `llbcInv_mint_anon_borrowMut`) over `plainCells a v`.
- **2. Unsafe `PL` Implementations Match `HLLC` Specs**: `PL.Iris` pointer-copy WP, backward
  `ConcreteAbsInterpG` proofs, and parametric `fromMut_externFnBodySound_ty` & `asMut_externFnBodySound_ty`
  for arbitrary borrow-free `τ : LLBC.Ty` (instantiated at `.int`).
- **3. Manual Borrow-Checking & High-Level `HLLC` WPs**: `safe_borrowChecksHLLC`, composable specs
  `wp_from_mut` & `wp_as_mut`, `wp_main`, and order-sensitivity (`premature_fromMutBack_not_provable`).
- **4. Connecting to Adequacy**: `HLLC` typing, `MagicSpecs` simplifier compatibility across all
  first-order return types, and closed `.NotStuck` adequacy (`main_adequate`).
-/

/-! ## Program & Specification Definitions -/

section Definitions

/-- Parametric external `LLBC` signature: `fn from_mut<'0>(r : &'0 mut τ) -> *mut τ`. -/
def fromMutSigOf (τ : LLBC.Ty) (name : String := "from_mut") : LLBC.FunSig :=
  { name := name
    regions := [0]
    params := [("r", .refMut 0 τ)]
    retTy := .rawPtr τ }

/-- `PL` implementation of `from_mut`: 1-word pointer copy (`ret := copy r 1; return`),
    independent of `τ` because `&'0 mut τ` and `*mut τ` are both 1-cell pointers in `PL`. -/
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

/-- Backward closure value produced by `from_mut<τ>` at physical address `⟨bi, off⟩`:
    `λ _ => magic! ptr_read(ptr(bi, off), sz)`. -/
def fromMutBackValOf (τ : LLBC.Ty) (bi off : Nat) : HLLC.Val :=
  .lam "_" (.magic "ptr_read" (HLLC.eraseTy τ)
    [.val (.rawPtr bi off), .val (.lit (.int ↑τ.sizeof))])

/-- Parametric `HLLC` body of `from_mut<τ>`:
    `let p = magic! ptr_alloc(sz, v_r) in (p, (λ _ => magic! ptr_read(p, sz)))`. -/
def fromMutHLLCBodyOf (τ : LLBC.Ty) : HLLC.Expr :=
  .letIn "p"
    (.magic "ptr_alloc" .ptr
      [.val (.lit (.int ↑τ.sizeof)), .var (LLBCSharp.progVar "r")])
    (.pair (.var "p")
      (.lam "_" (.magic "ptr_read" (HLLC.eraseTy τ)
        [.var "p", .val (.lit (.int ↑τ.sizeof))])))

/-- Backward closure value produced by `as_mut<τ>` on raw pointer `ptr(bi, off)`:
    `λ y => magic! ptr_write(ptr(bi, off), sz, y)`. -/
def asMutBackValOf (τ : LLBC.Ty) (bi off : Nat) : HLLC.Val :=
  .lam "y" (.magic "ptr_write" .unit
    [.val (.rawPtr bi off), .val (.lit (.int ↑τ.sizeof)), .var "y"])

/-- Parametric `HLLC` body of `as_mut<τ>`:
    `let x = magic! ptr_read(v_p, sz) in (x, (λ y => magic! ptr_write(v_p, sz, y)))`. -/
def asMutHLLCBodyOf (τ : LLBC.Ty) : HLLC.Expr :=
  .letIn "x"
    (.magic "ptr_read" (HLLC.eraseTy τ)
      [.var (LLBCSharp.progVar "p"), .val (.lit (.int ↑τ.sizeof))])
    (.pair (.var "x")
      (.lam "y" (.magic "ptr_write" .unit
        [.var (LLBCSharp.progVar "p"), .val (.lit (.int ↑τ.sizeof)), .var "y"])))

def fromMutExternOf (τ : LLBC.Ty) (name : String := "from_mut") : ExternFun :=
  { sig := fromMutSigOf τ name
    hllcBody? := some (fromMutHLLCBodyOf τ)
    plDecl := fromMutPLDeclOf name }

def asMutExternOf (τ : LLBC.Ty) (name : String := "as_mut") : ExternFun :=
  { sig := asMutSigOf τ name
    hllcBody? := some (asMutHLLCBodyOf τ)
    plDecl := asMutPLDeclOf name }

abbrev fromMutSig : LLBC.FunSig := fromMutSigOf .int
abbrev fromMutPLDecl : PL.FunDecl := fromMutPLDeclOf
abbrev fromMutBackVal (bi off : Nat) : HLLC.Val := fromMutBackValOf .int bi off
abbrev fromMutHLLCBody : HLLC.Expr := fromMutHLLCBodyOf .int
abbrev fromMutExtern : ExternFun := fromMutExternOf .int

abbrev asMutSig : LLBC.FunSig := asMutSigOf .int
abbrev asMutPLDecl : PL.FunDecl := asMutPLDeclOf
abbrev asMutBackVal (bi off : Nat) : HLLC.Val := asMutBackValOf .int bi off
abbrev asMutHLLCBody : HLLC.Expr := asMutHLLCBodyOf .int
abbrev asMutExtern : ExternFun := asMutExternOf .int

/-- Loan-independent physical `PL` cell ownership of a plain `LLBC.Val` at address `a : PL.Addr`.
    For `v = .lit (.int x)`, `plainCells a (.lit (.int x))` is definitionally `a ↦cell .lit (.int x)`. -/
def plainCells {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (a : PL.Addr) (v : LLBC.Val) : IProp GF :=
  LLBC.Iris.valCells (fun _ => ⟨0, 0⟩) a v

/-- Canonical borrow-free `LLBCSharp.Ty` representative of a first-order `HLLC.Ty`
    (`.ptr` maps to `.rawPtr .unit`, which has the same 1-cell layout as every `.rawPtr τ`). -/
def toPlainSharpTy : HLLC.Ty → LLBCSharp.Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .ptr => .rawPtr .unit
  | .pair τ₀ τ₁ => .pair (toPlainSharpTy τ₀) (toPlainSharpTy τ₁)
  | .sum τ₀ τ₁ => .sum (toPlainSharpTy τ₀) (toPlainSharpTy τ₁)
  | .fn _ _ => .unit

/-- Plain-value alignment at a first-order `HLLC.Ty` `retTy`, ensuring both `OwnPlainVal v_llbc hv`,
    `HLLC.ValHasType prog hv retTy`, and exact branch-padding agreement with any borrow-free
    `τ : LLBCSharp.Ty` erasing to `retTy`. -/
def OwnPlainHLLCTy (retTy : HLLC.Ty) (v_llbc : LLBC.Val) (hv : HLLC.Val) : Prop :=
  retTy.isFirstOrder = Bool.true ∧
    LLBCSharp.IrisWP.OwnPlainValTy (toPlainSharpTy retTy) v_llbc hv

/-- `"ptr_alloc"` Hoare specification (`ptr_alloc(sz, hv) -> ptr`):
    takes `[.lit (.int ↑v_llbc.sizeof), hv]` for a plain value and yields a backing `PL` address `a`
    together with `plainCells a v_llbc` and `.rawPtr a.blockId a.offset`. -/
def ptrAllocSpec {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] :
    HLLC.Iris.HoareMagicSpec GF where
  Idx := Unit
  Pre _ retTy vs := iprop(⌜retTy = .ptr ∧
    ∃ (v_llbc : LLBC.Val) (hv : HLLC.Val),
      LLBCSharp.IrisWP.OwnPlainVal v_llbc hv ∧
      vs = [.lit (.int ↑v_llbc.sizeof), hv]⌝)
  Post _ retTy vs r := iprop(∃ (a : PL.Addr) (v_llbc : LLBC.Val) (hv : HLLC.Val),
    ⌜retTy = .ptr ∧
      vs = [.lit (.int ↑v_llbc.sizeof), hv] ∧
      LLBCSharp.IrisWP.OwnPlainVal v_llbc hv ∧
      r = .val (.rawPtr a.blockId a.offset)⌝ ∗
    plainCells a v_llbc)

/-- `"ptr_read"` Hoare specification (`ptr_read(p, sz) -> retTy`):
    consumes `plainCells a v_llbc` at `[.rawPtr a.blockId a.offset, .lit (.int ↑v_llbc.sizeof)]`
    for `OwnPlainHLLCTy retTy v_llbc hv` and returns `.val hv`. -/
def ptrReadSpec {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] :
    HLLC.Iris.HoareMagicSpec GF where
  Idx := PL.Addr × LLBC.Val × HLLC.Val
  Pre av retTy vs := iprop(
    ⌜vs = [.rawPtr av.1.blockId av.1.offset, .lit (.int ↑av.2.1.sizeof)] ∧
      OwnPlainHLLCTy retTy av.2.1 av.2.2⌝ ∗
    plainCells av.1 av.2.1)
  Post av retTy _ r := iprop(
    ⌜r = .val av.2.2 ∧ OwnPlainHLLCTy retTy av.2.1 av.2.2⌝)

/-- `"ptr_write"` Hoare specification (`ptr_write(p, sz, hv) -> ()`):
    restores `plainCells a v_llbc` for `[.rawPtr a.blockId a.offset, .lit (.int ↑v_llbc.sizeof), hv]`
    and returns `.val (.lit .unit)`. -/
def ptrWriteSpec {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] :
    HLLC.Iris.HoareMagicSpec GF where
  Idx := Unit
  Pre _ retTy vs := iprop(⌜retTy = .unit ∧
    ∃ (a : PL.Addr) (v_llbc : LLBC.Val) (hv : HLLC.Val),
      LLBCSharp.IrisWP.OwnPlainVal v_llbc hv ∧
      vs = [.rawPtr a.blockId a.offset, .lit (.int ↑v_llbc.sizeof), hv]⌝)
  Post _ retTy vs r := iprop(∃ (a : PL.Addr) (v_llbc : LLBC.Val) (hv : HLLC.Val),
    ⌜retTy = .unit ∧
      vs = [.rawPtr a.blockId a.offset, .lit (.int ↑v_llbc.sizeof), hv] ∧
      LLBCSharp.IrisWP.OwnPlainVal v_llbc hv ∧
      r = .val (.lit .unit)⌝ ∗
    plainCells a v_llbc)

/-- Lookup table for the three untyped raw-pointer `.magic` primitives. -/
def rawPtrMagicTable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] :
    HLLC.MagicName → Option (HLLC.Iris.HoareMagicSpec GF)
  | "ptr_alloc" => some ptrAllocSpec
  | "ptr_read"  => some ptrReadSpec
  | "ptr_write" => some ptrWriteSpec
  | _           => none

/-- `MagicSpecs` instance induced by `rawPtrMagicTable`. -/
def rawPtrMagicSpecs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] :
    @HLLC.Iris.MagicSpecs hlc GF PL.Iris.PLGS.invGS :=
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  HLLC.Iris.MagicSpecs.ofHoareTable rawPtrMagicTable

/-!
Safe `LLBC` client program:
```rust
extern fn from_mut<'0>(r: &'0 mut int) -> *mut int;
extern fn as_mut<'0>(p: *mut int) -> &'0 mut int;

fn main() {
    let mut x: int = 40;
    let rx: &'0 mut int = &mut x;
    let p: *mut int = from_mut(move rx);
    let ry1: &'0 mut int = as_mut(copy p);
    *ry1 = *ry1 + 1;                        // 40 -> 41; end ry1 & A_as_mut_1 first!
    let ry2: &'0 mut int = as_mut(copy p);
    *ry2 = *ry2 + 1;                        // 41 -> 42; end ry2 & A_as_mut_2 before A_from_mut!
    assert!(x == 42);
}
```
-/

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

def linkedProg : LinkedProg :=
  { safeFuns := safeFuns, externFuns := [fromMutExtern, asMutExtern] }

/-! ### Manual Reorganization Schedule & `BorrowChecksHLLC` Synthesizer -/

/-- Run an explicit sequence of `ReorgStep`s with `HLLC` continuation tracking. -/
def runReorgStepsHLLC? (Ω : LLBCSharp.State) :
    List LLBCSharp.ReorgStep → Option (LLBCSharp.State × LLBCSharp.ContT)
  | [] => some (Ω, fun k => k)
  | step :: rest =>
    match LLBCSharp.runReorgStepHLLC? Ω step with
    | some (Ω₁, K₁) =>
      match runReorgStepsHLLC? Ω₁ rest with
      | some (Ω₂, K₂) => some (Ω₂, fun k => K₁ (K₂ k))
      | none => none
    | none => none

/-- Structurally recursive statement evaluator driven by a user-supplied reorganization policy
    `policy : LLBCSharp.Stmt → List LLBCSharp.ReorgStep` applied before each leaf/branch statement. -/
def evalStmtManualHLLC? (policy : LLBCSharp.Stmt → List LLBCSharp.ReorgStep)
    (prog : LLBCSharp.Prog) (Ω : LLBCSharp.State) :
    LLBCSharp.Stmt → Option (List (LLBCSharp.Outcome × LLBCSharp.State) × LLBCSharp.BranchCont)
  | .skip => some ([(.unit, Ω)], LLBCSharp.singleCont (fun k => k))
  | .panic => some ([(.panic, Ω)], LLBCSharp.singleCont (fun _ => .panic))
  | .ret =>
    match runReorgStepsHLLC? Ω (policy .ret) with
    | some (Ω₁, K_r) => some ([(.ret, Ω₁)], LLBCSharp.singleCont K_r)
    | none => none
  | .seq s₀ s₁ =>
    match evalStmtManualHLLC? policy prog Ω s₀ with
    | some (S₀, F₀) =>
      match LLBCSharp.evalContAutoHLLC? (fun Ω' => evalStmtManualHLLC? policy prog Ω' s₁) S₀ with
      | some (S, Fc) => some (S, fun K => (Fc K).bind F₀)
      | none => none
    | none => none
  | s@(.assign p rv) =>
    match runReorgStepsHLLC? Ω (policy s) with
    | some (Ω₁, K_r) =>
      match LLBCSharp.stepAssignHLLC? Ω₁ p rv with
      | some (Ω', K_a) => some ([(.unit, Ω')], LLBCSharp.singleCont (fun k => K_r (K_a k)))
      | none => none
    | none => none
  | s@(.call dest fnName args) =>
    match runReorgStepsHLLC? Ω (policy s) with
    | some (Ω₁, K_r) =>
      match LLBCSharp.stepCallHLLC? prog Ω₁ dest fnName args with
      | some (Ω', K_c) => some ([(.unit, Ω')], LLBCSharp.singleCont (fun k => K_r (K_c k)))
      | none => none
    | none => none
  | s@(.ite cond s₀ s₁) =>
    match runReorgStepsHLLC? Ω (policy s) with
    | some (Ω₁, K_r) =>
      LLBCSharp.withNat Ω₁.nextSym fun σ' =>
      match LLBCSharp.evalOp? Ω₁ σ' cond with
      | some (v, Ω') =>
        if Ω₁.envTypesPreserved Ω' then
          match v.stripLoans with
          | .sym σ .bool =>
            match evalStmtManualHLLC? policy prog (Ω'.substSymFast σ (.lit (.bool Bool.true))) s₀,
                  evalStmtManualHLLC? policy prog (Ω'.substSymFast σ (.lit (.bool Bool.false))) s₁ with
            | some (S₀, F₀), some (S₁, F₁) =>
              some (S₀ ++ S₁, fun K =>
                match F₀ (K.take S₀.length), F₁ (K.drop S₀.length) with
                | some e₀, some e₁ => some (K_r (.ite (LLBCSharp.translateOperand Ω₁ cond) e₀ e₁))
                | _, _ => none)
            | _, _ => none
          | _ => none
        else none
      | none => none
    | none => none
  | _ => none

/-- Synthesize a `BorrowChecksHLLC`-verified `HLLC.FunDecl` under an explicit `policy`. -/
def synthesizeManualFunDeclHLLC? (policy : LLBCSharp.Stmt → List LLBCSharp.ReorgStep)
    (prog : LLBCSharp.Prog) (fd : LLBCSharp.FunDecl) : Option HLLC.FunDecl :=
  match fd.initStateAuto? with
  | some (paramVals, Ω₀) =>
    if decide (∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions) &&
       decide (∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions) &&
       (!fd.params.any (fun (_, τ) => τ.hasShrBorrows) || LLBCSharp.Stmt.noEmitBackCalls prog fd.body) then
      match evalStmtManualHLLC? policy prog Ω₀ fd.body with
      | some (S, F) =>
        match LLBCSharp.finalContsHLLC? fd Ω₀ S with
        | some K =>
          match F K with
          | some e_body =>
            some { name := fd.name
                   params := fd.params.map (fun (x, τ) => (LLBCSharp.progVar x, LLBCSharp.eraseTySharp τ))
                   retTy := LLBCSharp.eraseReturnTy fd
                   body := LLBCSharp.initSymWrapHLLC fd fd.regions paramVals Ω₀.abs e_body }
          | none => none
        | none => none
      | none => none
    else none
  | none => none

/-- Manual region-abstraction ending schedule for `main`:
    - Before `ry2 := as_mut(copy p)`: end `ry1` (`ℓ = 1`) and `A_as_mut_1` (`absId = 2`),
      running `as_mut`'s backward `ptr_write(p, 1, 41)` before the second `as_mut` reads `p`
      (which also frees `ℓ = 1` and `absId = 2` for `ry2`).
    - Before `c := (copy x == 42)`: end `ry2` (`ℓ = 1`) and `A_as_mut_2` (`absId = 2`) **first**
      (`ptr_write(p, 1, 42)`), and end `A_from_mut` (`absId = 1`) and `x`'s loan (`ℓ = 0`) **second**
      (`ptr_read(p, 1)`), restoring `x = 42`! -/
def mainManualReorg : LLBCSharp.Stmt → List LLBCSharp.ReorgStep
  | .call (.var "ry2" _) "as_mut" _ => [.endMut 1, .endAbs 2]
  | .assign (.var "c" _) _          => [.endMut 1, .endAbs 2, .endAbs 1, .endMut 0]
  | _                               => []

/-- Manually borrow-checked unsimplified `HLLC` declaration for `main`. -/
def mainHLLCRaw : HLLC.FunDecl :=
  eval_some% (synthesizeManualFunDeclHLLC? mainManualReorg
    linkedProg.toSymbolicProg (LLBCSharp.toSymbolicFunDecl mainDecl))

def safeHLLCRaw : HLLC.Prog := [mainHLLCRaw]

/-- Simplified `HLLC` program (`main` + `from_mut` + `as_mut`) used for high-level WP proofs. -/
def prog_hllc : HLLC.Prog := HLLC.simplifyProg (linkedProg.toHLLCProgRaw safeHLLCRaw)

end Definitions

/-!
## 1. Ghost Updates (`LLBCInv` Plain-Value Cell Extraction, Allocation, and Loan Minting)

Because plain (loan- and borrow-free) `LLBC.Val`s contain no loans, their physical cell ownership
`LLBC.Iris.valCells addrof a v` is independent of `addrof` (`valCells_eq_plainCells_of_ownPlainVal`),
yielding three type-polymorphic `LLBCInv` view shifts over `plainCells a v`:
1. `llbcInv_extract_anon_borrowMut`: extracts `plainCells a v` from `u ↦anon (.borrowMut ℓ v)` +
   `(ℓ ↦addr a)` by updating `u` to `.rawPtr a.blockId a.offset`.
2. `llbcInv_alloc_anon_borrowMut`: allocates a fresh `u_out ↦anon (.borrowMut ℓ v)` from
   `(ℓ ↦addr a)` + `plainCells a v` via `RtStateLLBC.freshAnon`.
3. `llbcInv_mint_anon_borrowMut`: mints a fresh loan `ℓ_fresh ↦addr ⟨bi, off⟩` via
   `llbcInv_mint_loanAddr` and upgrades `u ↦anon (.rawPtr bi off)` + `plainCells ⟨bi, off⟩ v`
   to `u ↦anon (.borrowMut ℓ_fresh v)`.
-/

section GhostUpdates

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- For any plain (loan/borrow-free) `v : LLBC.Val`, `valCells addrof a v` is independent of
    `addrof` and coincides with `plainCells a v`. -/
theorem valCells_eq_plainCells_of_ownPlainVal {v : LLBC.Val} {hv : HLLC.Val}
    (hp : LLBCSharp.IrisWP.OwnPlainVal v hv) (addrof : LLBC.Loan → PL.Addr) (a : PL.Addr) :
    LLBC.Iris.valCells (GF := GF) addrof a v = plainCells a v := by
  unfold plainCells
  induction hp generalizing a with
  | lit _ | rawPtr _ _ => rfl
  | pair _ _ ih₀ ih₁ =>
    dsimp only [LLBC.Iris.valCells]
    rw [ih₀, ih₁]
  | left _ ih =>
    dsimp only [LLBC.Iris.valCells]
    rw [ih]
  | right _ ih =>
    dsimp only [LLBC.Iris.valCells]
    rw [ih]

/-- Extract `plainCells a v` from `u ↦anon (.borrowMut ℓ v)` inside `LLBCInv` for any plain `v`,
    replacing `u`'s ghost binding with `.rawPtr a.blockId a.offset`. -/
theorem llbcInv_extract_anon_borrowMut {E : CoPset} {u : LLBC.Unnamed} {ℓ : LLBC.Loan}
    {a : PL.Addr} {v : LLBC.Val} {hv : HLLC.Val}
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
    {a : PL.Addr} {v : LLBC.Val} {hv : HLLC.Val}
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
    {bi off : Nat} {v : LLBC.Val} {hv : HLLC.Val}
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
## 2. Unsafe `PL` Implementations Match `HLLC` Specs (`ExternFnBodySound`)

Verifies `fromMutExternOf τ` and `asMutExternOf τ` parametrically for **any** borrow-free
`(τ : LLBC.Ty)` (`hnb : τ.hasBorrows = Bool.false`) against `rawPtrMagicSpecs`, then instantiates
at `τ = .int`:
1. `ownPlainHLLCTy_iff_ownPlainValTy`: shows `OwnPlainHLLCTy (eraseTySharp σ) v_llbc hv ↔ OwnPlainValTy σ v_llbc hv`
   for any borrow-free `σ : LLBCSharp.Ty`, because `.rawPtr` pointee types all have `sizeof = 1`
   and do not affect physical cell layout.
2. `wp_copy_ptr_pl_body`: steps the shared 1-word pointer copy `ret := copy param 1; return` in `PL.Iris`.
3. `fromMut_externFnBodySound_ty` & `asMut_externFnBodySound_ty`: verify forward & backward
   protocols for arbitrary borrow-free `τ`, specialized to `fromMut_externFnBodySound` and
   `asMut_externFnBodySound` at `.int`.
-/

section UnsafeImplMatchesHLLCSpec

private theorem eraseTySharp_toPlainSharpTy {τ_h : HLLC.Ty} (hfo : τ_h.isFirstOrder = Bool.true) :
    LLBCSharp.eraseTySharp (toPlainSharpTy τ_h) = τ_h := by
  induction τ_h with
  | bool | int | unit | ptr => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [HLLC.Ty.isFirstOrder, Bool.and_eq_true] at hfo
    simp [toPlainSharpTy, ih₀ hfo.1, ih₁ hfo.2]
  | fn _ _ => simp [HLLC.Ty.isFirstOrder] at hfo

private theorem ownPlainVal_isFirstOrder {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hp : LLBCSharp.IrisWP.OwnPlainVal v_llbc hv) : hv.isFirstOrder = Bool.true := by
  induction hp with
  | lit _ | rawPtr _ _ => rfl
  | pair _ _ ih₀ ih₁ => simp [HLLC.Val.isFirstOrder, ih₀, ih₁]
  | left _ ih | right _ ih => exact ih

private theorem ownPlainHLLCTy_valHasType (prog : HLLC.Prog) {τ_h : HLLC.Ty}
    {v_llbc : LLBC.Val} {hv : HLLC.Val} (h : OwnPlainHLLCTy τ_h v_llbc hv) :
    HLLC.ValHasType prog hv τ_h := by
  rw [← eraseTySharp_toPlainSharpTy h.1]
  exact h.2.valHasType prog

private theorem sizeof_toPlainSharpTy_eraseTySharp {τ : LLBCSharp.Ty}
    (hnb : τ.hasBorrows = Bool.false) :
    (toPlainSharpTy (LLBCSharp.eraseTySharp τ)).sizeof = τ.sizeof := by
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [LLBCSharp.eraseTySharp, toPlainSharpTy, LLBCSharp.Ty.sizeof, ih₀ hnb.1, ih₁ hnb.2]
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem eraseTySharp_isFirstOrder_of_hasBorrows_false {τ : LLBCSharp.Ty}
    (hnb : τ.hasBorrows = Bool.false) :
    (LLBCSharp.eraseTySharp τ).isFirstOrder = Bool.true := by
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [LLBCSharp.eraseTySharp, HLLC.Ty.isFirstOrder, ih₀ hnb.1, ih₁ hnb.2]
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem ownPlainHLLCTy_iff_ownPlainValTy {τ : LLBCSharp.Ty}
    (hnb : τ.hasBorrows = Bool.false) {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnPlainHLLCTy (LLBCSharp.eraseTySharp τ) v_llbc hv ↔
      LLBCSharp.IrisWP.OwnPlainValTy τ v_llbc hv := by
  induction τ generalizing v_llbc hv with
  | bool | int | unit =>
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  | rawPtr σ =>
    constructor
    · rintro ⟨_, h⟩
      cases h with | rawPtr bi off _ => exact .rawPtr bi off σ
    · intro h
      cases h with | rawPtr bi off _ => exact ⟨rfl, .rawPtr bi off .unit⟩
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    constructor
    · rintro ⟨hfo, h⟩
      simp only [LLBCSharp.eraseTySharp, HLLC.Ty.isFirstOrder, Bool.and_eq_true] at hfo
      cases h with
      | pair h₀ h₁ =>
        exact .pair ((ih₀ hnb.1).mp ⟨hfo.1, h₀⟩) ((ih₁ hnb.2).mp ⟨hfo.2, h₁⟩)
    · intro h
      cases h with
      | pair h₀ h₁ =>
        have g₀ := (ih₀ hnb.1).mpr h₀
        have g₁ := (ih₁ hnb.2).mpr h₁
        exact ⟨by simp [LLBCSharp.eraseTySharp, HLLC.Ty.isFirstOrder, g₀.1, g₁.1],
          .pair g₀.2 g₁.2⟩
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    constructor
    · rintro ⟨hfo, h⟩
      simp only [LLBCSharp.eraseTySharp, HLLC.Ty.isFirstOrder, Bool.and_eq_true] at hfo
      cases h with
      | left h₀ hsz =>
        exact .left ((ih₀ hnb.1).mp ⟨hfo.1, h₀⟩)
          (hsz.trans (sizeof_toPlainSharpTy_eraseTySharp hnb.2))
      | right h₁ hsz =>
        exact .right ((ih₁ hnb.2).mp ⟨hfo.2, h₁⟩)
          (hsz.trans (sizeof_toPlainSharpTy_eraseTySharp hnb.1))
    · intro h
      have hfo : (LLBCSharp.eraseTySharp (.sum τ₀ τ₁)).isFirstOrder = Bool.true :=
        eraseTySharp_isFirstOrder_of_hasBorrows_false (by simp [LLBCSharp.Ty.hasBorrows, hnb])
      cases h with
      | left h₀ hsz =>
        exact ⟨hfo, .left ((ih₀ hnb.1).mpr h₀).2
          (hsz.trans (sizeof_toPlainSharpTy_eraseTySharp hnb.2).symm)⟩
      | right h₁ hsz =>
        exact ⟨hfo, .right ((ih₁ hnb.2).mpr h₁).2
          (hsz.trans (sizeof_toPlainSharpTy_eraseTySharp hnb.1).symm)⟩
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem toSymbolicTy_sizeof_eq (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).sizeof = τ.sizeof := by
  induction τ <;> simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof]

private theorem eraseTySharp_toSymbolicTy_eq (τ : LLBC.Ty) :
    LLBCSharp.eraseTySharp (LLBCSharp.toSymbolicTy τ) = HLLC.eraseTy τ := by
  induction τ <;> simp_all [LLBCSharp.toSymbolicTy, HLLC.eraseTy]

theorem fromMut_wellFormed : fromMutExtern.WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_, ?_⟩ <;> decide

theorem asMut_wellFormed : asMutExtern.WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_, ?_⟩ <;> decide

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

/-- Parametric backward `ConcreteAbsInterpG` for `fromMutBackValOf τ a.blockId a.offset`
    (`loansIn = []`, `borrowsOut = [(ℓ_pl, toSymbolicTy τ)]`): evaluates `"ptr_read"` to obtain
    `plainCells a v_out` and allocates `u_out ↦anon (.borrowMut ℓ_pl v_out)` inside `LLBCInv`. -/
private theorem fromMutBack_concreteAbsInterpG_ty {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false)
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) (prog_raw : HLLC.Prog) (ℓ_pl : LLBC.Loan) (a : PL.Addr) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (ℓ_pl ↦addr a) -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ { mspecs := rawPtrMagicSpecs } E prog_raw
        [] [(ℓ_pl, LLBCSharp.toSymbolicTy τ)] [] [] (fromMutBackValOf τ a.blockId a.offset) Bool.true := by
  letI : HLLC.Iris.HasMagicSpecs GF := { mspecs := rawPtrMagicSpecs }
  iintro #Hinv #Haddr
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplitl []
  · ipureintro; exact ⟨"_", _, rfl⟩
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Ψ %hlen_l Hwp _ _
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
  subst hnil
  irevert Hwp
  dsimp only [HLLC.Iris.wpM, HLLC.Iris.HasMagicSpecs.mspecs, rawPtrMagicSpecs,
    fromMutBackValOf, LLBCSharp.mkTupleVal]
  rw [HLLC.Iris.wpWith_app_val]
  dsimp only [HLLC.Expr.subst, HLLC.Expr.substList]
  have hval_e :
      [HLLC.Expr.val (.rawPtr a.blockId a.offset), HLLC.Expr.val (.lit (.int ↑τ.sizeof))] =
      HLLC.Iris.EctxItem.valExprs [.rawPtr a.blockId a.offset, .lit (.int ↑τ.sizeof)] := rfl
  rw [hval_e, HLLC.Iris.wpWith_magic_hoare_eq (tbl := rawPtrMagicTable (GF := GF))
    (s := ptrReadSpec (GF := GF)) rfl]
  dsimp only [ptrReadSpec]
  iintro Hmagic
  imod Hmagic with ⟨%idx, ⟨%hpre, Hcell⟩, Hpost⟩
  rcases idx with ⟨⟨bi', off'⟩, v_out, hv_out⟩
  rcases a with ⟨bi, off⟩
  rcases hpre with ⟨hvs, hpty_h⟩
  simp only [List.cons.injEq, HLLC.Val.rawPtr.injEq, HLLC.Val.lit.injEq,
    LLBC.Lit.int.injEq, Int.ofNat_inj, _root_.and_true] at hvs
  rcases hvs with ⟨⟨rfl, rfl⟩, _⟩
  rw [← eraseTySharp_toSymbolicTy_eq τ] at hpty_h
  have hpty : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_out hv_out :=
    (ownPlainHLLCTy_iff_ownPlainValTy hnb).mp hpty_h
  imod (llbcInv_alloc_anon_borrowMut hpty.to_ownPlainVal hsub) $$ Hinv Haddr Hcell
    with ⟨%u_out, Hanon_out⟩
  rw [eraseTySharp_toSymbolicTy_eq τ] at hpty_h
  ispecialize Hpost $$ %(.val hv_out) [//]
  imod Hpost with HΨ
  imodintro
  iexists [hv_out]
  isplitl []; · ipureintro; rfl
  dsimp only [LLBCSharp.mkTupleVal, LLBCSharp.IrisWP.absMutBorrowOutputs,
    LLBCSharp.IrisWP.rawShrTokBag, id_eq]
  iframe HΨ
  isplitl [Hanon_out]
  · isplitl [Hanon_out]
    · iexists u_out, v_out
      iframe Hanon_out
      ipureintro; exact hpty
    · ipureintro; trivial
  · ipureintro; trivial

/-- Parametric soundness of `fromMutExternOf τ name` against `fromMutHLLCBodyOf τ` for **any**
    borrow-free `τ : LLBC.Ty` (`(toSymbolicTy τ).hasBorrows = Bool.false`). -/
theorem fromMut_externFnBodySound_ty {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {lp : LinkedProg} {prog_raw : HLLC.Prog}
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) {name : String}
    (hfind : prog_raw.findFun? name = some ((fromMutSigOf τ name).toHLLCDecl (fromMutHLLCBodyOf τ)))
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E lp prog_raw
      (rawPtrMagicSpecs (GF := GF)) (fromMutExternOf τ name) := by
  refine externFnBodySound_of_hllcBody (body := fromMutHLLCBodyOf τ) hfind ?_
  letI : HLLC.Iris.HasMagicSpecs GF := { mspecs := rawPtrMagicSpecs (GF := GF) }
  intro i hi_fn hi_fd u_anons hl_llbc hl_hvs hl_u htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls
    simpa [hi_fd, fromMutExternOf, fromMutSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases x : i.arg_pls with _ | ⟨v, _ | _⟩ <;> simp_all
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases x : i.arg_llbcs with _ | ⟨v, _ | _⟩ <;> simp_all [fromMutExternOf, fromMutSigOf]
  obtain ⟨hv_arg, hhv_arg⟩ : ∃ hv, i.arg_hvs = [hv] := by
    rcases x : i.arg_hvs with _ | ⟨hv, _ | _⟩ <;> simp_all [fromMutExternOf, fromMutSigOf]
  obtain ⟨u_in, hu_in⟩ : ∃ u, u_anons = [u] := by
    rcases x : u_anons with _ | ⟨u, _ | _⟩ <;> simp_all [fromMutExternOf, fromMutSigOf]
  rw [hv_arg_llbc, hhv_arg] at htm hshr
  dsimp only [fromMutExternOf, fromMutSigOf, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.toSymbolicTy, List.map, List.zip_cons_cons, List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    cases htm₀ with
    | plain hnb_ref _ => cases hnb_ref
    | @«mut» _ _ ℓ_pl v_in_llbc _ _ hplain_in =>
      have hshr_nil : i.shrArgs = [] := by
        rcases hx : i.shrArgs with _ | ⟨_, _⟩
        · rfl
        · rw [hx] at hshr; cases hshr
      have hsz_in : v_in_llbc.sizeof = τ.sizeof :=
        hplain_in.sizeof_eq.trans (toSymbolicTy_sizeof_eq τ)
      rw [hvs_in, hv_arg_llbc, hu_in, hhv_arg, hshr_nil]
      dsimp only [fromMutExternOf, fromMutSigOf, fromMutPLDeclOf,
        LLBC.FunSig.toHLLCDecl, LLBC.FunSig.toSymbolicStub,
        List.zip_cons_cons, List.zip_nil_left, List.replicate, List.map_nil]
      iintro #Hinv #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
        %hframe Hret_sz Hret_sl Hblocks
      rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
      obtain ⟨b_r, rfl⟩ : ∃ b_r, paramBlocks = [b_r] := by
        rcases paramBlocks with _ | ⟨b, _ | _⟩ <;> simp_all
      have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
      subst hlb_nil
      have hr : calleeEnv "r" = some b_r := by
        simpa [PL.lookupVarBlock] using henv "r"
      have hret : calleeEnv "ret" = some retBlock := by
        simpa [PL.lookupVarBlock] using henv "ret"
      icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨Harg0, _⟩
      irevert Harg0
      dsimp only [LLBC.Iris.HasValConcretizes]
      iintro ⟨⟨%a, %hvs_eq, #Haddr⟩, Hanon⟩
      subst hvs_eq
      irevert Hblocks
      simp only [List.zip_cons_cons, List.zip_nil_left, List.append_nil]
      iintro Hblocks
      iapply _root_.Iris.fupd_wp
      have hsub_body :
          (fromMutHLLCBodyOf τ).substMany
            ((List.map Prod.fst
              (List.map (fun q => (LLBCSharp.progVar q.1, LLBCSharp.eraseTySharp q.2))
                (List.map (fun q => (q.1, LLBCSharp.toSymbolicTy q.2)) [("r", Ty.refMut 0 τ)]))).zip
              [hv_arg]) =
          .letIn "p"
            (.magic "ptr_alloc" .ptr
              (HLLC.Iris.EctxItem.valExprs [.lit (.int ↑τ.sizeof), hv_arg]))
            (.pair (.var "p")
              (.lam "_" (.magic "ptr_read" (HLLC.eraseTy τ)
                [.var "p", .val (.lit (.int ↑τ.sizeof))]))) := rfl
      irevert Hwp
      dsimp only [HLLC.Iris.wpM, HLLC.Iris.HasMagicSpecs.mspecs, rawPtrMagicSpecs]
      rw [hsub_body, HLLC.Iris.wpWith_letIn,
        HLLC.Iris.wpWith_magic_hoare_eq (tbl := rawPtrMagicTable (GF := GF))
          (s := ptrAllocSpec (GF := GF)) rfl]
      dsimp only [ptrAllocSpec]
      iintro Hmagic
      imod Hmagic with ⟨%_, %_, Hpost⟩
      imod (llbcInv_extract_anon_borrowMut hplain_in.to_ownPlainVal hsub) $$ Hinv Haddr Hanon
        with ⟨Hanon_ptr, Hcell⟩
      ispecialize Hpost $$ %(.val (.rawPtr a.blockId a.offset)) [Hcell]
      · iexists a, v_in_llbc, hv_arg
        iframe Hcell
        ipureintro
        exact ⟨rfl, by rw [hsz_in], hplain_in.to_ownPlainVal, rfl⟩
      imod Hpost with Hcont
      irevert Hcont
      dsimp only [HLLC.Iris.bindVal, HLLC.Expr.subst, HLLC.Expr.substList]
      simp only [beq_self_eq_true, ↓reduceIte, show ("_" == "p") = Bool.false from rfl]
      rw [HLLC.Iris.wpWith_pair, HLLC.Iris.wpWith_val, HLLC.Iris.bindVal_val,
        HLLC.Iris.fupd_wpWith, HLLC.Iris.wpWith_lam, HLLC.Iris.bindVal_val,
        HLLC.Iris.fupd_idem_eq]
      iintro Hfupd_Ψ
      imodintro
      iapply (wp_copy_ptr_pl_body (st := st) (E := E) (a := a)
        (Φ := LLBCSharp.IrisWP.funSpecPost E i) hr hret) $$ Hret_sz Hret_sl Hblocks
      iintro !>
      unfold LLBCSharp.IrisWP.funSpecPost
      rw [hi_fd, hv_arg_llbc, hshr_nil]
      dsimp [fromMutExternOf, fromMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
        LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
      iexists (.rawPtr a.blockId a.offset), u_in, (.rawPtr a.blockId a.offset),
        [fromMutBackValOf τ a.blockId a.offset], []
      isplitl []
      · ipureintro
        exact ⟨rfl, rfl, rfl, .plain rfl (.rawPtr a.blockId a.offset _), rfl, .nil⟩
      isplitl []
      · dsimp only [LLBC.Iris.HasValConcretizes]
        ipureintro; rcases a with ⟨bi, off⟩; rfl
      isplitl [Hanon_ptr]; · iexact Hanon_ptr
      isplitl []; · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
      isplitl [Hfupd_Ψ]; · dsimp only [LLBCSharp.mkTupleVal, fromMutBackValOf]; iexact Hfupd_Ψ
      dsimp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt]
      isplitr []
      · rw [show List.flatMap (fun q => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
            ((List.map (fun q => (q.1, LLBCSharp.toSymbolicTy q.2))
              [("r", Ty.refMut 0 τ)]).zip [Val.borrowMut ℓ_pl v_in_llbc]) =
            [(ℓ_pl, LLBCSharp.toSymbolicTy τ)] from rfl,
          List.map_nil]
        simp only [Bool.not_false]
        iapply (fromMutBack_concreteAbsInterpG_ty τ hnb hsub _ ℓ_pl a) $$ Hinv Haddr
      · ipureintro; trivial

/-- Soundness of `fromMutExtern` (at `τ = .int`). -/
theorem fromMut_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E linkedProg (linkedProg.toHLLCProgRaw safeHLLCRaw)
      (rawPtrMagicSpecs (GF := GF)) fromMutExtern :=
  fromMut_externFnBodySound_ty .int rfl rfl hsub

/-- Parametric backward `ConcreteAbsInterpG` for `asMutBackValOf τ bi off`
    (`loansIn = [(ℓ_fresh, toSymbolicTy τ)]`, `borrowsOut = []`): extracts `plainCells ⟨bi, off⟩ v_loan`
    from `ℓ_fresh`'s borrow inside `LLBCInv` and feeds it into `"ptr_write"`'s postcondition. -/
private theorem asMutBack_concreteAbsInterpG_ty {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (τ : LLBC.Ty) (hsub : ↑LLBC.Iris.llbcN ⊆ E) (prog_raw : HLLC.Prog)
    (ℓ_fresh : LLBC.Loan) (bi off : Nat) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (ℓ_fresh ↦addr ⟨bi, off⟩) -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ { mspecs := rawPtrMagicSpecs } E prog_raw
        [(ℓ_fresh, LLBCSharp.toSymbolicTy τ)] [] [] [] (asMutBackValOf τ bi off) Bool.true := by
  letI : HLLC.Iris.HasMagicSpecs GF := { mspecs := rawPtrMagicSpecs }
  iintro #Hinv #Haddr
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplitl []
  · ipureintro; exact ⟨"y", _, rfl⟩
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Ψ %hlen_l Hwp Hmut _
  obtain ⟨hv_loan, rfl⟩ : ∃ hv_loan, loanHVs = [hv_loan] := by
    rcases loanHVs with _ | ⟨hv, _ | _⟩ <;> simp_all
  irevert Hmut
  dsimp only [LLBCSharp.IrisWP.absMutLoanInputs, id_eq]
  iintro ⟨⟨%u_loan, %v_loan_llbc, Hanon_loan, %hp_loan⟩, _⟩
  have hsz_loan : v_loan_llbc.sizeof = τ.sizeof :=
    hp_loan.sizeof_eq.trans (toSymbolicTy_sizeof_eq τ)
  irevert Hwp
  dsimp only [HLLC.Iris.wpM, HLLC.Iris.HasMagicSpecs.mspecs, rawPtrMagicSpecs,
    asMutBackValOf, LLBCSharp.mkTupleVal]
  rw [HLLC.Iris.wpWith_app_val]
  dsimp only [HLLC.Expr.subst, HLLC.Expr.substList]
  simp only [beq_self_eq_true, ↓reduceIte]
  have hval_e :
      [HLLC.Expr.val (.rawPtr bi off), HLLC.Expr.val (.lit (.int ↑τ.sizeof)), HLLC.Expr.val hv_loan] =
      HLLC.Iris.EctxItem.valExprs [.rawPtr bi off, .lit (.int ↑τ.sizeof), hv_loan] := rfl
  rw [hval_e, HLLC.Iris.wpWith_magic_hoare_eq (tbl := rawPtrMagicTable (GF := GF))
    (s := ptrWriteSpec (GF := GF)) rfl]
  dsimp only [ptrWriteSpec]
  iintro Hmagic
  imod Hmagic with ⟨%_, %_, Hpost⟩
  imod (llbcInv_extract_anon_borrowMut hp_loan.to_ownPlainVal hsub) $$ Hinv Haddr Hanon_loan
    with ⟨_, Hcell⟩
  ispecialize Hpost $$ %(.val (.lit .unit)) [Hcell]
  · iexists ⟨bi, off⟩, v_loan_llbc, hv_loan
    iframe Hcell
    ipureintro
    exact ⟨rfl, by rw [hsz_loan], hp_loan.to_ownPlainVal, rfl⟩
  imod Hpost with HΨ
  imodintro
  iexists []
  isplitl []; · ipureintro; rfl
  dsimp only [LLBCSharp.mkTupleVal, LLBCSharp.IrisWP.absMutBorrowOutputs,
    LLBCSharp.IrisWP.rawShrTokBag, id_eq]
  iframe HΨ
  isplit <;> (ipureintro; trivial)

/-- Parametric soundness of `asMutExternOf τ name` against `asMutHLLCBodyOf τ` for **any**
    borrow-free `τ : LLBC.Ty` (`(toSymbolicTy τ).hasBorrows = Bool.false`). -/
theorem asMut_externFnBodySound_ty {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {lp : LinkedProg} {prog_raw : HLLC.Prog}
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) {name : String}
    (hfind : prog_raw.findFun? name = some ((asMutSigOf τ name).toHLLCDecl (asMutHLLCBodyOf τ)))
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E lp prog_raw
      (rawPtrMagicSpecs (GF := GF)) (asMutExternOf τ name) := by
  refine externFnBodySound_of_hllcBody (body := asMutHLLCBodyOf τ) hfind ?_
  letI : HLLC.Iris.HasMagicSpecs GF := { mspecs := rawPtrMagicSpecs (GF := GF) }
  intro i hi_fn hi_fd u_anons hl_llbc hl_hvs hl_u htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls
    simpa [hi_fd, asMutExternOf, asMutSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases x : i.arg_pls with _ | ⟨v, _ | _⟩ <;> simp_all
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases x : i.arg_llbcs with _ | ⟨v, _ | _⟩ <;> simp_all [asMutExternOf, asMutSigOf]
  obtain ⟨hv_arg, hhv_arg⟩ : ∃ hv, i.arg_hvs = [hv] := by
    rcases x : i.arg_hvs with _ | ⟨hv, _ | _⟩ <;> simp_all [asMutExternOf, asMutSigOf]
  obtain ⟨u_in, hu_in⟩ : ∃ u, u_anons = [u] := by
    rcases x : u_anons with _ | ⟨u, _ | _⟩ <;> simp_all [asMutExternOf, asMutSigOf]
  rw [hv_arg_llbc, hhv_arg] at htm hshr
  dsimp only [asMutExternOf, asMutSigOf, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.toSymbolicTy, List.map, List.zip_cons_cons, List.zip_nil_left] at htm hshr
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
        rw [hvs_in, hv_arg_llbc, hu_in, hhv_arg, hshr_nil]
        dsimp only [asMutExternOf, asMutSigOf, asMutPLDeclOf,
          LLBC.FunSig.toHLLCDecl, LLBC.FunSig.toSymbolicStub,
          List.zip_cons_cons, List.zip_nil_left, List.replicate, List.map_nil]
        iintro #Hinv #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
          %hframe Hret_sz Hret_sl Hblocks
        rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
        obtain ⟨b_p, rfl⟩ : ∃ b_p, paramBlocks = [b_p] := by
          rcases paramBlocks with _ | ⟨b, _ | _⟩ <;> simp_all
        have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
        subst hlb_nil
        have hp : calleeEnv "p" = some b_p := by
          simpa [PL.lookupVarBlock] using henv "p"
        have hret : calleeEnv "ret" = some retBlock := by
          simpa [PL.lookupVarBlock] using henv "ret"
        icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨Harg0, _⟩
        irevert Harg0
        dsimp only [LLBC.Iris.HasValConcretizes]
        iintro ⟨%hvs_eq, Hanon⟩
        subst hvs_eq
        irevert Hblocks
        simp only [List.zip_cons_cons, List.zip_nil_left, List.append_nil]
        iintro Hblocks
        iapply _root_.Iris.fupd_wp
        have hsub_body :
            (asMutHLLCBodyOf τ).substMany
              ((List.map Prod.fst
                (List.map (fun q => (LLBCSharp.progVar q.1, LLBCSharp.eraseTySharp q.2))
                  (List.map (fun q => (q.1, LLBCSharp.toSymbolicTy q.2)) [("p", Ty.rawPtr τ)]))).zip
                [.rawPtr bi off]) =
            .letIn "x"
              (.magic "ptr_read" (HLLC.eraseTy τ)
                (HLLC.Iris.EctxItem.valExprs [.rawPtr bi off, .lit (.int ↑τ.sizeof)]))
              (.pair (.var "x")
                (.lam "y" (.magic "ptr_write" .unit
                  [.val (.rawPtr bi off), .val (.lit (.int ↑τ.sizeof)), .var "y"]))) := rfl
        irevert Hwp
        dsimp only [HLLC.Iris.wpM, HLLC.Iris.HasMagicSpecs.mspecs, rawPtrMagicSpecs]
        rw [hsub_body, HLLC.Iris.wpWith_letIn,
          HLLC.Iris.wpWith_magic_hoare_eq (tbl := rawPtrMagicTable (GF := GF))
            (s := ptrReadSpec (GF := GF)) rfl]
        dsimp only [ptrReadSpec]
        iintro Hmagic
        imod Hmagic with ⟨%idx, ⟨%hpre, Hcell⟩, Hpost⟩
        rcases idx with ⟨⟨bi', off'⟩, v_out, hv_out⟩
        rcases hpre with ⟨hvs, hpty_h⟩
        simp only [List.cons.injEq, HLLC.Val.rawPtr.injEq, HLLC.Val.lit.injEq,
          LLBC.Lit.int.injEq, Int.ofNat_inj, _root_.and_true] at hvs
        rcases hvs with ⟨⟨rfl, rfl⟩, _⟩
        rw [← eraseTySharp_toSymbolicTy_eq τ] at hpty_h
        have hpty : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_out hv_out :=
          (ownPlainHLLCTy_iff_ownPlainValTy hnb).mp hpty_h
        imod (llbcInv_mint_anon_borrowMut hpty.to_ownPlainVal hsub) $$ Hinv Hanon Hcell
          with ⟨%ℓ_fresh, #Haddr_fresh, Hanon_bor⟩
        rw [eraseTySharp_toSymbolicTy_eq τ] at hpty_h
        ispecialize Hpost $$ %(.val hv_out) [//]
        imod Hpost with Hcont
        irevert Hcont
        dsimp only [HLLC.Iris.bindVal, HLLC.Expr.subst, HLLC.Expr.substList]
        simp only [beq_self_eq_true, ↓reduceIte, show ("y" == "x") = Bool.false from rfl]
        rw [HLLC.Iris.wpWith_pair, HLLC.Iris.wpWith_val, HLLC.Iris.bindVal_val,
          HLLC.Iris.fupd_wpWith, HLLC.Iris.wpWith_lam, HLLC.Iris.bindVal_val,
          HLLC.Iris.fupd_idem_eq]
        iintro Hfupd_Ψ
        imodintro
        iapply (wp_copy_ptr_pl_body (st := st) (E := E) (a := ⟨bi, off⟩)
          (Φ := LLBCSharp.IrisWP.funSpecPost E i) hp hret) $$ Hret_sz Hret_sl Hblocks
        iintro !>
        unfold LLBCSharp.IrisWP.funSpecPost
        rw [hi_fd, hv_arg_llbc, hshr_nil]
        dsimp [asMutExternOf, asMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
          LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
        iexists (.borrowMut ℓ_fresh v_out), u_in, hv_out,
          [asMutBackValOf τ bi off], []
        isplitl []
        · ipureintro
          exact ⟨rfl, rfl, rfl, .mut hnb hpty, rfl, .nil⟩
        isplitl []
        · dsimp only [LLBC.Iris.HasValConcretizes]
          iexists ⟨bi, off⟩
          isplitl []; · ipureintro; rfl
          iexact Haddr_fresh
        isplitl [Hanon_bor]; · iexact Hanon_bor
        isplitl []; · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
        isplitl [Hfupd_Ψ]; · dsimp only [LLBCSharp.mkTupleVal, asMutBackValOf]; iexact Hfupd_Ψ
        dsimp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt]
        isplitr []
        · rw [show List.flatMap (fun q => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
              ((List.map (fun q => (q.1, LLBCSharp.toSymbolicTy q.2))
                [("p", Ty.rawPtr τ)]).zip [Val.rawPtr bi off]) = [] from rfl,
            List.map_nil]
          simp only [Bool.not_false]
          iapply (asMutBack_concreteAbsInterpG_ty τ hsub _ ℓ_fresh bi off) $$ Hinv Haddr_fresh
        · ipureintro; trivial

/-- Soundness of `asMutExtern` (at `τ = .int`). -/
theorem asMut_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E linkedProg (linkedProg.toHLLCProgRaw safeHLLCRaw)
      (rawPtrMagicSpecs (GF := GF)) asMutExtern :=
  asMut_externFnBodySound_ty .int rfl rfl hsub

end UnsafeImplMatchesHLLCSpec

/-!
## 3. Manual Borrow-Checking, High-Level `HLLC` WPs & Order Sensitivity

1. `safe_borrowChecksHLLC`: proves that `evalStmtManualHLLC?` + `mainManualReorg` produces a valid
   `LLBCSharp.BorrowChecksHLLC` derivation for `mainDecl` ending `A_as_mut` abstractions before
   `A_from_mut`.
2. `wp_from_mut`, `wp_as_mut`, and `wp_main`: verify `main` on the simplified functional `HLLC`
   program `prog_hllc` by threading `a ↦cell .lit (.int v)` linearly across `from_mut` and two
   sequential `as_mut` updates (`40 ↦ 41 ↦ 42`).
3. `premature_fromMutBack_not_provable`: proves that ending `from_mut`'s region abstraction without
   the backing `PL` points-to `⟨bi, off⟩ ↦cell _` is unprovable in `HLLC.Iris.wpWith rawPtrMagicSpecs`.
-/

section ManualBorrowCheckAndHighLevelWPs

local instance instInvGS_of_LLBCGS {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] :
    InvGS_gen hlc GF :=
  PL.Iris.PLGS.invGS

theorem reorgHLLC_of_runReorgStepsHLLC? {Ω Ω' : LLBCSharp.State}
    {steps : List LLBCSharp.ReorgStep} {K : LLBCSharp.ContT}
    (h : runReorgStepsHLLC? Ω steps = some (Ω', K)) (k : HLLC.Expr) :
    LLBCSharp.ReorgHLLC Ω Ω' k (K k) := by
  induction steps generalizing Ω K with
  | nil =>
    simp only [runReorgStepsHLLC?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .none
  | cons step rest ih =>
    simp only [runReorgStepsHLLC?] at h
    split at h <;> try contradiction
    rename_i Ω₁ K₁ h₁
    split at h <;> try contradiction
    rename_i Ω₂ K₂ h₂
    injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
    exact .seq (LLBCSharp.reorgHLLC_of_runReorgStepHLLC? h₁ (K₂ k)) (ih h₂)

theorem symEvalStmtHLLC_of_evalStmtManualHLLC?
    {policy : LLBCSharp.Stmt → List LLBCSharp.ReorgStep}
    {prog : LLBCSharp.Prog} {prog_hllc : HLLC.Prog}
    {Ω : LLBCSharp.State} {s : LLBCSharp.Stmt}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {F : LLBCSharp.BranchCont}
    {K : List HLLC.Expr} {e : HLLC.Expr}
    (h : evalStmtManualHLLC? policy prog Ω s = some (S, F))
    (hF : F K = some e) :
    LLBCSharp.SymEvalStmtHLLC prog prog_hllc Ω s S K e := by
  induction s generalizing Ω S F K e with
  | skip =>
    simp only [evalStmtManualHLLC?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨k, rfl, he⟩ := LLBCSharp.singleCont_eq_some hF; rw [he]
    exact .skip Ω k
  | panic =>
    simp only [evalStmtManualHLLC?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨k, rfl, he⟩ := LLBCSharp.singleCont_eq_some hF; rw [he]
    exact .panic Ω k
  | ret =>
    simp only [evalStmtManualHLLC?] at h
    split at h <;> try contradiction
    rename_i Ω₁ K_r hreorg
    injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
    obtain ⟨k, rfl, he⟩ := LLBCSharp.singleCont_eq_some hF; rw [he]
    exact .reorg (reorgHLLC_of_runReorgStepsHLLC? hreorg k) (.ret Ω₁ k)
  | seq s₀ s₁ ih₀ ih₁ =>
    simp only [evalStmtManualHLLC?] at h
    split at h <;> try contradiction
    rename_i S₀ F₀ hs₀
    split at h <;> try contradiction
    rename_i S' Fc hcont
    injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
    simp only [Option.bind_eq_some_iff] at hF
    obtain ⟨K₀, hK₀, he⟩ := hF
    exact .seq (ih₀ hs₀ he)
      (LLBCSharp.symEvalContHLLC_of_evalContAutoHLLC?
        (fun _ _ _ _ _ h₁ hk => ih₁ h₁ hk) hcont hK₀)
  | assign p rv =>
    simp only [evalStmtManualHLLC?] at h
    split at h <;> try contradiction
    rename_i Ω₁ K_r hreorg
    split at h <;> try contradiction
    rename_i Ω' K_a hstep
    injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
    obtain ⟨k, rfl, he⟩ := LLBCSharp.singleCont_eq_some hF; rw [he]
    exact .reorg (reorgHLLC_of_runReorgStepsHLLC? hreorg _)
      (LLBCSharp.symEvalStmtHLLC_assign_of_stepAssignHLLC? hstep k)
  | call dest fnName args =>
    simp only [evalStmtManualHLLC?] at h
    split at h <;> try contradiction
    rename_i Ω₁ K_r hreorg
    split at h <;> try contradiction
    rename_i Ω' K_c hstep
    injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
    obtain ⟨k, rfl, he⟩ := LLBCSharp.singleCont_eq_some hF; rw [he]
    exact .reorg (reorgHLLC_of_runReorgStepsHLLC? hreorg _)
      (LLBCSharp.symEvalStmtHLLC_call_of_stepCallHLLC? hstep k)
  | ite cond s₀ s₁ ih₀ ih₁ =>
    simp only [evalStmtManualHLLC?, LLBCSharp.withNat_eq] at h
    split at h <;> try contradiction
    rename_i Ω₁ K_r hreorg
    split at h <;> try contradiction
    rename_i v Ω' hcond
    split at h <;> try contradiction
    rename_i htys
    split at h <;> try contradiction
    rename_i σ hstrip
    split at h <;> try contradiction
    rename_i S₀ F₀ S₁ F₁ hs₀ hs₁
    injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
    simp only at hF
    split at hF <;> try contradiction
    rename_i e₀ e₁ he₀ he₁
    injection hF with hEq; subst hEq
    have hs₀' := ih₀ hs₀ he₀
    have hs₁' := ih₁ hs₁ he₁
    rw [LLBCSharp.State.substSymFast_eq_substSym] at hs₀' hs₁'
    have hK : K = (K.take S₀.length) ++ (K.drop S₀.length) := (List.take_append_drop S₀.length K).symm
    rw [hK]
    exact .reorg (reorgHLLC_of_runReorgStepsHLLC? hreorg _)
      (.ifSymbolic (LLBCSharp.evalOp_of_evalOp? hcond) hstrip hs₀' hs₁' htys)
  | matchSum _ _ _ | output _ | brk _ | cont _ | loop _ =>
    simp [evalStmtManualHLLC?] at h

theorem borrowChecksHLLC_of_synthesizeManualFunDeclHLLC?
    {policy : LLBCSharp.Stmt → List LLBCSharp.ReorgStep}
    {prog : LLBCSharp.Prog} {prog_hllc : HLLC.Prog}
    {fd : LLBCSharp.FunDecl} {fd_hllc : HLLC.FunDecl}
    (h : synthesizeManualFunDeclHLLC? policy prog fd = some fd_hllc) :
    LLBCSharp.BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [synthesizeManualFunDeclHLLC?] at h
  split at h <;> try contradiction
  rename_i paramVals Ω₀ hinit
  split at h <;> try contradiction
  rename_i hregs
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hregs
  split at h <;> try contradiction
  rename_i S F heval
  split at h <;> try contradiction
  rename_i K hK
  split at h <;> try contradiction
  rename_i e_body hF
  injection h with hEq; subst hEq
  obtain ⟨hlen, hbranches⟩ := LLBCSharp.finalContsHLLC?_spec hK
  exact ⟨fd.regions, fd.extAbs, paramVals, Ω₀, S, K, e_body,
    LLBCSharp.initSym_of_initStateAuto? hinit,
    symEvalStmtHLLC_of_evalStmtManualHLLC? heval hF,
    hlen, hregs.1.1, hregs.1.2, rfl, rfl, rfl, rfl, hbranches,
    fun hs => hregs.2.elim (fun h1 => by simp [hs] at h1) id⟩

theorem main_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC linkedProg.toSymbolicProg
      (linkedProg.toHLLCProgRaw safeHLLCRaw)
      (LLBCSharp.toSymbolicFunDecl mainDecl) mainHLLCRaw :=
  borrowChecksHLLC_of_synthesizeManualFunDeclHLLC? (policy := mainManualReorg) (by kernel_rfl)

theorem safe_borrowChecksHLLC :
    List.Forall₂ (LLBCSharp.BorrowChecksHLLC linkedProg.toSymbolicProg (linkedProg.toHLLCProgRaw safeHLLCRaw))
      (LLBCSharp.toSymbolicProg safeFuns) safeHLLCRaw :=
  .cons main_borrowChecksHLLC .nil

/-! ### High-Level `HLLC` Weakest Preconditions -/

open LeanDev.HLLC.Iris

theorem wp_ptr_alloc {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (E : CoPset) (prog : HLLC.Prog) (x : Int) :
    ⊢@{IProp GF} HLLC_WP[prog; rawPtrMagicSpecs]
      (.magic "ptr_alloc" .ptr [.val (.lit (.int 1)), .val (.lit (.int x))]) @ E
      {{ r, ∃ a : PL.Addr, ⌜r = .val (.rawPtr a.blockId a.offset)⌝ ∗ (a ↦cell .lit (.int x)) }} := by
  dsimp only [rawPtrMagicSpecs]
  have hv : [HLLC.Expr.val (.lit (.int 1)), HLLC.Expr.val (.lit (.int x))] =
      EctxItem.valExprs [.lit (.int 1), .lit (.int x)] := rfl
  rw [hv]
  iapply (wpWith_magic_hoare (tbl := rawPtrMagicTable (GF := GF)) (op := "ptr_alloc")
    (retTy := .ptr) (s := ptrAllocSpec (GF := GF)) rfl [.lit (.int 1), .lit (.int x)] ())
  dsimp only [ptrAllocSpec]
  isplitl []
  · ipureintro; exact ⟨rfl, .lit (.int x), .lit (.int x), .lit (.int x), rfl⟩
  · iintro %r ⟨%a, %v_llbc, %hv', ⟨%_, %heq, %hp, %hr⟩, Hcell⟩
    simp only [List.cons.injEq, and_true] at heq
    rcases heq with ⟨_, rfl⟩
    cases hp
    irevert Hcell
    dsimp only [plainCells, LLBC.Iris.valCells, PL.compileLit]
    iintro Hcell
    imodintro
    iexists a
    iframe Hcell
    ipureintro; exact hr

theorem wp_ptr_read {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (E : CoPset) (prog : HLLC.Prog) (a : PL.Addr) (x : Int) :
    ⊢@{IProp GF}
      (a ↦cell .lit (.int x)) -∗
      HLLC_WP[prog; rawPtrMagicSpecs]
        (.magic "ptr_read" .int [.val (.rawPtr a.blockId a.offset), .val (.lit (.int 1))]) @ E
        {{ r, ⌜r = .val (.lit (.int x))⌝ }} := by
  dsimp only [rawPtrMagicSpecs]
  have hv : [HLLC.Expr.val (.rawPtr a.blockId a.offset), HLLC.Expr.val (.lit (.int 1))] =
      EctxItem.valExprs [.rawPtr a.blockId a.offset, .lit (.int 1)] := rfl
  rw [hv]
  iintro Hcell
  iapply (wpWith_magic_hoare (tbl := rawPtrMagicTable (GF := GF)) (op := "ptr_read")
    (retTy := .int) (s := ptrReadSpec (GF := GF)) rfl
    [.rawPtr a.blockId a.offset, .lit (.int 1)] (a, .lit (.int x), .lit (.int x)))
  dsimp only [ptrReadSpec, plainCells, LLBC.Iris.valCells, PL.compileLit]
  isplitl [Hcell]
  · iframe Hcell; ipureintro; exact ⟨rfl, rfl, .int x⟩
  · iintro %r ⟨%hr, _⟩; imodintro; ipureintro; exact hr

theorem wp_ptr_write {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (E : CoPset) (prog : HLLC.Prog) (a : PL.Addr) (y : Int) :
    ⊢@{IProp GF} HLLC_WP[prog; rawPtrMagicSpecs]
      (.magic "ptr_write" .unit
        [.val (.rawPtr a.blockId a.offset), .val (.lit (.int 1)), .val (.lit (.int y))]) @ E
      {{ r, ⌜r = .val (.lit .unit)⌝ ∗ (a ↦cell .lit (.int y)) }} := by
  dsimp only [rawPtrMagicSpecs]
  have hv :
      [HLLC.Expr.val (.rawPtr a.blockId a.offset), HLLC.Expr.val (.lit (.int 1)),
        HLLC.Expr.val (.lit (.int y))] =
      EctxItem.valExprs [.rawPtr a.blockId a.offset, .lit (.int 1), .lit (.int y)] := rfl
  rw [hv]
  iapply (wpWith_magic_hoare (tbl := rawPtrMagicTable (GF := GF)) (op := "ptr_write")
    (retTy := .unit) (s := ptrWriteSpec (GF := GF)) rfl
    [.rawPtr a.blockId a.offset, .lit (.int 1), .lit (.int y)] ())
  dsimp only [ptrWriteSpec]
  isplitl []
  · ipureintro; exact ⟨rfl, a, .lit (.int y), .lit (.int y), .lit (.int y), rfl⟩
  · iintro %r ⟨%a', %v_llbc, %hv', ⟨%_, %heq, %hp, %hr⟩, Hcell⟩
    rcases a with ⟨bi, off⟩
    rcases a' with ⟨bi', off'⟩
    simp only [List.cons.injEq, HLLC.Val.rawPtr.injEq, and_true] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, _, rfl⟩
    cases hp
    irevert Hcell
    dsimp only [plainCells, LLBC.Iris.valCells, PL.compileLit]
    iintro Hcell
    imodintro
    iframe Hcell
    ipureintro; exact hr

/-- High-level `HLLC` spec for `from_mut`: yields an untyped raw pointer `.rawPtr a.blockId a.offset`,
    full spatial cell ownership `a ↦cell .lit (.int x)`, and a backward closure that consumes
    `a ↦cell .lit (.int z)` to return `z`. -/
theorem wp_from_mut {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (E : CoPset) (x : Int) :
    ⊢@{IProp GF} HLLC_WP[prog_hllc; rawPtrMagicSpecs]
      (.call "from_mut" [.val (.lit (.int x))]) @ E
      {{ r, ∃ (a : PL.Addr) (back : HLLC.Val),
        ⌜r = .val (.pair (.rawPtr a.blockId a.offset) back)⌝ ∗
        (a ↦cell .lit (.int x)) ∗
        ⌜∀ z : Int, ⊢@{IProp GF} (a ↦cell .lit (.int z)) -∗
          HLLC_WP[prog_hllc; rawPtrMagicSpecs] (.app (.val back) (.val (.lit .unit))) @ E
            {{ r', ⌜r' = .val (.lit (.int z))⌝ }}⌝ }} := by
  wp_call
  wp_apply (wp_ptr_alloc E prog_hllc x)
  iintro %v ⟨%a, %hr, Hcell⟩
  cases hr
  wp_pures
  imodintro
  iexists a, (fromMutBackVal a.blockId a.offset)
  iframe Hcell
  isplitl []; · ipureintro; rfl
  ipureintro
  intro z
  dsimp only [fromMutBackVal, fromMutBackValOf]
  rw [wpWith_app_val]
  dsimp only [HLLC.Expr.subst, HLLC.Expr.substList]
  exact wp_ptr_read E prog_hllc a z

/-- High-level `HLLC` spec for `as_mut`: consumes `a ↦cell .lit (.int x)` and yields `(x, back)`
    where applying `back y` restores `a ↦cell .lit (.int y)` to `HLLC`. -/
theorem wp_as_mut {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (E : CoPset) (a : PL.Addr) (x : Int) :
    ⊢@{IProp GF}
      (a ↦cell .lit (.int x)) -∗
      HLLC_WP[prog_hllc; rawPtrMagicSpecs]
        (.call "as_mut" [.val (.rawPtr a.blockId a.offset)]) @ E
        {{ r, ∃ back : HLLC.Val,
          ⌜r = .val (.pair (.lit (.int x)) back)⌝ ∗
          ⌜∀ y : Int, ⊢@{IProp GF}
            HLLC_WP[prog_hllc; rawPtrMagicSpecs] (.app (.val back) (.val (.lit (.int y)))) @ E
              {{ r', ⌜r' = .val (.lit .unit)⌝ ∗ (a ↦cell .lit (.int y)) }}⌝ }} := by
  iintro Hcell
  wp_call
  rw [wpWith_letIn]
  iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = .val (.lit (.int x))⌝)))
    $$ [] [Hcell]
  · iintro %r %hr
    subst hr
    dsimp only [bindVal, HLLC.Expr.subst, HLLC.Expr.substList]
    simp only [beq_self_eq_true, ↓reduceIte, show ("y" == "x") = Bool.false from rfl]
    wp_pures
    imodintro
    iexists (asMutBackVal a.blockId a.offset)
    isplitl []; · ipureintro; rfl
    ipureintro
    intro y
    dsimp only [asMutBackVal, asMutBackValOf]
    rw [wpWith_app_val]
    dsimp only [HLLC.Expr.subst, HLLC.Expr.substList]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact wp_ptr_write E prog_hllc a y
  · iapply (wp_ptr_read E prog_hllc a x) $$ Hcell

/-- High-level `HLLC` verification of `main`: threads `a ↦cell .lit (.int v)` linearly across
    `from_mut` (`40`), `as_mut` #1 (`40 ↦ 41`), `as_mut` #2 (`41 ↦ 42`), `from_mut`'s backward
    reclamation (`x = 42`), and `assert!(42 == 42)`. -/
theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc; rawPtrMagicSpecs] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_apply (wp_from_mut ⊤ 40)
  iintro %v_fm ⟨%a, %back_from, %hr_from, Hcell40, %hback_from⟩
  cases hr_from
  wp_pures
  rw [wpWith_letIn]
  ihave Has1 := (wp_as_mut ⊤ a 40) $$ Hcell40
  iapply wpWith_wand $$ [] Has1
  iintro %r_as1 ⟨%back_as1, %hr_as1, %hback_as1⟩
  subst hr_as1
  dsimp only [bindVal]
  wp_pures
  wp_apply (hback_as1 41)
  iintro %v_u1 ⟨%hu1, Hcell41⟩
  cases hu1
  wp_simp
  rw [wpWith_letIn]
  ihave Has2 := (wp_as_mut ⊤ a 41) $$ Hcell41
  iapply wpWith_wand $$ [] Has2
  iintro %r_as2 ⟨%back_as2, %hr_as2, %hback_as2⟩
  subst hr_as2
  dsimp only [bindVal]
  wp_pures
  wp_apply (hback_as2 42)
  iintro %v_u2 ⟨%hu2, Hcell42⟩
  cases hu2
  wp_simp
  rw [wpWith_letIn]
  ihave Hbf := (hback_from 42) $$ Hcell42
  iapply wpWith_wand $$ [] Hbf
  iintro %r_bf %hr_bf
  subst hr_bf
  dsimp only [bindVal]
  wp_pures

/-- Order sensitivity (soundness in `LLBC.Iris.LLBCS`): ending `from_mut`'s region abstraction
    (`fromMutBackVal bi off ()`) without first ending `as_mut` to restore `⟨bi, off⟩ ↦cell _` is
    unprovable in `HLLC.Iris.wpWith rawPtrMagicSpecs`. -/
theorem premature_fromMutBack_not_provable (bi off : Nat) :
    ¬ (∀ [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        HLLC_WP[prog_hllc; rawPtrMagicSpecs]
          (.app (.val (fromMutBackVal bi off)) (.val (.lit .unit)))
          {{ _r, ⌜True⌝ }}) := by
  intro H
  have Hfalse : ⊢@{IProp LLBC.Iris.LLBCS} False := by
    refine _root_.Iris.fupd_soundness .hasLC 0 (E1 := ⊤) (E2 := ⊤) fun instInv => ?_
    letI := instInv
    iintro _
    imod ghost_map_alloc_empty (GF := LLBC.Iris.LLBCS)
      (K := PL.Addr) (V := PL.Cell) (H := PL.Iris.AddrMapF) with ⟨%γcell, Hcell_auth⟩
    let instLLBC : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS :=
      { toLLBCGpreS := inferInstance
        invGS := instInv
        fnName := γcell
        sizeName := γcell
        cellName := γcell
        locName := γcell
        addrName := γcell }
    letI := instLLBC
    have H' : ⊢@{IProp LLBC.Iris.LLBCS}
        wpWith rawPtrMagicSpecs ⊤ prog_hllc
          (.app (.val (fromMutBackVal bi off)) (.val (.lit .unit)))
          (fun _ => iprop(⌜True⌝)) := @H instLLBC
    dsimp only [fromMutBackVal, fromMutBackValOf, HLLC.eraseTy, LLBC.Ty.sizeof,
      rawPtrMagicSpecs] at H'
    have hv : [HLLC.Expr.val (.rawPtr bi off), HLLC.Expr.val (.lit (.int (1 : Nat)))] =
        EctxItem.valExprs [.rawPtr bi off, .lit (.int (1 : Nat))] := rfl
    rw [wpWith_app_val] at H'
    dsimp only [HLLC.Expr.subst, HLLC.Expr.substList] at H'
    rw [hv, wpWith_magic_hoare_eq (tbl := rawPtrMagicTable (GF := LLBC.Iris.LLBCS))
      (s := ptrReadSpec (GF := LLBC.Iris.LLBCS)) rfl] at H'
    dsimp only [ptrReadSpec] at H'
    imod H' with ⟨%idx, ⟨%hpre, Hcell⟩, _⟩
    rcases idx with ⟨a, v_llbc, hv_out⟩
    rcases hpre.2 with ⟨_, hpty⟩
    cases hpty with
    | int x =>
      irevert Hcell
      dsimp only [plainCells, LLBC.Iris.valCells, PL.compileLit, PL.Iris.pointsToCell]
      iintro Hcell
      icases ghost_map_lookup $$ Hcell_auth Hcell with %hget
      rw [Iris.Std.LawfulPartialMap.get?_empty (M := PL.Iris.AddrMapF)] at hget
      cases hget
  exact _root_.Iris.pure_soundness Hfalse

end ManualBorrowCheckAndHighLevelWPs

/-!
## 4. Connecting to Adequacy

Links the verified pieces into a closed Iris `.NotStuck` adequacy theorem for `main`:
1. `prog_well_typed`: `fromMutHLLCBody`, `asMutHLLCBody`, and `mainHLLCRaw` are well-typed in `HLLC`.
2. `rawPtrMagicSpecs_simCompatible` & `rawPtr_magicRetValid`: `"ptr_alloc"` returns `.ptr`,
   `"ptr_write"` returns `.unit`, and `"ptr_read"` works at **any** first-order `HLLC.Ty`, so
   `HLLC.simplifyProg` preserves `wpWith rawPtrMagicSpecs` unconditionally.
3. `main_adequate`: combines `safe_borrowChecksHLLC`, `fromMut_externFnBodySound`,
   `asMut_externFnBodySound`, and `wp_main` via `pl_adequate_unit_of_linkedProg_wp_gen`.
-/

section Adequacy

local instance instInvGS_of_LLBCGS_adeq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] : InvGS_gen hlc GF :=
  PL.Iris.PLGS.invGS

private theorem fromMutHLLCBody_hasType (prog : HLLC.Prog) :
    HLLC.HasType prog (fromMutSig.toHLLCDecl fromMutHLLCBody).params
      fromMutHLLCBody (fromMutSig.toHLLCDecl fromMutHLLCBody).retTy :=
  .letIn
    (.magic (.cons (.val (.litInt 1)) (.cons (τ := .int) (.var rfl) .nil)))
    (.pair (.var rfl)
      (.lam (.magic (.cons (τ := .ptr) (.var rfl) (.cons (.val (.litInt 1)) .nil)))))

private theorem asMutHLLCBody_hasType (prog : HLLC.Prog) :
    HLLC.HasType prog (asMutSig.toHLLCDecl asMutHLLCBody).params
      asMutHLLCBody (asMutSig.toHLLCDecl asMutHLLCBody).retTy :=
  .letIn
    (.magic (.cons (τ := .ptr) (.var rfl) (.cons (.val (.litInt 1)) .nil)))
    (.pair (.var rfl)
      (.lam (.magic (.cons (τ := .ptr) (.var rfl)
        (.cons (.val (.litInt 1)) (.cons (τ := .int) (.var rfl) .nil))))))

private theorem externBodies_wellTyped (prog : HLLC.Prog) :
    ∀ ef ∈ linkedProg.externFuns, ∀ body, ef.hllcBody? = some body →
      HLLC.HasType prog (ef.sig.toHLLCDecl body).params body (ef.sig.toHLLCDecl body).retTy := by
  intro ef hmem body hb
  simp only [linkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
  rcases hmem with rfl | rfl
  · simp only [fromMutExtern, fromMutExternOf, Option.some.injEq] at hb
    subst hb; exact fromMutHLLCBody_hasType prog
  · simp only [asMutExtern, asMutExternOf, Option.some.injEq] at hb
    subst hb; exact asMutHLLCBody_hasType prog

theorem linkedProg_wellTyped : HLLC.ProgWellTyped (linkedProg.toHLLCProgRaw safeHLLCRaw) :=
  linkedProg_progWellTyped linkedProg safeHLLCRaw (by decide) safe_borrowChecksHLLC
    (fun ef hmem => by
      simp only [linkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
      rcases hmem with rfl | rfl <;> decide)
    (externBodies_wellTyped _)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  HLLC.simplifyProg_wellTyped linkedProg_wellTyped

/-- Return-type predicate for `rawPtrMagicTable` used in `ofHoareTable_simCompatible_firstOrder`,
    allowing `"ptr_read"` at **every** first-order `HLLC.Ty`. -/
def rawPtrValidRet : HLLC.MagicName → HLLC.Ty → Prop
  | "ptr_alloc", τ => τ = .ptr
  | "ptr_read",  τ => τ.isFirstOrder = Bool.true
  | "ptr_write", τ => τ = .unit
  | _, _           => False

/-- First-order simplifier compatibility of `rawPtrMagicSpecs` across all first-order types. -/
def rawPtrMagicSpecs_simCompatible {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (prog₁ : HLLC.Prog) :
    HLLC.Iris.MagicSpecs.SimCompatible prog₁ (rawPtrMagicSpecs (GF := GF)) := by
  refine HLLC.Iris.MagicSpecs.ofHoareTable_simCompatible_firstOrder
    prog₁ (rawPtrMagicTable (GF := GF)) rawPtrValidRet ?_ ?_
  · intro op s htbl idx τ_ret vs _
    by_cases h1 : op = "ptr_alloc"
    · subst h1
      dsimp only [rawPtrMagicTable] at htbl; injection htbl with h; subst h
      dsimp only [ptrAllocSpec]
      iintro ⟨%hret, %v_llbc, %hv, %hp, %hvs⟩; subst hvs
      have hfo := ownPlainVal_isFirstOrder hp
      isplitl []; · ipureintro; simp [HLLC.Val.isFirstOrder, hfo]
      ipureintro; exact ⟨hret, v_llbc, hv, hp, rfl⟩
    · by_cases h2 : op = "ptr_read"
      · subst h2
        dsimp only [rawPtrMagicTable] at htbl; injection htbl with h; subst h
        dsimp only [ptrReadSpec]
        iintro ⟨⟨%hvs, %hpty⟩, Hcell⟩; subst hvs
        iframe Hcell
        isplitl []; · ipureintro; simp [HLLC.Val.isFirstOrder]
        ipureintro; exact ⟨rfl, hpty⟩
      · by_cases h3 : op = "ptr_write"
        · subst h3
          dsimp only [rawPtrMagicTable] at htbl; injection htbl with h; subst h
          dsimp only [ptrWriteSpec]
          iintro ⟨%hret, %a, %v_llbc, %hv, %hp, %hvs⟩; subst hvs
          have hfo := ownPlainVal_isFirstOrder hp
          isplitl []; · ipureintro; simp [HLLC.Val.isFirstOrder, hfo]
          ipureintro; exact ⟨hret, a, v_llbc, hv, hp, rfl⟩
        · have hnone : rawPtrMagicTable (GF := GF) op = none := by
            unfold rawPtrMagicTable; split <;> first | contradiction | rfl
          rw [hnone] at htbl; cases htbl
  · intro op s htbl idx τ_ret vs r hret
    by_cases h1 : op = "ptr_alloc"
    · subst h1
      dsimp only [rawPtrMagicTable] at htbl; injection htbl with h; subst h
      dsimp only [rawPtrValidRet] at hret; subst hret
      dsimp only [ptrAllocSpec]
      iintro ⟨%a, %v_llbc, %hv, ⟨%_, %hvs, %hp, %hr⟩, Hcell⟩; subst hr
      isplitl []
      · ipureintro; exact ⟨.rawPtr a.blockId a.offset, rfl⟩
      · iexists a, v_llbc, hv; iframe Hcell; ipureintro; exact ⟨rfl, hvs, hp, rfl⟩
    · by_cases h2 : op = "ptr_read"
      · subst h2
        dsimp only [rawPtrMagicTable] at htbl; injection htbl with h; subst h
        dsimp only [ptrReadSpec]
        iintro ⟨%hr, %hpty⟩; subst hr
        have hty := ownPlainHLLCTy_valHasType prog₁ hpty
        isplit
        · ipureintro; exact ⟨hty, hty.isFirstOrder hret⟩
        · ipureintro; exact ⟨rfl, hpty⟩
      · by_cases h3 : op = "ptr_write"
        · subst h3
          dsimp only [rawPtrMagicTable] at htbl; injection htbl with h; subst h
          dsimp only [rawPtrValidRet] at hret; subst hret
          dsimp only [ptrWriteSpec]
          iintro ⟨%a, %v_llbc, %hv, ⟨%_, %hvs, %hp, %hr⟩, Hcell⟩; subst hr
          isplitl []
          · ipureintro; exact ⟨.litUnit, rfl⟩
          · iexists a, v_llbc, hv; iframe Hcell; ipureintro; exact ⟨rfl, hvs, hp, rfl⟩
        · have hnone : rawPtrMagicTable (GF := GF) op = none := by
            unfold rawPtrMagicTable; split <;> first | contradiction | rfl
          rw [hnone] at htbl; cases htbl

theorem rawPtr_magicRetValid :
    HLLC.Prog.MagicRetValid rawPtrValidRet (linkedProg.toHLLCProgRaw safeHLLCRaw) :=
  linkedProg_magicRetValid_of_noMagic
    (fun fd hmem => by
      simp only [safeHLLCRaw, List.mem_singleton] at hmem
      subst hmem; kernel_rfl)
    (fun ef hmem => by
      simp only [linkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
      rcases hmem with rfl | rfl <;> trivial)

/-- Closed Iris `.NotStuck` adequacy for `main`: combines manual `BorrowChecksHLLC` (`mainManualReorg`),
    `fromMut_externFnBodySound`, `asMut_externFnBodySound`, `rawPtrMagicSpecs_simCompatible`, and
    `wp_main` via `pl_adequate_unit_of_linkedProg_wp_gen`. -/
theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_unit_of_linkedProg_wp_gen (GF := LLBC.Iris.LLBCS)
    (lp := linkedProg) (safeHLLCRaw := safeHLLCRaw) (prog_hllc := prog_hllc)
    (sig := mainDecl.sig)
    (by decide)
    (fun ef hef => by
      simp only [linkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
      rcases hef with rfl | rfl
      · exact fromMut_wellFormed
      · exact asMut_wellFormed)
    safe_borrowChecksHLLC
    (.inr rfl)
    rfl rfl rfl
    (fun [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS] => ?_)
    (externBodies_wellTyped _)
  iintro _
  imodintro
  iexists (rawPtrMagicSpecs (GF := LLBC.Iris.LLBCS)),
    (rawPtrMagicSpecs_simCompatible (GF := LLBC.Iris.LLBCS) _)
  isplitl []
  · ipureintro
    refine ⟨fun ef hef => ?_, rawPtr_magicRetValid⟩
    simp only [linkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
    rcases hef with rfl | rfl
    · exact fromMut_externFnBodySound CoPset.subseteq_top
    · exact asMut_externFnBodySound CoPset.subseteq_top
  · dsimp only [mainDecl, LLBC.FunDecl.sig]
    iapply wp_main

end Adequacy

private def externSigToStr (sig : LLBC.FunSig) : String :=
  let regionsStr :=
    if sig.regions.isEmpty then ""
    else s!"<{String.intercalate ", " (sig.regions.map fun ρ => s!"'{ρ}")}>"
  let paramsStr := String.intercalate ", " (sig.params.map fun (x, τ) => s!"{x} : {τ}")
  s!"extern fn {sig.name}{regionsStr}({paramsStr}) -> {sig.retTy};"

def example_unsafe_raw_ptr_as_mut_from_mut : IO Unit := do
  IO.println "=== unsafe_raw_ptr_as_mut_from_mut ==="
  let externStr := String.intercalate "\n" (linkedProg.externFuns.map fun ef => externSigToStr ef.sig)
  IO.println s!"LLBC:\n{externStr}\n\n{Prog.toStr safeFuns}\n"
  IO.println s!"Translated HLLC:\n{HLLC.Prog.toStr prog_hllc}\n"
  IO.println s!"Linked PL:\n{PL.Prog.toStr linkedProg.toPLProg}\n"

end LeanDev.LLBC.UnsafeRawPtrAsMutFromMut
