import LeanDev.Examples.Utils
import LeanDev.LinkedProg

namespace LeanDev.LLBC.UnsafeRawPtrAsRefFromRef

open LeanDev.LLBC Ergonomics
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
  release `rawShrTokBag shrOut` without running `HLLC` code (`pureShr = true`). By contrast,
  unsafe `from_ref<'0>(&'0 T) -> *mut T` hands a positive fraction `q : Qp` of its physical `PL`
  points-to out to `HLLC` while `'0` is live, so it can only reassemble `rawShrTokBag shrOut`
  when `'0` ends in `HLLC` by running its `() -> ()` backward closure (`emitBack = true`,
  `pureShr = false`).
- **Clean high-level `HLLC` specs (`wp_from_ref` & `wp_as_ref`) with zero exposed ghost state**:
  Because `Iris.GName` is `Nat`, each forward call allocates a fresh per-call ghost map at
  `tok : GName` storing `(a : PL.Addr, q : Qp, v_llbc : LLBC.Val)` with `1/2` fraction in `HLLC`
  and `1/2` fraction in `ConcreteAbsInterpG`. The high-level specs `wp_from_ref` and `wp_as_ref`
  capture that linear ticket inside their returned backward closure specs, exposing **only**
  standard fractional `PL` cell ownership `a ↦cell{.own q} .lit (.int x)` (`Fractional` splitting
  `q = q.half + q.half` across concurrent `as_ref` borrows!).

### File Organization
- **Definitions**: Per-call ticket ghost functor (`ShrPtrGpreS`, `ShrPtrS`, `shrTicketTok`),
  parametric `from_ref<τ>` / `as_ref<τ>` signatures (`emitBack := true`), `PL` bodies, and `HLLC`
  bodies, fractional `shrPlainCells` & `HoareMagicSpec` table (`shrPtrMagicSpecs`), safe client
  (`mainDecl`), and manual `BorrowChecksHLLC` translation (`prog_hllc`).
- **1. Ghost Updates**: Per-call ticket allocation & agreement (`shrTicketTok_alloc`,
  `shrTicketTok_agree`) and `LLBCInv` anonymous location updates (`llbcInv_borrowShr_to_rawPtr`,
  `llbcInv_mint_anon_borrowShr`).
- **2. Unsafe `PL` Implementations Match `HLLC` Specs**: `PL.Iris` pointer-copy WP, backward
  `ConcreteAbsInterpG` proofs (`pureShr = false`), and parametric `fromRef_externFnBodySound_ty`
  & `asRef_externFnBodySound_ty` for arbitrary borrow-free `τ : LLBC.Ty` (instantiated at `.int`).
- **3. Manual Borrow-Checking & High-Level `HLLC` WPs**: `safe_borrowChecksHLLC`, ghost-state-free
  composable specs `wp_from_ref` & `wp_as_ref`, `wp_main` (with two concurrent `as_ref` borrows
  followed by exclusive mutation), and order-sensitivity (`premature_fromRefBack_not_provable`).
- **4. Connecting to Adequacy**: `HLLC` typing, `MagicSpecs` simplifier compatibility across all
  first-order return types, and closed `.NotStuck` adequacy (`main_adequate`).
-/

/-! ## Program & Specification Definitions -/

section Definitions

/-- Ticket payload `(a, q, v)` pairing the backing `PL` address, uniform fraction, and plain `LLBC` value. -/
abbrev ShrTicketEntry := PL.Addr × Qp × LLBC.Val

/-- Finite map container from `Nat` to `V` (`LawfulFiniteMap` via `Iris.Std.HeapInstances`). -/
abbrev ShrTicketMapF := fun V => Std.ExtTreeMap Nat V compare

/-- Pre-initialization ghost functors extending `LLBCGpreS` with per-ticket ghost maps. -/
class ShrPtrGpreS (hlc : outParam HasLC) (GF : BundledGFunctors)
    extends LLBC.Iris.LLBCGpreS hlc GF where
  tok_pre : GhostMapG GF Nat ShrTicketEntry ShrTicketMapF

attribute [reducible, instance] ShrPtrGpreS.tok_pre

/-- Extended `BundledGFunctors` bundle adding per-call shared-pointer tickets at index `9`. -/
def ShrPtrS : BundledGFunctors
  | 9 => ⟨constOF (HeapView Nat (Agree (DiscreteO ShrTicketEntry)) ShrTicketMapF)⟩
  | n => LLBC.Iris.LLBCS n

instance instShrPtrGpreS_ShrPtrS : ShrPtrGpreS HasLC.hasLC ShrPtrS where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    · exists 3
  fn_pre := ⟨⟨4, rfl⟩⟩
  size_pre := ⟨⟨5, rfl⟩⟩
  cell_pre := ⟨⟨6, rfl⟩⟩
  loc_pre := ⟨⟨7, rfl⟩⟩
  addr_pre := ⟨⟨8, rfl⟩⟩
  tok_pre := ⟨⟨9, rfl⟩⟩

/-- Fractional ticket token `shrTicketTok tok dq (a, q, v)` at ghost name `(tok : GName)` (`= Nat`). -/
def shrTicketTok {hlc : HasLC} {GF : BundledGFunctors} [ShrPtrGpreS hlc GF]
    (tok : Nat) (dq : DFrac) (e : ShrTicketEntry) : IProp GF :=
  (tok : GName) ↪◯MAP[(0 : Nat)]{dq} e

instance instTimelessShrTicketTok {hlc : HasLC} {GF : BundledGFunctors} [ShrPtrGpreS hlc GF]
    (tok : Nat) (dq : DFrac) (e : ShrTicketEntry) :
    BI.Timeless (PROP := IProp GF) (shrTicketTok tok dq e) := by
  unfold shrTicketTok; infer_instance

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

/-- Backward closure value produced by `from_ref<τ>` at `⟨bi, off⟩` and ticket `tok`:
    `λ _ => magic! shr_ptr_free(ptr(bi, off), sz, tok)`. -/
def fromRefBackValOf (τ : LLBC.Ty) (bi off tok : Nat) : HLLC.Val :=
  .lam "_" (.magic "shr_ptr_free" .unit
    [.val (.rawPtr bi off), .val (.lit (.int ↑τ.sizeof)), .val (.lit (.int ↑tok))])

/-- Parametric `HLLC` body of `from_ref<τ>`:
    `let alloc = magic! shr_ptr_alloc(sz, v_r) in`
    `let p = alloc.fst in let tok = alloc.snd in`
    `(p, λ _ => magic! shr_ptr_free(p, sz, tok))`. -/
def fromRefHLLCBodyOf (τ : LLBC.Ty) : HLLC.Expr :=
  .letIn "alloc"
    (.magic "shr_ptr_alloc" (.pair .ptr .int)
      [.val (.lit (.int ↑τ.sizeof)), .var (LLBCSharp.progVar "r")])
    (.letIn "p" (.fst (.var "alloc"))
      (.letIn "tok" (.snd (.var "alloc"))
        (.pair (.var "p")
          (.lam "_" (.magic "shr_ptr_free" .unit
            [.var "p", .val (.lit (.int ↑τ.sizeof)), .var "tok"])))))

/-- Backward closure value produced by `as_ref<τ>` on `ptr(bi, off)` and ticket `tok`:
    `λ _ => magic! shr_ptr_release(ptr(bi, off), sz, tok)`. -/
def asRefBackValOf (τ : LLBC.Ty) (bi off tok : Nat) : HLLC.Val :=
  .lam "_" (.magic "shr_ptr_release" .unit
    [.val (.rawPtr bi off), .val (.lit (.int ↑τ.sizeof)), .val (.lit (.int ↑tok))])

/-- Parametric `HLLC` body of `as_ref<τ>`:
    `let rd = magic! shr_ptr_read(v_p, sz) in`
    `let x = rd.fst in let tok = rd.snd in`
    `(x, λ _ => magic! shr_ptr_release(v_p, sz, tok))`. -/
def asRefHLLCBodyOf (τ : LLBC.Ty) : HLLC.Expr :=
  .letIn "rd"
    (.magic "shr_ptr_read" (.pair (HLLC.eraseTy τ) .int)
      [.var (LLBCSharp.progVar "p"), .val (.lit (.int ↑τ.sizeof))])
    (.letIn "x" (.fst (.var "rd"))
      (.letIn "tok" (.snd (.var "rd"))
        (.pair (.var "x")
          (.lam "_" (.magic "shr_ptr_release" .unit
            [.var (LLBCSharp.progVar "p"), .val (.lit (.int ↑τ.sizeof)), .var "tok"])))))

def fromRefExternOf (τ : LLBC.Ty) (name : String := "from_ref") : ExternFun :=
  { sig := fromRefSigOf τ name
    hllcBody? := some (fromRefHLLCBodyOf τ)
    plDecl := fromRefPLDeclOf name }

def asRefExternOf (τ : LLBC.Ty) (name : String := "as_ref") : ExternFun :=
  { sig := asRefSigOf τ name
    hllcBody? := some (asRefHLLCBodyOf τ)
    plDecl := asRefPLDeclOf name }

abbrev fromRefSig : LLBC.FunSig := fromRefSigOf .int
abbrev fromRefPLDecl : PL.FunDecl := fromRefPLDeclOf
abbrev fromRefBackVal (bi off tok : Nat) : HLLC.Val := fromRefBackValOf .int bi off tok
abbrev fromRefHLLCBody : HLLC.Expr := fromRefHLLCBodyOf .int
abbrev fromRefExtern : ExternFun := fromRefExternOf .int

abbrev asRefSig : LLBC.FunSig := asRefSigOf .int
abbrev asRefPLDecl : PL.FunDecl := asRefPLDeclOf
abbrev asRefBackVal (bi off tok : Nat) : HLLC.Val := asRefBackValOf .int bi off tok
abbrev asRefHLLCBody : HLLC.Expr := asRefHLLCBodyOf .int
abbrev asRefExtern : ExternFun := asRefExternOf .int

/-- Fractional read-only physical `PL` cell ownership of a plain `LLBC.Val` at `a : PL.Addr`.
    At `v = .lit (.int x)`, `shrPlainCells q a (.lit (.int x))` reduces definitionally to
    `a ↦cell{.own q} .lit (.int x)`. -/
abbrev shrPlainCells {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (q : Qp) (a : PL.Addr) (v : LLBC.Val) : IProp GF :=
  LLBC.Iris.shrValCells q a v

/-- Canonical borrow-free `LLBCSharp.Ty` representative of a first-order `HLLC.Ty`. -/
def toPlainSharpTy : HLLC.Ty → LLBCSharp.Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .ptr => .rawPtr .unit
  | .pair τ₀ τ₁ => .pair (toPlainSharpTy τ₀) (toPlainSharpTy τ₁)
  | .sum τ₀ τ₁ => .sum (toPlainSharpTy τ₀) (toPlainSharpTy τ₁)
  | .fn _ _ => .unit

/-- Plain-value alignment at a first-order `HLLC.Ty` `τ₀`. -/
def OwnPlainHLLCTy (τ₀ : HLLC.Ty) (v_llbc : LLBC.Val) (hv : HLLC.Val) : Prop :=
  τ₀.isFirstOrder = Bool.true ∧
    LLBCSharp.IrisWP.OwnPlainValTy (toPlainSharpTy τ₀) v_llbc hv

/-- `"shr_ptr_alloc"` Hoare specification (`shr_ptr_alloc(sz, hv) -> (ptr × int)`):
    yields a backing `PL` address `a`, a positive fraction `q : Qp`, a fresh ticket `tok : Nat`,
    half-ticket `shrTicketTok tok (.own (1/2)) (a, q, v_llbc)`, and `shrPlainCells q a v_llbc`. -/
def shrPtrAllocSpec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF] :
    HLLC.Iris.HoareMagicSpec GF where
  Idx := Unit
  Pre _ retTy vs := iprop(⌜retTy = .pair .ptr .int ∧
    ∃ (v_llbc : LLBC.Val) (hv : HLLC.Val),
      LLBCSharp.IrisWP.OwnPlainVal v_llbc hv ∧
      vs = [.lit (.int ↑v_llbc.sizeof), hv]⌝)
  Post _ retTy vs r := iprop(
    ∃ (a : PL.Addr) (q : Qp) (tok : Nat) (v_llbc : LLBC.Val) (hv : HLLC.Val),
      ⌜retTy = .pair .ptr .int ∧
        vs = [.lit (.int ↑v_llbc.sizeof), hv] ∧
        LLBCSharp.IrisWP.OwnPlainVal v_llbc hv ∧
        r = .val (.pair (.rawPtr a.blockId a.offset) (.lit (.int ↑tok)))⌝ ∗
      shrTicketTok tok (.own (1 : Qp).half) (a, q, v_llbc) ∗
      shrPlainCells q a v_llbc)

/-- `"shr_ptr_free"` Hoare specification (`shr_ptr_free(p, sz, tok) -> ()`):
    consumes `shrTicketTok tok (.own (1/2)) (a, q, v_llbc)` and `shrPlainCells q a v_llbc`
    when `from_ref`'s region `'0` ends. -/
def shrPtrFreeSpec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF] :
    HLLC.Iris.HoareMagicSpec GF where
  Idx := PL.Addr × Qp × Nat × LLBC.Val
  Pre idx retTy vs := iprop(
    ⌜retTy = .unit ∧
      vs = [.rawPtr idx.1.blockId idx.1.offset,
        .lit (.int ↑idx.2.2.2.sizeof), .lit (.int ↑idx.2.2.1)]⌝ ∗
    shrTicketTok idx.2.2.1 (.own (1 : Qp).half) (idx.1, idx.2.1, idx.2.2.2) ∗
    shrPlainCells idx.2.1 idx.1 idx.2.2.2)
  Post _ retTy _ r := iprop(⌜retTy = .unit ∧ r = .val (.lit .unit)⌝)

/-- `"shr_ptr_read"` Hoare specification (`shr_ptr_read(p, sz) -> (τ₀ × int)`):
    borrows `shrPlainCells q a v_llbc` for `OwnPlainHLLCTy τ₀ v_llbc hv` and returns
    `(hv, tok)` together with `shrTicketTok tok (.own (1/2)) (a, q, v_llbc)`. -/
def shrPtrReadSpec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF] :
    HLLC.Iris.HoareMagicSpec GF where
  Idx := PL.Addr × Qp × LLBC.Val × HLLC.Val × HLLC.Ty
  Pre idx retTy vs := iprop(
    ⌜retTy = .pair idx.2.2.2.2 .int ∧
      vs = [.rawPtr idx.1.blockId idx.1.offset, .lit (.int ↑idx.2.2.1.sizeof)] ∧
      OwnPlainHLLCTy idx.2.2.2.2 idx.2.2.1 idx.2.2.2.1⌝ ∗
    shrPlainCells idx.2.1 idx.1 idx.2.2.1)
  Post idx retTy _ r := iprop(
    ∃ tok : Nat,
      ⌜retTy = .pair idx.2.2.2.2 .int ∧
        r = .val (.pair idx.2.2.2.1 (.lit (.int ↑tok))) ∧
        OwnPlainHLLCTy idx.2.2.2.2 idx.2.2.1 idx.2.2.2.1⌝ ∗
      shrTicketTok tok (.own (1 : Qp).half) (idx.1, idx.2.1, idx.2.2.1))

/-- `"shr_ptr_release"` Hoare specification (`shr_ptr_release(p, sz, tok) -> ()`):
    consumes `shrTicketTok tok (.own (1/2)) (a, q, v_llbc)` when `as_ref`'s region `'0` ends
    and restores `shrPlainCells q a v_llbc` to `HLLC`. -/
def shrPtrReleaseSpec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF] :
    HLLC.Iris.HoareMagicSpec GF where
  Idx := PL.Addr × Qp × Nat × LLBC.Val
  Pre idx retTy vs := iprop(
    ⌜retTy = .unit ∧
      vs = [.rawPtr idx.1.blockId idx.1.offset,
        .lit (.int ↑idx.2.2.2.sizeof), .lit (.int ↑idx.2.2.1)]⌝ ∗
    shrTicketTok idx.2.2.1 (.own (1 : Qp).half) (idx.1, idx.2.1, idx.2.2.2))
  Post idx retTy _ r := iprop(
    ⌜retTy = .unit ∧ r = .val (.lit .unit)⌝ ∗
    shrPlainCells idx.2.1 idx.1 idx.2.2.2)

/-- Lookup table for the four shared raw-pointer `.magic` primitives. -/
def shrPtrMagicTable {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF] :
    HLLC.MagicName → Option (HLLC.Iris.HoareMagicSpec GF)
  | "shr_ptr_alloc"   => some shrPtrAllocSpec
  | "shr_ptr_free"    => some shrPtrFreeSpec
  | "shr_ptr_read"    => some shrPtrReadSpec
  | "shr_ptr_release" => some shrPtrReleaseSpec
  | _                 => none

/-- `MagicSpecs` instance induced by `shrPtrMagicTable`. -/
def shrPtrMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF] :
    @HLLC.Iris.MagicSpecs hlc GF PL.Iris.PLGS.invGS :=
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  HLLC.Iris.MagicSpecs.ofHoareTable shrPtrMagicTable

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

def linkedProg : LinkedProg :=
  { safeFuns := safeFuns, externFuns := [fromRefExtern, asRefExtern] }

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

/-- Structurally recursive statement evaluator driven by a user-supplied reorganization policy. -/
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
    after reading `sum = *r1 + *r2` while both `r1` (`ℓ = 1`, `absId = 2`) and `r2` (`ℓ = 2`,
    `absId = 3`) are concurrently live, and before mutating `x = sum + 1`:
    1. End `r1` and `A_as_ref_1` (`shr_ptr_release` #1, returning `q.half`),
    2. End `r2` and `A_as_ref_2` (`shr_ptr_release` #2, returning `q.half`),
    3. End `A_from_ref` (`absId = 1`, `shr_ptr_free` consuming `q.half + q.half = q`) and
       end `x`'s shared borrow & loan (`ℓ = 0`), unfreezing `x` for exclusive mutation! -/
def mainManualReorg : LLBCSharp.Stmt → List LLBCSharp.ReorgStep
  | .assign (.var "x" _) (.binop .add _ _) =>
      [.endShrBor 1, .endShrLoan 1, .endAbs 2,
       .endShrBor 2, .endShrLoan 2, .endAbs 3,
       .endAbs 1, .endShrBor 0, .endShrLoan 0]
  | _ => []

/-- Manually borrow-checked unsimplified `HLLC` declaration for `main`. -/
def mainHLLCRaw : HLLC.FunDecl :=
  eval_some% (synthesizeManualFunDeclHLLC? mainManualReorg
    linkedProg.toSymbolicProg (LLBCSharp.toSymbolicFunDecl mainDecl))

def safeHLLCRaw : HLLC.Prog := [mainHLLCRaw]

/-- Simplified `HLLC` program (`main` + `from_ref` + `as_ref`) used for high-level WP proofs. -/
def prog_hllc : HLLC.Prog := HLLC.simplifyProg (linkedProg.toHLLCProgRaw safeHLLCRaw)

end Definitions

/-!
## 1. Ghost Updates (Per-Call Ticket Allocation & `LLBCInv` Anonymous Borrow Transitions)
-/

section GhostUpdates

/-- Allocate a fresh per-call ticket `tok : Nat` (`GName`) split into two linear `1/2` halves. -/
theorem shrTicketTok_alloc {hlc : HasLC} {GF : BundledGFunctors} [ShrPtrGpreS hlc GF]
    (e : ShrTicketEntry) :
    ⊢@{IProp GF} |==> ∃ tok : Nat,
      shrTicketTok tok (.own (1 : Qp).half) e ∗
      shrTicketTok tok (.own (1 : Qp).half) e := by
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := ShrTicketEntry) (H := ShrTicketMapF)
    with ⟨%γ, Hauth⟩
  have hnone :
      Iris.Std.PartialMap.get? (M := ShrTicketMapF) (∅ : ShrTicketMapF ShrTicketEntry) 0 = none :=
    Iris.Std.LawfulPartialMap.get?_empty (M := ShrTicketMapF) 0
  imod ghost_map_insert (0 : Nat) e hnone $$ Hauth with ⟨_, Hfrag⟩
  icases Hfrag with ⟨H₁, H₂⟩
  imodintro
  iexists (γ : Nat)
  unfold shrTicketTok
  isplitl [H₁]
  · iexact H₁
  · iexact H₂

/-- Two ticket fragments at the same `tok` agree on `(a, q, v_llbc)` with zero invariant opening. -/
theorem shrTicketTok_agree {hlc : HasLC} {GF : BundledGFunctors} [ShrPtrGpreS hlc GF]
    {tok : Nat} {dq₁ dq₂ : DFrac} {e₁ e₂ : ShrTicketEntry} :
    shrTicketTok tok dq₁ e₁ ∗ shrTicketTok tok dq₂ e₂ ⊢@{IProp GF} ⌜e₁ = e₂⌝ := by
  unfold shrTicketTok
  iapply ghost_map_elem_agree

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
## 2. Unsafe `PL` Implementations Match `HLLC` Specs (`ExternFnBodySound`)

Verifies `fromRefExternOf τ` and `asRefExternOf τ` parametrically for **any** borrow-free
`(τ : LLBC.Ty)` (`(toSymbolicTy τ).hasBorrows = Bool.false`) against `shrPtrMagicSpecs`, then
instantiates at `τ = .int`. Notice how `ConcreteAbsInterpG`'s `wpM`-free first conjunct has
`pureShr = !emitBack = Bool.false` and is discharged vacuously (`iintro %h; cases h`)!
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

theorem fromRef_wellFormed : fromRefExtern.WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_, ?_⟩ <;> decide

theorem asRef_wellFormed : asRefExtern.WellFormed := by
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

/-- Parametric backward `ConcreteAbsInterpG` (`pureShr = false`) for `fromRefBackValOf`:
    evaluates `"shr_ptr_free"` at ticket `tok`, unifies `(a', q', v') = (a, q, v_in_llbc)` via
    `shrTicketTok_agree`, and reassembles `rawShrTok ℓ_pl F.toShrFrac v_in_llbc`. -/
private theorem fromRefBack_concreteAbsInterpG_ty {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF]
    (τ : LLBC.Ty) (prog_raw : HLLC.Prog) (ℓ_pl : LLBC.Loan) (a : PL.Addr)
    (F : LLBCSharp.IrisWP.PosFrac) (q : Qp) (tok : Nat) (v_in_llbc : LLBC.Val) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      shrTicketTok tok (.own (1 : Qp).half) (a, q, v_in_llbc) -∗
      ((ℓ_pl ↦shr{q} v_in_llbc) -∗ LLBCSharp.IrisWP.shrLoanTokFrac ℓ_pl F.toShrFrac v_in_llbc) -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ { mspecs := shrPtrMagicSpecs } E prog_raw
        [] [] [] [(ℓ_pl, F.toShrFrac, v_in_llbc)]
        (fromRefBackValOf τ a.blockId a.offset tok) Bool.false := by
  letI : HLLC.Iris.HasMagicSpecs GF := { mspecs := shrPtrMagicSpecs }
  iintro #Haddr Htok_keep Hrem
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplitl []
  · ipureintro; exact ⟨"_", _, rfl⟩
  isplit
  · iintro %hpure; cases hpure
  iintro %loanHVs %Ψ %hlen_l Hwp _ _
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
  subst hnil
  irevert Hwp
  dsimp only [HLLC.Iris.wpM, HLLC.Iris.HasMagicSpecs.mspecs, shrPtrMagicSpecs,
    fromRefBackValOf, LLBCSharp.mkTupleVal]
  rw [HLLC.Iris.wpWith_app_val]
  dsimp only [HLLC.Expr.subst, HLLC.Expr.substList]
  have hval_e :
      [HLLC.Expr.val (.rawPtr a.blockId a.offset), HLLC.Expr.val (.lit (.int ↑τ.sizeof)),
        HLLC.Expr.val (.lit (.int ↑tok))] =
      HLLC.Iris.EctxItem.valExprs
        [.rawPtr a.blockId a.offset, .lit (.int ↑τ.sizeof), .lit (.int ↑tok)] := rfl
  rw [hval_e, HLLC.Iris.wpWith_magic_hoare_eq (tbl := shrPtrMagicTable (GF := GF))
    (s := shrPtrFreeSpec (GF := GF)) rfl]
  dsimp only [shrPtrFreeSpec]
  iintro Hmagic
  imod Hmagic with ⟨%idx, ⟨⟨%_, %hvs⟩, Htok_in, Hcells⟩, Hpost⟩
  rcases idx with ⟨a', q', tok', v'⟩
  simp only [List.cons.injEq, HLLC.Val.rawPtr.injEq, HLLC.Val.lit.injEq,
    LLBC.Lit.int.injEq, Int.ofNat_inj, _root_.and_true] at hvs
  rcases hvs with ⟨_, _, rfl⟩
  icases shrTicketTok_agree $$ [Htok_keep Htok_in] with %heq
  · iframe Htok_keep Htok_in
  injection heq with ha_eq hrest
  injection hrest with hq_eq hv_eq
  subst ha_eq; subst hq_eq; subst hv_eq
  ispecialize Hpost $$ %(.val (.lit .unit)) [//]
  imod Hpost with HΨ
  imodintro
  iexists []
  isplitl []; · ipureintro; rfl
  dsimp only [LLBCSharp.mkTupleVal, LLBCSharp.IrisWP.absMutBorrowOutputs,
    LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok]
  iframe HΨ
  isplitl []; · ipureintro; trivial
  isplitr []
  · iexists a
    iframe Haddr
    iapply Hrem
    unfold LLBC.Iris.shrLoanTok
    iexists a
    iframe Haddr Hcells
  · ipureintro; trivial

/-- Parametric soundness of `fromRefExternOf τ name` against `fromRefHLLCBodyOf τ` for **any**
    `τ : LLBC.Ty`. -/
theorem fromRef_externFnBodySound_ty {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF]
    {lp : LinkedProg} {prog_raw : HLLC.Prog}
    (τ : LLBC.Ty) {name : String}
    (hfind : prog_raw.findFun? name = some ((fromRefSigOf τ name).toHLLCDecl (fromRefHLLCBodyOf τ)))
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E lp prog_raw
      (shrPtrMagicSpecs (GF := GF)) (fromRefExternOf τ name) := by
  refine externFnBodySound_of_hllcBody (body := fromRefHLLCBodyOf τ) hfind ?_
  letI : HLLC.Iris.HasMagicSpecs GF := { mspecs := shrPtrMagicSpecs (GF := GF) }
  intro i hi_fn hi_fd u_anons hl_llbc hl_hvs hl_u htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls
    simpa [hi_fd, fromRefExternOf, fromRefSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases x : i.arg_pls with _ | ⟨v, _ | _⟩ <;> simp_all
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases x : i.arg_llbcs with _ | ⟨v, _ | _⟩ <;> simp_all [fromRefExternOf, fromRefSigOf]
  obtain ⟨hv_arg, hhv_arg⟩ : ∃ hv, i.arg_hvs = [hv] := by
    rcases x : i.arg_hvs with _ | ⟨hv, _ | _⟩ <;> simp_all [fromRefExternOf, fromRefSigOf]
  obtain ⟨u_in, hu_in⟩ : ∃ u, u_anons = [u] := by
    rcases x : u_anons with _ | ⟨u, _ | _⟩ <;> simp_all [fromRefExternOf, fromRefSigOf]
  rw [hv_arg_llbc, hhv_arg] at htm hshr
  dsimp only [fromRefExternOf, fromRefSigOf, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.toSymbolicTy, List.map, List.zip_cons_cons, List.zip_nil_left] at htm hshr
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
        have hsz_in : v_in_llbc.sizeof = τ.sizeof :=
          hplain_in.sizeof_eq.trans (toSymbolicTy_sizeof_eq τ)
        rw [hvs_in, hv_arg_llbc, hu_in, hhv_arg]
        dsimp only [fromRefExternOf, fromRefSigOf, fromRefPLDeclOf,
          LLBC.FunSig.toHLLCDecl, LLBC.FunSig.toSymbolicStub,
          List.zip_cons_cons, List.zip_nil_left, List.replicate, List.map]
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
        irevert Htoks
        dsimp only [LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok]
        iintro ⟨⟨%a', Hshr_f, #Haddr'⟩, _⟩
        icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr' with %ha_eq
        subst ha_eq
        icases LLBCSharp.IrisWP.shrLoanTokFrac_extract_uniform ℓ_pl F_in v_in_llbc $$ Hshr_f
          with ⟨%q, Hshr_tok, Hrem⟩
        irevert Hshr_tok; unfold LLBC.Iris.shrLoanTok; iintro ⟨%a'', #Haddr'', Hcells⟩
        icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr'' with %ha_eq'
        subst ha_eq'
        irevert Hblocks
        simp only [List.zip_cons_cons, List.zip_nil_left, List.append_nil]
        iintro Hblocks
        iapply _root_.Iris.fupd_wp
        have hsub_body :
            (fromRefHLLCBodyOf τ).substMany [(LLBCSharp.progVar "r", hv_arg)] =
            .letIn "alloc"
              (.magic "shr_ptr_alloc" (.pair .ptr .int)
                (HLLC.Iris.EctxItem.valExprs [.lit (.int ↑τ.sizeof), hv_arg]))
              (.letIn "p" (.fst (.var "alloc"))
                (.letIn "tok" (.snd (.var "alloc"))
                  (.pair (.var "p")
                    (.lam "_" (.magic "shr_ptr_free" .unit
                      [.var "p", .val (.lit (.int ↑τ.sizeof)), .var "tok"]))))) := rfl
        irevert Hwp
        dsimp only [HLLC.Iris.wpM, HLLC.Iris.HasMagicSpecs.mspecs, shrPtrMagicSpecs]
        rw [hsub_body, HLLC.Iris.wpWith_letIn,
          HLLC.Iris.wpWith_magic_hoare_eq (tbl := shrPtrMagicTable (GF := GF))
            (s := shrPtrAllocSpec (GF := GF)) rfl]
        dsimp only [shrPtrAllocSpec]
        iintro Hmagic
        imod Hmagic with ⟨%_, %_, Hpost⟩
        imod (llbcInv_borrowShr_to_rawPtr a.blockId a.offset hsub) $$ Hinv Hanon with Hanon_ptr
        imod (shrTicketTok_alloc (GF := GF) (a, q, v_in_llbc)) with ⟨%tok, Htok₁, Htok₂⟩
        ispecialize Hpost $$ %(.val (.pair (.rawPtr a.blockId a.offset) (.lit (.int ↑tok))))
          [Htok₁ Hcells]
        · iexists a, q, tok, v_in_llbc, hv_arg
          iframe Htok₁ Hcells
          ipureintro
          exact ⟨rfl, by rw [hsz_in], hplain_in.to_ownPlainVal, rfl⟩
        imod Hpost with Hcont
        irevert Hcont
        dsimp only [HLLC.Iris.bindVal]
        rw [show (HLLC.Expr.letIn "p" (.fst (.var "alloc"))
              (.letIn "tok" (.snd (.var "alloc"))
                (.pair (.var "p")
                  (.lam "_" (.magic "shr_ptr_free" .unit
                    [.var "p", .val (.lit (.int ↑τ.sizeof)), .var "tok"]))))).subst
              "alloc" (.pair (.rawPtr a.blockId a.offset) (.lit (.int ↑tok))) =
            .letIn "p" (.fst (.val (.pair (.rawPtr a.blockId a.offset) (.lit (.int ↑tok)))))
              (.letIn "tok" (.snd (.val (.pair (.rawPtr a.blockId a.offset) (.lit (.int ↑tok)))))
                (.pair (.var "p")
                  (.lam "_" (.magic "shr_ptr_free" .unit
                    [.var "p", .val (.lit (.int ↑τ.sizeof)), .var "tok"])))) from rfl,
          HLLC.Iris.wpWith_letIn, HLLC.Iris.wpWith_fst, HLLC.Iris.wpWith_val]
        dsimp only [HLLC.Iris.bindVal]
        rw [HLLC.Iris.fupd_idem_eq, HLLC.Iris.fupd_wpWith,
          show (HLLC.Expr.letIn "tok" (.snd (.val (.pair (.rawPtr a.blockId a.offset) (.lit (.int ↑tok)))))
              (.pair (.var "p")
                (.lam "_" (.magic "shr_ptr_free" .unit
                  [.var "p", .val (.lit (.int ↑τ.sizeof)), .var "tok"])))).subst
              "p" (.rawPtr a.blockId a.offset) =
            .letIn "tok" (.snd (.val (.pair (.rawPtr a.blockId a.offset) (.lit (.int ↑tok)))))
              (.pair (.val (.rawPtr a.blockId a.offset))
                (.lam "_" (.magic "shr_ptr_free" .unit
                  [.val (.rawPtr a.blockId a.offset), .val (.lit (.int ↑τ.sizeof)), .var "tok"]))) from rfl,
          HLLC.Iris.wpWith_letIn, HLLC.Iris.wpWith_snd, HLLC.Iris.wpWith_val]
        dsimp only [HLLC.Iris.bindVal]
        rw [HLLC.Iris.fupd_idem_eq, HLLC.Iris.fupd_wpWith,
          show (HLLC.Expr.pair (.val (.rawPtr a.blockId a.offset))
              (.lam "_" (.magic "shr_ptr_free" .unit
                [.val (.rawPtr a.blockId a.offset), .val (.lit (.int ↑τ.sizeof)), .var "tok"]))).subst
              "tok" (.lit (.int ↑tok)) =
            .pair (.val (.rawPtr a.blockId a.offset))
              (.lam "_" (.magic "shr_ptr_free" .unit
                [.val (.rawPtr a.blockId a.offset), .val (.lit (.int ↑τ.sizeof)), .val (.lit (.int ↑tok))])) from rfl,
          HLLC.Iris.wpWith_pair, HLLC.Iris.wpWith_val, HLLC.Iris.bindVal_val,
          HLLC.Iris.fupd_wpWith, HLLC.Iris.wpWith_lam, HLLC.Iris.bindVal_val,
          HLLC.Iris.fupd_idem_eq]
        iintro Hfupd_Ψ
        imodintro
        iapply (wp_copy_ptr_pl_body (st := st) (E := E) (a := a)
          (Φ := LLBCSharp.IrisWP.funSpecPost E i) hr hret) $$ Hret_sz Hret_sl Hblocks
        iintro !>
        unfold LLBCSharp.IrisWP.funSpecPost
        rw [hi_fd, hv_arg_llbc, hx_shr]
        dsimp [fromRefExternOf, fromRefSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
          LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
        iexists (.rawPtr a.blockId a.offset), u_in, (.rawPtr a.blockId a.offset),
          [fromRefBackValOf τ a.blockId a.offset tok], []
        isplitl []
        · ipureintro
          exact ⟨rfl, rfl, rfl, .plain rfl (.rawPtr a.blockId a.offset _), rfl, .nil⟩
        isplitl []
        · dsimp only [LLBC.Iris.HasValConcretizes]
          ipureintro; rcases a with ⟨bi, off⟩; rfl
        isplitl [Hanon_ptr]; · iexact Hanon_ptr
        isplitl []; · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
        isplitl [Hfupd_Ψ]; · dsimp only [LLBCSharp.mkTupleVal, fromRefBackValOf]; iexact Hfupd_Ψ
        dsimp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt]
        isplitr []
        · rw [show List.flatMap (fun q => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
              ((List.map (fun q => (q.1, LLBCSharp.toSymbolicTy q.2))
                [("r", Ty.ref 0 τ)]).zip [Val.borrowShr ℓ_pl]) = [] from rfl,
            List.map_nil]
          simp only [Bool.not_true, List.filter, beq_self_eq_true, List.map]
          iapply (fromRefBack_concreteAbsInterpG_ty τ _ ℓ_pl a F_in q tok v_in_llbc) $$
            Haddr Htok₂ [Hrem]
          · unfold LLBC.Iris.shrLoanTok; iexact Hrem
        · ipureintro; trivial

/-- Soundness of `fromRefExtern` (at `τ = .int`). -/
theorem fromRef_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E linkedProg (linkedProg.toHLLCProgRaw safeHLLCRaw)
      (shrPtrMagicSpecs (GF := GF)) fromRefExtern :=
  fromRef_externFnBodySound_ty .int rfl hsub

/-- Parametric backward `ConcreteAbsInterpG` (`pureShr = false`) for `asRefBackValOf`:
    evaluates `"shr_ptr_release"` at ticket `tok`, unifies `(a', q', v') = (⟨bi, off⟩, q, v_out)`
    via `shrTicketTok_agree`, and hands `shrPlainCells q ⟨bi, off⟩ v_out` back to `HLLC`. -/
private theorem asRefBack_concreteAbsInterpG_ty {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF]
    (τ : LLBC.Ty) (prog_raw : HLLC.Prog) (ℓ_fresh : LLBC.Loan)
    (bi off : Nat) (q : Qp) (tok : Nat) (v_out : LLBC.Val) :
    ⊢@{IProp GF}
      (ℓ_fresh ↦addr ⟨bi, off⟩) -∗
      shrTicketTok tok (.own (1 : Qp).half) (⟨bi, off⟩, q, v_out) -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ { mspecs := shrPtrMagicSpecs } E prog_raw
        [] [] [(ℓ_fresh, (LLBCSharp.IrisWP.PosFrac.const q).toShrFrac, v_out)] []
        (asRefBackValOf τ bi off tok) Bool.false := by
  letI : HLLC.Iris.HasMagicSpecs GF := { mspecs := shrPtrMagicSpecs }
  iintro #Haddr Htok_keep
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplitl []
  · ipureintro; exact ⟨"_", _, rfl⟩
  isplit
  · iintro %hpure; cases hpure
  iintro %loanHVs %Ψ %hlen_l Hwp _ Hshr_in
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
  dsimp only [HLLC.Iris.wpM, HLLC.Iris.HasMagicSpecs.mspecs, shrPtrMagicSpecs,
    asRefBackValOf, LLBCSharp.mkTupleVal]
  rw [HLLC.Iris.wpWith_app_val]
  dsimp only [HLLC.Expr.subst, HLLC.Expr.substList]
  have hval_e :
      [HLLC.Expr.val (.rawPtr bi off), HLLC.Expr.val (.lit (.int ↑τ.sizeof)),
        HLLC.Expr.val (.lit (.int ↑tok))] =
      HLLC.Iris.EctxItem.valExprs [.rawPtr bi off, .lit (.int ↑τ.sizeof), .lit (.int ↑tok)] := rfl
  rw [hval_e, HLLC.Iris.wpWith_magic_hoare_eq (tbl := shrPtrMagicTable (GF := GF))
    (s := shrPtrReleaseSpec (GF := GF)) rfl]
  dsimp only [shrPtrReleaseSpec]
  iintro Hmagic
  imod Hmagic with ⟨%idx, ⟨⟨%_, %hvs⟩, Htok_in⟩, Hpost⟩
  rcases idx with ⟨a', q', tok', v'⟩
  simp only [List.cons.injEq, HLLC.Val.rawPtr.injEq, HLLC.Val.lit.injEq,
    LLBC.Lit.int.injEq, Int.ofNat_inj, _root_.and_true] at hvs
  rcases hvs with ⟨_, _, rfl⟩
  icases shrTicketTok_agree $$ [Htok_keep Htok_in] with %heq
  · iframe Htok_keep Htok_in
  injection heq with ha_eq hrest
  injection hrest with hq_eq hv_eq
  subst ha_eq; subst hq_eq; subst hv_eq
  ispecialize Hpost $$ %(.val (.lit .unit)) [Hcells]
  · iframe Hcells; ipureintro; exact ⟨rfl, rfl⟩
  imod Hpost with HΨ
  imodintro
  iexists []
  isplitl []; · ipureintro; rfl
  dsimp only [LLBCSharp.mkTupleVal, LLBCSharp.IrisWP.absMutBorrowOutputs,
    LLBCSharp.IrisWP.rawShrTokBag]
  iframe HΨ
  isplit <;> (ipureintro; trivial)

/-- Parametric soundness of `asRefExternOf τ name` against `asRefHLLCBodyOf τ` for **any**
    borrow-free `τ : LLBC.Ty` (`(toSymbolicTy τ).hasBorrows = Bool.false`). -/
theorem asRef_externFnBodySound_ty {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF]
    {lp : LinkedProg} {prog_raw : HLLC.Prog}
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) {name : String}
    (hfind : prog_raw.findFun? name = some ((asRefSigOf τ name).toHLLCDecl (asRefHLLCBodyOf τ)))
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E lp prog_raw
      (shrPtrMagicSpecs (GF := GF)) (asRefExternOf τ name) := by
  refine externFnBodySound_of_hllcBody (body := asRefHLLCBodyOf τ) hfind ?_
  letI : HLLC.Iris.HasMagicSpecs GF := { mspecs := shrPtrMagicSpecs (GF := GF) }
  intro i hi_fn hi_fd u_anons hl_llbc hl_hvs hl_u htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls
    simpa [hi_fd, asRefExternOf, asRefSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases x : i.arg_pls with _ | ⟨v, _ | _⟩ <;> simp_all
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases x : i.arg_llbcs with _ | ⟨v, _ | _⟩ <;> simp_all [asRefExternOf, asRefSigOf]
  obtain ⟨hv_arg, hhv_arg⟩ : ∃ hv, i.arg_hvs = [hv] := by
    rcases x : i.arg_hvs with _ | ⟨hv, _ | _⟩ <;> simp_all [asRefExternOf, asRefSigOf]
  obtain ⟨u_in, hu_in⟩ : ∃ u, u_anons = [u] := by
    rcases x : u_anons with _ | ⟨u, _ | _⟩ <;> simp_all [asRefExternOf, asRefSigOf]
  rw [hv_arg_llbc, hhv_arg] at htm hshr
  dsimp only [asRefExternOf, asRefSigOf, LLBC.FunSig.toSymbolicStub,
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
        dsimp only [asRefExternOf, asRefSigOf, asRefPLDeclOf,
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
            (asRefHLLCBodyOf τ).substMany
              ((List.map Prod.fst
                (List.map (fun q => (LLBCSharp.progVar q.1, LLBCSharp.eraseTySharp q.2))
                  (List.map (fun q => (q.1, LLBCSharp.toSymbolicTy q.2)) [("p", Ty.rawPtr τ)]))).zip
                [.rawPtr bi off]) =
            .letIn "rd"
              (.magic "shr_ptr_read" (.pair (HLLC.eraseTy τ) .int)
                (HLLC.Iris.EctxItem.valExprs [.rawPtr bi off, .lit (.int ↑τ.sizeof)]))
              (.letIn "x" (.fst (.var "rd"))
                (.letIn "tok" (.snd (.var "rd"))
                  (.pair (.var "x")
                    (.lam "_" (.magic "shr_ptr_release" .unit
                      [.val (.rawPtr bi off), .val (.lit (.int ↑τ.sizeof)), .var "tok"]))))) := rfl
        irevert Hwp
        dsimp only [HLLC.Iris.wpM, HLLC.Iris.HasMagicSpecs.mspecs, shrPtrMagicSpecs]
        rw [hsub_body, HLLC.Iris.wpWith_letIn,
          HLLC.Iris.wpWith_magic_hoare_eq (tbl := shrPtrMagicTable (GF := GF))
            (s := shrPtrReadSpec (GF := GF)) rfl]
        dsimp only [shrPtrReadSpec]
        iintro Hmagic
        imod Hmagic with ⟨%idx, ⟨⟨%hret_ty, %hvs, %hpty_h⟩, Hcells⟩, Hpost⟩
        rcases idx with ⟨⟨bi', off'⟩, q, v_out, hv_out, τ₀⟩
        injection hret_ty with hτ₀ _
        subst hτ₀
        simp only [List.cons.injEq, HLLC.Val.rawPtr.injEq, HLLC.Val.lit.injEq,
          LLBC.Lit.int.injEq, Int.ofNat_inj, _root_.and_true] at hvs
        rcases hvs with ⟨⟨rfl, rfl⟩, _⟩
        rw [← eraseTySharp_toSymbolicTy_eq τ] at hpty_h
        have hpty : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_out hv_out :=
          (ownPlainHLLCTy_iff_ownPlainValTy hnb).mp hpty_h
        imod (llbcInv_mint_anon_borrowShr hsub) $$ Hinv Hanon Hcells
          with ⟨%ℓ_fresh, #Haddr_fresh, Hanon_bor, Hloan_fresh⟩
        imod (shrTicketTok_alloc (GF := GF) (⟨bi, off⟩, q, v_out)) with ⟨%tok, Htok₁, Htok₂⟩
        rw [eraseTySharp_toSymbolicTy_eq τ] at hpty_h
        ispecialize Hpost $$ %(.val (.pair hv_out (.lit (.int ↑tok)))) [Htok₁]
        · iexists tok
          iframe Htok₁
          ipureintro; exact ⟨rfl, rfl, hpty_h⟩
        imod Hpost with Hcont
        irevert Hcont
        dsimp only [HLLC.Iris.bindVal]
        rw [show (HLLC.Expr.letIn "x" (.fst (.var "rd"))
              (.letIn "tok" (.snd (.var "rd"))
                (.pair (.var "x")
                  (.lam "_" (.magic "shr_ptr_release" .unit
                    [.val (.rawPtr bi off), .val (.lit (.int ↑τ.sizeof)), .var "tok"]))))).subst
              "rd" (.pair hv_out (.lit (.int ↑tok))) =
            .letIn "x" (.fst (.val (.pair hv_out (.lit (.int ↑tok)))))
              (.letIn "tok" (.snd (.val (.pair hv_out (.lit (.int ↑tok)))))
                (.pair (.var "x")
                  (.lam "_" (.magic "shr_ptr_release" .unit
                    [.val (.rawPtr bi off), .val (.lit (.int ↑τ.sizeof)), .var "tok"])))) from rfl,
          HLLC.Iris.wpWith_letIn, HLLC.Iris.wpWith_fst, HLLC.Iris.wpWith_val]
        dsimp only [HLLC.Iris.bindVal]
        rw [HLLC.Iris.fupd_idem_eq, HLLC.Iris.fupd_wpWith,
          show (HLLC.Expr.letIn "tok" (.snd (.val (.pair hv_out (.lit (.int ↑tok)))))
              (.pair (.var "x")
                (.lam "_" (.magic "shr_ptr_release" .unit
                  [.val (.rawPtr bi off), .val (.lit (.int ↑τ.sizeof)), .var "tok"])))).subst
              "x" hv_out =
            .letIn "tok" (.snd (.val (.pair hv_out (.lit (.int ↑tok)))))
              (.pair (.val hv_out)
                (.lam "_" (.magic "shr_ptr_release" .unit
                  [.val (.rawPtr bi off), .val (.lit (.int ↑τ.sizeof)), .var "tok"]))) from rfl,
          HLLC.Iris.wpWith_letIn, HLLC.Iris.wpWith_snd, HLLC.Iris.wpWith_val]
        dsimp only [HLLC.Iris.bindVal]
        rw [HLLC.Iris.fupd_idem_eq, HLLC.Iris.fupd_wpWith,
          show (HLLC.Expr.pair (.val hv_out)
              (.lam "_" (.magic "shr_ptr_release" .unit
                [.val (.rawPtr bi off), .val (.lit (.int ↑τ.sizeof)), .var "tok"]))).subst
              "tok" (.lit (.int ↑tok)) =
            .pair (.val hv_out)
              (.lam "_" (.magic "shr_ptr_release" .unit
                [.val (.rawPtr bi off), .val (.lit (.int ↑τ.sizeof)), .val (.lit (.int ↑tok))])) from rfl,
          HLLC.Iris.wpWith_pair, HLLC.Iris.wpWith_val, HLLC.Iris.bindVal_val,
          HLLC.Iris.fupd_wpWith, HLLC.Iris.wpWith_lam, HLLC.Iris.bindVal_val,
          HLLC.Iris.fupd_idem_eq]
        iintro Hfupd_Ψ
        imodintro
        iapply (wp_copy_ptr_pl_body (st := st) (E := E) (a := ⟨bi, off⟩)
          (Φ := LLBCSharp.IrisWP.funSpecPost E i) hp hret) $$ Hret_sz Hret_sl Hblocks
        iintro !>
        unfold LLBCSharp.IrisWP.funSpecPost
        rw [hi_fd, hv_arg_llbc, hshr_nil]
        dsimp [asRefExternOf, asRefSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
          LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
        iexists (.borrowShr ℓ_fresh), u_in, hv_out,
          [asRefBackValOf τ bi off tok],
          [(0, ℓ_fresh, LLBCSharp.IrisWP.PosFrac.const q, v_out)]
        isplitl []
        · ipureintro
          refine ⟨rfl, rfl, rfl, .shr hnb, rfl, ?_⟩
          exact .cons ⟨rfl, rfl, hpty, hpty.sizeof_eq⟩ .nil
        isplitl []
        · dsimp only [LLBC.Iris.HasValConcretizes]
          iexists ⟨bi, off⟩
          isplitl []; · ipureintro; rfl
          iexact Haddr_fresh
        isplitl [Hanon_bor]; · iexact Hanon_bor
        isplitl [Hloan_fresh]
        · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok]
          isplitr []
          · iexists ⟨bi, off⟩
            iframe Haddr_fresh
            rw [LLBCSharp.IrisWP.PosFrac.const_toShrFrac]
            iapply (LLBCSharp.IrisWP.shrLoanTokFrac_const_equiv ℓ_fresh q v_out).mpr $$ Hloan_fresh
          · ipureintro; trivial
        isplitl [Hfupd_Ψ]; · dsimp only [LLBCSharp.mkTupleVal, asRefBackValOf]; iexact Hfupd_Ψ
        dsimp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt]
        isplitr []
        · rw [show List.flatMap (fun q => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
              ((List.map (fun q => (q.1, LLBCSharp.toSymbolicTy q.2))
                [("p", Ty.rawPtr τ)]).zip [Val.rawPtr bi off]) = [] from rfl,
            List.map_nil]
          simp only [Bool.not_true, List.filter, beq_self_eq_true, List.map]
          iapply (asRefBack_concreteAbsInterpG_ty τ _ ℓ_fresh bi off q tok v_out) $$
            Haddr_fresh Htok₂
        · ipureintro; trivial

/-- Soundness of `asRefExtern` (at `τ = .int`). -/
theorem asRef_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E linkedProg (linkedProg.toHLLCProgRaw safeHLLCRaw)
      (shrPtrMagicSpecs (GF := GF)) asRefExtern :=
  asRef_externFnBodySound_ty .int rfl rfl hsub

end UnsafeImplMatchesHLLCSpec

/-!
## 3. Manual Borrow-Checking, High-Level `HLLC` WPs & Order Sensitivity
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

theorem wp_shr_ptr_alloc {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF]
    (E : CoPset) (prog : HLLC.Prog) (x : Int) :
    ⊢@{IProp GF} HLLC_WP[prog; shrPtrMagicSpecs]
      (.magic "shr_ptr_alloc" (.pair .ptr .int) [.val (.lit (.int 1)), .val (.lit (.int x))]) @ E
      {{ r, ∃ (a : PL.Addr) (q : Qp) (tok : Nat),
        ⌜r = .val (.pair (.rawPtr a.blockId a.offset) (.lit (.int ↑tok)))⌝ ∗
        shrTicketTok tok (.own (1 : Qp).half) (a, q, .lit (.int x)) ∗
        (a ↦cell{.own q} .lit (.int x)) }} := by
  dsimp only [shrPtrMagicSpecs]
  have hv : [HLLC.Expr.val (.lit (.int 1)), HLLC.Expr.val (.lit (.int x))] =
      EctxItem.valExprs [.lit (.int 1), .lit (.int x)] := rfl
  rw [hv]
  iapply (wpWith_magic_hoare (tbl := shrPtrMagicTable (GF := GF)) (op := "shr_ptr_alloc")
    (retTy := .pair .ptr .int) (s := shrPtrAllocSpec (GF := GF)) rfl
    [.lit (.int 1), .lit (.int x)] ())
  dsimp only [shrPtrAllocSpec]
  isplitl []
  · ipureintro; exact ⟨rfl, .lit (.int x), .lit (.int x), .lit (.int x), rfl⟩
  · iintro %r ⟨%a, %q, %tok, %v_llbc, %hv', ⟨%_, %heq, %hp, %hr⟩, Htok, Hcell⟩
    simp only [List.cons.injEq, and_true] at heq
    rcases heq with ⟨_, rfl⟩
    cases hp
    irevert Hcell
    dsimp only [shrPlainCells, LLBC.Iris.shrValCells, PL.compileLit]
    iintro Hcell
    imodintro
    iexists a, q, tok
    iframe Htok Hcell
    ipureintro; exact hr

theorem wp_shr_ptr_free {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF]
    (E : CoPset) (prog : HLLC.Prog) (a : PL.Addr) (q : Qp) (tok : Nat) (x : Int) :
    ⊢@{IProp GF}
      shrTicketTok tok (.own (1 : Qp).half) (a, q, .lit (.int x)) -∗
      (a ↦cell{.own q} .lit (.int x)) -∗
      HLLC_WP[prog; shrPtrMagicSpecs]
        (.magic "shr_ptr_free" .unit
          [.val (.rawPtr a.blockId a.offset), .val (.lit (.int 1)), .val (.lit (.int ↑tok))]) @ E
        {{ r, ⌜r = .val (.lit .unit)⌝ }} := by
  dsimp only [shrPtrMagicSpecs]
  have hv :
      [HLLC.Expr.val (.rawPtr a.blockId a.offset), HLLC.Expr.val (.lit (.int 1)),
        HLLC.Expr.val (.lit (.int ↑tok))] =
      EctxItem.valExprs [.rawPtr a.blockId a.offset, .lit (.int 1), .lit (.int ↑tok)] := rfl
  rw [hv]
  iintro Htok Hcell
  iapply (wpWith_magic_hoare (tbl := shrPtrMagicTable (GF := GF)) (op := "shr_ptr_free")
    (retTy := .unit) (s := shrPtrFreeSpec (GF := GF)) rfl
    [.rawPtr a.blockId a.offset, .lit (.int 1), .lit (.int ↑tok)]
    (a, q, tok, .lit (.int x)))
  dsimp only [shrPtrFreeSpec, shrPlainCells, LLBC.Iris.shrValCells, PL.compileLit]
  isplitl [Htok Hcell]
  · iframe Htok Hcell; ipureintro; exact ⟨rfl, rfl⟩
  · iintro %r ⟨%_, %hr⟩; imodintro; ipureintro; exact hr

theorem wp_shr_ptr_read {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF]
    (E : CoPset) (prog : HLLC.Prog) (a : PL.Addr) (q : Qp) (x : Int) :
    ⊢@{IProp GF}
      (a ↦cell{.own q} .lit (.int x)) -∗
      HLLC_WP[prog; shrPtrMagicSpecs]
        (.magic "shr_ptr_read" (.pair .int .int)
          [.val (.rawPtr a.blockId a.offset), .val (.lit (.int 1))]) @ E
        {{ r, ∃ tok : Nat,
          ⌜r = .val (.pair (.lit (.int x)) (.lit (.int ↑tok)))⌝ ∗
          shrTicketTok tok (.own (1 : Qp).half) (a, q, .lit (.int x)) }} := by
  dsimp only [shrPtrMagicSpecs]
  have hv : [HLLC.Expr.val (.rawPtr a.blockId a.offset), HLLC.Expr.val (.lit (.int 1))] =
      EctxItem.valExprs [.rawPtr a.blockId a.offset, .lit (.int 1)] := rfl
  rw [hv]
  iintro Hcell
  iapply (wpWith_magic_hoare (tbl := shrPtrMagicTable (GF := GF)) (op := "shr_ptr_read")
    (retTy := .pair .int .int) (s := shrPtrReadSpec (GF := GF)) rfl
    [.rawPtr a.blockId a.offset, .lit (.int 1)]
    (a, q, .lit (.int x), .lit (.int x), .int))
  dsimp only [shrPtrReadSpec, shrPlainCells, LLBC.Iris.shrValCells, PL.compileLit]
  isplitl [Hcell]
  · iframe Hcell; ipureintro; exact ⟨rfl, rfl, rfl, .int x⟩
  · iintro %r ⟨%tok, ⟨%_, %hr, _⟩, Htok⟩
    imodintro; iexists tok; iframe Htok; ipureintro; exact hr

theorem wp_shr_ptr_release {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF]
    (E : CoPset) (prog : HLLC.Prog) (a : PL.Addr) (q : Qp) (tok : Nat) (x : Int) :
    ⊢@{IProp GF}
      shrTicketTok tok (.own (1 : Qp).half) (a, q, .lit (.int x)) -∗
      HLLC_WP[prog; shrPtrMagicSpecs]
        (.magic "shr_ptr_release" .unit
          [.val (.rawPtr a.blockId a.offset), .val (.lit (.int 1)), .val (.lit (.int ↑tok))]) @ E
        {{ r, ⌜r = .val (.lit .unit)⌝ ∗ (a ↦cell{.own q} .lit (.int x)) }} := by
  dsimp only [shrPtrMagicSpecs]
  have hv :
      [HLLC.Expr.val (.rawPtr a.blockId a.offset), HLLC.Expr.val (.lit (.int 1)),
        HLLC.Expr.val (.lit (.int ↑tok))] =
      EctxItem.valExprs [.rawPtr a.blockId a.offset, .lit (.int 1), .lit (.int ↑tok)] := rfl
  rw [hv]
  iintro Htok
  iapply (wpWith_magic_hoare (tbl := shrPtrMagicTable (GF := GF)) (op := "shr_ptr_release")
    (retTy := .unit) (s := shrPtrReleaseSpec (GF := GF)) rfl
    [.rawPtr a.blockId a.offset, .lit (.int 1), .lit (.int ↑tok)]
    (a, q, tok, .lit (.int x)))
  dsimp only [shrPtrReleaseSpec, shrPlainCells, LLBC.Iris.shrValCells, PL.compileLit]
  isplitl [Htok]
  · iframe Htok; ipureintro; exact ⟨rfl, rfl⟩
  · iintro %r ⟨⟨%_, %hr⟩, Hcell⟩
    imodintro; iframe Hcell; ipureintro; exact hr

/-- **Ghost-state-free high-level `HLLC` spec for `from_ref`**:
    yields an untyped raw pointer `.rawPtr a.blockId a.offset`, a positive fractional `PL`
    points-to `a ↦cell{.own q} .lit (.int x)`, and a linear backward wand consuming
    `a ↦cell{.own q} .lit (.int x)` to execute `back ()` when `'0` ends. -/
theorem wp_from_ref {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF]
    (E : CoPset) (x : Int) :
    ⊢@{IProp GF} HLLC_WP[prog_hllc; shrPtrMagicSpecs]
      (.call "from_ref" [.val (.lit (.int x))]) @ E
      {{ r, ∃ (a : PL.Addr) (q : Qp) (back : HLLC.Val),
        ⌜r = .val (.pair (.rawPtr a.blockId a.offset) back)⌝ ∗
        (a ↦cell{.own q} .lit (.int x)) ∗
        ((a ↦cell{.own q} .lit (.int x)) -∗
          HLLC_WP[prog_hllc; shrPtrMagicSpecs] (.app (.val back) (.val (.lit .unit))) @ E
            {{ r', ⌜r' = .val (.lit .unit)⌝ }}) }} := by
  wp_call
  wp_apply (wp_shr_ptr_alloc E prog_hllc x)
  iintro %v ⟨%a, %q, %tok, %hr, Htok, Hcell⟩
  cases hr
  wp_pures
  imodintro
  iexists a, q, _
  iframe Hcell
  isplitl []; · ipureintro; rfl
  iintro Hcell'
  wp_pures
  iapply (wp_shr_ptr_free E prog_hllc a q tok x) $$ Htok Hcell'

/-- **Ghost-state-free high-level `HLLC` spec for `as_ref`**:
    borrows any positive fraction `q : Qp` of `a ↦cell{.own q} .lit (.int x)` and yields `(x, back)`
    together with the linear backward `WP` for `back ()` that restores `a ↦cell{.own q} .lit (.int x)`. -/
theorem wp_as_ref {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF]
    (E : CoPset) (a : PL.Addr) (q : Qp) (x : Int) :
    ⊢@{IProp GF}
      (a ↦cell{.own q} .lit (.int x)) -∗
      HLLC_WP[prog_hllc; shrPtrMagicSpecs]
        (.call "as_ref" [.val (.rawPtr a.blockId a.offset)]) @ E
        {{ r, ∃ back : HLLC.Val,
          ⌜r = .val (.pair (.lit (.int x)) back)⌝ ∗
          HLLC_WP[prog_hllc; shrPtrMagicSpecs] (.app (.val back) (.val (.lit .unit))) @ E
            {{ r', ⌜r' = .val (.lit .unit)⌝ ∗ (a ↦cell{.own q} .lit (.int x)) }} }} := by
  iintro Hcell
  wp_call
  rw [wpWith_letIn]
  ihave Hrd := (wp_shr_ptr_read E prog_hllc a q x) $$ Hcell
  iapply wpWith_wand $$ [] Hrd
  iintro %r ⟨%tok, %hr, Htok⟩
  subst hr
  dsimp only [bindVal]
  wp_pures
  imodintro
  iexists _
  isplitl []; · ipureintro; rfl
  wp_pures
  iapply (wp_shr_ptr_release E prog_hllc a q tok x) $$ Htok

/-- High-level `HLLC` verification of `main`:
    1. Obtains `a ↦cell{.own q} .lit (.int 21)` from `from_ref(&x)`,
    2. Splits `q = q.half + q.half` across **two concurrently live** `as_ref(p)` calls (`r1` and `r2`),
    3. Evaluates `sum = *r1 + *r2 = 42` while both borrows remain active,
    4. Runs `back_as1 ()` and `back_as2 ()` to recombine `q.half + q.half = q`,
    5. Runs `back_from ()` to end `'0`, mutates `x = 42 + 1 = 43`, and verifies `assert!(x == 43)`. -/
theorem wp_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc; shrPtrMagicSpecs] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_apply (wp_from_ref ⊤ 21)
  iintro %v_fr ⟨%a, %q, %back_from, %hr_from, Hcell, Hback_from⟩
  cases hr_from
  wp_pures
  icases Hcell with ⟨Hcell₁, Hcell₂⟩
  rw [wpWith_letIn]
  ihave Has1 := (wp_as_ref ⊤ a q.half 21) $$ [Hcell₁]
  · iexact Hcell₁
  iapply wpWith_wand' $$ [Has1]
  · iexact Has1
  iintro %r_as1 ⟨%back_as1, %hr_as1, Hback_as1⟩
  subst hr_as1
  dsimp only [bindVal]
  wp_pures
  rw [wpWith_letIn]
  ihave Has2 := (wp_as_ref ⊤ a q.half 21) $$ [Hcell₂]
  · iexact Hcell₂
  iapply wpWith_wand' $$ [Has2]
  · iexact Has2
  iintro %r_as2 ⟨%back_as2, %hr_as2, Hback_as2⟩
  subst hr_as2
  dsimp only [bindVal]
  wp_pures
  rw [wpWith_letIn]
  iapply wpWith_wand' $$ [Hback_as1]
  · iexact Hback_as1
  iintro %v_u1 ⟨%hu1, Hcell₁⟩
  subst hu1
  dsimp only [bindVal]
  wp_simp
  rw [wpWith_letIn]
  iapply wpWith_wand' $$ [Hback_as2]
  · iexact Hback_as2
  iintro %v_u2 ⟨%hu2, Hcell₂⟩
  subst hu2
  dsimp only [bindVal]
  wp_simp
  ihave Hcell_full : (a ↦cell{.own q} .lit (.int 21)) $$ [Hcell₁ Hcell₂]
  · isplitl [Hcell₁]
    · iexact Hcell₁
    · iexact Hcell₂
  ihave Hbf := Hback_from $$ [Hcell_full]
  · iexact Hcell_full
  rw [wpWith_letIn]
  iapply wpWith_wand' $$ [Hbf]
  · iexact Hbf
  iintro %r_bf %hr_bf
  subst hr_bf
  dsimp only [bindVal]
  wp_pures

/-- Order sensitivity (soundness in `ShrPtrS`): ending `from_ref`'s region abstraction
    (`fromRefBackVal bi off tok ()`) without returning the borrowed `PL` cell & ticket is
    unprovable in `HLLC.Iris.wpWith shrPtrMagicSpecs`. -/
theorem premature_fromRefBack_not_provable (bi off tok : Nat) :
    ¬ (∀ [LLBC.Iris.LLBCGS .hasLC ShrPtrS],
      ⊢@{IProp ShrPtrS}
        HLLC_WP[prog_hllc; shrPtrMagicSpecs]
          (.app (.val (fromRefBackVal bi off tok)) (.val (.lit .unit)))
          {{ _r, ⌜True⌝ }}) := by
  intro H
  have Hfalse : ⊢@{IProp ShrPtrS} False := by
    refine _root_.Iris.fupd_soundness .hasLC 0 (E1 := ⊤) (E2 := ⊤) fun instInv => ?_
    letI := instInv
    iintro _
    let Hauth_alloc := ghost_map_alloc_empty (GF := ShrPtrS)
      (K := Nat) (V := ShrTicketEntry) (H := ShrTicketMapF)
    imod Hauth_alloc with ⟨%γdummy, _⟩
    let instLLBC : LLBC.Iris.LLBCGS .hasLC ShrPtrS :=
      { toLLBCGpreS := inferInstance
        invGS := instInv
        fnName := γdummy
        sizeName := γdummy
        cellName := γdummy
        locName := γdummy
        addrName := γdummy }
    letI := instLLBC
    imod ghost_map_alloc_empty (GF := ShrPtrS)
      (K := PL.Addr) (V := PL.Cell) (H := PL.Iris.AddrMapF) with ⟨%γcell, Hcell_auth⟩
    imod ghost_map_alloc_empty (GF := ShrPtrS)
      (K := LLBC.Loan) (V := PL.Addr) (H := LLBC.Iris.LoanMapF) with ⟨%γaddr, Haddr_auth⟩
    let instLLBC' : LLBC.Iris.LLBCGS .hasLC ShrPtrS :=
      { toLLBCGpreS := inferInstance
        invGS := instInv
        fnName := γcell
        sizeName := γcell
        cellName := γcell
        locName := γcell
        addrName := γaddr }
    letI := instLLBC'
    have H' : ⊢@{IProp ShrPtrS}
        wpWith shrPtrMagicSpecs ⊤ prog_hllc
          (.app (.val (fromRefBackVal bi off tok)) (.val (.lit .unit)))
          (fun _ => iprop(⌜True⌝)) := @H instLLBC'
    dsimp only [fromRefBackVal, fromRefBackValOf, LLBC.Ty.sizeof, shrPtrMagicSpecs] at H'
    have hv :
        [HLLC.Expr.val (.rawPtr bi off), HLLC.Expr.val (.lit (.int (1 : Nat))),
          HLLC.Expr.val (.lit (.int ↑tok))] =
        EctxItem.valExprs [.rawPtr bi off, .lit (.int (1 : Nat)), .lit (.int ↑tok)] := rfl
    rw [wpWith_app_val] at H'
    dsimp only [HLLC.Expr.subst, HLLC.Expr.substList] at H'
    rw [hv, wpWith_magic_hoare_eq (tbl := shrPtrMagicTable (GF := ShrPtrS))
      (s := shrPtrFreeSpec (GF := ShrPtrS)) rfl] at H'
    dsimp only [shrPtrFreeSpec] at H'
    imod H' with ⟨%idx, ⟨⟨%_, %hvs⟩, _, Hcells⟩, _⟩
    rcases idx with ⟨a, q, tok', v_llbc⟩
    simp only [List.cons.injEq, HLLC.Val.lit.injEq, LLBC.Lit.int.injEq, Int.ofNat_inj] at hvs
    have hsz1 : v_llbc.sizeof = 1 := hvs.2.1.symm
    cases v_llbc with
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

Links the verified pieces into a closed Iris `.NotStuck` adequacy theorem for `main`:
1. `prog_well_typed`: `fromRefHLLCBody`, `asRefHLLCBody`, and `mainHLLCRaw` are well-typed in `HLLC`.
2. `shrPtrMagicSpecs_simCompatible` & `shrPtr_magicRetValid`: all four `.magic` primitives take
   first-order arguments and produce first-order values, so `HLLC.simplifyProg` preserves
   `wpWith shrPtrMagicSpecs` unconditionally.
3. `main_adequate`: combines `safe_borrowChecksHLLC`, `fromRef_externFnBodySound`,
   `asRef_externFnBodySound`, and `wp_main` via `pl_adequate_unit_of_linkedProg_wp_gen` at `GF := ShrPtrS`.
-/

section Adequacy

local instance instInvGS_of_LLBCGS_adeq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] : InvGS_gen hlc GF :=
  PL.Iris.PLGS.invGS

private theorem fromRefHLLCBody_hasType (prog : HLLC.Prog) :
    HLLC.HasType prog (fromRefSig.toHLLCDecl fromRefHLLCBody).params
      fromRefHLLCBody (fromRefSig.toHLLCDecl fromRefHLLCBody).retTy :=
  .letIn
    (.magic (.cons (.val (.litInt 1)) (.cons (τ := .int) (.var rfl) .nil)))
    (.letIn
      (.fst (.var rfl))
      (.letIn
        (.snd (.var rfl))
        (.pair (.var rfl)
          (.lam (.magic (.cons (τ := .ptr) (.var rfl)
            (.cons (.val (.litInt 1)) (.cons (τ := .int) (.var rfl) .nil))))))))

private theorem asRefHLLCBody_hasType (prog : HLLC.Prog) :
    HLLC.HasType prog (asRefSig.toHLLCDecl asRefHLLCBody).params
      asRefHLLCBody (asRefSig.toHLLCDecl asRefHLLCBody).retTy :=
  .letIn
    (.magic (.cons (τ := .ptr) (.var rfl) (.cons (.val (.litInt 1)) .nil)))
    (.letIn
      (.fst (.var rfl))
      (.letIn
        (.snd (.var rfl))
        (.pair (.var rfl)
          (.lam (.magic (.cons (τ := .ptr) (.var rfl)
            (.cons (.val (.litInt 1)) (.cons (τ := .int) (.var rfl) .nil))))))))

private theorem externBodies_wellTyped (prog : HLLC.Prog) :
    ∀ ef ∈ linkedProg.externFuns, ∀ body, ef.hllcBody? = some body →
      HLLC.HasType prog (ef.sig.toHLLCDecl body).params body (ef.sig.toHLLCDecl body).retTy := by
  intro ef hmem body hb
  simp only [linkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
  rcases hmem with rfl | rfl
  · simp only [fromRefExtern, fromRefExternOf, Option.some.injEq] at hb
    subst hb; exact fromRefHLLCBody_hasType prog
  · simp only [asRefExtern, asRefExternOf, Option.some.injEq] at hb
    subst hb; exact asRefHLLCBody_hasType prog

theorem linkedProg_wellTyped : HLLC.ProgWellTyped (linkedProg.toHLLCProgRaw safeHLLCRaw) :=
  linkedProg_progWellTyped linkedProg safeHLLCRaw (by decide) safe_borrowChecksHLLC
    (fun ef hmem => by
      simp only [linkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
      rcases hmem with rfl | rfl <;> decide)
    (externBodies_wellTyped _)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  HLLC.simplifyProg_wellTyped linkedProg_wellTyped

/-- Return-type predicate for `shrPtrMagicTable` used in `ofHoareTable_simCompatible_firstOrder`. -/
def shrPtrValidRet : HLLC.MagicName → HLLC.Ty → Prop
  | "shr_ptr_alloc",   τ               => τ = .pair .ptr .int
  | "shr_ptr_free",    τ               => τ = .unit
  | "shr_ptr_read",    .pair τ₀ .int   => τ₀.isFirstOrder = Bool.true
  | "shr_ptr_release", τ               => τ = .unit
  | _,                 _               => False

/-- First-order simplifier compatibility of `shrPtrMagicSpecs` across all first-order types. -/
def shrPtrMagicSpecs_simCompatible {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ShrPtrGpreS hlc GF] (prog₁ : HLLC.Prog) :
    HLLC.Iris.MagicSpecs.SimCompatible prog₁ (shrPtrMagicSpecs (GF := GF)) := by
  refine HLLC.Iris.MagicSpecs.ofHoareTable_simCompatible_firstOrder
    prog₁ (shrPtrMagicTable (GF := GF)) shrPtrValidRet ?_ ?_
  · intro op s htbl idx τ_ret vs _
    by_cases h1 : op = "shr_ptr_alloc"
    · subst h1
      dsimp only [shrPtrMagicTable] at htbl; injection htbl with h; subst h
      dsimp only [shrPtrAllocSpec]
      iintro ⟨%hret, %v_llbc, %hv, %hp, %hvs⟩; subst hvs
      have hfo := ownPlainVal_isFirstOrder hp
      isplitl []; · ipureintro; simp [HLLC.Val.isFirstOrder, hfo]
      ipureintro; exact ⟨hret, v_llbc, hv, hp, rfl⟩
    · by_cases h2 : op = "shr_ptr_free"
      · subst h2
        dsimp only [shrPtrMagicTable] at htbl; injection htbl with h; subst h
        dsimp only [shrPtrFreeSpec]
        iintro ⟨⟨%hret, %hvs⟩, Htok, Hcells⟩; subst hvs
        iframe Htok Hcells
        isplitl []; · ipureintro; simp [HLLC.Val.isFirstOrder]
        ipureintro; exact ⟨hret, rfl⟩
      · by_cases h3 : op = "shr_ptr_read"
        · subst h3
          dsimp only [shrPtrMagicTable] at htbl; injection htbl with h; subst h
          dsimp only [shrPtrReadSpec]
          iintro ⟨⟨%hret, %hvs, %hpty⟩, Hcells⟩; subst hvs
          iframe Hcells
          isplitl []; · ipureintro; simp [HLLC.Val.isFirstOrder]
          ipureintro; exact ⟨hret, rfl, hpty⟩
        · by_cases h4 : op = "shr_ptr_release"
          · subst h4
            dsimp only [shrPtrMagicTable] at htbl; injection htbl with h; subst h
            dsimp only [shrPtrReleaseSpec]
            iintro ⟨⟨%hret, %hvs⟩, Htok⟩; subst hvs
            iframe Htok
            isplitl []; · ipureintro; simp [HLLC.Val.isFirstOrder]
            ipureintro; exact ⟨hret, rfl⟩
          · have hnone : shrPtrMagicTable (GF := GF) op = none := by
              unfold shrPtrMagicTable; split <;> first | contradiction | rfl
            rw [hnone] at htbl; cases htbl
  · intro op s htbl idx τ_ret vs r hret
    by_cases h1 : op = "shr_ptr_alloc"
    · subst h1
      dsimp only [shrPtrMagicTable] at htbl; injection htbl with h; subst h
      dsimp only [shrPtrValidRet] at hret; subst hret
      dsimp only [shrPtrAllocSpec]
      iintro ⟨%a, %q, %tok, %v_llbc, %hv, ⟨%_, %hvs, %hp, %hr⟩, Htok, Hcells⟩; subst hr
      isplitl []
      · ipureintro; exact ⟨.pair (.rawPtr a.blockId a.offset) (.litInt ↑tok), rfl⟩
      · iexists a, q, tok, v_llbc, hv
        iframe Htok Hcells; ipureintro; exact ⟨rfl, hvs, hp, rfl⟩
    · by_cases h2 : op = "shr_ptr_free"
      · subst h2
        dsimp only [shrPtrMagicTable] at htbl; injection htbl with h; subst h
        dsimp only [shrPtrValidRet] at hret; subst hret
        dsimp only [shrPtrFreeSpec]
        iintro ⟨%_, %hr⟩; subst hr
        isplit <;> ipureintro
        · exact ⟨.litUnit, rfl⟩
        · exact ⟨rfl, rfl⟩
      · by_cases h3 : op = "shr_ptr_read"
        · subst h3
          dsimp only [shrPtrMagicTable] at htbl; injection htbl with h; subst h
          dsimp only [shrPtrReadSpec]
          iintro ⟨%tok, ⟨%hret_eq, %hr, %hpty⟩, Htok⟩; subst hret_eq; subst hr
          dsimp only [shrPtrValidRet] at hret
          have hty := ownPlainHLLCTy_valHasType prog₁ hpty
          isplitl []
          · ipureintro
            exact ⟨.pair hty (.litInt ↑tok), by simp [HLLC.Val.isFirstOrder, hty.isFirstOrder hret]⟩
          · iexists tok; iframe Htok; ipureintro; exact ⟨rfl, rfl, hpty⟩
        · by_cases h4 : op = "shr_ptr_release"
          · subst h4
            dsimp only [shrPtrMagicTable] at htbl; injection htbl with h; subst h
            dsimp only [shrPtrValidRet] at hret; subst hret
            dsimp only [shrPtrReleaseSpec]
            iintro ⟨⟨%_, %hr⟩, Hcells⟩; subst hr
            isplitl []
            · ipureintro; exact ⟨.litUnit, rfl⟩
            · iframe Hcells; ipureintro; exact ⟨rfl, rfl⟩
          · have hnone : shrPtrMagicTable (GF := GF) op = none := by
              unfold shrPtrMagicTable; split <;> first | contradiction | rfl
            rw [hnone] at htbl; cases htbl

theorem shrPtr_magicRetValid :
    HLLC.Prog.MagicRetValid shrPtrValidRet (linkedProg.toHLLCProgRaw safeHLLCRaw) :=
  linkedProg_magicRetValid_of_noMagic
    (fun fd hmem => by
      simp only [safeHLLCRaw, List.mem_singleton] at hmem
      subst hmem; kernel_rfl)
    (fun ef hmem => by
      simp only [linkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
      rcases hmem with rfl | rfl <;> trivial)

/-- Closed Iris `.NotStuck` adequacy for `main`: combines manual `BorrowChecksHLLC` (`mainManualReorg`),
    `fromRef_externFnBodySound`, `asRef_externFnBodySound`, `shrPtrMagicSpecs_simCompatible`, and
    `wp_main` via `pl_adequate_unit_of_linkedProg_wp_gen` at `GF := ShrPtrS`. -/
theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_unit_of_linkedProg_wp_gen (GF := ShrPtrS)
    (lp := linkedProg) (safeHLLCRaw := safeHLLCRaw) (prog_hllc := prog_hllc)
    (sig := mainDecl.sig)
    (by decide)
    (fun ef hef => by
      simp only [linkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
      rcases hef with rfl | rfl
      · exact fromRef_wellFormed
      · exact asRef_wellFormed)
    safe_borrowChecksHLLC
    (.inr rfl)
    rfl rfl rfl
    (fun [LLBC.Iris.LLBCGS .hasLC ShrPtrS] => ?_)
    (externBodies_wellTyped _)
  iintro _
  imodintro
  iexists (shrPtrMagicSpecs (GF := ShrPtrS)),
    (shrPtrMagicSpecs_simCompatible (GF := ShrPtrS) _)
  isplitl []
  · ipureintro
    refine ⟨fun ef hef => ?_, shrPtr_magicRetValid⟩
    simp only [linkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
    rcases hef with rfl | rfl
    · exact fromRef_externFnBodySound CoPset.subseteq_top
    · exact asRef_externFnBodySound CoPset.subseteq_top
  · dsimp only [mainDecl, LLBC.FunDecl.sig]
    iapply wp_main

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
  IO.println s!"Translated HLLC:\n{HLLC.Prog.toStr prog_hllc}\n"
  IO.println s!"Linked PL:\n{PL.Prog.toStr linkedProg.toPLProg}\n"

end LeanDev.LLBC.UnsafeRawPtrAsRefFromRef
