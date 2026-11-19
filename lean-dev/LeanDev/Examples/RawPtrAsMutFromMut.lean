import LeanDev.Examples.Utils
import LeanDev.LinkedProg

namespace LeanDev.LLBC.RawPtrAsMutFromMut

open LeanDev.LLBC Ergonomics
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

/-!
# Case Study: Raw Mutable Pointers (`from_mut` + `as_mut`) with Manual Region-Abstraction Ordering

Verifies unsafe Rust-style raw-pointer conversions `from_mut<'0>(&'0 mut int) -> *mut int` and
`as_mut<'0>(*mut int) -> &'0 mut int` linked against a safe `LLBC` client (`main`) that converts
`&mut x` into a `Copy` raw pointer `p : *mut int`, mutably re-aliases `p` twice sequentially via
`as_mut(copy p)`, and asserts `x == 42`, down to a closed Iris `.NotStuck` adequacy theorem
(`main_adequate`):

- **Composable `.magic` specifications over `PL.Iris` points-to (`a ↦cell .lit (.int v)`)**:
  - `"ptr_alloc"` (`from_mut` forward): allocates backing address `a` with spatial ownership
    `a ↦cell .lit (.int x)` and returns `.rawPtr a.blockId a.offset`.
  - `"ptr_read"` (`as_mut` forward **and** `from_mut` backward): consumes `a ↦cell .lit (.int x)`
    and returns `.lit (.int x)` (transferring cell ownership into `LLBCInv` for `as_mut`'s fresh
    borrow or back into `LLBCInv` when `from_mut`'s borrow ends).
  - `"ptr_write"` (`as_mut` backward): returns `.lit .unit` together with `a ↦cell .lit (.int y)`
    when `as_mut`'s mutable borrow ends with updated value `y`.
- **Manual `BorrowChecksHLLC` derivation (`mainManualReorg` & `safe_borrowChecksHLLC`)**:
  Because `*mut int` carries no lifetime, `A_from_mut` holds zero active loans in `Ω`, so lifetime-only
  heuristics keep `A_as_mut` borrows alive across subsequent `as_mut(copy p)` calls and end `A_from_mut`
  prematurely before `A_as_mut`. Our explicit `ReorgStep` schedule ends each `A_as_mut` (`ptr_write`)
  before the next `ptr_read` and before `A_from_mut` (`ptr_read`), aligning borrow termination with
  linear `a ↦cell _` ownership in `HLLC`.

### File Organization
- **Definitions**: External `from_mut` / `as_mut` signatures & `PL` bodies, `HoareMagicSpec` table
  (`rawPtrMagicSpecs`), composable `HLLC` bodies (`fromMutHLLCBody`, `asMutHLLCBody`), safe client
  (`mainDecl`), and manual `BorrowChecksHLLC` translation (`mainHLLCRaw`, `prog_hllc`).
- **1. Ghost Updates**: `LLBCInv` view shifts extracting `a ↦cell .lit (.int x)` from `.borrowMut`,
  allocating fresh anonymous `.borrowMut` outputs, and minting fresh loans via `llbcInv_mint_loanAddr`.
- **2. Unsafe `PL` Implementations Match `HLLC` Specs**: `PL.Iris` pointer-copy WP, backward
  `ConcreteAbsInterpG` proofs, and `ExternFnBodySound` for both `from_mut` and `as_mut`.
- **3. Manual Borrow-Checking & High-Level `HLLC` WPs**: `safe_borrowChecksHLLC`, composable specs
  `wp_from_mut` & `wp_as_mut`, `wp_main`, and order-sensitivity (`premature_fromMutBack_not_provable`).
- **4. Connecting to Adequacy**: `HLLC` typing, `MagicSpecs` simplifier compatibility, and closed
  `.NotStuck` adequacy (`main_adequate`) via `pl_adequate_unit_of_linkedProg_wp_gen`.
-/

/-! ## Program & Specification Definitions -/

section Definitions

/-- External `LLBC` signature: `fn from_mut<'0>(r : &'0 mut int) -> *mut int`. -/
def fromMutSig : LLBC.FunSig :=
  { name := "from_mut"
    regions := [0]
    params := [("r", .refMut 0 .int)]
    retTy := .rawPtr .int }

/-- `PL` implementation of `from_mut`: 1-word pointer copy (`ret := copy r; return`). -/
abbrev fromMutPLDecl : PL.FunDecl :=
  { name := "from_mut"
    params := ["r"]
    locals := []
    retVar := "ret"
    retSz := 1
    body := .seq (.assign (.var "ret") (.op (.copy (.var "r") 1))) .ret }

/-- External `LLBC` signature: `fn as_mut<'0>(p : *mut int) -> &'0 mut int`. -/
def asMutSig : LLBC.FunSig :=
  { name := "as_mut"
    regions := [0]
    params := [("p", .rawPtr .int)]
    retTy := .refMut 0 .int }

/-- `PL` implementation of `as_mut`: 1-word pointer copy (`ret := copy p; return`). -/
abbrev asMutPLDecl : PL.FunDecl :=
  { name := "as_mut"
    params := ["p"]
    locals := []
    retVar := "ret"
    retSz := 1
    body := .seq (.assign (.var "ret") (.op (.copy (.var "p") 1))) .ret }

/-- Backward closure value produced by `from_mut` at physical address `⟨bi, off⟩`:
    `λ _ => magic! ptr_read(ptr(bi, off))`. -/
def fromMutBackVal (bi off : Nat) : HLLC.Val :=
  .lam "_" (.magic "ptr_read" .int [.val (.rawPtr bi off)])

/-- `HLLC` body of `from_mut`: `let p = magic! ptr_alloc(v_r) in (p, λ _ => magic! ptr_read(p))`. -/
def fromMutHLLCBody : HLLC.Expr :=
  .letIn "p" (.magic "ptr_alloc" (.rawPtr .int) [.var (LLBCSharp.progVar "r")])
    (.pair (.var "p") (.lam "_" (.magic "ptr_read" .int [.var "p"])))

/-- Backward closure value produced by `as_mut` on raw pointer `ptr(bi, off)`:
    `λ y => magic! ptr_write(ptr(bi, off), y)`. -/
def asMutBackVal (bi off : Nat) : HLLC.Val :=
  .lam "y" (.magic "ptr_write" .unit [.val (.rawPtr bi off), .var "y"])

/-- `HLLC` body of `as_mut`: `let x = magic! ptr_read(v_p) in (x, λ y => magic! ptr_write(v_p, y))`. -/
def asMutHLLCBody : HLLC.Expr :=
  .letIn "x" (.magic "ptr_read" .int [.var (LLBCSharp.progVar "p")])
    (.pair (.var "x") (.lam "y" (.magic "ptr_write" .unit [.var (LLBCSharp.progVar "p"), .var "y"])))

def fromMutExtern : ExternFun :=
  { sig := fromMutSig
    hllcBody? := some fromMutHLLCBody
    plDecl := fromMutPLDecl }

def asMutExtern : ExternFun :=
  { sig := asMutSig
    hllcBody? := some asMutHLLCBody
    plDecl := asMutPLDecl }

/-- `"ptr_alloc"` Hoare specification: takes `[.lit (.int x)]` and yields a backing `PL` address `a`
    together with full points-to ownership `a ↦cell .lit (.int x)` and `.rawPtr a.blockId a.offset`. -/
def ptrAllocSpec {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF] :
    HLLC.Iris.HoareMagicSpec GF where
  Idx := Unit
  Pre _ vs := iprop(⌜∃ x : Int, vs = [.lit (.int x)]⌝)
  Post _ vs r := iprop(∃ (a : PL.Addr) (x : Int),
    ⌜vs = [.lit (.int x)] ∧ r = .val (.rawPtr a.blockId a.offset)⌝ ∗ (a ↦cell .lit (.int x)))

/-- `"ptr_read"` Hoare specification: consumes `a ↦cell .lit (.int x)` for `ptr(a.blockId, a.offset)`
    and returns `.lit (.int x)`. -/
def ptrReadSpec {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF] :
    HLLC.Iris.HoareMagicSpec GF where
  Idx := PL.Addr × Int
  Pre ax vs := iprop(⌜vs = [.rawPtr ax.1.blockId ax.1.offset]⌝ ∗ (ax.1 ↦cell .lit (.int ax.2)))
  Post ax _ r := iprop(⌜r = .val (.lit (.int ax.2))⌝)

/-- `"ptr_write"` Hoare specification: restores `a ↦cell .lit (.int y)` for
    `[ptr(a.blockId, a.offset), .lit (.int y)]` and returns `.lit .unit`. -/
def ptrWriteSpec {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF] :
    HLLC.Iris.HoareMagicSpec GF where
  Idx := PL.Addr × Int
  Pre ay vs := iprop(⌜vs = [.rawPtr ay.1.blockId ay.1.offset, .lit (.int ay.2)]⌝)
  Post ay _ r := iprop(⌜r = .val (.lit .unit)⌝ ∗ (ay.1 ↦cell .lit (.int ay.2)))

/-- Lookup table for the three raw-pointer `.magic` primitives. -/
def rawPtrMagicTable {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF] :
    HLLC.MagicName → Option (HLLC.Iris.HoareMagicSpec GF)
  | "ptr_alloc" => some ptrAllocSpec
  | "ptr_read"  => some ptrReadSpec
  | "ptr_write" => some ptrWriteSpec
  | _           => none

/-- `MagicSpecs` instance induced by `rawPtrMagicTable` (using `PLGS.invGS` for `InvGS_gen`). -/
def rawPtrMagicSpecs {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF] :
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
       decide (∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions) then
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
      running `as_mut`'s backward `ptr_write(p, 41)` before the second `as_mut` reads `p`
      (which also frees `ℓ = 1` and `absId = 2` for `ry2`).
    - Before `c := (copy x == 42)`: end `ry2` (`ℓ = 1`) and `A_as_mut_2` (`absId = 2`) **first**
      (`ptr_write(p, 42)`), and end `A_from_mut` (`absId = 1`) and `x`'s loan (`ℓ = 0`) **second**
      (`ptr_read(p)`), restoring `x = 42`! -/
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
## 1. Ghost Updates (`LLBCInv` Cell Extraction, Allocation, and Loan Minting)

The three `LLBCInv` view shifts mediating between high-level `LLBC` mutable borrows and raw `PL`
cell ownership `a ↦cell .lit (.int v)`:
1. `llbcInv_extract_anon_borrowMut_int`: extracts `a ↦cell .lit (.int x)` from
   `u ↦anon (.borrowMut ℓ (.lit (.int x)))` + `(ℓ ↦addr a)` by updating `u` to `.rawPtr a.blockId a.offset`.
2. `llbcInv_alloc_anon_borrowMut_int`: allocates a fresh `u_out ↦anon (.borrowMut ℓ (.lit (.int y)))`
   from `(ℓ ↦addr a)` + `(a ↦cell .lit (.int y))` via `RtStateLLBC.freshAnon`.
3. `llbcInv_mint_anon_borrowMut_int`: mints a fresh loan `ℓ_fresh ↦addr ⟨bi, off⟩` via
   `llbcInv_mint_loanAddr` and upgrades `u ↦anon (.rawPtr bi off)` + `(⟨bi, off⟩ ↦cell .lit (.int x))`
   to `u ↦anon (.borrowMut ℓ_fresh (.lit (.int x)))`.
-/

section GhostUpdates

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Extract `a ↦cell .lit (.int x)` from `u ↦anon (.borrowMut ℓ (.lit (.int x)))` inside `LLBCInv`,
    replacing `u`'s ghost binding with `.rawPtr a.blockId a.offset`. -/
theorem llbcInv_extract_anon_borrowMut_int {E : CoPset} {u : LLBC.Unnamed} {ℓ : LLBC.Loan}
    {a : PL.Addr} {x : Int} (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (ℓ ↦addr a) -∗
      (u ↦anon (.borrowMut ℓ (.lit (.int x)))) ={E}=∗
      (u ↦anon (.rawPtr a.blockId a.offset)) ∗ (a ↦cell .lit (.int x)) := by
  have hupd : ⊢@{IProp GF}
      LLBC.Iris.LLBCInvBody -∗
      (ℓ ↦addr a) -∗
      (u ↦anon (.borrowMut ℓ (.lit (.int x)))) ==∗
      LLBC.Iris.LLBCInvBody ∗
        ((u ↦anon (.rawPtr a.blockId a.offset)) ∗ (a ↦cell .lit (.int x))) := by
    unfold LLBC.Iris.LLBCInvBody LLBC.Iris.pointsToAnon
    iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ #Htok Hanon
    icases LLBC.Iris.pointsToLoc_lookup $$ Hloc Hanon with %hget
    icases LLBC.Iris.ownAddrMap_lookup hwf.addr_sound $$ Haddr Htok with ⟨%ha_eq, Haddr⟩
    have hacc := LLBC.Iris.ownStateCells_insert_acc (GF := GF) (addrof := addrof) hget
    dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?,
      LLBC.Iris.valCellsOpt, LLBC.Iris.valCellsNoAddr, LLBC.Iris.valCells, PL.compileLit] at hacc
    rw [ha_eq] at hacc
    icases hacc $$ Hcells with ⟨⟨_, Hcell⟩, Hclose⟩
    imod (LLBC.Iris.pointsToLoc_update (.rawPtr a.blockId a.offset)) $$ Hloc Hanon with ⟨Hloc', Hanon'⟩
    imodintro
    isplitr [Hanon' Hcell]
    · iexists (Ω.set (.anon u) (.rawPtr a.blockId a.offset)), m_addr, addrof
      iframe Hloc' Haddr
      isplit
      · ipureintro; exact hwf.update_loc rfl
      · iapply Hclose $$ %(.rawPtr a.blockId a.offset)
        dsimp only [LLBC.Iris.valCellsNoAddr]
        isplit <;> (ipureintro; trivial)
    · iframe Hanon' Hcell
  exact LLBC.Iris.llbcInv_open₂ hsub hupd

/-- Allocate a fresh anonymous `.borrowMut ℓ (.lit (.int y))` inside `LLBCInv` by returning
    `a ↦cell .lit (.int y)` at known loan address `ℓ ↦addr a`. -/
theorem llbcInv_alloc_anon_borrowMut_int {E : CoPset} {ℓ : LLBC.Loan}
    {a : PL.Addr} {y : Int} (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (ℓ ↦addr a) -∗
      (a ↦cell .lit (.int y)) ={E}=∗
      ∃ u_out : LLBC.Unnamed, (u_out ↦anon (.borrowMut ℓ (.lit (.int y)))) := by
  have hupd : ⊢@{IProp GF}
      LLBC.Iris.LLBCInvBody -∗
      (ℓ ↦addr a) -∗
      (a ↦cell .lit (.int y)) ==∗
      LLBC.Iris.LLBCInvBody ∗
        ∃ u_out : LLBC.Unnamed, (u_out ↦anon (.borrowMut ℓ (.lit (.int y)))) := by
    unfold LLBC.Iris.LLBCInvBody
    iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ #Htok Hcell
    icases LLBC.Iris.ownAddrMap_lookup hwf.addr_sound $$ Haddr Htok with ⟨%ha_eq, Haddr⟩
    let u_out := Ω.freshAnon
    have hfresh : Ω (.anon u_out) = none := Ω.get?_freshAnon
    imod (LLBC.Iris.pointsToAnon_alloc (.borrowMut ℓ (.lit (.int y))) hfresh) $$ Hloc with ⟨Hloc', Hanon'⟩
    imodintro
    isplitr [Hanon']
    · iexists (Ω.set (.anon u_out) (.borrowMut ℓ (.lit (.int y)))), m_addr, addrof
      iframe Hloc' Haddr
      isplit
      · ipureintro; exact hwf.update_loc rfl
      · iapply (LLBC.Iris.ownStateCells_insert hfresh).mpr
        iframe Hcells
        dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?,
          LLBC.Iris.valCellsOpt, LLBC.Iris.valCellsNoAddr, LLBC.Iris.valCells, PL.compileLit]
        rw [ha_eq]
        isplitl []; · ipureintro; trivial
        iexact Hcell
    · iexists u_out; iexact Hanon'
  exact LLBC.Iris.llbcInv_open₂ hsub hupd

/-- Mint a fresh loan `ℓ_fresh ↦addr ⟨bi, off⟩` and upgrade `u ↦anon (.rawPtr bi off)` together
    with `(⟨bi, off⟩ ↦cell .lit (.int x))` into `u ↦anon (.borrowMut ℓ_fresh (.lit (.int x)))`. -/
theorem llbcInv_mint_anon_borrowMut_int {E : CoPset} {u : LLBC.Unnamed}
    {bi off : Nat} {x : Int} (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (u ↦anon (.rawPtr bi off)) -∗
      (⟨bi, off⟩ ↦cell .lit (.int x)) ={E}=∗
      ∃ ℓ_fresh : LLBC.Loan,
        (ℓ_fresh ↦addr ⟨bi, off⟩) ∗ (u ↦anon (.borrowMut ℓ_fresh (.lit (.int x)))) := by
  have hupd : ∀ (ℓ_fresh : LLBC.Loan),
      ⊢@{IProp GF}
        LLBC.Iris.LLBCInvBody -∗
        (ℓ_fresh ↦addr ⟨bi, off⟩) -∗
        (u ↦anon (.rawPtr bi off)) -∗
        (⟨bi, off⟩ ↦cell .lit (.int x)) ==∗
        LLBC.Iris.LLBCInvBody ∗ (u ↦anon (.borrowMut ℓ_fresh (.lit (.int x)))) := by
    intro ℓ_fresh
    unfold LLBC.Iris.LLBCInvBody LLBC.Iris.pointsToAnon
    iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ #Htok Hanon Hcell
    icases LLBC.Iris.pointsToLoc_lookup $$ Hloc Hanon with %hget
    icases LLBC.Iris.ownAddrMap_lookup hwf.addr_sound $$ Haddr Htok with ⟨%ha_eq, Haddr⟩
    have hacc := LLBC.Iris.ownStateCells_insert_acc (GF := GF) (addrof := addrof) hget
    icases hacc $$ Hcells with ⟨_, Hclose⟩
    imod (LLBC.Iris.pointsToLoc_update (.borrowMut ℓ_fresh (.lit (.int x)))) $$ Hloc Hanon
      with ⟨Hloc', Hanon'⟩
    imodintro
    iframe Hanon'
    iexists (Ω.set (.anon u) (.borrowMut ℓ_fresh (.lit (.int x)))), m_addr, addrof
    iframe Hloc' Haddr
    isplit
    · ipureintro; exact hwf.update_loc rfl
    · iapply Hclose $$ %(.borrowMut ℓ_fresh (.lit (.int x)))
      dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?,
        LLBC.Iris.valCellsOpt, LLBC.Iris.valCellsNoAddr, LLBC.Iris.valCells, PL.compileLit]
      rw [ha_eq]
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

Verifies both `fromMutExtern` and `asMutExtern` against `rawPtrMagicSpecs`:
1. `wp_copy_ptr_pl_body` steps the shared 1-word pointer copy `ret := copy param; return` in `PL.Iris`.
2. `fromMutBack_concreteAbsInterpG` & `fromMut_externFnBodySound`: forward `"ptr_alloc"` extracts
   `a ↦cell .lit (.int x)` from the `&mut int` input into `HLLC`; backward `"ptr_read"` consumes
   `a ↦cell .lit (.int y)` from `HLLC` and allocates `u_out ↦anon (.borrowMut ℓ_pl (.lit (.int y)))`.
3. `asMutBack_concreteAbsInterpG` & `asMut_externFnBodySound`: forward `"ptr_read"` consumes
   `⟨bi, off⟩ ↦cell .lit (.int x)` from `HLLC` and mints a fresh `ℓ_fresh` mutable borrow; backward
   `"ptr_write"` extracts `⟨bi, off⟩ ↦cell .lit (.int y)` from `ℓ_fresh`'s borrow back into `HLLC`.
-/

section UnsafeImplMatchesHLLCSpec

theorem fromMut_wellFormed : fromMutExtern.WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_, ?_⟩ <;> decide

theorem asMut_wellFormed : asMutExtern.WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_, ?_⟩ <;> decide

/-- Reusable `PL.Iris` WP for a 1-word pointer-copy function (`ret := copy param; return`). -/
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

/-- Backward `ConcreteAbsInterpG` for `fromMutBackVal a.blockId a.offset` (`loansIn = []`,
    `borrowsOut = [(ℓ_pl, .int)]`): evaluates `"ptr_read"` to obtain `a ↦cell .lit (.int y)` and
    allocates `u_out ↦anon (.borrowMut ℓ_pl (.lit (.int y)))` inside `LLBCInv`. -/
private theorem fromMutBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) (prog_raw : HLLC.Prog) (ℓ_pl : LLBC.Loan) (a : PL.Addr) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (ℓ_pl ↦addr a) -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ ⟨rawPtrMagicSpecs⟩ E prog_raw
        [] [(ℓ_pl, .int)] [] [] (fromMutBackVal a.blockId a.offset) := by
  letI : HLLC.Iris.HasMagicSpecs GF := ⟨rawPtrMagicSpecs⟩
  iintro #Hinv #Haddr
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplitl []
  · ipureintro; exact ⟨"_", _, rfl⟩
  isplit
  · iintro Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Ψ %hlen_l Hwp _ _
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
  subst hnil
  irevert Hwp
  dsimp only [HLLC.Iris.wpM, HLLC.Iris.HasMagicSpecs.mspecs, rawPtrMagicSpecs,
    fromMutBackVal, LLBCSharp.mkTupleVal]
  rw [HLLC.Iris.wpWith_app_val]
  dsimp only [HLLC.Expr.subst, HLLC.Expr.substList]
  have hval_e : [HLLC.Expr.val (.rawPtr a.blockId a.offset)] =
      HLLC.Iris.EctxItem.valExprs [.rawPtr a.blockId a.offset] := rfl
  rw [hval_e, HLLC.Iris.wpWith_magic_hoare_eq (tbl := rawPtrMagicTable (GF := GF))
    (s := ptrReadSpec (GF := GF)) rfl]
  dsimp only [ptrReadSpec]
  iintro Hmagic
  imod Hmagic with ⟨%idx, ⟨%hvs, Hcell⟩, Hpost⟩
  rcases idx with ⟨⟨bi', off'⟩, y⟩
  rcases a with ⟨bi, off⟩
  simp only [List.cons.injEq, HLLC.Val.rawPtr.injEq, and_true] at hvs
  rcases hvs with ⟨rfl, rfl⟩
  imod (llbcInv_alloc_anon_borrowMut_int hsub) $$ Hinv Haddr Hcell with ⟨%u_out, Hanon_out⟩
  ispecialize Hpost $$ %(.val (.lit (.int y))) [//]
  imod Hpost with HΨ
  imodintro
  iexists [.lit (.int y)]
  isplitl []; · ipureintro; rfl
  dsimp only [LLBCSharp.mkTupleVal, LLBCSharp.IrisWP.absMutBorrowOutputs,
    LLBCSharp.IrisWP.rawShrTokBag, id_eq]
  iframe HΨ
  isplitl [Hanon_out]
  · isplitl [Hanon_out]
    · iexists u_out, (.lit (.int y))
      iframe Hanon_out
      ipureintro; exact .int y
    · ipureintro; trivial
  · ipureintro; trivial

/-- Soundness of `fromMutExtern` against `fromMutHLLCBody` (`ExternFnBodySound` under
    `rawPtrMagicSpecs`). -/
theorem fromMut_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E linkedProg (linkedProg.toHLLCProgRaw safeHLLCRaw)
      (rawPtrMagicSpecs (GF := GF)) fromMutExtern := by
  refine externFnBodySound_of_hllcBody (body := fromMutHLLCBody) rfl ?_
  letI : HLLC.Iris.HasMagicSpecs GF := ⟨rawPtrMagicSpecs (GF := GF)⟩
  intro i hi_fn hi_fd u_anons hl_llbc hl_hvs hl_u htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls
    simpa [hi_fd, fromMutExtern, fromMutSig, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases x : i.arg_pls with _ | ⟨v, _ | _⟩ <;> simp_all
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases x : i.arg_llbcs with _ | ⟨v, _ | _⟩ <;> simp_all [fromMutExtern, fromMutSig]
  obtain ⟨hv_arg, hhv_arg⟩ : ∃ hv, i.arg_hvs = [hv] := by
    rcases x : i.arg_hvs with _ | ⟨hv, _ | _⟩ <;> simp_all [fromMutExtern, fromMutSig]
  obtain ⟨u_in, hu_in⟩ : ∃ u, u_anons = [u] := by
    rcases x : u_anons with _ | ⟨u, _ | _⟩ <;> simp_all [fromMutExtern, fromMutSig]
  rw [hv_arg_llbc, hhv_arg] at htm hshr
  dsimp only [fromMutExtern, fromMutSig, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.toSymbolicTy, List.map, List.zip_cons_cons, List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    cases htm₀ with
    | plain hnb _ => cases hnb
    | @«mut» _ _ ℓ_pl v_in_llbc _ _ hplain_in =>
      cases hplain_in with
      | int x =>
        have hshr_nil : i.shrArgs = [] := by
          rcases hx : i.shrArgs with _ | ⟨_, _⟩
          · rfl
          · rw [hx] at hshr; cases hshr
        rw [hvs_in, hv_arg_llbc, hu_in, hhv_arg, hshr_nil]
        dsimp only [fromMutExtern, fromMutSig, fromMutPLDecl,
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
            fromMutHLLCBody.substMany
              ((List.map Prod.fst
                (List.map (fun q => (LLBCSharp.progVar q.1, LLBCSharp.eraseTySharp q.2))
                  (List.map (fun q => (q.1, LLBCSharp.toSymbolicTy q.2)) [("r", Ty.refMut 0 .int)]))).zip
                [.lit (.int x)]) =
            .letIn "p" (.magic "ptr_alloc" (.rawPtr .int) (HLLC.Iris.EctxItem.valExprs [.lit (.int x)]))
              (.pair (.var "p") (.lam "_" (.magic "ptr_read" .int [.var "p"]))) := rfl
        irevert Hwp
        dsimp only [HLLC.Iris.wpM, HLLC.Iris.HasMagicSpecs.mspecs, rawPtrMagicSpecs]
        rw [hsub_body, HLLC.Iris.wpWith_letIn,
          HLLC.Iris.wpWith_magic_hoare_eq (tbl := rawPtrMagicTable (GF := GF))
            (s := ptrAllocSpec (GF := GF)) rfl]
        dsimp only [ptrAllocSpec]
        iintro Hmagic
        imod Hmagic with ⟨%_, %_, Hpost⟩
        imod (llbcInv_extract_anon_borrowMut_int hsub) $$ Hinv Haddr Hanon with ⟨Hanon_ptr, Hcell⟩
        ispecialize Hpost $$ %(.val (.rawPtr a.blockId a.offset)) [Hcell]
        · iexists a, x
          iframe Hcell
          ipureintro; exact ⟨rfl, rfl⟩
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
        dsimp [fromMutExtern, fromMutSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
          LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
        iexists (.rawPtr a.blockId a.offset), u_in, (.rawPtr a.blockId a.offset),
          [fromMutBackVal a.blockId a.offset], []
        isplitl []
        · ipureintro
          exact ⟨rfl, rfl, rfl, .plain rfl (.rawPtr a.blockId a.offset .int), rfl, .nil⟩
        isplitl []
        · dsimp only [LLBC.Iris.HasValConcretizes]
          ipureintro; rcases a with ⟨bi, off⟩; rfl
        isplitl [Hanon_ptr]; · iexact Hanon_ptr
        isplitl []; · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
        isplitl [Hfupd_Ψ]; · dsimp only [LLBCSharp.mkTupleVal, fromMutBackVal]; iexact Hfupd_Ψ
        dsimp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt]
        isplitr []
        · rw [show List.flatMap (fun q => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
              ((List.map (fun q => (q.1, LLBCSharp.toSymbolicTy q.2))
                [("r", Ty.refMut 0 .int)]).zip [Val.borrowMut ℓ_pl _]) = [(ℓ_pl, .int)] from rfl,
            List.map_nil]
          iapply (fromMutBack_concreteAbsInterpG hsub _ ℓ_pl a) $$ Hinv Haddr
        · ipureintro; trivial

/-- Backward `ConcreteAbsInterpG` for `asMutBackVal bi off` (`loansIn = [(ℓ_fresh, .int)]`,
    `borrowsOut = []`): extracts `⟨bi, off⟩ ↦cell .lit (.int y)` from `ℓ_fresh`'s borrow inside
    `LLBCInv` and feeds it into `"ptr_write"`'s postcondition to close `Ψ (.val (.lit .unit))`. -/
private theorem asMutBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) (prog_raw : HLLC.Prog) (ℓ_fresh : LLBC.Loan) (bi off : Nat) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (ℓ_fresh ↦addr ⟨bi, off⟩) -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ ⟨rawPtrMagicSpecs⟩ E prog_raw
        [(ℓ_fresh, .int)] [] [] [] (asMutBackVal bi off) := by
  letI : HLLC.Iris.HasMagicSpecs GF := ⟨rawPtrMagicSpecs⟩
  iintro #Hinv #Haddr
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplitl []
  · ipureintro; exact ⟨"y", _, rfl⟩
  isplit
  · iintro Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Ψ %hlen_l Hwp Hmut _
  obtain ⟨hv_loan, rfl⟩ : ∃ hv_loan, loanHVs = [hv_loan] := by
    rcases loanHVs with _ | ⟨hv, _ | _⟩ <;> simp_all
  irevert Hmut
  dsimp only [LLBCSharp.IrisWP.absMutLoanInputs, id_eq]
  iintro ⟨⟨%u_loan, %v_loan_llbc, Hanon_loan, %hp_loan⟩, _⟩
  cases hp_loan with
  | int y =>
    irevert Hwp
    dsimp only [HLLC.Iris.wpM, HLLC.Iris.HasMagicSpecs.mspecs, rawPtrMagicSpecs,
      asMutBackVal, LLBCSharp.mkTupleVal]
    rw [HLLC.Iris.wpWith_app_val]
    dsimp only [HLLC.Expr.subst, HLLC.Expr.substList]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hval_e : [HLLC.Expr.val (.rawPtr bi off), HLLC.Expr.val (.lit (.int y))] =
        HLLC.Iris.EctxItem.valExprs [.rawPtr bi off, .lit (.int y)] := rfl
    rw [hval_e, HLLC.Iris.wpWith_magic_hoare_eq (tbl := rawPtrMagicTable (GF := GF))
      (s := ptrWriteSpec (GF := GF)) rfl]
    dsimp only [ptrWriteSpec]
    iintro Hmagic
    imod Hmagic with ⟨%idx, %hvs, Hpost⟩
    rcases idx with ⟨⟨bi', off'⟩, y'⟩
    simp only [List.cons.injEq, HLLC.Val.rawPtr.injEq, HLLC.Val.lit.injEq,
      LLBC.Lit.int.injEq, and_true] at hvs
    rcases hvs with ⟨⟨rfl, rfl⟩, rfl⟩
    imod (llbcInv_extract_anon_borrowMut_int hsub) $$ Hinv Haddr Hanon_loan with ⟨_, Hcell⟩
    ispecialize Hpost $$ %(.val (.lit .unit)) [Hcell]
    · iframe Hcell
      ipureintro; rfl
    imod Hpost with HΨ
    imodintro
    iexists []
    isplitl []; · ipureintro; rfl
    dsimp only [LLBCSharp.mkTupleVal, LLBCSharp.IrisWP.absMutBorrowOutputs,
      LLBCSharp.IrisWP.rawShrTokBag, id_eq]
    iframe HΨ
    isplit <;> (ipureintro; trivial)

/-- Soundness of `asMutExtern` against `asMutHLLCBody` (`ExternFnBodySound` under
    `rawPtrMagicSpecs`). -/
theorem asMut_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E linkedProg (linkedProg.toHLLCProgRaw safeHLLCRaw)
      (rawPtrMagicSpecs (GF := GF)) asMutExtern := by
  refine externFnBodySound_of_hllcBody (body := asMutHLLCBody) rfl ?_
  letI : HLLC.Iris.HasMagicSpecs GF := ⟨rawPtrMagicSpecs (GF := GF)⟩
  intro i hi_fn hi_fd u_anons hl_llbc hl_hvs hl_u htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls
    simpa [hi_fd, asMutExtern, asMutSig, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases x : i.arg_pls with _ | ⟨v, _ | _⟩ <;> simp_all
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases x : i.arg_llbcs with _ | ⟨v, _ | _⟩ <;> simp_all [asMutExtern, asMutSig]
  obtain ⟨hv_arg, hhv_arg⟩ : ∃ hv, i.arg_hvs = [hv] := by
    rcases x : i.arg_hvs with _ | ⟨hv, _ | _⟩ <;> simp_all [asMutExtern, asMutSig]
  obtain ⟨u_in, hu_in⟩ : ∃ u, u_anons = [u] := by
    rcases x : u_anons with _ | ⟨u, _ | _⟩ <;> simp_all [asMutExtern, asMutSig]
  rw [hv_arg_llbc, hhv_arg] at htm hshr
  dsimp only [asMutExtern, asMutSig, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.toSymbolicTy, List.map, List.zip_cons_cons, List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    cases htm₀ with
    | plain _ hplain_in =>
      cases hplain_in with
      | rawPtr bi off =>
        have hshr_nil : i.shrArgs = [] := by
          rcases hx : i.shrArgs with _ | ⟨_, _⟩
          · rfl
          · rw [hx] at hshr; cases hshr
        rw [hvs_in, hv_arg_llbc, hu_in, hhv_arg, hshr_nil]
        dsimp only [asMutExtern, asMutSig, asMutPLDecl,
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
            asMutHLLCBody.substMany
              ((List.map Prod.fst
                (List.map (fun q => (LLBCSharp.progVar q.1, LLBCSharp.eraseTySharp q.2))
                  (List.map (fun q => (q.1, LLBCSharp.toSymbolicTy q.2)) [("p", Ty.rawPtr .int)]))).zip
                [.rawPtr bi off]) =
            .letIn "x" (.magic "ptr_read" .int (HLLC.Iris.EctxItem.valExprs [.rawPtr bi off]))
              (.pair (.var "x") (.lam "y" (.magic "ptr_write" .unit [.val (.rawPtr bi off), .var "y"]))) := rfl
        irevert Hwp
        dsimp only [HLLC.Iris.wpM, HLLC.Iris.HasMagicSpecs.mspecs, rawPtrMagicSpecs]
        rw [hsub_body, HLLC.Iris.wpWith_letIn,
          HLLC.Iris.wpWith_magic_hoare_eq (tbl := rawPtrMagicTable (GF := GF))
            (s := ptrReadSpec (GF := GF)) rfl]
        dsimp only [ptrReadSpec]
        iintro Hmagic
        imod Hmagic with ⟨%idx, ⟨%hvs, Hcell⟩, Hpost⟩
        rcases idx with ⟨⟨bi', off'⟩, x⟩
        simp only [List.cons.injEq, HLLC.Val.rawPtr.injEq, _root_.and_true] at hvs
        rcases hvs with ⟨rfl, rfl⟩
        imod (llbcInv_mint_anon_borrowMut_int hsub) $$ Hinv Hanon Hcell
          with ⟨%ℓ_fresh, #Haddr_fresh, Hanon_bor⟩
        ispecialize Hpost $$ %(.val (.lit (.int x))) [//]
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
        dsimp [asMutExtern, asMutSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
          LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
        iexists (.borrowMut ℓ_fresh (.lit (.int x))), u_in, (.lit (.int x)),
          [asMutBackVal bi off], []
        isplitl []
        · ipureintro
          exact ⟨rfl, rfl, rfl, .mut rfl (.int x), rfl, .nil⟩
        isplitl []
        · dsimp only [LLBC.Iris.HasValConcretizes]
          iexists ⟨bi, off⟩
          isplitl []; · ipureintro; rfl
          iexact Haddr_fresh
        isplitl [Hanon_bor]; · iexact Hanon_bor
        isplitl []; · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
        isplitl [Hfupd_Ψ]; · dsimp only [LLBCSharp.mkTupleVal, asMutBackVal]; iexact Hfupd_Ψ
        dsimp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt]
        isplitr []
        · rw [show List.flatMap (fun q => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
              ((List.map (fun q => (q.1, LLBCSharp.toSymbolicTy q.2))
                [("p", Ty.rawPtr .int)]).zip [Val.rawPtr bi off]) = [] from rfl,
            List.map_nil]
          iapply (asMutBack_concreteAbsInterpG hsub _ ℓ_fresh bi off) $$ Hinv Haddr_fresh
        · ipureintro; trivial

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

local instance instInvGS_of_PLGS {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF] :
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
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hregs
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
    hlen, hregs.1, hregs.2, rfl, rfl, rfl, rfl, hbranches⟩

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

theorem wp_ptr_alloc {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (E : CoPset) (prog : HLLC.Prog) (x : Int) :
    ⊢@{IProp GF} HLLC_WP[prog; rawPtrMagicSpecs]
      (.magic "ptr_alloc" (.rawPtr .int) [.val (.lit (.int x))]) @ E
      {{ r, ∃ a : PL.Addr, ⌜r = .val (.rawPtr a.blockId a.offset)⌝ ∗ (a ↦cell .lit (.int x)) }} := by
  dsimp only [rawPtrMagicSpecs]
  have hv : [HLLC.Expr.val (.lit (.int x))] = EctxItem.valExprs [.lit (.int x)] := rfl
  rw [hv]
  iapply (wpWith_magic_hoare (tbl := rawPtrMagicTable (GF := GF)) (op := "ptr_alloc")
    (retTy := .rawPtr .int) (s := ptrAllocSpec (GF := GF)) rfl [.lit (.int x)] ())
  dsimp only [ptrAllocSpec]
  isplitl []
  · ipureintro; exact ⟨x, rfl⟩
  · iintro %r ⟨%a, %x', ⟨%heq, %hr⟩, Hcell⟩
    simp only [List.cons.injEq, HLLC.Val.lit.injEq, LLBC.Lit.int.injEq, and_true] at heq
    subst heq
    imodintro
    iexists a
    iframe Hcell
    ipureintro; exact hr

theorem wp_ptr_read {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (E : CoPset) (prog : HLLC.Prog) (a : PL.Addr) (x : Int) :
    ⊢@{IProp GF}
      (a ↦cell .lit (.int x)) -∗
      HLLC_WP[prog; rawPtrMagicSpecs]
        (.magic "ptr_read" .int [.val (.rawPtr a.blockId a.offset)]) @ E
        {{ r, ⌜r = .val (.lit (.int x))⌝ }} := by
  dsimp only [rawPtrMagicSpecs]
  have hv : [HLLC.Expr.val (.rawPtr a.blockId a.offset)] =
      EctxItem.valExprs [.rawPtr a.blockId a.offset] := rfl
  rw [hv]
  iintro Hcell
  iapply (wpWith_magic_hoare (tbl := rawPtrMagicTable (GF := GF)) (op := "ptr_read")
    (retTy := .int) (s := ptrReadSpec (GF := GF)) rfl [.rawPtr a.blockId a.offset] (a, x))
  dsimp only [ptrReadSpec]
  isplitl [Hcell]
  · iframe Hcell; ipureintro; rfl
  · iintro %r %hr; imodintro; ipureintro; exact hr

theorem wp_ptr_write {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (E : CoPset) (prog : HLLC.Prog) (a : PL.Addr) (y : Int) :
    ⊢@{IProp GF} HLLC_WP[prog; rawPtrMagicSpecs]
      (.magic "ptr_write" .unit [.val (.rawPtr a.blockId a.offset), .val (.lit (.int y))]) @ E
      {{ r, ⌜r = .val (.lit .unit)⌝ ∗ (a ↦cell .lit (.int y)) }} := by
  dsimp only [rawPtrMagicSpecs]
  have hv : [HLLC.Expr.val (.rawPtr a.blockId a.offset), HLLC.Expr.val (.lit (.int y))] =
      EctxItem.valExprs [.rawPtr a.blockId a.offset, .lit (.int y)] := rfl
  rw [hv]
  iapply (wpWith_magic_hoare (tbl := rawPtrMagicTable (GF := GF)) (op := "ptr_write")
    (retTy := .unit) (s := ptrWriteSpec (GF := GF)) rfl
    [.rawPtr a.blockId a.offset, .lit (.int y)] (a, y))
  dsimp only [ptrWriteSpec]
  isplitl []
  · ipureintro; rfl
  · iintro %r ⟨%hr, Hcell⟩; imodintro; iframe Hcell; ipureintro; exact hr

/-- High-level `HLLC` spec for `from_mut`: yields a raw pointer `.rawPtr a.blockId a.offset`,
    full spatial cell ownership `a ↦cell .lit (.int x)`, and a backward closure that consumes
    `a ↦cell .lit (.int z)` to return `z`. -/
theorem wp_from_mut {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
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
  dsimp only [fromMutBackVal]
  rw [wpWith_app_val]
  dsimp only [HLLC.Expr.subst, HLLC.Expr.substList]
  exact wp_ptr_read E prog_hllc a z

/-- High-level `HLLC` spec for `as_mut`: consumes `a ↦cell .lit (.int x)` and yields `(x, back)`
    where applying `back y` restores `a ↦cell .lit (.int y)` to `HLLC`. -/
theorem wp_as_mut {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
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
    dsimp only [asMutBackVal]
    rw [wpWith_app_val]
    dsimp only [HLLC.Expr.subst, HLLC.Expr.substList]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact wp_ptr_write E prog_hllc a y
  · iapply (wp_ptr_read E prog_hllc a x) $$ Hcell

/-- High-level `HLLC` verification of `main`: threads `a ↦cell .lit (.int v)` linearly across
    `from_mut` (`40`), `as_mut` #1 (`40 ↦ 41`), `as_mut` #2 (`41 ↦ 42`), `from_mut`'s backward
    reclamation (`x = 42`), and `assert!(42 == 42)`. -/
theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF] :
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
    ¬ (∀ [PL.Iris.PLGS .hasLC LLBC.Iris.LLBCS],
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
    let instPL : PL.Iris.PLGS .hasLC LLBC.Iris.LLBCS :=
      { toPLGpreS := inferInstance
        invGS := instInv
        fnName := γcell
        sizeName := γcell
        cellName := γcell }
    letI := instPL
    have H' : ⊢@{IProp LLBC.Iris.LLBCS}
        wpWith rawPtrMagicSpecs ⊤ prog_hllc
          (.app (.val (fromMutBackVal bi off)) (.val (.lit .unit)))
          (fun _ => iprop(⌜True⌝)) := @H instPL
    dsimp only [fromMutBackVal, rawPtrMagicSpecs] at H'
    have hv : [HLLC.Expr.val (.rawPtr bi off)] = EctxItem.valExprs [.rawPtr bi off] := rfl
    rw [wpWith_app_val] at H'
    dsimp only [HLLC.Expr.subst, HLLC.Expr.substList] at H'
    rw [hv, wpWith_magic_hoare_eq (tbl := rawPtrMagicTable (GF := LLBC.Iris.LLBCS))
      (s := ptrReadSpec (GF := LLBC.Iris.LLBCS)) rfl] at H'
    dsimp only [ptrReadSpec, PL.Iris.pointsToCell] at H'
    imod H' with ⟨%idx, ⟨%_, Hcell⟩, _⟩
    icases ghost_map_lookup $$ Hcell_auth Hcell with %hget
    rw [Iris.Std.LawfulPartialMap.get?_empty (M := PL.Iris.AddrMapF)] at hget
    cases hget
  exact _root_.Iris.pure_soundness Hfalse

end ManualBorrowCheckAndHighLevelWPs

/-!
## 4. Connecting to Adequacy

Links the verified pieces into a closed Iris `.NotStuck` adequacy theorem for `main`:
1. `prog_well_typed`: `fromMutHLLCBody`, `asMutHLLCBody`, and `mainHLLCRaw` are well-typed in `HLLC`.
2. `rawPtrMagicSpecs_simCompatible` & `rawPtr_magicRetValid`: all three `.magic` primitives take and
   return strictly first-order values (`int`, `*mut int`, `()`), so `HLLC.simplifyProg` preserves
   `wpWith rawPtrMagicSpecs` unconditionally.
3. `main_adequate`: combines `safe_borrowChecksHLLC`, `fromMut_externFnBodySound`,
   `asMut_externFnBodySound`, and `wp_main` via `pl_adequate_unit_of_linkedProg_wp_gen`.
-/

section Adequacy

local instance instInvGS_of_PLGS_adeq {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF] :
    InvGS_gen hlc GF :=
  PL.Iris.PLGS.invGS

private theorem fromMutHLLCBody_hasType (prog : HLLC.Prog) :
    HLLC.HasType prog (fromMutSig.toHLLCDecl fromMutHLLCBody).params
      fromMutHLLCBody (fromMutSig.toHLLCDecl fromMutHLLCBody).retTy :=
  .letIn
    (.magic (.cons (τ := .int) (.var rfl) .nil))
    (.pair (.var rfl) (.lam (.magic (.cons (τ := .rawPtr .int) (.var rfl) .nil))))

private theorem asMutHLLCBody_hasType (prog : HLLC.Prog) :
    HLLC.HasType prog (asMutSig.toHLLCDecl asMutHLLCBody).params
      asMutHLLCBody (asMutSig.toHLLCDecl asMutHLLCBody).retTy :=
  .letIn
    (.magic (.cons (τ := .rawPtr .int) (.var rfl) .nil))
    (.pair (.var rfl) (.lam (.magic (.cons (τ := .rawPtr .int) (.var rfl)
      (.cons (τ := .int) (.var rfl) .nil)))))

private theorem externBodies_wellTyped (prog : HLLC.Prog) :
    ∀ ef ∈ linkedProg.externFuns, ∀ body, ef.hllcBody? = some body →
      HLLC.HasType prog (ef.sig.toHLLCDecl body).params body (ef.sig.toHLLCDecl body).retTy := by
  intro ef hmem body hb
  simp only [linkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
  rcases hmem with rfl | rfl
  · simp only [fromMutExtern, Option.some.injEq] at hb
    subst hb; exact fromMutHLLCBody_hasType prog
  · simp only [asMutExtern, Option.some.injEq] at hb
    subst hb; exact asMutHLLCBody_hasType prog

theorem linkedProg_wellTyped : HLLC.ProgWellTyped (linkedProg.toHLLCProgRaw safeHLLCRaw) :=
  linkedProg_progWellTyped linkedProg safeHLLCRaw (by decide) safe_borrowChecksHLLC
    (fun ef hmem => by
      simp only [linkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
      rcases hmem with rfl | rfl <;> decide)
    (externBodies_wellTyped _)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  HLLC.simplifyProg_wellTyped linkedProg_wellTyped

/-- Return-type predicate for `rawPtrMagicTable` used in `ofHoareTable_simCompatible_firstOrder`. -/
def rawPtrValidRet : HLLC.MagicName → HLLC.Ty → Prop
  | "ptr_alloc", τ => τ = .rawPtr .int
  | "ptr_read",  τ => τ = .int
  | "ptr_write", τ => τ = .unit
  | _, _           => False

/-- First-order simplifier compatibility of `rawPtrMagicSpecs`. -/
def rawPtrMagicSpecs_simCompatible {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (prog₁ : HLLC.Prog) :
    HLLC.Iris.MagicSpecs.SimCompatible prog₁ (rawPtrMagicSpecs (GF := GF)) := by
  refine HLLC.Iris.MagicSpecs.ofHoareTable_simCompatible_firstOrder
    prog₁ (rawPtrMagicTable (GF := GF)) rawPtrValidRet ?_ ?_
  · intro op s htbl idx vs
    by_cases h1 : op = "ptr_alloc"
    · subst h1
      dsimp only [rawPtrMagicTable] at htbl; injection htbl with h; subst h
      dsimp only [ptrAllocSpec]
      iintro ⟨%x, %hvs⟩; subst hvs
      isplitl []; · ipureintro; simp [HLLC.Val.isFirstOrder]
      ipureintro; exact ⟨x, rfl⟩
    · by_cases h2 : op = "ptr_read"
      · subst h2
        dsimp only [rawPtrMagicTable] at htbl; injection htbl with h; subst h
        dsimp only [ptrReadSpec]
        iintro ⟨%hvs, Hcell⟩; subst hvs
        iframe Hcell
        isplitl []; · ipureintro; simp [HLLC.Val.isFirstOrder]
        ipureintro; rfl
      · by_cases h3 : op = "ptr_write"
        · subst h3
          dsimp only [rawPtrMagicTable] at htbl; injection htbl with h; subst h
          dsimp only [ptrWriteSpec]
          iintro %hvs; subst hvs
          isplitl []; · ipureintro; simp [HLLC.Val.isFirstOrder]
          ipureintro; rfl
        · have hnone : rawPtrMagicTable (GF := GF) op = none := by
            unfold rawPtrMagicTable; split <;> first | contradiction | rfl
          rw [hnone] at htbl; cases htbl
  · intro op s htbl idx vs r τ_ret hret
    by_cases h1 : op = "ptr_alloc"
    · subst h1
      dsimp only [rawPtrMagicTable] at htbl; injection htbl with h; subst h
      dsimp only [rawPtrValidRet] at hret; subst hret
      dsimp only [ptrAllocSpec]
      iintro ⟨%a, %x, ⟨%hvs, %hr⟩, Hcell⟩; subst hr
      isplitl []
      · ipureintro; exact ⟨.rawPtr a.blockId a.offset, rfl⟩
      · iexists a, x; iframe Hcell; ipureintro; exact ⟨hvs, rfl⟩
    · by_cases h2 : op = "ptr_read"
      · subst h2
        dsimp only [rawPtrMagicTable] at htbl; injection htbl with h; subst h
        dsimp only [rawPtrValidRet] at hret; subst hret
        dsimp only [ptrReadSpec]
        iintro %hr; subst hr
        isplit
        · ipureintro; exact ⟨.litInt idx.2, rfl⟩
        · ipureintro; rfl
      · by_cases h3 : op = "ptr_write"
        · subst h3
          dsimp only [rawPtrMagicTable] at htbl; injection htbl with h; subst h
          dsimp only [rawPtrValidRet] at hret; subst hret
          dsimp only [ptrWriteSpec]
          iintro ⟨%hr, Hcell⟩; subst hr
          iframe Hcell
          isplit
          · ipureintro; exact ⟨.litUnit, rfl⟩
          · ipureintro; rfl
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

def example_raw_ptr_as_mut_from_mut : IO Unit := do
  IO.println "=== raw_ptr_as_mut_from_mut ==="
  let externStr := String.intercalate "\n" (linkedProg.externFuns.map fun ef => externSigToStr ef.sig)
  IO.println s!"LLBC:\n{externStr}\n\n{Prog.toStr safeFuns}\n"
  IO.println s!"Translated HLLC:\n{HLLC.Prog.toStr prog_hllc}\n"
  IO.println s!"Linked PL:\n{PL.Prog.toStr linkedProg.toPLProg}\n"

end LeanDev.LLBC.RawPtrAsMutFromMut
