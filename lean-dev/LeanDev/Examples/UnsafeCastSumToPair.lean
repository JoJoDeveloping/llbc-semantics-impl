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

namespace LeanDev.LLBC.UnsafeCastSumToPair

open LeanDev.LLBC Ergonomics
open LeanDev.ITree
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

/-!
# Case Study: Unsafe Mutable Borrow Cast `&'0 mut (int + int) → &'0 mut (int × int)`

Verifies an external `PL` pointer cast linked against borrow-checked safe `LLBC` clients, down to a
closed Iris `.NotStuck` adequacy theorem (`main_adequate`), modeled directly in pure `ITree` using
the first-class `ITree.ub` primitive (with zero custom effects or `MagicSpecs` tables):

- **Physical layout (`PL` / `LLBCInv`)**: In `PL`, booleans are `0`/`1`, so `Left(x)` and `Right(x)`
  in `int + int` occupy two cells `[0, x]` and `[1, x]` (`sizeof = 2`, zero trailing padding) —
  identical to `(0, x)` and `(1, x)` in `int × int`. Thus `cast_sum_to_pair` is `ret := copy p`.
- **Direct `ITree` specification (`cast_sum_to_pair` & `castBack`)**: Forward `cast_sum_to_pair`
  maps `.inl x ↦ ((0, x), castBack)` and `.inr x ↦ ((1, x), castBack)`. Backward `castBack` maps
  `(0, y) ↦ .inl y` and `(1, y) ↦ .inr y`, and hits `ITree.ub` on any invalid tag (`tag ∉ {0, 1}`),
  reducing `ITree.Iris.wpPure` to `|={E}=> False` and precluding representation UB when the borrow ends.

### File Organization
- **Definitions**: External `PL` cast, native `ITree` model (`castBack`, `cast_sum_to_pair`),
  `ExternFun.ofFnLean`, safe `LLBC` clients (`flip_and_bump`, `main`) compiled via `#compile_llbc`,
  and `linkedProg : LinkedProg EmptyE`.
- **1. Ghost Updates**: View shifts retyping `u ↦anon (.borrowMut ℓ v)` inside `LLBCInv` between
  `Left/Right x` and `(0/1, x)`.
- **2. Unsafe `PL` Implementation Matches `ITree` Spec**: `PL.Iris` body WP, backward
  `ConcreteAbsInterpG` (eliminating `wp_ub` on invalid tags), and `castSumToPair_externFnBodySound`
  via `externFnBodySound_of_fnLean`.
- **3. High-Level `ITree` Weakest Preconditions & UB Preclusion**: Functional `ITree.Iris.wpPure`
  specs for `flip_and_bump`, `main`, and UB-preclusion for invalid tags (`tag ∉ {0, 1}`).
- **4. Connecting to Adequacy**: Lifting `#compile_llbc` borrow-checking proofs to `linkedProg.fnEnv`
  and proving `.NotStuck` adequacy (`main_adequate`) via `pl_adequate_unit_of_linked_pure_itree_wp`.
-/

/-! ## Program & Specification Definitions -/

section Definitions

def SumIntInt : LLBC.Ty := .sum .int .int
def PairIntInt : LLBC.Ty := .pair .int .int

/-- External `LLBC` signature: `fn cast_sum_to_pair<'0>(p : &'0 mut (int + int)) -> &'0 mut (int × int)`. -/
def castSumToPairSig : LLBC.FunSig :=
  { name := "cast_sum_to_pair"
    regions := [0]
    params := [("p", .refMut 0 SumIntInt)]
    retTy := .refMut 0 PairIntInt }

/-- `PL` implementation: 1-word pointer copy (`ret := copy p; return`). -/
abbrev castSumToPairPLDecl : PL.FunDecl :=
  { name := "cast_sum_to_pair"
    params := ["p"]
    locals := []
    retVar := "ret"
    retSz := 1
    body := .seq (.assign (.var "ret") (.op (.copy (.var "p") 1))) .ret }

/-- Backward closure returned by `cast_sum_to_pair`: valid tags `0` and `1` reconstruct `Left y`
    and `Right y`, whereas any invalid tag (`tag ∉ {0, 1}`) evaluates `ITree.ub` (`|={E}=> False`). -/
def castBack : Int × Int → ITree (BaseE ⊕ₑ EmptyE) (Int ⊕ Int)
  | (tag, y) =>
    if tag == 0 then .ret (.inl y)
    else if tag == 1 then .ret (.inr y)
    else ITree.ub

/-- Native `ITree` forward specification for `cast_sum_to_pair`:
    maps `.inl x ↦ ((0, x), castBack)` and `.inr x ↦ ((1, x), castBack)`. -/
def cast_sum_to_pair :
    (Int ⊕ Int) → ITree (BaseE ⊕ₑ EmptyE) ((Int × Int) × ((Int × Int) → ITree (BaseE ⊕ₑ EmptyE) (Int ⊕ Int)))
  | .inl x => .ret ((0, x), castBack)
  | .inr x => .ret ((1, x), castBack)

def castSumToPairExtern : ExternFun EmptyE :=
  ExternFun.ofFnLean castSumToPairSig castSumToPairPLDecl cast_sum_to_pair

/-!
Safe `LLBC` client program:
```rust
extern fn cast_sum_to_pair<'0>(p: &'0 mut (int + int)) -> &'0 mut (int * int);

fn flip_and_bump<'0>(s: &'0 mut (int + int)) {
    let p = cast_sum_to_pair(&mut *s);
    if (*p).0 == 0 { (*p).1 += 10; (*p).0 = 1; }
    else           { (*p).1 *= 2;  (*p).0 = 0; }
}

fn main() {
    let mut s = Left(32);
    flip_and_bump(&mut s);          // Left(32)  -> Right(42)
    assert!(matches!(s, Right(42)));
    flip_and_bump(&mut s);          // Right(42) -> Left(84)
    assert!(matches!(s, Left(84)));
    let q = cast_sum_to_pair(&mut s);
    (*q).0 = 1; (*q).1 = 100;       // Left(84)  -> Right(100)
    assert!(matches!(s, Right(100)));
}
```
-/

def S_FB : TypedVar := Var.of "s" (.refMut 0 SumIntInt)
def S_TMP_FB : TypedVar := Var.of "s_tmp" (.refMut 0 SumIntInt)
def P_FB : TypedVar := Var.of "p" (.refMut 0 PairIntInt)
def COND_FB : TypedVar := Var.of "cond" .bool
def RET_FB : TypedVar := Var.of "ret" .unit

def flipAndBumpDecl : LLBC.FunDecl :=
  { name := "flip_and_bump"
    regions := [0]
    params := [S_FB.decl]
    locals := [S_TMP_FB.decl, P_FB.decl, COND_FB.decl]
    retVar := RET_FB
    retTy := .unit
    body := seq [
      S_TMP_FB.assign_to (S_FB.deref.borrowed Mut),
      call P_FB "cast_sum_to_pair" [S_TMP_FB.moved],
      COND_FB.assign_to ((P_FB.deref.field Fst).copied.eq (i 0)),
      ifthen COND_FB.copied
        (seq [
          (P_FB.deref.field Snd).assign_to ((P_FB.deref.field Snd).copied.add (i 10)),
          (P_FB.deref.field Fst).assign_to (i 1)
        ])
        (seq [
          (P_FB.deref.field Snd).assign_to ((P_FB.deref.field Snd).copied.mul (i 2)),
          (P_FB.deref.field Fst).assign_to (i 0)
        ]),
      RET_FB.assign_to u,
      ret
    ] }

def S_M : TypedVar := Var.of "s" SumIntInt
def PS_M : TypedVar := Var.of "ps" (.refMut 0 SumIntInt)
def PS2_M : TypedVar := Var.of "ps2" (.refMut 0 SumIntInt)
def PS3_M : TypedVar := Var.of "ps3" (.refMut 0 SumIntInt)
def Q_M : TypedVar := Var.of "q" (.refMut 0 PairIntInt)
def CALL_RET_M : TypedVar := Var.of "call_ret" .unit
def COND1_M : TypedVar := Var.of "c1" .bool
def COND2_M : TypedVar := Var.of "c2" .bool
def COND3_M : TypedVar := Var.of "c3" .bool
def RET_M : TypedVar := Var.of "ret" .unit

def mainDecl : LLBC.FunDecl :=
  { name := "main"
    regions := [0]
    params := []
    locals := [S_M.decl, PS_M.decl, PS2_M.decl, PS3_M.decl, Q_M.decl,
      CALL_RET_M.decl, COND1_M.decl, COND2_M.decl, COND3_M.decl]
    retVar := RET_M
    retTy := .unit
    body := seq [
      S_M.assign_to (l (i 32) .int),
      PS_M.assign_to (S_M.borrowed Mut),
      call CALL_RET_M "flip_and_bump" [PS_M.moved],
      matchon S_M
        panic
        (seq [
          COND1_M.assign_to ((S_M.field Right).copied.eq (i 42)),
          assert_ COND1_M.copied
        ]),
      PS2_M.assign_to (S_M.borrowed Mut),
      call CALL_RET_M "flip_and_bump" [PS2_M.moved],
      matchon S_M
        (seq [
          COND2_M.assign_to ((S_M.field Left).copied.eq (i 84)),
          assert_ COND2_M.copied
        ])
        panic,
      PS3_M.assign_to (S_M.borrowed Mut),
      call Q_M "cast_sum_to_pair" [PS3_M.moved],
      (Q_M.deref.field Fst).assign_to (i 1),
      (Q_M.deref.field Snd).assign_to (i 100),
      matchon S_M
        panic
        (seq [
          COND3_M.assign_to ((S_M.field Right).copied.eq (i 100)),
          assert_ COND3_M.copied
        ]),
      RET_M.assign_to u,
      ret
    ] }

def safeFuns : LLBC.Prog := [flipAndBumpDecl, mainDecl]

def fullSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ [castSumToPairSig.toSymbolicStub]

def externFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv [("cast_sum_to_pair", castSumToPairExtern.fSem)] (fun _ => none)

#compile_llbc (fnEnv := externFnEnv) fullSymProg (LLBCSharp.toSymbolicFunDecl flipAndBumpDecl)

def clientFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [("flip_and_bump",
      LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl flipAndBumpDecl) flip_and_bump)]
    externFnEnv

#compile_llbc (fnEnv := clientFnEnv) fullSymProg (LLBCSharp.toSymbolicFunDecl mainDecl)

def safeFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [("flip_and_bump",
      LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl flipAndBumpDecl) flip_and_bump),
     ("main",
      LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main)]
    (fun _ => none)

def linkedProg : LinkedProg EmptyE :=
  { externFuns := [castSumToPairExtern]
    safeFuns := safeFuns
    safeFnEnv := safeFnEnv }

end Definitions

/-!
## 1. Ghost Updates (`LLBCInv` Retyping)

Inside `LLBCInv`, a dormant `.loanMut ℓ _` in the caller's stack frame only records `addrof ℓ = a`
and owns no `valCells`; the physical cells `valCells addrof (addrof ℓ) v` reside exclusively in the
anonymous `.borrowMut ℓ v` passed across the call boundary. Opening `LLBCInv` therefore lets us
ghost-retype `Left/Right x ↔ (0/1, x)` in place via a view shift.
-/

section GhostUpdates

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- View shift retyping `u ↦anon (.borrowMut ℓ v)` to `.borrowMut ℓ v'` by opening `LLBCInv` and
    converting the pointee's `valCells addrof (addrof ℓ) v` in place (`m_addr` and loans unchanged). -/
theorem llbcInv_retype_anon_borrowMut {E : CoPset} {u : LLBC.Unnamed} {ℓ : LLBC.Loan}
    {v v' : LLBC.Val} (hsub : ↑LLBC.Iris.llbcN ⊆ E) (hisLLBC : v'.isLLBC = Bool.true)
    (hcells : ∀ addrof a,
      LLBC.Iris.valCells (GF := GF) addrof a v ⊢ LLBC.Iris.valCells addrof a v') :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (u ↦anon (.borrowMut ℓ v)) ={E}=∗
      (u ↦anon (.borrowMut ℓ v')) := by
  iintro #Hinv Hanon
  iapply (LLBC.Iris.llbcInv_open hsub ?_) $$ Hinv Hanon
  unfold LLBC.Iris.LLBCInvBody LLBC.Iris.pointsToAnon
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hanon
  icases LLBC.Iris.pointsToLoc_lookup $$ Hloc Hanon with %hget
  have hacc := LLBC.Iris.ownStateCells_insert_acc (GF := GF) (addrof := addrof) hget
  unfold LLBC.Iris.locCells LLBC.Iris.locSizeTok LLBC.Iris.RtLoc.toAddr?
    LLBC.Iris.valCellsOpt LLBC.Iris.valCellsNoAddr at hacc
  icases hacc $$ Hcells with ⟨⟨_, Hv⟩, Hclose⟩
  imod (LLBC.Iris.pointsToLoc_update (.borrowMut ℓ v')) $$ Hloc Hanon with ⟨Hloc', Hanon'⟩
  imodintro
  iframe Hanon'
  iexists (Ω.set (.anon u) (.borrowMut ℓ v')), m_addr, addrof
  iframe Hloc' Haddr
  isplit
  · ipureintro; exact hwf.update_loc hisLLBC
  · iapply Hclose $$ %(.borrowMut ℓ v')
    isplitl []
    · ipureintro; trivial
    · iapply (hcells addrof (addrof ℓ)) $$ Hv

private theorem slice_len_zero_bientails_true {a : PL.Addr} :
    iprop(∃ pad : PL.PLVal, ⌜pad.length = 0⌝ ∗ (a ↦slice pad)) ⊣⊢@{IProp GF} iprop(True) := by
  refine ⟨?_, ?_⟩
  · iintro _; ipureintro; trivial
  · iintro _
    iexists []
    isplitl []
    · ipureintro; rfl
    · simp only [PL.Iris.pointsToSlice_nil]
      ipureintro; trivial

/-- `valCells` bientailment `Left(x) ⊣⊢ (0, x)` for any right-branch type `τ₁` of size `1`
    (generalized over `τ₁.sizeof = 1` because `OwnPlainValTy` erases inactive branch syntax to `sizeof`). -/
theorem valCells_left_int_iff_pair_zero_gen {τ₁ : LLBC.Ty} (hsz : τ₁.sizeof = 1)
    (addrof : LLBC.Loan → PL.Addr) (a : PL.Addr) (x : Int) :
    LLBC.Iris.valCells (GF := GF) addrof a (.left (.lit (.int x)) τ₁) ⊣⊢
      LLBC.Iris.valCells addrof a (.pair (.lit (.int 0)) (.lit (.int x))) := by
  unfold LLBC.Iris.valCells
  have hsub0 : τ₁.sizeof - (LLBC.Val.lit (.int x)).sizeof = 0 := by rw [hsz]; rfl
  rw [hsub0]
  change iprop((a ↦cell .lit (.int 0)) ∗ (a.shift 1 ↦cell .lit (.int x)) ∗
      (∃ pad, ⌜pad.length = 0⌝ ∗ (a.shift 2 ↦slice pad))) ⊣⊢
    iprop((a ↦cell .lit (.int 0)) ∗ (a.shift 1 ↦cell .lit (.int x)))
  refine ⟨?_, ?_⟩
  · iintro ⟨H0, H1, _⟩; iframe H0 H1
  · iintro ⟨H0, H1⟩
    iframe H0 H1
    iapply (slice_len_zero_bientails_true (GF := GF)).mpr
    ipureintro; trivial

/-- Physical `valCells` equivalence between `Left(x : Int)` in `Int + Int` and `(0, x) : Int × Int`. -/
theorem valCells_left_int_iff_pair_zero (addrof : LLBC.Loan → PL.Addr) (a : PL.Addr) (x : Int) :
    LLBC.Iris.valCells (GF := GF) addrof a (.left (.lit (.int x)) .int) ⊣⊢
      LLBC.Iris.valCells addrof a (.pair (.lit (.int 0)) (.lit (.int x))) :=
  valCells_left_int_iff_pair_zero_gen rfl addrof a x

/-- `valCells` bientailment `Right(x) ⊣⊢ (1, x)` for any left-branch type `τ₀` of size `1`. -/
theorem valCells_right_int_iff_pair_one_gen {τ₀ : LLBC.Ty} (hsz : τ₀.sizeof = 1)
    (addrof : LLBC.Loan → PL.Addr) (a : PL.Addr) (x : Int) :
    LLBC.Iris.valCells (GF := GF) addrof a (.right (.lit (.int x)) τ₀) ⊣⊢
      LLBC.Iris.valCells addrof a (.pair (.lit (.int 1)) (.lit (.int x))) := by
  unfold LLBC.Iris.valCells
  have hsub0 : τ₀.sizeof - (LLBC.Val.lit (.int x)).sizeof = 0 := by rw [hsz]; rfl
  rw [hsub0]
  change iprop((a ↦cell .lit (.int 1)) ∗ (a.shift 1 ↦cell .lit (.int x)) ∗
      (∃ pad, ⌜pad.length = 0⌝ ∗ (a.shift 2 ↦slice pad))) ⊣⊢
    iprop((a ↦cell .lit (.int 1)) ∗ (a.shift 1 ↦cell .lit (.int x)))
  refine ⟨?_, ?_⟩
  · iintro ⟨H0, H1, _⟩; iframe H0 H1
  · iintro ⟨H0, H1⟩
    iframe H0 H1
    iapply (slice_len_zero_bientails_true (GF := GF)).mpr
    ipureintro; trivial

/-- Physical `valCells` equivalence between `Right(x : Int)` in `Int + Int` and `(1, x) : Int × Int`. -/
theorem valCells_right_int_iff_pair_one (addrof : LLBC.Loan → PL.Addr) (a : PL.Addr) (x : Int) :
    LLBC.Iris.valCells (GF := GF) addrof a (.right (.lit (.int x)) .int) ⊣⊢
      LLBC.Iris.valCells addrof a (.pair (.lit (.int 1)) (.lit (.int x))) :=
  valCells_right_int_iff_pair_one_gen rfl addrof a x

theorem llbcInv_retype_anon_borrowMut_left_to_pair_gen {E : CoPset} {u : LLBC.Unnamed}
    {ℓ : LLBC.Loan} {τ₁ : LLBC.Ty} {x : Int} (hsub : ↑LLBC.Iris.llbcN ⊆ E) (hsz : τ₁.sizeof = 1) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (u ↦anon (.borrowMut ℓ (.left (.lit (.int x)) τ₁))) ={E}=∗
      (u ↦anon (.borrowMut ℓ (.pair (.lit (.int 0)) (.lit (.int x))))) :=
  llbcInv_retype_anon_borrowMut hsub rfl (fun addrof a => (valCells_left_int_iff_pair_zero_gen hsz addrof a x).1)

theorem llbcInv_retype_anon_borrowMut_left_to_pair {E : CoPset} {u : LLBC.Unnamed}
    {ℓ : LLBC.Loan} {x : Int} (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (u ↦anon (.borrowMut ℓ (.left (.lit (.int x)) .int))) ={E}=∗
      (u ↦anon (.borrowMut ℓ (.pair (.lit (.int 0)) (.lit (.int x))))) :=
  llbcInv_retype_anon_borrowMut_left_to_pair_gen hsub rfl

theorem llbcInv_retype_anon_borrowMut_pair_to_left {E : CoPset} {u : LLBC.Unnamed}
    {ℓ : LLBC.Loan} {x : Int} (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (u ↦anon (.borrowMut ℓ (.pair (.lit (.int 0)) (.lit (.int x))))) ={E}=∗
      (u ↦anon (.borrowMut ℓ (.left (.lit (.int x)) .int))) :=
  llbcInv_retype_anon_borrowMut hsub rfl (fun addrof a => (valCells_left_int_iff_pair_zero addrof a x).2)

theorem llbcInv_retype_anon_borrowMut_right_to_pair_gen {E : CoPset} {u : LLBC.Unnamed}
    {ℓ : LLBC.Loan} {τ₀ : LLBC.Ty} {x : Int} (hsub : ↑LLBC.Iris.llbcN ⊆ E) (hsz : τ₀.sizeof = 1) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (u ↦anon (.borrowMut ℓ (.right (.lit (.int x)) τ₀))) ={E}=∗
      (u ↦anon (.borrowMut ℓ (.pair (.lit (.int 1)) (.lit (.int x))))) :=
  llbcInv_retype_anon_borrowMut hsub rfl (fun addrof a => (valCells_right_int_iff_pair_one_gen hsz addrof a x).1)

theorem llbcInv_retype_anon_borrowMut_right_to_pair {E : CoPset} {u : LLBC.Unnamed}
    {ℓ : LLBC.Loan} {x : Int} (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (u ↦anon (.borrowMut ℓ (.right (.lit (.int x)) .int))) ={E}=∗
      (u ↦anon (.borrowMut ℓ (.pair (.lit (.int 1)) (.lit (.int x))))) :=
  llbcInv_retype_anon_borrowMut_right_to_pair_gen hsub rfl

theorem llbcInv_retype_anon_borrowMut_pair_to_right {E : CoPset} {u : LLBC.Unnamed}
    {ℓ : LLBC.Loan} {x : Int} (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (u ↦anon (.borrowMut ℓ (.pair (.lit (.int 1)) (.lit (.int x))))) ={E}=∗
      (u ↦anon (.borrowMut ℓ (.right (.lit (.int x)) .int))) :=
  llbcInv_retype_anon_borrowMut hsub rfl (fun addrof a => (valCells_right_int_iff_pair_one addrof a x).2)

end GhostUpdates

/-!
## 2. Unsafe `PL` Implementation Matches `ITree` Spec (`ExternFnBodySound`)

Verifies `castSumToPairExtern` against `cast_sum_to_pair` (under `ITree.Iris.MagicSpecs.empty`):
1. `wp_castSumToPair_pl_body` steps `ret := copy p; return` in `PL.Iris`.
2. `castBack_concreteAbsInterpG` establishes `ConcreteAbsInterpG` for `wrapBackClosure ... castBack`:
   when the caller ends the `&mut (int × int)` borrow on `(tag, y)`, any `tag ∉ {0, 1}` steps
   `castBack (tag, y)` to `ITree.ub` (`|={E}=> False`), while tags `0` and `1` ghost-retype
   `(0/1, y)` back to `Left/Right y`.
3. `castSumToPair_externFnBodySound` combines forward ghost retyping with (1) and (2) via
   `externFnBodySound_of_fnLean`.
-/

section UnsafeImplMatchesITreeSpec

theorem castSumToPair_wellFormed : castSumToPairExtern.WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · decide
  · decide

/-- `PL.Iris` weakest precondition for `castSumToPairPLDecl`: loads `[.ptr a]` from parameter block
    `b_p`, stores it into `retBlock`, and pops the frame via `wp_callWrap_ret`. -/
theorem wp_castSumToPair_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_p retBlock : PL.BlockId} {a : PL.Addr}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hp : calleeEnv "p" = some b_p)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks [(b_p, [.ptr a])] -∗
      ▷ Φ (.val [.ptr a]) -∗
      WP (PL.Iris.Expr.callWrap [b_p] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv castSumToPairPLDecl.body)) @ st ; E {{ Φ }} := by
  unfold PL.Iris.ownBlocks
  iintro Hret_sz Hret_sl ⟨Hbp_sz, Hbp_sl, _⟩ HΦ
  dsimp only [castSumToPairPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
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
  iapply (PL.Iris.wp_callWrap_ret [(b_p, [.ptr a])] (localBlocks := [b_p]) (retSz := 1) (v_ret := [.ptr a]) rfl rfl)
    $$ [Hbp_sz Hbp_c'] Hret_sz [Hret_c'] HΦ
  · unfold PL.Iris.ownBlocks
    iframe Hbp_sz
    isplitr []
    · iapply hbp_cell.mpr $$ Hbp_c'
    · unfold PL.Iris.ownBlocks; ipureintro; trivial
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) (.ptr a)).mpr $$ Hret_c'

/-- Backward region-abstraction interpretation (`ConcreteAbsInterpG`) for `wrapBackClosure ... castBack`
    against `ITree.Iris.MagicSpecs.empty`: when `(tag, y)` is passed at `endAbs`, invalid tags
    (`tag ∉ {0, 1}`) reduce `Hwp` to `|={E}=> False` (discharged by `imod Hwp; iexfalso`),
    while valid tags `0` and `1` ghost-retype `(0/1, y) ↦ Left/Right y` in `LLBCInv` and close `Ψ`. -/
private theorem castBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) (ℓ_pl : LLBC.Loan) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ EmptyE
        { mspecs := LeanDev.ITree.Iris.MagicSpecs.empty } E
        [(ℓ_pl, .pair .int .int)] [(ℓ_pl, .sum .int .int)] [] []
        (LLBCSharp.wrapBackClosure [.pair .int .int] [.sum .int .int] castBack)
        Bool.true := by
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF EmptyE :=
    { mspecs := LeanDev.ITree.Iris.MagicSpecs.empty }
  iintro #Hinv
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp Hmut _
  obtain ⟨hv_loan, rfl⟩ : ∃ hv_loan, loanHVs = [hv_loan] := by
    rcases loanHVs with _ | ⟨hv, _ | _⟩ <;> simp_all
  irevert Hmut
  dsimp only [LLBCSharp.IrisWP.absMutLoanInputs, id_eq]
  iintro ⟨⟨%u_pl, %v_pair_llbc, Hanon_out, %hp_pair⟩, _⟩
  cases hp_pair with
  | pair htag hy =>
    cases htag with
    | int tag =>
      cases hy with
      | int y =>
        irevert Hwp
        dsimp only [LeanDev.ITree.Iris.wpMWith, LeanDev.ITree.Iris.HasMagicSpecs.mspecs]
        rw [show [LLBCSharp.DataVal.pair (.lit (.int tag)) (.lit (.int y))] =
              LLBCSharp.toDataTupleD [.pair .int .int] (tag, y) from rfl,
          LLBCSharp.wrapBackClosure_toDataTupleD, LeanDev.ITree.Iris.wpWith_bind_eq]
        dsimp only [castBack]
        by_cases h0 : tag = 0
        · subst h0
          rw [show ((0 : Int) == 0) = Bool.true from rfl]
          simp only [↓reduceIte, LeanDev.ITree.Iris.wpWith_ret,
            LLBCSharp.toDataTupleD, LLBCSharp.toDataValD]
          iintro Hwp
          imod (llbcInv_retype_anon_borrowMut_pair_to_left hsub) $$ Hinv Hanon_out with Hanon_sum
          imod Hwp
          imod Hwp with HΨ
          imodintro
          iexists [.inl (.lit (.int y))]
          isplitl []; · ipureintro; rfl
          dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs,
            LLBCSharp.IrisWP.rawShrTokBag, id_eq]
          iframe HΨ
          isplitl [Hanon_sum]
          · isplitl [Hanon_sum]
            · iexists u_pl, (.left (.lit (.int y)) .int)
              iframe Hanon_sum
              ipureintro; exact .left (.int y) rfl
            · ipureintro; trivial
          · ipureintro; trivial
        · by_cases h1 : tag = 1
          · subst h1
            rw [show ((1 : Int) == 0) = Bool.false from rfl,
              show ((1 : Int) == 1) = Bool.true from rfl]
            simp only [Bool.false_eq_true, ↓reduceIte, LeanDev.ITree.Iris.wpWith_ret,
              LLBCSharp.toDataTupleD, LLBCSharp.toDataValD]
            iintro Hwp
            imod (llbcInv_retype_anon_borrowMut_pair_to_right hsub) $$ Hinv Hanon_out with Hanon_sum
            imod Hwp
            imod Hwp with HΨ
            imodintro
            iexists [.inr (.lit (.int y))]
            isplitl []; · ipureintro; rfl
            dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs,
              LLBCSharp.IrisWP.rawShrTokBag, id_eq]
            iframe HΨ
            isplitl [Hanon_sum]
            · isplitl [Hanon_sum]
              · iexists u_pl, (.right (.lit (.int y)) .int)
                iframe Hanon_sum
                ipureintro; exact .right (.int y) rfl
              · ipureintro; trivial
            · ipureintro; trivial
          · simp only [beq_iff_eq, h0, h1, ↓reduceIte, LeanDev.ITree.Iris.wpWith_ub]
            iintro Hwp
            imod Hwp
            iexfalso
            iexact Hwp

/-- Soundness of `castSumToPairExtern` against `cast_sum_to_pair` (`ExternFnBodySound` under
    `ITree.Iris.MagicSpecs.empty`): unfolds via `externFnBodySound_of_fnLean`, evaluates
    `cast_sum_to_pair`, ghost-retypes `u_in ↦anon .borrowMut ℓ_pl (Left/Right x)` to `(0/1, x)`
    in `LLBCInv`, steps `ret := copy p; return`, and packages `castBack_concreteAbsInterpG`. -/
theorem castSumToPair_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E
      (LeanDev.ITree.Iris.MagicSpecs.empty (hlc := hlc) (GF := GF))
      linkedProg castSumToPairExtern := by
  refine externFnBodySound_of_fnLean (fLean := cast_sum_to_pair)
    (by simp [linkedProg, LinkedProg.fnEnv, castSumToPairExtern, castSumToPairSig]) rfl ?_
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF EmptyE :=
    { mspecs := LeanDev.ITree.Iris.MagicSpecs.empty }
  intro i hi_fn hi_fd u_anons args hl_llbc hl_hvs hl_u hargs_eq htm hshr
  change Int ⊕ Int at args
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls
    simpa [hi_fd, castSumToPairExtern, ExternFun.ofFnLean, castSumToPairSig,
      LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases x : i.arg_pls with _ | ⟨v, _ | _⟩ <;> simp_all
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases x : i.arg_llbcs with _ | ⟨v, _ | _⟩ <;>
      simp_all [castSumToPairExtern, ExternFun.ofFnLean, castSumToPairSig]
  obtain ⟨u_in, hu_in⟩ : ∃ u, u_anons = [u] := by
    rcases x : u_anons with _ | ⟨u, _ | _⟩ <;>
      simp_all [castSumToPairExtern, ExternFun.ofFnLean, castSumToPairSig]
  rw [hargs_eq, hv_arg_llbc] at htm hshr
  have hshr_nil : i.shrArgs = [] := by
    cases args <;> rcases hx : i.shrArgs with _ | ⟨_, _⟩ <;> first | rfl | (rw [hx] at hshr; cases hshr)
  dsimp only [castSumToPairExtern, ExternFun.ofFnLean, castSumToPairSig, SumIntInt,
    LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, List.map,
    List.zip_cons_cons, List.zip_nil_left, LLBCSharp.toDataTuple, LLBCSharp.toDataVal] at htm hshr hargs_eq
  cases htm with
  | cons htm₀ _ =>
    cases htm₀ with
    | plain hnb _ => cases hnb
    | @«mut» _ _ ℓ_pl v_in_llbc _ _ hplain_in =>
      rw [hvs_in, hv_arg_llbc, hu_in, hshr_nil]
      dsimp only [castSumToPairExtern, ExternFun.ofFnLean, castSumToPairSig, castSumToPairPLDecl,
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
      irevert Harg0
      dsimp only [LLBC.Iris.HasValConcretizes]
      iintro ⟨⟨%a, %hvs_eq, #Haddr⟩, Hanon⟩
      subst hvs_eq
      irevert Hblocks
      simp only [List.zip_cons_cons, List.zip_nil_left, List.append_nil]
      iintro Hblocks
      have hwrap : ∀ tag x : Int,
          LLBCSharp.wrapReturnData castSumToPairSig.toSymbolicStub ((tag, x), castBack) =
            (.pair (.lit (.int tag)) (.lit (.int x)),
              [LLBCSharp.wrapBackClosure [.pair .int .int] [.sum .int .int] castBack]) := by
        intro tag x
        unfold LLBCSharp.wrapReturnData
        split
        · dsimp only
          erw [cast_eq]
          rfl
        · rename_i hneg
          exact False.elim (hneg rfl)
      ihave Hret_pair : |={E}=> ∃ (tag x : Int),
          (u_in ↦anon (.borrowMut ℓ_pl (.pair (.lit (.int tag)) (.lit (.int x))))) ∗
          (|={E}=> i.Ψ_itree
            (.pair (.lit (.int tag)) (.lit (.int x)),
              [LLBCSharp.wrapBackClosure [.pair .int .int] [.sum .int .int] castBack])) $$
          [Hanon Hwp]
      · cases args with
        | inl x =>
          cases hplain_in with | left hx hsz₁ => cases hx with | int =>
            imod (llbcInv_retype_anon_borrowMut_left_to_pair_gen (u := u_in) (ℓ := ℓ_pl) (x := x)
              hsub hsz₁) $$ Hinv Hanon with Hanon_pair
            irevert Hwp
            dsimp only [cast_sum_to_pair, LeanDev.ITree.Iris.wpMWith,
              LeanDev.ITree.Iris.HasMagicSpecs.mspecs]
            erw [LeanDev.ITree.Iris.wpWith_ret, hwrap]
            iintro Hfupd
            imodintro; iexists 0, x; iframe Hanon_pair Hfupd
        | inr x =>
          cases hplain_in with | right hx hsz₀ => cases hx with | int =>
            imod (llbcInv_retype_anon_borrowMut_right_to_pair_gen (u := u_in) (ℓ := ℓ_pl) (x := x)
              hsub hsz₀) $$ Hinv Hanon with Hanon_pair
            irevert Hwp
            dsimp only [cast_sum_to_pair, LeanDev.ITree.Iris.wpMWith,
              LeanDev.ITree.Iris.HasMagicSpecs.mspecs]
            erw [LeanDev.ITree.Iris.wpWith_ret, hwrap]
            iintro Hfupd
            imodintro; iexists 1, x; iframe Hanon_pair Hfupd
      iapply _root_.Iris.fupd_wp
      imod Hret_pair with ⟨%tag, %x, Hanon_pair, Hfupd_Ψ⟩
      imodintro
      iapply (wp_castSumToPair_pl_body (st := st) (E := E) (a := a)
        (Φ := LLBCSharp.IrisWP.funSpecPost E i) hp hret) $$ Hret_sz Hret_sl Hblocks
      iintro !>
      unfold LLBCSharp.IrisWP.funSpecPost
      rw [hi_fd, hv_arg_llbc, hshr_nil]
      dsimp [castSumToPairExtern, ExternFun.ofFnLean, castSumToPairSig, SumIntInt, PairIntInt,
        LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
        LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
      iexists (.borrowMut ℓ_pl (.pair (.lit (.int tag)) (.lit (.int x)))), u_in,
        (.pair (.lit (.int tag)) (.lit (.int x))),
        [LLBCSharp.wrapBackClosure [.pair .int .int] [.sum .int .int] castBack], []
      isplitl []
      · ipureintro; exact ⟨rfl, rfl, rfl, .mut rfl (.pair (.int tag) (.int x)), rfl, .nil⟩
      isplitl []
      · dsimp only [LLBC.Iris.HasValConcretizes]
        iexists a; isplitl []; · ipureintro; rfl
        iexact Haddr
      isplitl [Hanon_pair]; · iexact Hanon_pair
      isplitl []; · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
      isplitl [Hfupd_Ψ]; · iexact Hfupd_Ψ
      dsimp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt]
      isplitr []
      · rw [show List.flatMap (fun q => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
            ((List.map (fun x => (x.1, LLBCSharp.toSymbolicTy x.2))
              [("p", Ty.refMut 0 (Ty.int.sum Ty.int))]).zip
              [Val.borrowMut ℓ_pl _]) = [(ℓ_pl, .sum .int .int)] from rfl,
          List.map_nil]
        simp only [Bool.not_false]
        iapply (castBack_concreteAbsInterpG hsub ℓ_pl) $$ Hinv
      · ipureintro; trivial

end UnsafeImplMatchesITreeSpec


/-!
## 3. High-Level `ITree` Weakest Preconditions & UB Preclusion

Functional `ITree.Iris.wpPure` specifications on the native Lean ITrees `flip_and_bump`, `main`,
and `castBack`, completely independent of `PL` pointers or `LLBCInv`:
- Client specs `wp_flip_and_bump_left`, `wp_flip_and_bump_right`, `wp_flip_and_bump`, and
  `wp_main`, discharged directly via `wp_pures`, `wp_bind`, and `wp_step_later`.
- UB-preclusion (`castBack_invalid_tag_wp_eq_fupd_false`, `castBack_tag_two_wp_eq_fupd_false`,
  and `castBack_tag_two_not_provable`), showing that ending the cast borrow with any `tag ∉ {0, 1}`
  hits `ITree.ub` and collapses `wpPure` to `|={E}=> False`.
-/

section HighLevelWPs

open LeanDev.ITree.Iris

theorem wp_flip_and_bump_left {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (x : Int) :
    ⊢@{IProp GF} wpPure E (flip_and_bump (.inl x))
      (fun res => iprop(⌜res.1 = ()⌝ ∗
        wpPure E (res.2 ()) (fun x' => iprop(⌜x' = .inr (x + 10)⌝)))) := by
  dsimp only [flip_and_bump, cast_sum_to_pair, castBack]
  simp only [beq_iff_eq, show (1 : Int) ≠ 0 by decide, ↓reduceIte]
  wp_step_later
  erw [LeanDev.ITree.Iris.wpPure_ret]
  imodintro
  isplitr
  · ipureintro; trivial
  · erw [LeanDev.ITree.Iris.wpPure_ret]
    imodintro; ipureintro; trivial

theorem wp_flip_and_bump_right {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (x : Int) :
    ⊢@{IProp GF} wpPure E (flip_and_bump (.inr x))
      (fun res => iprop(⌜res.1 = ()⌝ ∗
        wpPure E (res.2 ()) (fun x' => iprop(⌜x' = .inl (x * 2)⌝)))) := by
  dsimp only [flip_and_bump, cast_sum_to_pair, castBack]
  simp only [beq_iff_eq, show (1 : Int) ≠ 0 by decide, ↓reduceIte]
  wp_step_later
  erw [LeanDev.ITree.Iris.wpPure_ret]
  imodintro
  isplitr
  · ipureintro; trivial
  · erw [LeanDev.ITree.Iris.wpPure_ret]
    imodintro; ipureintro; trivial

theorem wp_flip_and_bump {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (v : Int ⊕ Int) :
    ⊢@{IProp GF} wpPure E (flip_and_bump v)
      (fun res => iprop(⌜res.1 = ()⌝ ∗
        wpPure E (res.2 ()) (fun x' => iprop(⌜x' = match v with
          | .inl x => .inr (x + 10)
          | .inr x => .inl (x * 2)⌝)))) := by
  cases v with
  | inl x => exact wp_flip_and_bump_left E x
  | inr x => exact wp_flip_and_bump_right E x

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  simp only [beq_iff_eq, show (1 : Int) ≠ 0 by decide,
    show (32 : Int) + 10 = 42 from rfl, show (42 : Int) * 2 = 84 from rfl, ↓reduceIte]
  repeat wp_step_later
  wp_pures

/-- UB-Preclusion (Iris BI equivalence): calling `castBack` with an invalid tag (`tag ∉ {0, 1}`)
    evaluates `ITree.ub` and reduces `ITree.Iris.wpPure` to `|={E}=> False`. -/
theorem castBack_invalid_tag_wp_eq_fupd_false {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] (E : CoPset) (tag y : Int) (hne0 : tag ≠ 0) (hne1 : tag ≠ 1)
    (Φ : Int ⊕ Int → IProp GF) :
    wpPure E (castBack (tag, y)) Φ ⊣⊢ iprop(|={E}=> False) := by
  dsimp only [castBack, wpPure]
  simp only [beq_iff_eq, hne0, hne1, ↓reduceIte, wp_ub]
  exact .rfl

theorem castBack_tag_two_wp_eq_fupd_false {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] (E : CoPset) (y : Int) (Φ : Int ⊕ Int → IProp GF) :
    wpPure E (castBack (2, y)) Φ ⊣⊢ iprop(|={E}=> False) :=
  castBack_invalid_tag_wp_eq_fupd_false E 2 y (by decide) (by decide) Φ

/-- UB-Preclusion (soundness in `LLBC.Iris.LLBCS`): `castBack (2, y)` cannot be proved safe
    in `ITree.Iris.wpPure`. -/
theorem castBack_tag_two_not_provable (hlc : HasLC) (y : Int) :
    ¬ (∀ [InvGS_gen hlc LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (castBack (2, y)) (fun _ => iprop(⌜True⌝))) := by
  intro H
  have Hfalse : ⊢@{IProp LLBC.Iris.LLBCS} False := by
    refine _root_.Iris.fupd_soundness hlc 0 (E1 := ⊤) (E2 := ⊤) fun inst => ?_
    letI := inst
    iintro _
    have H' := @H inst
    iapply (castBack_tag_two_wp_eq_fupd_false (GF := LLBC.Iris.LLBCS) ⊤ y _).1
    iapply H'
  exact _root_.Iris.pure_soundness Hfalse

end HighLevelWPs

/-!
## 4. Connecting to Adequacy

Links the verified pieces into a closed Iris `.NotStuck` adequacy theorem for `main` with zero
`MagicSpecs` compatibility obligations:
1. `flipAndBump_borrowChecksSem`, `main_borrowChecksSem`, and `safe_borrowChecksSem`: lift the
   `#compile_llbc` borrow-checking proofs to `linkedProg.fnEnv` via
   `BorrowChecksITree.congr_fnEnv_called` and `BorrowChecksITree.to_borrowChecksSem`.
2. `main_adequate`: combines `safe_borrowChecksSem`, `castSumToPair_externFnBodySound`, and
   `wp_main` via `pl_adequate_unit_of_linked_pure_itree_wp`.
-/

section Adequacy

theorem flipAndBump_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl flipAndBumpDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl flipAndBumpDecl) flip_and_bump) := by
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_)
    flip_and_bump_borrow_checks
  have hmem' : fn ∈ ["cast_sum_to_pair"] := by
    have heq : (LLBCSharp.toSymbolicFunDecl flipAndBumpDecl).body.calledFuns =
        ["cast_sum_to_pair"] := by decide
    exact heq ▸ hmem
  rcases List.mem_singleton.mp hmem' with rfl
  rfl

theorem main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) := by
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_)
    main_borrow_checks
  have hmem' : fn ∈ (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns := hmem
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns,
      x = "flip_and_bump" ∨ x = "cast_sum_to_pair" := by decide
  rcases hall fn hmem' with rfl | rfl <;> rfl

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns, ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
        (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hmem
  simp only [linkedProg, safeFuns, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨_, rfl, flipAndBump_borrowChecksSem⟩
  · exact ⟨_, rfl, main_borrowChecksSem⟩

/-- Iris `.NotStuck` adequacy for `main`: combines `#compile_llbc` `BorrowChecksSem` functions,
    `castSumToPair_externFnBodySound`, and `wp_main` via `pl_adequate_unit_of_linked_pure_itree_wp`. -/
theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_unit_of_linked_pure_itree_wp
    (lp := linkedProg) (sig := mainDecl.sig)
    (by decide)
    (fun ef hef => by
      simp only [linkedProg, List.mem_singleton] at hef
      subst hef
      exact castSumToPair_wellFormed)
    safe_borrowChecksSem
    (fun [_] ef hef => by
      simp only [linkedProg, List.mem_singleton] at hef
      subst hef
      exact castSumToPair_externFnBodySound CoPset.subseteq_top)
    rfl rfl rfl main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main)
    rfl
    (wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl)
    (fun [_] => wp_main)

end Adequacy

private def externSigToStr (sig : LLBC.FunSig) : String :=
  let regionsStr :=
    if sig.regions.isEmpty then ""
    else s!"<{String.intercalate ", " (sig.regions.map fun ρ => s!"'{ρ}")}>"
  let paramsStr := String.intercalate ", " (sig.params.map fun (x, τ) => s!"{x} : {τ}")
  s!"extern fn {sig.name}{regionsStr}({paramsStr}) -> {sig.retTy};"

def example_unsafe_cast_sum_to_pair : IO Unit := do
  IO.println "=== unsafe_cast_sum_to_pair ==="
  let externStr := String.intercalate "\n" (linkedProg.externFuns.map fun ef => externSigToStr ef.sig)
  IO.println s!"LLBC:\n{externStr}\n\n{Prog.toStr safeFuns}\n"
  IO.println s!"Linked PL:\n{PL.Prog.toStr linkedProg.toPLProg}\n"

end LeanDev.LLBC.UnsafeCastSumToPair
