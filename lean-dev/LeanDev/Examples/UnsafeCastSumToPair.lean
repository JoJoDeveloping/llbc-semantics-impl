import LeanDev.Examples.Utils
import LeanDev.LinkedProg

namespace LeanDev.LLBC.UnsafeCastSumToPair

open LeanDev.LLBC Ergonomics
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

/-!
# Case Study: Unsafe Mutable Borrow Cast `&'0 mut (int + int) → &'0 mut (int × int)`

Verifies an external `PL` pointer cast linked against borrow-checked safe `LLBC` clients, down to a
closed Iris `.NotStuck` adequacy theorem (`main_adequate`), modeled directly in pure `HLLC` using the
first-class `.ub` primitive (with zero `.magic` or `MagicSpecs` tables):

- **Physical layout (`PL` / `LLBCInv`)**: In `PL`, booleans are `0`/`1`, so `Left(x)` and `Right(x)`
  in `int + int` occupy two cells `[0, x]` and `[1, x]` (`sizeof = 2`, zero trailing padding) —
  identical to `(0, x)` and `(1, x)` in `int × int`. Thus `cast_sum_to_pair` is `ret := copy p`.
- **Direct `HLLC` specification (`castSumToPairHLLCBody` & `castBackVal`)**: Forward `cast_sum_to_pair`
  maps `inl x ↦ ((0, x), castBackVal)` and `inr x ↦ ((1, x), castBackVal)`. Backward `castBackVal`
  maps `(0, y) ↦ inl y` and `(1, y) ↦ inr y`, and hits `.ub` on any invalid tag (`tag ∉ {0, 1}`),
  reducing `HLLC.Iris.wp` to `|={E}=> False` and precluding representation UB when the borrow ends.

### File Organization
- **Definitions**: External `PL` cast, direct `HLLC` model (`castBackVal`, `castSumToPairHLLCBody`),
  safe `LLBC` clients (`flip_and_bump`, `main`), and `HLLC` translation (`prog_hllc`).
- **1. Ghost Updates**: View shifts retyping `u ↦anon (.borrowMut ℓ v)` inside `LLBCInv` between
  `Left/Right x` and `(0/1, x)`.
- **2. Unsafe `PL` Implementation Matches `HLLC` Spec**: `PL.Iris` body WP, backward
  `ConcreteAbsInterpG` (eliminating `wp_ub` on invalid tags), and `castSumToPair_externFnBodySound`.
- **3. High-Level `HLLC` Weakest Preconditions & UB Preclusion**: Functional `HLLC.Iris.wp` specs
  for `flip_and_bump`, `main`, and UB-preclusion for invalid tags (`tag ∉ {0, 1}`).
- **4. Connecting to Adequacy**: Borrow-checking, `HLLC` typing, and closed `.NotStuck` adequacy
  (`main_adequate`) via `pl_adequate_unit_of_linked_pure_hllc_wp`.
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

/-- Backward closure returned by `cast_sum_to_pair`: valid tags `0` and `1` reconstruct `Left(y)`
    and `Right(y)`, whereas any invalid tag (`tag ∉ {0, 1}`) evaluates `.ub` (`|={E}=> False`). -/
def castBackVal : HLLC.Val :=
  .lam "pair_out"
    (.ite (.binop .eq (.fst (.var "pair_out")) (.int 0))
      (.inl (.snd (.var "pair_out")))
      (.ite (.binop .eq (.fst (.var "pair_out")) (.int 1))
        (.inr (.snd (.var "pair_out")))
        .ub))

/-- Direct `HLLC` body for `cast_sum_to_pair`: maps `inl x ↦ ((0, x), castBackVal)` and
    `inr x ↦ ((1, x), castBackVal)`. -/
def castSumToPairHLLCBody : HLLC.Expr :=
  .matchSum (.var (LLBCSharp.progVar "p"))
    "x" (.pair (.pair (.int 0) (.var "x")) (.val castBackVal))
    "x" (.pair (.pair (.int 1) (.var "x")) (.val castBackVal))

def castSumToPairExtern : ExternFun :=
  { sig := castSumToPairSig
    hllcBody? := some castSumToPairHLLCBody
    plDecl := castSumToPairPLDecl }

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

def linkedProg : LinkedProg :=
  { safeFuns := safeFuns, externFuns := [castSumToPairExtern] }

/-- Unsimplified `HLLC` translation of `safeFuns`, synthesized against `castSumToPairSig`'s symbolic stub. -/
def safeHLLCRaw : HLLC.Prog :=
  eval_some% (LLBCSharp.translateProgAux? linkedProg.toSymbolicProg [] 200 (LLBCSharp.toSymbolicProg safeFuns))

/-- Simplified `HLLC` program (`safeFuns` + `castSumToPairHLLCBody`) used for WP proofs. -/
def prog_hllc : HLLC.Prog := HLLC.simplifyProg (linkedProg.toHLLCProgRaw safeHLLCRaw)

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
## 2. Unsafe `PL` Implementation Matches `HLLC` Spec (`ExternFnBodySound`)

Verifies `castSumToPairExtern` against `castSumToPairHLLCBody` (under `HLLC.Iris.MagicSpecs.empty`):
1. `wp_castSumToPair_pl_body` steps `ret := copy p; return` in `PL.Iris`.
2. `castBack_concreteAbsInterpG` establishes `ConcreteAbsInterpG` for `castBackVal`: when the caller
   ends the `&mut (int × int)` borrow on `(tag, y)`, any `tag ∉ {0, 1}` steps `castBackVal (tag, y)`
   to `.ub` (`|={E}=> False`), while tags `0` and `1` ghost-retype `(0/1, y)` back to `Left/Right y`.
3. `castSumToPair_externFnBodySound` combines forward ghost retyping with (1) and (2) via
   `externFnBodySound_of_hllcBody`.
-/

section UnsafeImplMatchesHLLCSpec

theorem castSumToPair_wellFormed : castSumToPairExtern.WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_, ?_⟩
  · decide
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

/-- Exact evaluation of `HLLC.Iris.wpWith MSpecs E prog (castBackVal (tag, y)) Ψ`:
    `0 ↦ Left(y)`, `1 ↦ Right(y)`, and `tag ∉ {0, 1} ↦ |={E}=> False` via `wpWith_ub`. -/
theorem wpWith_app_castBackVal {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : HLLC.Iris.MagicSpecs GF) (E : CoPset) (prog : HLLC.Prog) (tag y : Int)
    (Ψ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog
        (.app (.val castBackVal) (.val (.pair (.lit (.int tag)) (.lit (.int y))))) Ψ =
      if tag = 0 then iprop(|={E}=> Ψ (.val (.inl (.lit (.int y)))))
      else if tag = 1 then iprop(|={E}=> Ψ (.val (.inr (.lit (.int y)))))
      else iprop(|={E}=> False) := by
  dsimp only [castBackVal, HLLC.Expr.int, HLLC.Expr.lit]
  rw [HLLC.Iris.wpWith_app_val]
  simp only [HLLC.Expr.subst, beq_self_eq_true, ↓reduceIte]
  rw [HLLC.Iris.wpWith_ite, HLLC.Iris.wpWith_binop, HLLC.Iris.wpWith_fst_val, HLLC.Iris.bindVal_val,
    HLLC.Iris.fupd_wpWith, HLLC.Iris.wpWith_val, HLLC.Iris.bindVal_val]
  dsimp only [HLLC.evalBinOp]
  by_cases h0 : tag = 0
  · subst h0
    simp only [↓reduceIte, decide_true, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_idem_eq,
      HLLC.Iris.wpWith_inl, HLLC.Iris.wpWith_snd_val]
  · simp only [h0, ↓reduceIte, decide_false, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith]
    rw [HLLC.Iris.wpWith_ite, HLLC.Iris.wpWith_binop, HLLC.Iris.wpWith_fst_val, HLLC.Iris.bindVal_val,
      HLLC.Iris.fupd_wpWith, HLLC.Iris.wpWith_val, HLLC.Iris.bindVal_val]
    dsimp only [HLLC.evalBinOp]
    by_cases h1 : tag = 1
    · subst h1
      simp only [↓reduceIte, decide_true, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_idem_eq,
        HLLC.Iris.wpWith_inr, HLLC.Iris.wpWith_snd_val]
    · simp only [h1, ↓reduceIte, decide_false, HLLC.Iris.bindVal_val,
        HLLC.Iris.wpWith_ub, HLLC.Iris.fupd_idem_eq]

/-- Backward region-abstraction interpretation (`ConcreteAbsInterpG`) for `castBackVal` against
    `HLLC.Iris.MagicSpecs.empty`: when `(tag, y)` is passed at `endAbs`, invalid tags (`tag ∉ {0, 1}`)
    reduce `Hwp` to `|={E}=> False` (discharged by `imod Hwp; iexfalso`), while valid tags `0` and `1`
    ghost-retype `(0/1, y) ↦ Left/Right y` in `LLBCInv` and close `Ψ`. -/
private theorem castBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) (prog_raw : HLLC.Prog) (ℓ_pl : LLBC.Loan) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ { mspecs := HLLC.Iris.MagicSpecs.empty } E prog_raw
        [(ℓ_pl, .pair .int .int)] [(ℓ_pl, .sum .int .int)] [] [] castBackVal Bool.true := by
  letI : HLLC.Iris.HasMagicSpecs GF := { mspecs := HLLC.Iris.MagicSpecs.empty }
  iintro #Hinv
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplitl []
  · ipureintro; exact ⟨"pair_out", _, rfl⟩
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Ψ %hlen_l Hwp Hmut _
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
        dsimp only [HLLC.Iris.wpM, HLLC.Iris.HasMagicSpecs.mspecs, LLBCSharp.mkTupleVal]
        rw [wpWith_app_castBackVal]
        by_cases h0 : tag = 0
        · subst h0
          simp only [↓reduceIte]
          iintro Hwp
          imod (llbcInv_retype_anon_borrowMut_pair_to_left hsub) $$ Hinv Hanon_out with Hanon_sum
          imod Hwp with HΨ
          imodintro
          iexists [.inl (.lit (.int y))]
          isplitl []; · ipureintro; rfl
          dsimp only [LLBCSharp.mkTupleVal, LLBCSharp.IrisWP.absMutBorrowOutputs,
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
            simp only [h0, ↓reduceIte]
            iintro Hwp
            imod (llbcInv_retype_anon_borrowMut_pair_to_right hsub) $$ Hinv Hanon_out with Hanon_sum
            imod Hwp with HΨ
            imodintro
            iexists [.inr (.lit (.int y))]
            isplitl []; · ipureintro; rfl
            dsimp only [LLBCSharp.mkTupleVal, LLBCSharp.IrisWP.absMutBorrowOutputs,
              LLBCSharp.IrisWP.rawShrTokBag, id_eq]
            iframe HΨ
            isplitl [Hanon_sum]
            · isplitl [Hanon_sum]
              · iexists u_pl, (.right (.lit (.int y)) .int)
                iframe Hanon_sum
                ipureintro; exact .right (.int y) rfl
              · ipureintro; trivial
            · ipureintro; trivial
          · simp only [h0, h1, ↓reduceIte]
            iintro Hwp
            imod Hwp
            iexfalso
            iexact Hwp

/-- Soundness of `castSumToPairExtern` against `castSumToPairHLLCBody` (`ExternFnBodySound` under
    `HLLC.Iris.MagicSpecs.empty`): unfolds the `HLLC` `.call` via `externFnBodySound_of_hllcBody`,
    evaluates the pure `.matchSum`, ghost-retypes `u_in ↦anon .borrowMut ℓ_pl (Left/Right x)` to
    `(0/1, x)` in `LLBCInv`, steps `ret := copy p; return`, and packages `castBack_concreteAbsInterpG`. -/
theorem castSumToPair_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ExternFnBodySound st E linkedProg (linkedProg.toHLLCProgRaw safeHLLCRaw)
      (HLLC.Iris.MagicSpecs.empty (GF := GF)) castSumToPairExtern := by
  refine externFnBodySound_of_hllcBody (body := castSumToPairHLLCBody) rfl ?_
  letI : HLLC.Iris.HasMagicSpecs GF := { mspecs := HLLC.Iris.MagicSpecs.empty }
  intro i hi_fn hi_fd u_anons hl_llbc hl_hvs hl_u htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls
    simpa [hi_fd, castSumToPairExtern, castSumToPairSig, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases x : i.arg_pls with _ | ⟨v, _ | _⟩ <;> simp_all
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases x : i.arg_llbcs with _ | ⟨v, _ | _⟩ <;> simp_all [castSumToPairExtern, castSumToPairSig]
  obtain ⟨hv_arg, hhv_arg⟩ : ∃ hv, i.arg_hvs = [hv] := by
    rcases x : i.arg_hvs with _ | ⟨hv, _ | _⟩ <;> simp_all [castSumToPairExtern, castSumToPairSig]
  obtain ⟨u_in, hu_in⟩ : ∃ u, u_anons = [u] := by
    rcases x : u_anons with _ | ⟨u, _ | _⟩ <;> simp_all [castSumToPairExtern, castSumToPairSig]
  rw [hv_arg_llbc, hhv_arg] at htm hshr
  dsimp only [castSumToPairExtern, castSumToPairSig, SumIntInt, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.toSymbolicTy, List.map, List.zip_cons_cons, List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    cases htm₀ with
    | plain hnb _ => cases hnb
    | @«mut» _ _ ℓ_pl v_in_llbc _ _ hplain_in =>
      have hshr_nil : i.shrArgs = [] := by
        rcases hx : i.shrArgs with _ | ⟨_, _⟩
        · rfl
        · rw [hx] at hshr; cases hshr
      rw [hvs_in, hv_arg_llbc, hu_in, hhv_arg, hshr_nil]
      dsimp only [castSumToPairExtern, castSumToPairSig, castSumToPairPLDecl,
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
      iintro ⟨⟨%a, %hvs_eq, #Haddr⟩, Hanon⟩
      subst hvs_eq
      irevert Hblocks
      simp only [List.zip_cons_cons, List.zip_nil_left, List.append_nil]
      iintro Hblocks
      iapply _root_.Iris.fupd_wp
      cases hplain_in with
      | left hx hsz₁ =>
        cases hx with
        | int x =>
          have hsub₁ :
              castSumToPairHLLCBody.substMany
                ((List.map Prod.fst
                  (List.map (fun x => (LLBCSharp.progVar x.1, LLBCSharp.eraseTySharp x.2))
                    (List.map (fun x => (x.1, LLBCSharp.toSymbolicTy x.2)) [("p", Ty.refMut 0 SumIntInt)]))).zip
                  [.inl (.lit (.int x))]) =
              .matchSum (.val (.inl (.lit (.int x))))
                "x" (.pair (.pair (.int 0) (.var "x")) (.val castBackVal))
                "x" (.pair (.pair (.int 1) (.var "x")) (.val castBackVal)) := rfl
          irevert Hwp
          dsimp only [HLLC.Iris.wpM, HLLC.Iris.HasMagicSpecs.mspecs]
          rw [hsub₁, HLLC.Iris.wpWith_matchSum_inl]
          simp only [HLLC.Expr.subst, beq_self_eq_true, ↓reduceIte]
          rw [HLLC.Iris.wpWith_pair, HLLC.Iris.wpWith_pair_val, HLLC.Iris.bindVal_val,
            HLLC.Iris.fupd_wpWith, HLLC.Iris.wpWith_val, HLLC.Iris.bindVal_val,
            HLLC.Iris.fupd_idem_eq]
          iintro Hfupd_Ψ
          imod (llbcInv_retype_anon_borrowMut_left_to_pair_gen hsub hsz₁) $$ Hinv Hanon with Hanon_pair
          imodintro
          iapply (wp_castSumToPair_pl_body (st := st) (E := E) (a := a)
            (Φ := LLBCSharp.IrisWP.funSpecPost E i) hp hret) $$ Hret_sz Hret_sl Hblocks
          iintro !>
          unfold LLBCSharp.IrisWP.funSpecPost
          rw [hi_fd, hv_arg_llbc, hshr_nil]
          dsimp [castSumToPairExtern, castSumToPairSig, SumIntInt, PairIntInt,
            LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
            LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
          iexists (.borrowMut ℓ_pl (.pair (.lit (.int 0)) (.lit (.int x)))), u_in,
            (.pair (.lit (.int 0)) (.lit (.int x))), [castBackVal], []
          isplitl []
          · ipureintro
            exact ⟨rfl, rfl, rfl, .mut rfl (.pair (.int 0) (.int x)), rfl, .nil⟩
          isplitl []
          · dsimp only [LLBC.Iris.HasValConcretizes]
            iexists a
            isplitl []; · ipureintro; rfl
            iexact Haddr
          isplitl [Hanon_pair]; · iexact Hanon_pair
          isplitl []; · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
          isplitl [Hfupd_Ψ]; · dsimp only [LLBCSharp.mkTupleVal]; iexact Hfupd_Ψ
          dsimp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt]
          isplitr []
          · rw [show List.flatMap (fun q => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
                ((List.map (fun x => (x.1, LLBCSharp.toSymbolicTy x.2))
                  [("p", Ty.refMut 0 (Ty.int.sum Ty.int))]).zip
                  [Val.borrowMut ℓ_pl _]) = [(ℓ_pl, .sum .int .int)] from rfl,
              List.map_nil]
            simp only [Bool.not_false]
            iapply (castBack_concreteAbsInterpG hsub _ ℓ_pl) $$ Hinv
          · ipureintro; trivial
      | right hx hsz₀ =>
        cases hx with
        | int x =>
          have hsub₁ :
              castSumToPairHLLCBody.substMany
                ((List.map Prod.fst
                  (List.map (fun x => (LLBCSharp.progVar x.1, LLBCSharp.eraseTySharp x.2))
                    (List.map (fun x => (x.1, LLBCSharp.toSymbolicTy x.2)) [("p", Ty.refMut 0 SumIntInt)]))).zip
                  [.inr (.lit (.int x))]) =
              .matchSum (.val (.inr (.lit (.int x))))
                "x" (.pair (.pair (.int 0) (.var "x")) (.val castBackVal))
                "x" (.pair (.pair (.int 1) (.var "x")) (.val castBackVal)) := rfl
          irevert Hwp
          dsimp only [HLLC.Iris.wpM, HLLC.Iris.HasMagicSpecs.mspecs]
          rw [hsub₁, HLLC.Iris.wpWith_matchSum_inr]
          simp only [HLLC.Expr.subst, beq_self_eq_true, ↓reduceIte]
          rw [HLLC.Iris.wpWith_pair, HLLC.Iris.wpWith_pair_val, HLLC.Iris.bindVal_val,
            HLLC.Iris.fupd_wpWith, HLLC.Iris.wpWith_val, HLLC.Iris.bindVal_val,
            HLLC.Iris.fupd_idem_eq]
          iintro Hfupd_Ψ
          imod (llbcInv_retype_anon_borrowMut_right_to_pair_gen hsub hsz₀) $$ Hinv Hanon with Hanon_pair
          imodintro
          iapply (wp_castSumToPair_pl_body (st := st) (E := E) (a := a)
            (Φ := LLBCSharp.IrisWP.funSpecPost E i) hp hret) $$ Hret_sz Hret_sl Hblocks
          iintro !>
          unfold LLBCSharp.IrisWP.funSpecPost
          rw [hi_fd, hv_arg_llbc, hshr_nil]
          dsimp [castSumToPairExtern, castSumToPairSig, SumIntInt, PairIntInt,
            LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
            LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
          iexists (.borrowMut ℓ_pl (.pair (.lit (.int 1)) (.lit (.int x)))), u_in,
            (.pair (.lit (.int 1)) (.lit (.int x))), [castBackVal], []
          isplitl []
          · ipureintro
            exact ⟨rfl, rfl, rfl, .mut rfl (.pair (.int 1) (.int x)), rfl, .nil⟩
          isplitl []
          · dsimp only [LLBC.Iris.HasValConcretizes]
            iexists a
            isplitl []; · ipureintro; rfl
            iexact Haddr
          isplitl [Hanon_pair]; · iexact Hanon_pair
          isplitl []; · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
          isplitl [Hfupd_Ψ]; · dsimp only [LLBCSharp.mkTupleVal]; iexact Hfupd_Ψ
          dsimp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt]
          isplitr []
          · rw [show List.flatMap (fun q => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
                ((List.map (fun x => (x.1, LLBCSharp.toSymbolicTy x.2))
                  [("p", Ty.refMut 0 (Ty.int.sum Ty.int))]).zip
                  [Val.borrowMut ℓ_pl _]) = [(ℓ_pl, .sum .int .int)] from rfl,
              List.map_nil]
            simp only [Bool.not_false]
            iapply (castBack_concreteAbsInterpG hsub _ ℓ_pl) $$ Hinv
          · ipureintro; trivial

end UnsafeImplMatchesHLLCSpec

/-!
## 3. High-Level `HLLC` Weakest Preconditions & UB Preclusion

Functional `HLLC.Iris.wp` (`HLLC_WP[prog_hllc]`) specifications on the simplified `HLLC` program
`prog_hllc`, completely independent of `PL` pointers, `LLBCInv`, or `MagicSpecs`:
- Client specs `wp_flip_and_bump_left`, `wp_flip_and_bump_right`, `wp_flip_and_bump`, and `wp_main`,
  discharged directly by `wp_call` and `wp_pures`.
- UB-preclusion (`castBack_invalid_tag_wp_eq_fupd_false` and `castBack_tag_two_not_provable`),
  showing that ending the cast borrow with any `tag ∉ {0, 1}` hits `.ub` and collapses `wp` to
  `|={E}=> False`.
-/

section HighLevelWPs

open LeanDev.HLLC.Iris

theorem wp_flip_and_bump_left {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (x : Int) :
    ⊢@{IProp GF} HLLC_WP[prog_hllc]
      (.call "flip_and_bump" [.val (.inl (.int x))]) @ E
      {{ r, ⌜∃ back : HLLC.Val, r = .val (.pair .unit back) ∧
        (⊢@{IProp GF} HLLC_WP[prog_hllc] (.app (.val back) .unit) @ E
          {{ r', ⌜r' = .val (.inr (.int (x + 10)))⌝ }})⌝ }} := by
  wp_call
  wp_call
  wp_pures
  refine (pure_intro ⟨_, rfl, ?_⟩).trans fupd_intro
  wp_pures

theorem wp_flip_and_bump_right {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (x : Int) :
    ⊢@{IProp GF} HLLC_WP[prog_hllc]
      (.call "flip_and_bump" [.val (.inr (.int x))]) @ E
      {{ r, ⌜∃ back : HLLC.Val, r = .val (.pair .unit back) ∧
        (⊢@{IProp GF} HLLC_WP[prog_hllc] (.app (.val back) .unit) @ E
          {{ r', ⌜r' = .val (.inl (.int (x * 2)))⌝ }})⌝ }} := by
  wp_call
  wp_call
  wp_pures
  refine (pure_intro ⟨_, rfl, ?_⟩).trans fupd_intro
  wp_pures

theorem wp_flip_and_bump {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (v : Sum Int Int) :
    ⊢@{IProp GF} HLLC_WP[prog_hllc]
      (.call "flip_and_bump" [.val (match v with | .inl x => .inl (.int x) | .inr x => .inr (.int x))]) @ E
      {{ r, ⌜∃ back : HLLC.Val, r = .val (.pair .unit back) ∧
        (⊢@{IProp GF} HLLC_WP[prog_hllc] (.app (.val back) .unit) @ E
          {{ r', ⌜r' = .val (match v with
            | .inl x => .inr (.int (x + 10))
            | .inr x => .inl (.int (x * 2)))⌝ }})⌝ }} := by
  cases v with
  | inl x => exact wp_flip_and_bump_left E x
  | inr x => exact wp_flip_and_bump_right E x

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_pures
  wp_apply (wp_flip_and_bump_left ⊤ 32)
  obtain ⟨back1, hv1, hback1⟩ := hv
  cases hv1
  wp_pures
  wp_apply hback1
  wp_pures
  wp_apply (wp_flip_and_bump_right ⊤ 42)
  obtain ⟨back2, hv2, hback2⟩ := hv
  cases hv2
  wp_pures
  wp_apply hback2
  wp_pures
  wp_call
  wp_pures

/-- UB-Preclusion (Iris BI equivalence): calling `castBackVal` with an invalid tag (`tag ∉ {0, 1}`)
    evaluates `.ub` and reduces `HLLC.Iris.wp` to `|={E}=> False`. -/
theorem castBack_invalid_tag_wp_eq_fupd_false {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (tag y : Int) (hne0 : tag ≠ 0) (hne1 : tag ≠ 1) (Φ : Post GF) :
    wp E prog_hllc
        (.app (.val castBackVal) (.val (.pair (.lit (.int tag)) (.lit (.int y))))) Φ ⊣⊢
      iprop(|={E}=> False) := by
  rw [HLLC.Iris.wp, wpWith_app_castBackVal]
  simp only [hne0, hne1, ↓reduceIte]
  exact .rfl

theorem castBack_tag_two_wp_eq_fupd_false {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (y : Int) (Φ : Post GF) :
    wp E prog_hllc
        (.app (.val castBackVal) (.val (.pair (.lit (.int 2)) (.lit (.int y))))) Φ ⊣⊢
      iprop(|={E}=> False) :=
  castBack_invalid_tag_wp_eq_fupd_false E 2 y (by decide) (by decide) Φ

/-- UB-Preclusion (soundness in `LLBC.Iris.LLBCS`): `castBackVal (2, y)` cannot be proved safe
    in `HLLC.Iris.wp`. -/
theorem castBack_tag_two_not_provable (hlc : HasLC) (y : Int) :
    ¬ (∀ [InvGS_gen hlc LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        wp ⊤ prog_hllc
          (.app (.val castBackVal) (.val (.pair (.lit (.int 2)) (.lit (.int y)))))
          (fun _ => iprop(⌜True⌝))) := by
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
1. `safe_borrowChecksHLLC` & `prog_well_typed`: safe client functions pass symbolic borrow-checking
   and `castSumToPairHLLCBody` is well-typed via `HasType.ub`.
2. `main_adequate`: combines `safe_borrowChecksHLLC`, `castSumToPair_externFnBodySound`, and
   `wp_main` via `pl_adequate_unit_of_linked_pure_hllc_wp`.
-/

section Adequacy

theorem safe_borrowChecksHLLC :
    List.Forall₂ (LLBCSharp.BorrowChecksHLLC linkedProg.toSymbolicProg (linkedProg.toHLLCProgRaw safeHLLCRaw))
      (LLBCSharp.toSymbolicProg safeFuns) safeHLLCRaw :=
  LLBCSharp.forall₂_borrowChecksHLLC_of_translateProgAux?
    (p_env := linkedProg.toHLLCProgRaw safeHLLCRaw) (fuel := 200) (by kernel_rfl)

private theorem castBackVal_hasType (prog : HLLC.Prog) :
    HLLC.ValHasType prog castBackVal (.fn (.pair .int .int) (.sum .int .int)) :=
  .lam (.ite
    (.binop (.fst (τ₁ := .int) (.var rfl)) (.val (.litInt 0)) .eq)
    (.inl (.snd (τ₀ := .int) (.var rfl)))
    (.ite
      (.binop (.fst (τ₁ := .int) (.var rfl)) (.val (.litInt 1)) .eq)
      (.inr (.snd (τ₀ := .int) (.var rfl)))
      .ub))

private theorem castSumToPairHLLCBody_hasType (prog : HLLC.Prog) :
    HLLC.HasType prog (castSumToPairSig.toHLLCDecl castSumToPairHLLCBody).params
      castSumToPairHLLCBody (castSumToPairSig.toHLLCDecl castSumToPairHLLCBody).retTy :=
  .matchSum (τ₀ := .int) (τ₁ := .int) (.var rfl)
    (.pair (.pair (.val (.litInt 0)) (.var rfl)) (.val (castBackVal_hasType prog)))
    (.pair (.pair (.val (.litInt 1)) (.var rfl)) (.val (castBackVal_hasType prog)))

theorem linkedProg_wellTyped : HLLC.ProgWellTyped (linkedProg.toHLLCProgRaw safeHLLCRaw) :=
  linkedProg_progWellTyped linkedProg safeHLLCRaw (by decide) safe_borrowChecksHLLC
    (fun ef hmem => by
      simp only [linkedProg, List.mem_singleton] at hmem
      subst hmem
      decide)
    (fun ef hmem body hb => by
      simp only [linkedProg, List.mem_singleton] at hmem
      subst hmem
      simp only [castSumToPairExtern, Option.some.injEq] at hb
      subst hb
      exact castSumToPairHLLCBody_hasType _)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  HLLC.simplifyProg_wellTyped linkedProg_wellTyped

/-- Closed Iris `.NotStuck` adequacy for `main`: combines safe `BorrowChecksHLLC` functions,
    `castSumToPair_externFnBodySound`, and `wp_main` via `pl_adequate_unit_of_linked_pure_hllc_wp`. -/
theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_unit_of_linked_pure_hllc_wp
    (lp := linkedProg) (safeHLLCRaw := safeHLLCRaw) (prog_hllc := prog_hllc)
    (sig := mainDecl.sig)
    (by decide)
    (fun ef hef => by
      simp only [linkedProg, List.mem_singleton] at hef
      subst hef
      exact castSumToPair_wellFormed)
    safe_borrowChecksHLLC
    (fun ef hmem body hb => by
      simp only [linkedProg, List.mem_singleton] at hmem
      subst hmem
      simp only [castSumToPairExtern, Option.some.injEq] at hb
      subst hb
      exact castSumToPairHLLCBody_hasType _)
    (.inr rfl)
    (fun [_] ef hef => by
      simp only [linkedProg, List.mem_singleton] at hef
      subst hef
      exact castSumToPair_externFnBodySound CoPset.subseteq_top)
    rfl rfl rfl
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
  IO.println s!"Translated HLLC:\n{HLLC.Prog.toStr prog_hllc}\n"
  IO.println s!"Linked PL:\n{PL.Prog.toStr linkedProg.toPLProg}\n"

end LeanDev.LLBC.UnsafeCastSumToPair
