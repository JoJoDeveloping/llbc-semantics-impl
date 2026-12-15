import LeanDev.LinkedProg
import LeanDev.LLBCSharp.SpecE
import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils
import LeanDev.UnsafeAutomation
import LeanDev.Examples.Lib.AtomicMutex

namespace LeanDev.LLBC.UnsafeAtomicAndMutex

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp (SpecE SpecCall SpecRetShape)
open LeanDev.LLBCSharp.IrisWP
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

/-!
# Concurrency: `AtomicI32` and Spin-Locked `Mutex<T>` (`UnsafeAtomicAndMutex.lean`)

Implements and verifies two thread-safe (`Sync`) interior-mutability abstractions on top of
VerusBelt `UnsafeCell<T>` (`PCellF`, `P_pcell`, `UnsafeCellPermSem`), cross-thread
`CancelableInvariant.cinv`, 1-step `PL` atomics (`atomicLoad`, `atomicStore`, `cas`),
and logically-atomic `MagicSpecs.ofAtomic`:

1. **Reusable Ghost State (`AtomicMutexGpreS`, `AtomicMutexS`)**:
   Imported from `LeanDev.Examples.Lib.AtomicMutex` (`LeanDev.LLBC.MutexLib`).
2. **Part A — `AtomicI32` (`Sync` + `Send` + Logically Atomic `MagicSpecs.ofAtomic`)**:
   Re-exported from `LeanDev.LLBC.MutexLib`, with a safe client opening `inv userN` (`userN ## syncN`)
   inside the `(E \ ↑syncN, ∅)` logical AU.
3. **Part B — Reusable Spin-Locked `Mutex<T>` (`unsafe impl Sync` when `T : Send`)**:
   Re-exported from `LeanDev.LLBC.MutexLib`, with a safe client mutating through `&Mutex<Int>`
   twice with end-to-end Iris `.NotStuck` adequacy.
-/

open LeanDev.LLBC.MutexLib

export LeanDev.LLBC.MutexLib (
  AtomicModelF MutexF AtomicMutexGpreS AtomicMutexS
  instLLBCBaseGpreS_AtomicMutexS instAtomicMutexGpreS_AtomicMutexS
  atomicAuth atomicModel instTimelessAtomicAuth instTimelessAtomicModel
  atomic_alloc atomic_agree atomic_update atomicModel_excl
  mutexGhost mutexModel mutexLocked mutexPark
  instTimelessMutexGhost instTimelessMutexPark
  mutexGhost_valid mutexGhost_agree mutexGhost_one_l mutexGhost_combine
  mutexGhost_split mutexGhost_update
  mutexPark_valid mutexPark_agree mutexPark_one_l mutexPark_combine mutexPark_update
  mutex_alloc
  atomicI32Spec atomicSyncInv instTimelessAtomicSyncInv atomicSemAdtEntry
  unsafeCellPermSem instTimelessUnsafeCellPermSemLocal unsafeCellPermSem_send
  mutexSpec mutexSyncInv instTimelessMutexSyncInv mutexSemAdtEntry
  atomicMutexAdtEnv atomicMutexAdtEnv_wf
  evalAdtSpecSem_atomicI32 evalAdtSpecSem_mutex
  chosenAtomicMutexGpreS dynAtomicMutexAdtEnv dynAtomicMutexAdtEnv_wf dynAtomicMutexAdtEnv_eq
  atomicNewSig atomicIntoInnerSig atomicLoadSig atomicStoreSig atomicCasSig
  atomicNewPLDecl atomicIntoInnerPLDecl atomicLoadPLDecl atomicStorePLDecl atomicCasPLDecl
  atomicNewFn atomicIntoInnerFn atomicLoadFn atomicStoreFn atomicCasFn
  atomicNewExtern atomicIntoInnerExtern atomicLoadExtern atomicStoreExtern atomicCasExtern
  atomicExternFuns atomicExternFuns_wf
  atomicLifeHoare atomicAtomicSpec atomicLifeSpecs atomicOpSpecs atomicMagicSpecs
  atomicNew_sound atomicIntoInner_sound atomicLoad_sound atomicStore_sound atomicCas_sound
  mutexNewSig mutexIntoInnerSig mutexCallbackSig mutexWithLockSig
  mutexNewPLDecl mutexIntoInnerPLDecl mutexWithLockPLDecl
  mutexNewSem mutexIntoInnerSem mutexWithLockSem
  mutexNewExtern mutexIntoInnerExtern mutexWithLockExtern
  mutexNewExtern_wf mutexIntoInnerExtern_wf mutexWithLockExtern_wf
  mutexLifeHoare mutexAtomicSpec mutexLifeSpecs mutexOpSpecs mutexMagicSpecs
  atomicMutexMagicSpecs
  shrValCells_mutex_elim shrValCells_mutex_intro shrArg_mutex_elim mutex_cinvs_lk_acc
  llbcShrLeaves_eq_nil_of_ownPlain llbcShrLeaves_eq_nil_of_hasBorrows llbcLoansAt_eq_nil_of_hasBorrows
  mutexSpec_hasBorrows_eq mutexSpec_hasMutBorrows
  mutexNew_sound mutexIntoInner_sound wp_mutex_spin_loop
  tyMatchesLLBC_sizeof_eq shrTokAt_eq_nil_of_shrTokMatch llbcShrLeaves_hasRef_false_of_hasProjTy_false
  shrTokAt_cons_ne llbcLoansAt_refMut_ne rawShrTokBag_cons
  mutexWithLock_sound
)

/-! ## Section 5: Safe `LLBC` Clients, Client Invariants, and End-to-End `PL` Adequacy -/

section ClientsAndAdequacy

/-! ### Part 1: Safe `AtomicI32` Client + `userN ⊥ syncN` Invariant + `atomic_main_adequate` -/

def A1_AM : TypedVar := Var.of "a1" (.adt atomicI32Spec)
def R1_AM : TypedVar := Var.of "r1" (.ref 0 (.adt atomicI32Spec))
def V1_AM : TypedVar := Var.of "v1" .int
def U_AM : TypedVar := Var.of "u" .unit
def OK1_AM : TypedVar := Var.of "ok1" .bool
def OK2_AM : TypedVar := Var.of "ok2" .bool
def V2_AM : TypedVar := Var.of "v2" .int
def A2_AM : TypedVar := Var.of "a2" (.adt atomicI32Spec)
def V3_AM : TypedVar := Var.of "v3" .int
def C_AM : TypedVar := Var.of "c" .bool
def RET_AM : TypedVar := Var.of "ret" .unit

def atomicMainDecl : LLBC.FunDecl :=
  { name := "atomic_main"
    regions := []
    params := []
    locals := [A1_AM.decl, R1_AM.decl, V1_AM.decl, U_AM.decl,
               OK1_AM.decl, OK2_AM.decl, V2_AM.decl, A2_AM.decl, V3_AM.decl, C_AM.decl]
    retVar := RET_AM
    retTy := .unit
    body := seq [
      call A1_AM "atomic_new" [i 10],
      R1_AM.assign_to (A1_AM.borrowed Shr),
      call V1_AM "atomic_load" [R1_AM.moved],
      C_AM.assign_to (V1_AM.copied.eq (i 10)),
      assert_ C_AM.copied,
      R1_AM.assign_to (A1_AM.borrowed Shr),
      call U_AM "atomic_store" [R1_AM.moved, i 42],
      R1_AM.assign_to (A1_AM.borrowed Shr),
      call OK1_AM "atomic_cas" [R1_AM.moved, i 42, i 99],
      assert_ OK1_AM.copied,
      R1_AM.assign_to (A1_AM.borrowed Shr),
      call OK2_AM "atomic_cas" [R1_AM.moved, i 42, i 0],
      C_AM.assign_to (not OK2_AM.copied),
      assert_ C_AM.copied,
      R1_AM.assign_to (A1_AM.borrowed Shr),
      call V2_AM "atomic_load" [R1_AM.moved],
      C_AM.assign_to (V2_AM.copied.eq (i 99)),
      assert_ C_AM.copied,
      call A2_AM "atomic_new" [i 7],
      call V3_AM "atomic_into_inner" [A2_AM.moved],
      C_AM.assign_to (V3_AM.copied.eq (i 7)),
      assert_ C_AM.copied,
      RET_AM.assign_to u,
      ret
    ] }

def atomicSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [atomicMainDecl] ++ atomicExternFuns.map (fun ef => ef.sig.toSymbolicStub)

#compile_llbc (eff := SpecE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("atomic_new", LLBCSharp.wrapFnToSem atomicNewSig.toSymbolicStub atomicNewFn),
      ("atomic_into_inner", LLBCSharp.wrapFnToSem atomicIntoInnerSig.toSymbolicStub atomicIntoInnerFn),
      ("atomic_load", LLBCSharp.wrapFnToSem atomicLoadSig.toSymbolicStub atomicLoadFn),
      ("atomic_store", LLBCSharp.wrapFnToSem atomicStoreSig.toSymbolicStub atomicStoreFn),
      ("atomic_cas", LLBCSharp.wrapFnToSem atomicCasSig.toSymbolicStub atomicCasFn) ]
    fun _ => none)
  atomicSymProg (LLBCSharp.toSymbolicFunDecl atomicMainDecl)

noncomputable def atomicLinkedProg : LinkedProg SpecE :=
  { externFuns := atomicExternFuns
    safeFuns := [atomicMainDecl]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("atomic_main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl atomicMainDecl) atomic_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynAtomicMutexAdtEnv
    adtEnv_wf := fun {_ _ _} => dynAtomicMutexAdtEnv_wf }

theorem atomic_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem atomicLinkedProg.toSymbolicProg atomicLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl atomicMainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl atomicMainDecl) atomic_main) := by
  prove_borrow_checks atomic_main_borrow_checks

/-- Client-owned namespace disjoint from internal library/ghost `LLBC.Iris.syncN`. -/
def userAtomicN : Namespace := nroot .@ "user"

theorem userAtomicN_disj_syncN : userAtomicN ## LLBC.Iris.syncN :=
  ndot_ne_disjoint nroot (by decide)

theorem userAtomicN_sub_diff_syncN :
    (↑userAtomicN : CoPset) ⊆ ⊤ \ ↑LLBC.Iris.syncN := fun x hx =>
  LawfulSet.mem_diff.mpr ⟨CoPset.subseteq_top _ hx, fun hs => userAtomicN_disj_syncN x ⟨hx, hs⟩⟩

private theorem wp_atomic_new {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] (n : Int) :
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
      (SpecE.call "atomic" "new" [.lit (.int n)] (.data (.adt "AtomicI32" .nat)))
      (fun aid : Nat => atomicModel aid n) := by
  erw [MagicSpecs.wp_specE_call]
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains]
  simp only [↓reduceIte, atomicMagicSpecs, atomicLifeSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  erw [show atomicLifeHoare ⟨"atomic", "new", [.lit (.int n)], none, .data (.adt "AtomicI32" .nat)⟩ =
      { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (aid : Nat) => atomicModel aid n } from rfl]
  simp only [_root_.true_or, ↓reduceIte]
  imodintro
  iexists ()
  isplit; · ipureintro; trivial
  iintro %aid Haid
  imodintro
  iexact Haid

private theorem wp_atomic_into_inner {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] (aid : Nat) (n : Int) :
    atomicModel aid n -∗
      LeanDev.ITree.Iris.wp (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
        (SpecE.call "atomic" "into_inner" [.adt "AtomicI32" (.nat aid)] (.data .int))
        (fun r : Int => iprop(⌜r = n⌝)) := by
  iintro Haid
  erw [MagicSpecs.wp_specE_call]
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains]
  simp only [↓reduceIte, atomicMagicSpecs, atomicLifeSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  erw [show atomicLifeHoare ⟨"atomic", "into_inner", [.adt "AtomicI32" (.nat aid)], none, .data .int⟩ =
      { Idx := Int, Pre := fun n => atomicModel aid n, Post := fun n (r : Int) => iprop(⌜r = n⌝) } from rfl]
  simp only [_root_.or_true, ↓reduceIte]
  imodintro
  iexists n
  iframe Haid
  iintro %r %hr
  imodintro
  ipureintro; exact hr

private theorem wp_user_atomic_load {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF]
    (aid gid : Nat) (cur : Int) :
    _root_.Iris.inv userAtomicN
        iprop(∃ n : Int, atomicModel aid n ∗ mutexModel gid (.lit (.int n))) -∗
      mutexGhost gid (1 : Qp).half (some (.lit (.int cur))) -∗
      LeanDev.ITree.Iris.wp (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
        (SpecE.call "atomic" "load" [.adt "AtomicI32" (.nat aid)] (.data .int))
        (fun r : Int => iprop(⌜r = cur⌝ ∗ mutexGhost gid (1 : Qp).half (some (.lit (.int cur))))) := by
  iintro #HuserInv Hgh_loc
  erw [MagicSpecs.wp_specE_call]
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains]
  simp only [↓reduceIte, atomicMagicSpecs, atomicOpSpecs, MagicSpecs.ofAtomic]
  have hne_ld : ¬ (("load" : String) = "new" ∨ "load" = "into_inner") := by decide
  simp only [hne_ld, ↓reduceIte]
  erw [show atomicAtomicSpec ⟨"atomic", "load", [.adt "AtomicI32" (.nat aid)], none, .data .int⟩ =
      { Idx := Int, Pre := fun n => atomicModel aid n,
        Post := fun n (r : Int) => iprop(⌜r = n⌝ ∗ atomicModel aid n) } from rfl]
  imodintro
  imod (_root_.Iris.inv_acc userAtomicN_sub_diff_syncN) $$ HuserInv with ⟨Hinv, Hclose_inv⟩
  icases Hinv with ⟨%n, >Haid, >Hmod_inv⟩
  icases mutexGhost_agree $$ Hmod_inv Hgh_loc with %heq_hv
  injection heq_hv with heq_hv'
  injection heq_hv' with heq_lit
  injection heq_lit with hn_eq
  subst n
  imod _root_.Iris.fupd_mask_subseteq LawfulSet.empty_subset with Hback_empty
  imodintro
  iexists cur
  iframe Haid
  iintro %r ⟨%hr_eq, Haid'⟩
  imod Hback_empty
  imod Hclose_inv $$ [Haid' Hmod_inv]
  · iintro !>; iexists cur; iframe Haid' Hmod_inv
  imodintro; imodintro
  isplit; · ipureintro; exact hr_eq
  · iexact Hgh_loc

private theorem wp_user_atomic_store {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF]
    (aid gid : Nat) (cur v_new : Int) :
    _root_.Iris.inv userAtomicN
        iprop(∃ n : Int, atomicModel aid n ∗ mutexModel gid (.lit (.int n))) -∗
      mutexGhost gid (1 : Qp).half (some (.lit (.int cur))) -∗
      LeanDev.ITree.Iris.wp (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
        (SpecE.call "atomic" "store" [.adt "AtomicI32" (.nat aid), .lit (.int v_new)] (.data .unit))
        (fun _ : Unit => mutexGhost gid (1 : Qp).half (some (.lit (.int v_new)))) := by
  iintro #HuserInv Hgh_loc
  erw [MagicSpecs.wp_specE_call]
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains]
  simp only [↓reduceIte, atomicMagicSpecs, atomicOpSpecs, MagicSpecs.ofAtomic]
  have hne_st : ¬ (("store" : String) = "new" ∨ "store" = "into_inner") := by decide
  simp only [hne_st, ↓reduceIte]
  erw [show atomicAtomicSpec
      ⟨"atomic", "store", [.adt "AtomicI32" (.nat aid), .lit (.int v_new)], none, .data .unit⟩ =
      { Idx := Int, Pre := fun old => atomicModel aid old,
        Post := fun _ (_ : Unit) => atomicModel aid v_new } from rfl]
  imodintro
  imod (_root_.Iris.inv_acc userAtomicN_sub_diff_syncN) $$ HuserInv with ⟨Hinv, Hclose_inv⟩
  icases Hinv with ⟨%n, >Haid, >Hmod_inv⟩
  icases mutexGhost_agree $$ Hmod_inv Hgh_loc with %heq_hv
  injection heq_hv with heq_hv'
  injection heq_hv' with heq_lit
  injection heq_lit with hn_eq
  subst n
  ihave Hgh_full : mutexGhost (GF := GF) gid 1 (some (.lit (.int cur))) $$ [Hmod_inv Hgh_loc]
  · have hcomb := mutexGhost_combine (GF := GF) (mid := gid)
      (q₁ := (1 : Qp).half) (q₂ := (1 : Qp).half) (st := some (.lit (.int cur)))
    rw [Qp.half_add_half] at hcomb
    iapply hcomb; iframe Hmod_inv Hgh_loc
  imod (mutexGhost_update (some (.lit (.int v_new)))) $$ Hgh_full with Hgh_new
  icases mutexGhost_split $$ Hgh_new with ⟨Hmod_inv', Hgh_loc'⟩
  imod _root_.Iris.fupd_mask_subseteq LawfulSet.empty_subset with Hback_empty
  imodintro
  iexists cur
  iframe Haid
  iintro %_ Haid'
  imod Hback_empty
  imod Hclose_inv $$ [Haid' Hmod_inv']
  · iintro !>; iexists v_new; iframe Haid' Hmod_inv'
  imodintro; imodintro
  iexact Hgh_loc'

private theorem wp_user_atomic_cas {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF]
    (aid gid : Nat) (cur exp des : Int) :
    _root_.Iris.inv userAtomicN
        iprop(∃ n : Int, atomicModel aid n ∗ mutexModel gid (.lit (.int n))) -∗
      mutexGhost gid (1 : Qp).half (some (.lit (.int cur))) -∗
      LeanDev.ITree.Iris.wp (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
        (SpecE.call "atomic" "cas"
          [.adt "AtomicI32" (.nat aid), .lit (.int exp), .lit (.int des)] (.data .bool))
        (fun b : Bool => iprop(⌜b = decide (cur = exp)⌝ ∗
          mutexGhost gid (1 : Qp).half (some (.lit (.int (if cur = exp then des else cur)))))) := by
  iintro #HuserInv Hgh_loc
  erw [MagicSpecs.wp_specE_call]
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains]
  simp only [↓reduceIte, atomicMagicSpecs, atomicOpSpecs, MagicSpecs.ofAtomic]
  have hne_cas : ¬ (("cas" : String) = "new" ∨ "cas" = "into_inner") := by decide
  simp only [hne_cas, ↓reduceIte]
  erw [show atomicAtomicSpec
      ⟨"atomic", "cas", [.adt "AtomicI32" (.nat aid), .lit (.int exp), .lit (.int des)], none, .data .bool⟩ =
      { Idx := Int, Pre := fun cur => atomicModel aid cur,
        Post := fun cur (b : Bool) =>
          iprop(⌜b = decide (cur = exp)⌝ ∗ atomicModel aid (if cur = exp then des else cur)) } from rfl]
  imodintro
  imod (_root_.Iris.inv_acc userAtomicN_sub_diff_syncN) $$ HuserInv with ⟨Hinv, Hclose_inv⟩
  icases Hinv with ⟨%n, >Haid, >Hmod_inv⟩
  icases mutexGhost_agree $$ Hmod_inv Hgh_loc with %heq_hv
  injection heq_hv with heq_hv'
  injection heq_hv' with heq_lit
  injection heq_lit with hn_eq
  subst n
  ihave Hgh_full : mutexGhost (GF := GF) gid 1 (some (.lit (.int cur))) $$ [Hmod_inv Hgh_loc]
  · have hcomb := mutexGhost_combine (GF := GF) (mid := gid)
      (q₁ := (1 : Qp).half) (q₂ := (1 : Qp).half) (st := some (.lit (.int cur)))
    rw [Qp.half_add_half] at hcomb
    iapply hcomb; iframe Hmod_inv Hgh_loc
  imod (mutexGhost_update (some (.lit (.int (if cur = exp then des else cur))))) $$ Hgh_full with Hgh_new
  icases mutexGhost_split $$ Hgh_new with ⟨Hmod_inv', Hgh_loc'⟩
  imod _root_.Iris.fupd_mask_subseteq LawfulSet.empty_subset with Hback_empty
  imodintro
  iexists cur
  iframe Haid
  iintro %b ⟨%hb_eq, Haid'⟩
  imod Hback_empty
  imod Hclose_inv $$ [Haid' Hmod_inv']
  · iintro !>; iexists (if cur = exp then des else cur); iframe Haid' Hmod_inv'
  imodintro; imodintro
  isplit; · ipureintro; exact hb_eq
  · iexact Hgh_loc'

theorem wp_atomic_main {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] :
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
      (atomic_main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [atomic_main, atomicNewFn, atomicLoadFn, atomicStoreFn, atomicCasFn, atomicIntoInnerFn]
  wp_apply (wp_atomic_new 10)
  iintro %aid1 Hmod_aid1
  iapply LeanDev.ITree.Iris.fupd_wp
  imod (mutex_alloc (.lit (.int 10))) with ⟨%gid, Hgh_loc, Hmod_inv, -⟩
  imod (_root_.Iris.inv_alloc userAtomicN ⊤
      iprop(∃ n : Int, atomicModel (GF := GF) aid1 n ∗ mutexModel gid (.lit (.int n))))
    $$ [Hmod_aid1 Hmod_inv] with #HuserInv
  · iintro !>; iexists 10; iframe Hmod_aid1 Hmod_inv
  imodintro
  wp_apply (wp_user_atomic_load aid1 gid 10) $$ HuserInv Hgh_loc
  iintro %v1 ⟨%hv1, Hgh_loc⟩
  subst hv1
  simp only [↓reduceIte]
  wp_apply (wp_user_atomic_store aid1 gid 10 42) $$ HuserInv Hgh_loc
  iintro %_ Hgh_loc
  wp_apply (wp_user_atomic_cas aid1 gid 42 42 99) $$ HuserInv Hgh_loc
  iintro %ok1 ⟨%hok1, Hgh_loc⟩
  have hok1_t : ok1 = true := hok1.trans rfl
  subst hok1_t
  simp only [↓reduceIte]
  wp_apply (wp_user_atomic_cas aid1 gid 99 42 0) $$ HuserInv Hgh_loc
  iintro %ok2 ⟨%hok2, Hgh_loc⟩
  have hok2_f : ok2 = false := hok2.trans rfl
  subst hok2_f
  simp only [Bool.not_false, ↓reduceIte]
  irevert Hgh_loc
  rw [show (if (99 : Int) = 42 then (0 : Int) else 99) = 99 from by decide]
  iintro Hgh_loc
  wp_apply (wp_user_atomic_load aid1 gid 99) $$ HuserInv Hgh_loc
  iintro %v2 ⟨%hv2, _⟩
  subst hv2
  simp only [↓reduceIte]
  wp_apply (wp_atomic_new 7)
  iintro %aid2 Haid2
  wp_apply (wp_atomic_into_inner aid2 7) $$ Haid2
  iintro %v3 %hv3
  subst hv3
  simp only [↓reduceIte]
  itree_steps

/-- End-to-end Iris `.NotStuck` `PL` adequacy theorem for the `AtomicI32` client,
    including opening a client invariant `userAtomicN ⊥ LLBC.Iris.syncN` inside each logical AU. -/
theorem atomic_main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "atomic_main" [])
      (initPLProgRtState atomicLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hAM : Nonempty (AtomicMutexGpreS AtomicMutexS) := ⟨instAtomicMutexGpreS_AtomicMutexS⟩
  let instAM : AtomicMutexGpreS AtomicMutexS := chosenAtomicMutexGpreS AtomicMutexS hAM
  refine pl_adequate_unit_of_linkedProg_wp_gen'
    (GF := AtomicMutexS) (lp := atomicLinkedProg) (sig := atomicMainDecl.sig)
    (by decide)
    (fun ef hef => atomicExternFuns_wf ef hef)
    (fun fd hfd => by
      extern_mem_cases
      exact ⟨_, rfl, atomic_main_borrowChecksSem⟩)
    (fun {_} _ => @atomicMutexMagicSpecs _ _ _ instAM)
    (fun {inst} ef hef => ?_)
    rfl rfl rfl atomic_main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl atomicMainDecl) atomic_main)
    rfl
    (wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl)
    (fun {_} _ => @wp_atomic_main _ _ _ instAM)
  letI : AtomicMutexGpreS AtomicMutexS := instAM
  have hadt_atomic :
      LLBC.Iris.evalAdtSpecSem (atomicLinkedProg.adtEnv (hlc := .hasLC) (GF := AtomicMutexS)) atomicI32Spec =
        atomicSemAdtEntry := by
    change LLBC.Iris.evalAdtSpecSem (dynAtomicMutexAdtEnv (hlc := .hasLC) (GF := AtomicMutexS)) atomicI32Spec =
      atomicSemAdtEntry
    rw [dynAtomicMutexAdtEnv_eq hAM]
    exact evalAdtSpecSem_atomicI32
  have hdom_a : ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset)
      (Ψ : SpecE.O c → IProp AtomicMutexS), c.domain = "atomic" →
      (@atomicMutexMagicSpecs .hasLC AtomicMutexS _ instAM).run c M Ψ ⊢
        atomicMagicSpecs.run c M Ψ := by
    intro γt c M Ψ hc
    dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains]
    rw [hc]
    simp only [↓reduceIte]
    exact BI.entails_refl
  extern_mem_cases
  · exact atomicNew_sound hadt_atomic rfl hdom_a
  · exact atomicIntoInner_sound hadt_atomic rfl hdom_a
  · exact atomicLoad_sound hadt_atomic rfl hdom_a
  · exact atomicStore_sound hadt_atomic rfl hdom_a
  · exact atomicCas_sound hadt_atomic rfl hdom_a

/-! ### Part 2: Safe `Mutex<Int>` Client (`mutex_new` → `mutex_with_lock` × 2 → `mutex_into_inner`) + `mutex_main_adequate` -/

def VAL_BL : TypedVar := Var.of "val" (.refMut 0 .int)
def ENV_BL : TypedVar := Var.of "env" .int
def V_BL : TypedVar := Var.of "v_cur" .int
def RET_BL : TypedVar := Var.of "ret" .int

def bumpLockedDecl : LLBC.FunDecl :=
  { name := "bump_locked"
    regions := [0]
    params := [VAL_BL.decl, ENV_BL.decl]
    locals := [V_BL.decl]
    retVar := RET_BL
    retTy := .int
    body := seq [
      V_BL.assign_to (VAL_BL.toPlace.deref.copied),
      (VAL_BL.toPlace.deref).assign_to (V_BL.copied.add ENV_BL.copied),
      RET_BL.assign_to (VAL_BL.toPlace.deref.copied),
      ret
    ] }

def mutexWithLockBumpSig : LLBC.FunSig :=
  mutexWithLockSig .int [] .int .int "mutex_with_lock_bump"

def mutexExternSigs : List LLBC.FunSig :=
  [mutexNewSig .int, mutexIntoInnerSig .int, mutexWithLockBumpSig]

def M_MM : TypedVar := Var.of "m" (.adt (mutexSpec .int))
def R1_MM : TypedVar := Var.of "r1" (.ref 0 (.adt (mutexSpec .int)))
def A_MM : TypedVar := Var.of "a" .int
def R2_MM : TypedVar := Var.of "r2" (.ref 0 (.adt (mutexSpec .int)))
def B_MM : TypedVar := Var.of "b" .int
def FIN_MM : TypedVar := Var.of "final_v" .int
def C_MM : TypedVar := Var.of "c" .bool
def RET_MM : TypedVar := Var.of "ret" .unit

def mutexMainDecl : LLBC.FunDecl :=
  { name := "mutex_main"
    regions := []
    params := []
    locals := [M_MM.decl, R1_MM.decl, A_MM.decl, R2_MM.decl, B_MM.decl, FIN_MM.decl, C_MM.decl]
    retVar := RET_MM
    retTy := .unit
    body := seq [
      call M_MM "mutex_new" [i 10],
      R1_MM.assign_to (M_MM.borrowed Shr),
      call A_MM "mutex_with_lock_bump" [R1_MM.moved, i 5],
      C_AM.assign_to (A_MM.copied.eq (i 15)),
      assert_ C_AM.copied,
      R2_MM.assign_to (M_MM.borrowed Shr),
      call B_MM "mutex_with_lock_bump" [R2_MM.moved, i 27],
      C_MM.assign_to (B_MM.copied.eq (i 42)),
      assert_ C_MM.copied,
      call FIN_MM "mutex_into_inner" [M_MM.moved],
      C_MM.assign_to (FIN_MM.copied.eq (i 42)),
      assert_ C_MM.copied,
      RET_MM.assign_to u,
      ret
    ] }

def mutexSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [bumpLockedDecl, mutexMainDecl] ++
    mutexExternSigs.map LLBC.FunSig.toSymbolicStub

#compile_llbc (eff := SpecE)
  (fnEnv := fun _ => none)
  mutexSymProg
  (LLBCSharp.toSymbolicFunDecl bumpLockedDecl)

def mutexWithLockBumpExtern : ExternFun SpecE :=
  mutexWithLockExtern .int [] .int .int "bump_locked" "mutex_with_lock_bump"
    (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl) bump_locked)

def mutexExternFuns : List (ExternFun SpecE) :=
  [mutexNewExtern .int, mutexIntoInnerExtern .int, mutexWithLockBumpExtern]

theorem mutexExternFuns_wf : ∀ ef ∈ mutexExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [mutexExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl
  · exact mutexNewExtern_wf .int
  · exact mutexIntoInnerExtern_wf .int
  · exact mutexWithLockExtern_wf .int .int .int "bump_locked" "mutex_with_lock_bump" _
      List.not_mem_nil List.nodup_nil

#compile_llbc (eff := SpecE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("mutex_new", (mutexNewExtern .int).fSem),
      ("mutex_into_inner", (mutexIntoInnerExtern .int).fSem),
      ("mutex_with_lock_bump", mutexWithLockBumpExtern.fSem) ]
    fun _ => none)
  mutexSymProg (LLBCSharp.toSymbolicFunDecl mutexMainDecl)

noncomputable def mutexLinkedProg : LinkedProg SpecE :=
  { externFuns := mutexExternFuns
    safeFuns := [bumpLockedDecl, mutexMainDecl]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("bump_locked", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl) bump_locked),
        ("mutex_main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mutexMainDecl) mutex_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynAtomicMutexAdtEnv
    adtEnv_wf := fun {_ _ _} => dynAtomicMutexAdtEnv_wf }

theorem bump_locked_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mutexLinkedProg.toSymbolicProg mutexLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl bumpLockedDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl) bump_locked) := by
  prove_borrow_checks bump_locked_borrow_checks

theorem mutex_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mutexLinkedProg.toSymbolicProg mutexLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mutexMainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mutexMainDecl) mutex_main) := by
  prove_borrow_checks mutex_main_borrow_checks

theorem wp_bump_locked {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] (MSpecs : MagicSpecs GF SpecE) (v delta : Int) :
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp MSpecs ⊤ (bump_locked (v, delta))
      (fun res => iprop(⌜res.1 = v + delta⌝ ∗
        LeanDev.ITree.Iris.wp MSpecs ⊤ (res.2 ()) (fun v' => iprop(⌜v' = v + delta⌝)))) := by
  dsimp only [bump_locked]
  itree_steps
  imodintro
  isplitl []
  · ipureintro; trivial
  · itree_steps

private theorem atomicMutexMagicSpecs_run_mutex_acquire {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] (mid : Nat) (Φ : Int → IProp GF) :
    (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)).run
      ⟨"mutex", "acquire", [.adt "Mutex" (.nat mid)], none, .data .int⟩ ⊤ Φ =
      iprop(|={⊤}=> |={⊤ \ ↑LLBC.Iris.syncN, ∅}=>
        ∃ hv : LLBC.DataVal, mutexModel mid hv ∗
          ∀ r : Int, (⌜LLBC.toDataValD .int r = hv⌝ ∗ mutexLocked mid) ={∅, ⊤ \ ↑LLBC.Iris.syncN}=∗
            |={⊤}=> Φ r) := by
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains, mutexMagicSpecs, mutexOpSpecs,
    MagicSpecs.ofAtomic]
  have hne : ¬ (("acquire" : String) = "new" ∨ "acquire" = "into_inner") := by decide
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte, hne]
  rfl

private theorem atomicMutexMagicSpecs_run_mutex_release {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] (mid : Nat) (next : Int) (Φ : Unit → IProp GF) :
    (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)).run
      ⟨"mutex", "release", [.adt "Mutex" (.nat mid), .lit (.int next)], none, .data .unit⟩ ⊤ Φ =
      iprop(|={⊤}=> |={⊤ \ ↑LLBC.Iris.syncN, ∅}=>
        ∃ _ : Unit, mutexLocked mid ∗
          ∀ _ : Unit, mutexModel mid (.lit (.int next)) ={∅, ⊤ \ ↑LLBC.Iris.syncN}=∗
            |={⊤}=> Φ ()) := by
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains, mutexMagicSpecs, mutexOpSpecs,
    MagicSpecs.ofAtomic]
  have hne : ¬ (("release" : String) = "new" ∨ "release" = "into_inner") := by decide
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte, hne]
  rfl

private theorem wp_with_lock_bump_step {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF]
    (mid : Nat) (cur delta : Int) :
    mutexModel mid (.lit (.int cur)) -∗
      LeanDev.ITree.Iris.wpWith (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
        iprop(False)
        (mutexWithLockExtern .int [] .int .int "bump_locked" "mutex_with_lock_bump"
            (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl) bump_locked)
          |>.fSem [.adt "Mutex" (.nat mid), .lit (.int delta)])
        (fun
          | .inl (hv_ret, _) =>
            iprop(⌜hv_ret = .lit (.int (cur + delta))⌝ ∗ mutexModel mid (.lit (.int (cur + delta))))
          | .inr _ => iprop(False)) := by
  iintro Hmod
  dsimp only [mutexWithLockExtern, mutexWithLockSem]
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  rw [MagicSpecs.wpWith_specE_call]
  dsimp only [LLBC.eraseTyDataLLBC, LLBCSharp.eraseTyData, LLBCSharp.toSymbolicTy]
  rw [atomicMutexMagicSpecs_run_mutex_acquire]
  imodintro
  imod _root_.Iris.fupd_mask_subseteq LawfulSet.empty_subset with Hback_acq
  imodintro
  iexists (.lit (.int cur))
  iframe Hmod
  iintro %r_cur ⟨%hcur_eq, Hlocked⟩
  imod Hback_acq
  imodintro; imodintro
  have hr_eq : r_cur = cur := by
    injection hcur_eq with hlit
    injection hlit
  subst r_cur
  have hwrap :
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl) bump_locked)
        [LLBC.toDataValD .int cur, .lit (.int delta)] =
      ITree.bind (bump_locked (cur, delta))
        (fun res => .ret (.inl (.lit (.int res.1),
          [fun _ => ITree.bind (res.2 ()) (fun v' => .ret [.lit (.int v')])]))) :=
    rfl
  rw [hwrap, ITree.bind_assoc]
  iapply LeanDev.ITree.Iris.wpWith_bind
  iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun res =>
      iprop(⌜res.1 = cur + delta⌝ ∗
        LeanDev.ITree.Iris.wp (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
          (res.2 ()) (fun v' => iprop(⌜v' = cur + delta⌝)))))
    $$ [Hlocked]
  · iintro %res ⟨%hres1, Hback⟩
    rw [ITree.bind_ret]
    dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ITree.bind_assoc]
    iapply LeanDev.ITree.Iris.wpWith_bind
    iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun v' => iprop(⌜v' = cur + delta⌝)))
      $$ [Hlocked]
    · iintro %v' %hv'
      subst hv'
      rw [ITree.bind_ret]
      dsimp only
      erw [LeanDev.ITree.Iris.wpWith_bind_eq]
      rw [MagicSpecs.wpWith_specE_call]
      rw [atomicMutexMagicSpecs_run_mutex_release]
      imodintro
      imod _root_.Iris.fupd_mask_subseteq LawfulSet.empty_subset with Hback_rel
      imodintro
      iexists ()
      iframe Hlocked
      iintro %_ Hmod_next
      imod Hback_rel
      imodintro; imodintro
      rw [wpWith_ret]
      imodintro
      isplit; · ipureintro; rw [hres1]
      · iexact Hmod_next
    · iexact Hback
  · iapply wp_bump_locked

private theorem wp_mutex_new_int {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] (n : Int) :
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
      (SpecE.call "mutex" "new" [.lit (.int n)] (.data (.adt "Mutex" .nat)))
      (fun mid : Nat => mutexModel mid (.lit (.int n))) := by
  erw [MagicSpecs.wp_specE_call]
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains]
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte,
    mutexMagicSpecs, mutexLifeSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  erw [show mutexLifeHoare ⟨"mutex", "new", [.lit (.int n)], none, .data (.adt "Mutex" .nat)⟩ =
      { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (mid : Nat) => mutexModel mid (.lit (.int n)) } from rfl]
  simp only [_root_.true_or, ↓reduceIte]
  imodintro
  iexists ()
  isplit; · ipureintro; trivial
  iintro %mid Hmod
  imodintro
  iexact Hmod

private theorem wp_mutex_into_inner_int {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] (mid : Nat) (n : Int) :
    mutexModel mid (.lit (.int n)) -∗
      LeanDev.ITree.Iris.wp (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
        (SpecE.call "mutex" "into_inner" [.adt "Mutex" (.nat mid)] (.data .int))
        (fun fin : Int => iprop(⌜fin = n⌝)) := by
  iintro Hmod
  erw [MagicSpecs.wp_specE_call]
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains]
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte,
    mutexMagicSpecs, mutexLifeSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  erw [show mutexLifeHoare ⟨"mutex", "into_inner", [.adt "Mutex" (.nat mid)], none, .data .int⟩ =
      { Idx := LLBC.DataVal, Pre := fun hv => mutexModel mid hv,
        Post := fun hv (r : Int) => iprop(⌜LLBC.toDataValD .int r = hv⌝) } from rfl]
  simp only [_root_.or_true, ↓reduceIte]
  imodintro
  iexists (.lit (.int n))
  iframe Hmod
  iintro %fin %hfin
  imodintro
  ipureintro
  injection hfin with hlit
  injection hlit

private theorem wp_mutex_acquire_int {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF]
    (mid : Nat) (cur : Int) :
    mutexModel mid (.lit (.int cur)) -∗
      LeanDev.ITree.Iris.wp (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
        (SpecE.call "mutex" "acquire" [.adt "Mutex" (.nat mid)] (.data .int))
        (fun r : Int => iprop(⌜r = cur⌝ ∗ mutexLocked mid)) := by
  iintro Hmod
  erw [MagicSpecs.wp_specE_call]
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains, mutexMagicSpecs, mutexOpSpecs,
    MagicSpecs.ofAtomic]
  have hne_acq : ¬ (("acquire" : String) = "new" ∨ "acquire" = "into_inner") := by decide
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte, hne_acq]
  erw [show mutexAtomicSpec ⟨"mutex", "acquire", [.adt "Mutex" (.nat mid)], none, .data .int⟩ =
      { Idx := LLBC.DataVal, Pre := fun hv => mutexModel mid hv,
        Post := fun hv r => iprop(⌜LLBC.toDataValD .int r = hv⌝ ∗ mutexLocked mid) } from rfl]
  imodintro
  imod _root_.Iris.fupd_mask_subseteq LawfulSet.empty_subset with Hback
  imodintro
  iexists (.lit (.int cur))
  iframe Hmod
  iintro %r ⟨%hr_eq, Hlocked⟩
  imod Hback
  imodintro; imodintro
  isplit
  · ipureintro
    injection hr_eq with hlit
    injection hlit
  · iexact Hlocked

private theorem wp_mutex_release_int {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF]
    (mid : Nat) (next : Int) :
    mutexLocked mid -∗
      LeanDev.ITree.Iris.wp (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
        (SpecE.call "mutex" "release"
          [.adt "Mutex" (.nat mid), LLBC.toDataValD .int next] (.data .unit))
        (fun _ : Unit => mutexModel mid (.lit (.int next))) := by
  iintro Hlocked
  erw [MagicSpecs.wp_specE_call]
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains, mutexMagicSpecs, mutexOpSpecs,
    MagicSpecs.ofAtomic]
  have hne_rel : ¬ (("release" : String) = "new" ∨ "release" = "into_inner") := by decide
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte, hne_rel]
  erw [show mutexAtomicSpec ⟨"mutex", "release", [.adt "Mutex" (.nat mid), LLBC.toDataValD .int next], none, .data .unit⟩ =
      { Idx := Unit, Pre := fun _ => mutexLocked mid,
        Post := fun _ (_ : Unit) => mutexModel mid (LLBC.toDataValD .int next) } from rfl]
  imodintro
  imod _root_.Iris.fupd_mask_subseteq LawfulSet.empty_subset with Hback
  imodintro
  iexists ()
  iframe Hlocked
  iintro %_ Hmod
  imod Hback
  imodintro; imodintro
  irevert Hmod
  dsimp only [LLBC.toDataValD, LLBC.toModelVal]
  iintro Hmod
  iexact Hmod

theorem wp_mutex_main {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] :
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
      (mutex_main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [mutex_main, mutexNewExtern, mutexIntoInnerExtern, mutexNewSem, mutexIntoInnerSem,
    LLBC.eraseTyDataLLBC, LLBCSharp.eraseTyData, LLBCSharp.toSymbolicTy]
  wp_apply (wp_mutex_new_int 10)
  iintro %mid Hmod
  wp_apply (wp_mutex_acquire_int mid 10) $$ Hmod
  iintro %x1 ⟨%hx1, Hlocked⟩
  subst x1
  wp_apply (wp_mutex_release_int mid (10 + 5)) $$ Hlocked
  iintro %_ Hmod
  irevert Hmod
  rw [show (10 : Int) + 5 = 15 from rfl]
  iintro Hmod
  simp only [↓reduceIte]
  wp_apply (wp_mutex_acquire_int mid 15) $$ Hmod
  iintro %x3 ⟨%hx3, Hlocked⟩
  subst x3
  wp_apply (wp_mutex_release_int mid (15 + 27)) $$ Hlocked
  iintro %_ Hmod
  irevert Hmod
  rw [show (15 : Int) + 27 = 42 from rfl]
  iintro Hmod
  simp only [↓reduceIte]
  wp_apply (wp_mutex_into_inner_int mid 42) $$ Hmod
  iintro %fin %hfin
  subst fin
  simp only [↓reduceIte]
  itree_steps

/-- End-to-end Iris `.NotStuck` `PL` adequacy theorem for the `Mutex<Int>` client:
    allocates a `Mutex<Int>`, mutates it twice via `mutex_with_lock_bump`, and extracts `42`. -/
theorem mutex_main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "mutex_main" [])
      (initPLProgRtState mutexLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hAM : Nonempty (AtomicMutexGpreS AtomicMutexS) := ⟨instAtomicMutexGpreS_AtomicMutexS⟩
  let instAM : AtomicMutexGpreS AtomicMutexS := chosenAtomicMutexGpreS AtomicMutexS hAM
  refine pl_adequate_unit_of_linkedProg_wp_gen'
    (GF := AtomicMutexS) (lp := mutexLinkedProg) (sig := mutexMainDecl.sig)
    (by decide)
    (fun ef hef => mutexExternFuns_wf ef hef)
    (fun fd hfd => by
      extern_mem_cases
      · exact ⟨_, rfl, bump_locked_borrowChecksSem⟩
      · exact ⟨_, rfl, mutex_main_borrowChecksSem⟩)
    (fun {_} _ => @atomicMutexMagicSpecs _ _ _ instAM)
    (fun {inst} ef hef => ?_)
    rfl rfl rfl mutex_main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mutexMainDecl) mutex_main)
    rfl
    (wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl)
    (fun {_} _ => @wp_mutex_main _ _ _ instAM)
  letI : AtomicMutexGpreS AtomicMutexS := instAM
  have hadt_mutex :
      LLBC.Iris.evalAdtSpecSem (mutexLinkedProg.adtEnv (hlc := .hasLC) (GF := AtomicMutexS)) (mutexSpec .int) =
        mutexSemAdtEntry .int (LLBC.Iris.evalTySem (mutexLinkedProg.adtEnv (hlc := .hasLC) (GF := AtomicMutexS)) .int) := by
    change LLBC.Iris.evalAdtSpecSem (dynAtomicMutexAdtEnv (hlc := .hasLC) (GF := AtomicMutexS)) (mutexSpec .int) =
      mutexSemAdtEntry .int (LLBC.Iris.evalTySem (dynAtomicMutexAdtEnv (hlc := .hasLC) (GF := AtomicMutexS)) .int)
    rw [dynAtomicMutexAdtEnv_eq hAM]
    exact evalAdtSpecSem_mutex .int
  have hdom_m : ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset)
      (Ψ : SpecE.O c → IProp AtomicMutexS), c.domain = "mutex" →
      (@atomicMutexMagicSpecs .hasLC AtomicMutexS _ instAM).run c M Ψ ⊢
        mutexMagicSpecs.run c M Ψ := by
    intro γt c M Ψ hc
    dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains]
    rw [hc]
    simp only [↓reduceIte]
    exact BI.entails_refl
  extern_mem_cases
  · exact mutexNew_sound rfl rfl hadt_mutex rfl hdom_m
  · exact mutexIntoInner_sound rfl hadt_mutex rfl hdom_m
  · refine mutexWithLock_sound rfl rfl List.not_mem_nil (Or.inl rfl)
      (fun v _ => ⟨by cases v <;> rfl, fun l hl => by cases v <;> cases hl⟩)
      rfl rfl hadt_mutex rfl hdom_m

end ClientsAndAdequacy

private def externSigToStr (sig : LLBC.FunSig) : String :=
  let regionsStr :=
    if sig.regions.isEmpty then ""
    else s!"<{String.intercalate ", " (sig.regions.map fun ρ => s!"'{ρ}")}>"
  let paramsStr := String.intercalate ", " (sig.params.map fun (x, τ) => s!"{x} : {τ}")
  s!"extern fn {sig.name}{regionsStr}({paramsStr}) -> {sig.retTy};"

/-- Runner printing the `AtomicI32` and `Mutex<Int>` `LLBC` programs and their linked `PL` output. -/
def example_unsafe_atomic_and_mutex : IO Unit := do
  IO.println "=== unsafe_atomic_and_mutex ==="
  let atomicExtStr := String.intercalate "\n" (atomicExternFuns.map fun ef => externSigToStr ef.sig)
  let atomicPLProg := PL.compileProg [atomicMainDecl] ++ atomicExternFuns.map (·.plDecl)
  IO.println s!"AtomicI32 LLBC:\n{atomicExtStr}\n\n{Prog.toStr [atomicMainDecl]}\n"
  IO.println s!"AtomicI32 Linked PL:\n{PL.Prog.toStr atomicPLProg}\n"
  let mutexExtStr := String.intercalate "\n" (mutexExternFuns.map fun ef => externSigToStr ef.sig)
  let mutexPLProg := PL.compileProg [bumpLockedDecl, mutexMainDecl] ++ mutexExternFuns.map (·.plDecl)
  IO.println s!"Mutex LLBC:\n{mutexExtStr}\n\n{Prog.toStr [bumpLockedDecl, mutexMainDecl]}\n"
  IO.println s!"Mutex Linked PL:\n{PL.Prog.toStr mutexPLProg}\n"

end LeanDev.LLBC.UnsafeAtomicAndMutex
