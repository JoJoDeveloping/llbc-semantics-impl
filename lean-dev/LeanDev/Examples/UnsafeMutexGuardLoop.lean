import LeanDev.Examples.UnsafeMutexGuard

/-!
# Looped `MutexGuard<'a, T>` Client (`loop_guard_main`) & End-to-End `PL` Adequacy

Verifies a looped `MutexGuard<'0, Int>` client (`loop_guard_main`) that allocates a `Mutex<Int>`,
acquires `MutexGuard<'0, Int>` once, repeatedly borrows `&'1 mut MutexGuard<'0, Int>` via
`guard_deref_mut` inside an LLBC `looping`/`break_n`/`continue_n` loop (chaining
`mutBorrowKeyPres` updates and closing the loop fixpoint via `substSymB` on `MutexGuard`'s `symB`),
verifies `*guard_deref(&g) == 5`, drops the guard, and unwraps `mutex_into_inner(m) == 5` with a
closed Iris `.NotStuck` adequacy theorem.
-/

namespace LeanDev.LLBC.UnsafeMutexGuardLoop

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.LLBC.UnsafeMutexGuard
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Looped `MutexGuard` LLBC Program (`loop_guard_main`) -/

def LM_M    : TypedVar := Var.of "m" (.adt (mutexSpec .int))
def LM_R    : TypedVar := Var.of "r" (.ref 0 (.adt (mutexSpec .int)))
def LM_G    : TypedVar := Var.of "g" (.adt (mutexGuardSpec 0 .int))
def LM_K    : TypedVar := Var.of "k" .int
def LM_COND : TypedVar := Var.of "cond" .bool
def LM_GM   : TypedVar := Var.of "gm" (.refMut 1 (.adt (mutexGuardSpec 0 .int)))
def LM_P    : TypedVar := Var.of "p" (.refMut 1 .int)
def LM_GS   : TypedVar := Var.of "gs" (.ref 1 (.adt (mutexGuardSpec 0 .int)))
def LM_V    : TypedVar := Var.of "v" (.ref 1 .int)
def LM_U    : TypedVar := Var.of "u" .unit
def LM_FIN  : TypedVar := Var.of "fin" .int
def LM_C    : TypedVar := Var.of "c" .bool
def LM_RET  : TypedVar := Var.of "ret" .unit

def loopGuardMainDecl : LLBC.FunDecl :=
  { name := "loop_guard_main"
    regions := []
    params := []
    locals := [LM_M.decl, LM_R.decl, LM_G.decl, LM_K.decl, LM_COND.decl,
      LM_GM.decl, LM_P.decl, LM_GS.decl, LM_V.decl, LM_U.decl, LM_FIN.decl, LM_C.decl]
    retVar := LM_RET
    retTy := .unit
    body := seq [
      call LM_M "mutex_new" [i 0],
      LM_R.assign_to (LM_M.borrowed Shr),
      call LM_G "mutex_lock" [LM_R.moved],
      LM_K.assign_to (i 0),
      looping (seq [
        LM_COND.assign_to (LM_K.copied.eq (i 5)),
        ifthen LM_COND.copied
          (break_n 0)
          (seq [
            LM_GM.assign_to (LM_G.borrowed Mut),
            call LM_P "guard_deref_mut" [LM_GM.moved],
            (LM_P.toPlace.deref).assign_to (LM_P.toPlace.deref.copied.add (i 1)),
            LM_K.assign_to (LM_K.copied.add (i 1)),
            continue_n 0
          ])
      ]),
      LM_GS.assign_to (LM_G.borrowed Shr),
      call LM_V "guard_deref" [LM_GS.moved],
      LM_C.assign_to (LM_V.toPlace.deref.copied.eq (i 5)),
      assert_ LM_C.copied,
      call LM_U "guard_drop" [LM_G.moved],
      call LM_FIN "mutex_into_inner" [LM_M.moved],
      LM_C.assign_to (LM_FIN.copied.eq (i 5)),
      assert_ LM_C.copied,
      LM_RET.assign_to u,
      ret
    ] }

def loopMgSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [loopGuardMainDecl] ++
    mgExternFuns.map (·.sig.toSymbolicStub)

#compile_llbc (eff := SpecE)
  (fnEnv := mgExternFnEnv)
  loopMgSymProg
  (LLBCSharp.toSymbolicFunDecl loopGuardMainDecl)

noncomputable def loopMgLinkedProg : LinkedProg SpecE :=
  { externFuns := mgExternFuns
    safeFuns := [loopGuardMainDecl]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("loop_guard_main",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl loopGuardMainDecl) loop_guard_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynMutexGuardAdtEnv
    adtEnv_wf := fun {_ _ _} => dynMutexGuardAdtEnv_wf }

theorem loop_guard_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem loopMgLinkedProg.toSymbolicProg loopMgLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl loopGuardMainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl loopGuardMainDecl) loop_guard_main) := by
  prove_borrow_checks loop_guard_main_borrow_checks

/-! ## Section 2: `SpecE` Trigger Lemmas & Loop `WP` / `.NotStuck` Adequacy -/

private theorem wp_guard_mut_enter_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutexguard" "mut_enter" [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv_cur⌝)) := by
  iintro Hmg
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg]; · iexact Hmg
  · iintro %r %hr; imodintro; ipureintro; exact hr

private theorem wp_guard_mut_exit_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid mgid : Nat) (hv_new : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      wpWith MSpec M Φ_panic
        (SpecE.call "mutexguard" "mut_exit"
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), hv_new] (.data .unit) none)
        (fun _ : Unit => mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_new) := by
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists ()
  isplitl []; · ipureintro; trivial
  · iintro %_ Hmg'; imodintro; iexact Hmg'

private theorem wp_guard_deref_call_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutexguard" "deref" [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv_cur⌝ ∗
          mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur)) := by
  iintro Hmg
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg]; · iexact Hmg
  · iintro %r ⟨%hr, Hmg'⟩
    imodintro
    isplitl []
    · ipureintro; exact hr
    · iexact Hmg'

private theorem wp_loop_guard_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF} wp (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
      (loop_guard_main ()) (fun r => iprop(⌜r = ()⌝)) := by
  let hm := mutexGuardMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  have hdt_int : ∀ z : Int, LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) z)
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) := by
    intro z; simp [toSymbolicTy, LLBCSharp.toDataVal]; constructor
  ihave #Hdt0 : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (0 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact hdt_int 0
  ihave #Hdt5 : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (5 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact hdt_int 5
  unfold LeanDev.ITree.Iris.wp
  dsimp only [loop_guard_main]
  -- 1. `mutex_new(0)`
  itree_steps
  wp_bind
  wp_apply (wp_mutex3_new_trigger hm .int (0 : Int)) $$ Hdt0
  iintro %mid ⟨Hmod, Hlf⟩
  itree_steps
  -- 2. `mutex_lock(&m)` (`mutex3LockCore`)
  rw [← ITree.bind_assoc, wpWith_bind_eq]
  wp_apply_wand (wp_mutex3_lock_trigger hm .int rfl mid (0 : Int)) $$ Hdt0 Hmod Hlf
  iintro %p1 ⟨%hp1, Hmg1, Htok1, Hlf1⟩
  rcases p1 with ⟨mid1, mgid1⟩
  dsimp only at hp1; subst hp1
  itree_steps
  -- 3. Loop invariant over `ITree.loop` (`k = 0..5`)
  wp_bind
  let I_loop :
      (((Nat × Nat) × Int × Nat × (Nat × Nat) × Int × Nat) ×
        (List DataVal → ITree (BaseE ⊕ₑ SpecE) (List DataVal))) → IProp GF :=
    fun (s, b) => iprop(
      ∃ k : Nat,
        ⌜k ≤ 5 ∧
          s = ((mid1, mgid1), (k : Int), mid1, (mid1, mgid1), (k : Int), mid1)⌝ ∗
        mutexGuardModel mgid1 (1 : _root_.Iris.Qp).half
          (LLBCSharp.toDataVal (toSymbolicTy .int) (k : Int)) ∗
        mutexGuardCinvTok .int mid1 mgid1 ∗
        mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half true ∗
        □ wpWith (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤ iprop(False) (b [])
          (fun _ => iprop(⌜True⌝)))
  iapply (wp_loop_invariant I_loop _ _ _ (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤))
  · iintro !> %st ⟨%k, ⟨%hk, %hs⟩, Hmg, Htok, Hlf, #Hb⟩
    rcases st with ⟨s, b⟩
    dsimp only at hs; subst hs
    by_cases hk5 : k = 5
    · subst hk5
      simp only [show ((5 : Nat) : Int) = 5 from rfl, ↓reduceIte]
      simp only [wp_ret]
      imodintro
      -- 4. Post-loop: `guard_deref(&g)` (`== 5`), `guard_drop(g)`, `mutex_into_inner(m)` (`== 5`)
      itree_steps
      wp_bind
      wp_apply (wp_guard_deref_call_trigger hm .int mid1 mgid1
        (LLBCSharp.toDataVal (toSymbolicTy .int) (5 : Int))) $$ Hmg
      iintro %zd ⟨%hzd, Hmg_fin'⟩
      have hzd_val : dataToEraseTy (toSymbolicTy .int) zd =
          (show eraseTy (toSymbolicTy .int) from (5 : Int)) := by
        dsimp only [toSymbolicTy, LLBCSharp.toDataVal, LLBCSharp.toDataValD,
          LLBCSharp.eraseTyData, dataToEraseTy] at hzd ⊢
        injection hzd with h1; injection h1
      itree_steps
      erw [hzd_val]
      itree_steps
      rw [← ITree.bind_assoc, wpWith_bind_eq]
      wp_apply_wand (wp_guard_drop_trigger hm .int mid1 mgid1 (5 : Int)) $$ Hdt5 Hmg_fin' Htok Hlf
      iintro %_ ⟨Hmod5, Hlf5⟩
      itree_steps
      wp_bind
      wp_apply_wand Hb
      iintro %_ _
      itree_steps
      wp_bind
      wp_apply (wp_mutex3_into_inner_unlocked_trigger hm .int mid1
        (LLBCSharp.toDataVal (toSymbolicTy .int) (5 : Int))) $$ Hdt5 Hmod5 Hlf5
      iintro %z_fin %hz_fin
      have hz_fin_val : dataToEraseTy (toSymbolicTy .int) z_fin =
          (show eraseTy (toSymbolicTy .int) from (5 : Int)) := by
        dsimp only [toSymbolicTy, LLBCSharp.toDataVal, LLBCSharp.toDataValD,
          LLBCSharp.eraseTyData, dataToEraseTy] at hz_fin ⊢
        injection hz_fin with h1; injection h1
      itree_steps
      erw [hz_fin_val]
      itree_steps
      exact BI.true_intro
    · have hne : ¬ ((k : Int) = 5) := by omega
      simp only [hne, ↓reduceIte]
      itree_steps
      wp_bind
      wp_apply (wp_guard_mut_enter_trigger hm .int mid1 mgid1
        (LLBCSharp.toDataVal (toSymbolicTy .int) (k : Int))) $$ Hmg
      iintro %zk %hzk
      have hzk_val : dataToEraseTy (toSymbolicTy .int) zk =
          (show eraseTy (toSymbolicTy .int) from (k : Int)) := by
        dsimp only [toSymbolicTy, LLBCSharp.toDataVal, LLBCSharp.toDataValD,
          LLBCSharp.eraseTyData, dataToEraseTy] at hzk ⊢
        injection hzk with h1; injection h1
      itree_steps
      erw [hzk_val]
      wp_bind
      wp_apply (wp_guard_mut_exit_trigger hm mid1 mgid1
        (LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) ((k : Int) + 1)))
      iintro %_ Hmg'
      irevert Hmg'
      have hdv_succ : LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) ((k : Int) + 1) =
          LLBCSharp.toDataVal (toSymbolicTy .int) ((k + 1 : Nat) : Int) := by
        simp [toSymbolicTy, LLBCSharp.toDataVal, LLBCSharp.toDataValD, Int.natCast_add]
      rw [hdv_succ]
      iintro Hmg'
      itree_steps
      imodintro
      iexists (k + 1)
      isplitl []
      · ipureintro
        refine ⟨by omega, ?_⟩
        simp [Int.natCast_add]
      · isplitl [Hmg']; · iexact Hmg'
        isplitl [Htok]; · iexact Htok
        isplitl [Hlf]; · iexact Hlf
        · iexact Hb
  · iexists 0
    isplitl []
    · ipureintro; exact ⟨by omega, rfl⟩
    · isplitl [Hmg1]; · iexact Hmg1
      isplitl [Htok1]; · iexact Htok1
      isplitl [Hlf1]; · iexact Hlf1
      · iintro !>
        dsimp only
        rw [wpWith_ret]
        imodintro; ipureintro; trivial

private theorem loopMgLinkedProg_externs_sound :
    let hMG : Nonempty (MutexGuardGpreS MutexGuardS) := ⟨instMutexGuardGpreS_MutexGuardS⟩
    let instMG : MutexGuardGpreS MutexGuardS := chosenMutexGuardGpreS MutexGuardS hMG
    ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MutexGuardS] (ef : ExternFun SpecE),
      ef ∈ loopMgLinkedProg.externFuns →
      let _ : LLBC.Iris.LLBCGS .hasLC MutexGuardS := linkedProgGS loopMgLinkedProg
      @ExternFnBodySound .hasLC .NotStuck MutexGuardS _ SpecE
        (fun γt => @mutexGuardAllMagicSpecs .hasLC MutexGuardS
          (linkedProgGS loopMgLinkedProg) (@PL.Iris.PLGS.invGS .hasLC MutexGuardS _) instMG γt)
        loopMgLinkedProg ef := by
  intro hMG instMG _instBase ef hef
  letI : MutexGuardGpreS MutexGuardS := instMG
  letI : LLBC.Iris.LLBCGS .hasLC MutexGuardS := linkedProgGS loopMgLinkedProg
  have hadt : HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS) loopMgLinkedProg.adtEnv := by
    change HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS)
      (dynMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS))
    rw [dynMutexGuardAdtEnv_eq hMG]
    exact mutexGuardAdtEnv_hasMutexGuardAdtEnv
  have hm := hasMutexGuardMagicSpecs_self (hlc := .hasLC) (GF := MutexGuardS)
  extern_mem_cases
  · exact mutex3New_externFnBodySound hadt .int rfl rfl rfl hm
  · exact mutex3IntoInner_externFnBodySound hadt .int rfl rfl hm
  · exact mutex3Lock_externFnBodySound hadt .int rfl rfl hm
  · exact guardDerefMut_externFnBodySound hadt .int rfl rfl rfl hm
  · exact guardDeref_externFnBodySound hadt .int rfl rfl rfl hm
  · exact guardDrop_externFnBodySound hadt .int rfl rfl rfl hm

/-- End-to-end Iris `.NotStuck` `PL` adequacy theorem for `loop_guard_main`. -/
theorem loop_guard_main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "loop_guard_main" [])
      (initPLProgRtState loopMgLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hMG : Nonempty (MutexGuardGpreS MutexGuardS) := ⟨instMutexGuardGpreS_MutexGuardS⟩
  let instMG : MutexGuardGpreS MutexGuardS := chosenMutexGuardGpreS MutexGuardS hMG
  refine pl_adequate_unit_of_linkedProg_wp_gen'
    (GF := MutexGuardS) (lp := loopMgLinkedProg) (sig := loopGuardMainDecl.sig)
    (by decide)
    (fun ef hef => mgExternFuns_wf ef hef)
    (fun fd hfd => by
      extern_mem_cases
      · exact ⟨_, rfl, loop_guard_main_borrowChecksSem⟩)
    (fun {inst} γt => @mutexGuardAllMagicSpecs .hasLC MutexGuardS
      (linkedProgGS loopMgLinkedProg) (@PL.Iris.PLGS.invGS .hasLC MutexGuardS _) instMG γt)
    (fun {inst} ef hef => loopMgLinkedProg_externs_sound ef hef)
    rfl rfl rfl loop_guard_main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl loopGuardMainDecl) loop_guard_main)
    rfl
    (wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl)
    (fun {inst} γt => @wp_loop_guard_main .hasLC MutexGuardS (linkedProgGS loopMgLinkedProg) instMG γt)

def example_unsafe_mutex_guard_loop : IO Unit :=
  IO.println "UnsafeMutexGuardLoop: loop_guard_main (5 guard_deref_mut iterations, mutBorrowKeyPres + substSymB) verified!"

end LeanDev.LLBC.UnsafeMutexGuardLoop
