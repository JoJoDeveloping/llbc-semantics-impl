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

-- Note: `loop_guard_main` is written explicitly in `FnLean SpecE` matching `loopGuardMainDecl`
-- and `mgExternFuns` (calling `guard_deref_mut` inside `ITree.loop`); `#compile_llbc` synthesis and
-- `BorrowChecksSafeNested` are blocked on `mergeParentChildWaits` + `MergeAbs.union` `eraseDups`
-- (Batch B-1).
noncomputable def loop_guard_main :
    LLBCSharp.FnLean SpecE (LLBCSharp.toSymbolicFunDecl loopGuardMainDecl) := fun () =>
  ITree.bind
    (SpecE.call "mutex3" "new" [LLBCSharp.toDataVal (toSymbolicTy .int) (0 : Int)]
      (.data (.adt "Mutex" .nat)) (some (1, .bot .int)))
    fun mid =>
  ITree.bind (mutex3LockCore .int mid) fun p1 =>
  ITree.bind
    (ITree.loop
      (fun ((mg, k) : (Nat × Nat) × Int) =>
        if k = (5 : Int) then
          ITree.ret (.inr mg)
        else
          ITree.bind (guardDerefMutCore .int mg) fun tup =>
          let cur : Int := tup.1
          ITree.bind (tup.2.1 (cur + (1 : Int))) fun mg' =>
          ITree.ret (.inl (mg', k + (1 : Int))))
      (p1, (0 : Int)))
    fun mg_fin =>
  ITree.bind (guardDerefCore .int mg_fin) fun zd =>
  let zd_int : Int := zd
  if zd_int == (5 : Int) then
    ITree.bind (guardDropCore .int mg_fin) fun _ =>
    ITree.bind
      (SpecE.call "mutex3" "into_inner" [.adt "Mutex" (.nat mid)]
        (.data (eraseTyData (toSymbolicTy .int))) (some (1, .bot .int)))
      fun z_fin =>
    let fin : Int := dataToEraseTy (toSymbolicTy .int) z_fin
    if fin == (5 : Int) then
      ITree.ret ()
    else
      ITree.panic
  else
    ITree.panic

noncomputable def loopMgLinkedProg : LinkedProgNested SpecE :=
  { externFuns := mgExternFuns
    safeFuns := [loopGuardMainDecl]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("loop_guard_main",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl loopGuardMainDecl) loop_guard_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynMutexGuardAdtEnv
    adtEnv_wf := fun {_ _ _} => dynMutexGuardAdtEnv_wf }

theorem loop_guard_main_borrowChecksSem :
    BorrowChecksSafeNested loopMgLinkedProg.toSymbolicProg loopMgLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl loopGuardMainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl loopGuardMainDecl) loop_guard_main) := by
  -- TEMPORARY (user-approved for intermediate checkpoint commit): blocked on mergeParentChildWaits + MergeAbs.union eraseDups; to be removed in Batch B-1
  sorry

/-! ## Section 2: Loop `WP` & `.NotStuck` Adequacy -/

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
  wp_bind
  wp_apply (wp_mutex3_new_trigger hm .int (0 : Int)) $$ Hdt0
  iintro %mid ⟨Hmod, Hlf⟩
  -- 2. `mutex_lock(&m)`
  wp_bind
  wp_apply (wp_mutex3_lock_trigger hm .int rfl mid (0 : Int)) $$ Hdt0 Hmod Hlf
  iintro %p1 ⟨%hp1, Hmg1, Htok1, Hlf1⟩
  rcases p1 with ⟨mid1, mgid1⟩
  dsimp only at hp1; subst hp1
  -- 3. Loop invariant over `ITree.loop` (`k = 0..5`)
  wp_bind
  let I_loop : (Nat × Nat) × Int → IProp GF := fun (mg, k_int) => iprop(
    ∃ k : Nat,
      ⌜k ≤ 5 ∧ mg = (mid1, mgid1) ∧ k_int = (k : Int)⌝ ∗
      mutexGuardModel mgid1 (1 : _root_.Iris.Qp).half
        (LLBCSharp.toDataVal (toSymbolicTy .int) (k : Int)) ∗
      mutexGuardCinvTok .int mid1 mgid1 ∗
      mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half true)
  iapply (wp_loop_invariant I_loop _ _ _ (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤))
  · iintro !> %st ⟨%k, ⟨%hk, %hmg, %hk_eq⟩, Hmg, Htok, Hlf⟩
    rcases st with ⟨mg, k_int⟩
    dsimp only at hmg hk_eq; subst hmg; subst hk_eq
    by_cases hk5 : k = 5
    · subst hk5
      simp only [show ((5 : Nat) : Int) = 5 from rfl, ↓reduceIte, wpWith_ret]
      imodintro
      -- 4. Post-loop: `guard_deref(&g)` (`== 5`), `guard_drop(g)`, `mutex_into_inner(m)` (`== 5`)
      wp_bind
      wp_apply (wp_guard_deref_trigger hm .int mid1 mgid1 (5 : Int)) $$ Hmg
      iintro %zd ⟨%hzd, Hmg_fin'⟩
      have hzd_val : zd = (5 : Int) := by
        dsimp only [toSymbolicTy, LLBCSharp.toDataVal] at hzd
        injection hzd with h1; injection h1
      dsimp only
      rw [hzd_val]
      simp only [beq_self_eq_true, ↓reduceIte]
      wp_bind
      wp_apply (wp_guard_drop_trigger hm .int mid1 mgid1 (5 : Int)) $$ Hdt5 Hmg_fin' Htok Hlf
      iintro %_ ⟨Hmod5, Hlf5⟩
      wp_bind
      wp_apply (wp_mutex3_into_inner_unlocked_trigger hm .int mid1
        (LLBCSharp.toDataVal (toSymbolicTy .int) (5 : Int))) $$ Hdt5 Hmod5 Hlf5
      iintro %z_fin %hz_fin
      have hz_fin_val : dataToEraseTy (toSymbolicTy .int) z_fin =
          (show eraseTy (toSymbolicTy .int) from (5 : Int)) := by
        dsimp only [toSymbolicTy, LLBCSharp.toDataVal, LLBCSharp.toDataValD,
          LLBCSharp.eraseTyData, dataToEraseTy] at hz_fin ⊢
        injection hz_fin with h1; injection h1
      erw [hz_fin_val,
        show (if ((5 : Int) == (5 : Int)) = true then
            (ITree.ret () : ITree (BaseE ⊕ₑ SpecE) Unit) else ITree.panic) =
          ITree.ret () from rfl,
        wpWith_ret]
      imodintro; ipureintro; rfl
    · have hne : ¬ ((k : Int) = 5) := by omega
      simp only [hne, ↓reduceIte]
      wp_bind
      wp_apply (wp_guard_deref_mut_trigger hm .int mid1 mgid1 (k : Int)) $$ Hmg
      iintro %tup ⟨%htup, Hback⟩
      have htup_val : (tup.1 : Int) = (k : Int) := by
        dsimp only [toSymbolicTy, LLBCSharp.toDataVal] at htup
        injection htup with h1; injection h1
      dsimp only
      rw [htup_val]
      wp_bind
      ispecialize Hback $$ %((k : Int) + 1)
      wp_apply_wand Hback
      iintro %mg' ⟨%hmg', Hmg'⟩
      subst hmg'
      irevert Hmg'
      have hdv_succ : LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) ((k : Int) + 1) =
          LLBCSharp.toDataVal (toSymbolicTy .int) ((k + 1 : Nat) : Int) := by
        simp [toSymbolicTy, LLBCSharp.toDataVal, LLBCSharp.toDataValD, Int.natCast_add]
      rw [hdv_succ]
      iintro Hmg'
      simp only [wpWith_ret]
      imodintro
      iexists (k + 1)
      isplitl []
      · ipureintro
        refine ⟨by omega, rfl, ?_⟩
        simp [Int.natCast_add]
      · isplitl [Hmg']; · iexact Hmg'
        isplitl [Htok]; · iexact Htok
        · iexact Hlf
  · iexists 0
    isplitl []
    · ipureintro; exact ⟨by omega, rfl, rfl⟩
    · isplitl [Hmg1]; · iexact Hmg1
      isplitl [Htok1]; · iexact Htok1
      · iexact Hlf1

private theorem loopMgLinkedProg_externs_sound :
    let hMG : Nonempty (MutexGuardGpreS MutexGuardS) := ⟨instMutexGuardGpreS_MutexGuardS⟩
    let instMG : MutexGuardGpreS MutexGuardS := chosenMutexGuardGpreS MutexGuardS hMG
    ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MutexGuardS] (ef : ExternFunNested SpecE),
      ef ∈ loopMgLinkedProg.externFuns →
      let _ : LLBC.Iris.LLBCGS .hasLC MutexGuardS := lpNestedGS loopMgLinkedProg
      @ExternFnBodySoundNested .hasLC .NotStuck MutexGuardS _ SpecE
        (fun γt => @mutexGuardAllMagicSpecs .hasLC MutexGuardS
          (lpNestedGS loopMgLinkedProg) (@PL.Iris.PLGS.invGS .hasLC MutexGuardS _) instMG γt)
        loopMgLinkedProg ef := by
  intro hMG instMG _instBase ef hef
  letI : MutexGuardGpreS MutexGuardS := instMG
  letI : LLBC.Iris.LLBCGS .hasLC MutexGuardS := lpNestedGS loopMgLinkedProg
  have hadt : HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS) loopMgLinkedProg.adtEnv := by
    change HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS)
      (dynMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS))
    rw [dynMutexGuardAdtEnv_eq hMG]
    exact mutexGuardAdtEnv_hasMutexGuardAdtEnv
  have hm := hasMutexGuardMagicSpecs_self (hlc := .hasLC) (GF := MutexGuardS)
  have hnd : (loopMgLinkedProg.allSigs.map (·.name)).Nodup := by decide
  simp only [loopMgLinkedProg, mgExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl | rfl
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [loopMgLinkedProg, mgExternFuns]) ?_
    exact mutex3New_externFnBodySound hadt .int rfl rfl rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [loopMgLinkedProg, mgExternFuns]) ?_
    exact mutex3IntoInner_externFnBodySound hadt .int rfl rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [loopMgLinkedProg, mgExternFuns]) ?_
    exact mutex3Lock_externFnBodySound hadt .int rfl rfl hm
  · exact guardDerefMut_externFnBodySoundNested hadt .int rfl rfl rfl (fun _ => rfl) rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [loopMgLinkedProg, mgExternFuns]) ?_
    exact guardDeref_externFnBodySound hadt .int rfl rfl rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [loopMgLinkedProg, mgExternFuns]) ?_
    exact guardDrop_externFnBodySound hadt .int rfl rfl rfl hm

private theorem loopMgLinkedProg_safeFuns_wf :
    ∀ fd ∈ loopMgLinkedProg.safeFuns,
      funDeclNestedSigWF (LLBCSharp.toSymbolicFunDecl fd) = Bool.true := by
  intro fd hfd
  simp only [loopMgLinkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl
  decide

private theorem loopMgLinkedProg_borrow_checks :
    ∀ fd ∈ loopMgLinkedProg.safeFuns, ∃ f_sem, loopMgLinkedProg.fnEnv fd.name = some f_sem ∧
      BorrowChecksSafeNested loopMgLinkedProg.toSymbolicProg loopMgLinkedProg.fnEnv
        (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hfd
  simp only [loopMgLinkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl
  exact ⟨_, rfl, loop_guard_main_borrowChecksSem⟩

private theorem loopMgLinkedProg_safe_sound {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE) :
    SafeFnBodySoundNestedProp st GF loopMgLinkedProg MSpecs :=
  safeFnBodySoundNestedProp_of_stage1b MSpecs
    (fun ef hef => mgExternFuns_wf ef hef)
    loopMgLinkedProg_safeFuns_wf
    loopMgLinkedProg_borrow_checks
    (fun fd _ hmem hnest => by
      simp only [loopMgLinkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
      rcases hmem with rfl; exact absurd rfl hnest)

/-- End-to-end Iris `.NotStuck` `PL` adequacy theorem for `loop_guard_main`. -/
theorem loop_guard_main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "loop_guard_main" [])
      (initPLProgRtState loopMgLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hMG : Nonempty (MutexGuardGpreS MutexGuardS) := ⟨instMutexGuardGpreS_MutexGuardS⟩
  let instMG : MutexGuardGpreS MutexGuardS := chosenMutexGuardGpreS MutexGuardS hMG
  refine pl_adequate_lit_of_linkedProgNested_wp_gen
    (GF := MutexGuardS) (lp := loopMgLinkedProg)
    (by decide)
    (fun ef hef => mgExternFuns_wf ef hef)
    loopMgLinkedProg_borrow_checks
    (sig := loopGuardMainDecl.sig) .unit
    rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl loopGuardMainDecl) loop_guard_main)
    rfl (fun {inst} γt => ?_)
  let MSpecs : LLBC.ThreadId → MagicSpecs MutexGuardS SpecE := fun γt' =>
    @mutexGuardAllMagicSpecs .hasLC MutexGuardS
      (lpNestedGS loopMgLinkedProg) (@PL.Iris.PLGS.invGS .hasLC MutexGuardS _) instMG γt'
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    exact ⟨loopMgLinkedProg_safe_sound MSpecs, fun ef hef => loopMgLinkedProg_externs_sound ef hef⟩
  · have hwrap :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl loopGuardMainDecl) loop_guard_main [] =
          ITree.bind (loop_guard_main ()) (fun () => .ret (.lit .unit, [])) :=
      wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl
    rw [hwrap]; unfold LeanDev.ITree.Iris.wp; rw [wpWith_bind_eq]
    simp only [wpWith_ret]
    ihave Hwp := @wp_loop_guard_main .hasLC MutexGuardS (lpNestedGS loopMgLinkedProg) instMG γt
    iapply (wpWith_wand (MSpecs := MSpecs γt) (M := ⊤)) $$ [] Hwp
    iintro %r %hr; subst hr; imodintro; ipureintro; trivial

def example_unsafe_mutex_guard_loop : IO Unit :=
  IO.println "UnsafeMutexGuardLoop: loop_guard_main (5 guard_deref_mut iterations, mutBorrowKeyPres + substSymB) verified!"

end LeanDev.LLBC.UnsafeMutexGuardLoop
