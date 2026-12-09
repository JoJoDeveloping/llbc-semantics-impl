import LeanDev.Examples.Lib.MutexGuardBorrow
import LeanDev.Examples.Lib.MemSwap

/-!
# Direct `PL`-Level Iris `.NotStuck` Adequacy for `Mutex<&'2 mut Int>` (`MutexBorrowAdequacy`)

Defines a closed hand-written `PL.Prog` (`mutexBorrowSwapPLProg`) containing the real `PL`
implementations:
- `mutexNewPLDeclOf (.refMut 2 .int) "mutex_new"`
- `mutexLockPLDeclOf "mutex_lock"`
- `guardDerefMutPLDeclOf "guard_deref_mut"`
- `guardDropPLDeclOf "guard_drop"`
- `memSwapPLDeclOf (.refMut 2 .int) "mem_swap"`
- `mainMutexBorrowSwapPLDecl` (`"main_mutex_borrow_swap"`):
  allocates `x = 10`, `y = 20`, wraps `&'2 mut Int` into two mutexes `m1, m2`, locks both,
  mutably dereferences both (`p1, p2`), swaps the two inner `&'2 mut Int` pointers via
  `mem_swap(p1, p2)`, mutates `**p1 := 99` and `**p2 := 42`, drops both guards, locks and
  dereferences both mutexes a second time, reads `v1 = 99` and `v2 = 42`, drops both guards,
  and returns `v1 - v2 = 57`.

Proves the closed, unconditional **direct `PL`-level** Iris `.NotStuck` adequacy theorem
`mutex_borrow_swap_adequate` by composing `MutexGuardBorrow.lean`'s `mutexBorrowAdtEnv`,
`mutexBorrowAdtEnv_wf`, and Section 2 `LWP` specs (`mutex_new_borrow_wp`,
`mutex_lock_borrow_wp`, `guard_deref_mut_borrow_wp`, `guard_drop_borrow_wp`) with
`memSwapPLDeclOf` (only standard axioms `[propext, Classical.choice, Quot.sound]`).
Note: `mainMutexBorrowSwapPLDecl` is a hand-written `PL` client rather than an
`LLBC`-compiled / `BorrowChecksSafeNested`-checked program, since safe `LinkedProgNested`
linking of `guard_deref_mut` on `MutexGuard<'0, &'2 mut Int>` remains open behind `.adt`
`flatMut`.
-/

namespace LeanDev.LLBC.MutexBorrowAdequacy

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.MutexGuardLib
open LeanDev.LLBC.MemSwapLib
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Closed `PL.Prog` (`mutexBorrowSwapPLProg`) -/

section ProgDefs

def mainMutexBorrowSwapPLDecl : PL.FunDecl :=
  { name := "main_mutex_borrow_swap"
    params := []
    locals :=
      [ ("ax", 1), ("ay", 1),
        ("m1", 2), ("m2", 2),
        ("rm1", 1), ("rm2", 1),
        ("g1", 1), ("g2", 1),
        ("rg1", 1), ("rg2", 1),
        ("p1", 1), ("p2", 1),
        ("q1", 1), ("q2", 1),
        ("u", 1),
        ("v1", 1), ("v2", 1) ]
    retVar := "ret"
    retSz := 1
    body :=
      .seq (.alloc (.var "ax") 1)
        (.seq (.assign (.deref (.var "ax")) (.op (.lit (.int 10))))
          (.seq (.alloc (.var "ay") 1)
            (.seq (.assign (.deref (.var "ay")) (.op (.lit (.int 20))))
              (.seq (.call (.var "m1") "mutex_new" [.copy (.var "ax") 1])
                (.seq (.call (.var "m2") "mutex_new" [.copy (.var "ay") 1])
                  (.seq (.assign (.var "rm1") (.rawPtr (.var "m1")))
                    (.seq (.assign (.var "rm2") (.rawPtr (.var "m2")))
                      (.seq (.call (.var "g1") "mutex_lock" [.copy (.var "rm1") 1])
                        (.seq (.call (.var "g2") "mutex_lock" [.copy (.var "rm2") 1])
                          (.seq (.assign (.var "rg1") (.rawPtr (.var "g1")))
                            (.seq (.assign (.var "rg2") (.rawPtr (.var "g2")))
                              (.seq (.call (.var "p1") "guard_deref_mut" [.copy (.var "rg1") 1])
                                (.seq (.call (.var "p2") "guard_deref_mut" [.copy (.var "rg2") 1])
                                  (.seq (.call (.var "u") "mem_swap" [.copy (.var "p1") 1, .copy (.var "p2") 1])
                                    (.seq (.assign (.var "q1") (.op (.copy (.deref (.var "p1")) 1)))
                                      (.seq (.assign (.deref (.var "q1")) (.op (.lit (.int 99))))
                                        (.seq (.assign (.var "q2") (.op (.copy (.deref (.var "p2")) 1)))
                                          (.seq (.assign (.deref (.var "q2")) (.op (.lit (.int 42))))
                                            (.seq (.call (.var "u") "guard_drop" [.copy (.var "g1") 1])
                                              (.seq (.call (.var "u") "guard_drop" [.copy (.var "g2") 1])
                                                (.seq (.call (.var "g1") "mutex_lock" [.copy (.var "rm1") 1])
                                                  (.seq (.call (.var "g2") "mutex_lock" [.copy (.var "rm2") 1])
                                                    (.seq (.call (.var "p1") "guard_deref_mut" [.copy (.var "rg1") 1])
                                                      (.seq (.call (.var "p2") "guard_deref_mut" [.copy (.var "rg2") 1])
                                                        (.seq (.assign (.var "q1") (.op (.copy (.deref (.var "p1")) 1)))
                                                          (.seq (.assign (.var "v1") (.op (.copy (.deref (.var "q1")) 1)))
                                                            (.seq (.assign (.var "q2") (.op (.copy (.deref (.var "p2")) 1)))
                                                              (.seq (.assign (.var "v2") (.op (.copy (.deref (.var "q2")) 1)))
                                                                (.seq (.call (.var "u") "guard_drop" [.copy (.var "g1") 1])
                                                                  (.seq (.call (.var "u") "guard_drop" [.copy (.var "g2") 1])
                                                                    (.seq (.assign (.var "ret")
                                                                      (.binop .sub (.copy (.var "v1") 1) (.copy (.var "v2") 1)))
                                                                      .ret))))))))))))))))))))))))))))))) }

def mutexBorrowSwapPLProg : PL.Prog :=
  [ mutexNewPLDeclOf (.refMut 2 .int) "mutex_new",
    mutexLockPLDeclOf "mutex_lock",
    guardDerefMutPLDeclOf "guard_deref_mut",
    guardDropPLDeclOf "guard_drop",
    memSwapPLDeclOf (.refMut 2 .int) "mem_swap",
    mainMutexBorrowSwapPLDecl ]

private theorem mutexBorrowSwapPLProg_nodup :
    (mutexBorrowSwapPLProg.map PL.FunDecl.name).Nodup := by
  decide

private theorem mainMutexBorrowSwapPLDecl_nodup :
    (mainMutexBorrowSwapPLDecl.params ++
      mainMutexBorrowSwapPLDecl.retVar ::
        mainMutexBorrowSwapPLDecl.locals.map Prod.fst).Nodup := by
  decide

private theorem mutexNew_nodup :
    ((mutexNewPLDeclOf (.refMut 2 .int) "mutex_new").params ++
      (mutexNewPLDeclOf (.refMut 2 .int) "mutex_new").retVar ::
        (mutexNewPLDeclOf (.refMut 2 .int) "mutex_new").locals.map Prod.fst).Nodup := by
  decide

private theorem mutexLock_nodup :
    ((mutexLockPLDeclOf "mutex_lock").params ++
      (mutexLockPLDeclOf "mutex_lock").retVar ::
        (mutexLockPLDeclOf "mutex_lock").locals.map Prod.fst).Nodup := by
  decide

private theorem guardDerefMut_nodup :
    ((guardDerefMutPLDeclOf "guard_deref_mut").params ++
      (guardDerefMutPLDeclOf "guard_deref_mut").retVar ::
        (guardDerefMutPLDeclOf "guard_deref_mut").locals.map Prod.fst).Nodup := by
  decide

private theorem guardDrop_nodup :
    ((guardDropPLDeclOf "guard_drop").params ++
      (guardDropPLDeclOf "guard_drop").retVar ::
        (guardDropPLDeclOf "guard_drop").locals.map Prod.fst).Nodup := by
  decide

private theorem memSwap_nodup :
    ((memSwapPLDeclOf (.refMut 2 .int) "mem_swap").params ++
      (memSwapPLDeclOf (.refMut 2 .int) "mem_swap").retVar ::
        (memSwapPLDeclOf (.refMut 2 .int) "mem_swap").locals.map Prod.fst).Nodup := by
  decide

end ProgDefs

/-! ## Section 2: `PL` Call Infrastructure & Modular Extern `LWP` Helpers -/

section Helpers

private theorem lwp_pl_call_invoke_env {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {fnName : PL.FunName} {plFd : PL.FunDecl} {argVals : List PL.PLVal}
    {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    (hlen : plFd.params.length = argVals.length)
    (hnodup : (plFd.params ++ plFd.retVar :: plFd.locals.map Prod.fst).Nodup) :
    (fnName ↦fn plFd) -∗
    ▷ (∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = argVals.length ∧ localBlocks'.length = plFd.locals.length ∧
          (∀ x, calleeEnv x = PL.lookupVarBlock
            (plFd.params.zip paramBlocks ++ (plFd.retVar, retBlock) ::
              (plFd.locals.map Prod.fst).zip localBlocks') x)⌝ -∗
        (retBlock ↦sz plFd.retSz) -∗ (⟨retBlock, 0⟩ ↦slice (List.replicate plFd.retSz .bot)) -∗
        PL.Iris.ownBlocks (paramBlocks.zip argVals ++
          localBlocks'.zip (plFd.locals.map (fun p => List.replicate p.2 .bot))) -∗
        LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock plFd.retSz
            (PL.Iris.toRuntimeStmt calleeEnv plFd.body)) s E Φ) -∗
    LLBC.Iris.LWP γt (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals)) s E Φ := by
  unfold LLBC.Iris.LWP
  iintro #Hfn Hbody Hth
  iapply _root_.Iris.ProgramLogic.wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases PL.Iris.plStateInterp_fn_lookup $$ Hσ Hfn with %hfd
  obtain ⟨calleeEnv, heap', localBlocks, retBlock, hinit⟩ :=
    PL.Iris.initCallFrame_isSome_of_nodup σ₁.heap plFd argVals hlen hnodup
  have Hred : _root_.Iris.ProgramLogic.BaseStep.Reducible
      (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals), σ₁) :=
    ⟨[], .callWrap localBlocks retBlock plFd.retSz (PL.Iris.toRuntimeStmt calleeEnv plFd.body),
      { σ₁ with heap := heap' }, [], .callS rfl hfd hinit⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset; iintro Hclose
  isplit
  · ipureintro; cases s with
    | NotStuck => exact _root_.Iris.ProgramLogic.EctxLanguage.primStep_reducible_of_baseStep_reducible Hred
    | MaybeStuck => trivial
  iintro !> %e₂ %σ₂ %efs %hprim _
  have hstep := _root_.Iris.ProgramLogic.EctxLanguage.baseStep_of_primStep_of_baseStep_reducible Hred hprim
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (PL.Iris.HeadStep.callS rfl hfd hinit).deterministic hstep
  imod Hclose with -
  imod PL.Iris.plStateInterp_initCallFrame hinit $$ Hσ
    with ⟨%paramBlocks, %localBlocks', %hinfo, Hσ', Hret_sz, Hret_sl, Hbvs⟩
  rcases hinfo with ⟨rfl, hlen_p, hlen_l⟩
  have henv := LLBC.Iris.initCallFrame_calleeEnv hinit hlen_p
  imodintro; simp only [List.length_nil, Nat.add_zero, Algebra.BigOpL.bigOpL_nil]
  iframe Hσ'; iapply sep_emp.mpr
  iapply Hbody $$ %calleeEnv %paramBlocks %localBlocks' %retBlock
    %(⟨hlen_p, hlen_l, henv⟩) Hret_sz Hret_sl Hbvs Hth

private theorem lwp_pl_seq {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {s : Stuckness} {E : CoPset}
    {e₀ e₁ : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    LLBC.Iris.LWP γt e₀ s E (fun w =>
      match w with
      | .val _ => iprop(▷ LLBC.Iris.LWP γt e₁ s E Φ)
      | .eff eff => iprop(▷ Φ (.eff eff))) ⊢
      LLBC.Iris.LWP γt (PL.Iris.Expr.seq e₀ e₁) s E Φ := by
  unfold LLBC.Iris.LWP
  iintro He₀ Hth
  iapply PL.Iris.wp_seq
  ihave Hw := He₀ $$ Hth
  iapply (wp_wand (e := e₀)) $$ Hw
  iintro %w ⟨Hth', Hw⟩
  cases w with
  | val v =>
    iintro !>
    iapply Hw $$ Hth'
  | eff eff =>
    iintro !>
    iframe Hth' Hw

private theorem lwp_store_call_seq {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {s : Stuckness} {E : CoPset}
    {dest : PL.Addr} {old_vs : PL.PLVal} {fnName : PL.FunName} {args : List PL.PLVal}
    {e_next : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF}
    (hne : old_vs ≠ []) :
    (dest ↦slice old_vs) -∗
    LLBC.Iris.LWP γt (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs args)) s E (fun w =>
      match w with
      | .val vs =>
          iprop(⌜vs.length = old_vs.length⌝ ∗
          ▷ ((dest ↦slice vs) -∗ ▷ LLBC.Iris.LWP γt e_next s E Φ))
      | .eff eff => iprop(▷ Φ (.eff eff))) -∗
    LLBC.Iris.LWP γt
      (PL.Iris.Expr.seq
        (PL.Iris.Expr.store (.val (.val [.ptr dest]))
          (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs args)))
        e_next)
      s E Φ := by
  iintro Hdest Hcall
  iapply lwp_pl_seq
  rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr dest]))).fillItem
        (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs args)) =
      PL.Iris.Expr.store (.val (.val [.ptr dest]))
        (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs args)) from rfl]
  iapply LLBC.Iris.lwp_bind_fillItem
  iapply (LLBC.Iris.lwp_wand (e := PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs args)))
    $$ Hcall
  iintro %w Hpost
  cases w with
  | val vs =>
    icases Hpost with ⟨%hlen, Hcont⟩
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply LLBC.Iris.lwp_of_wp
    iapply (PL.Iris.wp_store hne hlen) $$ Hdest
    iintro !> Hdest'
    iapply Hcont $$ Hdest'
  | eff eff =>
    unfold LLBC.Iris.LWP
    iintro Hth
    iapply (PL.Iris.wp_bubble_eff (Ki := PL.Iris.EctxItem.storeR (.val (.val [.ptr dest]))) rfl)
    iintro !>
    iframe Hth
    iapply BI.later_intro
    iexact Hpost

private theorem pl_adequacy_of_plProg
    {prog : PL.Prog} (hnodup : (prog.map PL.FunDecl.name).Nodup)
    (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBC.Iris.LLBCBaseGS .hasLC MutexGuardS] (γt : LLBC.ThreadId),
      letI : LLBC.Iris.LLBCGS .hasLC MutexGuardS :=
        LLBC.Iris.LLBCGS.ofBase mutexBorrowAdtEnv mutexBorrowAdtEnv_wf
      LLBC.Iris.ownPLProg (GF := MutexGuardS) prog ⊢
        LLBC.Iris.LWP γt e .NotStuck ⊤ (fun v => iprop(⌜φ v⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck e
      (initPLProgRtState prog) (fun v _ => φ v) := by
  refine _root_.Iris.ProgramLogic.wp_adequacy (GF := MutexGuardS) .NotStuck e
    (initPLProgRtState prog) φ ?_
  intro inst κs
  imod (@PL.Iris.plGhost_init_empty_names .hasLC MutexGuardS
      instLLBCBaseGpreS_MutexGuardS.toPLGpreS inst (PL.Iris.Prog.toFnEnv prog))
    with ⟨%γfn, %γsz, %γcell, Hσ, Hfns⟩
  letI instBase : LLBC.Iris.LLBCBaseGS .hasLC MutexGuardS :=
    { toLLBCBaseGpreS := instLLBCBaseGpreS_MutexGuardS
      invGS := inst
      fnName := γfn
      sizeName := γsz
      cellName := γcell }
  letI instLLBC : LLBC.Iris.LLBCGS .hasLC MutexGuardS :=
    LLBC.Iris.LLBCGS.ofBase mutexBorrowAdtEnv mutexBorrowAdtEnv_wf
  imod LLBC.Iris.llbcThread_alloc_empty (hlc := .hasLC) (GF := MutexGuardS) with ⟨%γt, Hth⟩
  ihave #Hprog : LLBC.Iris.ownPLProg prog $$ [Hfns]
  · irevert Hfns
    exact BI.wand_intro_left (BI.sep_emp.1.trans (LLBC.Iris.ownPLProg_of_toFnEnv prog hnodup))
  ihave Hwp_l : @LLBC.Iris.LWP .hasLC MutexGuardS instLLBC γt e .NotStuck ⊤ (fun v => iprop(⌜φ v⌝)) $$ [Hprog]
  · iapply (@Hwp instBase γt) $$ Hprog
  imodintro
  iexists (fun σ _ => PL.Iris.PLStateInterp (hlc := .hasLC) (GF := MutexGuardS) σ), (fun _ => iprop(True))
  simp only []
  have hwp_wand :
      (LLBC.Iris.LLBCThread γt ∗
        @LLBC.Iris.LWP .hasLC MutexGuardS instLLBC γt e .NotStuck ⊤ (fun v => iprop(⌜φ v⌝))) ⊢
      WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜φ v⌝ }} := by
    refine BI.entails_trans BI.wand_elim_right ?_
    refine (BI.sep_emp.2.trans (BI.sep_mono _root_.Iris.wp_wand ?_)).trans BI.wand_elim_left
    istart; iintro _ %v ⟨_, %hφ⟩; ipureintro; exact hφ
  iframe Hσ
  iapply hwp_wand
  iframe Hth Hwp_l

private theorem lwp_seq_store_call1 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {s : Stuckness} {E : CoPset}
    {dest : PL.Addr} {old_vs : PL.PLVal} {fnName : PL.FunName}
    {b_arg : PL.BlockId} {vs_arg : PL.PLVal}
    {e_next : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF}
    (hne : old_vs ≠ []) (hne_a : vs_arg ≠ []) (hlen_a : vs_arg.length = 1) :
    (dest ↦slice old_vs) -∗
    (⟨b_arg, 0⟩ ↦slice vs_arg) -∗
    ((⟨b_arg, 0⟩ ↦slice vs_arg) -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs [vs_arg])) s E (fun w =>
        match w with
        | .val vs =>
            iprop(⌜vs.length = old_vs.length⌝ ∗
            ▷ ((dest ↦slice vs) -∗ ▷ LLBC.Iris.LWP γt e_next s E Φ))
        | .eff eff => iprop(▷ Φ (.eff eff)))) -∗
    LLBC.Iris.LWP γt
      (PL.Iris.Expr.seq
        (PL.Iris.Expr.store (.val (.val [.ptr dest]))
          (PL.Iris.Expr.call fnName [(PL.Iris.Expr.val (.val [.ptr ⟨b_arg, 0⟩])).load 1]))
        e_next)
      s E Φ := by
  iintro Hdest Harg Hcall
  iapply lwp_pl_seq
  rw [show PL.Iris.Expr.store (.val (.val [.ptr dest]))
        (PL.Iris.Expr.call fnName [(PL.Iris.Expr.val (.val [.ptr ⟨b_arg, 0⟩])).load 1]) =
      (PL.Iris.EctxItem.storeR (.val (.val [.ptr dest]))).fillItem
        (PL.Iris.Expr.call fnName [(PL.Iris.Expr.val (.val [.ptr ⟨b_arg, 0⟩])).load 1]) from rfl]
  iapply LLBC.Iris.lwp_bind_fillItem
  rw [show PL.Iris.Expr.call fnName [(PL.Iris.Expr.val (.val [.ptr ⟨b_arg, 0⟩])).load 1] =
      (PL.Iris.EctxItem.callArg fnName [] []).fillItem
        ((PL.Iris.Expr.val (.val [.ptr ⟨b_arg, 0⟩])).load 1) from rfl]
  iapply LLBC.Iris.lwp_bind_fillItem
  iapply LLBC.Iris.lwp_of_wp
  iapply (PL.Iris.wp_load (sz := 1) hlen_a hne_a) $$ Harg
  iintro !> Harg
  dsimp only [PL.Iris.EctxItem.fillItem, PL.Iris.EctxItem.valExprs, List.map, List.nil_append,
    List.cons_append]
  ihave Hc := Hcall $$ Harg
  iapply (LLBC.Iris.lwp_wand (e := PL.Iris.Expr.call fnName [.val (.val vs_arg)])) $$ Hc
  iintro %w Hpost
  cases w with
  | val vs =>
    icases Hpost with ⟨%hlen, Hcont⟩
    iapply LLBC.Iris.lwp_of_wp
    iapply (PL.Iris.wp_store hne hlen) $$ Hdest
    iintro !> Hdest'
    iapply Hcont $$ Hdest'
  | eff eff =>
    unfold LLBC.Iris.LWP
    iintro Hth
    rw [show PL.Iris.Expr.store (.val (.val [.ptr dest])) (.val (.eff eff)) =
        (PL.Iris.EctxItem.storeR (.val (.val [.ptr dest]))).fillItem (.val (.eff eff)) from rfl]
    iapply (PL.Iris.wp_bubble_eff (Ki := PL.Iris.EctxItem.storeR (.val (.val [.ptr dest]))) rfl)
    iintro !>
    iframe Hth
    iapply BI.later_intro
    iexact Hpost

private theorem lwp_seq_store_call2 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {s : Stuckness} {E : CoPset}
    {dest : PL.Addr} {old_vs : PL.PLVal} {fnName : PL.FunName}
    {b1 b2 : PL.BlockId} {vs1 vs2 : PL.PLVal}
    {e_next : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF}
    (hne : old_vs ≠ []) (hne1 : vs1 ≠ []) (hlen1 : vs1.length = 1)
    (hne2 : vs2 ≠ []) (hlen2 : vs2.length = 1) :
    (dest ↦slice old_vs) -∗
    (⟨b1, 0⟩ ↦slice vs1) -∗
    (⟨b2, 0⟩ ↦slice vs2) -∗
    ((⟨b1, 0⟩ ↦slice vs1) -∗ (⟨b2, 0⟩ ↦slice vs2) -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs [vs1, vs2])) s E (fun w =>
        match w with
        | .val vs =>
            iprop(⌜vs.length = old_vs.length⌝ ∗
            ▷ ((dest ↦slice vs) -∗ ▷ LLBC.Iris.LWP γt e_next s E Φ))
        | .eff eff => iprop(▷ Φ (.eff eff)))) -∗
    LLBC.Iris.LWP γt
      (PL.Iris.Expr.seq
        (PL.Iris.Expr.store (.val (.val [.ptr dest]))
          (PL.Iris.Expr.call fnName
            [(PL.Iris.Expr.val (.val [.ptr ⟨b1, 0⟩])).load 1,
             (PL.Iris.Expr.val (.val [.ptr ⟨b2, 0⟩])).load 1]))
        e_next)
      s E Φ := by
  iintro Hdest H1 H2 Hcall
  iapply lwp_pl_seq
  rw [show PL.Iris.Expr.store (.val (.val [.ptr dest]))
        (PL.Iris.Expr.call fnName
          [(PL.Iris.Expr.val (.val [.ptr ⟨b1, 0⟩])).load 1,
           (PL.Iris.Expr.val (.val [.ptr ⟨b2, 0⟩])).load 1]) =
      (PL.Iris.EctxItem.storeR (.val (.val [.ptr dest]))).fillItem
        (PL.Iris.Expr.call fnName
          [(PL.Iris.Expr.val (.val [.ptr ⟨b1, 0⟩])).load 1,
           (PL.Iris.Expr.val (.val [.ptr ⟨b2, 0⟩])).load 1]) from rfl]
  iapply LLBC.Iris.lwp_bind_fillItem
  rw [show PL.Iris.Expr.call fnName
        [(PL.Iris.Expr.val (.val [.ptr ⟨b1, 0⟩])).load 1,
         (PL.Iris.Expr.val (.val [.ptr ⟨b2, 0⟩])).load 1] =
      (PL.Iris.EctxItem.callArg fnName []
          [(PL.Iris.Expr.val (.val [.ptr ⟨b2, 0⟩])).load 1]).fillItem
        ((PL.Iris.Expr.val (.val [.ptr ⟨b1, 0⟩])).load 1) from rfl]
  iapply LLBC.Iris.lwp_bind_fillItem
  iapply LLBC.Iris.lwp_of_wp
  iapply (PL.Iris.wp_load (sz := 1) hlen1 hne1) $$ H1
  iintro !> H1
  dsimp only [PL.Iris.EctxItem.fillItem, PL.Iris.EctxItem.valExprs, List.map, List.nil_append]
  rw [show PL.Iris.Expr.call fnName
        [.val (.val vs1), (PL.Iris.Expr.val (.val [.ptr ⟨b2, 0⟩])).load 1] =
      (PL.Iris.EctxItem.callArg fnName [vs1] []).fillItem
        ((PL.Iris.Expr.val (.val [.ptr ⟨b2, 0⟩])).load 1) from rfl]
  iapply LLBC.Iris.lwp_bind_fillItem
  iapply LLBC.Iris.lwp_of_wp
  iapply (PL.Iris.wp_load (sz := 1) hlen2 hne2) $$ H2
  iintro !> H2
  dsimp only [PL.Iris.EctxItem.fillItem, PL.Iris.EctxItem.valExprs, List.map, List.nil_append,
    List.cons_append]
  ihave Hc := Hcall $$ H1 H2
  iapply (LLBC.Iris.lwp_wand (e := PL.Iris.Expr.call fnName [.val (.val vs1), .val (.val vs2)])) $$ Hc
  iintro %w Hpost
  cases w with
  | val vs =>
    icases Hpost with ⟨%hlen, Hcont⟩
    iapply LLBC.Iris.lwp_of_wp
    iapply (PL.Iris.wp_store hne hlen) $$ Hdest
    iintro !> Hdest'
    iapply Hcont $$ Hdest'
  | eff eff =>
    unfold LLBC.Iris.LWP
    iintro Hth
    rw [show PL.Iris.Expr.store (.val (.val [.ptr dest])) (.val (.eff eff)) =
        (PL.Iris.EctxItem.storeR (.val (.val [.ptr dest]))).fillItem (.val (.eff eff)) from rfl]
    iapply (PL.Iris.wp_bubble_eff (Ki := PL.Iris.EctxItem.storeR (.val (.val [.ptr dest]))) rfl)
    iintro !>
    iframe Hth
    iapply BI.later_intro
    iexact Hpost

private theorem lwp_mutex_new_borrow_seq {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {b_ax b_m : PL.BlockId} {a_x : PL.Addr} {n : Int}
    {e_next : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF}
    (hadt_m : ∀ τ : LLBC.Ty, τ.hasBorrows = Bool.true →
      LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
        (mutexSpec τ) = mutex3BorrowSemAdtEntry τ)
    (name : String := "mutex_new") :
    (name ↦fn mutexNewPLDeclOf (.refMut 2 .int) name) -∗
    (⟨b_m, 0⟩ ↦slice [.bot, .bot]) -∗
    (⟨b_ax, 0⟩ ↦slice [.ptr a_x]) -∗
    (a_x ↦slice [.lit (.int n)]) -∗
    ▷ (∀ (mid : Nat) (ρ' : LLBC.RegionVar) (shrAux : LLBC.ModelVal),
        (⟨b_ax, 0⟩ ↦slice [.ptr a_x]) -∗
        mutex3Model mid (1 : _root_.Iris.Qp).half (LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n, 0) -∗
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
        mutex3BorrowAdtShr (.refMut ρ' .int) γt 1 ⟨b_m, 0⟩ (.nat mid) shrAux -∗
        LLBC.Iris.LWP γt e_next .NotStuck ⊤ Φ) -∗
    LLBC.Iris.LWP γt
      (PL.Iris.Expr.seq
        (PL.Iris.Expr.store (.val (.val [.ptr ⟨b_m, 0⟩]))
          (PL.Iris.Expr.call name [(PL.Iris.Expr.val (.val [.ptr ⟨b_ax, 0⟩])).load 1]))
        e_next)
      .NotStuck ⊤ Φ := by
  letI : _root_.Iris.InvGS_gen hlc GF := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro #Hfn Hbm Hbax Hax Hcont
  iapply (lwp_seq_store_call1 (old_vs := [.bot, .bot]) (b_arg := b_ax) (vs_arg := [.ptr a_x])
    (by simp) (by simp) (by rfl)) $$ Hbm Hbax
  iintro Hbax
  iapply (lwp_pl_call_invoke_env (plFd := mutexNewPLDeclOf (.refMut 2 .int) name)
    rfl (by dsimp only [mutexNewPLDeclOf]; decide)) $$ Hfn
  iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hblocks
  rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
  obtain ⟨b_x, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa using hlen_pb)
  rcases localBlocks' with _ | _ <;> simp [mutexNewPLDeclOf] at hlen_lb
  have h_x : calleeEnv "x" = some b_x := by simpa [mutexNewPLDeclOf] using henv "x"
  have h_ret : calleeEnv "ret" = some retBlock := by simpa [mutexNewPLDeclOf] using henv "ret"
  irevert Hblocks
  simp only [List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right,
    List.cons_append, List.nil_append, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Hbx_sz, Hbx_sl, _⟩
  iapply LLBC.Iris.fupd_lwp
  imod (LLBC.Iris.loanAddrTok_alloc a_x) with ⟨%ℓ_x, #Haddr_x⟩
  icases (PL.Iris.pointsToSlice_singleton a_x (.own 1) (.lit (.int n))).mp $$ Hax with Hax_c
  have hsym_x : LLBCSharp.IrisWP.SymTyMatchesOwn (.refMut 2 .int)
      (.borrowMut ℓ_x (.lit (.int n))) (.lit (.int n)) :=
    .refMut rfl rfl rfl rfl (by dsimp only [LLBCSharp.eraseTyData]; exact .litInt n)
      (fun _ => .int n) (fun h => by simp [LLBCSharp.Ty.hasBorrows] at h)
  have hna_x : valHasNoAdt (.borrowMut ℓ_x (.lit (.int n))) = Bool.true := rfl
  have hlen_x : ([PL.Cell.ptr a_x] : PL.PLVal).length = (LLBC.Ty.refMut 2 .int).sizeof := rfl
  have h_own_eq := ownValNoAdt_eq_ownVal (inst := instGS) hna_x γt [.ptr a_x]
  ihave Hown_noadt : ownValNoAdt (.borrowMut ℓ_x (.lit (.int n))) [.ptr a_x] $$ [Hax_c]
  · rw [h_own_eq]
    iapply (UnsafeAutomation.ownVal_borrowMut_intro γt ℓ_x a_x (.lit (.int n)))
      $$ Haddr_x [Hax_c]
    rw [LLBC.Iris.ownValCells_lit]; dsimp only [PL.compileLit]; iexact Hax_c
  have hm := hasMutexBorrowMagicSpecs_self (hlc := hlc) (GF := GF)
  have hmIn := mutexBorrowMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  have hwp := wp_mutex3_new_borrow_trigger hmIn (M := (⊤ : CoPset)) (Φ_panic := iprop(False))
    (.refMut 2 .int) n
  have hdt : LLBCSharp.DataValHasTy
      (LLBCSharp.toDataVal (toSymbolicTy (.refMut 2 .int)) n)
      (LLBCSharp.eraseTyData (toSymbolicTy (.refMut 2 .int))) := by
    dsimp only [LLBCSharp.toDataVal, toSymbolicTy, LLBCSharp.eraseTyData, LLBCSharp.DataValHasTy]
    exact .litInt n
  ihave Hwp_new := hwp $$ %hdt
  irevert Hwp_new Hret_sz Hret_sl
  dsimp only [LLBCSharp.toDataVal, toSymbolicTy, mutexNewPLDeclOf, LLBC.Ty.sizeof, List.replicate]
  iintro Hwp_new Hret_sz Hret_sl
  have hmut_wp := mutex_new_borrow_wp (instGS := instGS) (st := .NotStuck) (E := (⊤ : CoPset))
      (γt := γt) hm (Φ_panic := iprop(False))
      (Φ := fun w => match w with
        | .val vs => iprop(⌜vs.length = ([PL.Cell.bot, PL.Cell.bot] : PL.PLVal).length⌝ ∗
            ▷ ((⟨b_m, 0⟩ ↦slice vs) -∗ ▷ LLBC.Iris.LWP γt e_next .NotStuck ⊤ Φ))
        | .eff eff => iprop(▷ Φ (.eff eff)))
      (.refMut 2 .int) (hadt_m (.refMut 2 .int) rfl)
      (.borrowMut ℓ_x (.lit (.int n))) (.lit (.int n)) [.ptr a_x] hsym_x hna_x hlen_x
      h_x h_ret name
  dsimp only [mutexNewPLDeclOf, LLBC.Ty.sizeof, List.replicate] at hmut_wp
  iapply hmut_wp $$ Hret_sz Hret_sl [Hbx_sz] Hbx_sl Hown_noadt [Hwp_new Hbax Hcont]
  · iexact Hbx_sz
  · iapply (LeanDev.ITree.Iris.wpWith_wand (GF := GF)
      (MSpecs := mutexGuardBorrowAllMagicSpecs γt) (M := (⊤ : CoPset))) $$ [Hbax Hcont] Hwp_new
    iintro %mid ⟨Hmod, Hlf⟩
    iintro %vs_ret %v_ret_llbc ⟨%hvs_ret_eq, %hlen_vs_ret, %hsz_v_ret, %hsym_ret⟩ Hown_ret
    imodintro
    match v_ret_llbc, hsym_ret with
    | .adt s_llbc _ ownAux_ret vs_ret', .adt heq_s hmv_ret hlen_ret _ =>
      have ⟨ρ', hs_eq_spec⟩ : ∃ ρ' : LLBC.RegionVar, s_llbc = mutexSpec (.refMut ρ' .int) := by
        cases heq_s with
        | mk hlen hargs =>
          rcases hargs with _ | ⟨hhd, htl⟩
          cases htl
          cases hhd with
          | refMut ρ' _ hinner =>
            cases hinner
            have hrs : _ = ([] : List LLBC.RegionVar) := List.length_eq_zero_iff.mp hlen
            subst hrs
            exact ⟨ρ', rfl⟩
      have hlen_ret2 : vs_ret.length = 2 := by
        simpa [mutexSpec, LLBC.AdtSpec.sizeof, LLBC.Ty.sizeof] using hlen_vs_ret
      isplit; · ipureintro; exact hlen_ret2
      iintro !> Hbm'
      iintro !>
      iapply LLBC.Iris.fupd_lwp
      irevert Hown_ret
      rw [hs_eq_spec]
      dsimp only [LLBC.Iris.ownVal, LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
      rw [hadt_m (.refMut ρ' .int) rfl]
      iintro ⟨⟨%hs_eq, _⟩, ⟨%hlen_v', Hadt_own⟩⟩
      ihave Hshr_fupd :
          |={⊤}=> ∃ shrAux, mutex3BorrowAdtShr (.refMut ρ' .int) γt 1 ⟨b_m, 0⟩ (.nat mid) shrAux $$ [Hbm' Hadt_own]
      · have hshare := (mutex3BorrowSemAdtEntry (GF := GF) (.refMut ρ' .int)).share
          (E := (⊤ : CoPset)) (γt := γt) (a := ⟨b_m, 0⟩) (mv := .nat mid)
          (ownAux := ownAux_ret) (vs := vs_ret') hlen_v'
        dsimp only [mutex3BorrowSemAdtEntry] at hshare
        irevert Hadt_own; dsimp only [mutex3BorrowSemAdtEntry]; iintro Hadt_own
        iapply hshare
        rw [hs_eq]; iframe Hbm' Hadt_own
      imod Hshr_fupd with ⟨%shrAux, Hshr⟩
      imodintro
      iapply Hcont $$ %mid %ρ' %shrAux Hbax Hmod Hlf Hshr

private theorem lwp_mem_swap_ptr_seq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {b_ret b_p1 b_p2 : PL.BlockId} {old_u : PL.PLVal} {a_p1 a_p2 a1 a2 : PL.Addr}
    {e_next : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF}
    (hne_u : old_u ≠ []) (hlen_u : old_u.length = 1)
    (name : String := "mem_swap") :
    (name ↦fn memSwapPLDeclOf (.refMut 2 .int) name) -∗
    (⟨b_ret, 0⟩ ↦slice old_u) -∗
    (⟨b_p1, 0⟩ ↦slice [.ptr a_p1]) -∗
    (⟨b_p2, 0⟩ ↦slice [.ptr a_p2]) -∗
    (a_p1 ↦slice [.ptr a1]) -∗
    (a_p2 ↦slice [.ptr a2]) -∗
    ▷ ((⟨b_ret, 0⟩ ↦slice [.lit .unit]) -∗
        (⟨b_p1, 0⟩ ↦slice [.ptr a_p1]) -∗ (⟨b_p2, 0⟩ ↦slice [.ptr a_p2]) -∗
        (a_p1 ↦slice [.ptr a2]) -∗ (a_p2 ↦slice [.ptr a1]) -∗
        LLBC.Iris.LWP γt e_next .NotStuck ⊤ Φ) -∗
    LLBC.Iris.LWP γt
      (PL.Iris.Expr.seq
        (PL.Iris.Expr.store (.val (.val [.ptr ⟨b_ret, 0⟩]))
          (PL.Iris.Expr.call name
            [(PL.Iris.Expr.val (.val [.ptr ⟨b_p1, 0⟩])).load 1,
             (PL.Iris.Expr.val (.val [.ptr ⟨b_p2, 0⟩])).load 1]))
        e_next)
      .NotStuck ⊤ Φ := by
  iintro #Hfn Hbret Hbp1 Hbp2 Hap1 Hap2 Hcont
  iapply (lwp_seq_store_call2 (b1 := b_p1) (vs1 := [.ptr a_p1]) (b2 := b_p2) (vs2 := [.ptr a_p2])
    hne_u (by simp) (by rfl) (by simp) (by rfl)) $$ Hbret Hbp1 Hbp2
  iintro Hbp1 Hbp2
  iapply (lwp_pl_call_invoke_env (plFd := memSwapPLDeclOf (.refMut 2 .int) name)
    rfl (by dsimp only [memSwapPLDeclOf]; decide)) $$ Hfn
  iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hblocks
  rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
  obtain ⟨b_a, b_b, rfl⟩ := UnsafeAutomation.list_exists_2_of_len_eq (by simpa using hlen_pb)
  obtain ⟨b_tmp, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa [memSwapPLDeclOf] using hlen_lb)
  have h_a : calleeEnv "a" = some b_a := by simpa [memSwapPLDeclOf] using henv "a"
  have h_b : calleeEnv "b" = some b_b := by simpa [memSwapPLDeclOf] using henv "b"
  have h_tmp : calleeEnv "tmp" = some b_tmp := by simpa [memSwapPLDeclOf] using henv "tmp"
  have h_ret : calleeEnv "ret" = some retBlock := by simpa [memSwapPLDeclOf] using henv "ret"
  irevert Hblocks
  simp only [memSwapPLDeclOf, LLBC.Ty.sizeof, List.zip_cons_cons, List.zip_nil_left,
    List.cons_append, List.nil_append, List.map, List.replicate,
    PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Hba_sz, Hba_sl, Hbb_sz, Hbb_sl, Hbtmp_sz, Hbtmp_sl, _⟩
  iapply LLBC.Iris.lwp_of_wp
  iapply UnsafeAutomation.wp_callWrap_bind
  dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand,
    PL.Iris.toRuntimePlace]
  rw [h_a, h_b, h_tmp, h_ret]
  dsimp only
  -- Step 1: tmp := *a
  iapply PL.Iris.wp_seq
  rw [show ((PL.Iris.Expr.val (.val [.ptr ⟨b_tmp, 0⟩])).store
          (((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1).load 1)) =
        (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_tmp, 0⟩]))).fillItem
          (((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1).load 1) from rfl]
  iapply PL.Iris.wp_bind_fillItem
  rw [show (((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1).load 1) =
        (PL.Iris.EctxItem.load 1).fillItem
          ((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1) from rfl]
  iapply PL.Iris.wp_bind_fillItem
  iapply (PL.Iris.wp_load (sz := 1) (by rfl) (by simp)) $$ Hba_sl
  iintro !> Hba_sl
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_load (sz := 1) (by rfl) (by simp)) $$ Hap1
  iintro !> Hap1
  iapply (PL.Iris.wp_store (by simp) (by rfl)) $$ Hbtmp_sl
  iintro !> Hbtmp_sl
  iintro !>
  -- Step 2: *a := *b
  iapply PL.Iris.wp_seq
  rw [show (((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1).store
          (((PL.Iris.Expr.val (.val [.ptr ⟨b_b, 0⟩])).load 1).load 1)) =
        (PL.Iris.EctxItem.storeR
          ((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1)).fillItem
          (((PL.Iris.Expr.val (.val [.ptr ⟨b_b, 0⟩])).load 1).load 1) from rfl]
  iapply PL.Iris.wp_bind_fillItem
  rw [show (((PL.Iris.Expr.val (.val [.ptr ⟨b_b, 0⟩])).load 1).load 1) =
        (PL.Iris.EctxItem.load 1).fillItem
          ((PL.Iris.Expr.val (.val [.ptr ⟨b_b, 0⟩])).load 1) from rfl]
  iapply PL.Iris.wp_bind_fillItem
  iapply (PL.Iris.wp_load (sz := 1) (by rfl) (by simp)) $$ Hbb_sl
  iintro !> Hbb_sl
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_load (sz := 1) (by rfl) (by simp)) $$ Hap2
  iintro !> Hap2
  rw [show (((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1).store
          (.val (.val [.ptr a2]))) =
        (PL.Iris.EctxItem.storeL [.ptr a2]).fillItem
          ((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1) from rfl]
  iapply PL.Iris.wp_bind_fillItem
  iapply (PL.Iris.wp_load (sz := 1) (by rfl) (by simp)) $$ Hba_sl
  iintro !> Hba_sl
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_store (by simp) (by rfl)) $$ Hap1
  iintro !> Hap1
  iintro !>
  -- Step 3: *b := tmp
  iapply PL.Iris.wp_seq
  rw [show (((PL.Iris.Expr.val (.val [.ptr ⟨b_b, 0⟩])).load 1).store
          ((PL.Iris.Expr.val (.val [.ptr ⟨b_tmp, 0⟩])).load 1)) =
        (PL.Iris.EctxItem.storeR
          ((PL.Iris.Expr.val (.val [.ptr ⟨b_b, 0⟩])).load 1)).fillItem
          ((PL.Iris.Expr.val (.val [.ptr ⟨b_tmp, 0⟩])).load 1) from rfl]
  iapply PL.Iris.wp_bind_fillItem
  iapply (PL.Iris.wp_load (sz := 1) (by rfl) (by simp)) $$ Hbtmp_sl
  iintro !> Hbtmp_sl
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [show (((PL.Iris.Expr.val (.val [.ptr ⟨b_b, 0⟩])).load 1).store
          (.val (.val [.ptr a1]))) =
        (PL.Iris.EctxItem.storeL [.ptr a1]).fillItem
          ((PL.Iris.Expr.val (.val [.ptr ⟨b_b, 0⟩])).load 1) from rfl]
  iapply PL.Iris.wp_bind_fillItem
  iapply (PL.Iris.wp_load (sz := 1) (by rfl) (by simp)) $$ Hbb_sl
  iintro !> Hbb_sl
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_store (by simp) (by rfl)) $$ Hap2
  iintro !> Hap2
  iintro !>
  -- Step 4: ret := ()
  iapply PL.Iris.wp_seq
  iapply (PL.Iris.wp_store (by simp) (by rfl)) $$ Hret_sl
  iintro !> Hret_sl
  iintro !>
  -- Step 5: callWrap ret
  iapply PL.Iris.wp_val
  have hcw := PL.Iris.wp_callWrap_ret (GF := GF) (s := Stuckness.NotStuck) (E := (⊤ : CoPset))
    (Φ := fun w => match w with
      | .val vs => iprop(⌜vs.length = old_u.length⌝ ∗
          ▷ ((⟨b_ret, 0⟩ ↦slice vs) -∗ ▷ LLBC.Iris.LWP γt e_next .NotStuck ⊤ Φ))
      | .eff eff => iprop(▷ Φ (.eff eff)))
    (localBlocks := [b_a, b_b, b_tmp]) (retBlock := retBlock) (retSz := 1) (v_ret := [.lit .unit])
    [(b_a, [.ptr a_p1]), (b_b, [.ptr a_p2]), (b_tmp, [.ptr a1])] rfl (by simp)
  iapply hcw $$ [Hba_sz Hba_sl Hbb_sz Hbb_sl Hbtmp_sz Hbtmp_sl] Hret_sz Hret_sl
  · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iframe Hba_sz Hba_sl Hbb_sz Hbb_sl Hbtmp_sz Hbtmp_sl
  · iintro !>
    isplit; · ipureintro; exact hlen_u.symm
    iintro !> Hbret'
    iapply Hcont $$ Hbret' Hbp1 Hbp2 Hap1 Hap2

private theorem lwp_mutex_lock_borrow_seq {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {ρ' : LLBC.RegionVar}
    {b_m b_rm b_g : PL.BlockId} {old_g : PL.PLVal}
    {mid : Nat} {shrAux_m : LLBC.ModelVal} {n : Int}
    {e_next : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF}
    (hne_g : old_g ≠ []) (hlen_g : old_g.length = 1)
    (hadt_m : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      (mutexSpec (.refMut ρ' .int)) = mutex3BorrowSemAdtEntry (.refMut ρ' .int))
    (hadt_g : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      (mutexGuardSpec 0 (.refMut ρ' .int)) = mutexGuardBorrowSemAdtEntry 0 (.refMut ρ' .int))
    (name : String := "mutex_lock") :
    (name ↦fn mutexLockPLDeclOf name) -∗
    (⟨b_g, 0⟩ ↦slice old_g) -∗
    (⟨b_rm, 0⟩ ↦slice [.ptr ⟨b_m, 0⟩]) -∗
    mutex3BorrowAdtShr (.refMut ρ' .int) γt 1 ⟨b_m, 0⟩ (.nat mid) shrAux_m -∗
    mutex3Model mid (1 : _root_.Iris.Qp).half (LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n, 0) -∗
    mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
    ▷ (∀ (mgid : Nat) (ownAux_g : LLBC.ModelVal),
        (⟨b_g, 0⟩ ↦slice [.ptr ⟨b_m, 0⟩]) -∗
        (⟨b_rm, 0⟩ ↦slice [.ptr ⟨b_m, 0⟩]) -∗
        mutexGuardBorrowAdtOwn (.refMut ρ' .int) γt (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr ⟨b_m, 0⟩] -∗
        mutexGuardModel mgid (1 : _root_.Iris.Qp).half (LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n) -∗
        mutexGuardCinvTokBorrow (.refMut ρ' .int) mid mgid -∗
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half true -∗
        (LLBCSharp.IrisWP.concreteProjShr γt 0
            [(LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut ρ' .int)),
              .adt (mutexGuardSpec 0 (.refMut ρ' .int)) (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr ⟨b_m, 0⟩])]
          ={⊤}=∗
          mutex3BorrowAdtShr (.refMut ρ' .int) γt 1 ⟨b_m, 0⟩ (.nat mid) shrAux_m) -∗
        LLBC.Iris.LWP γt e_next .NotStuck ⊤ Φ) -∗
    LLBC.Iris.LWP γt
      (PL.Iris.Expr.seq
        (PL.Iris.Expr.store (.val (.val [.ptr ⟨b_g, 0⟩]))
          (PL.Iris.Expr.call name [(PL.Iris.Expr.val (.val [.ptr ⟨b_rm, 0⟩])).load 1]))
        e_next)
      .NotStuck ⊤ Φ := by
  letI : _root_.Iris.InvGS_gen hlc GF := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro #Hfn Hbg Hbrm Hshr Hmod Hlf Hcont
  iapply (lwp_seq_store_call1 (b_arg := b_rm) (vs_arg := [.ptr ⟨b_m, 0⟩])
    hne_g (by simp) (by rfl)) $$ Hbg Hbrm
  iintro Hbrm
  iapply (lwp_pl_call_invoke_env (plFd := mutexLockPLDeclOf name)
    rfl (by dsimp only [mutexLockPLDeclOf]; decide)) $$ Hfn
  iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hblocks
  rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
  obtain ⟨b_arg, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa using hlen_pb)
  obtain ⟨b_cas, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa [mutexLockPLDeclOf] using hlen_lb)
  have h_m : calleeEnv "m" = some b_arg := by simpa [mutexLockPLDeclOf] using henv "m"
  have h_cas : calleeEnv "cas_ok" = some b_cas := by simpa [mutexLockPLDeclOf] using henv "cas_ok"
  have h_ret : calleeEnv "ret" = some retBlock := by simpa [mutexLockPLDeclOf] using henv "ret"
  irevert Hblocks
  simp only [mutexLockPLDeclOf, List.zip_cons_cons, List.zip_nil_left,
    List.cons_append, List.nil_append, List.map, List.replicate,
    PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Hbarg_sz, Hbarg_sl, Hbcas_sz, Hbcas_sl, _⟩
  have hm := hasMutexBorrowMagicSpecs_self (hlc := hlc) (GF := GF)
  have hmIn := mutexBorrowMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  have hdt : LLBCSharp.DataValHasTy
      (LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n)
      (LLBCSharp.eraseTyData (toSymbolicTy (.refMut ρ' .int))) := by
    dsimp only [LLBCSharp.toDataVal, toSymbolicTy, LLBCSharp.eraseTyData, LLBCSharp.DataValHasTy]
    exact .litInt n
  have hwp := wp_mutex3_lock_borrow_trigger hmIn (M := (⊤ : CoPset)) (Φ_panic := iprop(False))
    (.refMut ρ' .int) mid n
  ihave Hwp_lk := hwp $$ %hdt Hmod Hlf
  have hmut_wp := mutex_lock_borrow_wp (instGS := instGS) (st := .NotStuck) (E := (⊤ : CoPset))
    _root_.CoPset.subseteq_top (γt := γt) hm (Φ_panic := iprop(False))
    (Φ := fun w => match w with
      | .val vs => iprop(⌜vs.length = old_g.length⌝ ∗
          ▷ ((⟨b_g, 0⟩ ↦slice vs) -∗ ▷ LLBC.Iris.LWP γt e_next .NotStuck ⊤ Φ))
      | .eff eff => iprop(▷ Φ (.eff eff)))
    (.refMut ρ' .int) (.refMut ρ' .int) rfl rfl (fun _ _ _ _ _ _ _ => rfl)
    hadt_m hadt_g (mid := mid) (a_m := ⟨b_m, 0⟩) (q := 1) (shrAux_m := shrAux_m)
    h_m h_cas h_ret name
  dsimp only [mutexLockPLDeclOf] at hmut_wp
  iapply hmut_wp $$ Hshr Hret_sz Hret_sl Hbarg_sz Hbarg_sl Hbcas_sz Hbcas_sl [Hwp_lk Hbrm Hcont]
  iapply (LeanDev.ITree.Iris.wpWith_wand (GF := GF)
    (MSpecs := mutexGuardBorrowAllMagicSpecs γt) (M := (⊤ : CoPset))) $$ [Hbrm Hcont] Hwp_lk
  iintro %p ⟨%hp1, Hmg, Htok, Hlf'⟩
  rcases p with ⟨mid1, mgid⟩
  dsimp only at hp1; subst hp1
  iintro %mgid1 %ownAux_g %hp_eq Hown_g Hrec
  injection hp_eq with _ hmgid_eq; subst hmgid_eq
  imodintro
  isplit; · ipureintro; exact hlen_g.symm
  iintro !> Hbg'
  iintro !>
  irevert Hown_g
  dsimp only [LLBC.Iris.ownVal, LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
  rw [hadt_g]
  iintro ⟨_, ⟨_, Hadt_own_g⟩⟩
  irevert Hadt_own_g; dsimp only [mutexGuardBorrowSemAdtEntry]; iintro Hadt_own_g
  ihave hrec' :
      (LLBCSharp.IrisWP.concreteProjShr γt 0
          [(LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut ρ' .int)),
            .adt (mutexGuardSpec 0 (.refMut ρ' .int)) (.prod (.nat mid1) (.nat mgid)) ownAux_g [.ptr ⟨b_m, 0⟩])]
        ={⊤}=∗
        mutex3BorrowAdtShr (.refMut ρ' .int) γt 1 ⟨b_m, 0⟩ (.nat mid1) shrAux_m) $$ [Hrec]
  · iintro Hproj
    ihave Hshr_cells := Hrec $$ %(.adtShr (mutexSpec (.refMut ρ' .int)) (.nat mid1) shrAux_m) %rfl Hproj
    imod Hshr_cells with Hshr'
    irevert Hshr'
    dsimp only [LLBC.Iris.shrValCells]
    rw [hadt_m]
    dsimp only [mutex3BorrowSemAdtEntry]
    iintro $
  iapply Hcont $$ %mgid %ownAux_g Hbg' Hbrm Hadt_own_g Hmg Htok Hlf' hrec'

private theorem lwp_guard_deref_mut_borrow_seq {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {ρ' : LLBC.RegionVar}
    {b_m b_g b_rg b_p : PL.BlockId} {old_p : PL.PLVal}
    {mid mgid : Nat} {ownAux_g : LLBC.ModelVal} {n_cur : Int}
    {e_next : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF}
    (hne_p : old_p ≠ []) (hlen_p : old_p.length = 1)
    (name : String := "guard_deref_mut") :
    (name ↦fn guardDerefMutPLDeclOf name) -∗
    (⟨b_p, 0⟩ ↦slice old_p) -∗
    (⟨b_rg, 0⟩ ↦slice [.ptr ⟨b_g, 0⟩]) -∗
    (⟨b_g, 0⟩ ↦slice [.ptr ⟨b_m, 0⟩]) -∗
    mutexGuardBorrowAdtOwn (.refMut ρ' .int) γt (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr ⟨b_m, 0⟩] -∗
    mutexGuardModel mgid (1 : _root_.Iris.Qp).half (LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n_cur) -∗
    ▷ (∀ (ℓ_v : LLBC.Loan) (a_v : PL.Addr),
        (⟨b_p, 0⟩ ↦slice [.ptr ⟨b_m, 1⟩]) -∗
        (⟨b_g, 0⟩ ↦slice [.ptr ⟨b_m, 0⟩]) -∗
        (⟨b_rg, 0⟩ ↦slice [.ptr ⟨b_g, 0⟩]) -∗
        (⟨b_m, 1⟩ ↦slice [.ptr a_v]) -∗
        (a_v ↦slice [.lit (.int n_cur)]) -∗
        (ℓ_v ↦addr a_v) -∗
        (∀ (n_new : Int) (ℓ_new : LLBC.Loan) (a_new : PL.Addr),
          (⟨b_m, 1⟩ ↦slice [.ptr a_new]) -∗
          (a_new ↦slice [.lit (.int n_new)]) -∗
          (ℓ_new ↦addr a_new) ={⊤}=∗
          mutexGuardBorrowAdtOwn (.refMut ρ' .int) γt (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr ⟨b_m, 0⟩] ∗
          mutexGuardModel mgid (1 : _root_.Iris.Qp).half
            (LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n_new)) -∗
        LLBC.Iris.LWP γt e_next .NotStuck ⊤ Φ) -∗
    LLBC.Iris.LWP γt
      (PL.Iris.Expr.seq
        (PL.Iris.Expr.store (.val (.val [.ptr ⟨b_p, 0⟩]))
          (PL.Iris.Expr.call name [(PL.Iris.Expr.val (.val [.ptr ⟨b_rg, 0⟩])).load 1]))
        e_next)
      .NotStuck ⊤ Φ := by
  letI : _root_.Iris.InvGS_gen hlc GF := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro #Hfn Hbp Hbrg Hbg Hown_g Hmg Hcont
  iapply (lwp_seq_store_call1 (b_arg := b_rg) (vs_arg := [.ptr ⟨b_g, 0⟩])
    hne_p (by simp) (by rfl)) $$ Hbp Hbrg
  iintro Hbrg
  iapply (lwp_pl_call_invoke_env (plFd := guardDerefMutPLDeclOf name)
    rfl (by dsimp only [guardDerefMutPLDeclOf]; decide)) $$ Hfn
  iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hblocks
  rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
  obtain ⟨b_arg, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa using hlen_pb)
  obtain ⟨b_mp, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa [guardDerefMutPLDeclOf] using hlen_lb)
  have h_g : calleeEnv "g" = some b_arg := by simpa [guardDerefMutPLDeclOf] using henv "g"
  have h_mp : calleeEnv "m_ptr" = some b_mp := by simpa [guardDerefMutPLDeclOf] using henv "m_ptr"
  have h_ret : calleeEnv "ret" = some retBlock := by simpa [guardDerefMutPLDeclOf] using henv "ret"
  irevert Hblocks
  simp only [guardDerefMutPLDeclOf, List.zip_cons_cons, List.zip_nil_left,
    List.cons_append, List.nil_append, List.map, List.replicate,
    PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Hbarg_sz, Hbarg_sl, Hbmp_sz, Hbmp_sl, _⟩
  icases (PL.Iris.pointsToSlice_singleton ⟨b_g, 0⟩ (.own 1) (.ptr ⟨b_m, 0⟩)).mp $$ Hbg with Hbg_c
  have hm := hasMutexBorrowMagicSpecs_self (hlc := hlc) (GF := GF)
  have hmIn := mutexBorrowMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  ihave Hwp_gd :
      wpWith (mutexGuardBorrowAllMagicSpecs γt) (⊤ : CoPset) iprop(False)
        (SpecE.call "mutexguard" "mut_enter"
          [LLBCSharp.DataVal.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          (.data (eraseTyData (toSymbolicTy (.refMut ρ' .int))))
          (some (1, .bot (.refMut ρ' .int))))
        (fun z_cur =>
          iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy (.refMut ρ' .int))) z_cur =
            LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n_cur⌝)) $$ [Hmg]
  · dsimp only [SpecE.call]
    rw [wpWith_trigger_inr (E := SpecE)]
    iapply (hmIn.2 ⟨"mutexguard", "mut_enter",
      [LLBCSharp.DataVal.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))],
      some (1, .bot (.refMut ρ' .int)),
      .data (eraseTyData (toSymbolicTy (.refMut ρ' .int)))⟩ (⊤ : CoPset) _ rfl)
    simp only [MagicSpecs.ofHoare, mutexGuardBorrowMagicSpec]
    imodintro
    iexists (LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n_cur)
    isplitl [Hmg]; · iexact Hmg
    iintro %r Hhr; iexact Hhr
  have hgd_wp := guard_deref_mut_borrow_wp (instGS := instGS) (st := .NotStuck) (E := (⊤ : CoPset))
    (γt := γt) hm (Φ_panic := iprop(False))
    (Φ := fun w => match w with
      | .val vs => iprop(⌜vs.length = old_p.length⌝ ∗
          ▷ ((⟨b_p, 0⟩ ↦slice vs) -∗ ▷ LLBC.Iris.LWP γt e_next .NotStuck ⊤ Φ))
      | .eff eff => iprop(▷ Φ (.eff eff)))
    (.refMut ρ' .int) (.refMut ρ' .int) rfl (mid := mid) (mgid := mgid) (ownAux_g := ownAux_g)
    (a_m := ⟨b_m, 0⟩) (a_g := ⟨b_g, 0⟩) h_g h_mp h_ret name
  dsimp only [guardDerefMutPLDeclOf] at hgd_wp
  iapply hgd_wp $$ Hown_g Hbg_c Hret_sz Hret_sl Hbarg_sz Hbarg_sl Hbmp_sz Hbmp_sl [Hwp_gd Hbrg Hcont]
  iapply (LeanDev.ITree.Iris.wpWith_wand (GF := GF)
    (MSpecs := mutexGuardBorrowAllMagicSpecs γt) (M := (⊤ : CoPset))) $$ [Hbrg Hcont] Hwp_gd
  iintro %z_cur %hz_cur
  iintro %v_v %hv_cur %vs_v ⟨%hlen_v, %hsym_v, %hna_v, %hhv_cur⟩ Hbg_c' Ham1 Hown_v Hclose
  imodintro
  isplit; · ipureintro; exact hlen_p.symm
  iintro !> Hbp'
  iintro !>
  icases (PL.Iris.pointsToSlice_singleton ⟨b_g, 0⟩ (.own 1) (.ptr ⟨b_m, 0⟩)).mpr $$ Hbg_c' with Hbg'
  rw [hz_cur] at hhv_cur
  rw [← hhv_cur] at hsym_v
  cases hsym_v with
  | @refMut _ _ ℓ_v v_inner _ his houter hnoshr hsz ht hv_plain hbor =>
    cases (hv_plain rfl)
    irevert Hown_v
    rw [ownValNoAdt_eq_ownVal (inst := instGS) hna_v γt vs_v]
    iintro Hown_v
    icases (UnsafeAutomation.ownVal_borrowMut_elim γt ℓ_v (.lit (.int n_cur)) vs_v) $$ Hown_v
      with ⟨%a_v, #Haddr_v, %hvs_v_eq, Hcells_v⟩
    subst hvs_v_eq
    irevert Hcells_v; rw [LLBC.Iris.ownValCells_lit]; dsimp only [PL.compileLit]; iintro Hcells_v
    icases (PL.Iris.pointsToSlice_singleton a_v (.own 1) (.lit (.int n_cur))).mpr $$ Hcells_v with Hav_sl
    irevert Hbp' Ham1; dsimp only [PL.Addr.shift]; rw [show (0 + 1 : Nat) = 1 from rfl]; iintro Hbp' Ham1
    ihave hclose' :
        (∀ (n_new : Int) (ℓ_new : LLBC.Loan) (a_new : PL.Addr),
          (⟨b_m, 1⟩ ↦slice [.ptr a_new]) -∗
          (a_new ↦slice [.lit (.int n_new)]) -∗
          (ℓ_new ↦addr a_new) ={⊤}=∗
          mutexGuardBorrowAdtOwn (.refMut ρ' .int) γt (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr ⟨b_m, 0⟩] ∗
          mutexGuardModel mgid (1 : _root_.Iris.Qp).half
            (LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n_new)) $$ [Hclose]
    · iintro %n_new %ℓ_new %a_new Ham1_new Ha_new #Haddr_new
      have hsym_new : LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy (.refMut ρ' .int))
          (.borrowMut ℓ_new (.lit (.int n_new))) (.lit (.int n_new)) :=
        .refMut rfl rfl rfl rfl (by exact .litInt n_new)
          (fun _ => .int n_new) (fun h => by cases h)
      have hna_new : valHasNoAdt (.borrowMut ℓ_new (.lit (.int n_new))) = Bool.true := rfl
      have hlen_new : ([PL.Cell.ptr a_new] : PL.PLVal).length = (LLBC.Ty.refMut ρ' .int).sizeof := rfl
      icases (PL.Iris.pointsToSlice_singleton a_new (.own 1) (.lit (.int n_new))).mp $$ Ha_new with Ha_new_c
      ihave Hown_new : ownValNoAdt (.borrowMut ℓ_new (.lit (.int n_new))) [.ptr a_new] $$ [Ha_new_c]
      · rw [ownValNoAdt_eq_ownVal (inst := instGS) hna_new γt [.ptr a_new]]
        iapply (UnsafeAutomation.ownVal_borrowMut_intro γt ℓ_new a_new (.lit (.int n_new)))
          $$ Haddr_new [Ha_new_c]
        rw [LLBC.Iris.ownValCells_lit]; dsimp only [PL.compileLit]; iexact Ha_new_c
      ihave Hwp_exit :
          wpWith (mutexGuardBorrowAllMagicSpecs γt) (⊤ : CoPset) iprop(False)
            (SpecE.call "mutexguard" "mut_exit"
              [LLBCSharp.DataVal.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)),
                LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n_new]
              (.data .unit))
            (fun _ =>
              mutexGuardModel mgid (1 : _root_.Iris.Qp).half
                (LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n_new)) $$ []
      · dsimp only [SpecE.call]
        rw [wpWith_trigger_inr (E := SpecE)]
        iapply (hmIn.2 ⟨"mutexguard", "mut_exit",
          [LLBCSharp.DataVal.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)),
            LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n_new],
          none, .data .unit⟩ (⊤ : CoPset) _ rfl)
        simp only [MagicSpecs.ofHoare, mutexGuardBorrowMagicSpec]
        imodintro
        iexists ()
        isplit; · ipureintro; trivial
        iintro %r Hmg_new; iexact Hmg_new
      irevert Ham1_new; rw [show (⟨b_m, 1⟩ : PL.Addr) = (⟨b_m, 0⟩ : PL.Addr).shift 1 from rfl]; iintro Ham1_new
      ihave Hres := Hclose $$ %(.borrowMut ℓ_new (.lit (.int n_new)))
        %(LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n_new) %([PL.Cell.ptr a_new])
        %iprop(False)
        %(fun _ => mutexGuardModel mgid (1 : _root_.Iris.Qp).half
          (LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n_new))
        %(⟨hlen_new, hsym_new, hna_new⟩) Ham1_new Hown_new Hwp_exit
      imod Hres with ⟨Hmg_new, Hown_g'⟩
      imodintro
      isplitl [Hown_g']; · iexact Hown_g'
      iexact Hmg_new
    iapply Hcont $$ %ℓ_v %a_v Hbp' Hbg' Hbrg Ham1 Hav_sl Haddr_v hclose'

private theorem lwp_guard_drop_borrow_seq {hlc : HasLC} {GF : BundledGFunctors}
    [instGS : LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {ρ' : LLBC.RegionVar}
    {b_m b_g b_u : PL.BlockId} {old_u : PL.PLVal}
    {mid mgid : Nat} {ownAux_g : LLBC.ModelVal} {n_cur : Int}
    {shrAux_m : LLBC.ModelVal}
    {e_next : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF}
    (hne_u : old_u ≠ []) (hlen_u : old_u.length = 1)
    (hadt_g : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      (mutexGuardSpec 0 (.refMut ρ' .int)) = mutexGuardBorrowSemAdtEntry 0 (.refMut ρ' .int))
    (name : String := "guard_drop") :
    (name ↦fn guardDropPLDeclOf name) -∗
    (⟨b_u, 0⟩ ↦slice old_u) -∗
    (⟨b_g, 0⟩ ↦slice [.ptr ⟨b_m, 0⟩]) -∗
    mutexGuardBorrowAdtOwn (.refMut ρ' .int) γt (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr ⟨b_m, 0⟩] -∗
    mutexGuardModel mgid (1 : _root_.Iris.Qp).half (LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n_cur) -∗
    mutexGuardCinvTokBorrow (.refMut ρ' .int) mid mgid -∗
    mutex3LockFlag mid (1 : _root_.Iris.Qp).half true -∗
    (LLBCSharp.IrisWP.concreteProjShr γt 0
        [(LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut ρ' .int)),
          .adt (mutexGuardSpec 0 (.refMut ρ' .int)) (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr ⟨b_m, 0⟩])]
      ={⊤}=∗
      mutex3BorrowAdtShr (.refMut ρ' .int) γt 1 ⟨b_m, 0⟩ (.nat mid) shrAux_m) -∗
    ▷ ((⟨b_u, 0⟩ ↦slice [.lit .unit]) -∗
        (⟨b_g, 0⟩ ↦slice [.ptr ⟨b_m, 0⟩]) -∗
        mutex3Model mid (1 : _root_.Iris.Qp).half (LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n_cur, 0) -∗
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
        mutex3BorrowAdtShr (.refMut ρ' .int) γt 1 ⟨b_m, 0⟩ (.nat mid) shrAux_m -∗
        LLBC.Iris.LWP γt e_next .NotStuck ⊤ Φ) -∗
    LLBC.Iris.LWP γt
      (PL.Iris.Expr.seq
        (PL.Iris.Expr.store (.val (.val [.ptr ⟨b_u, 0⟩]))
          (PL.Iris.Expr.call name [(PL.Iris.Expr.val (.val [.ptr ⟨b_g, 0⟩])).load 1]))
        e_next)
      .NotStuck ⊤ Φ := by
  letI : _root_.Iris.InvGS_gen hlc GF := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro #Hfn Hbu Hbg Hown_g Hmg Htok Hlf Hrec Hcont
  iapply (lwp_seq_store_call1 (b_arg := b_g) (vs_arg := [.ptr ⟨b_m, 0⟩])
    hne_u (by simp) (by rfl)) $$ Hbu Hbg
  iintro Hbg
  iapply (lwp_pl_call_invoke_env (plFd := guardDropPLDeclOf name)
    rfl (by dsimp only [guardDropPLDeclOf]; decide)) $$ Hfn
  iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hblocks
  rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
  obtain ⟨b_arg, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa using hlen_pb)
  rcases localBlocks' with _ | _ <;> simp [guardDropPLDeclOf] at hlen_lb
  have h_g : calleeEnv "g" = some b_arg := by simpa [guardDropPLDeclOf] using henv "g"
  have h_ret : calleeEnv "ret" = some retBlock := by simpa [guardDropPLDeclOf] using henv "ret"
  irevert Hblocks
  simp only [guardDropPLDeclOf, List.zip_cons_cons, List.zip_nil_left,
    List.cons_append, List.nil_append, List.map, List.replicate,
    PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Hbarg_sz, Hbarg_sl, _⟩
  have hm := hasMutexBorrowMagicSpecs_self (hlc := hlc) (GF := GF)
  have hmIn := mutexBorrowMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  have hdt : LLBCSharp.DataValHasTy
      (LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n_cur)
      (LLBCSharp.eraseTyData (toSymbolicTy (.refMut ρ' .int))) := by
    dsimp only [LLBCSharp.toDataVal, toSymbolicTy, LLBCSharp.eraseTyData, LLBCSharp.DataValHasTy]
    exact .litInt n_cur
  have hwp := wp_guard_drop_borrow_trigger hmIn (M := (⊤ : CoPset)) (Φ_panic := iprop(False))
    (.refMut ρ' .int) mid mgid (LLBCSharp.toDataVal (toSymbolicTy (.refMut ρ' .int)) n_cur)
  ihave Hwp_gd := hwp $$ %hdt Hmg Htok Hlf
  have hgd_wp := guard_drop_borrow_wp (instGS := instGS) (st := .NotStuck) (E := (⊤ : CoPset))
    _root_.CoPset.subseteq_top (γt := γt) hm (Φ_panic := iprop(False))
    (Φ := fun w => match w with
      | .val vs => iprop(⌜vs.length = old_u.length⌝ ∗
          ▷ ((⟨b_u, 0⟩ ↦slice vs) -∗ ▷ LLBC.Iris.LWP γt e_next .NotStuck ⊤ Φ))
      | .eff eff => iprop(▷ Φ (.eff eff)))
    (.refMut ρ' .int) (.refMut ρ' .int) rfl rfl (fun _ _ _ _ _ _ _ => rfl)
    (mid := mid) (mgid := mgid) (ownAux_g := ownAux_g) (a_m := ⟨b_m, 0⟩)
    h_g h_ret name
  dsimp only [guardDropPLDeclOf] at hgd_wp
  iapply hgd_wp $$ Hown_g Hret_sz Hret_sl Hbarg_sz Hbarg_sl [Hwp_gd Hrec Hbg Hcont]
  iapply (LeanDev.ITree.Iris.wpWith_wand (GF := GF)
    (MSpecs := mutexGuardBorrowAllMagicSpecs γt) (M := (⊤ : CoPset))) $$ [Hrec Hbg Hcont] Hwp_gd
  iintro %_ ⟨Hmod, Hlf'⟩ %γ_rd %γ_pk %γ_sh_lk %γ_m %cid_lk %q_m Hreg Ho_lk Ho_m
  imodintro
  isplit; · ipureintro; exact hlen_u.symm
  iintro !> Hbu'
  iintro !>
  iapply LLBC.Iris.fupd_lwp
  ihave Hproj :
      LLBCSharp.IrisWP.concreteProjShr γt 0
        [(LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut ρ' .int)),
          .adt (mutexGuardSpec 0 (.refMut ρ' .int)) (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr ⟨b_m, 0⟩])]
      $$ [Hreg Ho_lk Ho_m]
  · dsimp only [LLBCSharp.IrisWP.concreteProjShr, LLBCSharp.IrisWP.ProjResShr]
    unfold LLBCSharp.IrisWP.ProjResShrCore
    dsimp only [LLBCSharp.IrisWP.adtProjListShr]
    rw [hadt_g]
    dsimp only [mutexGuardBorrowSemAdtEntry]
    have h_idxs : LLBCSharp.IrisWP.adtShrBackIdxs [0] (mutexGuardSpec 0 (.refMut ρ' .int)) = [0] := by
      dsimp only [LLBCSharp.IrisWP.adtShrBackIdxs, mutexGuardSpec]
      change List.filter _ (List.range 1) = [0]
      rfl
    rw [h_idxs]
    simp only [List.isEmpty_cons, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    isplitl [Hreg Ho_lk Ho_m]
    · isplitl []; · ipureintro; exact LLBC.AdtSpec.EqUpToRegions.refl _
      iapply BI.BigSepL.bigSepL_singleton.mpr
      dsimp only [mutexGuardBorrowAdtProj]
      simp only [beq_self_eq_true, ↓reduceIte]
      ileft
      iexists mid, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, ⟨b_m, 0⟩, q_m
      isplit; · ipureintro; exact ⟨rfl, trivial⟩
      iframe Hreg Ho_lk Ho_m
    · ipureintro; trivial
  ihave Hshr_fupd := Hrec $$ Hproj
  imod Hshr_fupd with Hshr
  imodintro
  iapply Hcont $$ Hbu' Hbg Hmod Hlf' Hshr

private theorem lwp_seq_alloc {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {b_dst : PL.BlockId} {e_next : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_dst, 0⟩ ↦slice [.bot]) -∗
    ▷ (∀ (bi : PL.BlockId),
        (bi ↦sz 1) -∗ (⟨bi, 0⟩ ↦slice [.bot]) -∗ (⟨b_dst, 0⟩ ↦slice [.ptr ⟨bi, 0⟩]) -∗
        LLBC.Iris.LWP γt e_next .NotStuck ⊤ Φ) -∗
    LLBC.Iris.LWP γt
      (PL.Iris.Expr.seq (PL.Iris.Expr.store (.val (.val [.ptr ⟨b_dst, 0⟩])) (PL.Iris.Expr.alloc 1)) e_next)
      .NotStuck ⊤ Φ := by
  iintro Hdst Hcont
  iapply lwp_pl_seq
  iapply LLBC.Iris.lwp_of_wp
  rw [show (PL.Iris.Expr.store (.val (.val [.ptr ⟨b_dst, 0⟩])) (PL.Iris.Expr.alloc 1)) =
      (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_dst, 0⟩]))).fillItem (PL.Iris.Expr.alloc 1) from rfl]
  iapply PL.Iris.wp_bind_fillItem
  iapply PL.Iris.wp_alloc
  iintro !> %bi Hbi_sz Hbi_sl
  dsimp only [PL.Iris.EctxItem.fillItem, List.replicate]
  iapply (PL.Iris.wp_store (by simp) (by rfl)) $$ Hdst
  iintro !> Hdst'
  iapply Hcont $$ %bi Hbi_sz Hbi_sl Hdst'

private theorem lwp_seq_store_deref_lit {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {b_p : PL.BlockId} {a : PL.Addr} {old_vs : PL.PLVal} {c : PL.Cell}
    {e_next : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF}
    (hne : old_vs ≠ []) (hlen : old_vs.length = 1) :
    (⟨b_p, 0⟩ ↦slice [.ptr a]) -∗
    (a ↦slice old_vs) -∗
    ▷ ((⟨b_p, 0⟩ ↦slice [.ptr a]) -∗ (a ↦slice [c]) -∗
        LLBC.Iris.LWP γt e_next .NotStuck ⊤ Φ) -∗
    LLBC.Iris.LWP γt
      (PL.Iris.Expr.seq
        (PL.Iris.Expr.store ((PL.Iris.Expr.val (.val [.ptr ⟨b_p, 0⟩])).load 1)
          (.val (.val [c])))
        e_next)
      .NotStuck ⊤ Φ := by
  iintro Hbp Ha Hcont
  iapply lwp_pl_seq
  iapply LLBC.Iris.lwp_of_wp
  rw [show (PL.Iris.Expr.store ((PL.Iris.Expr.val (.val [.ptr ⟨b_p, 0⟩])).load 1) (.val (.val [c]))) =
      (PL.Iris.EctxItem.storeL [c]).fillItem ((PL.Iris.Expr.val (.val [.ptr ⟨b_p, 0⟩])).load 1) from rfl]
  iapply PL.Iris.wp_bind_fillItem
  iapply (PL.Iris.wp_load (sz := 1) (by rfl) (by simp)) $$ Hbp
  iintro !> Hbp
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_store hne (by simpa using hlen.symm)) $$ Ha
  iintro !> Ha'
  iapply Hcont $$ Hbp Ha'

private theorem lwp_seq_assign_ptr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {b_dst b_src : PL.BlockId} {old_vs : PL.PLVal}
    {e_next : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF}
    (hne : old_vs ≠ []) (hlen : old_vs.length = 1) :
    (⟨b_dst, 0⟩ ↦slice old_vs) -∗
    ▷ ((⟨b_dst, 0⟩ ↦slice [.ptr ⟨b_src, 0⟩]) -∗ LLBC.Iris.LWP γt e_next .NotStuck ⊤ Φ) -∗
    LLBC.Iris.LWP γt
      (PL.Iris.Expr.seq
        (PL.Iris.Expr.store (.val (.val [.ptr ⟨b_dst, 0⟩]))
          ((PL.Iris.Expr.val (.val [.ptr ⟨b_src, 0⟩])).proj 0))
        e_next)
      .NotStuck ⊤ Φ := by
  iintro Hdst Hcont
  iapply lwp_pl_seq
  iapply LLBC.Iris.lwp_of_wp
  rw [show (PL.Iris.Expr.store (.val (.val [.ptr ⟨b_dst, 0⟩]))
        ((PL.Iris.Expr.val (.val [.ptr ⟨b_src, 0⟩])).proj 0)) =
      (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_dst, 0⟩]))).fillItem
        ((PL.Iris.Expr.val (.val [.ptr ⟨b_src, 0⟩])).proj 0) from rfl]
  iapply PL.Iris.wp_bind_fillItem
  iapply PL.Iris.wp_proj
  iintro !>
  dsimp only [PL.Iris.EctxItem.fillItem, PL.Addr.shift]
  rw [show (0 + 0 : Nat) = 0 from rfl]
  iapply (PL.Iris.wp_store hne (by simpa using hlen.symm)) $$ Hdst
  iintro !> Hdst'
  iapply Hcont $$ Hdst'

private theorem lwp_seq_assign_deref_load {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {b_dst b_src : PL.BlockId} {a : PL.Addr} {old_vs vs : PL.PLVal}
    {e_next : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF}
    (hne : old_vs ≠ []) (hlen_o : old_vs.length = 1) (hne_v : vs ≠ []) (hlen_v : vs.length = 1) :
    (⟨b_dst, 0⟩ ↦slice old_vs) -∗
    (⟨b_src, 0⟩ ↦slice [.ptr a]) -∗
    (a ↦slice vs) -∗
    ▷ ((⟨b_dst, 0⟩ ↦slice vs) -∗ (⟨b_src, 0⟩ ↦slice [.ptr a]) -∗ (a ↦slice vs) -∗
        LLBC.Iris.LWP γt e_next .NotStuck ⊤ Φ) -∗
    LLBC.Iris.LWP γt
      (PL.Iris.Expr.seq
        (PL.Iris.Expr.store (.val (.val [.ptr ⟨b_dst, 0⟩]))
          (((PL.Iris.Expr.val (.val [.ptr ⟨b_src, 0⟩])).load 1).load 1))
        e_next)
      .NotStuck ⊤ Φ := by
  iintro Hdst Hsrc Ha Hcont
  iapply lwp_pl_seq
  iapply LLBC.Iris.lwp_of_wp
  rw [show (PL.Iris.Expr.store (.val (.val [.ptr ⟨b_dst, 0⟩]))
        (((PL.Iris.Expr.val (.val [.ptr ⟨b_src, 0⟩])).load 1).load 1)) =
      (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_dst, 0⟩]))).fillItem
        (((PL.Iris.Expr.val (.val [.ptr ⟨b_src, 0⟩])).load 1).load 1) from rfl]
  iapply PL.Iris.wp_bind_fillItem
  rw [show (((PL.Iris.Expr.val (.val [.ptr ⟨b_src, 0⟩])).load 1).load 1) =
      (PL.Iris.EctxItem.load 1).fillItem ((PL.Iris.Expr.val (.val [.ptr ⟨b_src, 0⟩])).load 1) from rfl]
  iapply PL.Iris.wp_bind_fillItem
  iapply (PL.Iris.wp_load (sz := 1) (by rfl) (by simp)) $$ Hsrc
  iintro !> Hsrc
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_load (sz := 1) hlen_v hne_v) $$ Ha
  iintro !> Ha
  iapply (PL.Iris.wp_store hne (by simpa [hlen_v] using hlen_o.symm)) $$ Hdst
  iintro !> Hdst'
  iapply Hcont $$ Hdst' Hsrc Ha

private theorem lwp_seq_assign_sub {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {b_dst b1 b2 : PL.BlockId} {n1 n2 : Int}
    {e_next : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_dst, 0⟩ ↦slice [.bot]) -∗
    (⟨b1, 0⟩ ↦slice [.lit (.int n1)]) -∗
    (⟨b2, 0⟩ ↦slice [.lit (.int n2)]) -∗
    ▷ ((⟨b_dst, 0⟩ ↦slice [.lit (.int (n1 - n2))]) -∗
        (⟨b1, 0⟩ ↦slice [.lit (.int n1)]) -∗ (⟨b2, 0⟩ ↦slice [.lit (.int n2)]) -∗
        LLBC.Iris.LWP γt e_next .NotStuck ⊤ Φ) -∗
    LLBC.Iris.LWP γt
      (PL.Iris.Expr.seq
        (PL.Iris.Expr.store (.val (.val [.ptr ⟨b_dst, 0⟩]))
          (PL.Iris.Expr.binop .sub
            ((PL.Iris.Expr.val (.val [.ptr ⟨b1, 0⟩])).load 1)
            ((PL.Iris.Expr.val (.val [.ptr ⟨b2, 0⟩])).load 1)))
        e_next)
      .NotStuck ⊤ Φ := by
  iintro Hdst H1 H2 Hcont
  iapply lwp_pl_seq
  iapply LLBC.Iris.lwp_of_wp
  rw [show (PL.Iris.Expr.store (.val (.val [.ptr ⟨b_dst, 0⟩]))
        (PL.Iris.Expr.binop .sub
          ((PL.Iris.Expr.val (.val [.ptr ⟨b1, 0⟩])).load 1)
          ((PL.Iris.Expr.val (.val [.ptr ⟨b2, 0⟩])).load 1))) =
      (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_dst, 0⟩]))).fillItem
        ((PL.Iris.EctxItem.binopL .sub
          ((PL.Iris.Expr.val (.val [.ptr ⟨b2, 0⟩])).load 1)).fillItem
          ((PL.Iris.Expr.val (.val [.ptr ⟨b1, 0⟩])).load 1)) from rfl]
  iapply PL.Iris.wp_bind_fillItem
  iapply PL.Iris.wp_bind_fillItem
  iapply (PL.Iris.wp_load (sz := 1) (by rfl) (by simp)) $$ H1
  iintro !> H1
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [show (PL.Iris.Expr.binop .sub (.val (.val [.lit (.int n1)]))
        ((PL.Iris.Expr.val (.val [.ptr ⟨b2, 0⟩])).load 1)) =
      (PL.Iris.EctxItem.binopR .sub [.lit (.int n1)]).fillItem
        ((PL.Iris.Expr.val (.val [.ptr ⟨b2, 0⟩])).load 1) from rfl]
  iapply PL.Iris.wp_bind_fillItem
  iapply (PL.Iris.wp_load (sz := 1) (by rfl) (by simp)) $$ H2
  iintro !> H2
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.wp_binop
  iintro !>
  dsimp only [PL.Iris.evalBinOp, PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_store (by simp) (by rfl)) $$ Hdst
  iintro !> Hdst'
  iapply Hcont $$ Hdst' H1 H2

private theorem list_exists_17_of_len_eq {α : Type _} {l : List α} (h : l.length = 17) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : α,
      l = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16] := by
  rcases l with _ | ⟨x0, l⟩; · simp at h
  rcases l with _ | ⟨x1, l⟩; · simp at h
  rcases l with _ | ⟨x2, l⟩; · simp at h
  rcases l with _ | ⟨x3, l⟩; · simp at h
  rcases l with _ | ⟨x4, l⟩; · simp at h
  rcases l with _ | ⟨x5, l⟩; · simp at h
  rcases l with _ | ⟨x6, l⟩; · simp at h
  rcases l with _ | ⟨x7, l⟩; · simp at h
  rcases l with _ | ⟨x8, l⟩; · simp at h
  rcases l with _ | ⟨x9, l⟩; · simp at h
  rcases l with _ | ⟨x10, l⟩; · simp at h
  rcases l with _ | ⟨x11, l⟩; · simp at h
  rcases l with _ | ⟨x12, l⟩; · simp at h
  rcases l with _ | ⟨x13, l⟩; · simp at h
  rcases l with _ | ⟨x14, l⟩; · simp at h
  rcases l with _ | ⟨x15, l⟩; · simp at h
  rcases l with _ | ⟨x16, l⟩; · simp at h
  cases l with
  | nil => exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, rfl⟩
  | cons _ _ => simp at h

private theorem lwp_callWrap_bind {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {s : Stuckness} {E : CoPset}
    {lbs : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat}
    {e : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    LLBC.Iris.LWP γt e s E (fun v =>
        LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap lbs retBlock retSz (.val v)) s E Φ) -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap lbs retBlock retSz e) s E Φ := by
  iintro H
  have h : PL.Iris.Expr.callWrap lbs retBlock retSz e =
      (PL.Iris.EctxItem.callWrap lbs retBlock retSz).fillItem e := rfl
  rw [h]
  iapply LLBC.Iris.lwp_bind_fillItem
  dsimp only [PL.Iris.EctxItem.fillItem]
  iexact H

end Helpers

/-! ## Section 3: Main Adequacy Theorem (`mutex_borrow_swap_adequate`) -/

section Adequacy

private theorem lwp_mutex_borrow_swap_main_aux
    [instGS : LLBC.Iris.LLBCGS .hasLC MutexGuardS] (γt : LLBC.ThreadId)
    (hadt_m : ∀ τ : LLBC.Ty, τ.hasBorrows = Bool.true →
      LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := .hasLC) (GF := MutexGuardS))
        (mutexSpec τ) = mutex3BorrowSemAdtEntry τ)
    (hadt_g : ∀ ρ : LLBC.RegionVar, ∀ τ : LLBC.Ty, τ.hasBorrows = Bool.true →
      LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := .hasLC) (GF := MutexGuardS))
        (mutexGuardSpec ρ τ) = mutexGuardBorrowSemAdtEntry ρ τ) :
    LLBC.Iris.ownPLProg (GF := MutexGuardS) mutexBorrowSwapPLProg ⊢
      LLBC.Iris.LWP γt (PL.Iris.Expr.call "main_mutex_borrow_swap" []) .NotStuck ⊤
        (fun v => iprop(⌜v = .val [.lit (.int 57)]⌝)) := by
  letI : _root_.Iris.InvGS_gen .hasLC MutexGuardS := PL.Iris.PLGS.invGS (hlc := .hasLC) (GF := MutexGuardS)
  iintro Hprog
  irevert Hprog
  simp only [mutexBorrowSwapPLProg, LLBC.Iris.ownPLProg_cons, LLBC.Iris.ownPLProg_nil]
  iintro ⟨#Hnew, #Hlock, #Hderef, #Hdrop, #Hswap, #Hmain, _⟩
  irevert Hnew Hlock Hderef Hdrop Hswap
  rw [show (mutexNewPLDeclOf (.refMut 2 .int) "mutex_new").name = "mutex_new" from rfl,
      show (mutexLockPLDeclOf "mutex_lock").name = "mutex_lock" from rfl,
      show (guardDerefMutPLDeclOf "guard_deref_mut").name = "guard_deref_mut" from rfl,
      show (guardDropPLDeclOf "guard_drop").name = "guard_drop" from rfl,
      show (memSwapPLDeclOf (.refMut 2 .int) "mem_swap").name = "mem_swap" from rfl]
  iintro #Hnew #Hlock #Hderef #Hdrop #Hswap
  rw [show (PL.Iris.Expr.call "main_mutex_borrow_swap" [] : PL.Iris.Expr) =
      PL.Iris.Expr.call mainMutexBorrowSwapPLDecl.name (PL.Iris.EctxItem.valExprs []) from rfl]
  iapply (lwp_pl_call_invoke_env (plFd := mainMutexBorrowSwapPLDecl)
    (argVals := []) rfl mainMutexBorrowSwapPLDecl_nodup) $$ Hmain
  iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hblocks
  rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
  cases paramBlocks with
  | cons _ _ => simp at hlen_pb
  | nil =>
  obtain ⟨b_ax, b_ay, b_m1, b_m2, b_rm1, b_rm2, b_g1, b_g2, b_rg1, b_rg2,
    b_p1, b_p2, b_q1, b_q2, b_u, b_v1, b_v2, rfl⟩ :=
    list_exists_17_of_len_eq (by simpa [mainMutexBorrowSwapPLDecl] using hlen_lb)
  have h_ax : calleeEnv "ax" = some b_ax := by simpa [mainMutexBorrowSwapPLDecl] using henv "ax"
  have h_ay : calleeEnv "ay" = some b_ay := by simpa [mainMutexBorrowSwapPLDecl] using henv "ay"
  have h_m1 : calleeEnv "m1" = some b_m1 := by simpa [mainMutexBorrowSwapPLDecl] using henv "m1"
  have h_m2 : calleeEnv "m2" = some b_m2 := by simpa [mainMutexBorrowSwapPLDecl] using henv "m2"
  have h_rm1 : calleeEnv "rm1" = some b_rm1 := by simpa [mainMutexBorrowSwapPLDecl] using henv "rm1"
  have h_rm2 : calleeEnv "rm2" = some b_rm2 := by simpa [mainMutexBorrowSwapPLDecl] using henv "rm2"
  have h_g1 : calleeEnv "g1" = some b_g1 := by simpa [mainMutexBorrowSwapPLDecl] using henv "g1"
  have h_g2 : calleeEnv "g2" = some b_g2 := by simpa [mainMutexBorrowSwapPLDecl] using henv "g2"
  have h_rg1 : calleeEnv "rg1" = some b_rg1 := by simpa [mainMutexBorrowSwapPLDecl] using henv "rg1"
  have h_rg2 : calleeEnv "rg2" = some b_rg2 := by simpa [mainMutexBorrowSwapPLDecl] using henv "rg2"
  have h_p1 : calleeEnv "p1" = some b_p1 := by simpa [mainMutexBorrowSwapPLDecl] using henv "p1"
  have h_p2 : calleeEnv "p2" = some b_p2 := by simpa [mainMutexBorrowSwapPLDecl] using henv "p2"
  have h_q1 : calleeEnv "q1" = some b_q1 := by simpa [mainMutexBorrowSwapPLDecl] using henv "q1"
  have h_q2 : calleeEnv "q2" = some b_q2 := by simpa [mainMutexBorrowSwapPLDecl] using henv "q2"
  have h_u : calleeEnv "u" = some b_u := by simpa [mainMutexBorrowSwapPLDecl] using henv "u"
  have h_v1 : calleeEnv "v1" = some b_v1 := by simpa [mainMutexBorrowSwapPLDecl] using henv "v1"
  have h_v2 : calleeEnv "v2" = some b_v2 := by simpa [mainMutexBorrowSwapPLDecl] using henv "v2"
  have h_ret : calleeEnv "ret" = some retBlock := by simpa [mainMutexBorrowSwapPLDecl] using henv "ret"
  irevert Hblocks
  simp only [mainMutexBorrowSwapPLDecl, List.zip_cons_cons, List.zip_nil_left,
    List.nil_append, List.map, List.replicate,
    PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Hbax_sz, Hbax_sl, Hbay_sz, Hbay_sl, Hbm1_sz, Hbm1_sl, Hbm2_sz, Hbm2_sl,
    Hbrm1_sz, Hbrm1_sl, Hbrm2_sz, Hbrm2_sl, Hbg1_sz, Hbg1_sl, Hbg2_sz, Hbg2_sl,
    Hbrg1_sz, Hbrg1_sl, Hbrg2_sz, Hbrg2_sl, Hbp1_sz, Hbp1_sl, Hbp2_sz, Hbp2_sl,
    Hbq1_sz, Hbq1_sl, Hbq2_sz, Hbq2_sl, Hbu_sz, Hbu_sl, Hbv1_sz, Hbv1_sl, Hbv2_sz, Hbv2_sl, _⟩
  iapply lwp_callWrap_bind
  dsimp only [mainMutexBorrowSwapPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, List.map]
  rw [h_ax, h_ay, h_m1, h_m2, h_rm1, h_rm2, h_g1, h_g2, h_rg1, h_rg2,
    h_p1, h_p2, h_q1, h_q2, h_u, h_v1, h_v2, h_ret]
  dsimp only [PL.Iris.toRuntimePlace]
  -- 1. alloc ax
  iapply lwp_seq_alloc $$ Hbax_sl
  iintro !> %bi_x Hbx_sz Hbx_sl Hbax_sl
  -- 2. *ax := 10
  iapply (lwp_seq_store_deref_lit (by simp) (by rfl)) $$ Hbax_sl Hbx_sl
  iintro !> Hbax_sl Hbx_sl
  -- 3. alloc ay
  iapply lwp_seq_alloc $$ Hbay_sl
  iintro !> %bi_y Hby_sz Hby_sl Hbay_sl
  -- 4. *ay := 20
  iapply (lwp_seq_store_deref_lit (by simp) (by rfl)) $$ Hbay_sl Hby_sl
  iintro !> Hbay_sl Hby_sl
  -- 5. m1 := mutex_new(ax)
  iapply (lwp_mutex_new_borrow_seq hadt_m) $$ Hnew Hbm1_sl Hbax_sl Hbx_sl
  iintro !> %mid1 %ρ1' %shrAux_m1 Hbax_sl Hmod1 Hlf1 Hshr1
  -- 6. m2 := mutex_new(ay)
  iapply (lwp_mutex_new_borrow_seq hadt_m) $$ Hnew Hbm2_sl Hbay_sl Hby_sl
  iintro !> %mid2 %ρ2' %shrAux_m2 Hbay_sl Hmod2 Hlf2 Hshr2
  -- 7. rm1 := &m1
  iapply (lwp_seq_assign_ptr (by simp) (by rfl)) $$ Hbrm1_sl
  iintro !> Hbrm1_sl
  -- 8. rm2 := &m2
  iapply (lwp_seq_assign_ptr (by simp) (by rfl)) $$ Hbrm2_sl
  iintro !> Hbrm2_sl
  -- 9. g1 := mutex_lock(rm1)
  iapply (lwp_mutex_lock_borrow_seq (by simp) (by rfl)
    (hadt_m (.refMut ρ1' .int) rfl) (hadt_g 0 (.refMut ρ1' .int) rfl))
    $$ Hlock Hbg1_sl Hbrm1_sl Hshr1 Hmod1 Hlf1
  iintro !> %mgid1 %ownAux_g1 Hbg1_sl Hbrm1_sl Hown_g1 Hmg1 Htok1 Hlf1 Hrec1
  -- 10. g2 := mutex_lock(rm2)
  iapply (lwp_mutex_lock_borrow_seq (by simp) (by rfl)
    (hadt_m (.refMut ρ2' .int) rfl) (hadt_g 0 (.refMut ρ2' .int) rfl))
    $$ Hlock Hbg2_sl Hbrm2_sl Hshr2 Hmod2 Hlf2
  iintro !> %mgid2 %ownAux_g2 Hbg2_sl Hbrm2_sl Hown_g2 Hmg2 Htok2 Hlf2 Hrec2
  -- 11. rg1 := &g1
  iapply (lwp_seq_assign_ptr (by simp) (by rfl)) $$ Hbrg1_sl
  iintro !> Hbrg1_sl
  -- 12. rg2 := &g2
  iapply (lwp_seq_assign_ptr (by simp) (by rfl)) $$ Hbrg2_sl
  iintro !> Hbrg2_sl
  -- 13. p1 := guard_deref_mut(rg1)
  iapply (lwp_guard_deref_mut_borrow_seq (by simp) (by rfl))
    $$ Hderef Hbp1_sl Hbrg1_sl Hbg1_sl Hown_g1 Hmg1
  iintro !> %ℓ_v1 %a_v1 Hbp1_sl Hbg1_sl Hbrg1_sl Hm1_1 Ha_v1 Haddr_v1 Hclose1
  -- 14. p2 := guard_deref_mut(rg2)
  iapply (lwp_guard_deref_mut_borrow_seq (by simp) (by rfl))
    $$ Hderef Hbp2_sl Hbrg2_sl Hbg2_sl Hown_g2 Hmg2
  iintro !> %ℓ_v2 %a_v2 Hbp2_sl Hbg2_sl Hbrg2_sl Hm2_1 Ha_v2 Haddr_v2 Hclose2
  -- 15. u := mem_swap(p1, p2)
  iapply (lwp_mem_swap_ptr_seq (by simp) (by rfl))
    $$ Hswap Hbu_sl Hbp1_sl Hbp2_sl Hm1_1 Hm2_1
  iintro !> Hbu_sl Hbp1_sl Hbp2_sl Hm1_1 Hm2_1
  -- 16. q1 := *p1
  iapply (lwp_seq_assign_deref_load (by simp) (by rfl) (by simp) (by rfl))
    $$ Hbq1_sl Hbp1_sl Hm1_1
  iintro !> Hbq1_sl Hbp1_sl Hm1_1
  -- 17. *q1 := 99
  iapply (lwp_seq_store_deref_lit (by simp) (by rfl)) $$ Hbq1_sl Ha_v2
  iintro !> Hbq1_sl Ha_v2
  -- 18. q2 := *p2
  iapply (lwp_seq_assign_deref_load (by simp) (by rfl) (by simp) (by rfl))
    $$ Hbq2_sl Hbp2_sl Hm2_1
  iintro !> Hbq2_sl Hbp2_sl Hm2_1
  -- 19. *q2 := 42
  iapply (lwp_seq_store_deref_lit (by simp) (by rfl)) $$ Hbq2_sl Ha_v1
  iintro !> Hbq2_sl Ha_v1
  -- Close guard_deref_mut lifetimes before dropping guards
  iapply LLBC.Iris.fupd_lwp
  ihave Hc1 := Hclose1 $$ %99 %ℓ_v2 %a_v2 Hm1_1 Ha_v2 Haddr_v2
  imod Hc1 with ⟨Hown_g1, Hmg1⟩
  ihave Hc2 := Hclose2 $$ %42 %ℓ_v1 %a_v1 Hm2_1 Ha_v1 Haddr_v1
  imod Hc2 with ⟨Hown_g2, Hmg2⟩
  imodintro
  -- 20. u := guard_drop(g1)
  iapply (lwp_guard_drop_borrow_seq (by simp) (by rfl) (hadt_g 0 (.refMut ρ1' .int) rfl))
    $$ Hdrop Hbu_sl Hbg1_sl Hown_g1 Hmg1 Htok1 Hlf1 Hrec1
  iintro !> Hbu_sl Hbg1_sl Hmod1 Hlf1 Hshr1
  -- 21. u := guard_drop(g2)
  iapply (lwp_guard_drop_borrow_seq (by simp) (by rfl) (hadt_g 0 (.refMut ρ2' .int) rfl))
    $$ Hdrop Hbu_sl Hbg2_sl Hown_g2 Hmg2 Htok2 Hlf2 Hrec2
  iintro !> Hbu_sl Hbg2_sl Hmod2 Hlf2 Hshr2
  -- 22. g1 := mutex_lock(rm1)
  iapply (lwp_mutex_lock_borrow_seq (by simp) (by rfl)
    (hadt_m (.refMut ρ1' .int) rfl) (hadt_g 0 (.refMut ρ1' .int) rfl))
    $$ Hlock Hbg1_sl Hbrm1_sl Hshr1 Hmod1 Hlf1
  iintro !> %mgid1' %ownAux_g1'' Hbg1_sl Hbrm1_sl Hown_g1 Hmg1 Htok1 Hlf1 Hrec1
  -- 23. g2 := mutex_lock(rm2)
  iapply (lwp_mutex_lock_borrow_seq (by simp) (by rfl)
    (hadt_m (.refMut ρ2' .int) rfl) (hadt_g 0 (.refMut ρ2' .int) rfl))
    $$ Hlock Hbg2_sl Hbrm2_sl Hshr2 Hmod2 Hlf2
  iintro !> %mgid2' %ownAux_g2'' Hbg2_sl Hbrm2_sl Hown_g2 Hmg2 Htok2 Hlf2 Hrec2
  -- 24. p1 := guard_deref_mut(rg1)
  iapply (lwp_guard_deref_mut_borrow_seq (by simp) (by rfl))
    $$ Hderef Hbp1_sl Hbrg1_sl Hbg1_sl Hown_g1 Hmg1
  iintro !> %ℓ_v1' %a_v1' Hbp1_sl Hbg1_sl Hbrg1_sl Hm1_1 Ha_v1' Haddr_v1' Hclose1'
  -- 25. p2 := guard_deref_mut(rg2)
  iapply (lwp_guard_deref_mut_borrow_seq (by simp) (by rfl))
    $$ Hderef Hbp2_sl Hbrg2_sl Hbg2_sl Hown_g2 Hmg2
  iintro !> %ℓ_v2' %a_v2' Hbp2_sl Hbg2_sl Hbrg2_sl Hm2_1 Ha_v2' Haddr_v2' Hclose2'
  -- 26. q1 := *p1
  iapply (lwp_seq_assign_deref_load (by simp) (by rfl) (by simp) (by rfl))
    $$ Hbq1_sl Hbp1_sl Hm1_1
  iintro !> Hbq1_sl Hbp1_sl Hm1_1
  -- 27. v1 := *q1
  iapply (lwp_seq_assign_deref_load (by simp) (by rfl) (by simp) (by rfl))
    $$ Hbv1_sl Hbq1_sl Ha_v1'
  iintro !> Hbv1_sl Hbq1_sl Ha_v1'
  -- 28. q2 := *p2
  iapply (lwp_seq_assign_deref_load (by simp) (by rfl) (by simp) (by rfl))
    $$ Hbq2_sl Hbp2_sl Hm2_1
  iintro !> Hbq2_sl Hbp2_sl Hm2_1
  -- 29. v2 := *q2
  iapply (lwp_seq_assign_deref_load (by simp) (by rfl) (by simp) (by rfl))
    $$ Hbv2_sl Hbq2_sl Ha_v2'
  iintro !> Hbv2_sl Hbq2_sl Ha_v2'
  -- Close second deref lifetimes before dropping guards
  iapply LLBC.Iris.fupd_lwp
  ihave Hc1' := Hclose1' $$ %99 %ℓ_v1' %a_v1' Hm1_1 Ha_v1' Haddr_v1'
  imod Hc1' with ⟨Hown_g1, Hmg1⟩
  ihave Hc2' := Hclose2' $$ %42 %ℓ_v2' %a_v2' Hm2_1 Ha_v2' Haddr_v2'
  imod Hc2' with ⟨Hown_g2, Hmg2⟩
  imodintro
  -- 30. u := guard_drop(g1)
  iapply (lwp_guard_drop_borrow_seq (by simp) (by rfl) (hadt_g 0 (.refMut ρ1' .int) rfl))
    $$ Hdrop Hbu_sl Hbg1_sl Hown_g1 Hmg1 Htok1 Hlf1 Hrec1
  iintro !> Hbu_sl Hbg1_sl Hmod1 Hlf1 Hshr1
  -- 31. u := guard_drop(g2)
  iapply (lwp_guard_drop_borrow_seq (by simp) (by rfl) (hadt_g 0 (.refMut ρ2' .int) rfl))
    $$ Hdrop Hbu_sl Hbg2_sl Hown_g2 Hmg2 Htok2 Hlf2 Hrec2
  iintro !> Hbu_sl Hbg2_sl Hmod2 Hlf2 Hshr2
  -- 32. ret := v1 - v2
  iapply lwp_seq_assign_sub $$ Hret_sl Hbv1_sl Hbv2_sl
  iintro !> Hret_sl Hbv1_sl Hbv2_sl
  -- Unshare m1 and m2 so all localBlocks can be freed by callWrap ret
  iapply LLBC.Iris.fupd_lwp
  have hunsh1 := (mutex3BorrowSemAdtEntry (hlc := .hasLC) (GF := MutexGuardS) (.refMut ρ1' .int)).unshare
    (E := (⊤ : CoPset)) _root_.CoPset.subseteq_top (γt := γt) (a := ⟨b_m1, 0⟩) (mv := .nat mid1)
    (shrAux := shrAux_m1)
  dsimp only [mutex3BorrowSemAdtEntry] at hunsh1
  ihave H_m1_unsh := hunsh1 $$ Hshr1
  imod H_m1_unsh with ⟨%ownAux_m1, %vs_m1', %hlen_m1', Hbm1_sl, _⟩
  have hunsh2 := (mutex3BorrowSemAdtEntry (hlc := .hasLC) (GF := MutexGuardS) (.refMut ρ2' .int)).unshare
    (E := (⊤ : CoPset)) _root_.CoPset.subseteq_top (γt := γt) (a := ⟨b_m2, 0⟩) (mv := .nat mid2)
    (shrAux := shrAux_m2)
  dsimp only [mutex3BorrowSemAdtEntry] at hunsh2
  ihave H_m2_unsh := hunsh2 $$ Hshr2
  imod H_m2_unsh with ⟨%ownAux_m2, %vs_m2', %hlen_m2', Hbm2_sl, _⟩
  imodintro
  -- 33. ret
  iapply LLBC.Iris.lwp_of_wp
  iapply PL.Iris.wp_val
  have h57 : (99 - 42 : Int) = 57 := by decide
  irevert Hret_sl
  rw [h57]
  iintro Hret_sl
  iapply LLBC.Iris.lwp_of_wp
  have hcw := PL.Iris.wp_callWrap_ret (GF := MutexGuardS) (s := Stuckness.NotStuck) (E := (⊤ : CoPset))
    (Φ := fun v => iprop(⌜v = .val [.lit (.int 57)]⌝))
    (localBlocks := [b_ax, b_ay, b_m1, b_m2, b_rm1, b_rm2, b_g1, b_g2, b_rg1, b_rg2,
      b_p1, b_p2, b_q1, b_q2, b_u, b_v1, b_v2])
    (retBlock := retBlock) (retSz := 1) (v_ret := [.lit (.int 57)])
    [(b_ax, [.ptr ⟨bi_x, 0⟩]), (b_ay, [.ptr ⟨bi_y, 0⟩]),
     (b_m1, vs_m1'), (b_m2, vs_m2'),
     (b_rm1, [.ptr ⟨b_m1, 0⟩]), (b_rm2, [.ptr ⟨b_m2, 0⟩]),
     (b_g1, [.ptr ⟨b_m1, 0⟩]), (b_g2, [.ptr ⟨b_m2, 0⟩]),
     (b_rg1, [.ptr ⟨b_g1, 0⟩]), (b_rg2, [.ptr ⟨b_g2, 0⟩]),
     (b_p1, [.ptr ⟨b_m1, 1⟩]), (b_p2, [.ptr ⟨b_m2, 1⟩]),
     (b_q1, [.ptr a_v1']), (b_q2, [.ptr a_v2']),
     (b_u, [.lit .unit]),
     (b_v1, [.lit (.int 99)]), (b_v2, [.lit (.int 42)])]
    rfl (by simp)
  iapply hcw $$ [Hbax_sz Hbax_sl Hbay_sz Hbay_sl Hbm1_sz Hbm1_sl Hbm2_sz Hbm2_sl
    Hbrm1_sz Hbrm1_sl Hbrm2_sz Hbrm2_sl Hbg1_sz Hbg1_sl Hbg2_sz Hbg2_sl
    Hbrg1_sz Hbrg1_sl Hbrg2_sz Hbrg2_sl Hbp1_sz Hbp1_sl Hbp2_sz Hbp2_sl
    Hbq1_sz Hbq1_sl Hbq2_sz Hbq2_sl Hbu_sz Hbu_sl Hbv1_sz Hbv1_sl Hbv2_sz Hbv2_sl]
    Hret_sz Hret_sl
  · have h_len_m1_2 : vs_m1'.length = 2 := by
      simpa [mutexSpec, LLBC.AdtSpec.sizeof, LLBC.Ty.sizeof] using hlen_m1'
    have h_len_m2_2 : vs_m2'.length = 2 := by
      simpa [mutexSpec, LLBC.AdtSpec.sizeof, LLBC.Ty.sizeof] using hlen_m2'
    simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, h_len_m1_2, h_len_m2_2]
    dsimp only [List.length]
    iframe Hbax_sz Hbax_sl Hbay_sz Hbay_sl Hbm1_sz Hbm1_sl Hbm2_sz Hbm2_sl
      Hbrm1_sz Hbrm1_sl Hbrm2_sz Hbrm2_sl Hbg1_sz Hbg1_sl Hbg2_sz Hbg2_sl
      Hbrg1_sz Hbrg1_sl Hbrg2_sz Hbrg2_sl Hbp1_sz Hbp1_sl Hbp2_sz Hbp2_sl
      Hbq1_sz Hbq1_sl Hbq2_sz Hbq2_sl Hbu_sz Hbu_sl Hbv1_sz Hbv1_sl Hbv2_sz Hbv2_sl
  · iintro !>
    ipureintro; rfl

private theorem lwp_mutex_borrow_swap_main
    [instBase : LLBC.Iris.LLBCBaseGS .hasLC MutexGuardS] (γt : LLBC.ThreadId) :
    letI : LLBC.Iris.LLBCGS .hasLC MutexGuardS :=
      LLBC.Iris.LLBCGS.ofBase mutexBorrowAdtEnv mutexBorrowAdtEnv_wf
    LLBC.Iris.ownPLProg (GF := MutexGuardS) mutexBorrowSwapPLProg ⊢
      LLBC.Iris.LWP γt (PL.Iris.Expr.call "main_mutex_borrow_swap" []) .NotStuck ⊤
        (fun v => iprop(⌜v = .val [.lit (.int 57)]⌝)) := by
  letI : LLBC.Iris.LLBCGS .hasLC MutexGuardS :=
    LLBC.Iris.LLBCGS.ofBase mutexBorrowAdtEnv mutexBorrowAdtEnv_wf
  exact lwp_mutex_borrow_swap_main_aux γt
    (fun _ hb => evalAdtSpecSem_mutex3_borrow hb)
    (fun ρ _ hb => evalAdtSpecSem_mutexGuard_borrow ρ hb)

theorem mutex_borrow_swap_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_mutex_borrow_swap" [])
      (initPLProgRtState mutexBorrowSwapPLProg)
      (fun v _ => v = .val [.lit (.int 57)]) :=
  pl_adequacy_of_plProg mutexBorrowSwapPLProg_nodup _ _ (fun γt => lwp_mutex_borrow_swap_main γt)

end Adequacy

end LeanDev.LLBC.MutexBorrowAdequacy
