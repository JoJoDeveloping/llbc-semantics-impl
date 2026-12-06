import LeanDev.Examples.UnsafeMutexGuard

/-!
# Shared-Alias `Mutex` Increment Helper (`MutexIncr`) & End-to-End `PL` Adequacy

Stage 2 Layer 0b-ii (`#9a`) landmark example verifying a safe helper function
`incr<'0>(m : &'0 Mutex<Int>) -> ()` that takes a **shared reference** to a `Mutex<Int>`,
acquires a `MutexGuard<'0, Int>`, calls the `emitBack = true` extern `guard_deref_mut`
to increment the guarded integer, and drops the guard — all with `pureShrOk = true` and
zero `Stmt.noEmitBackCalls` annotations.

The entry point `main_incr()` allocates `mutex_new(10)`, holds two simultaneous shared aliases
`r1 = &m` and `r2 = &m`, calls `incr(r1)` and `incr(r2)`, and unwraps `mutex_into_inner(m) == 12`
with a closed end-to-end Iris `.NotStuck` adequacy theorem.
-/

namespace LeanDev.LLBC.MutexIncr

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.LLBC.UnsafeMutexGuard
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Safe `incr` Helper & Aliased `main_incr` Client -/

def MI_M   : TypedVar := Var.of "m" (.ref 0 (.adt (mutexSpec .int)))
def MI_G   : TypedVar := Var.of "g" (.adt (mutexGuardSpec 0 .int))
def MI_GM  : TypedVar := Var.of "gm" (.refMut 1 (.adt (mutexGuardSpec 0 .int)))
def MI_P   : TypedVar := Var.of "p" (.refMut 1 .int)
def MI_U   : TypedVar := Var.of "u" .unit
def MI_RET : TypedVar := Var.of "ret" .unit

def incrDecl : LLBC.FunDecl :=
  { name := "incr"
    regions := [0]
    params := [MI_M.decl]
    locals := [MI_G.decl, MI_GM.decl, MI_P.decl, MI_U.decl]
    retVar := MI_RET
    retTy := .unit
    body := seq [
      call MI_G "mutex_lock" [MI_M.moved],
      MI_GM.assign_to (MI_G.borrowed Mut),
      call MI_P "guard_deref_mut" [MI_GM.moved],
      (MI_P.toPlace.deref).assign_to (MI_P.toPlace.deref.copied.add (i 1)),
      call MI_U "guard_drop" [MI_G.moved],
      MI_RET.assign_to u,
      ret
    ] }

def MM_M   : TypedVar := Var.of "m" (.adt (mutexSpec .int))
def MM_R1  : TypedVar := Var.of "r1" (.ref 0 (.adt (mutexSpec .int)))
def MM_R2  : TypedVar := Var.of "r2" (.ref 1 (.adt (mutexSpec .int)))
def MM_U1  : TypedVar := Var.of "u1" .unit
def MM_U2  : TypedVar := Var.of "u2" .unit
def MM_FIN : TypedVar := Var.of "fin" .int
def MM_RET : TypedVar := Var.of "ret" .int

def mainIncrDecl : LLBC.FunDecl :=
  { name := "main_incr"
    regions := []
    params := []
    locals := [MM_M.decl, MM_R1.decl, MM_R2.decl, MM_U1.decl, MM_U2.decl, MM_FIN.decl]
    retVar := MM_RET
    retTy := .int
    body := seq [
      call MM_M "mutex_new" [i 10],
      MM_R1.assign_to (MM_M.borrowed Shr),
      MM_R2.assign_to (MM_M.borrowed Shr),
      call MM_U1 "incr" [MM_R1.moved],
      call MM_U2 "incr" [MM_R2.moved],
      call MM_FIN "mutex_into_inner" [MM_M.moved],
      MM_RET.assign_to MM_FIN.copied,
      ret
    ] }

def mutexIncrSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [incrDecl, mainIncrDecl] ++
    mgExternFuns.map (·.sig.toSymbolicStub)

#compile_llbc (eff := SpecE)
  (fnEnv := mgExternFnEnv)
  mutexIncrSymProg
  (LLBCSharp.toSymbolicFunDecl incrDecl)

noncomputable def mutexIncrClientFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("incr",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl incrDecl) incr) ]
    mgExternFnEnv

#compile_llbc (eff := SpecE)
  (fnEnv := mutexIncrClientFnEnv)
  mutexIncrSymProg
  (LLBCSharp.toSymbolicFunDecl mainIncrDecl)

noncomputable def mutexIncrLinkedProg : LinkedProgNested SpecE :=
  { externFuns := mgExternFuns
    safeFuns := [incrDecl, mainIncrDecl].map LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("incr",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl incrDecl) incr),
        ("main_incr",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainIncrDecl) main_incr) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynMutexGuardAdtEnv
    adtEnv_wf := fun {_ _ _} => dynMutexGuardAdtEnv_wf }

theorem incr_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mutexIncrLinkedProg.toSymbolicProg mutexIncrLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl incrDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl incrDecl) incr) := by
  prove_borrow_checks incr_borrow_checks

theorem main_incr_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mutexIncrLinkedProg.toSymbolicProg mutexIncrLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainIncrDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainIncrDecl) main_incr) := by
  prove_borrow_checks main_incr_borrow_checks

/-! ## Section 2: Iris `WP` Proofs (`wp_incr`, `wp_main_incr`) & `.NotStuck` Adequacy -/

private abbrev incrBodyITree (mid : Nat) {R : Type} (k : ITree (BaseE ⊕ₑ SpecE) R) :
    ITree (BaseE ⊕ₑ SpecE) R :=
  ITree.bind (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
      { domain := "mutex3", op := "lock_enter", args := [.adt "Mutex" (.nat mid)],
        extra := some (1, .bot .int), ret := .data (eraseTyData (toSymbolicTy .int)) }) fun z0 =>
    ITree.bind (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
        { domain := "mutexguard", op := "new",
          args := [.adt "Mutex" (.nat mid),
            toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z0)],
          extra := some (1, .bot .int),
          ret := .data (.adt "MutexGuard" (.prod .nat .nat)) }) fun p1 =>
      ITree.later
        (ITree.bind (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
            { domain := "mutexguard", op := "mut_enter",
              args := [.adt "MutexGuard" (.prod (.nat p1.1) (.nat p1.2))],
              extra := some (1, .bot .int), ret := .data (eraseTyData (toSymbolicTy .int)) }) fun z1 =>
          ITree.bind (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
              { domain := "mutexguard", op := "mut_exit",
                args := [.adt "MutexGuard" (.prod (.nat p1.1) (.nat p1.2)),
                  toDataValD (eraseTyData (toSymbolicTy .int))
                    (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd)
                      (dataToEraseTy (toSymbolicTy .int) z1) (1 : Int))],
                ret := .data .unit }) fun _ =>
            ITree.later
              (ITree.bind (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
                  { domain := "mutexguard", op := "drop",
                    args := [.adt "MutexGuard" (.prod (.nat p1.1) (.nat p1.2))],
                    extra := some (1, .bot .int), ret := .data (eraseTyData (toSymbolicTy .int)) }) fun z2 =>
                ITree.bind (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
                    { domain := "mutex3", op := "lock_exit",
                      args := [.adt "Mutex" (.nat p1.1),
                        toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z2)],
                      extra := some (1, .bot .int), ret := .data .unit }) fun _ =>
                  k))

private theorem wp_incr_steps {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] (γt : LLBC.ThreadId)
    {M : CoPset} {Φ_panic : IProp GF} {R : Type} (mid : Nat) (n : Int)
    (k : ITree (BaseE ⊕ₑ SpecE) R) (Ψ : R → IProp GF) :
    let hv := LLBCSharp.toDataVal (toSymbolicTy .int) n;
    let hv' := LLBCSharp.toDataVal (toSymbolicTy .int) (n + 1);
    ⊢@{IProp GF}
      ⌜LLBCSharp.DataValHasTy hv (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ -∗
      mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      (mutex3Model mid (1 : _root_.Iris.Qp).half (hv', 0) -∗
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
        wpWith (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) M Φ_panic k Ψ) -∗
      wpWith (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) M Φ_panic
        (incrBodyITree mid k) Ψ := by
  intro hv hv'
  let hm := mutexGuardMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  iintro %hdt Hmod Hlf Hk
  -- 1. `mutex_lock(m)` (`mutex3LockCore`)
  have hba1 := (ITree.bind_assoc
    (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
      { domain := "mutex3", op := "lock_enter", args := [.adt "Mutex" (.nat mid)],
        extra := some (1, .bot .int), ret := .data (eraseTyData (toSymbolicTy .int)) })
    (fun z0 => ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
      { domain := "mutexguard", op := "new",
        args := [.adt "Mutex" (.nat mid),
          toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z0)],
        extra := some (1, .bot .int),
        ret := .data (.adt "MutexGuard" (.prod .nat .nat)) })
    (fun p1 => ITree.later
      (ITree.bind (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "mutexguard", op := "mut_enter",
            args := [.adt "MutexGuard" (.prod (.nat p1.1) (.nat p1.2))],
            extra := some (1, .bot .int), ret := .data (eraseTyData (toSymbolicTy .int)) }) fun z1 =>
        ITree.bind (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
            { domain := "mutexguard", op := "mut_exit",
              args := [.adt "MutexGuard" (.prod (.nat p1.1) (.nat p1.2)),
                toDataValD (eraseTyData (toSymbolicTy .int))
                  (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd)
                    (dataToEraseTy (toSymbolicTy .int) z1) (1 : Int))],
              ret := .data .unit }) fun _ =>
          ITree.later
            (ITree.bind (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
                { domain := "mutexguard", op := "drop",
                  args := [.adt "MutexGuard" (.prod (.nat p1.1) (.nat p1.2))],
                  extra := some (1, .bot .int), ret := .data (eraseTyData (toSymbolicTy .int)) }) fun z2 =>
              ITree.bind (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
                  { domain := "mutex3", op := "lock_exit",
                    args := [.adt "Mutex" (.nat p1.1),
                      toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z2)],
                    extra := some (1, .bot .int), ret := .data .unit }) fun _ =>
                k)))).symm
  have himpl1 :=
    (congrArg (fun t =>
      wpWith (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) M Φ_panic t Ψ ⊢
      wpWith (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) M Φ_panic (incrBodyITree mid k) Ψ)
      hba1).mp (by iintro H; iexact H)
  iapply himpl1
  rw [wpWith_bind_eq]
  have h1 := wp_mutex3_lock_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := Φ_panic)
    .int rfl mid (show eraseTy (toSymbolicTy .int) from n)
  dsimp only [mutex3LockCore, SpecE.call] at h1
  ihave H1 := h1 $$ %hdt Hmod Hlf
  iapply (wpWith_wand (MSpecs := mutexGuardAllMagicSpecs γt) (M := M)) $$ [Hk] H1
  iintro %p1 ⟨%hp1, Hmg1, Htok1, Hlf1⟩
  rcases p1 with ⟨mid1, mgid1⟩
  dsimp only at hp1; subst hp1
  -- 2. `guard_deref_mut(&mut g)` (`mut_enter` + `*p = *p + 1` + `mut_exit`)
  itree_steps
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv
  isplitl [Hmg1]; · iexact Hmg1
  iintro %z1 %hz1
  have hz1_val : dataToEraseTy (toSymbolicTy .int) z1 = n := by
    dsimp only [toSymbolicTy, LLBCSharp.toDataVal, LLBCSharp.toDataValD,
      LLBCSharp.eraseTyData, dataToEraseTy] at hz1 ⊢
    injection hz1 with h1; injection h1
  have hdv_next : toDataValD (eraseTyData (toSymbolicTy .int))
      (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd)
        (dataToEraseTy (toSymbolicTy .int) z1) (1 : Int)) = hv' := by
    rw [hz1_val]; rfl
  rw [hdv_next, wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  imodintro
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists ()
  isplitl []; · ipureintro; trivial
  iintro %_ Hmg1'
  -- 3. `guard_drop(g)` (`guardDropCore`)
  itree_steps
  have hba3 := (ITree.bind_assoc
    (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
      { domain := "mutexguard", op := "drop",
        args := [.adt "MutexGuard" (.prod (.nat mid1) (.nat mgid1))],
        extra := some (1, .bot .int), ret := .data (eraseTyData (toSymbolicTy .int)) })
    (fun z2 => ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
      { domain := "mutex3", op := "lock_exit",
        args := [.adt "Mutex" (.nat mid1),
          toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z2)],
        extra := some (1, .bot .int), ret := .data .unit })
    (fun _ => k)).symm
  have himpl3 :=
    (congrArg (fun t =>
      wpWith (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) M Φ_panic t Ψ ⊢
      wpWith (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) M Φ_panic
        (ITree.bind (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "mutexguard", op := "drop",
            args := [.adt "MutexGuard" (.prod (.nat mid1) (.nat mgid1))],
            extra := some (1, .bot .int), ret := .data (eraseTyData (toSymbolicTy .int)) }) fun z2 =>
          ITree.bind (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
            { domain := "mutex3", op := "lock_exit",
              args := [.adt "Mutex" (.nat mid1),
                toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z2)],
              extra := some (1, .bot .int), ret := .data .unit }) fun _ => k) Ψ)
      hba3).mp (by iintro H; iexact H)
  iapply himpl3
  rw [wpWith_bind_eq]
  have hdt_next : LLBCSharp.DataValHasTy hv' (LLBCSharp.eraseTyData (toSymbolicTy .int)) := by
    simp [hv', toSymbolicTy, LLBCSharp.toDataVal]; constructor
  have h3 := wp_guard_drop_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := Φ_panic)
    .int mid1 mgid1 (show eraseTy (toSymbolicTy .int) from n + (1 : Int))
  dsimp only [guardDropCore, SpecE.call] at h3
  ihave H3 := h3 $$ %hdt_next Hmg1' Htok1 Hlf1
  iapply (wpWith_wand (MSpecs := mutexGuardAllMagicSpecs γt) (M := M)) $$ [Hk] H3
  iintro %_ ⟨Hmod', Hlf'⟩
  iapply Hk $$ Hmod' Hlf'

private theorem wp_incr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] (γt : LLBC.ThreadId)
    {M : CoPset} {Φ_panic : IProp GF} (mid : Nat) (n : Int) :
    let hv := LLBCSharp.toDataVal (toSymbolicTy .int) n;
    let hv' := LLBCSharp.toDataVal (toSymbolicTy .int) (n + 1);
    ⊢@{IProp GF}
      ⌜LLBCSharp.DataValHasTy hv (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ -∗
      mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      wpWith (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) M Φ_panic
        (incr mid)
        (fun _ => iprop(
          mutex3Model mid (1 : _root_.Iris.Qp).half (hv', 0) ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half false)) := by
  intro hv hv'
  iintro %hdt Hmod Hlf
  dsimp only [incr]
  itree_steps
  iapply (wp_incr_steps γt mid n (ITree.ret ())) $$ %hdt Hmod Hlf
  iintro Hmod' Hlf'
  rw [wpWith_ret]
  imodintro; iframe Hmod' Hlf'

private theorem wp_main_incr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF} wp (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
      (main_incr ()) (fun r => iprop(⌜r = (12 : Int)⌝)) := by
  let hm := mutexGuardMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  have hdt_int : ∀ z : Int, LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) z)
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) := by
    intro z; simp [toSymbolicTy, LLBCSharp.toDataVal]; constructor
  unfold LeanDev.ITree.Iris.wp
  dsimp only [main_incr]
  -- 1. `mutex_new(10)`
  itree_steps
  wp_bind
  wp_apply (wp_mutex3_new_trigger hm .int (10 : Int)) $$ %(hdt_int 10)
  iintro %mid ⟨Hmod10, Hlf10⟩
  -- 2. `incr(r1)` (`10 → 11`)
  itree_steps
  let k_fin : ITree (BaseE ⊕ₑ SpecE) Int :=
    ITree.later (ITree.bind (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
      { domain := "mutex3", op := "into_inner", args := [.adt "Mutex" (.nat mid)],
        extra := some (1, .bot .int), ret := .data (eraseTyData (toSymbolicTy .int)) }) fun z =>
      ITree.ret (dataToEraseTy (toSymbolicTy .int) z))
  istop
  change _ ⊢ wpWith (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤ iprop(False)
    (incrBodyITree mid (ITree.later (ITree.later (incrBodyITree mid k_fin))))
    (fun r => iprop(⌜r = (12 : Int)⌝))
  iintro ⟨Hmod10, Hlf10⟩
  iapply (wp_incr_steps (hlc := hlc) (GF := GF) (M := ⊤) (Φ_panic := iprop(False))
    γt mid (10 : Int) (ITree.later (ITree.later (incrBodyITree mid k_fin)))
    (fun r => iprop(⌜r = (12 : Int)⌝))) $$ %(hdt_int 10) Hmod10 Hlf10
  iintro Hmod11 Hlf11
  -- 3. `incr(r2)` (`11 → 12`)
  itree_steps
  istop
  change (mutex3Model mid (1 : _root_.Iris.Qp).half
      (LLBCSharp.toDataVal (toSymbolicTy .int) (11 : Int), 0) ∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false) ⊢
    wpWith (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤ iprop(False)
      (incrBodyITree mid k_fin) (fun r => iprop(⌜r = (12 : Int)⌝))
  iintro ⟨Hmod11, Hlf11⟩
  iapply (wp_incr_steps (hlc := hlc) (GF := GF) (M := ⊤) (Φ_panic := iprop(False))
    γt mid (11 : Int) k_fin (fun r => iprop(⌜r = (12 : Int)⌝))) $$
    %(hdt_int 11) Hmod11 Hlf11
  iintro Hmod12 Hlf12
  -- 4. `mutex_into_inner(m)` (`== 12`)
  istop
  change (mutex3Model mid (1 : _root_.Iris.Qp).half
      (LLBCSharp.toDataVal (toSymbolicTy .int) (12 : Int), 0) ∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false) ⊢
    wpWith (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤ iprop(False)
      (ITree.later (ITree.bind (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
        { domain := "mutex3", op := "into_inner", args := [.adt "Mutex" (.nat mid)],
          extra := some (1, .bot .int), ret := .data (eraseTyData (toSymbolicTy .int)) }) fun z =>
        ITree.ret (dataToEraseTy (toSymbolicTy .int) z)))
      (fun r => iprop(⌜r = (12 : Int)⌝))
  iintro ⟨Hmod12, Hlf12⟩
  itree_steps
  wp_bind
  wp_apply (wp_mutex3_into_inner_unlocked_trigger hm .int mid
    (LLBCSharp.toDataVal (toSymbolicTy .int) (12 : Int))) $$ %(hdt_int 12) Hmod12 Hlf12
  iintro %z_fin %hz_fin
  have hz_fin_val : dataToEraseTy (toSymbolicTy .int) z_fin = (12 : Int) := by
    dsimp only [toSymbolicTy, LLBCSharp.toDataVal, LLBCSharp.toDataValD,
      LLBCSharp.eraseTyData, dataToEraseTy] at hz_fin ⊢
    injection hz_fin with h; injection h
  rw [hz_fin_val]
  ipureintro; rfl

private theorem mutexIncrLinkedProg_externs_sound :
    let hMG : Nonempty (MutexGuardGpreS MutexGuardS) := ⟨instMutexGuardGpreS_MutexGuardS⟩
    let instMG : MutexGuardGpreS MutexGuardS := chosenMutexGuardGpreS MutexGuardS hMG
    ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MutexGuardS] (ef : ExternFunNested SpecE),
      ef ∈ mutexIncrLinkedProg.externFuns →
      let _ : LLBC.Iris.LLBCGS .hasLC MutexGuardS := lpNestedGS mutexIncrLinkedProg
      @ExternFnBodySoundNested .hasLC .NotStuck MutexGuardS _ SpecE
        (fun γt => @mutexGuardAllMagicSpecs .hasLC MutexGuardS
          (lpNestedGS mutexIncrLinkedProg) (@PL.Iris.PLGS.invGS .hasLC MutexGuardS _) instMG γt)
        mutexIncrLinkedProg ef := by
  intro hMG instMG _instBase ef hef
  letI : MutexGuardGpreS MutexGuardS := instMG
  letI : LLBC.Iris.LLBCGS .hasLC MutexGuardS := lpNestedGS mutexIncrLinkedProg
  have hadt : HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS) mutexIncrLinkedProg.adtEnv := by
    change HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS)
      (dynMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS))
    rw [dynMutexGuardAdtEnv_eq hMG]
    exact mutexGuardAdtEnv_hasMutexGuardAdtEnv
  have hm := hasMutexGuardMagicSpecs_self (hlc := .hasLC) (GF := MutexGuardS)
  have hnd : (mutexIncrLinkedProg.allSigs.map (·.name)).Nodup := by decide
  simp only [mutexIncrLinkedProg, mgExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl | rfl
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [mutexIncrLinkedProg, mgExternFuns]) ?_
    exact mutex3New_externFnBodySound hadt .int rfl rfl rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [mutexIncrLinkedProg, mgExternFuns]) ?_
    exact mutex3IntoInner_externFnBodySound hadt .int rfl rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [mutexIncrLinkedProg, mgExternFuns]) ?_
    exact mutex3Lock_externFnBodySound hadt .int rfl rfl hm
  · exact guardDerefMut_externFnBodySoundNested hadt .int rfl rfl rfl (fun _ => rfl) rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [mutexIncrLinkedProg, mgExternFuns]) ?_
    exact guardDeref_externFnBodySound hadt .int rfl rfl rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [mutexIncrLinkedProg, mgExternFuns]) ?_
    exact guardDrop_externFnBodySound hadt .int rfl rfl rfl hm

private theorem mutexIncrLinkedProg_safeFuns_wf :
    ∀ fd ∈ mutexIncrLinkedProg.safeFuns,
      funDeclNestedSigWF fd.toSymbolicFunDecl = Bool.true := by
  intro fd hfd
  simp only [mutexIncrLinkedProg, List.mem_map, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with ⟨d, rfl | rfl, rfl⟩ <;> decide

private theorem mutexIncrLinkedProg_borrow_checks :
    ∀ fd ∈ mutexIncrLinkedProg.safeFuns, ∃ f_sem, mutexIncrLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested mutexIncrLinkedProg.toSymbolicProg mutexIncrLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [mutexIncrLinkedProg, List.mem_map, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with ⟨d, rfl | rfl, rfl⟩
  · exact ⟨_, rfl, .inl incr_borrowChecksSem⟩
  · exact ⟨_, rfl, .inl main_incr_borrowChecksSem⟩

private theorem mutexIncrLinkedProg_safe_sound {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE) :
    SafeFnBodySoundNestedProp st GF mutexIncrLinkedProg MSpecs :=
  safeFnBodySoundNestedProp_of_stage1b MSpecs
    (fun ef hef => mgExternFuns_wf ef hef)
    mutexIncrLinkedProg_safeFuns_wf
    mutexIncrLinkedProg_borrow_checks

/-- End-to-end Iris `.NotStuck` `PL` adequacy theorem for `main_incr`. -/
theorem main_incr_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_incr" [])
      (initPLProgRtState mutexIncrLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 12)]) := by
  let hMG : Nonempty (MutexGuardGpreS MutexGuardS) := ⟨instMutexGuardGpreS_MutexGuardS⟩
  let instMG : MutexGuardGpreS MutexGuardS := chosenMutexGuardGpreS MutexGuardS hMG
  refine pl_adequate_lit_of_linkedProgNested_wp_gen
    (GF := MutexGuardS) (lp := mutexIncrLinkedProg)
    (by decide)
    (fun ef hef => mgExternFuns_wf ef hef)
    mutexIncrLinkedProg_borrow_checks
    (sig := mainIncrDecl.sig) (.int 12)
    rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainIncrDecl) main_incr)
    rfl (fun {inst} γt => ?_)
  let MSpecs : LLBC.ThreadId → MagicSpecs MutexGuardS SpecE := fun γt' =>
    @mutexGuardAllMagicSpecs .hasLC MutexGuardS
      (lpNestedGS mutexIncrLinkedProg) (@PL.Iris.PLGS.invGS .hasLC MutexGuardS _) instMG γt'
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    exact ⟨mutexIncrLinkedProg_safe_sound MSpecs, fun ef hef => mutexIncrLinkedProg_externs_sound ef hef⟩
  · have hwrap :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainIncrDecl) main_incr [] =
          ITree.bind (main_incr ()) (fun r => .ret (.lit (.int r), [])) :=
      wrapFnToSem_nil_int_eq rfl rfl HEq.rfl
    rw [hwrap]; unfold LeanDev.ITree.Iris.wp; rw [wpWith_bind_eq]
    simp only [wpWith_ret]
    ihave Hwp := @wp_main_incr .hasLC MutexGuardS (lpNestedGS mutexIncrLinkedProg) instMG γt
    iapply (wpWith_wand (MSpecs := MSpecs γt) (M := ⊤)) $$ [] Hwp
    iintro %r %hr; subst hr; imodintro; ipureintro; trivial

def example_mutex_incr : IO Unit :=
  IO.println "MutexIncr: main_incr (shared-ref incr calling emitBack=true guard_deref_mut with pureShrOk=true) verified!"

end LeanDev.LLBC.MutexIncr
