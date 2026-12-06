import LeanDev.Examples.UnsafeMutexGuard

/-!
# Looped `MutexGuard<'a, T>` Client (`loop_guard_main`) & End-to-End `PL` Adequacy

Verifies a looped `MutexGuard<'0, Int>` client (`loop_guard_main`) that allocates a `Mutex<Int>`,
acquires `MutexGuard<'0, Int>` once, repeatedly borrows `&'1 mut MutexGuard<'0, Int>` via
`guard_deref_mut` inside an LLBC `looping`/`break_n`/`continue_n` loop (chaining
`mergeParentChildWaits` updates and closing the loop fixpoint via `substSymB` on `MutexGuard`'s `symB`),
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

noncomputable def loopMgLinkedProg : LinkedProgNested SpecE :=
  { externFuns := mgExternFuns
    safeFuns := [LLBCSharp.SafeFunDecl.ofDecl loopGuardMainDecl]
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

/-! ## Section 2: Loop `WP` & `.NotStuck` Adequacy -/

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

private theorem wp_guard_drop_call_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      mutexGuardCinvTok τ mid mgid -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutexguard" "drop" [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv_cur⌝)) := by
  iintro Hmg Htok
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg Htok]; · iframe Hmg Htok
  · iintro %r %hr; imodintro; ipureintro; exact hr

private theorem wpWith_ite_true {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : Effect} {R : Type} {MSpecs : MagicSpecs GF E} {M : CoPset} {Φ_panic : IProp GF}
    {c : Prop} {inst : Decidable c} {t e : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF}
    (hc : c) :
    wpWith MSpecs M Φ_panic t Φ ⊢ wpWith MSpecs M Φ_panic (@ite _ c inst t e) Φ := by
  cases inst with
  | isTrue _ => exact _root_.Iris.BI.entails_refl
  | isFalse hnc => exact absurd hc hnc

private theorem wpWith_ite_false {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : Effect} {R : Type} {MSpecs : MagicSpecs GF E} {M : CoPset} {Φ_panic : IProp GF}
    {c : Prop} {inst : Decidable c} {t e : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF}
    (hc : ¬ c) :
    wpWith MSpecs M Φ_panic e Φ ⊢ wpWith MSpecs M Φ_panic (@ite _ c inst t e) Φ := by
  cases inst with
  | isTrue hc' => exact absurd hc' hc
  | isFalse _ => exact _root_.Iris.BI.entails_refl

private theorem exists_ret_bind {E : Effect} {A B : Type}
    {t : ITree (BaseE ⊕ₑ E) A} {k : A → ITree (BaseE ⊕ₑ E) B}
    (ht : ∃ a, t = ITree.ret a) (hk : ∀ a, ∃ b, k a = ITree.ret b) :
    ∃ b, ITree.bind t k = ITree.ret b := by
  obtain ⟨a, rfl⟩ := ht
  rw [ITree.bind_ret]
  exact hk a

private theorem exists_ret_partialApplyChildOut {E : Effect}
    {prodId consId : LLBCSharp.AbsId} {childOuts : List LLBCSharp.DataVal}
    {origSlots remSlots : List (LLBCSharp.SlotKey × LLBCSharp.DataTy)}
    {remInputs : List LLBCSharp.DataVal}
    {parentBack : LLBCSharp.BackClosure E}
    (h : ∀ ys, ∃ vs, parentBack ys = ITree.ret vs) :
    ∃ vs, LLBCSharp.BackClosure.partialApplyChildOut prodId consId childOuts origSlots remSlots parentBack remInputs =
      ITree.ret vs :=
  h _

private theorem exists_ret_wrapBackClosure {E : Effect}
    {inTys outTys : List LLBCSharp.DataTy}
    {b : LLBCSharp.EraseBackClosure E inTys outTys}
    {inVals : List LLBCSharp.DataVal}
    (hb : ∀ x, ∃ y, b x = ITree.ret y) :
    ∃ vs, LLBCSharp.wrapBackClosure inTys outTys b inVals = ITree.ret vs := by
  obtain ⟨y, hy⟩ := hb (LLBCSharp.fromDataTupleD inTys inVals)
  refine ⟨LLBCSharp.toDataTupleD outTys y, ?_⟩
  unfold LLBCSharp.wrapBackClosure
  rw [hy]
  exact ITree.bind_ret _ _

private theorem exists_ret_wrapBackResolvePendingLoan {E : Effect}
    {ℓ : LLBC.Loan} {σ_new : LLBCSharp.SymId} {A_old : LLBCSharp.RegionAbs}
    {childTys : LLBCSharp.AbsId → LLBCSharp.AbsId → List LLBCSharp.DataTy}
    {backB : LLBCSharp.BackClosure E} {remVals : List LLBCSharp.DataVal}
    (h : ∀ zs, ∃ vs, backB zs = ITree.ret vs) :
    ∃ vs, LLBCSharp.wrapBackResolvePendingLoan ℓ σ_new A_old childTys backB remVals =
      ITree.ret vs :=
  h _

private theorem exists_ret_ite_wrapNestedMainBack {E : Effect}
    {c : Prop} [Decidable c] {srcTys tgtTys : List LLBCSharp.DataTy}
    {b : LLBCSharp.BackClosure E} {inVals : List LLBCSharp.DataVal}
    (hb : ∃ vs, b inVals = ITree.ret vs) :
    ∃ vs, (if c then b else LLBCSharp.wrapNestedMainBack srcTys tgtTys b) inVals =
      ITree.ret vs := by
  by_cases hc : c
  · simpa [hc] using hb
  · obtain ⟨vs, hvs⟩ := hb
    exact ⟨LLBCSharp.flattenDataValsToTys srcTys tgtTys vs,
      by simp [hc, LLBCSharp.wrapNestedMainBack, hvs, ITree.bind_ret]⟩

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
  rw [wpWith_later]; imodintro; inext
  rw [wpWith_bind_eq]
  have h1 := wp_mutex3_new_trigger (hlc := hlc) (GF := GF) hm (M := ⊤) (Φ_panic := iprop(False)) .int (0 : Int)
  dsimp only [SpecE.call] at h1
  ihave H1 := h1 $$ Hdt0
  iapply (wpWith_wand (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤)) $$ [] H1
  iintro %mid ⟨Hmod, Hlf⟩
  -- 2. `mutex_lock(&m)` (`mutex3LockCore`)
  rw [wpWith_later]; imodintro; inext
  rw [← ITree.bind_assoc, wpWith_bind_eq]
  have h2 := wp_mutex3_lock_trigger (hlc := hlc) (GF := GF) hm (M := ⊤) (Φ_panic := iprop(False)) .int rfl mid (0 : Int)
  dsimp only [mutex3LockCore, SpecE.call] at h2
  ihave H2 := h2 $$ Hdt0 Hmod Hlf
  iapply (wpWith_wand (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤)) $$ [] H2
  iintro %p1 ⟨%hp1, Hmg1, Htok1, Hlf1⟩
  rcases p1 with ⟨mid1, mgid1⟩
  dsimp only at hp1; subst hp1
  -- 3. Loop invariant over `ITree.loop` (`k = 0..5`)
  rw [wpWith_bind_eq]
  iapply (wpWith_loop_invariant (fun a => iprop(
    ∃ k : Nat,
      ⌜k ≤ 5 ∧ a.1.1 = (mid1, mgid1) ∧ a.1.2.1 = (k : Int) ∧ a.1.2.2.1 = mid1 ∧
        (∀ xs, ∃ vs, a.2 xs = ITree.ret vs)⌝ ∗
      mutexGuardModel mgid1 (1 : _root_.Iris.Qp).half
        (LLBCSharp.toDataVal (toSymbolicTy .int) (k : Int)) ∗
      mutexGuardCinvTok .int mid1 mgid1 ∗
      mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half true)) _ _ _
    (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤) (Φ_panic := iprop(False)))
  · iintro !> %a ⟨%k, ⟨%hk, %hmg, %hk_eq, %hmid, %hback_ret⟩, Hmg, Htok, Hlf⟩
    by_cases hk5 : k = 5
    · subst hk5
      iapply (wpWith_ite_true (show a.fst.snd.fst = (5 : Int) from hk_eq))
      rw [wpWith_ret]
      imodintro
      dsimp only
      rw [hmg, hmid]
      -- 4. Post-loop: `guard_deref(&g)` (`== 5`)
      rw [wpWith_later]; imodintro; inext
      rw [wpWith_bind_eq]
      have h4 := wp_guard_deref_call_trigger (hlc := hlc) (GF := GF) hm (M := ⊤) (Φ_panic := iprop(False))
        .int mid1 mgid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (5 : Int))
      dsimp only [SpecE.call] at h4
      ihave H4 := h4 $$ Hmg
      iapply (wpWith_wand (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤)) $$ [Htok Hlf] H4
      iintro %zd ⟨%hzd, Hmg_fin'⟩
      have hzd_val : dataToEraseTy (toSymbolicTy .int) zd =
          (show eraseTy (toSymbolicTy .int) from (5 : Int)) := by
        dsimp only [toSymbolicTy, LLBCSharp.toDataVal, LLBCSharp.toDataValD,
          LLBCSharp.eraseTyData, dataToEraseTy] at hzd ⊢
        injection hzd with h1; injection h1
      erw [hzd_val]
      simp only [↓reduceIte]
      -- 5. `guard_drop(g)` (`guardDropCore`)
      rw [wpWith_later]; imodintro; inext
      rw [← ITree.bind_assoc, wpWith_bind_eq]
      have h5 := wp_guard_drop_trigger (hlc := hlc) (GF := GF) hm (M := ⊤) (Φ_panic := iprop(False))
        .int mid1 mgid1 (5 : Int)
      dsimp only [guardDropCore, SpecE.call] at h5
      ihave H5 := h5 $$ Hdt5 Hmg_fin' Htok Hlf
      iapply (wpWith_wand (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤)) $$ [] H5
      iintro %_ ⟨Hmod5, Hlf5⟩
      -- 6. Pure back-closure `a.2 []` (returns `ITree.ret vs`)
      obtain ⟨vs_b, hvs_b⟩ := hback_ret []
      rw [hvs_b, ITree.bind_ret]
      -- 7. `mutex_into_inner(m)` (`== 5`)
      rw [wpWith_later]; imodintro; inext
      rw [wpWith_bind_eq]
      have h6 := wp_mutex3_into_inner_unlocked_trigger (hlc := hlc) (GF := GF) hm (M := ⊤) (Φ_panic := iprop(False))
        .int mid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (5 : Int))
      dsimp only [SpecE.call] at h6
      ihave H6 := h6 $$ Hdt5 Hmod5 Hlf5
      iapply (wpWith_wand (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤)) $$ [] H6
      iintro %z_fin %hz_fin
      have hz_fin_val : dataToEraseTy (toSymbolicTy .int) z_fin =
          (show eraseTy (toSymbolicTy .int) from (5 : Int)) := by
        dsimp only [toSymbolicTy, LLBCSharp.toDataVal, LLBCSharp.toDataValD,
          LLBCSharp.eraseTyData, dataToEraseTy] at hz_fin ⊢
        injection hz_fin with h1; injection h1
      erw [hz_fin_val]
      simp only [↓reduceIte]
      rw [wpWith_ret]
      imodintro; ipureintro; trivial
    · iapply (wpWith_ite_false (fun h5 => absurd (hk_eq.symm.trans h5) (by omega)))
      rw [wpWith_later]; imodintro; inext
      rw [wpWith_bind_eq]
      have hmg2 : a.fst.fst.snd = mgid1 := congrArg Prod.snd hmg
      have h_me := wp_guard_mut_enter_trigger (hlc := hlc) (GF := GF) hm (M := ⊤) (Φ_panic := iprop(False))
        .int a.fst.fst.fst a.fst.fst.snd (LLBCSharp.toDataVal (toSymbolicTy .int) (k : Int))
      dsimp only [SpecE.call] at h_me
      ihave Hmg_a : mutexGuardModel (GF := GF) a.fst.fst.snd (1 : _root_.Iris.Qp).half
            (LLBCSharp.toDataVal (toSymbolicTy .int) (k : Int)) $$ [Hmg]
      · irevert Hmg; rw [hmg2]; iintro Hmg; iexact Hmg
      ihave Hme := h_me $$ Hmg_a
      iapply (wpWith_wand (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤)) $$ [Htok Hlf] Hme
      iintro %x_cur %hx_cur
      have hx_val : dataToEraseTy (toSymbolicTy .int) x_cur = (k : Int) := by
        dsimp only [toSymbolicTy, LLBCSharp.toDataVal, LLBCSharp.toDataValD,
          LLBCSharp.eraseTyData, dataToEraseTy] at hx_cur ⊢
        injection hx_cur with h1; injection h1
      rw [wpWith_bind_eq]
      conv =>
        rhs
        arg 4
        rw [hx_val]
      have h_mx := wp_guard_mut_exit_trigger (hlc := hlc) (GF := GF) hm (M := ⊤) (Φ_panic := iprop(False))
        a.fst.fst.fst a.fst.fst.snd (LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) ((k : Int) + 1))
      dsimp only [SpecE.call] at h_mx
      ihave Hmx := h_mx
      iapply (wpWith_wand (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤)) $$ [Htok Hlf] Hmx
      iintro %_ Hmg'
      have hdv_succ : LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) ((k : Int) + 1) =
          LLBCSharp.toDataVal (toSymbolicTy .int) ((k + 1 : Nat) : Int) := by
        simp [toSymbolicTy, LLBCSharp.toDataVal, LLBCSharp.toDataValD, Int.natCast_add]
      ihave Hmg'' : mutexGuardModel (GF := GF) mgid1 (1 : _root_.Iris.Qp).half
            (LLBCSharp.toDataVal (toSymbolicTy .int) ((k + 1 : Nat) : Int)) $$ [Hmg']
      · irevert Hmg'; rw [← hmg2, ← hdv_succ]; iintro Hmg'; iexact Hmg'
      rw [wpWith_ret]
      imodintro
      inext
      iexists (k + 1)
      isplitl []
      · ipureintro
        constructor
        · omega
        constructor
        · conv => lhs; whnf
          exact hmg
        constructor
        · conv => lhs; whnf
          rw [hk_eq]; simp [Int.natCast_add]
        constructor
        · conv => lhs; whnf
          exact hmid
        · intro xs
          apply exists_ret_bind
          · apply exists_ret_partialApplyChildOut
            intro ys
            apply exists_ret_wrapBackResolvePendingLoan
            intro zs
            apply exists_ret_wrapBackClosure
            intro _; exact ⟨(), rfl⟩
          · intro _allOuts₁
            apply exists_ret_bind
            · apply exists_ret_bind
              · apply exists_ret_ite_wrapNestedMainBack
                apply exists_ret_wrapBackClosure
                intro _; exact ⟨(), rfl⟩
              · intro _allOuts₁'
                apply exists_ret_bind (hback_ret _)
                intro _allOuts₀'
                exact ⟨_, rfl⟩
            · intro _allOuts₀
              exact ⟨_, rfl⟩
      · iframe Hmg'' Htok Hlf
  · iexists 0
    isplitl []
    · ipureintro
      refine ⟨by omega, rfl, rfl, rfl, ?_⟩
      intro xs
      simp only [ITree.bind_ret]
      exact ⟨_, rfl⟩
    · iframe Hmg1 Htok1 Hlf1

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
      funDeclNestedSigWF fd.toSymbolicFunDecl = Bool.true := by
  intro fd hfd
  simp only [loopMgLinkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl
  decide

private theorem loopMgLinkedProg_borrow_checks :
    ∀ fd ∈ loopMgLinkedProg.safeFuns, ∃ f_sem, loopMgLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested loopMgLinkedProg.toSymbolicProg loopMgLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [loopMgLinkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl
  exact ⟨_, rfl, .inl loop_guard_main_borrowChecksSem⟩

private theorem loopMgLinkedProg_safe_sound {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE) :
    SafeFnBodySoundNestedProp st GF loopMgLinkedProg MSpecs :=
  safeFnBodySoundNestedProp_of_stage1b MSpecs
    (fun ef hef => mgExternFuns_wf ef hef)
    loopMgLinkedProg_safeFuns_wf
    loopMgLinkedProg_borrow_checks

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
  IO.println "UnsafeMutexGuardLoop: loop_guard_main (5 guard_deref_mut iterations, mergeParentChildWaits + substSymB) verified!"

end LeanDev.LLBC.UnsafeMutexGuardLoop
