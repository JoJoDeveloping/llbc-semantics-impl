import LeanDev.Examples.GenericSafeInstSvg

/-!
# Closed Unconditional Stage 3 Adequacy for `swap_via_guards<'0, T>` Callers (`Examples/GenericSafeInstSvgMain.lean`)

Exports the final 3 closed, unconditional Stage 3 adequacy theorems instantiated directly from
the single-pass generic borrow-checking derivation (`svg_borrowChecksSafeNested` / `svgSynthFnSem`
from `GenericSafeInstSvg.lean`):
1. `swap_via_guards_int_adequate` (`Int`, returning `.val [.lit (.int 10)]`)
2. `swap_via_guards_cell_adequate` (`Cell<Int>`, returning `.val [.lit (.int 10)]`)
3. `swap_via_guards_mutex_adequate` (`Mutex<Int>`, returning `.val [.lit (.int 10)]`)
-/

namespace LeanDev.LLBC.GenericSafe

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBCSharp.Generic
open LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBC.CellLib
open LeanDev.LLBC.MutexGuardLib
open LeanDev.LLBC.MemSwapLib
open LeanDev.LLBC.GenericSafeExterns
open LeanDev.LLBC.GenericSafeCallersMutex
open LeanDev.LLBC.GenericSafeAdequacyMutex
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

section Helpers

private theorem hasNonStaticMutSig_false_of_hasMutSig_false {fd : LLBCSharp.FunDecl}
    (h : fd.hasMutSignature = false) : fd.hasNonStaticMutSignature = false := by
  simp only [LLBCSharp.FunDecl.hasMutSignature, Bool.or_eq_false_iff, List.any_eq_false] at h
  simp only [LLBCSharp.FunDecl.hasNonStaticMutSignature, Bool.or_eq_false_iff, List.any_eq_false]
  refine ⟨⟨h.1.1, fun p hp hc =>
    h.1.2 p hp (LLBCSharp.Ty.hasNonStaticMutBorrows_imp_hasMutBorrows hc)⟩, ?_⟩
  exact Bool.eq_false_iff.mpr fun hc =>
    Bool.false_ne_true (h.2.symm.trans (LLBCSharp.Ty.hasNonStaticMutBorrows_imp_hasMutBorrows hc))

private theorem wp_mutex3Lock_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (mid : Nat) (x : eraseTy (toSymbolicTy τ)) (name : String)
    (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    let hv := toDataVal (toSymbolicTy τ) x;
    ⊢@{IProp GF}
      mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      (∀ mgid : Nat,
        mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv -∗
        mutexGuardCinvTok τ mid mgid -∗
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half true -∗
        Q (.inl (.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), []))) -∗
      wpWith MSpec M Φ_panic
        ((mutex3LockExternOf τ hnb name).toNested.fSem [.adt "Mutex" (.nat mid)]) Q := by
  intro hv
  iintro Hmod Hlf HQ
  have hsem :
      (mutex3LockExternOf τ hnb name).toNested.fSem [.adt "Mutex" (.nat mid)] =
        ITree.bind (mutex3LockCore τ mid).catchUnwind
          (fun
            | .inl p => ITree.ret (.inl (.adt "MutexGuard" (.prod (.nat p.1) (.nat p.2)), []))
            | .inr () => ITree.ret (.inr [])) := by
    have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
    have hfalse : (mutexLockSigOf τ name).toSymbolicStub.hasMutSignature = false := by
      simp [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
        LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn,
        LLBC.TyList.hasMutBorrowsIn, mutexSpec, mutexGuardSpec, hm_any]
    have hns := hasNonStaticMutSig_false_of_hasMutSig_false hfalse
    dsimp only [mutex3LockExternOf, ExternFun.toNested, ExternFun.ofFnLean]
    erw [wrapFnToSem_toDataTuple (fd := (mutexLockSigOf τ name).toSymbolicStub) (args := mid)]
    rw [ite_eq_right (by simp [hns])]
    dsimp only [mutex3LockFnOf]
    have hgen : ∀ (A B : Type) (h : A = B) (t : ITree (BaseE ⊕ₑ SpecE) B)
        (f : A ⊕ Unit → ITree (BaseE ⊕ₑ SpecE) (FnOutcome SpecE)),
        ITree.bind (cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) h.symm) t).catchUnwind f =
          ITree.bind t.catchUnwind (fun
            | .inl r => f (.inl (cast h.symm r))
            | .inr () => f (.inr ())) := by
      intro A B h t f; subst h; congr 1; funext y; cases y <;> rfl
    have her : LLBCSharp.EraseReturn SpecE (mutexLockSigOf τ name).toSymbolicStub = (Nat × Nat) := by
      dsimp only [LLBCSharp.EraseReturn]
      rw [hns]
      simp [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
        LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy, mutexGuardSpec, LLBCSharp.eraseTy]
    rw [hgen _ _ her]
    congr 1; funext y; cases y with
    | inr u => cases u; rfl
    | inl p =>
      dsimp only [wrapReturnData]
      rw [dite_eq_right (by simp [hns])]
      have hval : ∀ (A : Type) (h1 : A = eraseTy (mutexLockSigOf τ name).toSymbolicStub.retTy)
          (h2 : (Nat × Nat) = A) (q : Nat × Nat),
          toDataVal (mutexLockSigOf τ name).toSymbolicStub.retTy (cast h1 (cast h2 q)) =
            .adt "MutexGuard" (.prod (.nat q.1) (.nat q.2)) := by
        intro A h1 h2 q
        dsimp only [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          mutexGuardSpec, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy, eraseTy] at h1 ⊢
        rw [cast_cast]
        rfl
      rw [hval _ _ _ p]
  rw [hsem, wpWith_bind_eq, wpWith_catchUnwind_eq]
  have h1 := wp_mutex3_lock_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := iprop(False))
    τ hnb mid x
  ihave H1 := h1 $$ %(LLBCSharp.toDataVal_hasTy (toSymbolicTy τ) x) Hmod Hlf
  iapply (wpWith_wand₂ (MSpecs := MSpec) (M := M)) $$ [] [HQ] H1
  · iintro %hf; exact False.elim hf
  · iintro %p ⟨%hp, Hmg, Htok, Hlf'⟩
    rcases p with ⟨mid', mgid⟩
    dsimp only at hp; subst hp
    rw [wpWith_ret]; imodintro
    iapply HQ $$ Hmg Htok Hlf'

private theorem wp_guardDrop_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (mid mgid : Nat) (x : eraseTy (toSymbolicTy τ)) (name : String)
    (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    let hv := toDataVal (toSymbolicTy τ) x;
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv -∗
      mutexGuardCinvTok τ mid mgid -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half true -∗
      (mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) -∗
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
        Q (.inl (.lit .unit, []))) -∗
      wpWith MSpec M Φ_panic
        ((guardDropExternOf τ hnb name).toNested.fSem
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]) Q := by
  intro hv
  iintro Hmg Htok Hlf HQ
  have hsem :
      (guardDropExternOf τ hnb name).toNested.fSem
        [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))] =
        ITree.bind (guardDropCore τ (mid, mgid)).catchUnwind
          (fun
            | .inl _ => ITree.ret (.inl (.lit .unit, []))
            | .inr () => ITree.ret (.inr [])) := by
    have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
    have hfalse : (guardDropSigOf τ name).toSymbolicStub.hasMutSignature = false := by
      simp [guardDropSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
        LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn,
        LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, hm_any]
    have hns := hasNonStaticMutSig_false_of_hasMutSig_false hfalse
    dsimp only [guardDropExternOf, ExternFun.toNested, ExternFun.ofFnLean]
    erw [wrapFnToSem_toDataTuple (fd := (guardDropSigOf τ name).toSymbolicStub) (args := (mid, mgid))]
    rw [ite_eq_right (by simp [hns])]
    dsimp only [guardDropFnOf]
    have hgen : ∀ (A B : Type) (h : A = B) (t : ITree (BaseE ⊕ₑ SpecE) B)
        (f : A ⊕ Unit → ITree (BaseE ⊕ₑ SpecE) (FnOutcome SpecE)),
        ITree.bind (cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) h.symm) t).catchUnwind f =
          ITree.bind t.catchUnwind (fun
            | .inl r => f (.inl (cast h.symm r))
            | .inr () => f (.inr ())) := by
      intro A B h t f; subst h; congr 1; funext y; cases y <;> rfl
    have her : LLBCSharp.EraseReturn SpecE (guardDropSigOf τ name).toSymbolicStub = Unit := by
      dsimp only [LLBCSharp.EraseReturn]
      rw [hns]
      simp [guardDropSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
    rw [hgen _ _ her]
    congr 1; funext y; cases y with
    | inr u => cases u; rfl
    | inl _ =>
      dsimp only [wrapReturnData]
      rw [dite_eq_right (by simp [hns])]
      rfl
  rw [hsem, wpWith_bind_eq, wpWith_catchUnwind_eq]
  have h1 := wp_guard_drop_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := iprop(False))
    τ mid mgid x
  ihave H1 := h1 $$ %(LLBCSharp.toDataVal_hasTy (toSymbolicTy τ) x) Hmg Htok Hlf
  iapply (wpWith_wand₂ (MSpecs := MSpec) (M := M)) $$ [] [HQ] H1
  · iintro %hf; exact False.elim hf
  · iintro %_ ⟨Hmod', Hlf'⟩
    rw [wpWith_ret]; imodintro
    iapply HQ $$ Hmod' Hlf'

private theorem wp_guardDerefMut_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false) (ht_cr : ∀ ρ, τ.containsRegion ρ = false)
    (hwrap : ∀ (x : eraseTy (toSymbolicTy τ))
        (b₁ : EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)])
        (bp bm : EraseBackClosure SpecE [] []),
        LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub
          (cast (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr "guard_deref_mut").symm
            (x, (b₁, (bp, bm)))) =
          (LLBCSharp.toDataVal (toSymbolicTy τ) x,
            [LLBCSharp.wrapBackClosure [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)] b₁,
             LLBCSharp.wrapBackClosure [] [] bp,
             LLBCSharp.wrapBackClosure [] [] bm]))
    (mid mgid : Nat) (x : eraseTy (toSymbolicTy τ))
    (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    let hv := toDataVal (toSymbolicTy τ) x;
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv -∗
      (∀ (b_main b_pipe b_zero : LLBCSharp.BackClosure SpecE),
        (∀ (x_new : eraseTy (toSymbolicTy τ)) P,
          (mutexGuardModel mgid (1 : _root_.Iris.Qp).half (toDataVal (toSymbolicTy τ) x_new) -∗
            P [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]) -∗
          wpWith MSpec M Φ_panic (b_main [toDataVal (toSymbolicTy τ) x_new]) P) -∗
        (∀ P, P [] -∗ wpWith MSpec M Φ_panic (b_pipe []) P) -∗
        (∀ P, P [] -∗ wpWith MSpec M Φ_panic (b_zero []) P) -∗
        Q (.inl (hv, [b_main, b_pipe, b_zero]))) -∗
      wpWith MSpec M Φ_panic
        ((guardDerefMutExternOf τ hnb "guard_deref_mut" ht_hb ht_cr).fSem
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]) Q := by
  intro hv
  iintro Hmg HQ
  have hsem_unfold :
      (guardDerefMutExternOf τ hnb "guard_deref_mut" ht_hb ht_cr).fSem
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))] =
        ITree.bind (guardDerefMutFnOf τ hnb "guard_deref_mut" ht_hb ht_cr (mid, mgid)) fun res =>
          .ret (.inl (LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub res)) := rfl
  rw [hsem_unfold]
  dsimp only [guardDerefMutFnOf]
  have hcore_eq :
      ITree.bind
          (cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
              (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr "guard_deref_mut").symm)
            (guardDerefMutCore τ (mid, mgid)))
          (fun res =>
            .ret (Sum.inl (LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub res) : FnOutcome SpecE)) =
        ITree.bind (guardDerefMutCore τ (mid, mgid)) (fun res =>
          .ret (Sum.inl (LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub
            (cast (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr "guard_deref_mut").symm res)) : FnOutcome SpecE)) := by
    have hgen : ∀ (A B : Type) (h : A = B) (t : ITree (BaseE ⊕ₑ SpecE) B)
        (f : A → ITree (BaseE ⊕ₑ SpecE) (FnOutcome SpecE)),
        ITree.bind (cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) h.symm) t) f =
          ITree.bind t (fun r => f (cast h.symm r)) := by
      intro A B h t f; subst h; rfl
    exact hgen _ _ (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr "guard_deref_mut") _ _
  rw [hcore_eq]
  dsimp only [guardDerefMutCore]
  rw [ITree.bind_assoc, wpWith_bind_eq]
  have hme := wp_guard_mut_enter_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := Φ_panic)
    τ mid mgid hv
  ihave Hme := hme $$ Hmg
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ]
  rotate_left 1
  · iexact Hme
  · iintro %z_cur %hz
    have hz_eq : UnsafeCellLib.dataToEraseTy (toSymbolicTy τ) z_cur = x :=
      UnsafeCellLib.dataToEraseTy_eq_of_toDataValD_eq (toSymbolicTy τ) hz
    rw [ITree.bind_ret, wpWith_ret]; imodintro
    rw [hwrap]
    rw [hz_eq]
    iapply HQ
    · iintro %x_new %P HP
      simp only [wrapBackClosure, fromDataTupleD, toDataTupleD, List.headD, Functor.map]
      rw [LLBCSharp.toDataValD_fromDataValD_of_hasTy (LLBCSharp.toDataVal_hasTy (toSymbolicTy τ) x_new)]
      rw [ITree.bind_assoc, wpWith_bind_eq]
      have hmx := wp_guard_mut_exit_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := Φ_panic)
        mid mgid (toDataVal (toSymbolicTy τ) x_new)
      ihave Hmx := hmx
      iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HP] Hmx
      iintro %_ Hmg'
      dsimp only [Function.comp_def, toDataValD, toModelVal]
      rw [ITree.bind_ret, wpWith_ret]; imodintro
      iapply HP $$ Hmg'
    · iintro %P HP
      dsimp only [wrapBackClosure, fromDataTupleD, toDataTupleD, Functor.map, Function.comp_def]
      rw [ITree.bind_ret, wpWith_ret]; imodintro
      iexact HP
    · iintro %P HP
      dsimp only [wrapBackClosure, fromDataTupleD, toDataTupleD, Functor.map, Function.comp_def]
      rw [ITree.bind_ret, wpWith_ret]; imodintro
      iexact HP

private theorem svg_wp_spec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false) (ht_cr : ∀ ρ, τ.containsRegion ρ = false)
    (hwrap : ∀ (x : eraseTy (toSymbolicTy τ))
        (b₁ : EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)])
        (bp bm : EraseBackClosure SpecE [] []),
        LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub
          (cast (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr "guard_deref_mut").symm
            (x, (b₁, (bp, bm)))) =
          (LLBCSharp.toDataVal (toSymbolicTy τ) x,
            [LLBCSharp.wrapBackClosure [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)] b₁,
             LLBCSharp.wrapBackClosure [] [] bp,
             LLBCSharp.wrapBackClosure [] [] bm]))
    (externs : List (ExternFunNested SpecE))
    (hsvg_lock : (svgBaseProg externs).findFun? "mutex_lock" =
      some (mutexLockSigOf τ "mutex_lock").toSymbolicStub)
    (hsvg_deref : (svgBaseProg externs).findFun? "guard_deref_mut" =
      some (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub)
    (hsvg_swap : (svgBaseProg externs).findFun? "mem_swap" =
      some (memSwapSigOf τ "mem_swap").toSymbolicStub)
    (hsvg_drop : (svgBaseProg externs).findFun? "guard_drop" =
      some (guardDropSigOf τ "guard_drop").toSymbolicStub)
    (hf_lock : svgExtFnEnv externs "mutex_lock" =
      some (mutex3LockExternOf τ hnb "mutex_lock").toNested.fSem)
    (hf_deref : svgExtFnEnv externs "guard_deref_mut" =
      some (guardDerefMutExternOf τ hnb "guard_deref_mut" ht_hb ht_cr).fSem)
    (hf_swap : svgExtFnEnv externs "mem_swap" =
      some (memSwapExternOf τ "mem_swap").toNested.fSem)
    (hf_drop : svgExtFnEnv externs "guard_drop" =
      some (guardDropExternOf τ hnb "guard_drop").toNested.fSem)
    (mid1 mid2 : Nat) (x1 x2 : eraseTy (toSymbolicTy τ)) :
    let hv1 := toDataVal (toSymbolicTy τ) x1;
    let hv2 := toDataVal (toSymbolicTy τ) x2;
    ⊢@{IProp GF}
      mutex3Model mid1 (1 : _root_.Iris.Qp).half (hv1, 0) -∗
      mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half false -∗
      mutex3Model mid2 (1 : _root_.Iris.Qp).half (hv2, 0) -∗
      mutex3LockFlag mid2 (1 : _root_.Iris.Qp).half false -∗
      wpWith MSpec ⊤ iprop(False)
        (svgSynthFnSem τ externs [.adt "Mutex" (.nat mid1), .adt "Mutex" (.nat mid2)])
        (fun r => Sum.casesOn r (fun r => iprop(
          ⌜r.1 = .lit .unit⌝ ∗
          mutex3Model mid1 (1 : _root_.Iris.Qp).half (hv2, 0) ∗
          mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half false ∗
          mutex3Model mid2 (1 : _root_.Iris.Qp).half (hv1, 0) ∗
          mutex3LockFlag mid2 (1 : _root_.Iris.Qp).half false))
          (fun _ => iprop(False))) := by
  intro hv1 hv2
  iintro Hmod1 Hlf1 Hmod2 Hlf2
  rw [svgSynthFnSem_eq τ hnb ht_hb ht_cr externs hsvg_lock hsvg_deref hsvg_swap hsvg_drop
    hf_lock hf_deref hf_swap hf_drop]
  -- 1. `mutex_lock(m1)`
  rw [wpWith_bind_eq, wpWith_later]; imodintro; inext
  iapply (wp_mutex3Lock_fSem hm τ hnb mid1 x1 "mutex_lock") $$ Hmod1 Hlf1
  iintro %mg1 Hmg1 Htok1 Hlf1'
  -- 2. `mutex_lock(m2)`
  rw [wpWith_bind_eq, wpWith_later]; imodintro; inext
  iapply (wp_mutex3Lock_fSem hm τ hnb mid2 x2 "mutex_lock") $$ Hmod2 Hlf2
  iintro %mg2 Hmg2 Htok2 Hlf2'
  -- 3. `guard_deref_mut(&mut g1)`
  rw [wpWith_bind_eq, wpWith_later]; imodintro; inext
  iapply (wp_guardDerefMut_fSem hm τ hnb ht_hb ht_cr hwrap mid1 mg1 x1) $$ Hmg1
  iintro %b_d1_m1 %b_d1_p0 %b_d1_m0 Hb_d1_m1 Hb_d1_p0 Hb_d1_m0
  -- 4. `guard_deref_mut(&mut g2)`
  rw [wpWith_bind_eq, wpWith_later]; imodintro; inext
  iapply (wp_guardDerefMut_fSem hm τ hnb ht_hb ht_cr hwrap mid2 mg2 x2) $$ Hmg2
  iintro %b_d2_m1 %b_d2_p0 %b_d2_m0 Hb_d2_m1 Hb_d2_p0 Hb_d2_m0
  -- 5. `mem_swap(p1, p2)` + backward closures
  rw [wpWith_bind_eq, wpWith_later]; imodintro; inext
  have hswap_eq :
      (memSwapExternOf (Eff := SpecE) τ "mem_swap").toNested.fSem [hv1, hv2] =
        ITree.ret (.inl (.lit .unit, [fun _ => ITree.ret [hv2], fun _ => ITree.ret [hv1]])) := rfl
  rw [hswap_eq, wpWith_ret]; imodintro
  dsimp only []
  rw [ITree.bind_ret, ITree.bind_ret]
  dsimp only [List.getElem?_cons_zero, Option.getD_some]
  -- 6. Close `b_d1_m1 [hv2]`
  rw [wpWith_bind_eq]
  iapply Hb_d1_m1
  iintro Hmg1'
  -- 7. Close `b_d2_m1 [hv1]`
  rw [wpWith_bind_eq]
  iapply Hb_d2_m1
  iintro Hmg2'
  -- 8. `guard_drop(g1')`
  dsimp only [List.getElem?_cons_zero, Option.getD_some]
  rw [wpWith_bind_eq, wpWith_later]; imodintro; inext
  iapply (wp_guardDrop_fSem hm τ hnb mid1 mg1 x2 "guard_drop") $$ Hmg1' Htok1 Hlf1'
  iintro Hmod1' Hlf1''
  -- 9. `guard_drop(g2')`
  rw [wpWith_bind_eq, wpWith_later]; imodintro; inext
  iapply (wp_guardDrop_fSem hm τ hnb mid2 mg2 x1 "guard_drop") $$ Hmg2' Htok2 Hlf2'
  iintro Hmod2' Hlf2''
  -- 10. Close remaining pipe/zero backward closures
  rw [wpWith_bind_eq]
  iapply Hb_d1_p0
  rw [wpWith_bind_eq]
  iapply Hb_d1_m0
  rw [wpWith_bind_eq]
  iapply Hb_d2_p0
  rw [wpWith_bind_eq]
  iapply Hb_d2_m0
  rw [wpWith_ret]; imodintro
  isplitl []; · ipureintro; rfl
  isplitl [Hmod1']; · iexact Hmod1'
  isplitl [Hlf1'']; · iexact Hlf1''
  isplitl [Hmod2']; · iexact Hmod2'
  iexact Hlf2''

private theorem svg_wp_mgCell_spec
    (lp : LinkedProgNested SpecE)
    [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MgCellS]
    (γt : LLBC.ThreadId)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false) (ht_cr : ∀ ρ, τ.containsRegion ρ = false)
    (hwrap : ∀ (x : eraseTy (toSymbolicTy τ))
        (b₁ : EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)])
        (bp bm : EraseBackClosure SpecE [] []),
        LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub
          (cast (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr "guard_deref_mut").symm
            (x, (b₁, (bp, bm)))) =
          (LLBCSharp.toDataVal (toSymbolicTy τ) x,
            [LLBCSharp.wrapBackClosure [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)] b₁,
             LLBCSharp.wrapBackClosure [] [] bp,
             LLBCSharp.wrapBackClosure [] [] bm]))
    (externs : List (ExternFunNested SpecE))
    (hsvg_lock : (svgBaseProg externs).findFun? "mutex_lock" =
      some (mutexLockSigOf τ "mutex_lock").toSymbolicStub)
    (hsvg_deref : (svgBaseProg externs).findFun? "guard_deref_mut" =
      some (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub)
    (hsvg_swap : (svgBaseProg externs).findFun? "mem_swap" =
      some (memSwapSigOf τ "mem_swap").toSymbolicStub)
    (hsvg_drop : (svgBaseProg externs).findFun? "guard_drop" =
      some (guardDropSigOf τ "guard_drop").toSymbolicStub)
    (hf_lock : svgExtFnEnv externs "mutex_lock" =
      some (mutex3LockExternOf τ hnb "mutex_lock").toNested.fSem)
    (hf_deref : svgExtFnEnv externs "guard_deref_mut" =
      some (guardDerefMutExternOf τ hnb "guard_deref_mut" ht_hb ht_cr).fSem)
    (hf_swap : svgExtFnEnv externs "mem_swap" =
      some (memSwapExternOf τ "mem_swap").toNested.fSem)
    (hf_drop : svgExtFnEnv externs "guard_drop" =
      some (guardDropExternOf τ hnb "guard_drop").toNested.fSem)
    (mid1 mid2 : Nat) (x1 x2 : eraseTy (toSymbolicTy τ)) :
    let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
      ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
    let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
    let instC : CellGpreS MgCellS := (Classical.choice hMC).2
    let hv1 := toDataVal (toSymbolicTy τ) x1;
    let hv2 := toDataVal (toSymbolicTy τ) x2;
    ⊢@{IProp MgCellS}
      mutex3Model mid1 (1 : _root_.Iris.Qp).half (hv1, 0) -∗
      mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half false -∗
      mutex3Model mid2 (1 : _root_.Iris.Qp).half (hv2, 0) -∗
      mutex3LockFlag mid2 (1 : _root_.Iris.Qp).half false -∗
      wpWith (@mgCellMagicSpecs .hasLC MgCellS
        (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
        ⊤ iprop(False)
        (svgSynthFnSem τ externs [.adt "Mutex" (.nat mid1), .adt "Mutex" (.nat mid2)])
        (fun r => Sum.casesOn r (fun r => iprop(
          ⌜r.1 = .lit .unit⌝ ∗
          mutex3Model mid1 (1 : _root_.Iris.Qp).half (hv2, 0) ∗
          mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half false ∗
          mutex3Model mid2 (1 : _root_.Iris.Qp).half (hv1, 0) ∗
          mutex3LockFlag mid2 (1 : _root_.Iris.Qp).half false))
          (fun _ => iprop(False))) := by
  let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
    ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
  letI : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  letI : CellGpreS MgCellS := (Classical.choice hMC).2
  letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS lp
  exact svg_wp_spec (mgCellMagicSpecs_mutexGuardMagicSpecsIn γt) τ hnb ht_hb ht_cr hwrap
    externs hsvg_lock hsvg_deref hsvg_swap hsvg_drop hf_lock hf_deref hf_swap hf_drop
    mid1 mid2 x1 x2

end Helpers

/-! ## Section 1: `swap_via_guards<'0, Int>` Adequacy -/

noncomputable def f_sem_svg_int : LLBCSharp.FnSem SpecE :=
  svgSynthFnSem .int (swapViaGuardsExternsOf .int rfl)

theorem swap_via_guards_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_via_guards_int" [])
      (initPLProgRtState (mainSwapViaGuardsIntLP f_sem_svg_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 10)]) := by
  refine mainSwapViaGuardsInt_adequate f_sem_svg_int ?_ ?_
  · refine svg_borrowChecksSafeNested .int validTySubst_swapViaGuards_int rfl rfl (fun _ => rfl)
      (swapViaGuardsExternsOf .int rfl) _ _ rfl rfl rfl rfl ?_ ?_
    · intro fn hfn
      have hmem : ∀ f ∈ (substGFunDecl (fun _ => .int) swapViaGuardsGenDecl).toSymbolicFunDecl.body.calledFuns,
          f = "mutex_lock" ∨ f = "guard_deref_mut" ∨ f = "mem_swap" ∨ f = "guard_drop" := by decide
      rcases hmem fn hfn with rfl | rfl | rfl | rfl <;> rfl
    · intro fn hfn
      have hmem : ∀ f ∈ (substGFunDecl (fun _ => .int) swapViaGuardsGenDecl).toSymbolicFunDecl.body.calledFuns,
          f = "mutex_lock" ∨ f = "guard_deref_mut" ∨ f = "mem_swap" ∨ f = "guard_drop" := by decide
      rcases hmem fn hfn with rfl | rfl | rfl | rfl <;> rfl
  · intro _ _ _ _ _ γt mid1 mid2 v1 v2
    exact svg_wp_mgCell_spec (mainSwapViaGuardsIntLP f_sem_svg_int) γt .int rfl rfl (fun _ => rfl)
      (fun _ _ _ _ => rfl) (swapViaGuardsExternsOf .int rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl mid1 mid2 v1 v2

/-! ## Section 2: `swap_via_guards<'0, Cell<Int>>` Adequacy -/

noncomputable def f_sem_svg_cell : LLBCSharp.FnSem SpecE :=
  svgSynthFnSem (.adt (cellSpec .int)) swapViaGuardsCellExterns

theorem swap_via_guards_cell_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_via_guards_cell" [])
      (initPLProgRtState (mainSwapViaGuardsCellLP f_sem_svg_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 10)]) := by
  refine mainSwapViaGuardsCell_adequate f_sem_svg_cell ?_ ?_
  · refine svg_borrowChecksSafeNested (.adt (cellSpec .int)) validTySubst_swapViaGuards_cellInt
      rfl rfl (fun _ => rfl) swapViaGuardsCellExterns _ _ rfl rfl rfl rfl ?_ ?_
    · intro fn hfn
      have hmem : ∀ f ∈ (substGFunDecl (fun _ => .adt (cellSpec .int)) swapViaGuardsGenDecl).toSymbolicFunDecl.body.calledFuns,
          f = "mutex_lock" ∨ f = "guard_deref_mut" ∨ f = "mem_swap" ∨ f = "guard_drop" := by decide
      rcases hmem fn hfn with rfl | rfl | rfl | rfl <;> rfl
    · intro fn hfn
      have hmem : ∀ f ∈ (substGFunDecl (fun _ => .adt (cellSpec .int)) swapViaGuardsGenDecl).toSymbolicFunDecl.body.calledFuns,
          f = "mutex_lock" ∨ f = "guard_deref_mut" ∨ f = "mem_swap" ∨ f = "guard_drop" := by decide
      rcases hmem fn hfn with rfl | rfl | rfl | rfl <;> rfl
  · intro _ _ _ _ _ γt mid1 mid2 cid1 cid2
    exact svg_wp_mgCell_spec (mainSwapViaGuardsCellLP f_sem_svg_cell) γt
      (.adt (cellSpec .int)) rfl rfl (fun _ => rfl)
      (fun _ _ _ _ => rfl) swapViaGuardsCellExterns
      rfl rfl rfl rfl rfl rfl rfl rfl mid1 mid2 cid1 cid2

/-! ## Section 3: `swap_via_guards<'0, Mutex<Int>>` Adequacy -/

noncomputable def f_sem_svg_mutex : LLBCSharp.FnSem SpecE :=
  svgSynthFnSem (.adt (mutexSpec .int)) swapViaGuardsMutexExterns

theorem swap_via_guards_mutex_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_via_guards_mutex" [])
      (initPLProgRtState (mainSwapViaGuardsMutexLP f_sem_svg_mutex).toPLProg)
      (fun v _ => v = .val [.lit (.int 10)]) := by
  refine mainSwapViaGuardsMutex_adequate f_sem_svg_mutex ?_ ?_
  · refine svg_borrowChecksSafeNested (.adt (mutexSpec .int)) validTySubst_swapViaGuards_mutexInt
      rfl rfl (fun _ => rfl) swapViaGuardsMutexExterns _ _ rfl rfl rfl rfl ?_ ?_
    · intro fn hfn
      have hmem : ∀ f ∈ (substGFunDecl (fun _ => .adt (mutexSpec .int)) swapViaGuardsGenDecl).toSymbolicFunDecl.body.calledFuns,
          f = "mutex_lock" ∨ f = "guard_deref_mut" ∨ f = "mem_swap" ∨ f = "guard_drop" := by decide
      rcases hmem fn hfn with rfl | rfl | rfl | rfl <;> rfl
    · intro fn hfn
      have hmem : ∀ f ∈ (substGFunDecl (fun _ => .adt (mutexSpec .int)) swapViaGuardsGenDecl).toSymbolicFunDecl.body.calledFuns,
          f = "mutex_lock" ∨ f = "guard_deref_mut" ∨ f = "mem_swap" ∨ f = "guard_drop" := by decide
      rcases hmem fn hfn with rfl | rfl | rfl | rfl <;> rfl
  · intro _ _ _ _ _ γt mid1 mid2 in1 in2
    exact svg_wp_mgCell_spec (mainSwapViaGuardsMutexLP f_sem_svg_mutex) γt
      (.adt (mutexSpec .int)) rfl rfl (fun _ => rfl)
      (fun _ _ _ _ => rfl) swapViaGuardsMutexExterns
      rfl rfl rfl rfl rfl rfl rfl rfl mid1 mid2 in1 in2

end LeanDev.LLBC.GenericSafe
