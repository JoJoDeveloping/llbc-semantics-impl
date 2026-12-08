import LeanDev.Examples.Lib.RefMutSound

/-!
# `RefMut<'a, T>` (`hForget` unconditional) Clients & End-to-End `PL` Adequacy (`UnsafeRefMut`)

Thin client module importing the reusable 3-state `RefCell<T>` / `RefMut<'a, T>` stack from
`LeanDev.Examples.Lib.RefMutSound` (`RefCell<T>` `Unborrowed` / `MutBorrowed` / `LeakedMut`,
unconditional `hForget`) and verifying two flagship zero-callback clients:
1. `main_refmut` (`refmut_client_adequate`): explicit `refmut_drop` + two `refmut_deref_mut`
   mutations + `refcell_into_inner` (`assert!(fin == 42)`).
2. `forget_refmut_main` (`forget_refmut_adequate`): `refmut_deref_mut` mutation (`+32 → 42`)
   + forgetting `rm` without `refmut_drop` + `refcell_into_inner(rc)` (`assert!(fin == 42)`).
-/

namespace LeanDev.LLBC.UnsafeRefMut

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.LLBC.RefMutLib
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 4: Flagship Clients & End-to-End `PL` `.NotStuck` Adequacy -/

section Clients1And2

def refMutExternFuns : List (ExternFunNested SpecE) :=
  [ (refcell3NewExternOf .int).toNested,
    (refcell3IntoInnerExternOf .int).toNested,
    (refcell3BorrowMutExternOf .int rfl).toNested,
    refmutDerefMutExternOf .int rfl,
    (refmutDropExternOf .int rfl).toNested ]

theorem refMutExternFuns_wf : ∀ ef ∈ refMutExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [refMutExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl
  · exact ExternFun.toNested_wellFormed (refcell3New_wellFormed .int) (by decide)
  · exact ExternFun.toNested_wellFormed (refcell3IntoInner_wellFormed .int) (by decide)
  · exact ExternFun.toNested_wellFormed (refcell3BorrowMut_wellFormed .int rfl) (by decide)
  · exact refmutDerefMut_wellFormed .int rfl
  · exact ExternFun.toNested_wellFormed (refmutDrop_wellFormed .int rfl) (by decide)

noncomputable def refMutExternFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv (refMutExternFuns.map fun ef => (ef.sig.name, ef.fSem)) fun _ => none

/-! ### Client 1: `main_refmut` (`refcell_borrow_mut`, `refmut_deref_mut` × 2, `refmut_drop`, `refcell_into_inner`) -/

def RM_RC  : TypedVar := Var.of "rc" (.adt (refCellSpec .int))
def RM_R1  : TypedVar := Var.of "r1" (.ref 0 (.adt (refCellSpec .int)))
def RM_G1  : TypedVar := Var.of "g1" (.adt (refMutSpec 0 .int))
def RM_GM1 : TypedVar := Var.of "gm1" (.refMut 1 (.adt (refMutSpec 0 .int)))
def RM_P1  : TypedVar := Var.of "p1" (.refMut 1 .int)
def RM_U1  : TypedVar := Var.of "u1" .unit
def RM_R2  : TypedVar := Var.of "r2" (.ref 0 (.adt (refCellSpec .int)))
def RM_G2  : TypedVar := Var.of "g2" (.adt (refMutSpec 0 .int))
def RM_GM2 : TypedVar := Var.of "gm2" (.refMut 1 (.adt (refMutSpec 0 .int)))
def RM_P2  : TypedVar := Var.of "p2" (.refMut 1 .int)
def RM_U2  : TypedVar := Var.of "u2" .unit
def RM_FIN : TypedVar := Var.of "fin" .int
def RM_C   : TypedVar := Var.of "c" .bool
def RM_RET : TypedVar := Var.of "ret" .unit

def mainRefmutDecl : LLBC.FunDecl :=
  { name := "main_refmut"
    regions := []
    params := []
    locals := [RM_RC.decl, RM_R1.decl, RM_G1.decl, RM_GM1.decl, RM_P1.decl, RM_U1.decl,
      RM_R2.decl, RM_G2.decl, RM_GM2.decl, RM_P2.decl, RM_U2.decl, RM_FIN.decl, RM_C.decl]
    retVar := RM_RET
    retTy := .unit
    body := seq [
      call RM_RC "refcell_new" [i 10],
      RM_R1.assign_to (RM_RC.borrowed Shr),
      call RM_G1 "refcell_borrow_mut" [RM_R1.moved],
      RM_GM1.assign_to (RM_G1.borrowed Mut),
      call RM_P1 "refmut_deref_mut" [RM_GM1.moved],
      (RM_P1.toPlace.deref).assign_to (RM_P1.toPlace.deref.copied.add (i 5)),
      call RM_U1 "refmut_drop" [RM_G1.moved],
      RM_R2.assign_to (RM_RC.borrowed Shr),
      call RM_G2 "refcell_borrow_mut" [RM_R2.moved],
      RM_GM2.assign_to (RM_G2.borrowed Mut),
      call RM_P2 "refmut_deref_mut" [RM_GM2.moved],
      (RM_P2.toPlace.deref).assign_to (RM_P2.toPlace.deref.copied.add (i 27)),
      call RM_U2 "refmut_drop" [RM_G2.moved],
      call RM_FIN "refcell_into_inner" [RM_RC.moved],
      RM_C.assign_to (RM_FIN.copied.eq (i 42)),
      assert_ RM_C.copied,
      RM_RET.assign_to u,
      ret
    ] }

/-! ### Safe `core::mem::forget` Helper (`forget_refmut`) & Client 2 (`forget_refmut_main`) -/

def forgetRefmutHelperDecl : LLBC.FunDecl :=
  { name := "forget_refmut"
    regions := [0]
    params := [("g", .adt (refMutSpec 0 .int))]
    locals := []
    retVar := RM_RET
    retTy := .unit
    body := seq [RM_RET.assign_to u, ret] }

def forgetRefmutDecl : LLBC.FunDecl :=
  { name := "forget_refmut_main"
    regions := []
    params := []
    locals := [RM_RC.decl, RM_R1.decl, RM_G1.decl, RM_GM1.decl, RM_P1.decl, RM_U1.decl, RM_FIN.decl, RM_C.decl]
    retVar := RM_RET
    retTy := .unit
    body := seq [
      call RM_RC "refcell_new" [i 10],
      RM_R1.assign_to (RM_RC.borrowed Shr),
      call RM_G1 "refcell_borrow_mut" [RM_R1.moved],
      RM_GM1.assign_to (RM_G1.borrowed Mut),
      call RM_P1 "refmut_deref_mut" [RM_GM1.moved],
      (RM_P1.toPlace.deref).assign_to (RM_P1.toPlace.deref.copied.add (i 32)),
      call RM_U1 "forget_refmut" [RM_G1.moved],
      call RM_FIN "refcell_into_inner" [RM_RC.moved],
      RM_C.assign_to (RM_FIN.copied.eq (i 42)),
      assert_ RM_C.copied,
      RM_RET.assign_to u,
      ret
    ] }

def refMutSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [forgetRefmutHelperDecl, mainRefmutDecl, forgetRefmutDecl] ++
    refMutExternFuns.map (·.sig.toSymbolicStub)

#compile_llbc (eff := SpecE)
  (fnEnv := refMutExternFnEnv)
  refMutSymProg
  (LLBCSharp.toSymbolicFunDecl forgetRefmutHelperDecl)

noncomputable def refMutMainFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("forget_refmut",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetRefmutHelperDecl) forget_refmut) ]
    refMutExternFnEnv

#compile_llbc (eff := SpecE)
  (fnEnv := refMutMainFnEnv)
  refMutSymProg
  (LLBCSharp.toSymbolicFunDecl mainRefmutDecl)

#compile_llbc (eff := SpecE)
  (fnEnv := refMutMainFnEnv)
  refMutSymProg
  (LLBCSharp.toSymbolicFunDecl forgetRefmutDecl)

noncomputable def refMutLinkedProg : LinkedProgNested SpecE :=
  { externFuns := refMutExternFuns
    safeFuns := [forgetRefmutHelperDecl, mainRefmutDecl, forgetRefmutDecl].map LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("forget_refmut",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetRefmutHelperDecl) forget_refmut),
        ("main_refmut",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRefmutDecl) main_refmut),
        ("forget_refmut_main",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetRefmutDecl) forget_refmut_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => refMutAdtEnvOrEmpty
    adtEnv_wf := fun {_ _ _} => refMutAdtEnvOrEmpty_wf }

theorem forget_refmut_borrowChecksSem :
    LLBCSharp.BorrowChecksSem refMutLinkedProg.toSymbolicProg refMutLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl forgetRefmutHelperDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetRefmutHelperDecl) forget_refmut) := by
  prove_borrow_checks forget_refmut_borrow_checks

theorem main_refmut_borrowChecksSem :
    LLBCSharp.BorrowChecksSem refMutLinkedProg.toSymbolicProg refMutLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainRefmutDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRefmutDecl) main_refmut) := by
  prove_borrow_checks main_refmut_borrow_checks

theorem forget_refmut_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem refMutLinkedProg.toSymbolicProg refMutLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl forgetRefmutDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetRefmutDecl) forget_refmut_main) := by
  prove_borrow_checks forget_refmut_main_borrow_checks

private theorem wp_refcell3_mut_enter_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid : Nat) (hv : LLBCSharp.DataVal)
    (hty : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (E : CoPset) (Φ_panic : IProp GF)
    (Ψ : Option (LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ))) → IProp GF) :
    ⊢@{IProp GF}
      (refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      (∀ z : Option (LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ))),
        ⌜∃ r, z = some r ∧ LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv⌝ -∗
        |={E}=> Ψ z) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refcell3" "mut_enter" [.adt "RefCell" (.nat rcid)]
          (.optData (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))) Ψ) := by
  iintro Hmod Hcont
  rw [MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inl rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refCell3MagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod]
  · isplitl []; · ipureintro; exact hty
    · iexact Hmod
  · iintro %opt_z Hopt
    cases opt_z with
    | none => iexfalso; iexact Hopt
    | some z =>
      irevert Hopt
      iintro %hz_eq
      iapply Hcont
      ipureintro
      exact ⟨z, rfl, hz_eq⟩

private theorem wp_refmut_new_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid : Nat) (hv : LLBCSharp.DataVal)
    (E : CoPset) (Φ_panic : IProp GF) (Ψ : (Nat × Nat) → IProp GF) :
    ⊢@{IProp GF}
      ((∀ p : Nat × Nat,
        ⌜p.1 = rcid⌝ -∗
        refMutModel p.2 (1 : _root_.Iris.Qp).half hv -∗
        refMutGuardCinvTok τ γt rcid p.2 -∗ |={E}=> Ψ p) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refmut" "new" [.adt "RefCell" (.nat rcid), hv]
          (.data (.adt "RefMut" (.prod .nat .nat))) (some (1, .bot τ))) Ψ) := by
  iintro Hcont
  rw [MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inr rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refMutMagicSpec]
  imodintro
  iexists ()
  isplitl []; · ipureintro; trivial
  · iintro %p ⟨%hp1, Hrm_mod, Htok⟩
    ispecialize Hcont $$ %p
    iapply Hcont $$ [] Hrm_mod Htok
    ipureintro; exact hp1

private theorem wp_refmut_mut_enter_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid rmid : Nat) (hv : LLBCSharp.DataVal)
    (E : CoPset) (Φ_panic : IProp GF)
    (Ψ : LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ)) → IProp GF) :
    ⊢@{IProp GF}
      (refMutModel rmid (1 : _root_.Iris.Qp).half hv -∗
      (∀ z : LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ)),
        ⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝ -∗ |={E}=> Ψ z) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refmut" "mut_enter"
          [.adt "RefMut" (.prod (.nat rcid) (.nat rmid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))) Ψ) := by
  iintro Hmod Hcont
  rw [MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inr rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refMutMagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod]; · iexact Hmod
  iexact Hcont

private theorem wp_refmut_mut_exit_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (rcid rmid : Nat) (hv_new : LLBCSharp.DataVal)
    (E : CoPset) (Φ_panic : IProp GF) (Ψ : Unit → IProp GF) :
    ⊢@{IProp GF}
      ((refMutModel rmid (1 : _root_.Iris.Qp).half hv_new -∗ |={E}=> Ψ ()) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refmut" "mut_exit"
          [.adt "RefMut" (.prod (.nat rcid) (.nat rmid)), hv_new] (.data .unit) none) Ψ) := by
  iintro Hcont
  rw [MagicSpecs.wpWith_specE_call (extra := none)]
  iapply (hm _ _ _ (.inr rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refMutMagicSpec]
  imodintro
  iexists ()
  isplitl []; · ipureintro; trivial
  · iintro %_ Hmod_new
    iapply Hcont $$ Hmod_new

private theorem wp_refmut_drop_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid rmid : Nat) (hv : LLBCSharp.DataVal)
    (E : CoPset) (Φ_panic : IProp GF)
    (Ψ : LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ)) → IProp GF) :
    ⊢@{IProp GF}
      (refMutModel rmid (1 : _root_.Iris.Qp).half hv -∗
      refMutGuardCinvTok τ γt rcid rmid -∗
      (∀ z : LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ)),
        ⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝ -∗ |={E}=> Ψ z) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refmut" "drop" [.adt "RefMut" (.prod (.nat rcid) (.nat rmid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))) Ψ) := by
  iintro Hmod Htok Hcont
  rw [MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inr rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refMutMagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod Htok]; · iframe Hmod Htok
  iexact Hcont

private theorem wp_refcell3_mut_exit_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid : Nat) (hv_new : LLBCSharp.DataVal)
    (hty : LLBCSharp.DataValHasTy hv_new (eraseTyData (toSymbolicTy τ)))
    (E : CoPset) (Φ_panic : IProp GF) (Ψ : Unit → IProp GF) :
    ⊢@{IProp GF}
      ((refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_new, 0) -∗ |={E}=> Ψ ()) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refcell3" "mut_exit" [.adt "RefCell" (.nat rcid), hv_new]
          (.data .unit) (some (1, .bot τ))) Ψ) := by
  iintro Hcont
  rw [MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inl rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refCell3MagicSpec]
  imodintro
  iexists ()
  isplitl []; · ipureintro; exact hty
  · iintro %_ Hrc_mod
    iapply Hcont $$ Hrc_mod

private theorem wp_refcell3_into_inner_idle_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid : Nat) (hv : LLBCSharp.DataVal)
    (hty : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (E : CoPset) (Φ_panic : IProp GF)
    (Ψ : LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ)) → IProp GF) :
    ⊢@{IProp GF}
      (refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      (∀ y : LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ)),
        ⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) y = hv⌝ -∗ |={E}=> Ψ y) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refcell3" "into_inner" [.adt "RefCell" (.nat rcid)]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))) Ψ) := by
  iintro Hmod Hcont
  rw [MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inl rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refCell3MagicSpec]
  imodintro
  iexists (.inl hv)
  isplitl [Hmod]
  · dsimp only
    isplitl []; · ipureintro; exact hty
    · iexact Hmod
  · iexact Hcont

private theorem wp_refcell3_into_inner_leaked_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid rmid : Nat) (hv : LLBCSharp.DataVal)
    (hty : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (E : CoPset) (Φ_panic : IProp GF)
    (Ψ : LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ)) → IProp GF) :
    ⊢@{IProp GF}
      (refMutModel rmid (1 : _root_.Iris.Qp).half hv -∗
      refMutGuardCinvTok τ γt rcid rmid -∗
      (∀ y : LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ)),
        ⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) y = hv⌝ -∗ |={E}=> Ψ y) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refcell3" "into_inner" [.adt "RefCell" (.nat rcid)]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))) Ψ) := by
  iintro Hmod Htok Hcont
  rw [MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inl rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refCell3MagicSpec]
  imodintro
  iexists (.inr (rmid, hv))
  isplitl [Hmod Htok]
  · dsimp only
    isplitl []; · ipureintro; exact hty
    · iframe Hmod Htok
  · iexact Hcont

private theorem wp_main_refmut {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    (γt : LLBC.ThreadId) :
    ⊢@{IProp GF} ITree.Iris.wp (refMutAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
      (main_refmut ()) (fun r => iprop(⌜r = ()⌝)) := by
  let hm := refMutMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  unfold ITree.Iris.wp
  dsimp only [main_refmut]
  -- 1. `refcell_new(10)`
  itree_steps
  wp_bind
  wp_apply (wp_refcell3_new_core hm .int (10 : Int))
  iintro %rcid Hmod10
  itree_steps
  -- 2. `refcell_borrow_mut` #1 (`mut_enter` + `refmut.new`)
  wp_bind
  wp_apply (wp_refcell3_mut_enter_step hm .int rcid (toDataVal (toSymbolicTy .int) (10 : Int))
    (toDataVal_hasTy _ _)) $$ Hmod10
  iintro %opt1 ⟨%z1, %hopt1, %hz1⟩
  subst hopt1
  dsimp only [Option.rec]
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hz1
  injection hz1 with hz1'; injection hz1' with hz1''; subst hz1''
  wp_bind
  wp_apply (wp_refmut_new_step hm .int rcid _)
  iintro %p1 %hp1 Hrm1 Htok1
  rcases p1 with ⟨rcid1, rmid1⟩
  dsimp only at hp1; subst hp1
  itree_steps
  -- 3. `refmut_deref_mut` #1 (`10 + 5 = 15`)
  wp_bind
  wp_apply (wp_refmut_mut_enter_step hm .int rcid1 rmid1 _) $$ Hrm1
  iintro %v1 %hv1
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hv1
  injection hv1 with hv1'; injection hv1' with hv1''; subst hv1''
  wp_bind
  wp_apply (wp_refmut_mut_exit_step hm rcid1 rmid1 _)
  iintro Hrm1'
  itree_steps
  -- 4. `refmut_drop` #1
  wp_bind
  wp_apply (wp_refmut_drop_step hm .int rcid1 rmid1 _) $$ Hrm1' Htok1
  iintro %d1 %hd1
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hd1
  injection hd1 with hd1'; injection hd1' with hd1''; subst hd1''
  wp_bind
  wp_apply (wp_refcell3_mut_exit_step hm .int rcid1 (toDataVal (toSymbolicTy .int) (15 : Int))
    (toDataVal_hasTy _ _))
  iintro Hmod15
  itree_steps
  -- 5. `refcell_borrow_mut` #2
  wp_bind
  wp_apply (wp_refcell3_mut_enter_step hm .int rcid1 (toDataVal (toSymbolicTy .int) (15 : Int))
    (toDataVal_hasTy _ _)) $$ Hmod15
  iintro %opt2 ⟨%z2, %hopt2, %hz2⟩
  subst hopt2
  dsimp only [Option.rec]
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hz2
  injection hz2 with hz2'; injection hz2' with hz2''; subst hz2''
  wp_bind
  wp_apply (wp_refmut_new_step hm .int rcid1 _)
  iintro %p2 %hp2 Hrm2 Htok2
  rcases p2 with ⟨rcid2, rmid2⟩
  dsimp only at hp2; subst hp2
  itree_steps
  -- 6. `refmut_deref_mut` #2 (`15 + 27 = 42`)
  wp_bind
  wp_apply (wp_refmut_mut_enter_step hm .int rcid2 rmid2 _) $$ Hrm2
  iintro %v2 %hv2
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hv2
  injection hv2 with hv2'; injection hv2' with hv2''; subst hv2''
  wp_bind
  wp_apply (wp_refmut_mut_exit_step hm rcid2 rmid2 _)
  iintro Hrm2'
  itree_steps
  -- 7. `refmut_drop` #2
  wp_bind
  wp_apply (wp_refmut_drop_step hm .int rcid2 rmid2 _) $$ Hrm2' Htok2
  iintro %d2 %hd2
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hd2
  injection hd2 with hd2'; injection hd2' with hd2''; subst hd2''
  wp_bind
  wp_apply (wp_refcell3_mut_exit_step hm .int rcid2 (toDataVal (toSymbolicTy .int) (42 : Int))
    (toDataVal_hasTy _ _))
  iintro Hmod42
  itree_steps
  -- 8. `refcell_into_inner` (`Unborrowed`, `assert == 42`)
  wp_bind
  wp_apply (wp_refcell3_into_inner_idle_step hm .int rcid2
    (toDataVal (toSymbolicTy .int) (42 : Int)) (toDataVal_hasTy _ _)) $$ Hmod42
  iintro %z_fin %hz_fin
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hz_fin
  injection hz_fin with hz_lit; injection hz_lit with hz_val
  subst hz_val
  itree_steps
  itrivial

private theorem wp_forget_refmut_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    (γt : LLBC.ThreadId) :
    ⊢@{IProp GF} ITree.Iris.wp (refMutAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
      (forget_refmut_main ()) (fun r => iprop(⌜r = ()⌝)) := by
  let hm := refMutMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  unfold ITree.Iris.wp
  dsimp only [forget_refmut_main]
  -- 1. `refcell_new(10)`
  itree_steps
  wp_bind
  wp_apply (wp_refcell3_new_core hm .int (10 : Int))
  iintro %rcid Hmod10
  itree_steps
  -- 2. `refcell_borrow_mut`
  wp_bind
  wp_apply (wp_refcell3_mut_enter_step hm .int rcid (toDataVal (toSymbolicTy .int) (10 : Int))
    (toDataVal_hasTy _ _)) $$ Hmod10
  iintro %opt1 ⟨%z1, %hopt1, %hz1⟩
  subst hopt1
  dsimp only [Option.rec]
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hz1
  injection hz1 with hz1'; injection hz1' with hz1''; subst hz1''
  wp_bind
  wp_apply (wp_refmut_new_step hm .int rcid _)
  iintro %p1 %hp1 Hrm1 Htok1
  rcases p1 with ⟨rcid1, rmid1⟩
  dsimp only at hp1; subst hp1
  itree_steps
  -- 3. `refmut_deref_mut` (`10 + 32 = 42`), then `forget_refmut` (`ToAbs` without `refmut_drop`)!
  wp_bind
  wp_apply (wp_refmut_mut_enter_step hm .int rcid1 rmid1 _) $$ Hrm1
  iintro %v1 %hv1
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hv1
  injection hv1 with hv1'; injection hv1' with hv1''; subst hv1''
  wp_bind
  wp_apply (wp_refmut_mut_exit_step hm rcid1 rmid1 _)
  iintro Hrm1'
  itree_steps
  -- 4. `refcell_into_inner` on `LeakedMut` `RefCell` (`assert == 42`)
  wp_bind
  wp_apply (wp_refcell3_into_inner_leaked_step hm .int rcid1 rmid1 _
    (by dsimp only [toSymbolicTy, dataToEraseTy, LLBCSharp.toDataValD, LLBCSharp.eraseTyData]
        exact toDataVal_hasTy .int _)) $$ Hrm1' Htok1
  iintro %z_fin %hz_fin
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData,
    dataToEraseTy] at hz_fin
  injection hz_fin with hz_lit; injection hz_lit with hz_val
  subst hz_val
  dsimp only [toSymbolicTy, dataToEraseTy]
  itree_steps
  itrivial
  try itrivial

private theorem refMutLinkedProg_externs_sound :
    let hRM : Nonempty (RefMutGpreS RefMutS) := ⟨instRefMutGpreS_RefMutS⟩
    let instRM : RefMutGpreS RefMutS := Classical.choice hRM
    ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC RefMutS] (ef : ExternFunNested SpecE),
      ef ∈ refMutLinkedProg.externFuns →
      let _ : LLBC.Iris.LLBCGS .hasLC RefMutS := lpNestedGS refMutLinkedProg
      ExternFnBodySoundNested .NotStuck (GF := RefMutS)
        (fun γt => @refMutAllMagicSpecs .hasLC RefMutS
          (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt)
        refMutLinkedProg ef := by
  intro hRM instRM instBase ef hef
  letI : RefMutGpreS RefMutS := instRM
  letI : LLBC.Iris.LLBCGS .hasLC RefMutS := lpNestedGS refMutLinkedProg
  have hadt : HasRefMutAdtEnv (hlc := .hasLC) (GF := RefMutS) refMutLinkedProg.adtEnv :=
    refMutAdtEnvOrEmpty_hasRefMutAdtEnv hRM
  have hm := hasRefMutMagicSpecs_self (hlc := .hasLC) (GF := RefMutS)
  have hnodup : (refMutLinkedProg.allSigs.map (·.name)).Nodup := by decide
  extern_mem_cases
  · refine externFnBodySound_toNested_leaf_of_mem (ef := refcell3NewExternOf .int)
      (by decide) hnodup (by simp [refMutLinkedProg, refMutExternFuns]) ?_
    exact refcell3New_externFnBodySound hadt .int rfl (by rfl) hm
  · refine externFnBodySound_toNested_leaf_of_mem (ef := refcell3IntoInnerExternOf .int)
      (by decide) hnodup (by simp [refMutLinkedProg, refMutExternFuns]) ?_
    exact refcell3IntoInner_externFnBodySound hadt .int rfl (by rfl) hm
  · refine externFnBodySound_toNested_leaf_of_mem (ef := refcell3BorrowMutExternOf .int rfl)
      (by decide) hnodup (by simp [refMutLinkedProg, refMutExternFuns]) ?_
    exact refcell3BorrowMut_externFnBodySound hadt .int rfl (by rfl) hm
  · exact refmutDerefMut_externFnBodySoundNested hadt .int rfl rfl rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (ef := refmutDropExternOf .int rfl)
      (by decide) hnodup (by simp [refMutLinkedProg, refMutExternFuns]) ?_
    exact refmutDrop_externFnBodySound hadt .int rfl rfl (by rfl) hm

private theorem refMutLinkedProg_borrowChecks :
    ∀ fd ∈ refMutLinkedProg.safeFuns, ∃ f_sem, refMutLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested refMutLinkedProg.toSymbolicProg refMutLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [refMutLinkedProg, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl | rfl
  · exact ⟨_, rfl, .inl forget_refmut_borrowChecksSem⟩
  · exact ⟨_, rfl, .inl main_refmut_borrowChecksSem⟩
  · exact ⟨_, rfl, .inl forget_refmut_main_borrowChecksSem⟩

private theorem refMutLinkedProg_safeSound {hlc : HasLC}
    [LLBC.Iris.LLBCBaseGS hlc RefMutS] (instRM : RefMutGpreS RefMutS) :
    SafeFnBodySoundNestedProp .NotStuck RefMutS refMutLinkedProg
      (fun γt => @refMutAllMagicSpecs hlc RefMutS
        (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS hlc RefMutS _) instRM γt) := by
  refine safeFnBodySoundNestedProp_of_stage1b _
    (fun ef hef => refMutExternFuns_wf ef hef)
    (by decide)
    refMutLinkedProg_borrowChecks

/-- End-to-end Iris `.NotStuck` `PL` adequacy theorem for Client 1 (`main_refmut`). -/
theorem refmut_client_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_refmut" [])
      (initPLProgRtState refMutLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hRM : Nonempty (RefMutGpreS RefMutS) := ⟨instRefMutGpreS_RefMutS⟩
  let instRM : RefMutGpreS RefMutS := Classical.choice hRM
  refine pl_adequate_lit_of_linkedProgNested_wp_gen
    (GF := RefMutS) (lp := refMutLinkedProg) (sig := mainRefmutDecl.sig)
    (by decide)
    (fun ef hef => refMutExternFuns_wf ef hef)
    refMutLinkedProg_borrowChecks
    .unit (by rfl) (by rfl) (by rfl)
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRefmutDecl) main_refmut)
    (by rfl)
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC RefMutS] γt => by
      imodintro
      iexists (fun γt => @refMutAllMagicSpecs .hasLC RefMutS
        (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt)
      isplitl []
      · ipureintro
        exact ⟨refMutLinkedProg_safeSound instRM, fun ef hef => refMutLinkedProg_externs_sound ef hef⟩
      · dsimp only [LeanDev.ITree.Iris.wp]
        have hsem_eq : LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRefmutDecl) main_refmut [] =
            LeanDev.ITree.ITree.bind (main_refmut ()) (fun () => .ret (.lit .unit, [])) :=
          wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl
        rw [hsem_eq]
        rw [LeanDev.ITree.Iris.wpWith_bind_eq]
        simp only [LeanDev.ITree.Iris.wpWith_ret]
        ihave Hwp_f : LeanDev.ITree.Iris.wp
            (@refMutAllMagicSpecs .hasLC RefMutS
              (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt)
            ⊤ (main_refmut ()) (fun r => iprop(⌜r = ()⌝)) $$ []
        · iapply (@wp_main_refmut .hasLC RefMutS
            (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt)
        iapply (LeanDev.ITree.Iris.wpWith_wand (MSpecs := @refMutAllMagicSpecs .hasLC RefMutS
          (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt) (M := ⊤)) $$ [] Hwp_f
        iintro %x %hx; subst hx; imodintro; ipureintro; trivial)

/-- End-to-end Iris `.NotStuck` `PL` adequacy theorem for Client 2 (`forget_refmut_main`). -/
theorem forget_refmut_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "forget_refmut_main" [])
      (initPLProgRtState refMutLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hRM : Nonempty (RefMutGpreS RefMutS) := ⟨instRefMutGpreS_RefMutS⟩
  let instRM : RefMutGpreS RefMutS := Classical.choice hRM
  refine pl_adequate_lit_of_linkedProgNested_wp_gen
    (GF := RefMutS) (lp := refMutLinkedProg) (sig := forgetRefmutDecl.sig)
    (by decide)
    (fun ef hef => refMutExternFuns_wf ef hef)
    refMutLinkedProg_borrowChecks
    .unit (by rfl) (by rfl) (by rfl)
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetRefmutDecl) forget_refmut_main)
    (by rfl)
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC RefMutS] γt => by
      imodintro
      iexists (fun γt => @refMutAllMagicSpecs .hasLC RefMutS
        (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt)
      isplitl []
      · ipureintro
        exact ⟨refMutLinkedProg_safeSound instRM, fun ef hef => refMutLinkedProg_externs_sound ef hef⟩
      · dsimp only [LeanDev.ITree.Iris.wp]
        have hsem_eq : LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetRefmutDecl) forget_refmut_main [] =
            LeanDev.ITree.ITree.bind (forget_refmut_main ()) (fun () => .ret (.lit .unit, [])) :=
          wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl
        rw [hsem_eq]
        rw [LeanDev.ITree.Iris.wpWith_bind_eq]
        simp only [LeanDev.ITree.Iris.wpWith_ret]
        ihave Hwp_f : LeanDev.ITree.Iris.wp
            (@refMutAllMagicSpecs .hasLC RefMutS
              (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt)
            ⊤ (forget_refmut_main ()) (fun r => iprop(⌜r = ()⌝)) $$ []
        · iapply (@wp_forget_refmut_main .hasLC RefMutS
            (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt)
        iapply (LeanDev.ITree.Iris.wpWith_wand (MSpecs := @refMutAllMagicSpecs .hasLC RefMutS
          (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt) (M := ⊤)) $$ [] Hwp_f
        iintro %x %hx; subst hx; imodintro; ipureintro; trivial)

private def externSigToStr (sig : LLBC.FunSig) : String :=
  let regionsStr :=
    if sig.regions.isEmpty then ""
    else s!"<{String.intercalate ", " (sig.regions.map fun ρ => s!"'{ρ}")}>"
  let paramsStr := String.intercalate ", " (sig.params.map fun (x, τ) => s!"{x} : {τ}")
  s!"extern fn {sig.name}{regionsStr}({paramsStr}) -> {sig.retTy};"

/-- Runner printing the safe `LLBC` `RefMut` clients and their linked `PL` program. -/
def example_unsafe_refmut : IO Unit := do
  IO.println "=== unsafe_refmut ==="
  let extStr := String.intercalate "\n" (refMutExternFuns.map fun ef => externSigToStr ef.sig)
  let safeFuns := [forgetRefmutHelperDecl, mainRefmutDecl, forgetRefmutDecl]
  let plProg := PL.compileProg safeFuns ++ refMutExternFuns.map (·.plDecl)
  IO.println s!"RefMut LLBC:\n{extStr}\n\n{Prog.toStr safeFuns}\n"
  IO.println s!"RefMut Linked PL:\n{PL.Prog.toStr plProg}\n"

end Clients1And2

end LeanDev.LLBC.UnsafeRefMut
