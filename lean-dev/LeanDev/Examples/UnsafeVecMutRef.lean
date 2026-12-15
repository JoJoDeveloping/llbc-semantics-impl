import LeanDev.Examples.Lib.VecMutRefClients
import LeanDev.LinkedProgNested
import LeanDev.AdequacyNested

/-!
# End-to-End Safe + Unsafe Adequacy for `VecMutRef<'a, Int>` (`Examples/UnsafeVecMutRef.lean`)

Links the low-level `PL` `VecMutRef<'a, Int>` library (`VecMutRefLib`) and its safe LLBC clients
(`VecMutRefClients`) onto `LinkedProgNested EmptyE` with `GF := VecMutRefS`, proving unconditional
end-to-end `PL.Iris` `.NotStuck` adequacy for both client entry points:
1. `main_push_mutate_free_adequate`: returns `.val [.lit (.int 147)]`.
2. `main_push_mutate_forget_adequate`: returns `.val [.lit (.int 42)]`.
-/

namespace LeanDev.LLBC.UnsafeVecMutRef

open LeanDev
open LeanDev.ITree
open LeanDev.ITree.Iris
open LeanDev.LLBC.VecMutRefLib
open LeanDev.LLBC.VecMutRefClients
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Dynamic `SemAdtEnv` & `ExternFunNested` Wiring -/

section Linking

@[instance_reducible] noncomputable def chosenVecMutRefGpreS (GF : BundledGFunctors)
    (h : Nonempty (VecMutRefGpreS GF)) : VecMutRefGpreS GF :=
  Classical.choice h

/-- Composable dynamic `SemAdtEnv` for `LinkedProgNested` adequacy over `VecMutRefS`. -/
noncomputable def dynVecMutRefAdtEnv {hlc : _root_.Iris.HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] : LLBC.Iris.SemAdtEnv hlc GF :=
  @dite _ (Nonempty (VecMutRefGpreS GF)) (Classical.propDecidable _)
    (fun h => @vecMutRefAdtEnv hlc GF _ (chosenVecMutRefGpreS GF h))
    (fun _ => LLBC.Iris.SemAdtEnv.empty)

theorem dynVecMutRefAdtEnv_wf {hlc : _root_.Iris.HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (dynVecMutRefAdtEnv (hlc := hlc) (GF := GF)) := by
  unfold dynVecMutRefAdtEnv
  by_cases h : Nonempty (VecMutRefGpreS GF)
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact @vecMutRefAdtEnv_wf hlc GF _ (chosenVecMutRefGpreS GF h)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem dynVecMutRefAdtEnv_eq {hlc : _root_.Iris.HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (h : Nonempty (VecMutRefGpreS GF)) :
    letI : VecMutRefGpreS GF := chosenVecMutRefGpreS GF h
    dynVecMutRefAdtEnv (hlc := hlc) (GF := GF) = vecMutRefAdtEnv (hlc := hlc) (GF := GF) := by
  unfold dynVecMutRefAdtEnv
  rw [dite_eq_left_of_eq_true (eq_true h)]

def vecMutRefNewExtern : ExternFunNested EmptyE :=
  { sig := vecMutRefNewSig
    plDecl := vecMutRefNewPLDecl
    fSem := vecMutRefNewSem }

def vecMutRefPushExtern : ExternFunNested EmptyE :=
  ExternFunNested.inferOfFnLeanNested vecMutRefPushSig vecMutRefPushPLDecl vecMutRefPushFn

def vecMutRefGetMutExtern : ExternFunNested EmptyE :=
  ExternFunNested.inferOfFnLeanPanicNested vecMutRefGetMutSig vecMutRefGetMutPLDecl vecMutRefGetMutFn

def vecMutRefFreeExtern : ExternFunNested EmptyE :=
  { sig := vecMutRefFreeSig
    plDecl := vecMutRefFreePLDecl
    fSem := vecMutRefFreeSem }

def vecMutRefExternFuns : List (ExternFunNested EmptyE) :=
  [vecMutRefNewExtern, vecMutRefPushExtern, vecMutRefGetMutExtern, vecMutRefFreeExtern]

theorem vecMutRefExternFuns_wf :
    ∀ ef ∈ vecMutRefExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [vecMutRefExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl
  · exact ⟨vecMutRef_sigs_wf.1, by decide, by decide⟩
  · exact ⟨vecMutRef_sigs_wf.2.1, by decide, by decide⟩
  · exact ⟨vecMutRef_sigs_wf.2.2.1, by decide, by decide⟩
  · exact ⟨vecMutRef_sigs_wf.2.2.2.1, by decide, by decide⟩

noncomputable def vecMutRefLinkedProg : LinkedProgNested EmptyE :=
  { externFuns := vecMutRefExternFuns
    safeFuns := vecMutRefProg
    safeFnEnv := vecMutRefSafeFnEnv
    adtEnv := fun {_ _ _} => dynVecMutRefAdtEnv
    adtEnv_wf := fun {_ _ _} => dynVecMutRefAdtEnv_wf }

private theorem vecMutRefLinkedProg_safeFuns_wf :
    ∀ fd ∈ vecMutRefLinkedProg.safeFuns,
      funDeclNestedSigWF fd.toSymbolicFunDecl = Bool.true := by
  intro fd hfd
  simp only [vecMutRefLinkedProg, vecMutRefProg, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl <;> decide

private theorem vecMutRefLinkedProg_borrow_checks :
    ∀ fd ∈ vecMutRefLinkedProg.safeFuns, ∃ f_sem, vecMutRefLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested vecMutRefLinkedProg.toSymbolicProg vecMutRefLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  have hsym : vecMutRefLinkedProg.toSymbolicProg = vecMutRefSymProg := rfl
  simp only [vecMutRefLinkedProg, vecMutRefProg, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl
  · refine ⟨_, rfl, .inl ?_⟩
    rw [hsym]
    refine (forget_vec_mut_ref_borrow_checks.congr_fnEnv_called (fun fn hmem => ?_)).to_borrowChecksSem
    have hnil : (LLBCSharp.toSymbolicFunDecl forgetVecMutRefDecl).body.calledFuns = [] := rfl
    rw [hnil] at hmem; cases hmem
  · refine ⟨_, rfl, .inl ?_⟩
    rw [hsym]
    refine (mutate_and_free_vec_mut_ref_borrow_checks.congr_fnEnv_called (fun fn hmem => ?_)).to_borrowChecksSem
    have hcf : ∀ fn ∈ (LLBCSharp.toSymbolicFunDecl mutateAndFreeVecMutRefDecl).body.calledFuns,
        fn = "vec_mut_ref_get_mut" ∨ fn = "vec_mut_ref_free" := by decide
    rcases hcf fn hmem with rfl | rfl <;> rfl
  · refine ⟨_, rfl, .inl ?_⟩
    rw [hsym]
    refine (main_push_mutate_free_borrow_checks.congr_fnEnv_called (fun fn hmem => ?_)).to_borrowChecksSem
    have hcf : ∀ fn ∈ (LLBCSharp.toSymbolicFunDecl mainPushMutateFreeDecl).body.calledFuns,
        fn = "vec_mut_ref_new" ∨ fn = "vec_mut_ref_push" ∨
        fn = "mutate_and_free_vec_mut_ref" := by decide
    rcases hcf fn hmem with rfl | rfl | rfl <;> rfl
  · refine ⟨_, rfl, .inl ?_⟩
    rw [hsym]
    refine (main_push_mutate_forget_borrow_checks.congr_fnEnv_called (fun fn hmem => ?_)).to_borrowChecksSem
    have hcf : ∀ fn ∈ (LLBCSharp.toSymbolicFunDecl mainPushMutateForgetDecl).body.calledFuns,
        fn = "vec_mut_ref_new" ∨ fn = "vec_mut_ref_push" ∨
        fn = "vec_mut_ref_get_mut" ∨ fn = "forget_vec_mut_ref" := by decide
    rcases hcf fn hmem with rfl | rfl | rfl | rfl <;> rfl

end Linking

/-! ## Section 2: Safe & Extern Body Soundness -/

section BodySoundness

private theorem funSpecPreNested_of_funSpecPreBodyNested {hlc : _root_.Iris.HasLC}
    (γt : LLBC.ThreadId) (E : CoPset) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : LLBCSharp.Prog} (fnEnv : LLBCSharp.FnEnv Eff)
    (i : LLBCSharp.IrisWP.FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog) :
    LLBCSharp.IrisWP.funSpecPreBodyNested γt E fnEnv i ⊢@{IProp GF}
      LLBCSharp.IrisWP.funSpecPreNested γt E fnEnv i := by
  unfold LLBCSharp.IrisWP.funSpecPreBodyNested LLBCSharp.IrisWP.funSpecPreNested
  iintro ⟨%f_sem, %hmeta, Hargs, Htoks, Hwp⟩
  iexists f_sem
  isplit; · ipureintro; exact hmeta
  isplitl [Hargs]; · iexact Hargs
  isplitl [Htoks]; · iexact Htoks
  iapply _root_.Iris.BI.later_intro
  iexact Hwp

private theorem vecMutRefLinkedProg_externs_sound :
    ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC VecMutRefS] (ef : ExternFunNested EmptyE),
      ef ∈ vecMutRefLinkedProg.externFuns →
      @ExternFnBodySoundNested .hasLC .NotStuck VecMutRefS _ EmptyE
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := VecMutRefS))
        vecMutRefLinkedProg ef := by
  intro _instBase ef hef
  let hVMR : Nonempty (VecMutRefGpreS VecMutRefS) := ⟨instVecMutRefGpreS_VecMutRefS⟩
  letI : VecMutRefGpreS VecMutRefS := chosenVecMutRefGpreS VecMutRefS hVMR
  letI : LLBC.Iris.LLBCGS .hasLC VecMutRefS := lpNestedGS vecMutRefLinkedProg
  letI : HasMagicSpecs VecMutRefS EmptyE :=
    { mspecs := MagicSpecs.empty (hlc := .hasLC) (GF := VecMutRefS) }
  have hadt : HasVecMutRefAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := .hasLC) (GF := VecMutRefS)) := by
    change HasVecMutRefAdtEnv (dynVecMutRefAdtEnv (hlc := .hasLC) (GF := VecMutRefS))
    rw [dynVecMutRefAdtEnv_eq hVMR]
    exact hasVecMutRefAdtEnv_vecMutRefAdtEnv
  simp only [vecMutRefLinkedProg, vecMutRefExternFuns, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl
  · intro γt E _hsub i hi_fn hi_fd
    dsimp only [vecMutRefNewExtern]
    iintro _Hprog _HfnSpecs Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
      ⟨%hlen_p, %hlen_l, %hcallerEnv⟩ Hret_sz Hret_sl Hblocks
    ihave Hpre' := funSpecPreNested_of_funSpecPreBodyNested γt E vecMutRefLinkedProg.fnEnv i $$ Hpre
    iapply (vecMutRefNew_funSpecNested .NotStuck hadt γt E
      (fnEnv := vecMutRefLinkedProg.fnEnv) rfl i hi_fn hi_fd
      calleeEnv paramBlocks localBlocks' retBlock hlen_p hlen_l hcallerEnv)
      $$ Hpre' Hret_sz Hret_sl Hblocks
  · intro γt E _hsub i hi_fn hi_fd
    dsimp only [vecMutRefPushExtern, ExternFunNested.inferOfFnLeanNested]
    iintro _Hprog _HfnSpecs Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
      ⟨%hlen_p, %hlen_l, %hcallerEnv⟩ Hret_sz Hret_sl Hblocks
    ihave Hpre' := funSpecPreNested_of_funSpecPreBodyNested γt E vecMutRefLinkedProg.fnEnv i $$ Hpre
    iapply (vecMutRefPush_funSpecNested .NotStuck hadt γt E
      (fnEnv := vecMutRefLinkedProg.fnEnv) rfl i hi_fn hi_fd
      calleeEnv paramBlocks localBlocks' retBlock hlen_p hlen_l hcallerEnv)
      $$ Hpre' Hret_sz Hret_sl Hblocks
  · intro γt E _hsub i hi_fn hi_fd
    dsimp only [vecMutRefGetMutExtern, ExternFunNested.inferOfFnLeanPanicNested]
    iintro _Hprog _HfnSpecs Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
      ⟨%hlen_p, %hlen_l, %hcallerEnv⟩ Hret_sz Hret_sl Hblocks
    ihave Hpre' := funSpecPreNested_of_funSpecPreBodyNested γt E vecMutRefLinkedProg.fnEnv i $$ Hpre
    iapply (vecMutRefGetMut_funSpecNested .NotStuck hadt γt E
      (fnEnv := vecMutRefLinkedProg.fnEnv) rfl i hi_fn hi_fd
      calleeEnv paramBlocks localBlocks' retBlock hlen_p hlen_l hcallerEnv)
      $$ Hpre' Hret_sz Hret_sl Hblocks
  · intro γt E _hsub i hi_fn hi_fd
    dsimp only [vecMutRefFreeExtern]
    iintro _Hprog _HfnSpecs Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
      ⟨%hlen_p, %hlen_l, %hcallerEnv⟩ Hret_sz Hret_sl Hblocks
    ihave Hpre' := funSpecPreNested_of_funSpecPreBodyNested γt E vecMutRefLinkedProg.fnEnv i $$ Hpre
    iapply (vecMutRefFree_funSpecNested .NotStuck hadt γt E
      (fnEnv := vecMutRefLinkedProg.fnEnv) rfl i hi_fn hi_fd
      calleeEnv paramBlocks localBlocks' retBlock hlen_p hlen_l hcallerEnv)
      $$ Hpre' Hret_sz Hret_sl Hblocks

end BodySoundness

/-! ## Section 3: End-to-End `PL.Iris` `.NotStuck` Adequacy Theorems -/

section Adequacy

private theorem wrapFnToSem_nil_int_eq {Eff : LeanDev.ITree.Effect} {fd : LLBC.FunDecl}
    {f_lean : LLBCSharp.FnLean Eff (LLBCSharp.toSymbolicFunDecl fd)}
    {f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) Int}
    (hp : fd.params = []) (hrt : fd.retTy = .int)
    (hf : HEq f_lean f_main) :
    LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fd) f_lean [] =
      LeanDev.ITree.ITree.bind (f_main ()).catchUnwind (fun
        | .inl r => .ret (.inl (.lit (.int r), []))
        | .inr () => .ret (.inr [])) := by
  rcases fd with ⟨name, regions, params, locals, retVar, retTy, body, outlives⟩
  simp only at hp hrt
  subst hp hrt
  cases hf
  unfold LLBCSharp.wrapFnToSem LLBCSharp.toSymbolicFunDecl LLBCSharp.ofDataTuple
    LLBCSharp.wrapReturnData
  simp only [List.map, LLBCSharp.FunDecl.hasNonStaticMutSignature, List.any_nil, Bool.or_false,
    LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, LLBCSharp.toDataVal]
  congr 1; funext x; cases x <;> rfl

/-- Unconditional Stage 1b end-to-end `PL.Iris` `.NotStuck` adequacy for
    `main_push_mutate_free` (returns `147`). -/
theorem main_push_mutate_free_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_push_mutate_free" [])
      (initPLProgRtState vecMutRefLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 147)]) := by
  refine LLBC.pl_adequate_lit_of_linkedProgNested_wp
    (GF := VecMutRefS) (lp := vecMutRefLinkedProg)
    (by decide)
    vecMutRefExternFuns_wf
    vecMutRefLinkedProg_safeFuns_wf
    vecMutRefLinkedProg_borrow_checks
    (sig := mainPushMutateFreeDecl.sig) (.int 147)
    (by decide) rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainPushMutateFreeDecl) main_push_mutate_free)
    rfl (fun {inst} γt => ?_)
  let MSpecs : LLBC.ThreadId → MagicSpecs VecMutRefS EmptyE :=
    fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := VecMutRefS)
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    exact fun ef hef => vecMutRefLinkedProg_externs_sound ef hef
  · have hwrap := wrapFnToSem_nil_int_eq (fd := mainPushMutateFreeDecl)
      (f_lean := main_push_mutate_free) (f_main := main_push_mutate_free) rfl rfl HEq.rfl
    dsimp only [LeanDev.ITree.Iris.wp, LeanDev.ITree.Iris.wpWith]
    rw [hwrap, wpWithAbort_bind_eq, wpWithAbort_catchUnwind_eq]
    ihave Hwp := @wp_main_push_mutate_free .hasLC VecMutRefS (@PL.Iris.PLGS.invGS .hasLC VecMutRefS _)
    iapply (wpWithAbort_wand_fupd (MSpecs := MSpecs γt) (M := ⊤)) $$ [] [] [] Hwp
    · iintro Hfalse; iexfalso; iexact Hfalse
    · iintro Hfalse; iexfalso; iexact Hfalse
    · iintro %r %hr; subst hr
      rw [wpWithAbort_ret]
      imodintro; imodintro; ipureintro; rfl

/-- Unconditional Stage 1b end-to-end `PL.Iris` `.NotStuck` adequacy for
    `main_push_mutate_forget` (returns `42`). -/
theorem main_push_mutate_forget_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_push_mutate_forget" [])
      (initPLProgRtState vecMutRefLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  refine LLBC.pl_adequate_lit_of_linkedProgNested_wp
    (GF := VecMutRefS) (lp := vecMutRefLinkedProg)
    (by decide)
    vecMutRefExternFuns_wf
    vecMutRefLinkedProg_safeFuns_wf
    vecMutRefLinkedProg_borrow_checks
    (sig := mainPushMutateForgetDecl.sig) (.int 42)
    (by decide) rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainPushMutateForgetDecl) main_push_mutate_forget)
    rfl (fun {inst} γt => ?_)
  let MSpecs : LLBC.ThreadId → MagicSpecs VecMutRefS EmptyE :=
    fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := VecMutRefS)
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    exact fun ef hef => vecMutRefLinkedProg_externs_sound ef hef
  · have hwrap := wrapFnToSem_nil_int_eq (fd := mainPushMutateForgetDecl)
      (f_lean := main_push_mutate_forget) (f_main := main_push_mutate_forget) rfl rfl HEq.rfl
    dsimp only [LeanDev.ITree.Iris.wp, LeanDev.ITree.Iris.wpWith]
    rw [hwrap, wpWithAbort_bind_eq, wpWithAbort_catchUnwind_eq]
    ihave Hwp := @wp_main_push_mutate_forget .hasLC VecMutRefS (@PL.Iris.PLGS.invGS .hasLC VecMutRefS _)
    iapply (wpWithAbort_wand_fupd (MSpecs := MSpecs γt) (M := ⊤)) $$ [] [] [] Hwp
    · iintro Hfalse; iexfalso; iexact Hfalse
    · iintro Hfalse; iexfalso; iexact Hfalse
    · iintro %r %hr; subst hr
      rw [wpWithAbort_ret]
      imodintro; imodintro; ipureintro; rfl

end Adequacy

end LeanDev.LLBC.UnsafeVecMutRef
