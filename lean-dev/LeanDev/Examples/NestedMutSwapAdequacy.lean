import LeanDev.Examples.NestedMutSwap
import LeanDev.LinkedProgNested
import LeanDev.Examples.Lib.BoxLeakMutNested

/-!
# End-to-End Stage 1b + Stage 2a `PL.Iris` `.NotStuck` Adequacy for `NestedMutSwap`

Links and proves unconditional end-to-end `PL.Iris` `.NotStuck` adequacy for all 10 compiled
entry points in `LeanDev/Examples/NestedMutSwap.lean`:
1. `main_swap_inner` (`11`)
2. `main_rebor_pair_set` (`120`)
3. `main_rebor_pair_swap` (`32`)
4. `main_join_nested_mut c` (`20`, for all `c : Bool`)
5. `main_get_unchanged` (`20`) and `main_get_replaced` (`12`)
6. `main_leak` (`11`) and `main_leak_direct` (`10`) linked via `LinkedProgNested SpecE` against
   the real low-level `PL` external `boxLeakMutExternNested` and `boxLeakMutExternNested_sound`
7. `main_id_nested` (`40`)
8. `main_rebor_pair_swap_tuple` (`32`).
-/

namespace LeanDev.LLBC.NestedMutSwap.Adequacy

open LeanDev
open LeanDev.ITree
open LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBC.NestedMutSwap
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## 1. Reusable Safe & 1-`Bool`-Arg Stage 1b Adequacy Helpers -/

private theorem borrowChecksSafe_of_symbolic_sem {Eff : Effect} {prog : LLBCSharp.SafeProg}
    {fnEnv : FnEnv Eff}
    (h : ∀ d ∈ prog.toSymbolicProg, ∃ f_sem, fnEnv d.name = some f_sem ∧
      BorrowChecksSem prog.toSymbolicProg fnEnv d f_sem) :
    ∀ d ∈ prog, ∃ f_sem, fnEnv d.decl.name = some f_sem ∧
      BorrowChecksSafeNested prog.toSymbolicProg fnEnv d.toSymbolicFunDecl f_sem := by
  intro d hd
  obtain ⟨f_sem, hfind, hbc⟩ := h d.toSymbolicFunDecl (List.mem_map_of_mem hd)
  exact ⟨f_sem, hfind, .inl hbc⟩

private theorem borrowChecksSafe_of_symbolic_nested {Eff : Effect} {prog : LLBCSharp.SafeProg}
    {fnEnv : FnEnv Eff}
    (h : ∀ d ∈ prog.toSymbolicProg, ∃ f_sem, fnEnv d.name = some f_sem ∧
      BorrowChecksSemNested prog.toSymbolicProg fnEnv d f_sem) :
    ∀ d ∈ prog, ∃ f_sem, fnEnv d.decl.name = some f_sem ∧
      BorrowChecksSafeNested prog.toSymbolicProg fnEnv d.toSymbolicFunDecl f_sem := by
  intro d hd
  obtain ⟨f_sem, hfind, hbc⟩ := h d.toSymbolicFunDecl (List.mem_map_of_mem hd)
  exact ⟨f_sem, hfind, .inr (.inl hbc)⟩

private theorem find?_of_mem_nodup {prog : LLBCSharp.SafeProg}
    (hnodup : (prog.map fun s => s.decl.name).Nodup) {fd : LLBCSharp.SafeFunDecl} (hmem : fd ∈ prog) :
    prog.find? (fun s => s.decl.name == fd.decl.name) = some fd := by
  induction prog with
  | nil => cases hmem
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp
    · have hne : d.decl.name ≠ fd.decl.name := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem htl)
      simp only [List.find?_cons, beq_false_of_ne hne]
      exact ih hnodup.2 htl

private theorem toPLProg_nodup_of_prog {prog : LLBCSharp.SafeProg}
    (hnodup : (prog.map fun s => s.decl.name).Nodup) :
    ((PL.compileProg prog.toLLBCProg).map PL.FunDecl.name).Nodup := by
  have hmap : (PL.compileProg prog.toLLBCProg).map PL.FunDecl.name = prog.map fun s => s.decl.name := by
    simp [PL.compileProg, LLBCSharp.SafeProg.toLLBCProg, List.map_map, Function.comp_def, PL.compileFunDecl]
  rwa [hmap]

/-- 1-`Bool`-argument pure-safe Stage 1b `.NotStuck` adequacy (used for `main_join_nested_mut c`). -/
private theorem pl_adequate_int_boolArg_of_borrowChecksNested_itree_wp
    {prog : LLBCSharp.SafeProg} {fnEnv : FnEnv EmptyE} {fd : LLBCSharp.SafeFunDecl} (c : Bool) (n : Int)
    (f_main : Bool → ITree (BaseE ⊕ₑ EmptyE) Int)
    (hnodup : (prog.map fun s => s.decl.name).Nodup)
    (hbc : ∀ d ∈ prog, ∃ f_sem, fnEnv d.decl.name = some f_sem ∧
      BorrowChecksSafeNested prog.toSymbolicProg fnEnv d.toSymbolicFunDecl f_sem)
    (hsafe_sound :
      let lp : LinkedProgNested EmptyE := { externFuns := [], safeFuns := prog, safeFnEnv := fnEnv };
      ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
        SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS lp
          (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)))
    (hmem : fd ∈ prog)
    (hreg : fd.decl.regions = [] := by rfl)
    (hparams : fd.decl.params = [("c", .bool)] := by rfl)
    (hret : fd.decl.retTy = .int := by rfl)
    (hout : fd.decl.outlives = [] := by rfl)
    {f_sem : FnSem EmptyE} (hfind_sem : fnEnv fd.decl.name = some f_sem)
    (hsem_eq : f_sem [.lit (.bool c)] =
      ITree.bind (f_main c) (fun m => .ret (.lit (.int m), [])))
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS} wpPure ⊤ (f_main c) (fun r => iprop(⌜r = n⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.decl.name [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])])
      (initPLProgRtState (PL.compileProg prog.toLLBCProg))
      (fun v _ => v = .val [.lit (.int n)]) := by
  let lp : LinkedProgNested EmptyE := { externFuns := [], safeFuns := prog, safeFnEnv := fnEnv }
  have hnodup_lp : (lp.allSigs.map (·.name)).Nodup := by
    simpa [lp, LinkedProgNested.allSigs, List.map_map, Function.comp_def] using hnodup
  have hnd_pl : (lp.toPLProg.map PL.FunDecl.name).Nodup := by
    simpa [lp, LinkedProgNested.toPLProg] using toPLProg_nodup_of_prog hnodup
  have hpl_eq : lp.toPLProg = PL.compileProg prog.toLLBCProg := by simp [lp, LinkedProgNested.toPLProg]
  rw [← hpl_eq]
  refine _root_.Iris.ProgramLogic.wp_adequacy (GF := LLBC.Iris.LLBCS) .NotStuck
    (PL.Iris.Expr.call fd.decl.name [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])])
    (initPLProgRtState lp.toPLProg) (fun v => v = .val [.lit (.int n)]) ?_
  intro inst κs
  imod PL.Iris.plGhost_init_empty_names (GF := LLBC.Iris.LLBCS) (PL.Iris.Prog.toFnEnv lp.toPLProg)
    with ⟨%γfn, %γsz, %γcell, Hσ, Hfns⟩
  let instBase : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS :=
    { toLLBCBaseGpreS := inferInstance
      invGS := inst
      fnName := γfn
      sizeName := γsz
      cellName := γcell }
  letI instLLBC : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpNestedGS lp
  letI instM : HasMagicSpecs LLBC.Iris.LLBCS EmptyE :=
    { mspecs := MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) }
  imod LLBC.Iris.llbcThread_alloc_empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) with ⟨%γt, Hth⟩
  ihave #Hprog : LLBC.Iris.ownPLProg lp.toPLProg $$ [Hfns]
  · iapply (LLBC.Iris.ownPLProg_of_toFnEnv lp.toPLProg hnd_pl); iexact Hfns
  have hbc_lp : ∀ d ∈ lp.safeFuns, ∃ f_s, lp.fnEnv d.decl.name = some f_s ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv d.toSymbolicFunDecl f_s := by
    have hfn_eq : lp.fnEnv = fnEnv := rfl
    have hsym_eq : lp.toSymbolicProg = prog.toSymbolicProg := by
      simp [lp, LinkedProgNested.toSymbolicProg]
    rw [hfn_eq, hsym_eq]; exact hbc
  ihave #Hall := linkedProgNested_fnSpecs_sound (γt := γt) (st := .NotStuck)
    (E := ⊤) (GF := LLBC.Iris.LLBCS) (instM := instM) CoPset.subseteq_top
    hnodup_lp (fun _ h => nomatch h) hbc_lp (@hsafe_sound instBase) (fun _ h => nomatch h) $$ Hprog
  have hfd_sym : lp.toSymbolicProg.findFun? fd.decl.name = some fd.toSymbolicFunDecl := by
    have hfind_raw : prog.find? (fun s => s.decl.name == fd.decl.name) = some fd :=
      find?_of_mem_nodup hnodup hmem
    have hs : prog.toSymbolicProg.findFun? fd.decl.name = some fd.toSymbolicFunDecl := by
      rw [LLBCSharp.SafeProg.toSymbolicProg_findFun?, hfind_raw]; rfl
    simp only [lp, LinkedProgNested.toSymbolicProg, LLBCSharp.Prog.findFun?] at hs ⊢
    rw [List.find?_append, hs]; rfl
  let idx : FunSpecIdxNested (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) (Eff := EmptyE)
      lp.toSymbolicProg :=
    { fnName := fd.decl.name
      fd := fd.toSymbolicFunDecl
      hfd := hfd_sym
      arg_pls := [[PL.Cell.lit (PL.compileLit (.bool c))]]
      arg_llbcs := [.lit (.bool c)]
      arg_hvs := [.lit (.bool c)]
      shrArgs := []
      hlen_pls := by simp [SafeFunDecl.toSymbolicFunDecl, hparams]
      Φ_panic := iprop(False)
      Ψ_itree := fun r => iprop(⌜r.1 = .lit (.int n)⌝) }
  have hparam_sym : idx.fd.params = [("c", .bool)] := by
    simp [idx, SafeFunDecl.toSymbolicFunDecl, hparams, toSymbolicTy]
  have hreg_sym : idx.fd.regions = [] := by simp [idx, SafeFunDecl.toSymbolicFunDecl, hreg]
  have hret_sym : idx.fd.retTy = .int := by simp [idx, SafeFunDecl.toSymbolicFunDecl, hret, toSymbolicTy]
  have heb_sym : idx.fd.emitBack = Bool.false := rfl
  have hout_sym : idx.fd.outlives = [] := by simp [idx, SafeFunDecl.toSymbolicFunDecl, hout]
  have hflat_sym : idx.fd.isStage1aFlatSig = Bool.true := by
    simp [LLBCSharp.FunDecl.isStage1aFlatSig, hreg_sym, hout_sym, nestedInnerRegionsDagOf]
  ihave Hpre : @funSpecPreNested .hasLC LLBC.Iris.LLBCS _ EmptyE instM γt ⊤
      lp.toSymbolicProg lp.fnEnv idx $$ []
  · unfold funSpecPreNested
    rw [hflat_sym]
    simp only [↓reduceIte]
    iexists f_sem
    isplitl []
    · ipureintro
      rw [hparam_sym]
      refine ⟨hfind_sem, rfl, rfl, trivial, ?_, .nil⟩
      exact .cons (.plain rfl (.bool c)) .nil
    isplitl []
    · dsimp only [idx]; simp only [List.zip_cons_cons, List.zip_nil_left]
      iapply BI.BigSepL.bigSepL_cons.mpr
      isplitr
      · isplit; · ipureintro; rfl
        unfold LLBC.Iris.ownVal LLBC.Iris.ownValCellsNoAddr
        isplit
        · iapply (LLBC.Iris.hasValConcretizes_iff_plain (τ := LLBC.Ty.bool) (v := .lit (.bool c))
            (vs := [PL.Cell.lit (PL.compileLit (.bool c))]) (.bool c)).mpr
          ipureintro; rfl
        · ipureintro; trivial
      · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    isplitl []
    · dsimp only [idx, List.map, rawShrTokBag]; ipureintro; trivial
    · dsimp only [idx, wpMWith]
      iapply BI.later_intro
      rw [hsem_eq, wpWith_bind_eq]; simp only [wpWith_ret]
      ihave Hwp_f : wpPure ⊤ (f_main c) (fun r => iprop(⌜r = n⌝)) $$ []
      · iapply (@hwp inst)
      iapply (wpWith_wand (MSpecs := instM.mspecs) (M := ⊤)) $$ [] Hwp_f
      iintro %m %hm; subst hm; imodintro; ipureintro; rfl
  ihave Hwp_l : LLBC.Iris.LWP γt
      (PL.Iris.Expr.call fd.decl.name [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])])
      .NotStuck ⊤ (fun w => iprop(⌜w = .val [.lit (.int n)]⌝)) $$ [Hpre]
  · iapply LLBC.Iris.lwp_fupd
    iapply (LLBC.Iris.lwp_mono
        (Φ := @funSpecPostNested .hasLC LLBC.Iris.LLBCS _ EmptyE instM γt ⊤ lp.toSymbolicProg idx))
    · intro w; cases w with
      | val vs_ret =>
        unfold funSpecPostNested LLBCSharp.FunDecl.hasMutSignature
        rw [hflat_sym]
        dsimp only [idx]
        rw [hparam_sym, hreg_sym, hret_sym, heb_sym]
        simp only [List.map_nil, ↓reduceIte]
        iintro ⟨%v_ret_llbc, %hv_ret, %backHVs, %_, ⟨%_, %_, %_, %_, %htm, %_, %_⟩,
          Hown, _, Hfupd, _⟩
        unfold LLBC.Iris.ownVal; icases Hown with ⟨Hvc, _⟩
        have hp : OwnPlainValTy .int v_ret_llbc hv_ret := htm.inv_plain rfl
        icases (LLBC.Iris.hasValConcretizes_iff_plain (OwnPlainValTy.to_llbc.mp hp)).mp $$ Hvc with %hvc
        imod Hfupd with %hret_eq
        imodintro; ipureintro
        have hpv := hp.to_ownPlainVal
        rw [hret_eq] at hpv
        cases hpv with
        | lit _ => dsimp only [LLBC.PlainValConcretizes] at hvc; subst hvc; rfl
      | eff eff =>
        cases eff with
        | panic =>
          unfold funSpecPostNested; dsimp only [idx]
          iintro Hfalse; imod Hfalse; iexfalso; iexact Hfalse
        | ret | brk _ | cont _ =>
          unfold funSpecPostNested; iintro Hfalse; icases Hfalse with ⟨⟩
    · rw [show PL.Iris.Expr.call fd.decl.name [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])] =
          PL.Iris.Expr.call (funSpecFnNested idx)
            (PL.Iris.EctxItem.valExprs (funSpecArgsNested idx)) from rfl]
      irevert Hall; unfold ProgFnSpecsNested LLBC.Iris.LAllFnSpecs; iintro Hall
      iapply Hall $$ %idx Hpre
  ihave Hwp' : WP (PL.Iris.Expr.call fd.decl.name [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])])
      @ Stuckness.NotStuck; ⊤ {{ w, LLBC.Iris.LLBCThread γt ∗ ⌜w = PL.Iris.RtVal.val [.lit (.int n)]⌝ }} $$ [Hwp_l Hth]
  · irevert Hwp_l; unfold LLBC.Iris.LWP; iintro Hwp_l; iapply Hwp_l $$ Hth
  imodintro
  iexists (fun σ _ => PL.Iris.PLStateInterp σ), (fun _ => iprop(True))
  simp only []; iframe Hσ
  iapply _root_.Iris.wp_wand $$ Hwp'
  iintro %v ⟨_, %hv⟩; ipureintro; exact hv

/-! ## 2. `swap_inner` + `main_swap_inner` (`11`) -/

def swapInnerLinkedProg : LinkedProgNested EmptyE :=
  { externFuns := [], safeFuns := swapInnerProg, safeFnEnv := swapInnerProg_fnEnv }

theorem swapInnerLinkedProg_wellFormed : swapInnerLinkedProg.WellFormed :=
  ⟨by decide, (fun _ h => nomatch h), by decide⟩

private theorem swapInnerLinkedProg_safeFnBodySound :
    ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS swapInnerLinkedProg
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) := by
  intro _inst
  refine safeFnBodySoundNestedProp_of_stage1b _
    (fun _ h => nomatch h)
    (by decide)
    (fun d hd => by
      have hsym : swapInnerLinkedProg.toSymbolicProg = swapInnerProg.toSymbolicProg := by
        simp [swapInnerLinkedProg, LinkedProgNested.toSymbolicProg]
      rw [hsym]
      exact borrowChecksSafe_of_symbolic_nested swapInnerProg_borrow_checks d hd)

/-- Unconditional Stage 1b end-to-end `PL.Iris` `.NotStuck` adequacy for `main_swap_inner` (`11`). -/
theorem main_swap_inner_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainSwapInnerDecl.name [])
      (initPLProgRtState swapInnerLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 11)]) :=
  pl_adequate_int_of_borrowChecksNested_itree_wp (fd := SafeFunDecl.ofDecl mainSwapInnerDecl) 11 main_swap_inner (by decide)
    (borrowChecksSafe_of_symbolic_nested swapInnerProg_borrow_checks)
    swapInnerLinkedProg_safeFnBodySound (by simp [swapInnerProg]) rfl rfl
    swapInnerProg_fnEnv_main_swap_inner rfl
    (fun [_] => wp_main_swap_inner)

/-! ## 3. `rebor_pair_set` + `main_rebor_pair_set` (`120`) -/

def reborPairSetLinkedProg : LinkedProgNested EmptyE :=
  { externFuns := [], safeFuns := reborPairSetProg, safeFnEnv := reborPairSetProg_fnEnv }

theorem reborPairSetLinkedProg_wellFormed : reborPairSetLinkedProg.WellFormed :=
  ⟨by decide, (fun _ h => nomatch h), by decide⟩

private theorem reborPairSetLinkedProg_safeFnBodySound :
    ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS reborPairSetLinkedProg
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) := by
  intro _inst
  refine safeFnBodySoundNestedProp_of_stage1b _
    (fun _ h => nomatch h)
    (by decide)
    (fun d hd => by
      have hsym : reborPairSetLinkedProg.toSymbolicProg = reborPairSetProg.toSymbolicProg := by
        simp [reborPairSetLinkedProg, LinkedProgNested.toSymbolicProg]
      rw [hsym]
      exact borrowChecksSafe_of_symbolic_nested reborPairSetProg_borrow_checks d hd)

/-- Unconditional Stage 1b end-to-end `PL.Iris` `.NotStuck` adequacy for `main_rebor_pair_set` (`120`). -/
theorem main_rebor_pair_set_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainReborPairSetDecl.name [])
      (initPLProgRtState reborPairSetLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 120)]) :=
  pl_adequate_int_of_borrowChecksNested_itree_wp (fd := SafeFunDecl.ofDecl mainReborPairSetDecl) 120 main_rebor_pair_set
    (by decide) (borrowChecksSafe_of_symbolic_nested reborPairSetProg_borrow_checks)
    reborPairSetLinkedProg_safeFnBodySound (by simp [reborPairSetProg]) rfl rfl
    reborPairSetProg_fnEnv_main_rebor_pair_set rfl
    (fun [_] => wp_main_rebor_pair_set)

/-! ## 3b. `rebor_pair_swap` + `main_rebor_pair_swap` (`32`) -/

def reborPairSwapLinkedProg : LinkedProgNested EmptyE :=
  { externFuns := [], safeFuns := reborPairSwapProg, safeFnEnv := reborPairSwapProg_fnEnv }

theorem reborPairSwapLinkedProg_wellFormed : reborPairSwapLinkedProg.WellFormed :=
  ⟨by decide, (fun _ h => nomatch h), by decide⟩

private theorem reborPairSwapLinkedProg_safeFnBodySound :
    ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS reborPairSwapLinkedProg
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) := by
  intro _inst
  refine safeFnBodySoundNestedProp_of_stage1b _
    (fun _ h => nomatch h)
    (by decide)
    (fun d hd => by
      have hsym : reborPairSwapLinkedProg.toSymbolicProg = reborPairSwapProg.toSymbolicProg := by
        simp [reborPairSwapLinkedProg, LinkedProgNested.toSymbolicProg]
      rw [hsym]
      exact borrowChecksSafe_of_symbolic_nested reborPairSwapProg_borrow_checks d hd)

/-- Unconditional Stage 2a end-to-end `PL.Iris` `.NotStuck` adequacy for `main_rebor_pair_swap` (`32`). -/
theorem main_rebor_pair_swap_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainReborPairSwapDecl.name [])
      (initPLProgRtState reborPairSwapLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 32)]) :=
  pl_adequate_int_of_borrowChecksNested_itree_wp (fd := SafeFunDecl.ofDecl mainReborPairSwapDecl) 32
    main_rebor_pair_swap (by decide)
    (borrowChecksSafe_of_symbolic_nested reborPairSwapProg_borrow_checks)
    reborPairSwapLinkedProg_safeFnBodySound (by simp [reborPairSwapProg]) rfl rfl
    reborPairSwapProg_fnEnv_main_rebor_pair_swap rfl
    (fun [_] => wp_main_rebor_pair_swap)

/-! ## 4. `join_nested_mut_deref` + `join_nested_mut_replace` + `main_join_nested_mut` (`20`) -/

def joinNestedMutLinkedProg : LinkedProgNested EmptyE :=
  { externFuns := [], safeFuns := joinNestedMutProg, safeFnEnv := joinNestedMutProg_fnEnv }

theorem joinNestedMutLinkedProg_wellFormed : joinNestedMutLinkedProg.WellFormed :=
  ⟨by decide, (fun _ h => nomatch h), by decide⟩

private theorem joinNestedMutLinkedProg_safeFnBodySound :
    ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS joinNestedMutLinkedProg
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) := by
  intro _inst
  refine safeFnBodySoundNestedProp_of_stage1b _
    (fun _ h => nomatch h)
    (by decide)
    (fun d hd => by
      have hsym : joinNestedMutLinkedProg.toSymbolicProg = joinNestedMutProg.toSymbolicProg := by
        simp [joinNestedMutLinkedProg, LinkedProgNested.toSymbolicProg]
      rw [hsym]
      exact borrowChecksSafe_of_symbolic_sem joinNestedMutProg_borrow_checks d hd)

/-- Unconditional Stage 1b end-to-end `PL.Iris` `.NotStuck` adequacy for
    `main_join_nested_mut c` (`20`). -/
theorem main_join_nested_mut_adequate (c : Bool) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainJoinNestedMutDecl.name [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])])
      (initPLProgRtState joinNestedMutLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 20)]) :=
  pl_adequate_int_boolArg_of_borrowChecksNested_itree_wp (fd := SafeFunDecl.ofDecl mainJoinNestedMutDecl) c 20
    main_join_nested_mut (by decide)
    (borrowChecksSafe_of_symbolic_sem joinNestedMutProg_borrow_checks)
    joinNestedMutLinkedProg_safeFnBodySound (by simp [joinNestedMutProg]) rfl rfl rfl rfl
    joinNestedMutProg_fnEnv_main_join_nested_mut
    (by cases c <;> rfl) (fun [_] => wp_main_join_nested_mut c)

/-! ## 5. `get` + `main_get_unchanged` (`20`) & `main_get_replaced` (`12`) -/

def getLinkedProg : LinkedProgNested EmptyE :=
  { externFuns := [], safeFuns := getProg, safeFnEnv := getProg_fnEnv }

theorem getLinkedProg_wellFormed : getLinkedProg.WellFormed :=
  ⟨by decide, (fun _ h => nomatch h), by decide⟩

private theorem getLinkedProg_safeFnBodySound :
    ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS getLinkedProg
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) := by
  intro _inst
  refine safeFnBodySoundNestedProp_of_stage1b _
    (fun _ h => nomatch h)
    (by decide)
    (fun d hd => by
      have hsym : getLinkedProg.toSymbolicProg = getProg.toSymbolicProg := by
        simp [getLinkedProg, LinkedProgNested.toSymbolicProg]
      rw [hsym]
      exact borrowChecksSafe_of_symbolic_nested getProg_borrow_checks d hd)

/-- Unconditional Stage 2a end-to-end `PL.Iris` `.NotStuck` adequacy for `main_get_unchanged` (`20`). -/
theorem main_get_unchanged_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainGetUnchangedDecl.name [])
      (initPLProgRtState getLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 20)]) :=
  pl_adequate_int_of_borrowChecksNested_itree_wp (fd := SafeFunDecl.ofDecl mainGetUnchangedDecl) 20
    main_get_unchanged (by decide) (borrowChecksSafe_of_symbolic_nested getProg_borrow_checks)
    getLinkedProg_safeFnBodySound (by simp [getProg]) rfl rfl getProg_fnEnv_main_get_unchanged rfl
    (fun [_] => wp_main_get_unchanged)

/-- Unconditional Stage 2a end-to-end `PL.Iris` `.NotStuck` adequacy for `main_get_replaced` (`12`). -/
theorem main_get_replaced_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainGetReplacedDecl.name [])
      (initPLProgRtState getLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 12)]) :=
  pl_adequate_int_of_borrowChecksNested_itree_wp (fd := SafeFunDecl.ofDecl mainGetReplacedDecl) 12
    main_get_replaced (by decide) (borrowChecksSafe_of_symbolic_nested getProg_borrow_checks)
    getLinkedProg_safeFnBodySound (by simp [getProg]) rfl rfl getProg_fnEnv_main_get_replaced rfl
    (fun [_] => wp_main_get_replaced)

/-! ## 6. `box_leak_mut` Linked Adequacy (`main_leak` = `11`, `main_leak_direct` = `10`) -/

/-- Combined Stage 1b `LinkedProgNested SpecE` linking `main_leak` and `main_leak_direct`
    against the verified `PL` external `boxLeakMutExternNested SpecE`. -/
def boxLeakLinkedProg : LinkedProgNested SpecE :=
  { externFuns := [boxLeakMutExternNested SpecE]
    safeFuns := [LLBCSharp.SafeFunDecl.ofDecl mainLeakDecl, LLBCSharp.SafeFunDecl.ofDecl mainLeakDirectDecl]
    safeFnEnv := buildFnEnv
      [ ("main_leak", wrapFnToSem (toSymbolicFunDecl mainLeakDecl) main_leak)
      , ("main_leak_direct", wrapFnToSem (toSymbolicFunDecl mainLeakDirectDecl) main_leak_direct) ]
      (fun _ => none) }

theorem boxLeakLinkedProg_wellFormed : boxLeakLinkedProg.WellFormed := by
  refine ⟨by decide, fun ef hef => ?_, by decide⟩
  simp only [boxLeakLinkedProg, List.mem_singleton] at hef
  subst hef
  exact boxLeakMutExternNested_wellFormed

private theorem boxLeakLinkedProg_borrow_checks :
    ∀ fd ∈ boxLeakLinkedProg.safeFuns, ∃ f_sem, boxLeakLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested boxLeakLinkedProg.toSymbolicProg boxLeakLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  have hsym : boxLeakLinkedProg.toSymbolicProg = leakSymProg := rfl
  have hcf1 : ∀ fn ∈ (toSymbolicFunDecl mainLeakDecl).body.calledFuns, fn = "box_leak_mut" := by decide
  have hcf2 : ∀ fn ∈ (toSymbolicFunDecl mainLeakDirectDecl).body.calledFuns, fn = "box_leak_mut" := by decide
  have hcall1 : ∀ fn ∈ (toSymbolicFunDecl mainLeakDecl).body.calledFuns,
      boxLeakLinkedProg.fnEnv fn = boxLeakExternEnv fn := fun fn h => by rw [hcf1 fn h]; rfl
  have hcall2 : ∀ fn ∈ (toSymbolicFunDecl mainLeakDirectDecl).body.calledFuns,
      boxLeakLinkedProg.fnEnv fn = boxLeakExternEnv fn := fun fn h => by rw [hcf2 fn h]; rfl
  rcases List.mem_cons.mp hfd with rfl | hfd2
  · refine ⟨wrapFnToSem (toSymbolicFunDecl mainLeakDecl) main_leak, rfl, .inl ?_⟩
    rw [hsym]
    exact main_leak_borrow_checks.congr_fnEnv_called hcall1
  · have hfd_eq : fd = LLBCSharp.SafeFunDecl.ofDecl mainLeakDirectDecl := by simpa using hfd2
    subst hfd_eq
    refine ⟨wrapFnToSem (toSymbolicFunDecl mainLeakDirectDecl) main_leak_direct, rfl, .inl ?_⟩
    rw [hsym]
    exact main_leak_direct_borrow_checks.congr_fnEnv_called hcall2

private theorem boxLeakLinkedProg_safeFnBodySound :
    ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS boxLeakLinkedProg
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) := by
  intro _inst
  refine safeFnBodySoundNestedProp_of_stage1b _
    boxLeakLinkedProg_wellFormed.2.1
    (by decide)
    boxLeakLinkedProg_borrow_checks

/-- Unconditional Stage 1b end-to-end `PL.Iris` `.NotStuck` adequacy for `main_leak` (`11`). -/
theorem main_leak_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainLeakDecl.name [])
      (initPLProgRtState boxLeakLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 11)]) :=
  pl_adequate_int_of_linkedProgNested_itree_wp
    boxLeakLinkedProg_wellFormed.1 boxLeakLinkedProg_wellFormed.2.1
    boxLeakLinkedProg_borrow_checks
    (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS))
    boxLeakLinkedProg_safeFnBodySound
    (fun ef hef => by
      simp only [boxLeakLinkedProg, List.mem_singleton] at hef
      subst hef
      exact boxLeakMutExternNested_sound _ boxLeakLinkedProg rfl)
    11 (sig := mainLeakDecl.sig) (by decide) rfl rfl main_leak
    (by rfl) rfl
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] _ =>
      letI : HasMagicSpecs LLBC.Iris.LLBCS SpecE :=
        { mspecs := MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) }
      wp_main_leak)

/-- Unconditional Stage 1b end-to-end `PL.Iris` `.NotStuck` adequacy for `main_leak_direct` (`10`). -/
theorem main_leak_direct_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainLeakDirectDecl.name [])
      (initPLProgRtState boxLeakLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 10)]) :=
  pl_adequate_int_of_linkedProgNested_itree_wp
    boxLeakLinkedProg_wellFormed.1 boxLeakLinkedProg_wellFormed.2.1
    boxLeakLinkedProg_borrow_checks
    (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS))
    boxLeakLinkedProg_safeFnBodySound
    (fun ef hef => by
      simp only [boxLeakLinkedProg, List.mem_singleton] at hef
      subst hef
      exact boxLeakMutExternNested_sound _ boxLeakLinkedProg rfl)
    10 (sig := mainLeakDirectDecl.sig) (by decide) rfl rfl main_leak_direct
    (by rfl) rfl
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] _ =>
      letI : HasMagicSpecs LLBC.Iris.LLBCS SpecE :=
        { mspecs := MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) }
      wp_main_leak_direct)

/-! ## 7. `id_nested` + `main_id_nested` (`40`) -/

def idNestedLinkedProg : LinkedProgNested EmptyE :=
  { externFuns := [], safeFuns := idNestedProg, safeFnEnv := idNestedProg_fnEnv }

theorem idNestedLinkedProg_wellFormed : idNestedLinkedProg.WellFormed :=
  ⟨by decide, (fun _ h => nomatch h), by decide⟩

private theorem idNestedLinkedProg_safeFnBodySound :
    ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS idNestedLinkedProg
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) := by
  intro _inst
  refine safeFnBodySoundNestedProp_of_stage1b _
    (fun _ h => nomatch h)
    (by decide)
    (fun d hd => by
      have hsym : idNestedLinkedProg.toSymbolicProg = idNestedProg.toSymbolicProg := by
        simp [idNestedLinkedProg, LinkedProgNested.toSymbolicProg]
      rw [hsym]
      exact borrowChecksSafe_of_symbolic_nested idNestedProg_borrow_checks d hd)

/-- Unconditional Stage 1b end-to-end `PL.Iris` `.NotStuck` adequacy for `main_id_nested` (`40`). -/
theorem main_id_nested_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainIdNestedDecl.name [])
      (initPLProgRtState idNestedLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 40)]) :=
  pl_adequate_int_of_borrowChecksNested_itree_wp (fd := SafeFunDecl.ofDecl mainIdNestedDecl) 40 main_id_nested
    (by decide) (borrowChecksSafe_of_symbolic_nested idNestedProg_borrow_checks)
    idNestedLinkedProg_safeFnBodySound (by simp [idNestedProg]) rfl rfl
    idNestedProg_fnEnv_main_id_nested rfl
    (fun [_] => wp_main_id_nested)

/-! ## 8. `rebor_pair_swap_tuple` + `main_rebor_pair_swap_tuple` (`32`) -/

def reborPairSwapTupleLinkedProg : LinkedProgNested EmptyE :=
  { externFuns := [], safeFuns := reborPairSwapTupleProg, safeFnEnv := reborPairSwapTupleProg_fnEnv }

theorem reborPairSwapTupleLinkedProg_wellFormed : reborPairSwapTupleLinkedProg.WellFormed :=
  ⟨by decide, (fun _ h => nomatch h), by decide⟩

private theorem reborPairSwapTupleLinkedProg_safeFnBodySound :
    ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS reborPairSwapTupleLinkedProg
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) := by
  intro _inst
  refine safeFnBodySoundNestedProp_of_stage1b _
    (fun _ h => nomatch h)
    (by decide)
    (fun d hd => by
      have hsym : reborPairSwapTupleLinkedProg.toSymbolicProg = reborPairSwapTupleProg.toSymbolicProg := by
        simp [reborPairSwapTupleLinkedProg, LinkedProgNested.toSymbolicProg]
      rw [hsym]
      exact borrowChecksSafe_of_symbolic_nested reborPairSwapTupleProg_borrow_checks d hd)

/-- Unconditional Stage 1b end-to-end `PL.Iris` `.NotStuck` adequacy for `main_rebor_pair_swap_tuple` (`32`). -/
theorem main_rebor_pair_swap_tuple_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainReborPairSwapTupleDecl.name [])
      (initPLProgRtState reborPairSwapTupleLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 32)]) :=
  pl_adequate_int_of_borrowChecksNested_itree_wp (fd := SafeFunDecl.ofDecl mainReborPairSwapTupleDecl) 32
    main_rebor_pair_swap_tuple (by decide)
    (borrowChecksSafe_of_symbolic_nested reborPairSwapTupleProg_borrow_checks)
    reborPairSwapTupleLinkedProg_safeFnBodySound (by simp [reborPairSwapTupleProg]) rfl rfl
    reborPairSwapTupleProg_fnEnv_main_rebor_pair_swap_tuple rfl
    (fun [_] => wp_main_rebor_pair_swap_tuple)

end LeanDev.LLBC.NestedMutSwap.Adequacy
